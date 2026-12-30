//! Well-known borrow-checking examples as miniature MIR, each with the answer worked out by hand from
//! what the Rust program means. They tie the rules to the language: the random generators only show
//! that the engines agree with each other.
//!
//! Three answers are not what the program deserves but what this analysis is known to say about it;
//! their comments start with "Imprecise".

use crate::mir::{Block, Body, Operand, Place, Region, Rvalue, Stmt, Term, Ty, STATIC};
use crate::oracle::Answer;
use std::collections::BTreeSet;

pub struct Scenario {
    pub name: &'static str,
    /// The program, roughly.
    pub rust: &'static str,
    pub body: Body,
    /// `(block, statement, loan)`: a loan is invalidated while it is live.
    pub loan_errors: Vec<(usize, usize, u32)>,
    /// Undeclared relations `'a: 'b` between universal regions, wherever they are reported.
    pub subset_errors: Vec<(Region, Region)>,
    /// `(block, statement, path)`: use of a moved or never initialized place. The path of a local
    /// has the number of the local; those of fields come after all locals.
    pub move_errors: Vec<(usize, usize, u32)>,
}

impl Scenario {
    /// Describes how an answer differs from the one worked out by hand.
    pub fn mistakes(&self, answer: &Answer) -> Vec<String> {
        let start = |block: usize, statement: usize| {
            let before: usize = self.body.blocks[..block].iter().map(|b| b.stmts.len() + 1).sum();
            2 * (before + statement) as u32
        };
        let loans: BTreeSet<_> =
            self.loan_errors.iter().map(|&(b, s, loan)| (start(b, s), loan)).collect();
        let moves: BTreeSet<_> =
            self.move_errors.iter().map(|&(b, s, path)| (start(b, s) + 1, path)).collect();
        let subsets: BTreeSet<_> = self.subset_errors.iter().copied().collect();
        let reported: BTreeSet<_> =
            answer.subset_errors.iter().map(|&(_, o1, o2)| (o1, o2)).collect();

        let mut mistakes = Vec::new();
        if answer.errors != loans {
            mistakes.push(format!("loan errors {:?}, expected {loans:?}", answer.errors));
        }
        if reported != subsets {
            mistakes.push(format!("subset errors {reported:?}, expected {subsets:?}"));
        }
        if answer.move_errors != moves {
            mistakes.push(format!("move errors {:?}, expected {moves:?}", answer.move_errors));
        }
        mistakes
    }
}

fn copy(l: usize) -> Operand {
    Operand::Copy(Place::Local(l))
}

fn mv(l: usize) -> Operand {
    Operand::Move(Place::Local(l))
}

fn set(l: usize, value: Rvalue) -> Stmt {
    Stmt::Assign(Place::Local(l), value)
}

fn set_place(place: Place, value: Operand) -> Stmt {
    Stmt::Assign(place, Rvalue::Use(value))
}

fn zero(l: usize) -> Stmt {
    set_place(Place::Local(l), Operand::Const)
}

fn borrow(l: usize, region: Region, place: Place) -> Stmt {
    set(l, Rvalue::Ref { region, mutable: false, place })
}

fn borrow_mut(l: usize, region: Region, place: Place) -> Stmt {
    set(l, Rvalue::Ref { region, mutable: true, place })
}

fn holder(l: usize, region: Region, reference: Operand) -> Stmt {
    set(l, Rvalue::Holder { region, fields: [reference, Operand::Const] })
}

fn call(args: Vec<Operand>, dest: usize, subsets: Vec<(Region, Region)>, next: usize) -> Term {
    Term::Call { args, dest: Place::Local(dest), subsets, next, unwind: None }
}

fn block(stmts: Vec<Stmt>, term: Term) -> Block {
    Block { stmts, term }
}

fn body(locals: Vec<Ty>, n_args: usize, blocks: Vec<Block>) -> Body {
    Body {
        locals,
        n_args,
        blocks,
        n_universals: 2,
        declared: vec![],
        signature: vec![],
        holder_has_dtor: false,
    }
}

// Region numbers below: 0 is 'static, then the named lifetimes, then the function body; everything
// from 10 up is an ordinary region.
const A: Region = 1;
const B: Region = 2;
const C: Region = 3;

pub fn all() -> Vec<Scenario> {
    use Operand::Const;
    use Place::{Deref, Field, Local};
    use Stmt::StorageDead;
    use Term::{Drop, Goto, Return, Switch};
    use Ty::{Holder, Int, Mut, Own, Shared};

    let ok = |name, rust, body| Scenario {
        name,
        rust,
        body,
        loan_errors: vec![],
        subset_errors: vec![],
        move_errors: vec![],
    };

    let identity = |declared: Vec<(Region, Region)>, n_universals, from, to| Body {
        n_universals,
        declared,
        signature: vec![(10, to), (11, from)],
        ..body(
            vec![Shared(10), Shared(11)],
            1,
            vec![block(vec![set_place(Local(0), copy(1))], Return)],
        )
    };

    vec![
        ok(
            "borrow-ends-at-last-use",
            "let mut x = 0; let y = &mut x; *y = 1; x = 2;",
            body(
                vec![Int, Int, Mut(10)],
                0,
                vec![block(
                    vec![zero(1), borrow_mut(2, 11, Local(1)), set_place(Deref(2), Const), zero(1)],
                    Return,
                )],
            ),
        ),
        Scenario {
            loan_errors: vec![(0, 2, 0)],
            ..ok(
                "write-while-borrowed",
                "let mut x = 0; let y = &x; x = 2; use(*y);",
                body(
                    vec![Int, Int, Shared(10)],
                    0,
                    vec![block(
                        vec![
                            zero(1),
                            borrow(2, 11, Local(1)),
                            zero(1),
                            set_place(Local(0), Operand::Copy(Deref(2))),
                        ],
                        Return,
                    )],
                ),
            )
        },
        Scenario {
            // At the StorageDead. The loan is killed there, so the return does not report it again.
            loan_errors: vec![(0, 2, 0)],
            ..ok(
                "return-reference-to-local",
                "fn f<'a>() -> &'a i32 { let x = 0; &x }",
                Body {
                    n_universals: 3,
                    signature: vec![(10, A)],
                    ..body(
                        vec![Shared(10), Int],
                        0,
                        vec![block(
                            vec![zero(1), borrow(0, 11, Local(1)), StorageDead(1)],
                            Return,
                        )],
                    )
                },
            )
        },
        Scenario {
            move_errors: vec![(0, 2, 1)],
            ..ok(
                "use-after-move",
                "let s = String::new(); let t = s; drop(s);",
                body(
                    vec![Int, Own, Own],
                    0,
                    vec![
                        block(
                            vec![zero(1), set_place(Local(2), mv(1))],
                            call(vec![mv(1)], 0, vec![], 1),
                        ),
                        block(vec![], Return),
                    ],
                ),
            )
        },
        Scenario {
            move_errors: vec![(1, 0, 1)],
            ..ok(
                "moved-in-previous-iteration",
                "let s = String::new(); loop { drop(s); }",
                body(
                    vec![Int, Own],
                    0,
                    vec![
                        block(vec![zero(1)], Goto(1)),
                        block(vec![], call(vec![mv(1)], 0, vec![], 1)),
                    ],
                ),
            )
        },
        ok(
            "reinitialized-in-each-iteration",
            "let mut s = String::new(); loop { drop(s); s = String::new(); }",
            body(
                vec![Int, Own],
                0,
                vec![
                    block(vec![zero(1)], Goto(1)),
                    block(vec![], call(vec![mv(1)], 0, vec![], 2)),
                    block(vec![zero(1)], Goto(1)),
                ],
            ),
        ),
        Scenario {
            move_errors: vec![(3, 0, 1)],
            ..ok(
                "initialized-on-one-branch-only",
                "let s; if c { s = String::new(); } drop(s);",
                body(
                    vec![Int, Own],
                    0,
                    vec![
                        block(vec![], Switch(Const, vec![1, 2])),
                        block(vec![zero(1)], Goto(3)),
                        block(vec![], Goto(3)),
                        block(vec![], call(vec![mv(1)], 0, vec![], 4)),
                        block(vec![], Return),
                    ],
                ),
            )
        },
        Scenario {
            subset_errors: vec![(A, B)],
            ..ok(
                "missing-bound",
                "fn f<'a, 'b>(x: &'a i32) -> &'b i32 { x }",
                identity(vec![], 4, A, B),
            )
        },
        ok(
            "declared-bound",
            "fn f<'a: 'b, 'b>(x: &'a i32) -> &'b i32 { x }",
            identity(vec![(A, B)], 4, A, B),
        ),
        ok(
            "transitive-bound",
            "fn f<'a: 'b, 'b: 'c, 'c>(x: &'a i32) -> &'c i32 { x }",
            identity(vec![(A, B), (B, C)], 5, A, C),
        ),
        ok(
            "static-outlives-everything",
            "fn f<'a>(x: &'static i32) -> &'a i32 { x }",
            identity(vec![], 3, STATIC, A),
        ),
        Scenario {
            subset_errors: vec![(A, STATIC)],
            ..ok(
                "nothing-outlives-static",
                "fn f<'a>(x: &'a i32) -> &'static i32 { x }",
                identity(vec![], 3, A, STATIC),
            )
        },
        ok(
            "nll-problem-case-3",
            "fn f<'a>(map: &'a mut i32) -> &'a mut i32 {
                 match first_mut(&mut *map) { Some(v) => v, None => { *map = 1; &mut *map } }
             }",
            Body {
                n_universals: 3,
                signature: vec![(10, A), (11, A)],
                ..body(
                    vec![Mut(10), Mut(11), Mut(12), Mut(13), Int],
                    1,
                    vec![
                        block(
                            vec![borrow_mut(2, 14, Deref(1))],
                            call(vec![mv(2)], 3, vec![(12, 15), (15, 13)], 1),
                        ),
                        block(
                            vec![set(4, Rvalue::Discriminant(Local(3)))],
                            Switch(copy(4), vec![2, 3]),
                        ),
                        block(vec![set_place(Local(0), mv(3))], Goto(4)),
                        block(
                            vec![set_place(Deref(1), Const), borrow_mut(0, 16, Deref(1))],
                            Goto(4),
                        ),
                        block(vec![], Return),
                    ],
                )
            },
        ),
        ok(
            "nll-problem-case-4",
            "fn f<'a>(mut cur: &'a mut i32) -> &'a mut i32 {
                 while c { let next = first_mut(&mut *cur); cur = next; } cur
             }",
            Body {
                n_universals: 3,
                signature: vec![(10, A), (11, A)],
                ..body(
                    vec![Mut(10), Mut(11), Mut(12), Mut(13)],
                    1,
                    vec![
                        block(vec![], Goto(1)),
                        block(vec![], Switch(Const, vec![2, 4])),
                        block(
                            vec![borrow_mut(2, 14, Deref(1))],
                            call(vec![mv(2)], 3, vec![(12, 15), (15, 13)], 3),
                        ),
                        // Overwriting `cur` kills the loan of `*cur`.
                        block(vec![set_place(Local(1), mv(3))], Goto(1)),
                        block(vec![set_place(Local(0), mv(1))], Return),
                    ],
                )
            },
        ),
        Scenario {
            loan_errors: vec![(1, 0, 0)],
            ..ok(
                "borrow-kept-across-iterations",
                "let h = Holder(..); loop { let r = &mut x; h.keep(r); }  // h: Holder<'10>",
                body(
                    vec![Int, Int, Mut(11), Holder(10)],
                    0,
                    vec![
                        block(vec![zero(1), holder(3, 12, Const)], Goto(1)),
                        block(
                            vec![borrow_mut(2, 13, Local(1))],
                            // `'11: '10`, and `h` is read again in the next iteration.
                            call(vec![mv(2), Operand::Copy(Field(3, 0))], 0, vec![(11, 10)], 1),
                        ),
                    ],
                ),
            )
        },
        ok(
            "loop-local-variable",
            "loop { let x = 0; let r = &x; use(*r); }",
            body(
                vec![Int, Int, Shared(10)],
                0,
                vec![
                    block(vec![], Goto(1)),
                    block(
                        vec![
                            zero(1),
                            borrow(2, 11, Local(1)),
                            set_place(Local(0), Operand::Copy(Deref(2))),
                            StorageDead(2),
                            StorageDead(1),
                        ],
                        Goto(1),
                    ),
                ],
            ),
        ),
        Scenario {
            // Imprecise: `v.0` is a copy of the old `h.0` and never points to `c`. But `'h: 'v` still
            // holds when `&c` flows into `'h`, because `h` stays live until then.
            loan_errors: vec![(0, 7, 2)],
            ..ok(
                "subset-older-than-the-loan",
                "fn f(a, b, mut c: i32) {
                     let mut h = Holder(&a); let mut v = Holder(&b);
                     v.0 = h.0; h.0 = &c; c = 1; use(v.0);
                 }",
                body(
                    // return place, a, b, c, h, v, temporary
                    vec![Int, Int, Int, Int, Holder(10), Holder(11), Shared(12)],
                    3,
                    vec![
                        block(
                            vec![
                                borrow(6, 13, Local(1)),
                                holder(4, 14, copy(6)),
                                borrow(6, 15, Local(2)),
                                holder(5, 16, copy(6)),
                                set_place(Field(5, 0), Operand::Copy(Field(4, 0))),
                                borrow(6, 17, Local(3)),
                                set_place(Field(4, 0), copy(6)),
                                zero(3),
                            ],
                            call(vec![Operand::Copy(Field(5, 0))], 0, vec![(11, 18)], 1),
                        ),
                        block(vec![], Return),
                    ],
                ),
            )
        },
        Scenario {
            // Imprecise in the same way. Here `'h: 'v` arises only through `'t`, which is dead by
            // the time the loan is issued.
            loan_errors: vec![(0, 6, 0)],
            ..ok(
                "subset-through-a-dead-variable",
                "fn f(mut c: i32) {
                     let mut h = Holder(&0); let mut v = Holder(&0);
                     let t = h.0; v.0 = t; h.0 = &c; c = 1; use(v.0);
                 }",
                body(
                    // return place, c, h, v, t, temporary
                    vec![Int, Int, Holder(10), Holder(11), Shared(12), Shared(13)],
                    1,
                    vec![
                        block(
                            vec![
                                holder(2, 14, Const),
                                holder(3, 15, Const),
                                set_place(Local(4), Operand::Copy(Field(2, 0))),
                                set_place(Field(3, 0), copy(4)),
                                borrow(5, 16, Local(1)),
                                set_place(Field(2, 0), copy(5)),
                                zero(1),
                            ],
                            call(vec![Operand::Copy(Field(3, 0))], 0, vec![(11, 17)], 1),
                        ),
                        block(vec![], Return),
                    ],
                ),
            )
        },
        ok(
            "same-without-the-link",
            "the previous function without `v.0 = t`",
            body(
                vec![Int, Int, Holder(10), Holder(11), Shared(12), Shared(13)],
                1,
                vec![
                    block(
                        vec![
                            holder(2, 14, Const),
                            holder(3, 15, Const),
                            set_place(Local(4), Operand::Copy(Field(2, 0))),
                            borrow(5, 16, Local(1)),
                            set_place(Field(2, 0), copy(5)),
                            zero(1),
                        ],
                        call(vec![Operand::Copy(Field(3, 0))], 0, vec![(11, 17)], 1),
                    ),
                    block(vec![], Return),
                ],
            ),
        ),
        ok(
            "drop-of-a-moved-variable",
            "let x = 0; let h = Holder(&x) /* has a destructor */; consume(h); x = 1; } // drop(h) is a no-op",
            Body {
                holder_has_dtor: true,
                ..body(
                    vec![Int, Int, Holder(10), Shared(11)],
                    0,
                    vec![
                        block(
                            vec![zero(1), borrow(3, 12, Local(1)), holder(2, 13, copy(3))],
                            call(vec![mv(2)], 0, vec![(10, 14)], 1),
                        ),
                        block(vec![zero(1)], Drop { local: 2, next: 2, unwind: None }),
                        block(vec![], Return),
                    ],
                )
            },
        ),
        Scenario {
            loan_errors: vec![(1, 0, 0)],
            ..ok(
                "drop-uses-the-region",
                "let x = 0; let h = Holder(&x) /* has a destructor */; x = 1; } // drop(h)",
                Body {
                    holder_has_dtor: true,
                    ..body(
                        vec![Int, Int, Holder(10), Shared(11)],
                        0,
                        vec![
                            block(
                                vec![zero(1), borrow(3, 12, Local(1)), holder(2, 13, copy(3))],
                                Goto(1),
                            ),
                            block(vec![zero(1)], Drop { local: 2, next: 2, unwind: None }),
                            block(vec![], Return),
                        ],
                    )
                },
            )
        },
        ok(
            "drop-does-not-use-the-region",
            "let x = 0; let h = Holder(&x) /* no destructor */; x = 1; } // drops only the String",
            body(
                vec![Int, Int, Holder(10), Shared(11)],
                0,
                vec![
                    block(vec![zero(1), borrow(3, 12, Local(1)), holder(2, 13, copy(3))], Goto(1)),
                    block(vec![zero(1)], Drop { local: 2, next: 2, unwind: None }),
                    block(vec![], Return),
                ],
            ),
        ),
        ok(
            "disjoint-fields",
            "let r = &mut h.2; use(h.0); *r = 1;",
            body(
                vec![Int, Holder(10), Mut(11), Shared(12)],
                0,
                vec![block(
                    vec![
                        holder(1, 13, Const),
                        borrow_mut(2, 14, Field(1, 2)),
                        set_place(Local(3), Operand::Copy(Field(1, 0))),
                        set_place(Deref(2), Const),
                    ],
                    Return,
                )],
            ),
        ),
        Scenario {
            move_errors: vec![(0, 1, 3)],
            ..ok(
                "use-of-a-partly-moved-variable",
                "fn f(h: Holder<'_>) { let s = h.1; consume(h); }",
                body(
                    vec![Int, Holder(10), Own],
                    1,
                    vec![
                        block(
                            vec![set_place(Local(2), Operand::Move(Field(1, 1)))],
                            call(vec![mv(1)], 0, vec![(10, 11)], 1),
                        ),
                        block(vec![], Return),
                    ],
                ),
            )
        },
        ok(
            "moved-field-replaced",
            "fn f(mut h: Holder<'_>) { let s = h.1; h.1 = String::new(); consume(h); }",
            body(
                vec![Int, Holder(10), Own],
                1,
                vec![
                    block(
                        vec![
                            set_place(Local(2), Operand::Move(Field(1, 1))),
                            set_place(Field(1, 1), Const),
                        ],
                        call(vec![mv(1)], 0, vec![(10, 11)], 1),
                    ),
                    block(vec![], Return),
                ],
            ),
        ),
        Scenario {
            // Imprecise: Rust accepts this. `h.2` is never moved, so it has no path of its own;
            // rustc's facts then say that `h` is accessed, and with it the moved `h.1`.
            move_errors: vec![(0, 1, 3)],
            ..ok(
                "copy-field-next-to-a-moved-field",
                "fn f(h: Holder<'_>) -> i32 { let s = h.1; h.2 }",
                body(
                    vec![Int, Holder(10), Own],
                    1,
                    vec![block(
                        vec![
                            set_place(Local(2), Operand::Move(Field(1, 1))),
                            set_place(Local(0), Operand::Copy(Field(1, 2))),
                        ],
                        Return,
                    )],
                ),
            )
        },
    ]
}
