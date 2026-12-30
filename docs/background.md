# Borrow checking and Polonius, from the beginning

This page explains what the project is about. You should know a little Rust, but nothing about compilers or proofs.

## What a borrow checker does

A reference in Rust must never lead to something that is gone, and nobody may change a value while someone else is looking at
it. The compiler makes sure of that before the program runs. The part of `rustc` that does so is the *borrow checker*.

```rust
let mut list = vec![1, 2, 3];
let first = &list[0];   // `list` is borrowed from here on
list.push(4);           // error: this may move the numbers somewhere else
println!("{first}");    // ... and `first` would lead to freed memory
```

Each `&` or `&mut` makes a *loan*: the value is lent out, and as long as somebody can still use the loan, some things are
forbidden. While the loan `&list[0]` can be used, `list` may be read but not changed. Without the last line the program would
be fine, because nobody needs the loan any more when `push` is called.

So the borrow checker has to answer one question at every place in a function: **which loans may still be used from here?**
Everything else is a comparison with a list: this access is forbidden by these loans.

## Lifetimes

Loans travel. A reference is copied, stored in a struct, given to a function, or returned to a caller. The compiler follows
them with *lifetimes*. Every reference type has one, also where you do not write it: `&'a i32`. If a reference of type
`&'a i32` is stored in a variable of type `&'b i32`, then every loan in `'a` is in `'b` from now on. The compiler writes this
as `'a: 'b`, read as "`'a` outlives `'b`".

A lifetime matters at a place in the program if a variable with this lifetime in its type is needed later. The lifetimes in the
signature of a function belong to the caller. They matter everywhere, because the caller can use what it lent for as long as
it wants.

## What today's borrow checker does

Rust's present borrow checker (since 2018; its name is *NLL*, "non-lexical lifetimes") makes a simplification: a relation
`'a: 'b` that is needed at one place counts everywhere in the function. That is quick to compute and never misses an error. But
it rejects some functions that are fine:

```rust
fn greeting<'a>(cache: &'a mut HashMap<u32, String>, id: u32) -> &'a String {
    if let Some(found) = cache.get(&id) {   // a loan of `cache`, let us call it L
        return found;                       // L goes out to the caller
    }
    cache.insert(id, format!("hello, {id}")); // needs `cache` for itself
    &cache[&id]
}
```

In the first branch, the loan L is returned, so it has to be in `'a`. For today's borrow checker this holds everywhere, also in
the other branch, where `get` found nothing. And since `'a` matters everywhere, L seems to be in use when `insert` is
called: error. But in this branch nobody has a reference any more. This is a well-known gap, often called "problem case number
3", and people write such functions with a second lookup or with `unsafe` to get around it.

## What Polonius does

[Polonius](https://github.com/rust-lang/polonius) follows the loans from place to place. For each lifetime and each place, it
asks which loans can be in there. In `greeting`:

| place | what holds L? | |
|---|---|---|
| after `cache.get(&id)` | the lifetime of the result | |
| in the branch with `return found` | also `'a`, so the caller may have it | fine, nobody touches `cache` any more |
| in the other branch | nothing: the result is not needed any more | so `insert` is allowed |

The rules are short. The compiler writes down *facts* about the function, for example:

| fact | meaning |
|---|---|
| `cfg_edge(p, q)` | after place `p`, the program can go on at place `q` |
| `loan_issued_at('x, L, p)` | at `p`, the loan L is made and is in the lifetime `'x` |
| `subset_base('x, 'y, p)` | at `p`, every loan in `'x` has to be in `'y`, too |
| `loan_killed_at(L, p)` | at `p`, the borrowed variable gets a new value, so L says nothing about it any more |
| `loan_invalidated_at(p, L)` | at `p`, something happens that L forbids |
| `var_used_at(v, p)`, `use_of_var_derefs_origin(v, 'x)` | variable `v` is used at `p`, and has `'x` in its type |

And from these, the rules derive which lifetimes matter where, which loans are in them, and in the end the errors: *something
happens that L forbids, while a lifetime that matters contains L*. There is a second kind of error: a function needs a
relation between two lifetimes of its signature that it does not declare.

[Spec.lean](../verified-polonius/lean/VP/Spec.lean) has all the rules, 340 lines with comments. It is the definition that the
proof is about.

## Two versions of the rules

rustc 1.101.0 has two implementations, both behind a switch that is only for experiments.

* **`-Zpolonius=legacy`** is the original. An engine, the crate `polonius-engine`, computes everything that follows from the
  rules. It is precise, but it can take minutes and gigabytes for a single large function. We also call its rules the
  *official* ones.
* **`-Zpolonius=next`**, also called *Polonius alpha*, is the one that the Rust project wants to finish. It is fast, because it
  forgets more: that one lifetime got the loans of another one counts only at this place, and not for the rest of the
  function, except behind a `&mut`.

Neither is strictly better. Each finds an error in some correct programs where the other one sees that there is none. In
rustc's own tests for Polonius, the first one accepts 25 of the 26 correct programs, and the second one 21.

The checker in this repository knows both, and reports an access only if both forbid it. So it accepts all 26.

## Why a proof?

A borrow checker is a program on which other people's safety depends, and it is hard to test: if it forgets something, then
nothing happens. A wrong program is accepted, and somebody finds out much later, or never. In the bug reports of the Rust
project there are many such cases.

A proof covers all inputs, not only those that somebody thought of. But it only says what its theorem says. There are two
questions here, and this repository has a proof for each:

1. *Does the program do what the rules say?* This is the subject of [verified-polonius](../verified-polonius/README.md). The
   fast checker works quite differently from the rules, and the theorem says that its answers are always the same.
2. *Do the rules forbid enough?* This is the subject of [safety-proof](../safety-proof/README.md). It defines a core of Rust,
   what running a program does, and what it means to go wrong, and proves that programs without errors do not.

Between the two, and around them, there are steps that nobody has proved. [guarantees.md](guarantees.md) says which.

## Where to go on

* [architecture.md](architecture.md): how the pieces work together
* [glossary.md](glossary.md): all the words, in one place
* [The Polonius book](https://rust-lang.github.io/polonius/) of the Rust project explains the rules in more depth
