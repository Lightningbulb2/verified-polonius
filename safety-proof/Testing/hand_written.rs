// Hand-written MIR, for scripts/examples.sh. rustc checks its borrows as usual. A comment says what it should do.
//
// `result_borrowed` is `resultBorrowed` in Testing/Examples.lean: one part of the result borrows from another part.
// The compilers accept it, although a caller that drops `p.0` and then reads `*p.1` accesses freed memory. The rules of
// Polonius do not see this either. The theorem excludes such functions, and rustc never makes MIR like this from Rust
// code (scripts/mir-shape.sh).
#![feature(custom_mir, core_intrinsics)]
#![allow(internal_features)]
use std::intrinsics::mir::*;

#[custom_mir(dialect = "built")]
fn result_borrowed<'a>(r: &'a i32, b: Box<i32>) -> (Box<i32>, &'a i32) { // ok
    mir! {{ RET = (Move(b), r); RET.1 = &(*RET.0); Return() }}
}

#[custom_mir(dialect = "built")]
fn parameter_borrowed<'a>(x: i32) -> &'a i32 { // error
    mir! {{ RET = &x; Return() }}
}

// These write to freed memory. A statement uses and assigns the same variable, and some compilers overlook the use.
// rustc never makes such a statement from Rust code (scripts/mir-shape.sh).
fn same<'a>(r: &'a mut Box<i32>) -> &'a mut Box<i32> { r }
#[custom_mir(dialect = "built")]
fn moved_to_itself(c: i32) { // error, but not in next or in today's borrow checker
    mir! {
        let b: Box<i32>; let r: &mut Box<i32>;
        { Call(b = Box::new(c), ReturnTo(b1), UnwindUnreachable()) }
        b1 = { r = &mut b; r = Move(r); Drop(b, ReturnTo(b2), UnwindUnreachable()) }
        b2 = { (*(*r)) = c; Return() }
    }
}
#[custom_mir(dialect = "built")]
fn borrowed_from_itself(c: i32) { // error, but not in next
    mir! {
        let b: Box<i32>; let r: &mut Box<i32>;
        { Call(b = Box::new(c), ReturnTo(b1), UnwindUnreachable()) }
        b1 = { r = &mut b; r = &mut (*r); Drop(b, ReturnTo(b2), UnwindUnreachable()) }
        b2 = { (*(*r)) = c; Return() }
    }
}
#[custom_mir(dialect = "built")]
fn through_a_call(c: i32) { // error, but not in next
    mir! {
        let b: Box<i32>; let r: &mut Box<i32>;
        { Call(b = Box::new(c), ReturnTo(b1), UnwindUnreachable()) }
        b1 = { r = &mut b; Call(r = same(Move(r)), ReturnTo(b2), UnwindUnreachable()) }
        b2 = { Drop(b, ReturnTo(b3), UnwindUnreachable()) }
        b3 = { (*(*r)) = c; Return() }
    }
}

// rustc's flag for `b` says that there is a value. It is not cleared when `b` is dropped, so the second round frees the box
// again. After a drop in MIR that rustc makes from Rust code, the storage of the variable ends, and this clears the flag
// (scripts/mir-shape.sh).
fn again(c: i32) -> bool { c > 0 }
#[custom_mir(dialect = "built")]
fn dropped_twice(c: i32) { // ok
    mir! {
        let b: Box<i32>; let n: bool;
        { Call(b = Box::new(c), ReturnTo(b1), UnwindUnreachable()) }
        b1 = { Drop(b, ReturnTo(b2), UnwindUnreachable()) }
        b2 = { Call(n = again(c), ReturnTo(b3), UnwindUnreachable()) }
        b3 = { match n { true => b1, _ => b4 } }
        b4 = { Return() }
    }
}
