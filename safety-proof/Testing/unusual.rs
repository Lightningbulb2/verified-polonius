// Hand-written MIR, for scripts/mir-shape.sh. rustc never makes MIR like this from Rust code, and the script has to notice each
// line that says so. Only for its shape: some of these functions make no sense.
#![feature(custom_mir, core_intrinsics)]
#![allow(warnings, internal_features)]
use core::intrinsics::mir::*;

fn same<T>(x: T) -> T { x }
fn number() -> i32 { 1 }

#[custom_mir(dialect = "built")]
pub fn dropped_twice() { mir! {
    let b: Box<i32>; let n: i32;
    { Call(b = Box::new(1), ReturnTo(again), UnwindUnreachable()) }
    again = { Drop(b, ReturnTo(next), UnwindUnreachable()) } // unusual: from here to here
    next = { Call(n = number(), ReturnTo(test), UnwindUnreachable()) }
    test = { match n { 1 => again, _ => end } }
    end = { Return() }
}}
#[custom_mir(dialect = "built")]
pub fn part_dropped_twice(p: (Box<i32>, Box<i32>)) { mir! {
    { Drop(p.0, ReturnTo(next), UnwindUnreachable()) } // unusual: this and the next one
    next = { Drop(p, ReturnTo(end), UnwindUnreachable()) }
    end = { Return() }
}}
#[custom_mir(dialect = "built")]
pub fn dropped_after_panic(b: Box<i32>, c: Box<i32>) -> i32 { mir! {
    { Drop(b, ReturnTo(next), UnwindUnreachable()) } // unusual: a panic in the call leads to the second drop
    next = { Call(RET = number(), ReturnTo(end), UnwindCleanup(after)) }
    after (cleanup) = { Drop(b, ReturnTo(up), UnwindTerminate(ReasonInCleanup)) }
    up (cleanup) = { UnwindResume() }
    end = { Return() }
}}
#[custom_mir(dialect = "built")]
pub fn no_value_after_panic(b: Box<i32>) { mir! {
    { Drop(b, ReturnTo(next), UnwindUnreachable()) } // unusual: the call gives a new value, but not if there is a panic
    next = { Call(b = Box::new(1), ReturnTo(end), UnwindCleanup(after)) }
    after (cleanup) = { Drop(b, ReturnTo(up), UnwindTerminate(ReasonInCleanup)) }
    up (cleanup) = { UnwindResume() }
    end = { Return() }
}}
#[custom_mir(dialect = "built")]
pub fn call(b: Box<i32>) { mir! {
    { Call(b = same(Move(b)), ReturnTo(end), UnwindUnreachable()) } // unusual
    end = { Return() }
}}
#[custom_mir(dialect = "built")]
pub fn pair(x: (i32, i32)) { mir! {
    { x = (1, x.0); Return() } // unusual
}}
#[custom_mir(dialect = "built")]
pub fn moved(x: (i32, i32)) { mir! {
    { x = Move(x); Return() } // unusual
}}
#[custom_mir(dialect = "built")]
pub fn reborrowed<'a>(r: &'a mut (i32, i32)) { mir! {
    { r = &mut (*r); Return() } // unusual
}}
#[custom_mir(dialect = "built")]
pub fn result_in_a_part(x: (i32, i32)) { mir! {
    { Call(x.0 = number(), ReturnTo(end), UnwindUnreachable()) } // unusual
    end = { Return() }
}}
#[custom_mir(dialect = "built")]
pub fn result_borrowed(n: i32) -> i32 { mir! {
    let r: &i32;
    { RET = n; r = &RET; Return() } // unusual
}}
#[custom_mir(dialect = "built")]
pub fn storage_of_a_parameter(n: i32) { mir! {
    { StorageDead(n); Return() } // unusual
}}

// And something of everything that is fine.
#[custom_mir(dialect = "built")]
pub fn new_value(b: Box<i32>) { mir! {
    let n: i32;
    { Goto(again) }
    again = { Drop(b, ReturnTo(new), UnwindUnreachable()) }
    new = { Call(b = Box::new(1), ReturnTo(next), UnwindUnreachable()) }
    next = { Call(n = number(), ReturnTo(test), UnwindUnreachable()) }
    test = { match n { 1 => again, _ => end } }
    end = { Return() }
}}
pub fn usual(n: i32) -> i32 {
    let mut x;
    let mut l = Box::new(0);
    for i in 0..n { x = Box::new(i); let y = (Box::new(i), Box::new(1)); drop(y.0); if i > 3 { l = x } }
    let mut m = 1; m += n; m = m * m + *l; m
}
