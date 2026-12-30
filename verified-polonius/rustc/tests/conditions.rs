//@ edition: 2021

// The quick check accepts a closure under conditions that its creator has to fulfil, and it looks at universal
// regions in groups of 32. Here are functions for all of that, right ones and wrong ones.

#![allow(unused)]
#![crate_type = "lib"]

use std::cell::Cell;

type Inv<'x> = Cell<&'x u32>;

// ---- conditions that hold, and conditions that do not

fn fulfilled<'a, 'b: 'a>(x: &'a u32, y: &'b u32) -> &'a u32 {
    let choose = |first: bool| -> &'a u32 { if first { x } else { y } };
    choose(true)
}

fn not_fulfilled<'a, 'b>(x: &'a u32, y: &'b u32) -> &'a u32 {
    let choose = |first: bool| -> &'a u32 { if first { x } else { y } }; //~ ERROR lifetime may not live long enough
    choose(true)
}

fn nested_closures<'a, 'b>(x: &'a u32, y: &'b u32) -> &'a u32 {
    let outer = || {
        let inner = || -> &'a u32 { y }; //~ ERROR lifetime may not live long enough
        inner()
    };
    outer()
}

fn equal<'a, 'b>(x: &Inv<'a>, y: &Inv<'b>) { //~ ERROR one or more lifetime errors were found in this item
    let swap = || x.swap(y); //~ ERROR lifetime may not live long enough
    //~^ ERROR lifetime may not live long enough
    swap()
}

fn into_static<'a>(x: &'a u32) -> &'static u32 {
    let get = || -> &'static u32 { x }; //~ ERROR lifetime may not live long enough
    get()
}

// `'x` is a parameter of the closure: its creator knows nothing about it.
fn own_region<'a>(x: &'a u32) {
    let mut last: &'a u32 = x;
    let mut keep = |y: &u32| last = y; //~ ERROR borrowed data escapes outside of closure
    keep(&1);
}

// ---- conditions that are stricter than those of Polonius

/// Without Polonius, `'a` and `'b` have to be equal: both are in the type of `p`. But never at the same time.
fn only_polonius<'a, 'b>(x: &'a u32, y: &'b u32) {
    let c = || {
        let mut p = x;
        let _: &'a u32 = p;
        p = y;
        let _: &'b u32 = p;
    };
    c();
}

/// The same with an opaque type. Its arguments would not be different any more.
fn only_polonius_opaque<'a, 'b>(x: &'a u32, y: &'b u32) -> impl Fn() -> u32 + use<'a, 'b> {
    let c = || {
        let mut p = x;
        let _: &'a u32 = p;
        p = y;
        let _: &'b u32 = p;
    };
    c();
    move || *x + *y
}

async fn only_polonius_async<'a, 'b>(x: &'a u32, y: &'b u32) -> u32 {
    let c = async || {
        let mut p = x;
        let _: &'a u32 = p;
        p = y;
        let _: &'b u32 = p;
    };
    c().await;
    *x + *y
}

/// There is another error, so everything is done twice. Nothing may be reported twice.
fn only_polonius_and_an_error<'a, 'b>(x: &'a u32, y: &'b u32) {
    let c = || {
        let mut p = x;
        let _: &'a u32 = p;
        p = y;
        let _: &'b u32 = p;
    };
    c();
    let mut n = 1;
    let r = &n;
    n = 2; //~ ERROR cannot assign to `n` because it is borrowed
    drop(r);
}

/// Here the closure has the error, and its creator has none.
fn error_in_closure<'a, 'b: 'a>(x: &'a u32, y: &'b u32) {
    let first = || -> &'a u32 { y };
    let second = || {
        let mut n = 1;
        let r = &n;
        n = 2; //~ ERROR cannot assign to `n` because it is borrowed
        drop(r);
    };
    first();
    second();
}

/// A condition of a closure is what keeps `n` borrowed.
fn keeps_borrowed() {
    let n = Cell::new(1);
    let mut m = 1;
    let slot: Cell<Option<&u32>> = Cell::new(None);
    {
        let r = &m;
        let set = || slot.set(Some(r));
        set();
    }
    m = 2; //~ ERROR cannot assign to `m` because it is borrowed
    slot.get();
}

/// The same with two unknown lifetimes and a function in between.
fn keeps_borrowed_too<'s>(names: &mut Vec<&'s str>) {
    let mut text = String::new();
    let mut add = |name| names.push(name);
    add(&text); //~ ERROR `text` does not live long enough
    text.len();
}

// ---- more than 32 universal regions

fn many_fine<'a0, 'a1, 'a2, 'a3, 'a4, 'a5, 'a6, 'a7, 'a8, 'a9, 'a10, 'a11, 'a12, 'a13, 'a14, 'a15, 'a16, 'a17, 'a18, 'a19, 'a20, 'a21, 'a22, 'a23, 'a24, 'a25, 'a26, 'a27, 'a28, 'a29, 'a30, 'a31, 'a32, 'a33, 'a34, 'a35, 'a36, 'a37, 'a38, 'a39>(x0: &'a0 u32, x1: &'a1 u32, x2: &'a2 u32, x3: &'a3 u32, x4: &'a4 u32, x5: &'a5 u32, x6: &'a6 u32, x7: &'a7 u32, x8: &'a8 u32, x9: &'a9 u32, x10: &'a10 u32, x11: &'a11 u32, x12: &'a12 u32, x13: &'a13 u32, x14: &'a14 u32, x15: &'a15 u32, x16: &'a16 u32, x17: &'a17 u32, x18: &'a18 u32, x19: &'a19 u32, x20: &'a20 u32, x21: &'a21 u32, x22: &'a22 u32, x23: &'a23 u32, x24: &'a24 u32, x25: &'a25 u32, x26: &'a26 u32, x27: &'a27 u32, x28: &'a28 u32, x29: &'a29 u32, x30: &'a30 u32, x31: &'a31 u32, x32: &'a32 u32, x33: &'a33 u32, x34: &'a34 u32, x35: &'a35 u32, x36: &'a36 u32, x37: &'a37 u32, x38: &'a38 u32, x39: &'a39 u32) -> (&'a0 u32, &'a31 u32, &'a32 u32, &'a39 u32) {
    (x0, x31, x32, x39)
}

fn many_known<'a0, 'a1, 'a2, 'a3, 'a4, 'a5, 'a6, 'a7, 'a8, 'a9, 'a10, 'a11, 'a12, 'a13, 'a14, 'a15, 'a16, 'a17, 'a18, 'a19, 'a20, 'a21, 'a22, 'a23, 'a24, 'a25, 'a26, 'a27, 'a28, 'a29, 'a30, 'a31, 'a32, 'a33, 'a34, 'a35, 'a36, 'a37, 'a38, 'a39>(x0: &'a0 u32, x1: &'a1 u32, x2: &'a2 u32, x3: &'a3 u32, x4: &'a4 u32, x5: &'a5 u32, x6: &'a6 u32, x7: &'a7 u32, x8: &'a8 u32, x9: &'a9 u32, x10: &'a10 u32, x11: &'a11 u32, x12: &'a12 u32, x13: &'a13 u32, x14: &'a14 u32, x15: &'a15 u32, x16: &'a16 u32, x17: &'a17 u32, x18: &'a18 u32, x19: &'a19 u32, x20: &'a20 u32, x21: &'a21 u32, x22: &'a22 u32, x23: &'a23 u32, x24: &'a24 u32, x25: &'a25 u32, x26: &'a26 u32, x27: &'a27 u32, x28: &'a28 u32, x29: &'a29 u32, x30: &'a30 u32, x31: &'a31 u32, x32: &'a32 u32, x33: &'a33 u32, x34: &'a34 u32, x35: &'a35 u32, x36: &'a36 u32, x37: &'a37 u32, x38: &'a38 u32, x39: &'a39 u32) -> &'a33 u32 where 'a38: 'a5, 'a5: 'a33 {
    x38
}

fn many_wrong<'a0, 'a1, 'a2, 'a3, 'a4, 'a5, 'a6, 'a7, 'a8, 'a9, 'a10, 'a11, 'a12, 'a13, 'a14, 'a15, 'a16, 'a17, 'a18, 'a19, 'a20, 'a21, 'a22, 'a23, 'a24, 'a25, 'a26, 'a27, 'a28, 'a29, 'a30, 'a31, 'a32, 'a33, 'a34, 'a35, 'a36, 'a37, 'a38, 'a39>(x0: &'a0 u32, x1: &'a1 u32, x2: &'a2 u32, x3: &'a3 u32, x4: &'a4 u32, x5: &'a5 u32, x6: &'a6 u32, x7: &'a7 u32, x8: &'a8 u32, x9: &'a9 u32, x10: &'a10 u32, x11: &'a11 u32, x12: &'a12 u32, x13: &'a13 u32, x14: &'a14 u32, x15: &'a15 u32, x16: &'a16 u32, x17: &'a17 u32, x18: &'a18 u32, x19: &'a19 u32, x20: &'a20 u32, x21: &'a21 u32, x22: &'a22 u32, x23: &'a23 u32, x24: &'a24 u32, x25: &'a25 u32, x26: &'a26 u32, x27: &'a27 u32, x28: &'a28 u32, x29: &'a29 u32, x30: &'a30 u32, x31: &'a31 u32, x32: &'a32 u32, x33: &'a33 u32, x34: &'a34 u32, x35: &'a35 u32, x36: &'a36 u32, x37: &'a37 u32, x38: &'a38 u32, x39: &'a39 u32) -> &'a39 u32 {
    x38 //~ ERROR lifetime may not live long enough
}

/// The two are in different groups: `'a2` and `'a34` have the same bit.
fn many_same_bit<'a0, 'a1, 'a2, 'a3, 'a4, 'a5, 'a6, 'a7, 'a8, 'a9, 'a10, 'a11, 'a12, 'a13, 'a14, 'a15, 'a16, 'a17, 'a18, 'a19, 'a20, 'a21, 'a22, 'a23, 'a24, 'a25, 'a26, 'a27, 'a28, 'a29, 'a30, 'a31, 'a32, 'a33, 'a34, 'a35, 'a36, 'a37, 'a38, 'a39>(x0: &'a0 u32, x1: &'a1 u32, x2: &'a2 u32, x3: &'a3 u32, x4: &'a4 u32, x5: &'a5 u32, x6: &'a6 u32, x7: &'a7 u32, x8: &'a8 u32, x9: &'a9 u32, x10: &'a10 u32, x11: &'a11 u32, x12: &'a12 u32, x13: &'a13 u32, x14: &'a14 u32, x15: &'a15 u32, x16: &'a16 u32, x17: &'a17 u32, x18: &'a18 u32, x19: &'a19 u32, x20: &'a20 u32, x21: &'a21 u32, x22: &'a22 u32, x23: &'a23 u32, x24: &'a24 u32, x25: &'a25 u32, x26: &'a26 u32, x27: &'a27 u32, x28: &'a28 u32, x29: &'a29 u32, x30: &'a30 u32, x31: &'a31 u32, x32: &'a32 u32, x33: &'a33 u32, x34: &'a34 u32, x35: &'a35 u32, x36: &'a36 u32, x37: &'a37 u32, x38: &'a38 u32, x39: &'a39 u32) -> &'a34 u32 {
    x2 //~ ERROR lifetime may not live long enough
}

fn many_same_bit_back<'a0, 'a1, 'a2, 'a3, 'a4, 'a5, 'a6, 'a7, 'a8, 'a9, 'a10, 'a11, 'a12, 'a13, 'a14, 'a15, 'a16, 'a17, 'a18, 'a19, 'a20, 'a21, 'a22, 'a23, 'a24, 'a25, 'a26, 'a27, 'a28, 'a29, 'a30, 'a31, 'a32, 'a33, 'a34, 'a35, 'a36, 'a37, 'a38, 'a39>(x0: &'a0 u32, x1: &'a1 u32, x2: &'a2 u32, x3: &'a3 u32, x4: &'a4 u32, x5: &'a5 u32, x6: &'a6 u32, x7: &'a7 u32, x8: &'a8 u32, x9: &'a9 u32, x10: &'a10 u32, x11: &'a11 u32, x12: &'a12 u32, x13: &'a13 u32, x14: &'a14 u32, x15: &'a15 u32, x16: &'a16 u32, x17: &'a17 u32, x18: &'a18 u32, x19: &'a19 u32, x20: &'a20 u32, x21: &'a21 u32, x22: &'a22 u32, x23: &'a23 u32, x24: &'a24 u32, x25: &'a25 u32, x26: &'a26 u32, x27: &'a27 u32, x28: &'a28 u32, x29: &'a29 u32, x30: &'a30 u32, x31: &'a31 u32, x32: &'a32 u32, x33: &'a33 u32, x34: &'a34 u32, x35: &'a35 u32, x36: &'a36 u32, x37: &'a37 u32, x38: &'a38 u32, x39: &'a39 u32) -> &'a2 u32 {
    x34 //~ ERROR lifetime may not live long enough
}

fn many_loans<'a0, 'a1, 'a2, 'a3, 'a4, 'a5, 'a6, 'a7, 'a8, 'a9, 'a10, 'a11, 'a12, 'a13, 'a14, 'a15, 'a16, 'a17, 'a18, 'a19, 'a20, 'a21, 'a22, 'a23, 'a24, 'a25, 'a26, 'a27, 'a28, 'a29, 'a30, 'a31, 'a32, 'a33, 'a34, 'a35, 'a36, 'a37, 'a38, 'a39>(x0: &'a0 u32, x1: &'a1 u32, x2: &'a2 u32, x3: &'a3 u32, x4: &'a4 u32, x5: &'a5 u32, x6: &'a6 u32, x7: &'a7 u32, x8: &'a8 u32, x9: &'a9 u32, x10: &'a10 u32, x11: &'a11 u32, x12: &'a12 u32, x13: &'a13 u32, x14: &'a14 u32, x15: &'a15 u32, x16: &'a16 u32, x17: &'a17 u32, x18: &'a18 u32, x19: &'a19 u32, x20: &'a20 u32, x21: &'a21 u32, x22: &'a22 u32, x23: &'a23 u32, x24: &'a24 u32, x25: &'a25 u32, x26: &'a26 u32, x27: &'a27 u32, x28: &'a28 u32, x29: &'a29 u32, x30: &'a30 u32, x31: &'a31 u32, x32: &'a32 u32, x33: &'a33 u32, x34: &'a34 u32, x35: &'a35 u32, x36: &'a36 u32, x37: &'a37 u32, x38: &'a38 u32, x39: &'a39 u32) -> &'a39 u32 {
    let mut n = 1;
    let r = &n;
    n = 2; //~ ERROR cannot assign to `n` because it is borrowed
    drop(r);
    x39
}

fn many_escaping<'a0, 'a1, 'a2, 'a3, 'a4, 'a5, 'a6, 'a7, 'a8, 'a9, 'a10, 'a11, 'a12, 'a13, 'a14, 'a15, 'a16, 'a17, 'a18, 'a19, 'a20, 'a21, 'a22, 'a23, 'a24, 'a25, 'a26, 'a27, 'a28, 'a29, 'a30, 'a31, 'a32, 'a33, 'a34, 'a35, 'a36, 'a37, 'a38, 'a39>(x0: &'a0 u32, x1: &'a1 u32, x2: &'a2 u32, x3: &'a3 u32, x4: &'a4 u32, x5: &'a5 u32, x6: &'a6 u32, x7: &'a7 u32, x8: &'a8 u32, x9: &'a9 u32, x10: &'a10 u32, x11: &'a11 u32, x12: &'a12 u32, x13: &'a13 u32, x14: &'a14 u32, x15: &'a15 u32, x16: &'a16 u32, x17: &'a17 u32, x18: &'a18 u32, x19: &'a19 u32, x20: &'a20 u32, x21: &'a21 u32, x22: &'a22 u32, x23: &'a23 u32, x24: &'a24 u32, x25: &'a25 u32, x26: &'a26 u32, x27: &'a27 u32, x28: &'a28 u32, x29: &'a29 u32, x30: &'a30 u32, x31: &'a31 u32, x32: &'a32 u32, x33: &'a33 u32, x34: &'a34 u32, x35: &'a35 u32, x36: &'a36 u32, x37: &'a37 u32, x38: &'a38 u32, x39: &'a39 u32) -> &'a39 u32 {
    let n = 1;
    if *x39 == 0 { x39 } else { &n } //~ ERROR cannot return reference to local variable `n`
}

fn many_in_closure<'a0, 'a1, 'a2, 'a3, 'a4, 'a5, 'a6, 'a7, 'a8, 'a9, 'a10, 'a11, 'a12, 'a13, 'a14, 'a15, 'a16, 'a17, 'a18, 'a19, 'a20, 'a21, 'a22, 'a23, 'a24, 'a25, 'a26, 'a27, 'a28, 'a29, 'a30, 'a31, 'a32, 'a33, 'a34, 'a35, 'a36, 'a37, 'a38, 'a39>(x0: &'a0 u32, x1: &'a1 u32, x2: &'a2 u32, x3: &'a3 u32, x4: &'a4 u32, x5: &'a5 u32, x6: &'a6 u32, x7: &'a7 u32, x8: &'a8 u32, x9: &'a9 u32, x10: &'a10 u32, x11: &'a11 u32, x12: &'a12 u32, x13: &'a13 u32, x14: &'a14 u32, x15: &'a15 u32, x16: &'a16 u32, x17: &'a17 u32, x18: &'a18 u32, x19: &'a19 u32, x20: &'a20 u32, x21: &'a21 u32, x22: &'a22 u32, x23: &'a23 u32, x24: &'a24 u32, x25: &'a25 u32, x26: &'a26 u32, x27: &'a27 u32, x28: &'a28 u32, x29: &'a29 u32, x30: &'a30 u32, x31: &'a31 u32, x32: &'a32 u32, x33: &'a33 u32, x34: &'a34 u32, x35: &'a35 u32, x36: &'a36 u32, x37: &'a37 u32, x38: &'a38 u32, x39: &'a39 u32) -> &'a39 u32 where 'a3: 'a39 {
    let all = || (x0, x1, x2, x4, x5, x6, x7, x8, x9, x10, x11, x12);
    let more = || (x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24);
    let rest = || (x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36);
    let get = || -> &'a39 u32 { all(); more(); rest(); x3 };
    get()
}

fn many_in_closure_wrong<'a0, 'a1, 'a2, 'a3, 'a4, 'a5, 'a6, 'a7, 'a8, 'a9, 'a10, 'a11, 'a12, 'a13, 'a14, 'a15, 'a16, 'a17, 'a18, 'a19, 'a20, 'a21, 'a22, 'a23, 'a24, 'a25, 'a26, 'a27, 'a28, 'a29, 'a30, 'a31, 'a32, 'a33, 'a34, 'a35, 'a36, 'a37, 'a38, 'a39>(x0: &'a0 u32, x1: &'a1 u32, x2: &'a2 u32, x3: &'a3 u32, x4: &'a4 u32, x5: &'a5 u32, x6: &'a6 u32, x7: &'a7 u32, x8: &'a8 u32, x9: &'a9 u32, x10: &'a10 u32, x11: &'a11 u32, x12: &'a12 u32, x13: &'a13 u32, x14: &'a14 u32, x15: &'a15 u32, x16: &'a16 u32, x17: &'a17 u32, x18: &'a18 u32, x19: &'a19 u32, x20: &'a20 u32, x21: &'a21 u32, x22: &'a22 u32, x23: &'a23 u32, x24: &'a24 u32, x25: &'a25 u32, x26: &'a26 u32, x27: &'a27 u32, x28: &'a28 u32, x29: &'a29 u32, x30: &'a30 u32, x31: &'a31 u32, x32: &'a32 u32, x33: &'a33 u32, x34: &'a34 u32, x35: &'a35 u32, x36: &'a36 u32, x37: &'a37 u32, x38: &'a38 u32, x39: &'a39 u32) -> &'a39 u32 {
    let all = || (x0, x1, x2, x4, x5, x6, x7, x8, x9, x10, x11, x12);
    let more = || (x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24);
    let rest = || (x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36);
    let get = || -> &'a39 u32 { all(); more(); rest(); x3 }; //~ ERROR lifetime may not live long enough
    get()
}

fn many_only_polonius<'a0, 'a1, 'a2, 'a3, 'a4, 'a5, 'a6, 'a7, 'a8, 'a9, 'a10, 'a11, 'a12, 'a13, 'a14, 'a15, 'a16, 'a17, 'a18, 'a19, 'a20, 'a21, 'a22, 'a23, 'a24, 'a25, 'a26, 'a27, 'a28, 'a29, 'a30, 'a31, 'a32, 'a33, 'a34, 'a35, 'a36, 'a37, 'a38, 'a39>(x0: &'a0 u32, x1: &'a1 u32, x2: &'a2 u32, x3: &'a3 u32, x4: &'a4 u32, x5: &'a5 u32, x6: &'a6 u32, x7: &'a7 u32, x8: &'a8 u32, x9: &'a9 u32, x10: &'a10 u32, x11: &'a11 u32, x12: &'a12 u32, x13: &'a13 u32, x14: &'a14 u32, x15: &'a15 u32, x16: &'a16 u32, x17: &'a17 u32, x18: &'a18 u32, x19: &'a19 u32, x20: &'a20 u32, x21: &'a21 u32, x22: &'a22 u32, x23: &'a23 u32, x24: &'a24 u32, x25: &'a25 u32, x26: &'a26 u32, x27: &'a27 u32, x28: &'a28 u32, x29: &'a29 u32, x30: &'a30 u32, x31: &'a31 u32, x32: &'a32 u32, x33: &'a33 u32, x34: &'a34 u32, x35: &'a35 u32, x36: &'a36 u32, x37: &'a37 u32, x38: &'a38 u32, x39: &'a39 u32) {
    let c = || {
        let _: &'a0 u32 = x0;
        let mut p = x7;
        let _: &'a7 u32 = p;
        p = x39;
        let _: &'a39 u32 = p;
    };
    c();
}
