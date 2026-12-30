//@ edition: 2021
// Some accesses are no conflict with a borrow, although it is still needed: what `&mut` for a method call
// reserves before the arguments are there, and moves out of what a `match` looks at. The facts leave these out.
// The conflicts that come later must still be found.
#![feature(reborrow)]
#![allow(unused)]
use std::marker::{PhantomData, Reborrow};

// `push` gets its `&mut` only after `shared` was used for the last time.
fn reserve_while_shared(v: &mut Vec<usize>) {
    let shared = &*v;
    v.push(shared.len());
}

fn call_while_shared(v: &mut Vec<usize>) {
    let shared = &*v;
    v.push(shared.len()); //~ ERROR cannot borrow `*v` as mutable because it is also borrowed as immutable
    shared.len();
}

// `last` is not needed any more when `push` gets its `&mut`, and after that there is another one.
fn reserve_in_loop(v: &mut Vec<usize>) {
    let mut last = &0;
    for i in 0..3 {
        v.push(*last);
        last = &v[i];
    }
}

fn call_in_loop(v: &mut Vec<usize>) -> usize {
    let mut last = &0;
    for i in 0..3 {
        v.push(*last); //~ ERROR cannot borrow `*v` as mutable because it is also borrowed as immutable
        if i == 1 {
            last = &v[i];
        }
    }
    *last
}

fn call_while_shared_elsewhere<'a>(v: &'a mut Vec<usize>, w: &mut Vec<&'a usize>) {
    w.push(&v[0]);
    v.push(w.len()); //~ ERROR cannot borrow `*v` as mutable because it is also borrowed as immutable
}

fn reserve_while_mutable(v: &mut Vec<usize>) {
    let first = &mut v[0];
    v.push({ //~ ERROR cannot borrow `*v` as mutable more than once at a time
        *first = 1;
        2
    });
}

fn change_while_reserved(v: &mut Vec<usize>) {
    v.push({
        v.clear(); //~ ERROR cannot borrow `*v` as mutable more than once at a time
        2
    });
}

fn move_in_match(x: Option<String>) -> usize {
    match x {
        Some(ref text) if text.len() > 1 => text.len(),
        Some(_) => x.unwrap().len(),
        None => 0,
    }
}

fn move_in_match_while_shared(x: Option<String>) -> usize {
    match x {
        Some(ref text) => {
            drop(x); //~ ERROR cannot move out of `x` because it is borrowed
            text.len()
        }
        None => 0,
    }
}

fn assign_in_guard(mut x: Option<String>) -> usize {
    match x {
        None => 0,
        Some(_) if { x = None; false } => 1, //~ ERROR cannot assign `x` in match guard
        Some(text) => text.len(),
    }
}

// With the unfinished feature `reborrow`, `a` gets a mutable borrow at once. It is not reserved first.
struct Marker<'a>(PhantomData<&'a ()>);
impl<'a> Reborrow for Marker<'a> {}
fn pass(_: Marker<'_>) {}
fn reborrow_while_shared() {
    let a = Marker(PhantomData);
    let b = &a;
    pass(a); //~ ERROR cannot borrow `a` as mutable because it is also borrowed as immutable
    let _ = b;
}

fn main() {}
