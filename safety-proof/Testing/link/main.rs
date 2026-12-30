//! Generic functions, which are used with different types. The program starts at `start`.
use slot::{Edit, Later, Slot, View};
use std::mem;

pub struct Pair<A, B> { a: A, b: B }

fn first<T>(a: T, _b: T) -> T { a }
fn longer<'a, T>(a: &'a T, b: &'a T, which: bool) -> &'a T { if which { a } else { b } }
fn swap<A, B>(p: Pair<A, B>) -> Pair<B, A> { Pair { a: p.b, b: p.a } }
fn store<'a, T>(s: &mut Slot<&'a T>, x: &'a T) { s.set(x) }
fn slot_of<T>(x: T) -> Slot<T> { let mut s = Slot::new(); s.set(x); s }
fn or<T>(s: Slot<T>, other: T) -> T { match s.into() { Some(x) => x, None => other } }
fn both<'a, T>(s: &'a Slot<T>, other: &'a T) -> &'a T {
    let v = View::new(s);
    match v.read() { Some(x) => longer(x, other, true), None => other }
}
fn twice<'a, 'b, T>(s: &'a mut Slot<&'b T>, x: &'b T, y: &'b T) -> &'a mut Slot<&'b T> {
    let mut e = Edit::new(s);
    e.write(x);
    e.write(first(y, x));
    e.done()
}
fn hold<'a, T: 'a>(x: T, y: &'a i32) -> (T, &'a i32) { (x, y) }
fn shorter<'a, 'b: 'a>(x: &'b i32, y: &'a i32, which: bool) -> &'a i32 { if which { x } else { y } }
pub struct Keep<'a, T> { all: &'a mut Slot<&'a T>, last: Option<&'a T> }
fn keep<'a, T>(k: &mut Keep<'a, T>, x: &'a T) { k.last = Some(x); k.all.set(x); }
fn deep<'a, T>(x: &'a &'a T) -> &'a T { *x }
fn count<T>(x: T, n: i32) -> T { if n > 0 { count(x, n - 1) } else { x } }
// `last` ends with a panic in `need`. After that each function that waits drops what it has.
fn need<T>(x: Option<T>) -> T { match x { Some(x) => x, None => panic!() } }
fn put_and_need<'a, T>(s: &mut Slot<&'a T>, x: &'a T, y: Option<Box<i32>>) -> Box<i32> {
    let kept = Box::new(0);
    s.set(x);
    first(need(y), kept)
}
fn last<'a, T>(s: &mut Slot<&'a T>, x: &'a T) {
    let old = Box::new(7);
    let new = put_and_need(s, x, None);
    let _ = *new + *old;
}

// Destructors. Each of these moves a number on, if it is the expected one. Otherwise the program hangs.
pub struct First<'a>(&'a mut i32);
impl Drop for First<'_> { fn drop(&mut self) { match *self.0 { 0 => *self.0 = 1, _ => loop {} } } }
pub struct Second<'a>(&'a mut i32, i32);
impl Drop for Second<'_> { fn drop(&mut self) { match *self.0 { 1 => *self.0 = 2, _ => loop {} } } }
pub struct Third<'a>(&'a mut i32, i32, i32);
impl Drop for Third<'_> { fn drop(&mut self) { match *self.0 { 2 => *self.0 = 3, _ => loop {} } } }
/// First its own code, with the parts still there, then that of the parts.
pub struct Outer<'a> { part: Box<Second<'a>>, more: Option<First<'a>> }
impl Drop for Outer<'_> { fn drop(&mut self) { match *self.part.0 { 0 => *self.part.0 = 1, _ => loop {} } } }
pub enum Some3<'a> { None, One(First<'a>), Two { x: i32, y: Box<Second<'a>> } }
/// The destructor of the first part panics. The other ones are dropped nevertheless.
pub struct Bad(Box<i32>, i32);
impl Drop for Bad { fn drop(&mut self) { panic!() } }
pub struct Mixed<'a> { a: Bad, b: Second<'a>, c: Slot<First<'a>> }

/// It has no destructor of its own, but its second part has one.
pub struct Plain<'a> { n: Box<i32>, g: First<'a> }

fn drop_first(_x: First<'_>) {}
fn drop_perhaps(_x: Option<First<'_>>) {}
fn drop_second(_x: Second<'_>) {}
fn drop_third(_x: Third<'_>) {}
fn drop_outer(_x: Outer<'_>) {}
fn drop_plain(_x: Plain<'_>) {}

fn take<T>(_x: T) {}
fn choose<T>(x: T, y: T, which: bool) -> T { if which { x } else { y } }
fn is(x: i32, n: i32) { match (x, n) { (0, 0) | (1, 1) | (2, 2) | (3, 3) => {} _ => loop {} } }
fn maybe(x: &mut i32, moved: bool) { let g = First(x); if moved { take(g) } }
/// Moved away as a whole, in part, or not at all.
fn moved(x: &mut i32, how: i32) {
    let p = Plain { n: Box::new(1), g: First(x) };
    match how { 0 => take(p), 1 => take(p.g), 2 => take(p.n), _ => {} }
}
fn one_of(e: Some3<'_>) { if let Some3::Two { x, .. } = e { is(x, 3) } }
fn replaced<'a>(mut a: Third<'a>, b: Third<'a>) { a = b; let _ = a.1; }
/// Panics in the middle of a drop.
fn worst(x: &mut i32, y: &mut i32) {
    let mut s = Slot::new();
    s.set(First(y));
    let _m = Mixed { a: Bad(Box::new(1), 1), b: Second(x, 0), c: s };
}
fn worse(x: &mut i32, y: &mut i32) {
    let c = Third(&mut *x, 0, 0);
    worst(&mut *c.0, y);
}

fn destructors() {
    let mut x = 0;
    maybe(&mut x, true);
    is(x, 1);
    x = 0;
    maybe(&mut x, false);
    is(x, 1);
    x = 0;
    moved(&mut x, 0);
    is(x, 1);
    x = 0;
    moved(&mut x, 1);
    is(x, 1);
    x = 0;
    moved(&mut x, 2);
    is(x, 1);
    x = 0;
    moved(&mut x, 3);
    is(x, 1);
    take(slot_of(Second(&mut x, 0)));
    is(x, 2);
    let mut y = 2;
    replaced(Third(&mut x, 0, 0), Third(&mut y, 0, 0));
    is(x, y);
    let (mut a, mut b) = (0, 0);
    { let _o = Outer { part: Box::new(Second(&mut a, 0)), more: Some(First(&mut b)) }; }
    is(a, 2);
    is(b, 1);
    one_of(Some3::Two { x: 3, y: Box::new(Second(&mut b, 0)) });
    is(b, 2);
    one_of(Some3::None);
    b = 0;
    one_of(Some3::One(First(&mut b)));
    is(b, 1);
    let l = Later::new(&mut b, 3);
    take(count(slot_of(l), 1));
    is(b, 3);
    let (mut c, mut d) = (0, 0);
    take(choose(First(&mut c), First(&mut d), true));
    is(c, 1);
    is(d, 1);
}

// Types that contain themselves.
pub struct List<T>(Option<Box<Node<T>>>);
pub struct Node<T> { item: T, next: List<T> }
pub enum Tree<T> { Leaf(T), Fork(Box<Tree<T>>, Box<Tree<T>>) }
/// The functions that wait, each with a reference to the one before.
pub struct Frame<'a> { up: Option<&'a Frame<'a>>, n: i32 }

// rustc writes such functions for the drop of a value of these types: they drop the parts. The drop of a variable does the same,
// if the function moves a part of it away somewhere.
fn drop_list<T>(x: List<T>) { if false { let _part = x.0; loop {} } }
fn drop_node<T>(x: Node<T>) { if false { let _part = x.next; loop {} } }
fn drop_tree<T>(x: Tree<T>) { if false { if let Tree::Leaf(_part) = x { loop {} } } }

fn push<T>(l: List<T>, item: T) -> List<T> { List(Some(Box::new(Node { item, next: l }))) }
fn end<T>(l: &mut List<T>) -> &mut List<T> { match l.0 { None => l, Some(ref mut n) => end(&mut n.next) } }
/// The number of the item is the length of another list. (What `i - 1` is, the model does not say.)
fn at<'a, T, U>(l: &'a List<T>, i: &List<U>, other: &'a T) -> &'a T {
    match (&l.0, &i.0) { (None, _) => other, (Some(n), None) => &n.item, (Some(n), Some(i)) => at(&n.next, &i.next, other) }
}
fn reversed<T>(l: List<T>, done: List<T>) -> List<T> {
    match l.0 { None => done, Some(n) => { let Node { item, next } = *n; reversed(next, push(done, item)) } }
}
/// Drops the first item.
fn rest<T>(l: List<T>) -> List<T> { match l.0 { None => List(None), Some(n) => n.next } }
fn leftmost<T>(t: &mut Tree<T>) -> &mut T { match t { Tree::Leaf(x) => x, Tree::Fork(l, _) => leftmost(l) } }
fn flip<T>(t: Tree<T>) -> Tree<T> {
    match t { Tree::Leaf(x) => Tree::Leaf(x), Tree::Fork(l, r) => Tree::Fork(Box::new(flip(*r)), Box::new(flip(*l))) }
}
fn outermost(f: &Frame<'_>) -> i32 { match f.up { Some(g) => outermost(g), None => f.n } }
fn down(up: Option<&Frame<'_>>, n: i32) -> i32 {
    let f = Frame { up, n };
    match n { 3 => down(Some(&f), 2), 2 => down(Some(&f), 1), _ => outermost(&f) }
}

fn lists() {
    let (mut a, mut b, mut c, mut d) = (0, 0, 0, 0);
    let l = push(push(push(List(None), First(&mut a)), First(&mut b)), First(&mut c));
    let mut l = rest(l);
    *end(&mut l) = push(List(None), First(&mut d));
    take(reversed(l, List(None)));
    is(a, 1);
    is(b, 1);
    is(c, 1);
    is(d, 1);
    let (x, y, z) = (0, 1, 2);
    let l = push(push(List(None), &x), &y);
    let one = push(List(None), 5);
    is(**at(&l, &one, &&z), 0);
    is(**at(&l, &rest(one), &&z), 1);
    is(**at(&l, &push(push(List(None), 5), 5), &&z), 2);
    let (mut a, mut b) = (0, 0);
    {
        let mut t = Tree::Fork(Box::new(Tree::Leaf(Some(First(&mut a)))), Box::new(Tree::Leaf(None)));
        t = flip(t);
        *leftmost(&mut t) = Some(First(&mut b));
    }
    is(a, 1);
    is(b, 1);
    is(down(None, 3), 3);
}

// Functions of the standard library that move a value out from behind a reference. What they do is in Safety/Library.lean.
fn default_number() -> i32 { 0 }
fn default_perhaps<T>() -> Option<T> { None }

fn pop<T>(l: &mut List<T>) -> Option<T> {
    match l.0.take() { None => None, Some(n) => { let Node { item, next } = *n; *l = next; Some(item) } }
}
/// Turns the list around. It keeps the nodes.
fn reverse<T>(l: &mut List<T>) {
    let mut done = None;
    let mut rest = l.0.take();
    while let Some(mut n) = rest {
        rest = mem::replace(&mut n.next.0, done);
        done = Some(n);
    }
    l.0 = done;
}
fn mirror<T>(t: &mut Tree<T>) { if let Tree::Fork(l, r) = t { mem::swap(l, r); mirror(l); mirror(r); } }
fn has(x: Option<&i32>, n: i32) { match x { Some(x) => is(*x, n), None => loop {} } }
fn empty<T>(x: Option<T>) { if let Some(_) = x { loop {} } }

fn exchanges() {
    let (zero, one, two) = (0, 1, 2);
    let (mut p, mut q) = (&one, &two);
    mem::swap(&mut p, &mut q);
    is(*p, 2);
    is(*q, 1);
    is(*mem::replace(&mut p, &zero), 2);
    is(*p, 0);
    let mut n = 3;
    is(mem::take(&mut n), 3);
    is(n, 0);
    let mut o = Some(p);
    has(o.replace(q), 0);
    has(o.take(), 1);
    empty(o.take());
    empty(o.replace(p));
    has(mem::take(&mut o), 0);
    empty(o);
    // each value is dropped once, wherever it is
    let (mut a, mut b, mut c) = (0, 0, 0);
    {
        let mut x = First(&mut a);
        let mut y = Some(First(&mut b));
        take(mem::replace(&mut x, First(&mut c)));
        if let Some(y) = &mut y { mem::swap(&mut x, y) }
        take(y.take());
    }
    is(a, 1);
    is(b, 1);
    is(c, 1);
    let mut l = push(push(push(List(None), &zero), &one), &two);
    reverse(&mut l);
    has(pop(&mut l), 0);
    has(pop(&mut l), 1);
    has(pop(&mut l), 2);
    empty(pop(&mut l));
    let mut t = Tree::Fork(Box::new(Tree::Leaf(&zero)), Box::new(Tree::Fork(Box::new(Tree::Leaf(&one)), Box::new(Tree::Leaf(&two)))));
    mirror(&mut t);
    is(**leftmost(&mut t), 2);
}

/// Has no default value.
pub struct Fussy<'a>(First<'a>, i32, i32);
impl Default for Fussy<'_> { fn default() -> Self { panic!() } }
fn default_fussy<'a>() -> Fussy<'a> { panic!() }
fn drop_fussy(_x: Fussy<'_>) {}
fn fussy(x: &mut i32) {
    let mut f = Fussy(First(x), 0, 0);
    let _ = mem::take(&mut f);
}

pub fn start() {
    destructors();
    lists();
    exchanges();
    let x = 1;
    let b = Box::new(2);
    let c = Box::new(3);
    let r = first(&x, &*b);
    let mut s = Slot::new();
    store(&mut s, longer(r, &x, x == 1));
    let t = twice(&mut s, &*c, r);
    if let Some(y) = t.get_mut() { *y = &x; }
    let z = **both(&s, &r) + 1;
    let p = swap(Pair { a: or(s, r), b: slot_of(Box::new(z)) });
    let nested = slot_of(slot_of(p.b));
    if let Some(n) = View::new(&nested).read() { if let Some(n) = n.get() { let _ = **n + 1; } }
    let mut boxed = or(p.a, c);
    *boxed = 5;
    let q = swap(Pair { a: &mut boxed, b: x });
    **q.b = 6;
    let (h, i) = hold(&r, shorter(&x, &z, x == 1));
    let j = longer(h, first(&r, &i), x == 2);
    let mut all = Slot::new();
    let mut k = Keep { all: &mut all, last: None };
    keep(&mut k, deep(&j));
    if let Some(l) = k.last { let _ = **l + *count(*l, 0); }
    let d = Box::new(8);
    let mut used = Slot::new();
    used.set(&x);
    last(&mut used, &*d);
}

/// Another start. A destructor panics, all other ones run nevertheless, and find what they expect.
pub fn other() {
    let (mut x, mut y) = (1, 0);
    let g = Second(&mut y, 0);
    worse(&mut x, &mut *g.0);
}

/// A third start. `mem::take` panics before it has moved anything, so the old value is still there, and is dropped.
pub fn third() {
    let mut x = 0;
    let g = Second(&mut x, 0);
    fussy(&mut *g.0);
}
