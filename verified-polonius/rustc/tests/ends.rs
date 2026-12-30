//@ edition: 2021
// When a function ends, its parameters and variables go away, so nothing may need a borrow of them any more. A
// `yield` is similar, because the coroutine can be moved or dropped while it waits. `rustc` asks today's borrow
// checker at these places, even with `-Zpolonius=legacy`. `vp-rustc` asks the verified one, as everywhere else.
#![feature(coroutine_trait, coroutines, explicit_tail_calls, stmt_expr_attributes, thread_local)]
#![allow(incomplete_features, unused)]
use std::cell::RefCell;
use std::fmt::Display;
use std::ops::Coroutine;
use std::rc::Rc;

struct Pair<'a>(&'a i32, i32);
struct Loud<'a>(&'a i32);
impl Drop for Loud<'_> {
    fn drop(&mut self) {
        println!("{}", self.0);
    }
}
fn same<'a>(r: &'a i32) -> &'a i32 {
    r
}
macro_rules! stop {
    () => {
        unsafe { std::arch::asm!("ud2", options(noreturn)) }
    };
}

// Correct: `p` borrows `x` only in the beginning. Today's borrow checker does not see that `p = r` ends this.

fn parameter<'a>(r: &'a i32, x: i32) -> &'a i32 {
    let mut p = &x;
    assert!(*p > 0);
    p = r;
    p
}

fn variable<'a>(r: &'a i32) -> &'a i32 {
    let x = 1;
    let mut p = &x;
    assert!(*p > 0);
    p = r;
    p
}

fn in_a_struct<'a>(r: &'a i32, x: i32) -> Pair<'a> {
    let mut p = Pair(&x, 1);
    assert!(*p.0 > 0);
    p = Pair(r, 2);
    p
}

fn through_a_call<'a>(r: &'a i32, x: i32) -> &'a i32 {
    let mut p = same(&x);
    assert!(*p > 0);
    p = same(r);
    p
}

fn on_each_path<'a>(r: &'a i32, s: &'a i32, x: i32) -> &'a i32 {
    let mut p = &x;
    if *p > 0 {
        p = r;
    } else {
        p = s;
    }
    p
}

fn after_a_loop<'a>(r: &'a i32, x: i32) -> &'a i32 {
    let mut p = r;
    loop {
        if *p == 7 {
            p = r;
            return p;
        }
        p = &x;
    }
}

fn when_unwinding<'a>(all: &mut Vec<&'a i32>, r: &'a i32, x: i32) -> ! {
    let mut p = &x;
    assert!(*p > 0);
    p = r;
    all.push(p);
    panic!()
}

fn in_a_closure<'a>(r: &'a i32) -> impl Fn(i32) -> &'a i32 {
    move |x| {
        let mut p = &x;
        assert!(*p > 0);
        p = r;
        p
    }
}

async fn in_a_future<'a>(r: &'a i32, x: i32) -> &'a i32 {
    let mut p = &x;
    assert!(*p > 0);
    p = r;
    p
}

fn in_a_hidden_type<'a>(r: &'a i32, x: i32) -> impl Fn() -> i32 + use<'a> {
    let mut p = &x;
    assert!(*p > 0);
    p = r;
    move || *p
}

fn at_a_yield<'a>(r: &'a i32) -> impl Coroutine<i32, Yield = (), Return = &'a i32> + use<'a> {
    #[coroutine]
    move |x: i32| {
        let mut p = &x;
        assert!(*p > 0);
        p = r;
        yield;
        p
    }
}

fn at_a_yield_in_a_loop<'a>(r: &'a i32) -> impl Coroutine<Yield = (), Return = ()> + use<'a> {
    #[coroutine]
    move || {
        let x = 1;
        let mut p = r;
        loop {
            yield;
            p = &x;
            assert!(*p > 0);
            p = r;
        }
    }
}

// This coroutine cannot be moved, and `p` is dropped before `x`.
fn at_a_yield_of_a_pinned_coroutine() -> impl Coroutine<Yield = (), Return = ()> {
    #[coroutine]
    static move || {
        let x = 1;
        let p = Loud(&x);
        yield;
        stop!()
    }
}

fn at_a_tail_call<'a>(r: &'a i32, x: i32) -> &'a i32 {
    let mut p = &x;
    if *p > 0 {
        p = r;
    } else {
        p = r;
    }
    become parameter(p, 1)
}

#[thread_local]
static OF_THREAD: i32 = 1;

fn of_the_thread<'a>(r: &'a i32) -> &'a i32 {
    let mut p = &OF_THREAD;
    assert!(*p > 0);
    p = r;
    p
}

// Wrong

fn parameter_returned<'a>(r: &'a i32, x: i32) -> &'a i32 {
    let mut p = r;
    assert!(*p > 0);
    p = &x;
    p //~ ERROR cannot return value referencing function parameter `x`
}

fn parameter_returned_at_once<'a>(x: i32) -> &'a i32 {
    &x //~ ERROR cannot return reference to function parameter `x`
}

fn variable_returned<'a>(r: &'a i32) -> &'a i32 {
    let x = 1;
    let mut p = r;
    assert!(*p > 0);
    p = &x;
    p //~ ERROR cannot return value referencing local variable `x`
}

fn returned_in_a_struct<'a>(r: &'a i32, x: i32) -> Pair<'a> {
    let mut p = Pair(r, 1);
    assert!(*p.0 > 0);
    p = Pair(&x, 2);
    p //~ ERROR cannot return value referencing function parameter `x`
}

fn variable_returned_in_a_struct<'a>(r: &'a i32) -> Pair<'a> {
    let x = 1;
    let mut p = Pair(r, 1);
    assert!(*p.0 > 0);
    p = Pair(&x, 2);
    p //~ ERROR cannot return value referencing local variable `x`
}

fn returned_through_a_call<'a>(r: &'a i32, x: i32) -> &'a i32 {
    let mut p = same(r);
    assert!(*p > 0);
    p = same(&x);
    p //~ ERROR cannot return value referencing function parameter `x`
}

fn variable_returned_through_a_call<'a>(r: &'a i32) -> &'a i32 {
    let x = 1;
    let mut p = same(r);
    assert!(*p > 0);
    p = same(&x);
    p //~ ERROR cannot return value referencing local variable `x`
}

fn part_returned<'a>(r: &'a i32, mut x: (i32, i32)) -> &'a mut i32 {
    &mut x.1 //~ ERROR cannot return reference to local data `x.1`
}

fn returned_on_one_path<'a>(r: &'a i32, x: i32) -> &'a i32 {
    let mut p = &x;
    if *p > 0 {
        p = r;
    }
    p //~ ERROR cannot return value referencing function parameter `x`
}

fn returned_after_a_loop<'a>(r: &'a i32, x: i32) -> &'a i32 {
    let mut p = r;
    loop {
        if *p == 7 {
            return p; //~ ERROR cannot return value referencing function parameter `x`
        }
        p = &x;
    }
}

fn stored<'a>(all: &mut Vec<&'a i32>, x: i32) {
    all.push(&x); //~ ERROR `x` does not live long enough
}

// These two only end by unwinding with the borrow. The caller may catch that, and look into `all`.
fn stored_before_unwinding<'a>(all: &mut Vec<&'a i32>, x: i32) -> ! {
    all.push(&x); //~ ERROR `x` does not live long enough
    panic!()
}

fn stored_before_unwinding_on_one_path<'a>(all: &mut Vec<&'a i32>, x: i32) {
    if x > 0 {
        all.push(&x); //~ ERROR `x` does not live long enough
        panic!()
    }
}

fn forever(x: i32) {
    let p: &'static i32 = &x; //~ ERROR `x` does not live long enough
}

fn returned_by_a_closure<'a>(r: &'a i32) -> impl Fn(i32) -> &'a i32 {
    move |x| {
        let mut p = r;
        assert!(*p > 0);
        p = &x;
        p //~ ERROR cannot return value referencing function parameter `x`
    }
}

async fn returned_by_a_future<'a>(r: &'a i32, x: i32) -> &'a i32 {
    let mut p = r;
    assert!(*p > 0);
    p = &x;
    p //~ ERROR cannot return value referencing local variable `x`
}

fn returned_in_a_hidden_type<'a>(r: &'a i32, x: i32) -> impl Fn() -> i32 + use<'a> {
    let mut p = r;
    assert!(*p > 0);
    p = &x; //~ ERROR `x` does not live long enough
    move || *p
}

fn needed_after_a_yield() -> impl Coroutine<Yield = (), Return = ()> {
    #[coroutine]
    move || {
        let x = 1;
        let p = &x; //~ ERROR borrow may still be in use when coroutine yields
        yield;
        assert!(*p > 0);
    }
}

fn needed_after_a_yield_on_one_path<'a>(r: &'a i32) -> impl Coroutine<i32, Yield = (), Return = ()> + use<'a> {
    #[coroutine]
    move |x: i32| {
        let mut p = r;
        if *p > 0 {
            p = &x; //~ ERROR borrow may still be in use when coroutine yields
        }
        yield;
        assert!(*p > 0);
    }
}

fn needed_after_a_yield_in_a_loop<'a>(r: &'a i32) -> impl Coroutine<Yield = (), Return = ()> + use<'a> {
    #[coroutine]
    move || {
        let x = 1;
        let mut p = r;
        loop {
            yield;
            assert!(*p > 0);
            p = &x; //~ ERROR borrow may still be in use when coroutine yields
        }
    }
}

// `p` is only used if the coroutine is dropped while it waits: `stop` does not even unwind. The official facts say
// nothing about this case.
fn needed_if_dropped() -> impl Coroutine<Yield = (), Return = ()> {
    #[coroutine]
    move || {
        let x = 1;
        let p = Loud(&x); //~ ERROR borrow may still be in use when coroutine yields
        yield;
        stop!()
    }
}

// Today's borrow checker misses this one, so the first versions of `vp-rustc` did, too. An item is `'static`, so today's
// borrow checker forgets the borrow where only the item is needed. But `p` has the lifetime of the borrow.
trait Store {
    type Item<'x>: 'static;
    fn put<'x>(x: &'x i32) -> Self::Item<'x>;
    fn get<'x>(item: Self::Item<'x>) -> &'x i32;
}
fn needed_after_a_yield_through_a_trait<S: Store>() -> impl Coroutine<Yield = (), Return = ()> {
    #[coroutine]
    move || {
        let x = 1;
        let p = S::get(S::put(&x)); //~ ERROR borrow may still be in use when coroutine yields
        yield;
        assert!(*p > 0);
    }
}

fn returned_by_a_coroutine<'a>() -> impl Coroutine<Yield = (), Return = &'a i32> {
    #[coroutine]
    move || {
        let x = 1;
        yield;
        &x //~ ERROR cannot return reference to local variable `x`
    }
}

// The official facts do not say that a function ends with `become`, too.
fn passed_to_a_tail_call<'a>(r: &'a i32, x: i32) -> &'a i32 {
    become parameter(&x, 1) //~ ERROR cannot return value referencing function parameter `x`
}

fn variable_passed_to_a_tail_call<'a>(r: &'a i32, x: i32) -> &'a i32 {
    let y = 1;
    become parameter(&y, 1) //~ ERROR cannot return value referencing local variable `y`
}

fn passed_to_a_tail_call_for_a_short_time(r: &i32, x: i32) -> i32 {
    fn read(r: &i32, _: i32) -> i32 {
        *r
    }
    become read(&x, 1) //~ ERROR `x` does not live long enough
}

// Nor do they say that a variable of the thread must not be borrowed for longer than the function.
fn borrow_of_the_thread(all: &mut Vec<&'static i32>) {
    all.push(&OF_THREAD); //~ ERROR thread-local variable borrowed past end of function
}

fn borrow_of_the_thread_before_unwinding<'a>(all: &mut Vec<&'a i32>) -> ! {
    all.push(&OF_THREAD); //~ ERROR thread-local variable borrowed past end of function
    panic!()
}

// In these three only the repaired facts say that the borrow is needed: see `interface.rs`, `hidden.rs` and
// `other.rs`. So `-Zpolonius=next` accepts them.
trait Convert<'b, 'c> {
    fn convert(&self, x: &'b i32) -> &'c i32;
}
struct Same;
impl<'b: 'c, 'c> Convert<'b, 'c> for Same {
    fn convert(&self, x: &'b i32) -> &'c i32 {
        x
    }
}
fn convert<'b, 'c>(_: &'c &'b ()) -> impl Convert<'b, 'c> + 'static {
    Same
}
fn returned_through_a_hidden_type<'a>(x: i32) -> &'a i32 {
    convert(&&()).convert(&x) //~ ERROR cannot return value referencing function parameter `x`
}

trait Swap: Sized {
    fn swap(self, other: Self);
}
impl<T> Swap for Rc<RefCell<T>> {
    fn swap(self, other: Self) {
        RefCell::swap(&self, &other);
    }
}
fn hide<'a: 'b, 'b>(x: Rc<RefCell<&'a i32>>, _: &'b ()) -> impl Swap + use<'a, 'b> + 'b {
    x
}
fn stored_through_a_hidden_type(all: Rc<RefCell<&i32>>, x: i32) {
    let short = Rc::new(RefCell::new(&x)); //~ ERROR `x` does not live long enough
    hide(all.clone(), &()).swap((|it| it)(hide(short, &())));
}

fn two_bounds<'a: 'b, 'b>(x: &'a i32, _: &'b i32) -> (impl Display + 'a + 'b, &'a i32) {
    (x, x)
}
fn leak<'x, T: Display + 'x>(value: T) -> &'x (dyn Display + 'x) {
    Box::leak(Box::new(value))
}
fn returned_with_two_bounds<'a>(r: &'a i32, x: i32) -> (&'a i32, &'a (dyn Display + 'a)) {
    let (hidden, mut p) = two_bounds(&x, &0);
    assert!(*p > 0);
    p = r;
    (p, leak(hidden)) //~ ERROR cannot return value referencing function parameter `x`
}

fn main() {}
