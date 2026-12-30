//@ edition: 2024
// A type has the bound that is needed only because its lifetime is one of the caller or `'static`, and it is that
// only in a branch that returns. If the checker forgets the reason in the other branch, it also forgets that `text`
// needs the borrow.
#![forbid(unsafe_code)]
#![allow(dead_code)]
use std::fmt::Display;
use std::marker::PhantomData;

/// Two of these with the same lifetime are possible only if the lifetimes are equal.
type Exactly<'r> = PhantomData<fn(&'r ()) -> &'r ()>;

trait Lend {
    type Item<'r>: Display
    where
        Self: 'r;
    fn lend<'r>(&'r mut self) -> Self::Item<'r>;
    fn change(&mut self);
}
/// Says that the item is one for `'r`, but only here.
fn is_for<'r, T: Lend>(_: &T::Item<'r>, _: Exactly<'r>) {}
fn leak<'x, T: Display + 'x>(value: T) -> &'x (dyn Display + 'x) {
    Box::leak(Box::new(value))
}

fn hide<'a: 'b, 'b>(x: &'a u8, _: &'b u8) -> (impl Display + 'a + 'b, &'a u8) {
    (x, x)
}
fn static_elsewhere(value: &'static mut u8, stop: bool) {
    let (hidden, borrow) = hide(&*value, &0);
    if stop {
        let _: &'static u8 = borrow;
        return;
    }
    let text = leak(hidden);
    *value = 2; //~ ERROR cannot assign to `*value` because it is borrowed
    println!("{text}");
}
fn returned_elsewhere<'c>(value: &'c mut u8, stop: bool) -> Option<&'c u8> {
    let (hidden, borrow) = hide(&*value, &0);
    if stop {
        return Some(borrow);
    }
    let text = leak(hidden);
    *value = 2; //~ ERROR cannot assign to `*value` because it is borrowed
    println!("{text}");
    None
}

// The caller knows the bound only for `'v`.
fn by_clause<'v, 'u, T: Lend>(t: &'v mut T, v: Exactly<'v>, stop: bool)
where
    T::Item<'v>: 'u,
{
    let item = t.lend();
    if stop {
        return is_for::<T>(&item, v);
    }
    let text: &'u (dyn Display + 'u) = leak(item);
    t.change(); //~ ERROR cannot borrow `*t` as mutable more than once at a time
    println!("{text}");
}

// In a closure. There rustc leaves it to the function around it to find the reason.
fn call<'v, 'u, T: Lend + 'v>(_: impl FnOnce(&'v mut T, Exactly<'v>, Exactly<'u>)) {}
fn outlives<'u>(_: &'u (dyn Display + 'u), _: Exactly<'u>) {}
fn in_closure<'v, 'u, T: Lend>(stop: bool)
where
    T: 'v,
    T::Item<'v>: 'u,
{
    call::<T>(|t: &'v mut T, v: Exactly<'v>, u: Exactly<'u>| {
        let item = t.lend();
        if stop {
            return is_for::<T>(&item, v);
        }
        let text = leak(item);
        outlives(text, u);
        t.change(); //~ ERROR cannot borrow `*t` as mutable more than once at a time
        println!("{text}");
    });
}

// Functions that return `impl Trait` and need the bound for it. Here an argument implies `I: 'p`.
trait Show<'p, I> {
    fn show(value: I) -> Box<dyn Display + 'p>;
}
impl<'p, I: Display + 'p> Show<'p, I> for () {
    fn show(value: I) -> Box<dyn Display + 'p> {
        Box::new(value)
    }
}
fn implied<'p, I: Display>(_: Exactly<'p>, _: Option<&'p I>) -> impl Show<'p, I> + use<'p, I> {}
fn show<'p, I, S: Show<'p, I>>(_: Option<S>, _: Exactly<'p>, value: I) -> Box<dyn Display + 'p> {
    S::show(value)
}
fn by_implied<'v, 'u, T: Lend>(t: &'v mut T, v: Exactly<'v>, u: Exactly<'u>, stop: bool)
where
    T::Item<'v>: 'u,
{
    let mut none = None;
    let item = t.lend();
    if stop {
        is_for::<T>(&item, v);
        none = Some(implied::<T::Item<'_>>(u, None));
        return;
    }
    let text = show(none, u, item);
    t.change(); //~ ERROR cannot borrow `*t` as mutable more than once at a time
    println!("{text}");
}

// The relation can also be between two lifetimes of the caller, and one of them hidden behind `T`. Without the
// first branch rustc would see that `'v` has to outlive `'w`.
fn both_in_type<'v, 'w>(value: &'v str, v: Exactly<'v>, stop: bool) -> Box<dyn Display + 'w> {
    let mut none = None;
    if stop {
        none = Some(implied_pair(PhantomData, v, None));
        return Box::new(0);
    }
    show(none, PhantomData, value) //~ ERROR lifetime may not live long enough
}
fn implied_pair<'a, 'p>(_: Exactly<'p>, _: Exactly<'a>, _: Option<&'p &'a str>) -> impl Show<'p, &'a str> + use<'a, 'p> {}

trait Has {
    type Assoc: Display;
}
fn implied_hidden<'p, T: Has>(_: Exactly<'p>, _: Option<&'p T::Assoc>) -> impl Show<'p, T::Assoc> + use<'p, T> {}
fn one_hidden<'v, 'w, T: Has<Assoc = &'v str>>(value: &'v str, stop: bool) -> Box<dyn Display + 'w> {
    let mut none = None;
    if stop {
        none = Some(implied_hidden::<T>(PhantomData, None));
        return Box::new(0);
    }
    show(none, PhantomData, value) //~ ERROR lifetime may not live long enough
}

// Here the function says itself what it needs.
trait Forever {
    fn forever(self) -> &'static str;
}
trait Pot<I> {
    fn put(&mut self, value: I);
    fn take(&mut self) -> &'static str;
}
impl<I: Forever> Pot<I> for Vec<&'static str> {
    fn put(&mut self, value: I) {
        self.push(value.forever());
    }
    fn take(&mut self) -> &'static str {
        self.pop().unwrap()
    }
}
fn pot<'r, 'p, T: Lend>(_: Exactly<'r>, _: &'p ()) -> impl Pot<T::Item<'r>> + 'p + use<'r, 'p, T>
where
    T: 'r,
    T::Item<'r>: Forever,
{
    Vec::new()
}
fn by_declared<'v, T: Lend>(t: &'v mut T, v: Exactly<'v>)
where
    T::Item<'v>: Forever,
{
    let mut pot = pot::<T>(v, &());
    pot.put(t.lend());
    let text = pot.take();
    drop(pot);
    t.change(); //~ ERROR cannot borrow `*t` as mutable more than once at a time
    println!("{text}");
}

// Without any value of the type.
trait Convert<I> {
    fn convert(value: I) -> &'static str;
}
impl<I: Forever> Convert<I> for () {
    fn convert(value: I) -> &'static str {
        value.forever()
    }
}
fn converter<'r, T: Lend>(_: Exactly<'r>) -> impl Convert<T::Item<'r>> + use<'r, T>
where
    T: 'r,
    T::Item<'r>: Forever,
{
}
fn convert<I, C: Convert<I>>(_: Option<C>, value: I) -> &'static str {
    C::convert(value)
}
fn without_value<'v, T: Lend>(t: &'v mut T, v: Exactly<'v>, stop: bool)
where
    T::Item<'v>: Forever,
{
    let mut none = None;
    if stop {
        none = Some(converter::<T>(v));
        return;
    }
    let text = convert(none, t.lend());
    t.change(); //~ ERROR cannot borrow `*t` as mutable more than once at a time
    println!("{text}");
}

fn main() {}
