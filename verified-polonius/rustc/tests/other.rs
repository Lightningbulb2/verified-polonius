//@ edition: 2024
// Other mistakes in the facts than for the lifetimes that hidden types need.
#![allow(dead_code)]
use std::arch::asm;
use std::fmt::Display;

// rust-lang/rust#161471: `'b` outlives every `'x`, so it must be `'static`. The facts did not say so.
type Any<'a, 'b> = for<'x> fn(&'a mut &'b u8, &'x ()) -> &'x u8;
fn read<'a, 'b>(x: &'a mut &'b u8, _: &()) -> &'b u8 {
    *x
}
fn check_higher_ranked(value: &'static mut u8, last: bool) {
    let borrow: &mut &u8 = Box::leak(Box::new(&*value));
    let result = (read as Any)(borrow, &());
    if last {
        let _: &mut &'static u8 = borrow;
    } else {
        *value = 2; //~ ERROR cannot assign to `*value` because it is borrowed
        println!("{result}");
    }
}

// rust-lang/rust#160599: assigning to `pair.1` does not end the borrow of `pair.0` that holds the `match`
// together.
fn check_match() {
    let mut first = (Some(&1), 0);
    let mut second = (None::<&u8>, 0);
    let mut pair = &mut first;
    match pair.0 {
        Some(_) if { pair.1 = 1; pair = &mut second; false } => {} //~ ERROR cannot assign `pair` in match guard
        Some(x) => println!("{x}"),
        None => {}
    }
}

// rust-lang/rust#167629: rustc does not connect what goes into `asm!` with what comes out. This crashed.
fn check_asm() {
    let mut value = 1;
    let borrow = &value;
    let mut pointer = &raw const borrow;
    let change = &mut value; //~ ERROR cannot borrow `value` as mutable because it is also borrowed as immutable
    unsafe { asm!("/* {0} */", inout(reg) pointer) };
    *change = 2;
    _ = pointer;
}

// The destructor of `show` uses the borrow at the end, so it lasts until then. The facts left this out for a
// variable whose borrows also go to the caller, here with `seen`.
struct Show<'a>(&'a str);
impl Drop for Show<'_> {
    fn drop(&mut self) {
        println!("{}", self.0);
    }
}
fn check_destructor<'a>(text: &'a mut String, seen: &mut Vec<&'a str>) {
    let mut show = Show("");
    seen.push(show.0);
    show = Show(text);
    *text = String::new(); //~ ERROR cannot assign to `*text` because it is borrowed
}

// rust-lang/rust#163417: `Hidden: 'x` holds if `'a: 'x` or if `'b: 'x`. rustc does not decide, but checks in
// the end whether one of them holds. The facts said nothing, so `text` seemed to borrow nothing.
fn hide<'a: 'b, 'b>(x: &'a u8, _: &'b u8) -> (impl Display + 'a + 'b, &'a u8) {
    (x, x)
}
fn leak<'x, T: Display + 'x>(value: T) -> &'x (dyn Display + 'x) {
    Box::leak(Box::new(value))
}
fn check_two_bounds(stop: bool, done: bool) {
    let mut value = 1;
    let mut keep: &u8 = &7;
    while !done {
        let (hidden, borrow) = hide(&value, &0);
        if stop {
            keep = borrow;
            break;
        }
        let text = leak(hidden);
        value = 2; //~ ERROR cannot assign to `value` because it is borrowed
        println!("{text}");
    }
    println!("{keep}");
}

// The same with an associated type, and a borrow that has to be `'static` if the function stops.
trait Lend {
    type Item<'x>: Display
    where
        Self: 'x;
    fn lend(&self) -> (Self::Item<'_>, &u8);
}
fn check_associated_type<T: Lend + Default>(value: &'static mut T, stop: bool)
where
    for<'x> T::Item<'x>: 'x,
{
    let (item, borrow) = value.lend();
    if stop {
        let _: &'static u8 = borrow;
        return;
    }
    let text = leak(item);
    *value = T::default(); //~ ERROR cannot assign to `*value` because it is borrowed
    println!("{text}");
}

// rust-lang/rust#167852: `shortener` may rely on its argument, which says that `T` outlives `'a`. rustc checks
// that where the function is called, but the type of the result can appear again elsewhere.
trait Shorten<'a, T> {
    fn shorten(value: T) -> &'a (dyn Display + 'a);
}
impl<'a, T: Display + 'a> Shorten<'a, T> for () {
    fn shorten(value: T) -> &'a (dyn Display + 'a) {
        leak(value)
    }
}
fn shorten<'a, T, S: Shorten<'a, T>>(_: Option<S>, value: T) -> &'a (dyn Display + 'a) {
    S::shorten(value)
}
fn shortener<'a, T: Display>(_: Option<&'a T>) -> impl Shorten<'a, T> {}
fn check_signature(never: bool) {
    let mut value = 1;
    let mut link = None;
    if never {
        link = Some(shortener(None));
    }
    link = None;
    let text = shorten(link, &value);
    value = 2; //~ ERROR cannot assign to `value` because it is borrowed
    println!("{text}");
}

// The same with a method of a trait,
trait Shortener<T> {
    fn shortener<'a>(_: Option<&'a T>) -> impl Shorten<'a, T>;
}
fn check_signature_of_method<M: for<'r> Shortener<&'r u8>>(never: bool) {
    let mut value = 1;
    let mut link = None;
    if never {
        link = Some(M::shortener(None));
    }
    link = None;
    let text = shorten(link, &value);
    value = 2; //~ ERROR cannot assign to `value` because it is borrowed
    println!("{text}");
}

// when the signature says that `T` outlives `'static`,
struct Static<T: 'static>(T);
fn shortener_by_reference<T: Display>(_: Option<&'static T>) -> impl Shorten<'static, T> {}
fn shortener_by_struct<T: Display>(_: Option<Static<T>>) -> impl Shorten<'static, T> {}
fn check_signature_with_static(value: &'static mut u8, other: &'static mut u8, never: bool) {
    let mut link = None;
    if never {
        link = Some(shortener_by_reference(None));
    }
    link = None;
    let text = shorten(link, &*value);
    *value = 2; //~ ERROR cannot assign to `*value` because it is borrowed
    println!("{text}");

    let mut link = None;
    if never {
        link = Some(shortener_by_struct(None));
    }
    link = None;
    let text = shorten(link, &*other);
    *other = 2; //~ ERROR cannot assign to `*other` because it is borrowed
    println!("{text}");
}

// and with two possible reasons why `T` outlives `'a`.
fn check_signature_and_two_bounds(never: bool, stop: bool, done: bool) {
    let mut value = 1;
    let mut keep: &u8 = &7;
    while !done {
        let (hidden, borrow) = hide(&value, &0);
        if stop {
            keep = borrow;
            break;
        }
        let mut link = None;
        if never {
            link = Some(shortener(None));
        }
        link = None;
        let text = shorten(link, hidden);
        value = 2; //~ ERROR cannot assign to `value` because it is borrowed
        println!("{text}");
    }
    println!("{keep}");
}

fn main() {}
