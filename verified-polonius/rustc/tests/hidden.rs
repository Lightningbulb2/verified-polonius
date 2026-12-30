//@ edition: 2024
// `swap` exchanges the contents of two values of the same hidden type, so `long` receives a borrow of
// `value`. The checker misses that if it forgets where the first hidden type came from.
#![forbid(unsafe_code)]
#![allow(dead_code)]
use std::cell::RefCell;
use std::rc::Rc;

trait Swap: Sized {
    fn swap(self, other: Self);
}
impl<T> Swap for Rc<RefCell<T>> {
    fn swap(self, other: Self) {
        RefCell::swap(&self, &other);
    }
}
type Cell<'a> = Rc<RefCell<&'a u8>>;
fn new(x: &u8) -> Cell<'_> {
    Rc::new(RefCell::new(x))
}

macro_rules! check {
    ($name:ident, |$x:ident| $hide:expr) => {
        fn $name() {
            let long = new(&1);
            let mut value = 2;
            let short = new(&value);
            ({ let $x = long.clone(); $hide }).swap((|it| it)({ let $x = short; $hide }));
            value = 3;
            println!("{}", long.borrow());
        }
    };
}

// `'a: 'b` is written down.
fn declared<'a: 'b, 'b>(x: Cell<'a>, _: &'b ()) -> impl Swap + 'b {
    x
}
check!(check_declared, |x| declared(x, &())); //~ ERROR cannot assign to `value` because it is borrowed

// `T: 'b` is written down.
fn declared_type<'b, T: Swap + 'b>(x: T, _: &'b ()) -> impl Swap + 'b {
    x
}
check!(check_declared_type, |x| declared_type(x, &())); //~ ERROR cannot assign to `value` because it is borrowed

// Only the type of an argument says it.
fn implied<'a, 'b>(x: Cell<'a>, _: &'b &'a ()) -> impl Swap + 'b {
    x
}
check!(check_implied, |x| implied(x, &&())); //~ ERROR cannot assign to `value` because it is borrowed

// The same inside of another type.
fn implied_inside<'a, 'b>(x: Cell<'a>, _: Option<Vec<(u8, [&'b [&'a ()]; 1])>>) -> impl Swap + 'b {
    x
}
check!(check_implied_inside, |x| implied_inside(x, None)); //~ ERROR cannot assign to `value` because it is borrowed

// The definition of a type says it.
struct Longer<'a: 'b, 'b>(Option<(&'a (), &'b ())>);
fn by_definition<'a, 'b>(x: Cell<'a>, _: Longer<'a, 'b>) -> impl Swap + 'b {
    x
}
check!(check_by_definition, |x| by_definition(x, Longer(None))); //~ ERROR cannot assign to `value` because it is borrowed

// The fields of a type say it.
struct Fields<'b, T>(Option<&'b T>);
fn by_fields<'b, T: Swap>(x: T, _: Fields<'b, T>) -> impl Swap + 'b {
    x
}
check!(check_by_fields, |x| by_fields(x, Fields(None))); //~ ERROR cannot assign to `value` because it is borrowed

// In two steps.
fn two_steps<'a, 'm, 'b>(x: Cell<'a>, _: &'m &'a (), _: &'b &'m ()) -> impl Swap + 'b {
    x
}
check!(check_two_steps, |x| two_steps(x, &&(), &&())); //~ ERROR cannot assign to `value` because it is borrowed

// The lifetimes are equal.
fn equal<'a, 'm, 'b>(x: Cell<'a>, _: &'m &'a (), _: &'b &'m (), _: &'a &'b ()) -> impl Swap + 'b {
    x
}
check!(check_equal, |x| equal(x, &&(), &&(), &&())); //~ ERROR cannot assign to `value` because it is borrowed

// The head of the `impl` says it.
struct Header<'a, 'b>(Cell<'a>, &'b &'a ());
impl<'a, 'b> Header<'a, 'b> {
    fn hide(self) -> impl Swap + 'b {
        self.0
    }
}
check!(check_header, |x| Header(x, &&()).hide()); //~ ERROR cannot assign to `value` because it is borrowed

// The head of an `impl` of a trait says it.
trait Hide<'b> {
    fn hide(self) -> impl Swap + 'b;
}
impl<'a, 'b> Hide<'b> for Header<'a, 'b> {
    fn hide(self) -> impl Swap + 'b {
        self.0
    }
}
check!(check_header_of_trait, |x| Hide::hide(Header(x, &&()))); //~ ERROR cannot assign to `value` because it is borrowed

// Only the `impl` of a trait says it.
trait Shorten<'a, 'b> {
    fn shorten(x: Cell<'a>) -> impl Swap + 'b;
}
impl<'a: 'b, 'b> Shorten<'a, 'b> for () {
    fn shorten(x: Cell<'a>) -> impl Swap + 'b {
        x
    }
}
fn by_trait<'a, 'b, S: Shorten<'a, 'b>>(_: S, x: Cell<'a>) -> impl Swap + 'b {
    S::shorten(x)
}
check!(check_by_trait, |x| by_trait((), x)); //~ ERROR cannot assign to `value` because it is borrowed

// The same, and the caller does not know the `impl`.
trait Shorter<'a, 'b> {
    type Out: Swap + 'b;
    fn shorten(x: Cell<'a>) -> Self::Out;
}
fn check_by_unknown<S: for<'a, 'b> Shorter<'a, 'b>>() {
    let long = new(&1);
    let mut value = 2;
    let short = new(&value);
    S::shorten(long.clone()).swap((|it| it)(S::shorten(short)));
    value = 3; //~ ERROR cannot assign to `value` because it is borrowed
    println!("{}", long.borrow());
}

// The outer type contains another hidden type.
fn nested<'a: 'b, 'b>(x: Cell<'a>, y: &'b ()) -> impl Swap + 'b {
    declared(x, y)
}
check!(check_nested, |x| nested(x, &())); //~ ERROR cannot assign to `value` because it is borrowed

// The value cannot use `'c`, but `'c` is equal to `'a`.
fn equal_to_captured<'c: 'a, 'a: 'c>(x: Cell<'a>, _: &'c ()) -> impl Swap + use<'a> {
    x
}
check!(check_equal_to_captured, |x| equal_to_captured(x, &())); //~ ERROR cannot assign to `value` because it is borrowed

fn main() {}
