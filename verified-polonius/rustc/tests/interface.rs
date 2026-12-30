//@ edition: 2024
// The value contains no borrow, but its bounds mention the lifetime.
#![forbid(unsafe_code)]
#![allow(dead_code)]

trait Convert<'b, 'c> {
    fn convert(&self, x: &'b u8) -> &'c u8;
}
struct Same;
impl<'b: 'c, 'c> Convert<'b, 'c> for Same {
    fn convert(&self, x: &'b u8) -> &'c u8 {
        x
    }
}
fn convert<'b, 'c>(_: &'c &'b ()) -> impl Convert<'b, 'c> + 'static {
    Same
}
fn check_static() {
    let same = convert(&&());
    let mut value = 1;
    let result = same.convert(&value);
    value = 2; //~ ERROR cannot assign to `value` because it is borrowed
    println!("{result}");
}

// The same with a bound that is not `'static`.
fn convert_ref<'a, 'b, 'c>(_: &'a (), _: &'c &'b ()) -> impl Convert<'b, 'c> + 'a {
    Same
}
fn check_ref(one: &()) {
    let same = convert_ref(one, &&());
    let mut value = 1;
    let result = same.convert(&value);
    value = 2; //~ ERROR cannot assign to `value` because it is borrowed
    println!("{result}");
}

// The mention is in the bounds of a hidden type inside of the hidden type.
fn convert_all<'b, 'c>(
    _: &'c &'b (),
) -> impl Iterator<Item = impl Convert<'b, 'c> + 'static> + 'static {
    [Same].into_iter()
}
fn check_inside() {
    let mut all = convert_all(&&());
    let mut value = 1;
    let result = all.next().unwrap().convert(&value);
    value = 2; //~ ERROR cannot assign to `value` because it is borrowed
    println!("{result}");
}

// A method returns something with the lifetime, and the caller knows its relation to `'b` only through a trait.
trait Produce<'a> {
    fn produce(self) -> &'a u8;
}
impl<'a> Produce<'a> for &'a u8 {
    fn produce(self) -> &'a u8 {
        self
    }
}
trait Outlives<'a, 'b> {
    fn shorten(x: &'a u8) -> impl Produce<'a> + 'b;
}
impl<'a: 'b, 'b> Outlives<'a, 'b> for () {
    fn shorten(x: &'a u8) -> impl Produce<'a> + 'b {
        x
    }
}
fn producer<'a, 'b>(x: &'a u8, _: &'b ()) -> impl Produce<'a> + 'b
where
    (): Outlives<'a, 'b>,
{
    <()>::shorten(x)
}
fn check_produce() {
    let mut value = 1;
    let result = producer(&value, &()).produce();
    value = 2; //~ ERROR cannot assign to `value` because it is borrowed
    println!("{result}");
}

// `'static` comes from a `where` clause, and the bound of an associated type mentions the lifetime.
trait Source {
    type Item<'x>: Produce<'x>;
    fn item<'x>(x: &'x u8) -> Self::Item<'x>;
}
fn check_source<S: Source>()
where
    for<'x> S::Item<'x>: 'static,
{
    let mut value = 1;
    let result = S::item(&value).produce();
    value = 2; //~ ERROR cannot assign to `value` because it is borrowed
    println!("{result}");
}

// Only a `where` clause mentions it.
trait Plain {
    type Item<'x>;
    fn item<'x>(x: &'x u8) -> Self::Item<'x>;
}
fn check_plain<P: Plain>()
where
    for<'x> P::Item<'x>: Produce<'x> + 'static,
{
    let mut value = 1;
    let result = P::item(&value).produce();
    value = 2; //~ ERROR cannot assign to `value` because it is borrowed
    println!("{result}");
}

// Only another function of the trait mentions it.
trait Pair {
    type Item<'x>: 'static;
    fn item<'x>(x: &'x u8) -> Self::Item<'x>;
    fn get<'x>(x: Self::Item<'x>) -> &'x u8;
}
fn check_pair<P: Pair>() {
    let mut value = 1;
    let item = P::item(&value);
    let result = P::get(item);
    value = 2; //~ ERROR cannot assign to `value` because it is borrowed
    println!("{result}");
}

// The bounds do not mention `'a`, but `'a` is equal to `'b`. What the closure does with `'b`, rustc tells the
// caller with `'a`.
trait ConvertOnce<'b, 'c> {
    fn convert_once(self, x: &'b u8) -> &'c u8;
}
impl<'b: 'c, 'c> ConvertOnce<'b, 'c> for Same {
    fn convert_once(self, x: &'b u8) -> &'c u8 {
        x
    }
}
fn convert_equal<'a: 'b, 'b: 'a, 'c>(_: &'c &'b (), _: &'a ()) -> impl ConvertOnce<'b, 'c> + 'static {
    Same
}
fn check_equal() {
    let same = (|it| it)(convert_equal(&&(), &()));
    let mut value = 1;
    let result = same.convert_once(&value);
    value = 2; //~ ERROR cannot assign to `value` because it is borrowed
    println!("{result}");
}

fn main() {}
