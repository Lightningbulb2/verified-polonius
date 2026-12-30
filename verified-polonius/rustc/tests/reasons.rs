//@ edition: 2024
// Mistakes about lifetimes that follow from a relation without a constraint. The message must name another
// mistake then: one that a constraint explains.
#![forbid(unsafe_code)]
#![allow(dead_code)]
use std::cell::Cell;

trait Extra<'s> {
    type Context: 's;
}
struct Input<'s, 'p, E: Extra<'s>>(Cell<&'s ()>, &'p E::Context);
fn parse<'s, E: Extra<'s>>(_: &'s u8, _: &mut Input<'s, '_, E>) {}
fn make<T>() -> T {
    loop {}
}

// `'a: 's` is missing. Then `'a: 'p` is, too, but there is no constraint for that.
fn function<'a, 's: 'p, 'p, E: Extra<'s>>(x: &'a u8, input: &mut Input<'s, 'p, E>) {
    parse(x, input); //~ ERROR lifetime may not live long enough
}
fn correct_function<'a: 's, 's: 'p, 'p, E: Extra<'s>>(x: &'a u8, input: &mut Input<'s, 'p, E>) {
    parse(x, input);
}

fn two_mistakes<'a, 'b, 's: 'p, 'p, E: Extra<'s>>(x: &'a u8, y: &'b u8, input: &mut Input<'s, 'p, E>) {
    parse(x, input); //~ ERROR lifetime may not live long enough
    parse(y, input); //~ ERROR lifetime may not live long enough
}

fn returned<'a, 's: 'p, 'p: 'q, 'q, E: Extra<'s>>(x: &'a u8, input: &mut Input<'s, 'p, E>) -> &'q u8 {
    parse(x, input); //~ ERROR lifetime may not live long enough
    x //~ ERROR lifetime may not live long enough
}

// A closure passes such a mistake on to its creator.
fn closure<'a, 's: 'p, 'p, E: Extra<'s>>()
where
    E::Context: 'p,
{
    let _f = || parse(make::<&'a u8>(), &mut make::<Input<'s, 'p, E>>()); //~ ERROR lifetime may not live long enough
}
fn correct_closure<'a: 's, 's: 'p, 'p, E: Extra<'s>>()
where
    E::Context: 'p,
{
    let _f = || parse(make::<&'a u8>(), &mut make::<Input<'s, 'p, E>>());
}

// Here the closure's own argument is too short.
fn argument<'s: 'p, 'p, E: Extra<'s>>()
where
    E::Context: 'p,
{
    let _f = |x: &u8| parse(x, &mut make::<Input<'s, 'p, E>>()); //~ ERROR borrowed data escapes outside of closure
}

fn main() {}
