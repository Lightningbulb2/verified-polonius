//@ edition: 2024
// rust-lang/rust#160669: a type behind `impl Trait` may have lifetimes that no variable has. They matter
// everywhere, but the facts know through variables where a lifetime matters. So these functions could return a
// borrow of something that is gone.
#![allow(dead_code)]
use std::collections::HashMap;
use std::fmt::Display;

fn return_number<'a>(value: &'a u32, stop: bool) -> impl Display + use<'a> {
    if stop {
        let local = 5;
        return &local; //~ ERROR `local` does not live long enough
    }
    value
}

fn return_string<'a>(value: &'a String, stop: bool) -> impl Display + use<'a> {
    if stop {
        let local = String::from("gone");
        return &local; //~ ERROR `local` does not live long enough
    }
    value
}

fn return_argument<'a>(value: &'a u32, stop: bool) -> impl Display + use<'a> {
    if stop {
        let local = *value;
        println!("{}", &local);
        return &*value;
    }
    value
}

// The same after a `for<'x>`, here in the type of `_f`. The released rustc has a repair for the functions above, but it
// does nothing any more once a function had such a type (rust-lang/rust#164420).

fn show(_: &u32) {}

fn number_later<'a>(value: &'a u32, stop: bool) -> impl Display + use<'a> {
    let _f: fn(&u32) = show;
    if stop {
        let local = 5;
        return &local; //~ ERROR `local` does not live long enough
    }
    value
}

fn parameter_later<'a>(value: &'a u32, x: u32, stop: bool) -> Option<impl Display + use<'a>> {
    let _f: fn(&u32) = show;
    if stop {
        return Some(&x); //~ ERROR `x` does not live long enough
    }
    Some(value)
}

fn sorted<'a>(value: &'a u32, mut list: Vec<u32>) -> impl Display + use<'a> {
    list.sort_by(|a, b| b.cmp(a));
    if list.len() > 5 {
        return &list[0]; //~ ERROR `list` does not live long enough
    }
    value
}

fn changed_later<'a>(value: &'a u32, other: &'a mut u32, stop: bool) -> impl Display + use<'a> {
    struct Change<'b>(&'b mut u32);
    impl Drop for Change<'_> {
        fn drop(&mut self) {
            *self.0 += 1;
        }
    }
    let _f: fn(&u32) = show;
    let change = Change(other);
    if stop {
        return &*change.0; //~ ERROR borrow may still be in use when destructor runs
    }
    value
}

trait Shape {
    fn size(&self, stop: bool) -> impl Display;
}
impl Shape for u32 {
    fn size(&self, stop: bool) -> impl Display {
        let _f: fn(&u32) = show;
        let local = 5;
        if stop {
            return &local; //~ ERROR `local` does not live long enough
        }
        self
    }
}

// Correct, although the default borrow checker rejects both.

fn found_later<'a>(map: &'a mut HashMap<u32, String>) -> impl Display + use<'a> {
    let _f: fn(&u32) = show;
    if let Some(value) = map.get_mut(&1) {
        return value;
    }
    map.insert(1, String::new());
    map.get_mut(&1).unwrap()
}

fn reassigned_later<'a>(value: &'a u32, x: u32, stop: bool) -> impl Display + use<'a> {
    let _f: fn(&u32) = show;
    let mut p = &x;
    if stop {
        assert!(*p > 0);
        p = value;
        return p;
    }
    value
}

fn main() {}
