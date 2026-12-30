//@ edition: 2024
// The hidden type cannot borrow what the function does not say, so these are right.
#![forbid(unsafe_code)]
#![allow(dead_code)]
use std::cell::RefCell;
use std::collections::HashMap;
use std::ffi::OsString;
use std::fmt::Display;
use std::path::PathBuf;

// Like `prepare_resize` in `hashbrown`.
struct Guard<T, F: FnMut(&mut T)>(T, F);
struct Table(Vec<u8>);
impl Table {
    fn prepare<'a, A>(&self, alloc: &'a A) -> Result<Guard<Self, impl FnMut(&mut Self) + 'a>, ()> {
        let _ = alloc;
        Ok(Guard(Table(Vec::new()), |table| table.0.clear()))
    }
    fn resize<A>(&mut self, alloc: &A) -> Result<(), ()> {
        let guard = self.prepare(alloc)?;
        self.0.clear();
        drop(guard);
        Ok(())
    }
}

// Like the trait `Cache` in `ariadne`.
trait Cache<Id> {
    fn fetch(&mut self, id: &Id) -> u8;
    fn display<'a>(&self, id: &'a Id) -> Option<impl Display + 'a>;
}
fn cache<Id, C: Cache<Id>>(mut cache: C, id: &Id) {
    let name = cache.display(id);
    cache.fetch(id);
    drop(name);
}

// A type parameter that is not said to live for `'a`.
fn collect<'a, I: Iterator<Item = u8>>(all: I) -> impl Iterator<Item = u8> + 'a {
    all.collect::<Vec<_>>().into_iter()
}
fn change(all: &mut [u8]) {
    for x in collect(all.iter().copied()) {
        all[0] = x;
    }
}
fn change_before_drop() {
    let mut all = vec![1];
    let copy = collect(all.iter_mut().map(|x| *x));
    all[0] = 2;
    drop(copy);
}

// The other way around: `K` lives longer than `'b`, not the lifetime `'b` longer than `'a`.
fn probe<'a, 'b, K: Eq>(map: &'a HashMap<u8, K>, keys: Vec<&'b K>) -> impl Iterator<Item = &'a K> + 'a {
    let count = keys.len();
    map.values().take(count)
}
fn use_probe(map: &HashMap<u8, String>) {
    let mut key = String::new();
    let found = probe(map, vec![&key]);
    key.clear();
    drop(found);
}

// `'static` comes from the trait.
trait Task: 'static {
    fn stop(self);
}
trait Executor {
    fn spawn<T>(&mut self, task: T) -> impl Task;
}
fn spawn(executor: &mut impl Executor) {
    let mut local = 0;
    let first = executor.spawn(&local);
    let second = executor.spawn(());
    local += 1;
    first.stop();
    second.stop();
    let _ = local;
}

// For all lifetimes, so for `'static` too.
trait Outlives<'a>: 'a {}
impl<'a, T: 'a> Outlives<'a> for T {}
fn count<'a>(all: &'a [u8]) -> impl Fn() -> usize + for<'x> Outlives<'x> + use<'a> {
    let count = all.len();
    move || count
}
fn use_count() {
    let mut all = vec![1];
    let count = count(&all);
    all.clear();
    count();
}

// One hidden type inside of another.
fn pairs<'a, 'b>(all: &'b [u8], name: &'a str) -> impl Iterator<Item = impl Display + 'static> + 'a {
    all.to_vec().into_iter().take(name.len())
}
fn use_pairs(name: &str) {
    let mut all = vec![1];
    for x in pairs(&all, name) {
        all.push(0);
        println!("{x}");
    }
}

// With `async`.
async fn wait<'a>(_: &u8, name: &'a str) -> impl Display + 'a {
    name
}
async fn use_wait(name: &str) {
    let mut local = 1;
    let shown = wait(&local, name).await;
    local += 1;
    println!("{shown} {local}");
}

// The borrow is returned in one case only, as in rust-lang/rust#163659. The function's own lifetime is
// part of the hidden type, and that must not make the borrow last in the other case.
async fn parse(all: &mut Vec<u8>) -> Result<usize, &u8> {
    if all.is_empty() { Ok(0) } else { Err(&all[0]) }
}
async fn parse_and_clear(all: &mut Vec<u8>) -> Result<(), &u8> {
    let count = match parse(all).await {
        Ok(count) => count,
        Err(first) => return Err(first),
    };
    all.drain(..count);
    Ok(())
}
fn search(all: &mut Vec<u8>) -> impl Iterator<Item = Result<usize, &u8>> {
    all.first().map(Err).into_iter()
}
fn search_and_clear(all: &mut Vec<u8>) -> Result<(), &u8> {
    if let Some(Err(first)) = search(all).next() {
        return Err(first);
    }
    all.clear();
    Ok(())
}

// The value cannot use a lifetime that is not in `use<>`.
fn uncaptured<'a: 'a>(name: &'a str) -> RefCell<impl Display + use<>> {
    RefCell::new(name.len())
}
fn use_uncaptured() {
    let shown = uncaptured(&String::from("name"));
    println!("{}", shown.borrow());
}

// The standard library has `impl Trait + 'static` in the type alias `SplitPaths<'a>`, so that `split` can go
// after `paths`.
fn first_path() -> Option<PathBuf> {
    let mut split;
    let paths = OsString::from("/bin");
    split = std::env::split_paths(&paths);
    split.next()
}

fn main() {}
