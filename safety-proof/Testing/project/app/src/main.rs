use part::{longest, Stack};
#[derive(Debug, Clone, tool::Name)]
enum Never {}
fn first<'a>(words: &'a [String]) -> Option<&'a str> { words.first().map(|s| s.as_str()) }
async fn later(n: u32) -> u32 { n + 1 }
fn main() {
    let mut s = Stack::new();
    for w in env!("GREETING").chars() { s.push(w.to_string()); }
    let words: Vec<String> = std::iter::from_fn(|| s.pop()).collect();
    println!("{:?} {} {}", first(&words), longest("a", "bc"), Never::name());
    let _ = later(1);
}
#[test] fn works() { assert_eq!(longest("a", "bc"), "bc"); }
