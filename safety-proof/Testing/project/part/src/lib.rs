struct Node<T> { value: T, next: Option<Box<Node<T>>> }
pub struct Stack<T> { head: Option<Box<Node<T>>>, len: usize }
impl<T> Stack<T> {
    pub fn new() -> Self { Stack { head: None, len: 0 } }
    pub fn push(&mut self, value: T) { let next = self.head.take(); self.head = Some(Box::new(Node { value, next })); self.len += 1; }
    pub fn pop(&mut self) -> Option<T> { let n = self.head.take()?; self.head = n.next; self.len -= 1; Some(n.value) }
    pub fn last_mut(&mut self) -> Option<&mut T> {
        let mut n = self.head.as_deref_mut()?;
        while n.next.is_some() { n = n.next.as_deref_mut().unwrap(); }
        Some(&mut n.value)
    }
}
impl<T> Drop for Stack<T> { fn drop(&mut self) { while self.pop().is_some() {} } }
pub fn longest<'a>(a: &'a str, b: &'a str) -> &'a str { if a.len() > b.len() { a } else { b } }
pub fn raw(p: *const u32) -> u32 { unsafe { *p } }
/// Only Polonius accepts this.
pub fn find_or_add<'a>(l: &'a mut (Option<String>, u32), new: String) -> &'a mut String {
    if let Some(s) = &mut l.0 { return s; }
    l.1 += 1;
    l.0 = Some(new);
    l.0.as_mut().unwrap()
}
pub fn get_default<'m>(m: &'m mut std::collections::HashMap<u32, String>, k: u32) -> &'m mut String {
    match m.get_mut(&k) { Some(v) => v, None => { m.insert(k, String::new()); m.get_mut(&k).unwrap() } }
}
