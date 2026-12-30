//! A library whose types have private fields, so that they are black boxes for those who use it.
pub struct Slot<T> { value: Option<T>, count: u32 }

impl<T> Slot<T> {
    pub fn new() -> Slot<T> { Slot { value: None, count: 0 } }
    pub fn set(&mut self, x: T) { self.value = Some(x); self.count = 1; }
    pub fn get(&self) -> Option<&T> { match &self.value { Some(x) => Some(x), None => None } }
    pub fn get_mut(&mut self) -> Option<&mut T> { match &mut self.value { Some(x) => Some(x), None => None } }
    pub fn into(self) -> Option<T> { self.value }
}

pub struct View<'a, T> { from: &'a Slot<T> }
impl<'a, T> View<'a, T> {
    pub fn new(from: &'a Slot<T>) -> View<'a, T> { View { from } }
    pub fn read(&self) -> Option<&'a T> { self.from.get() }
}

pub struct Edit<'a, T> { to: &'a mut Slot<T> }
impl<'a, T> Edit<'a, T> {
    pub fn new(to: &'a mut Slot<T>) -> Edit<'a, T> { Edit { to } }
    pub fn write(&mut self, x: T) { self.to.set(x) }
    pub fn done(self) -> &'a mut Slot<T> { self.to }
}

/// Writes a number at its end.
pub struct Later<'a> { n: i32, to: &'a mut i32 }
impl<'a> Later<'a> { pub fn new(to: &'a mut i32, n: i32) -> Later<'a> { Later { n, to } } }
impl<'a> Drop for Later<'a> { fn drop(&mut self) { *self.to = self.n; } }

// What happens at drops of these types, for functions that do not know the type: see Testing/Link.lean.
pub fn drop_slot<T>(_x: Slot<T>) {}
pub fn drop_later(_x: Later<'_>) {}
