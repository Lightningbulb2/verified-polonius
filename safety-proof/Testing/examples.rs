// The Rust code of Testing/Examples.lean, for scripts/examples.sh. A comment says what the borrow checker should do.
#![allow(unused)]
fn c() -> bool { true }

fn in_order() { // ok
    let mut b = Box::new(1); let r = &mut b; **r = 2; drop(b);
}
fn dangling() { // error
    let mut b = Box::new(1); let r = &mut b; drop(b); **r = 2;
}
fn out_of_scope() { // error
    let r; { let x = c() as i32; r = &x; } let _y = *r;
}
fn through_mut() { // error
    let mut x = Box::new(1); let mut y = Box::new(2); let mut p = &mut x;
    let q = &mut p; *q = &mut y; drop(y); **p = 3;
}
fn two_levels() { // error
    let mut b = Box::new(1); let mut x = &mut b; let p = &mut x;
    let r = &***p; *x = Box::new(2); let _y = *r;
}
fn a_loop() { // ok
    let mut b = Box::new(0); let mut r = &b;
    while c() { let _y = **r; b = Box::new(1); r = &b; }
}
fn only_polonius() { // ok, but an error in today's borrow checker
    let x = Box::new(1); let y = Box::new(2); let p = &x; let mut q = &y;
    if c() { q = p; let _z = **q; q = &y; }
    drop(x); let _z = **q;
}
fn copied_before() { // ok, but an error in today's borrow checker
    let x = Box::new(1); let y = Box::new(2); let mut a = &x; let b = a;
    if c() { a = &y; }
    let _z = **a; drop(y); let _z = **b;
}
fn killed_on_one_way() { // ok, but an error in today's borrow checker
    let mut u = Box::new(1); let mut v = Box::new(2); let mut p = &mut u; let q = &mut v;
    let a = &mut **p; let mut d = 0; let mut b = &mut d;
    if c() { b = a; p = q; } else { *a = 3; }
    **p = 1; *b = 4;
}
fn harmless() { // error
    let mut b = Box::new(1); let r = &mut b; let _y = *b; **r = 2;
}
fn other_field() { // ok
    let mut p = (Box::new(1), Box::new(2)); let a = &mut p.0; drop(p.1); **a = 3;
}
fn whole_struct() { // error
    let mut p = (Box::new(1), Box::new(2)); let a = &mut p.0; drop(p); **a = 3;
}
struct S<'a> { b: &'a Box<i32>, n: i32 }
fn in_struct() { // error
    let b = Box::new(1); let s = S { b: &b, n: 2 }; drop(b); let _y = **s.b;
}
enum E { Ptr(Box<i32>), Num(i32) }
fn variant_replaced() { // error
    let mut e = E::Ptr(Box::new(1));
    if let E::Ptr(ref mut b) = e { e = E::Num(5); **b = 2; }
}
fn variant_taken() { // ok
    let e = if c() { E::Num(3) } else { E::Ptr(Box::new(1)) };
    match e { E::Ptr(b) => drop(b), E::Num(_) => {} }
}
fn field_assigned() { // ok
    let mut a = Box::new(1); let mut b = Box::new(2); let mut s = (&mut a, 0);
    let r = &mut **s.0; s.0 = &mut b; **s.0 = 3; *r = 4;
}
fn field_kills() { // error
    let mut x = (1, Box::new(2)); let r = &mut *x.1; x.0 = 5; drop(x.1); *r = 3;
}
fn through_struct() { // error
    let mut x = Box::new(1); let mut y = Box::new(2); let mut p = &mut x;
    let q = (&mut p, 0); *q.0 = &mut y; drop(y); **p = 3;
}

fn pick<'a>(x: &'a Box<i32>, y: &'a Box<i32>) -> &'a Box<i32> { if c() { x } else { y } }
fn read_then_drop() { // ok
    let a = Box::new(1); let b = Box::new(2); let r = pick(&a, &b); let _y = **r; drop(b);
}
fn drop_then_read() { // error
    let a = Box::new(1); let b = Box::new(2); let r = pick(&a, &b); drop(b); let _y = **r;
}
fn wrong_signature<'a, 'b>(x: &'a Box<i32>, y: &'b Box<i32>) -> &'a Box<i32> { if c() { x } else { y } } // error
fn calls_wrong_signature() { // ok
    let a = Box::new(1); let b = Box::new(2); let r = wrong_signature(&a, &b); drop(b); let _y = **r;
}
fn with_bound<'a, 'b: 'a>(x: &'a Box<i32>, y: &'b Box<i32>) -> &'a Box<i32> { if c() { x } else { y } } // ok
fn calls_with_bound() { // error
    let a = Box::new(1); let b = Box::new(2); let r = with_bound(&a, &b); drop(b); let _y = **r;
}
fn first<'a>(x: &'a Box<i32>, _y: &'a Box<i32>) -> &'a Box<i32> { x } // ok
fn calls_first() { // error
    let a = Box::new(1); let b = Box::new(2); let r = first(&a, &b); drop(b); let _y = **r;
}
fn better_first<'a, 'b>(x: &'a Box<i32>, _y: &'b Box<i32>) -> &'a Box<i32> { x } // ok
fn calls_better_first() { // ok
    let a = Box::new(1); let b = Box::new(2); let r = better_first(&a, &b); drop(b); let _y = **r;
}
fn put<'a, 's>(slot: &'s mut &'a mut Box<i32>, b: &'a mut Box<i32>) { *slot = b; } // ok
fn put_then_drop_y() { // error
    let mut x = Box::new(1); let mut y = Box::new(2); let mut p = &mut x; put(&mut p, &mut y); drop(y); **p = 3;
}
fn put_then_drop_x() { // error
    let mut x = Box::new(1); let mut y = Box::new(2); let mut p = &mut x; put(&mut p, &mut y); drop(x); **p = 3;
}
fn replaced() { // ok
    let mut b = Box::new(1); let c = Box::new(2); let r = &mut b; let old = std::mem::replace(r, c); **r = 3; drop(old); drop(b);
}
fn reference_inside_in_order() { // ok
    let mut b = Box::new(1); let c = Box::new(2); let r = &mut b; let x = &**r; let _y = *x; let old = std::mem::replace(r, c); drop(old);
}
fn reference_inside() { // error
    let mut b = Box::new(1); let c = Box::new(2); let r = &mut b; let x = &**r; let old = std::mem::replace(r, c); drop(old); let _y = *x;
}
fn swapped() { // ok
    let a = Box::new(1); let b = Box::new(2); let (mut p, mut q) = (&a, &b); std::mem::swap(&mut p, &mut q); let _y = **q;
}
fn swap_then_drop_a() { // error
    let a = Box::new(1); let b = Box::new(2); let (mut p, mut q) = (&a, &b); std::mem::swap(&mut p, &mut q); drop(a); let _y = **q;
}
fn swap_then_drop_b() { // error
    let a = Box::new(1); let b = Box::new(2); let (mut p, mut q) = (&a, &b); std::mem::swap(&mut p, &mut q); drop(b); let _y = **q;
}
fn down<'a>(r: &'a mut Box<i32>) -> &'a mut Box<i32> { if c() { **r = 1; down(r) } else { r } } // ok
fn recursion_in_order() { // ok
    let mut b = Box::new(0); let r = down(&mut b); **r = 2; drop(b);
}
fn recursion_wrong() { // error
    let mut b = Box::new(0); let r = down(&mut b); drop(b); **r = 2;
}
fn find<'a>(m: &'a mut Box<i32>) -> Result<&'a mut i32, i32> { if c() { Ok(&mut **m) } else { Err(0) } } // ok
fn find_or_set<'a>(m: &'a mut Box<i32>) -> &'a mut i32 { // ok, but an error in today's borrow checker
    match find(&mut *m) { Ok(r) => return r, Err(_) => {} }
    *m = Box::new(1);
    &mut **m
}
fn problem_case() { // ok
    let mut b = Box::new(0); let r = find_or_set(&mut b); *r = 2; drop(b);
}
fn find_or_set_wrong<'a>(m: &'a mut Box<i32>) -> &'a mut i32 { // error
    let r = find(&mut *m);
    *m = Box::new(1);
    match r { Ok(r) => r, Err(_) => &mut **m }
}
fn store_last<'a>(a: &'a mut &'a mut i32, slot: &'a mut &'a mut i32) { // ok, but an error in today's borrow checker and in next
    loop { let p: &mut i32 = &mut **a; if c() { *slot = p; return; } *p = 1; }
}
enum N { A(i32), B(i32) }
fn b() -> N { N::B(5) }
fn variant_by_call() { // error
    let mut e = N::A(1); if let N::A(ref a) = e { e = b(); let _y = *a; }
}
fn eat(b: Box<i32>) { drop(b) }
fn eaten() { // error
    let b = Box::new(1); let r = &b; eat(b); let _y = **r;
}
fn to_parameter<'a>(x: i32) -> &'a i32 { &x } // error
fn calls_to_parameter() { // ok
    let r = to_parameter(1); let _y = *r;
}
fn stash<'a, 's>(slot: &'s mut &'a Box<i32>) { let x = Box::new(1); *slot = &x; } // error
fn calls_stash() { // ok
    let a = Box::new(2); let mut p = &a; stash(&mut p); let _y = **p;
}
struct Look<'a>(&'a i32);
impl Drop for Look<'_> { fn drop(&mut self) { let _y = *self.0; } }
fn set_and_panic(b: &mut Box<i32>) { *b = Box::new(2); panic!() }
fn drop_after_panic() { // ok
    let mut b = Box::new(1); set_and_panic(&mut b);
}
fn eat_and_panic(b: Box<i32>) { panic!() }
fn eaten_before_panic() { // error
    let a = Box::new(1); let l = Look(&*a); eat_and_panic(a);
}
fn stash_and_panic<'a>(slot: &mut &'a i32) { let x = 1; *slot = &x; panic!() } // error
fn calls_stash_and_panic() { // ok
    let a = 2; let mut l = Look(&a); stash_and_panic(&mut l.0);
}
