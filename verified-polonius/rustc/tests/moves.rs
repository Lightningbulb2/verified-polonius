//@ edition: 2024
//! Functions that move many parts of a variable, or that have many blocks. `fast_visit.rs` visits
//! these in its own way.

type Four<T> = (T, T, T, T);
type Many = Four<Four<Four<String>>>;
type TooMany = (Four<Four<Many>>, String);

macro_rules! drop_all {
    ($place:expr;) => {
        drop($place)
    };
    ($place:expr; 4 $($more:tt)*) => {
        drop_all!($place.0; $($more)*);
        drop_all!($place.1; $($more)*);
        drop_all!($place.2; $($more)*);
        drop_all!($place.3; $($more)*);
    };
}

fn maybe() -> bool {
    std::env::args().len() > 1
}

// Correct

fn all_parts(x: Many) {
    drop_all!(x; 4 4 4);
}

fn more_parts_than_the_walk_can_do(x: TooMany) {
    drop_all!(x.0; 4 4 4 4 4);
    drop(x.1);
}

fn in_each_branch(x: Many) {
    if maybe() {
        drop_all!(x; 4 4 4);
    } else if maybe() {
        drop_all!(x; 4 4);
    } else {
        drop(x);
    }
}

fn assigned_again(mut x: Many) {
    drop_all!(x; 4 4 4);
    x.1.2.3 = String::new();
    drop(x.1.2.3);
    x = Default::default();
    drop(x.1);
}

fn assigned_in_a_loop(mut x: Many) {
    loop {
        match std::env::args().len() {
            0 => {
                drop_all!(x; 4 4 4);
            }
            1 => continue,
            2 => drop(x.1),
            3 => return,
            4 => {
                drop(x);
                break;
            }
            _ => {
                println!("{}", x.0.0.0);
                continue;
            }
        }
        x = Default::default();
    }
    println!("the end");
}

fn boxed(x: Box<Many>) {
    drop_all!(x; 4 4 4);
}

// Wrong

fn moved_twice(x: Many) {
    drop_all!(x; 4 4 4);
    drop(x.1.2.3); //~ ERROR use of moved value: `x.1.2.3`
}

fn moved_as_a_whole(x: Many) {
    drop_all!(x; 4 4 4);
    drop(x.1); //~ ERROR use of partially moved value: `x.1`
}

fn moved_in_one_branch(x: Many) {
    if maybe() {
        drop_all!(x; 4 4 4);
    }
    drop(x.1.2.3); //~ ERROR use of moved value: `x.1.2.3`
}

fn borrowed_after_a_move(x: Many) {
    drop_all!(x; 4 4 4);
    println!("{}", x.1.2.3); //~ ERROR borrow of moved value: `x.1.2.3`
}

fn moved_in_a_loop(x: Many) {
    while maybe() {
        if maybe() {
            drop(x.1.2.3); //~ ERROR use of moved value: `x.1.2.3`
            continue;
        }
        drop(x.0.0.0); //~ ERROR use of moved value: `x.0.0.0`
    }
}

fn moved_in_an_inner_loop(x: Many) {
    loop {
        println!("{}", x.1.2.3); //~ ERROR borrow of moved value: `x.1.2.3`
        loop {
            if maybe() {
                break;
            }
            if maybe() {
                drop(x.1.2.3);
                drop(x.1.2.0); //~ ERROR use of moved value: `x.1.2.0`
                break;
            }
        }
    }
}

fn moved_in_a_large_loop(x: Many) {
    loop {
        match std::env::args().len() {
            0 => drop(x.0),
            1 => continue,
            2 => break,
            3 => println!("three"),
            4 => println!("{}", x.0.0.0), //~ ERROR borrow of moved value: `x.0`
            _ => return,
        }
    }
    println!("the end");
}

fn not_declared_as_mutable(x: Many) {
    drop_all!(x; 4 4 4);
    x.1.2.3 = String::new(); //~ ERROR cannot assign to `x.1.2.3`, as `x` is not declared as mutable
}

fn more_parts_and_one_moved_twice(x: TooMany) {
    drop_all!(x.0; 4 4 4 4 4);
    drop(x.1);
    drop(x.0.1.2.3.0.1); //~ ERROR use of moved value: `x.0.1.2.3.0.1`
}

fn main() {}
