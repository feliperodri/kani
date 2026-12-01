#![allow(invalid_reference_casting)]
// Only the bytes inside the `Cell` may be written through a shared reference.
use std::cell::Cell;

struct S {
    a: Cell<u8>,
    b: u8,
}

#[cfg_attr(kani, kani::proof)]
fn main() {
    let s = S { a: Cell::new(0), b: 0 };
    let r = &s;
    r.a.set(1);
    let p = &r.b as *const u8 as *mut u8;
    unsafe { *p = 1 };
}
