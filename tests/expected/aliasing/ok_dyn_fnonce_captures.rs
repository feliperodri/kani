// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! A closure that captures a pointer and a value, called through `Box<dyn FnOnce>`: the vtable
//! shim reads the closure out of the box through its first argument, a raw pointer with the
//! box's tag.

#[kani::proof]
fn ok_dyn_fnonce_captures() {
    let mut x = 0i32;
    let p = &raw mut x;
    let k = 7i32;
    let c = move |s: *mut i32| unsafe {
        *p = k;
        *s += 1
    };
    let b: Box<dyn FnOnce(*mut i32)> = Box::new(c);
    b(p);
    assert!(x == 8);
}
