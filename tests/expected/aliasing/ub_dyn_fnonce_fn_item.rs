// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! A function item boxed as `dyn FnOnce`: its vtable shim calls the function through the
//! fn-item shim. The function writes through its first argument, whose tag a foreign write
//! disabled. Miri reports UB (Tree and Stacked Borrows).

fn write_first(q: *mut i32, _s: *mut i32) {
    unsafe { *q = 1 }
}

#[kani::proof]
fn ub_dyn_fnonce_fn_item() {
    let mut x = 0i32;
    let q = &mut x as *mut i32;
    x = 5; // a foreign write: the tag `q` carries is disabled
    let s = &raw mut x;
    let b: Box<dyn FnOnce(*mut i32, *mut i32)> = Box::new(write_first);
    b(q, s);
}
