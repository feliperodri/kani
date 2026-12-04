// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! Seven pointer arguments through `Box<dyn FnOnce>`: with the vtable shim's receiver they fill
//! the eight argument tag slots, and the last one, whose tag a foreign write disabled, is written.
//! Miri reports UB (Tree and Stacked Borrows).

type F7 = dyn FnOnce(*mut i32, *mut i32, *mut i32, *mut i32, *mut i32, *mut i32, *mut i32);

#[kani::proof]
fn ub_dyn_fnonce_last_tag_slot() {
    let mut x = 0i32;
    let q = &mut x as *mut i32;
    x = 5; // a foreign write: the tag `q` carries is disabled
    let s = &raw mut x;
    let b: Box<F7> = Box::new(|_a, _b, _c, _d, _e, _f, q: *mut i32| unsafe { *q = 1 });
    b(s, s, s, s, s, s, q);
}
