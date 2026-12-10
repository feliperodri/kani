// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! Eight pointer arguments through `Box<dyn FnOnce>`: with the vtable shim's receiver, the last
//! one is past the eight argument tag slots, so it has the unknown tag and the write through it
//! (Miri: UB, its tag was disabled by a foreign write) is inconclusive, never successful.

type F8 =
    dyn FnOnce(*mut i32, *mut i32, *mut i32, *mut i32, *mut i32, *mut i32, *mut i32, *mut i32);

#[kani::proof]
fn ub_dyn_fnonce_past_tag_slots() {
    let mut x = 0i32;
    let q = &mut x as *mut i32;
    x = 5; // a foreign write: the tag `q` carries is disabled
    let s = &raw mut x;
    let b: Box<F8> = Box::new(|_a, _b, _c, _d, _e, _f, _g, q: *mut i32| unsafe { *q = 1 });
    b(s, s, s, s, s, s, s, q);
}
