// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! Control for `ub_dyn_fnonce_ref_never_used`: the unused `&mut` is created from the valid second
//! argument; the disabled first one is passed but never dereferenced. Miri: no UB.

#[kani::proof]
fn ok_dyn_fnonce_ref_never_used() {
    let mut x = 0i32;
    let q = &mut x as *mut i32;
    x = 5;
    let s = &raw mut x;
    let b: Box<dyn FnOnce(*mut i32, *mut i32)> = Box::new(|_q: *mut i32, s: *mut i32| {
        let _r = unsafe { &mut *s };
    });
    b(q, s);
}
