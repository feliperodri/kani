// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! Inside a closure called through `Box<dyn FnOnce>`, a `&mut` is created from a pointer whose
//! tag a foreign write disabled and is never used: the retag's implicit read is the UB (Miri, Tree
//! and Stacked Borrows). With the vtable shim's argument tags shifted, the reference would be
//! derived from the valid tag of the second argument.

#[kani::proof]
fn ub_dyn_fnonce_ref_never_used() {
    let mut x = 0i32;
    let q = &mut x as *mut i32;
    x = 5; // a foreign write: the tag `q` carries is disabled
    let s = &raw mut x;
    let b: Box<dyn FnOnce(*mut i32, *mut i32)> = Box::new(|q: *mut i32, _s: *mut i32| {
        let _r = unsafe { &mut *q };
    });
    b(q, s);
}
