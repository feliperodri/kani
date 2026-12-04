// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! A closure called through `Box<dyn FnOnce>` returns its first pointer argument, whose tag a
//! foreign write disabled, and the caller writes through the result. Miri reports UB (Tree and
//! Stacked Borrows). The call runs the closure's vtable shim; if the caller lists no tag for the
//! shim's receiver pointer, the closure's first argument, and so its result, gets the valid tag
//! of the second argument and the write passes.

#[kani::proof]
fn ub_dyn_fnonce_returned_arg() {
    let mut x = 0i32;
    let q = &mut x as *mut i32;
    x = 5; // a foreign write: the tag `q` carries is disabled
    let s = &raw mut x;
    let b: Box<dyn FnOnce(*mut i32, *mut i32) -> *mut i32> =
        Box::new(|q: *mut i32, _s: *mut i32| q);
    let p = b(q, s);
    unsafe { *p = 1 };
}
