// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! The twin of `ub_fn_ptr_closure_foreign_write_protected`: the closure writes through its
//! reference argument instead of the raw pointer.
fn call(x: &mut i32, raw: *mut i32, f: fn(&mut i32, *mut i32)) {
    f(x, raw)
}

#[kani::proof]
fn ok_fn_ptr_closure_write_through_arg() {
    let mut v = 0;
    let p = &raw mut v;
    call(unsafe { &mut *p }, p, |x, _raw| {
        let _ = *x;
        *x = 1;
    });
    assert!(v == 1);
}
