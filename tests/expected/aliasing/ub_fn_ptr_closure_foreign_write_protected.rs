// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! A closure coerced to a function pointer reads its protected reference argument, then writes the
//! same memory through a raw pointer it is passed: a foreign write to a protected reference.
fn call(x: &mut i32, raw: *mut i32, f: fn(&mut i32, *mut i32)) {
    f(x, raw)
}

#[kani::proof]
fn ub_fn_ptr_closure_foreign_write_protected() {
    let mut v = 0;
    let p = &raw mut v;
    call(unsafe { &mut *p }, p, |x, raw| {
        let _ = *x;
        unsafe { *raw = 1 };
    });
}
