// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! As `ub_call_arg_reborrow_fnmut_fn_closure_cell`, but the parent is valid: the reborrow's read is a foreign read for a protected Active
//! tag of the caller (`a`) on the closure's only byte, a `Cell<u8>`. Miri: UB at `(*q)()` in `go`.
//! The reborrow's type is not the body's parameter's, so it keeps its own tag and its read.
use std::cell::Cell;

#[inline(never)]
fn go<F: FnMut()>(q: *mut F) {
    unsafe { (*q)() }
}

#[inline(never)]
fn holder<F: FnMut()>(a: &mut F, q: *mut F) {
    unsafe { *(a as *mut F as *mut u8) = 5 }; // child write through the protected `a`: Active
    go(q); // `&mut *q` reads through q's tag, foreign to `a`
}

#[inline(never)]
fn run<F: Fn()>(mut c: F) {
    let base: *mut F = &raw mut c;
    holder(unsafe { &mut *base }, base);
}

#[kani::proof]
fn ub_call_arg_reborrow_fnmut_fn_closure_protected_active() {
    let cell = Cell::new(0u8);
    run(move || {
        let _r = &cell;
    });
}
