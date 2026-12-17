// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! An `Fn` closure called through `FnMut::call_mut` resolves to the closure body, which takes
//! `&self`: the caller's reborrow is `&mut F` (reads every byte), the callee's entry retag is
//! `&F` (reads no `UnsafeCell` byte). The closure holds only a `Cell<u8>`, whose byte the parent
//! tag no longer allows reading. Miri: UB at the reborrow `(*q)()` in `go`.
//! The reborrow's type is not the body's parameter's, so it keeps its own tag and its read.
use std::cell::Cell;

#[inline(never)]
fn go<F: FnMut()>(q: *mut F) {
    unsafe { (*q)() }
}

#[inline(never)]
fn run<F: Fn()>(mut c: F) {
    let base: *mut F = &raw mut c;
    let r: &mut F = unsafe { &mut *base };
    let q: *mut F = r;
    unsafe { *(q as *mut u8) = 1 }; // child write through r's tag: Active
    unsafe { *(base as *mut u8) = 2 }; // foreign write: r's tag Disabled
    go(q); // `&mut *q` reads through r's tag
}

#[kani::proof]
fn ub_call_arg_reborrow_fnmut_fn_closure_cell() {
    let cell = Cell::new(0u8);
    run(move || {
        let _r = &cell;
    });
}
