// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! A mutable reborrow passed to a function that writes the referent through another pointer
//! before using the reference: the callee's entry retag protects the reference, so the write is
//! undefined behavior, also when the reborrow gets no tag of its own.

#[inline(never)]
fn both(a: &mut i32, b: *mut i32) {
    unsafe { *b = 1 };
    *a = 2;
}

#[kani::proof]
fn ub_call_arg_reborrow_protected() {
    let mut x = 0;
    let p = &raw mut x;
    let r = unsafe { &mut *p };
    both(&mut *r, p);
}
