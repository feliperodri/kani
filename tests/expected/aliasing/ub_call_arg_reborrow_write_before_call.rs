// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! A mutable reborrow passed to a call, and a write through its parent while the call's later
//! argument is evaluated, before the callee starts: the write invalidates the reborrow, and the
//! callee's entry retag then reads through it, which is undefined behavior. The write comes
//! between the reborrow and the call, so the reborrow keeps its own tag: with its parent's, the
//! entry retag would read through a pointer the write left valid.

#[inline(never)]
fn take(_r: &mut i32, _k: i32) {}

#[kani::proof]
fn ub_call_arg_reborrow_write_before_call() {
    let mut x = 1;
    let p = &raw mut x;
    take(unsafe { &mut *p }, {
        unsafe { *p = 3 };
        0
    });
}
