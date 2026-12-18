// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! A reference that a write through its parent invalidated, passed to a function that never uses
//! it: the reborrow the call makes of it reads the referent through the invalidated reference,
//! which is undefined behavior even though the callee does nothing. The callee's entry retag
//! performs that read when the reborrow gets no tag of its own.

#[inline(never)]
fn ignore(_r: &i32) {}

#[kani::proof]
fn ub_call_arg_reborrow_of_invalidated_ref() {
    let mut x = 1;
    let p = &raw mut x;
    let r = unsafe { &mut *p };
    unsafe { *p = 2 };
    ignore(r);
}
