// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! A reference that a write through its parent invalidated, passed to a function that only reads
//! and returns no pointer: the function gets no entry tag, and its entry read through the
//! invalidated reference is undefined behavior.

#[inline(never)]
fn first(s: &[u8; 2]) -> u8 {
    s[0]
}

#[kani::proof]
fn ub_read_only_callee_invalidated_arg() {
    let mut a = [1u8, 2];
    let p = &raw mut a;
    let r = unsafe { &mut *p };
    unsafe { (*p)[1] = 3 };
    let _ = first(r);
}
