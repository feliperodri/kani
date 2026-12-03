// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! The returned pointer of `wrap` is the result of a call that jumps straight to its return:
//! whether its tag is one `wrap` created (here it is, on one path: `pick` returns its own
//! argument's tag) must be computed after the call records the returned tag.

#[inline(never)]
fn pick(c: bool, p: *mut u8, q: &mut u8) -> *mut u8 {
    if c { q as *mut u8 } else { p }
}

#[inline(never)]
fn wrap(c: bool, p: *mut u8, q: &mut u8) -> *mut u8 {
    pick(c, p, q)
}

#[kani::proof]
fn ub_ret_fresh_through_call() {
    let mut a = 0u8;
    let base = &mut a as *mut u8;
    let c: bool = kani::any();
    let r = wrap(c, base, unsafe { &mut *base });
    unsafe { *base = 1 };
    let _v = unsafe { *r };
}
