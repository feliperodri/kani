// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! A function that only reads but returns a reference derived from its argument: the returned
//! reference must carry the shared entry tag, so writing through a pointer made from it is
//! undefined behavior. The function returns a pointer, so its entry retag keeps its tag.

#[inline(never)]
fn id(a: &i32) -> &i32 {
    a
}

#[kani::proof]
#[allow(invalid_reference_casting)]
fn ub_read_only_callee_returns_reference() {
    let mut x = 0;
    let m = &mut x;
    let r = id(m);
    let p = r as *const i32 as *mut i32;
    unsafe { *p = 1 };
}
