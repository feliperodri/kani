// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! A harness that calls another harness: the callee's start resets the checks' state, so the
//! caller's tags are no longer known. The access through a reference created before the call is
//! UB (a write through its parent disabled it); the checks must not accept it. They report that
//! they cannot follow the pointer, and must keep doing so.

#[kani::proof]
fn inner() {
    let mut y = 0u8;
    let _s = &mut y;
}

#[kani::proof]
fn ub_stale_tag_after_nested_harness() {
    let mut x = 0u8;
    let p = &mut x as *mut u8;
    let r = unsafe { &mut *p };
    inner();
    unsafe {
        *p = 1;
    }
    *r = 2;
}
