// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! A one-byte read is an access like any other: through a tag that a write through its parent
//! disabled, it is undefined behavior.

#[kani::proof]
fn ub_u8_read_through_disabled() {
    let mut x = 0u8;
    let p = &mut x as *mut u8;
    unsafe {
        let r = &mut *p;
        *p = 1; // disables r
        let _v = *r;
    }
}
