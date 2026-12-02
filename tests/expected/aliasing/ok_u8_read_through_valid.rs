// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! Control for the one-byte read litmus tests: the reads are through valid tags and the child is not
//! written after the foreign read.

#[kani::proof]
fn ok_u8_read_through_valid() {
    let mut x = 0u8;
    let p = &mut x as *mut u8;
    unsafe {
        let r = &mut *p;
        *r = 1;
        let _v = *p; // r becomes Frozen
        let _w = *r; // reading a Frozen tag is allowed
    }
}
