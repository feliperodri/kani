// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! A one-byte read through a parent freezes an Active child: the child's next write is undefined
//! behavior. The read must update the permissions, not only be checked.

#[kani::proof]
fn ub_u8_read_freezes_sibling() {
    let mut x = 0u8;
    let p = &mut x as *mut u8;
    unsafe {
        let r = &mut *p;
        *r = 1; // r is Active
        let _v = *p; // foreign read: r becomes Frozen
        *r = 2;
    }
}
