// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! Creating a reference reads through its parent: with the parent disabled, the creation is UB even
//! if the new reference is never used.
#![allow(unused_variables)]

#[kani::proof]
fn ub_retag_read_disabled_parent() {
    let mut x = 0i32;
    let a = &mut x as *mut i32;
    let b = &mut x as *mut i32;
    unsafe {
        *b = 1; // a is now disabled
        let c = &*a; // the implicit read of the retag is UB; c is never used
    }
}
