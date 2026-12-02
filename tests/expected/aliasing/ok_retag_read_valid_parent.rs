// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! Control for `ub_retag_read_disabled_parent`: the parent is still valid, so the unused reference is fine.
#![allow(unused_variables)]

#[kani::proof]
fn ok_retag_read_valid_parent() {
    let mut x = 0i32;
    let a = &mut x as *mut i32;
    let b = &mut x as *mut i32;
    unsafe {
        *a = 1;
        let c = &*a;
    }
}
