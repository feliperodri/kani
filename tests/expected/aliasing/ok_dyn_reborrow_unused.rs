// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! A valid shared reborrow of a `dyn` value that is never used: the checks read which bytes it
//! holds as cells from its vtable, and it verifies.
use std::fmt::Debug;

#[kani::proof]
fn ok_dyn_reborrow_unused() {
    let x: u32 = 5;
    let q: *const dyn Debug = &x as *const u32 as *const dyn Debug;
    let r: &dyn Debug = unsafe { &*q };
    let _t = r as *const dyn Debug;
}
