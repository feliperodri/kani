// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! Control for the cost of failing closed: a valid shared reborrow of a `dyn` value that is never
//! used. The checks cannot tell what creating it reads, so it is unsupported (it verified before
//! the retag was checked), but it is never reported as undefined behavior.
use std::fmt::Debug;

#[kani::proof]
fn ctl_unsupported_valid_cells_dyn() {
    let x: u32 = 5;
    let q: *const dyn Debug = &x as *const u32 as *const dyn Debug;
    let r: &dyn Debug = unsafe { &*q };
    let _t = r as *const dyn Debug;
}
