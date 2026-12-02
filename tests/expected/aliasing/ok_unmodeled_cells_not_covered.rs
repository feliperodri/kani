// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! Shared references whose cell layout the checks do not know, created where they cannot reach
//! the tracked byte: of a zero-sized `dyn` value, and an `Option<&dyn _>` argument that is
//! `None` (Miri retags only the active variant). Both verify.
use std::fmt::Debug;

#[derive(Debug)]
struct Zst;

#[inline(never)]
fn f(o: Option<&dyn Debug>) -> bool {
    o.is_none()
}

#[kani::proof]
fn ok_unmodeled_cells_not_covered() {
    let z = Zst;
    let q: *const dyn Debug = &z as *const Zst as *const dyn Debug;
    let r: &dyn Debug = unsafe { &*q };
    let _t = r as *const dyn Debug;
    assert!(f(None));
}
