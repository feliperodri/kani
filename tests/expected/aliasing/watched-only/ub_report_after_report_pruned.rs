// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! Two writes through a reference that a write through its parent disabled. Miri: UB at the first.
//! The second write is undefined behavior through the same tag, but every execution that reaches
//! it has reported the first, and the proof's no-false-alarm theorem covers no report after an
//! earlier one: the watched-tag monitor gives none (`WATCHED_OPT_PRUNE`), so the second write's
//! check passes and the harness fails at the first.

#[kani::proof]
fn ub_report_after_report_pruned() {
    let mut x = 0u8;
    let p = &raw mut x;
    let r = unsafe { &mut *p };
    unsafe { *p = 1 };
    *r = 2;
    *r = 3;
}
