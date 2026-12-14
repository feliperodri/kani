// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks

// Control of `ub_enter_contract_clause_call`, `ub_enter_contract_clause_guard_call` and
// `ub_kanitool_marker_spec`: the harness without a bracket or a marker. The read of `s` after the
// write through `px` is reported.

#[kani::proof]
fn plain() {
    let mut x = 0u8;
    let px = &raw mut x;
    let s = unsafe { &*px };
    unsafe { *px = 1 };
    let _w = *s;
}
