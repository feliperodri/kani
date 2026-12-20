// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints

//! A loop with an invariant, checked without `-Z loop-contracts` (CBMC unwinds it), in a
//! compilation with footprints: the loop runs unwound, with no head, so nothing over-approximates
//! the run, and the undefined behavior after the loop (a write through `p` disables `r`, then `r`
//! writes) is reported without a label. Every label a unit can set has its own check, and the
//! check without a label fails for any other value.

#![feature(stmt_expr_attributes)]
#![feature(proc_macro_hygiene)]

#[kani::proof]
#[kani::unwind(2)]
fn ub_after_unwound_loop() {
    let mut i: u8 = 0;
    #[kani::loop_invariant(i <= 3)]
    while i < 0 {
        i += 1;
    }
    let mut x: u8 = 0;
    let p: *mut u8 = &raw mut x;
    let r: &mut u8 = unsafe { &mut *p };
    unsafe { *p = 7 };
    *r = i;
}
