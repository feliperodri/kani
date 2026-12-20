// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! A loop with an invariant, checked without `-Z loop-contracts` (CBMC unwinds it): in its
//! second iteration a write through `p` disables `r`, and the third iteration writes through
//! `r`, which is undefined behavior. The checks follow the unwound iterations and report it.

#![feature(stmt_expr_attributes)]
#![feature(proc_macro_hygiene)]

#[kani::proof]
#[kani::unwind(4)]
fn ub_loop_invariant_unwound() {
    let mut x: u8 = 0;
    let p: *mut u8 = &raw mut x;
    let r: &mut u8 = unsafe { &mut *p };
    let mut i: u8 = 0;
    #[kani::loop_invariant(i <= 3)]
    while i < 3 {
        *r = i;
        if i == 1 {
            unsafe { *p = 7 };
        }
        i += 1;
    }
}
