// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT

// kani-flags: -Z loop-contracts

//! A loop with a contract that allocates memory fails: the write set CBMC makes for the loop never
//! allows allocation, so no run of such a loop verifies. Kani's aliasing checks rely on it, as
//! memory an earlier iteration allocated would not be havocked where the checked iteration starts.

#![feature(stmt_expr_attributes)]
#![feature(proc_macro_hygiene)]

#[kani::proof]
fn loop_contract_allocation_fails() {
    let mut s: u32 = 0;
    let mut i: u32 = 0;
    #[kani::loop_invariant(i <= 3)]
    while i < 3 {
        let b = Box::new(i);
        s = s.wrapping_add(*b);
        i += 1;
    }
    let _ = s;
}
