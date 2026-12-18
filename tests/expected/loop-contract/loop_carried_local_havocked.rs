// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT

// kani-flags: -Z loop-contracts

//! A value the loop carries from one iteration to the next, in a variable set before the loop, is
//! havocked where the checked iteration starts: the invariant says nothing of it, so after the
//! loop it may be any value. Kani's aliasing checks rely on it, as the checked iteration must
//! start from the values of the iteration it stands for.

#![feature(stmt_expr_attributes)]
#![feature(proc_macro_hygiene)]

#[kani::proof]
fn loop_carried_local_havocked() {
    let mut acc: u8 = 0;
    let mut i: u8 = 0;
    #[kani::loop_invariant(i <= 4)]
    while i < 4 {
        acc = acc.wrapping_add(1);
        i += 1;
    }
    assert!(acc != 7);
}
