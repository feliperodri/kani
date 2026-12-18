// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT

// kani-flags: -Z loop-contracts

//! A loop with a contract in a function called inside another such loop checks its write set
//! against the enclosing loop's: CBMC passes the loop's write set to the call. The callee's own
//! locals, such as its loop's counter, need no clause of the enclosing loop. Kani's aliasing
//! checks rely on it, as they take the loops of a call inside an iteration as loops inside that
//! iteration.

#![feature(stmt_expr_attributes)]
#![feature(proc_macro_hygiene)]

fn bump(x: &mut u32) {
    let mut j: u8 = 0;
    #[kani::loop_invariant(j <= 2)]
    #[kani::loop_modifies(&*x, &j)]
    while j < 2 {
        *x = x.wrapping_add(1);
        j += 1;
    }
}

#[kani::proof]
fn outer_clause_without_x() {
    let mut x: u32 = 0;
    let mut i: u8 = 0;
    #[kani::loop_invariant(i <= 2)]
    #[kani::loop_modifies(&i)]
    while i < 2 {
        bump(&mut x);
        i += 1;
    }
}

#[kani::proof]
fn outer_clause_with_x() {
    let mut x: u32 = 0;
    let mut i: u8 = 0;
    #[kani::loop_invariant(i <= 2)]
    #[kani::loop_modifies(&i, &x)]
    while i < 2 {
        bump(&mut x);
        i += 1;
    }
}
