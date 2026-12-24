// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z loop-contracts

//! The form of `loop-contract-macro-exits` that the body of a closure accepts: a `return` that a
//! macro expands to in a loop clause that Kani evaluates in the function, which would leave the
//! function before the loop runs. The check of the clause effects reports it; the C library's
//! `exit` is in `loop-contract-macro-exits-foreign`.

#![feature(stmt_expr_attributes, proc_macro_hygiene)]

macro_rules! or_return {
    ($v:expr, $t:expr) => {{
        if true {
            return $v;
        }
        $t
    }};
}

fn decreases_return() {
    let mut i: u8 = 0;
    #[kani::loop_invariant(i <= 3)]
    #[kani::loop_decreases(or_return!((), 3 - i))]
    while i < 3 {
        i += 1;
    }
    assert!(i == 3);
}

fn invariant_return_with_prev() -> bool {
    let mut i: u8 = 0;
    #[kani::loop_invariant(i <= 3 && prev(i) < 3 && or_return!(true, true))]
    while i < 3 {
        i += 1;
    }
    false
}

#[kani::proof]
fn check() {
    decreases_return();
    let _ = invariant_return_with_prev();
}
