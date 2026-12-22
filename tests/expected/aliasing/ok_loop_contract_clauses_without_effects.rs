// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z loop-contracts -Z unstable-options --cbmc-args --object-bits 12
//! Loop contracts whose clauses only read: an invariant that calls a function and reads the length
//! of a slice, `on_entry`, `prev`, `loop_decreases` and `loop_modifies`. None of them fails closed
//! (the functions with clauses that have an effect do, in
//! `loop_contract_clause_effects_fail_closed`). Miri: no undefined behavior.
#![cfg_attr(kani, feature(stmt_expr_attributes, proc_macro_hygiene))]

fn le(a: u8, b: u8) -> bool {
    a <= b
}

fn calls(n: u8) {
    let mut i: u8 = 0;
    #[cfg_attr(kani, kani::loop_invariant(le(i, n) && [1u8, 2].len() == 2))]
    #[cfg_attr(kani, kani::loop_modifies(&i))]
    while i < n {
        i += 1;
    }
    assert!(i == n);
}

fn on_entry(n: u8) {
    let mut i: u8 = 0;
    #[cfg_attr(kani, kani::loop_invariant(i <= n && on_entry(i) == 0))]
    while i < n {
        i += 1;
    }
    assert!(i == n);
}

fn prev(n: u8) {
    let mut i: u8 = 0;
    #[cfg_attr(kani, kani::loop_invariant(i <= n && prev(i) < n))]
    while i < n {
        i += 1;
    }
    assert!(i == n);
}

fn decreases(n: u8) {
    let mut x: u8 = n;
    #[cfg_attr(kani, kani::loop_invariant(x <= n))]
    #[cfg_attr(kani, kani::loop_decreases(x))]
    while x > 0 {
        x -= 1;
    }
    assert!(x == 0);
}

#[cfg(kani)]
mod harnesses {
    use super::*;

    #[kani::proof]
    fn check_calls() {
        calls(kani::any())
    }

    #[kani::proof]
    fn check_on_entry() {
        on_entry(kani::any())
    }

    #[kani::proof]
    fn check_prev() {
        prev(kani::any())
    }

    #[kani::proof]
    fn check_decreases() {
        decreases(kani::any())
    }
}

fn main() {
    calls(2);
    on_entry(2);
    prev(2);
    decreases(2);
}
