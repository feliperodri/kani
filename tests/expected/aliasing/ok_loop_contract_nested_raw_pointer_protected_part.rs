// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z loop-contracts
//! A loop with a contract inside another one, in a function whose argument `v`, a protected
//! shared reference, covers part of an array. The inner loop reads through a raw pointer that the
//! outer loop takes from `v` and offsets, so the inner root covers the whole array, while the outer
//! root `v` counts only at `v`'s bytes. At a byte of the array outside `v`, which no access
//! reaches, the inner head must not let `v` become initialized: the outer loop assumes it stays
//! as it was. Miri: no UB.
#![cfg_attr(kani, feature(stmt_expr_attributes))]
#![cfg_attr(kani, feature(proc_macro_hygiene))]

fn skip_ascii_runs(v: &[u8]) -> usize {
    let len = v.len();
    let mut index = 0;
    #[cfg_attr(kani, kani::loop_invariant(index <= len + 1))]
    while index < len {
        let ptr = v.as_ptr();
        #[cfg_attr(kani, kani::loop_invariant(index <= len))]
        while index < len && unsafe { *ptr.add(index) } < 128 {
            index += 1;
        }
        index += 1;
    }
    index
}

#[cfg_attr(kani, kani::proof)]
fn ok_loop_contract_nested_raw_pointer_protected_part() {
    #[cfg(kani)]
    let a: [u8; 4] = kani::any();
    #[cfg(not(kani))]
    let a: [u8; 4] = [1, 200, 3, 4];
    let n = skip_ascii_runs(&a[1..3]);
    assert!(n <= 3);
}

fn main() {
    ok_loop_contract_nested_raw_pointer_protected_part();
}
