// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z loop-contracts
//! A loop with a contract that reads a shared slice and calls a function that writes through a
//! reference to another local. The callee writes only through what it is passed, so the root tag
//! of the slice's allocation is no write root of the loop, and the slice's reference stays
//! usable at the head.
#![cfg_attr(kani, feature(stmt_expr_attributes, proc_macro_hygiene))]

#[inline(never)]
fn bump(c: &mut usize) {
    *c += 1;
}

pub fn scan(v: &[u8]) -> usize {
    let mut index = 0;
    let mut count = 0;
    let len = v.len();
    #[cfg_attr(kani, kani::loop_invariant(index <= len && count == index))]
    #[cfg_attr(kani, kani::loop_modifies(&index, &count))]
    while index < len {
        let _b = v[index];
        bump(&mut count);
        index += 1;
    }
    count
}

#[cfg_attr(kani, kani::proof)]
fn ok_loop_contract_call_writes_local() {
    let string: [u8; 8] = kani::any();
    let slice = kani::slice::any_slice_of_array(&string);
    let n = scan(slice);
    assert!(n <= slice.len());
}
