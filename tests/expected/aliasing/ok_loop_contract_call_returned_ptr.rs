// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z loop-contracts
//! A loop with a contract that makes a raw pointer with a call each iteration (`as_ptr`) and
//! passes it to another (`add`) before reading through the result. The calls reach memory only
//! through what they are passed, so the root tag of the allocation is no root of the loop, and
//! the slice's reference stays usable at the head.
#![cfg_attr(kani, feature(stmt_expr_attributes, proc_macro_hygiene))]

pub fn scan(v: &[u8]) -> usize {
    let mut index = 0;
    let len = v.len();
    #[cfg_attr(kani, kani::loop_invariant(index <= len))]
    while index < len {
        let ptr = v.as_ptr();
        let _b = unsafe { *ptr.add(index) };
        index += 1;
    }
    index
}

#[cfg_attr(kani, kani::proof)]
fn ok_loop_contract_call_returned_ptr() {
    let string: [u8; 8] = kani::any();
    let slice = kani::slice::any_slice_of_array(&string);
    let n = scan(slice);
    assert!(n <= slice.len());
}
