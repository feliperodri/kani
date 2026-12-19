// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z loop-contracts -Z function-contracts -Z stubbing -Z unstable-options --cbmc-args --object-bits 12

//! A raw pointer made from the argument before a loop with a contract, read at offsets in the loop
//! (`*ptr.add(index)`): the root of such a pointer counts for its whole allocation, as the loop's
//! accounting has no bound on the offsets, so the head may initialize the protected argument's node
//! at a byte that no iteration reads, which the footprint `rd(v)` rightly does not do there. The
//! proof fails (a precision limit). Deriving the pointer from the argument in each iteration
//! bounds the root by the argument's pointee, and that proof verifies (Miri: no undefined behavior
//! in either).

#![feature(stmt_expr_attributes, proc_macro_hygiene)]

#[kani::footprint(rd(v))]
pub fn scan_hoisted(v: &[u8]) -> usize {
    let mut index = 0;
    let len = v.len();
    let ptr = v.as_ptr();
    #[kani::loop_invariant(index <= len)]
    while index < len {
        let _b = unsafe { *ptr.add(index) };
        index += 1;
    }
    index
}

#[kani::footprint(rd(v))]
pub fn scan_rederived(v: &[u8]) -> usize {
    let mut index = 0;
    let len = v.len();
    #[kani::loop_invariant(index <= len)]
    while index < len {
        let ptr = v.as_ptr();
        let _b = unsafe { *ptr.add(index) };
        index += 1;
    }
    index
}

#[kani::proof_for_contract(scan_hoisted)]
fn check_hoisted() {
    let string: [u8; 4] = kani::any();
    let slice = kani::slice::any_slice_of_array(&string);
    let _ = scan_hoisted(slice);
}

#[kani::proof_for_contract(scan_rederived)]
fn check_rederived() {
    let string: [u8; 4] = kani::any();
    let slice = kani::slice::any_slice_of_array(&string);
    let _ = scan_rederived(slice);
}
