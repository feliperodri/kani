// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z loop-contracts -Z function-contracts -Z stubbing -Z unstable-options --cbmc-args --object-bits 12

//! Proofs of the true footprint `rd(v)` of slice scans with a loop contract: a raw pointer made
//! from the argument in each iteration, safe indexing, the same with a `loop_modifies` clause, and
//! an array reference. In the proof the body runs in the contract's modifies wrapper, which
//! captures each argument through a shared reference to the local that holds it; the loop's roots
//! read the argument through that capture as the function itself reads its own local. Each proof
//! verifies (Miri: no undefined behavior on any sub-slice).

#![feature(stmt_expr_attributes, proc_macro_hygiene)]

#[kani::footprint(rd(v))]
pub fn scan_ptr(v: &[u8]) -> usize {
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

#[kani::footprint(rd(v))]
pub fn scan_index(v: &[u8]) -> usize {
    let mut index = 0;
    let len = v.len();
    #[kani::loop_invariant(index <= len)]
    while index < len {
        let _b = v[index];
        index += 1;
    }
    index
}

#[kani::footprint(rd(v))]
pub fn scan_modifies(v: &[u8]) -> usize {
    let mut index = 0;
    let len = v.len();
    #[kani::loop_invariant(index <= len)]
    #[kani::loop_modifies(&index)]
    while index < len {
        let ptr = v.as_ptr();
        let _b = unsafe { *ptr.add(index) };
        index += 1;
    }
    index
}

#[kani::footprint(rd(v))]
pub fn scan_array(v: &[u8; 4]) -> usize {
    let mut index = 0;
    #[kani::loop_invariant(index <= 4)]
    while index < 4 {
        let ptr = v.as_ptr();
        let _b = unsafe { *ptr.add(index) };
        index += 1;
    }
    index
}

#[kani::proof_for_contract(scan_ptr)]
fn check_scan_ptr() {
    let string: [u8; 4] = kani::any();
    let slice = kani::slice::any_slice_of_array(&string);
    let _ = scan_ptr(slice);
}

#[kani::proof_for_contract(scan_index)]
fn check_scan_index() {
    let string: [u8; 4] = kani::any();
    let slice = kani::slice::any_slice_of_array(&string);
    let _ = scan_index(slice);
}

#[kani::proof_for_contract(scan_modifies)]
fn check_scan_modifies() {
    let string: [u8; 4] = kani::any();
    let slice = kani::slice::any_slice_of_array(&string);
    let _ = scan_modifies(slice);
}

#[kani::proof_for_contract(scan_array)]
fn check_scan_array() {
    let string: [u8; 4] = kani::any();
    let _ = scan_array(&string);
}
