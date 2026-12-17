// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --cbmc-args --object-bits 12

//! The function returns a pointer to memory it allocated, which its footprint keeps as a borrow of
//! its argument: such a keep fails, since keeps of fresh memory are not supported yet. In the
//! instance that tracks the fresh object no slot is filled at the snapshot, so the bits' comparison
//! holds for any tag, and the proof would verify if the end check did not fail such keeps. No
//! undefined behavior: the footprint is wrong, not the program.

#[kani::footprint(rd(p), returns(keep_mut(p)))]
fn copy_to_heap(p: *const u8) -> *mut u8 {
    Box::into_raw(Box::new(unsafe { *p }))
}

#[kani::proof_for_contract(copy_to_heap)]
fn check_copy_to_heap() {
    let x: u8 = kani::any();
    let p = copy_to_heap(&raw const x);
    core::mem::forget(p);
}
