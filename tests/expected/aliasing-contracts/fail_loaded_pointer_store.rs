// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --harness check_reshare --cbmc-args --object-bits 12

//! The function reborrows through a pointer it loads from memory that existed at the call, a path
//! source that footprints do not describe yet: the proof forgets the tags stored there, so the
//! access fails as undecided.

struct Slot {
    ptr: *mut u8,
}

#[kani::footprint(rd(out), wr(out), stores((*out).ptr = keep_shr(out)))]
#[kani::modifies(&out.ptr)]
unsafe fn reshare(out: &mut Slot) {
    let r: &u8 = unsafe { &*out.ptr };
    out.ptr = r as *const u8 as *mut u8;
}

#[kani::proof_for_contract(reshare)]
fn check_reshare() {
    let mut a: u8 = kani::any();
    let mut s = Slot { ptr: &raw mut a };
    unsafe { reshare(&mut s) };
}
