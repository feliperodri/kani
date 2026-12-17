// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --harness check_after --cbmc-args --object-bits 12

//! The returned pointer covers the byte after `p`, and is below the reborrow `m` the function wrote
//! at `p`'s byte, where `m` is Active: the lazy Reserved of a new borrow is above it, so the proof
//! fails, rightly (see `keep_ret_lazy_written_where_stub`).

#[kani::footprint(rd(p), wr(p), rd(p.bytes[1..2]), returns(keep_mut(p)))]
#[kani::modifies(p)]
#[kani::ensures(|k: &*mut u8| *k == p.wrapping_add(1))]
unsafe fn after(p: *mut u8) -> *mut u8 {
    let m: &mut u8 = unsafe { &mut *p };
    *m = 1;
    unsafe { &mut *(m as *mut u8).add(1) as *mut u8 }
}

#[kani::proof_for_contract(after)]
fn check_after() {
    let mut x: [u8; 2] = kani::any();
    let _ = unsafe { after(&raw mut x as *mut u8) };
}
