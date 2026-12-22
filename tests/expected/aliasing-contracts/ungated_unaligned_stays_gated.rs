// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! An unaligned pointer: `read(p: *const u16)` reads `*p` (footprint `rd(p)`), and the caller passes
//! a pointer one byte into a `[u16; 2]` (Miri: a misaligned read). The generated pointer harness
//! makes aligned pointers only, so no execution of the proof had this placement: GATED.

#[kani::footprint(rd(p))]
unsafe fn read(p: *const u16) -> u16 {
    unsafe { *p }
}

#[kani::proof_for_contract(read)]
#[kani::pointer_harness(2)]
fn check_read() {
    let b: u16 = kani::any();
    let _ = unsafe { read(&raw const b) };
}

#[kani::proof]
#[kani::stub_verified(read)]
fn caller() {
    let halves = [7u16, 8u16];
    let p = unsafe { (halves.as_ptr() as *const u8).add(1) } as *const u16;
    let _v = unsafe { read(p) };
}
