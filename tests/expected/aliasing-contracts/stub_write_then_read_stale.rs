// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --harness stale_after_call --cbmc-args --object-bits 12

//! The entry retag and the write of the stub disable the caller's sibling `s`: undefined behavior
//! at `*s = 3`, after the call.

#[kani::footprint(wr(r), rd(p))]
#[kani::modifies(r)]
unsafe fn write_then_read(r: &mut u8, p: *const u8) -> u8 {
    *r = 1;
    unsafe { *p }
}

// Separate allocations: a harness without undefined behavior. The proof's havoc covers every
// state of a caller; a placement where the footprint's own accesses are undefined behavior is
// the caller's to avoid, which the stub checks.
#[kani::proof_for_contract(write_then_read)]
fn check_write_then_read() {
    let mut a: u8 = kani::any();
    let b: u8 = kani::any();
    unsafe { write_then_read(&mut a, &b as *const u8) };
}

#[kani::proof]
#[kani::stub_verified(write_then_read)]
fn stale_after_call() {
    let mut x = 0u8;
    let y = 5u8;
    let p = &raw mut x;
    let s = unsafe { &mut *p };
    unsafe { write_then_read(&mut *p, &y as *const u8) };
    *s = 3;
}
