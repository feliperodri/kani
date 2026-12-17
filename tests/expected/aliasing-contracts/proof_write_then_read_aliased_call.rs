// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --cbmc-args --object-bits 12

//! The harness also calls with `p` pointing into `*r`, where the footprint's own accesses (and the
//! body's) are undefined behavior: the proof assumes them away for the most general caller, but
//! checks them in the execution where the havoc chose the harness's own state, which reports the
//! harness's undefined behavior at the proof's own call.

#[kani::footprint(wr(r), rd(p))]
#[kani::modifies(r)]
unsafe fn write_then_read(r: &mut u8, p: *const u8) -> u8 {
    *r = 1;
    unsafe { *p }
}

// Separate allocations, and `p` pointing into `*r`: both placements of the two sources.
#[kani::proof_for_contract(write_then_read)]
fn check_write_then_read() {
    let mut a: u8 = kani::any();
    let b: u8 = kani::any();
    if kani::any() {
        unsafe { write_then_read(&mut a, &b as *const u8) };
    } else {
        let p = &raw mut a;
        unsafe { write_then_read(&mut *p, p) };
    }
}
