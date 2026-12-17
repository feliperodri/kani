// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --cbmc-args --object-bits 12

//! Mutual recursion: `pong`, which the proof's target calls, calls it back. Kani detects the
//! recursion and replaces that call by the target's footprint stub, the induction hypothesis;
//! `pong`'s body runs inside the proof, checked. The stub's gate fails inside the proof.

#[kani::footprint(rd(p))]
#[kani::modifies(p)]
unsafe fn ping(p: *mut u8, n: u8) -> u8 {
    if n == 0 { unsafe { *p } } else { unsafe { pong(p) } }
}

unsafe fn pong(p: *mut u8) -> u8 {
    unsafe { ping(p, 0) }
}

#[kani::proof_for_contract(ping)]
fn check_ping() {
    let mut x: u8 = kani::any();
    let n: u8 = kani::any();
    kani::assume(n <= 1);
    let _ = unsafe { ping(&raw mut x, n) };
}
