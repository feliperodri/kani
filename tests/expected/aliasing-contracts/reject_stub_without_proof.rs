// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --cbmc-args --object-bits 12

//! A footprint stub relies on a proof of the footprint: Kani rejects a `stub_verified` target
//! without a `proof_for_contract` harness in the crate.

#[kani::footprint(rd(p))]
#[kani::requires(true)]
unsafe fn peek_unproved(p: *const u8) -> u8 {
    unsafe { *p }
}

#[kani::proof]
#[kani::stub_verified(peek_unproved)]
fn use_unproved() {
    let x = 1u8;
    let _ = unsafe { peek_unproved(&x as *const u8) };
}
