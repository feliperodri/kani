// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! A static source whose bytes a caller can leave as the tag 2 of an `Option<[u8; 2]>`, whose tags are 0 and 1, which no value of
//! the static's type has: the body writes through `q`, outside its footprint, where it reads them.
//! The proof's harness stores a value of the type first, but in the ungated mode the proof's
//! top-level call gives every writable static every byte pattern, so the proof reaches the write
//! and fails.

static mut S: Option<[u8; 2]> = None;

#[kani::footprint(rd(static S), rd(q))]
unsafe fn peek(q: *mut u8) -> u8 {
    if unsafe { (&raw const S as *const u8).read() } == 2 {
        unsafe { *q = 9 };
    }
    unsafe { *q }
}

#[kani::proof_for_contract(peek)]
fn check_peek() {
    unsafe { S = Some([1, 2]) };
    let mut c: u8 = kani::any();
    let _ = unsafe { peek(&raw mut c) };
}
