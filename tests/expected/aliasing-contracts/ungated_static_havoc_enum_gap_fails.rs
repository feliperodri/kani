// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! A static source whose bytes a caller can leave as the tag 3 of an enum whose tags are 0 and 5, which no value of
//! the static's type has: the body writes through `q`, outside its footprint, where it reads them.
//! The proof's harness stores a value of the type first, but in the ungated mode the proof's
//! top-level call gives every writable static every byte pattern, so the proof reaches the write
//! and fails.

#[repr(u8)]
#[derive(Clone, Copy)]
enum E {
    A = 0,
    B = 5,
}

static mut S: E = E::A;

#[kani::footprint(rd(static S), rd(q))]
unsafe fn peek(q: *mut u8) -> u8 {
    if unsafe { (&raw const S as *const u8).read() } == 3 {
        unsafe { *q = 9 };
    }
    unsafe { *q }
}

#[kani::proof_for_contract(peek)]
fn check_peek() {
    unsafe { S = E::B };
    let mut c: u8 = kani::any();
    let _ = unsafe { peek(&raw mut c) };
}
