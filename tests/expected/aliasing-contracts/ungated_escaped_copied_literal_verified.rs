// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! The control of `ungated_escaped_copied_word_stays_gated`: the same copy out of a string
//! literal, whose bytes hold no pointer. The copy sets no escape bit, the body never writes, and
//! the caller verifies. Miri: no undefined behavior.

static mut Y: u8 = 0;

#[cfg_attr(kani, kani::footprint(rd(q)))]
unsafe fn f(q: &[u8; 8]) -> u8 {
    let loaded = unsafe { core::ptr::read_unaligned(q.as_ptr() as *const *mut u8) };
    if loaded == &raw mut Y {
        unsafe { *loaded = 9 };
    }
    0
}

#[cfg(kani)]
#[kani::proof_for_contract(f)]
#[kani::pointer_harness(1)]
fn check_f() {
    let buf = [0u8; 8];
    let _ = unsafe { f(&buf) };
}

fn caller_body() {
    let m: &mut u8 = unsafe { &mut *(&raw mut Y) };
    let mut buf = [0u8; 8];
    unsafe { core::ptr::copy_nonoverlapping("abcdefgh".as_ptr(), buf.as_mut_ptr(), 8) };
    let _ = unsafe { f(&buf) };
    *m = 1;
}

#[cfg(kani)]
#[kani::proof]
#[kani::stub_verified(f)]
fn caller() {
    caller_body()
}

fn main() {
    caller_body()
}
