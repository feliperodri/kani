// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! The word of a static's initial data, copied into a local byte array: `P` holds `&raw mut Y`,
//! the caller copies its 8 bytes into `[u8; 8]` with `copy_nonoverlapping` and passes a reference
//! to the array, and the body loads the pointer back and writes `Y` only where it is `Y`'s
//! address, which the proof's own array never holds. No pointer of the call points into `Y`, and
//! the array holds a pointer into `Y` that is not initial data: the copy out of `P` sets the
//! escape bit (GATED). Miri: the write through the loaded pointer disables `m`, and the write
//! through `m` after the call is undefined behavior.

static mut Y: u8 = 0;
static mut P: *mut u8 = &raw mut Y;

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
    unsafe { core::ptr::copy_nonoverlapping(&raw const P as *const u8, buf.as_mut_ptr(), 8) };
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
