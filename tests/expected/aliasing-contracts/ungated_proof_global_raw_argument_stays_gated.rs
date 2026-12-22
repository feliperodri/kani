// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! As `ungated_proof_global_argument_stays_gated`, with a raw pointer argument whose pointee does
//! not fit the generated harness's window, so the proof runs only the harness's own pointer into
//! the global (GATED). Miri: reading `s` is undefined behavior.

static mut G: [u8; 8] = [0; 8];

#[cfg_attr(kani, kani::footprint(rd(p)))]
unsafe fn f(p: *mut [u8; 8]) -> u8 {
    if p != &raw mut G {
        unsafe { (*p)[0] = 9 };
    }
    unsafe { (*p)[0] }
}

#[cfg(kani)]
#[kani::proof_for_contract(f)]
#[kani::pointer_harness(4)]
fn check_f() {
    unsafe { G = kani::any() };
    let _ = unsafe { f(&raw mut G) };
}

fn caller_body() {
    let mut x = [0u8; 8];
    let px = &raw mut x;
    let s: &[u8; 8] = unsafe { &*px };
    let _ = unsafe { f(px) };
    let _v = s[0];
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
