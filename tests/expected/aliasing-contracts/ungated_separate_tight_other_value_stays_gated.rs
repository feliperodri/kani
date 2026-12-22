// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! The proof's harness passes a slice of length 2 that is its whole array, or one of length 1 that
//! starts inside it. The separate cover holds for the first, but the caller's length is the
//! second's, whose execution is not tight: the record counts the separate case only if every
//! execution with the harness's own pointers is tight (GATED). Miri: the offset is out of bounds,
//! undefined behavior.

#[cfg_attr(kani, kani::footprint(rd(s)))]
fn before(s: &[u8]) -> u8 {
    if s.len() == 1 {
        let _p = unsafe { s.as_ptr().sub(1) };
    }
    0
}

#[cfg(kani)]
#[kani::proof_for_contract(before)]
#[kani::pointer_harness(4)]
fn check_before() {
    let arr: [u8; 2] = kani::any();
    let s: &[u8] = if kani::any() { &arr } else { &arr[1..] };
    let _ = before(s);
}

fn caller_body() {
    let x = [7u8];
    let _ = before(&x);
}

#[cfg(kani)]
#[kani::proof]
#[kani::stub_verified(before)]
fn caller() {
    caller_body()
}

fn main() {
    caller_body()
}
