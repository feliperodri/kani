// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! A reference to `Option<[u8; 2]>` over the tag 2, which the body matches on: the predicate does not check the tag of
//! an enum whose layout is an aggregate, so the stub stays GATED. Miri: UB (an invalid tag at the match).

#![allow(unused)]

#[cfg_attr(kani, kani::footprint(rd(r)))]
fn g(r: &Option<[u8; 2]>) -> u8 {
    match *r {
        Some(a) => a[0],
        None => 1,
    }
}

#[cfg(kani)]
#[kani::proof_for_contract(g)]
#[kani::pointer_harness(16)]
fn check_g() {
    let a: Option<[u8; 2]> = kani::any();
    let _ = g(&a);
}

fn caller_body() {
    let x: [u8; 3] = [2, 0, 0];
    let r: &Option<[u8; 2]> = unsafe { &*(&raw const x as *const Option<[u8; 2]>) };
    let _ = g(r);
}

#[cfg(kani)]
#[kani::proof]
#[kani::stub_verified(g)]
fn caller() {
    caller_body()
}

fn main() {
    caller_body()
}
