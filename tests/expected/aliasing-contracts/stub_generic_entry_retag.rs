// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --harness frozen_after_call --cbmc-args --object-bits 12

//! An empty footprint, at an instantiation with a mutable reference: the stub still runs the entry
//! retag, whose read through `r` freezes its Active child `q`.

#[kani::footprint()]
#[kani::requires(true)]
fn consume<T>(_t: T) {}

#[kani::proof_for_contract(consume)]
fn check_consume() {
    let mut a: u8 = kani::any();
    consume::<&mut u8>(&mut a);
}

#[kani::proof]
#[kani::stub_verified(consume)]
fn frozen_after_call() {
    let mut x = 0u8;
    let r = &mut x;
    let rp = r as *mut u8;
    let q = unsafe { &mut *rp };
    *q = 1;
    consume::<&mut u8>(r);
    *q = 2;
}
