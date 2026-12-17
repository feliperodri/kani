// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --harness caller --cbmc-args --object-bits 12

//! The same with a value contract, without footprint: the replaced call inside the precondition,
//! which the checks used to skip as a specification, fails as unsupported.

#[derive(Clone, Copy)]
struct Narrow(u8);

impl kani::Arbitrary for Narrow {
    fn any() -> Narrow {
        Narrow(0)
    }
}

#[kani::ensures(|n: &Narrow| n.0 == v)]
fn wrap(v: u8) -> Narrow {
    Narrow(v)
}

#[kani::proof_for_contract(wrap)]
fn check_wrap() {
    let _ = wrap(kani::any());
}

#[kani::requires(wrap(v).0 <= 255)]
fn guarded(v: u8) {
    let _ = v;
}

#[kani::proof]
#[kani::stub_verified(wrap)]
fn caller() {
    let mut x: u8 = kani::any();
    guarded(x);
    let px = &raw mut x;
    if x != 0 {
        let first = unsafe { &mut *px };
        let second = unsafe { &mut *px };
        *second = 1;
        *first = 2;
    }
}
