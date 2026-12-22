// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! The stub's result is any `Wrap` of its `Arbitrary`, which only gives the null pointer, so its
//! postcondition cuts every execution where `c` holds, among them the one with undefined behavior
//! after the call; executions where `c` does not hold return, so the covers around the call are
//! satisfied. The ungated mode passes the gate only where every value havoc of the stub can produce
//! every value of its type: here it does not, so the run stays GATED.

pub struct Wrap(pub *mut u8);

// A value havoc that cannot produce what the body returns.
impl kani::Arbitrary for Wrap {
    fn any() -> Self {
        Wrap(core::ptr::null_mut())
    }
}

#[kani::footprint()]
#[kani::ensures(|r: &Wrap| !c || r.0 == p)]
fn wrap(p: *mut u8, c: bool) -> Wrap {
    Wrap(p)
}

#[kani::proof_for_contract(wrap)]
fn check_wrap() {
    let mut a: u8 = kani::any();
    let _ = wrap(&raw mut a, kani::any());
}

#[kani::proof]
#[kani::stub_verified(wrap)]
fn caller() {
    let c: bool = kani::any();
    let mut x = 0u8;
    let px = &raw mut x;
    let s = unsafe { &*px };
    let _w = wrap(px, c);
    if c {
        unsafe { *px = 1 };
        let _v = *s;
    }
}
