// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --harness aliased_call --cbmc-args --object-bits 12

//! A mutable reference to a `!Unpin` type is not retagged, so it has no protector: an unprotected
//! source, which with `q` at the same written byte makes the stub fail closed.

use std::marker::PhantomPinned;

struct Pinned {
    v: u8,
    _pin: PhantomPinned,
}

impl kani::Arbitrary for Pinned {
    fn any() -> Self {
        Pinned { v: kani::any(), _pin: PhantomPinned }
    }
}

#[kani::footprint(rd(q), wr(s), wr(q))]
#[kani::modifies(s, q)]
unsafe fn pinned_then_raw(s: &mut Pinned, q: *mut u8) {
    let r = unsafe { &mut *q };
    s.v = 1;
    *r = 2;
}

#[kani::proof_for_contract(pinned_then_raw)]
fn check_pinned_then_raw() {
    let mut x = Pinned { v: kani::any(), _pin: PhantomPinned };
    let mut y: u8 = kani::any();
    unsafe { pinned_then_raw(&mut x, &raw mut y) };
}

#[kani::proof]
#[kani::stub_verified(pinned_then_raw)]
fn aliased_call() {
    let mut x = Pinned { v: 0, _pin: PhantomPinned };
    let p = &raw mut x;
    let q = unsafe { &raw mut (*p).v };
    unsafe { pinned_then_raw(&mut *p, q) };
}
