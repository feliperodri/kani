// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --cbmc-args --object-bits 12

//! The proof's side of `ungated_range_temporary_stub.rs`. A range's bound borrows a temporary
//! `D(0)`, which the proof's checks allocate in specification mode. The borrow made it live past
//! the end of specification mode, so that its drop counted among the body's events, and the
//! footprint check failed on it (a false alarm). Now the drop runs in specification mode, and both
//! proofs are verified.

#[kani::footprint()]
fn id(b: bool) -> bool {
    b
}

#[kani::proof_for_contract(id)]
#[kani::pointer_harness(1)]
fn check_id() {
    let _ = id(kani::any());
}

struct D(u8);

impl Drop for D {
    fn drop(&mut self) {
        let _ = id(self.0 == 0);
    }
}

struct W {
    r: *const u8,
}

// The range is empty: its start is past its end.
#[kani::footprint(rd(p), rd(w.r), rd(p[(&D(0) as *const D as usize)..0]))]
#[kani::modifies(p)]
unsafe fn f(p: *mut u8, w: W) {
    if p as *const u8 == w.r {
        unsafe { *p = 9 };
    }
}

#[kani::proof_for_contract(f)]
#[kani::pointer_harness(1)]
fn check_f() {
    let mut a: u8 = kani::any();
    let b: u8 = kani::any();
    unsafe { f(&raw mut a, W { r: &raw const b }) };
}
