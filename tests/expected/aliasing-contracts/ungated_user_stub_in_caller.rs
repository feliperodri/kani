// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! The postcondition calls `allowed`, which the caller replaces with a mock that assumes: the walk
//! of the stub's clauses reads the original body. The ungated mode counts no harness that uses
//! `#[kani::stub]`: GATED. The clause effect check, which instruments the mock that the caller
//! runs, reports its assumption as a failure of the clause.

fn allowed(_k: u8) -> bool {
    true
}

fn allowed_mock(k: u8) -> bool {
    kani::assume(k != 1);
    true
}

#[kani::ensures(|_v: &u8| allowed(k))]
#[kani::footprint(rd(p))]
unsafe fn peek(p: *const u8, k: u8) -> u8 {
    let _ = k;
    unsafe { *p }
}

#[kani::proof_for_contract(peek)]
#[kani::pointer_harness(1)]
fn check_peek() {
    let a: u8 = kani::any();
    let _ = unsafe { peek(&raw const a, kani::any()) };
}

#[kani::proof]
#[kani::stub_verified(peek)]
#[kani::stub(allowed, allowed_mock)]
fn caller() {
    let k: u8 = kani::any();
    let mut x = 0u8;
    let px = &raw mut x;
    let _ = unsafe { peek(px, k) };
    if k == 1 {
        let first = unsafe { &mut *px };
        let second = unsafe { &mut *px };
        *second = 1;
        *first = 2;
    }
}
