// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options --harness caller --cbmc-args --object-bits 12

//! In the ungated mode, a footprint stub that another function's precondition calls: its events are
//! a specification's, but its postcondition still cuts the caller's executions (here every one
//! where `x != 0`, where the caller has undefined behavior). Its gate no longer passes while a
//! specification is evaluated: GATED.

#[derive(Clone, Copy)]
struct Narrow(u8);

// A value havoc that produces one value only, so that the postcondition cuts executions.
impl kani::Arbitrary for Narrow {
    fn any() -> Narrow {
        Narrow(0)
    }
}

#[kani::ensures(|n: &Narrow| n.0 == unsafe { *p })]
#[kani::footprint(rd(p))]
unsafe fn read_narrow(p: *const u8) -> Narrow {
    Narrow(unsafe { *p })
}

#[kani::proof_for_contract(read_narrow)]
#[kani::pointer_harness(1)]
fn check_read_narrow() {
    let a: u8 = kani::any();
    let _ = unsafe { read_narrow(&raw const a) };
}

// A function whose precondition calls the stubbed one: Kani asserts its contract, so the
// precondition runs, and with it the stub, whose postcondition keeps only `*p == 0`.
#[kani::requires(unsafe { read_narrow(q) }.0 <= 255)]
unsafe fn guarded(q: *const u8) {
    let _ = q;
}

#[kani::proof]
#[kani::stub_verified(read_narrow)]
fn caller() {
    let mut x: u8 = kani::any();
    let px = &raw mut x;
    unsafe { guarded(px) };
    if x != 0 {
        let first = unsafe { &mut *px };
        let second = unsafe { &mut *px };
        *second = 1;
        *first = 2;
    }
}
