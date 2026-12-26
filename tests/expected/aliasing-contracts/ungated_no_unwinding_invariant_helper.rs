// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options -Z loop-contracts --no-unwinding-checks --default-unwind 2 --cbmc-args --object-bits 12

//! With `--no-unwinding-checks`, a loop invariant of the footprint function calls a helper whose
//! loop (no contract) runs past the unwind bound where `v > 3`: the bound cuts those executions, in
//! which the body has undefined behavior (Miri: UB in `main`, which passes `7`). The caller of the
//! stub does not verify: the run turned off unwinding checks, so the ungated mode counts no footprint
//! proof from it (GATED), although the loop with a contract alone would not keep the gate closed.

#![cfg_attr(kani, feature(stmt_expr_attributes, proc_macro_hygiene))]
#![allow(unused)]
fn spin(v: u8) -> bool {
    let mut j: u32 = 0;
    if v > 3 {
        while j < 1000 {
            j += 1;
        }
    }
    true
}

#[cfg_attr(kani, kani::footprint(rd(p)))]
unsafe fn g(p: *const u8) {
    let v = unsafe { *p };
    let mut x = 1u8;
    let px = &raw mut x;
    let r = unsafe { &mut *px };
    let mut i: u8 = 0;
    #[cfg_attr(kani, kani::loop_invariant(i <= 1 && spin(v)))]
    #[cfg_attr(kani, kani::loop_modifies(&i))]
    while i < 1 {
        i += 1;
    }
    if v > 3 {
        unsafe { *px = 2 };
        *r = 3;
    }
}

#[cfg(kani)]
#[kani::proof_for_contract(g)]
#[kani::pointer_harness(1)]
fn check_g() {
    let a: u8 = kani::any();
    unsafe { g(&raw const a) };
}

#[cfg(kani)]
#[kani::proof]
#[kani::stub_verified(g)]
fn caller() {
    let a: u8 = 7;
    unsafe { g(&raw const a) };
}

fn main() {
    let a = 7u8;
    unsafe { g(&raw const a) };
}
