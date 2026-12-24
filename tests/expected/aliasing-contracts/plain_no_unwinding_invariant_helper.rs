// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z loop-contracts -Z unstable-options --no-unwinding-checks --default-unwind 2 --cbmc-args --object-bits 12

//! Today's behavior outside the ungated mode: with `--no-unwinding-checks`, contracts and loop
//! contracts are checked only up to the unwind bound. A loop invariant calls a helper whose loop
//! (no contract) runs past the bound where `v > 3`; the bound cuts those executions, in which the
//! program has undefined behavior (Miri: UB at `*r = 3` in `main`, which passes `7`), so the
//! harness verifies, and CBMC warns that the result is only sound with unwinding assertions.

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

fn f(v: u8) {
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
#[kani::proof]
fn check_f() {
    f(kani::any())
}

fn main() {
    f(7)
}
