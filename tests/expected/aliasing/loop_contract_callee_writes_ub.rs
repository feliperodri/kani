// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z loop-contracts -Z stubbing -Z unstable-options --cbmc-args --object-bits 12
//! The control of `loop_contract_stub_writes_fails_closed`: `touch` itself writes through its
//! argument, and nothing is stubbed. The loop's roots count the write, so `j`, a shared reborrow of
//! `r` made before the loop, is no slot that the loop writes through, and the head lets it be
//! invalid: the read through `j` after the loop is reported as undefined behavior. Miri: undefined
//! behavior at the same read.
#![cfg_attr(kani, feature(stmt_expr_attributes, proc_macro_hygiene))]

#[inline(never)]
fn touch(q: &mut u8) -> u8 {
    *q = 1;
    0
}

fn harness_body() {
    let mut x = 0u8;
    let r: &mut u8 = &mut x;
    *r = 5;
    let xp: *mut u8 = r as *mut u8;
    let j: *const u8 = &*r;
    let mut i: u8 = 0;
    #[cfg_attr(kani, kani::loop_invariant(i <= 1))]
    #[cfg_attr(kani, kani::loop_modifies(&i, xp))]
    while i < 1 {
        let _ = touch(&mut *r);
        i += 1;
    }
    let _ = xp;
    let _v = unsafe { *j };
}

#[cfg(kani)]
#[kani::proof]
fn real_loop() {
    harness_body()
}

fn main() {
    harness_body()
}
