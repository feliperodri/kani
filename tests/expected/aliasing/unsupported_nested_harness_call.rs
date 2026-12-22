// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks

//! A harness makes a raw pointer and a shared reference to `x`, then calls another harness as a
//! function: the second start of the checks in one run fails as unsupported, rather than start the
//! monitor over. Miri: the read through `s` after the write through `q` is undefined behavior.

fn inner_body() {}

#[cfg(kani)]
#[kani::proof]
fn inner() {
    inner_body()
}

fn run_inner() {
    #[cfg(kani)]
    inner();
    #[cfg(not(kani))]
    inner_body();
}

fn outer_body() {
    let mut x = 0u8;
    let p = &raw mut x;
    let s: &u8 = unsafe { &*p };
    run_inner();
    let q: &mut u8 = unsafe { &mut *p };
    *q = 1;
    let _v = *s;
}

#[cfg(kani)]
#[kani::proof]
fn outer() {
    outer_body()
}

fn main() {
    outer_body()
}
