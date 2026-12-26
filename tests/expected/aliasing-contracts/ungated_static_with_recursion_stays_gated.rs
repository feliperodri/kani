// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! A static source with recursion: the ungated mode keeps the stub's gate, since no stub theorem
//! covers the two together. Without the recursion, the caller verifies
//! (`ungated_static_integer_verified`). Miri: no undefined behavior.

static mut N: u8 = 0;

#[cfg_attr(kani, kani::footprint(rd(static N), rd(p)))]
#[cfg_attr(kani, kani::requires(n <= 1))]
#[cfg_attr(kani, kani::recursion)]
unsafe fn f(p: *mut u8, n: u8) -> u8 {
    if n > 0 { unsafe { f(p, n - 1) } } else { unsafe { (*p).wrapping_add(N) } }
}

#[cfg(kani)]
#[kani::proof_for_contract(f)]
#[kani::pointer_harness(1)]
fn check_f() {
    let mut a: u8 = kani::any();
    let _ = unsafe { f(&raw mut a, kani::any()) };
}

fn caller_body() {
    unsafe { N = 3 };
    let mut x = 1u8;
    let px = &raw mut x;
    let s: &u8 = unsafe { &*px };
    let _ = unsafe { f(px, 1) };
    let _v = *s;
}

#[cfg(kani)]
#[kani::proof]
#[kani::stub_verified(f)]
fn caller() {
    caller_body()
}

fn main() {
    caller_body()
}
