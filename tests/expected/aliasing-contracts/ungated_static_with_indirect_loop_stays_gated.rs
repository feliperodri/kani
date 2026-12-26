// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options -Z loop-contracts --cbmc-args --object-bits 12

//! A static source in a function that calls, through a function pointer, a function with a loop
//! with a contract: the check of the gate cannot follow the call, so it counts as anything the
//! callee may have, and the stub keeps its gate. Without the loop, the caller verifies
//! (`ungated_static_integer_verified`). Miri: no undefined behavior.

#![cfg_attr(kani, feature(stmt_expr_attributes, proc_macro_hygiene))]

static mut N: u8 = 0;

/// A loop with a contract, in a function that the footprint's function calls through a pointer.
fn spin(n: u8) -> u8 {
    let mut i: u8 = 0;
    #[cfg_attr(kani, kani::loop_invariant(i <= n))]
    #[cfg_attr(kani, kani::loop_modifies(&i))]
    while i < n {
        i += 1;
    }
    i
}

/// The function pointer, in a static that the footprint's function only reads.
static SPIN: fn(u8) -> u8 = spin;

#[cfg_attr(kani, kani::footprint(rd(static N), rd(p)))]
unsafe fn f(p: *mut u8) -> u8 {
    let g = SPIN;
    let acc = g(2);
    unsafe { (*p).wrapping_add(N).wrapping_add(acc) }
}

#[cfg(kani)]
#[kani::proof_for_contract(f)]
#[kani::pointer_harness(1)]
fn check_f() {
    let mut a: u8 = kani::any();
    let _ = unsafe { f(&raw mut a) };
}

fn caller_body() {
    unsafe { N = 3 };
    let mut x = 1u8;
    let px = &raw mut x;
    let s: &u8 = unsafe { &*px };
    let _ = unsafe { f(px) };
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
