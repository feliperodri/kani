// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options -Z loop-contracts --cbmc-args --object-bits 12

//! A static source with a loop with a contract whose invariant has a `kani::alias` predicate: the
//! ungated mode keeps the stub's gate, since no stub theorem covers the two together. Without the
//! loop, the caller verifies (`ungated_static_integer_verified`). Miri: no undefined behavior.

#![cfg_attr(kani, feature(stmt_expr_attributes, proc_macro_hygiene))]

static mut N: u8 = 0;

#[cfg_attr(kani, kani::footprint(rd(static N), rd(p)))]
unsafe fn f(p: *mut u8) -> u8 {
    let r = unsafe { &*p };
    let mut acc = 0u8;
    let mut i: u8 = 0;
    #[cfg_attr(kani, kani::loop_invariant(i <= 2 && kani::alias::usable_rd(&r)))]
    #[cfg_attr(kani, kani::loop_modifies(&i, &acc))]
    while i < 2 {
        acc = acc.wrapping_add(unsafe { N });
        i += 1;
    }
    acc.wrapping_add(*r)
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
