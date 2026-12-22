// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! `ungated_clauses_verified` with the clauses in both orders (`peek_fp_first`: the footprint
//! above `requires` and `ensures`): clauses that do not assume, so the callers verify, directly
//! and through a function pointer.

#[kani::footprint(rd(p))]
#[kani::requires(k < 4)]
#[kani::ensures(|r: &u8| *r == unsafe { *p })]
unsafe fn peek_fp_first(p: *const u8, k: u8) -> u8 {
    let _ = k;
    unsafe { *p }
}

#[kani::requires(k < 4)]
#[kani::ensures(|r: &u8| *r == unsafe { *p })]
#[kani::footprint(rd(p))]
unsafe fn peek_checked(p: *const u8, k: u8) -> u8 {
    let _ = k;
    unsafe { *p }
}

#[kani::proof_for_contract(peek_fp_first)]
#[kani::pointer_harness(1)]
fn check_peek_fp_first() {
    let a: u8 = kani::any();
    unsafe { peek_fp_first(&a, kani::any()) };
}

#[kani::proof_for_contract(peek_checked)]
#[kani::pointer_harness(1)]
fn check_peek_checked() {
    let a: u8 = kani::any();
    unsafe { peek_checked(&a, kani::any()) };
}

fn direct_body() {
    let x = 3u8;
    let v = unsafe { peek_fp_first(&x, 1) } + unsafe { peek_checked(&x, 1) };
    assert!(v == 6);
}

fn fnptr_body() {
    let x = 3u8;
    let a: unsafe fn(*const u8, u8) -> u8 = std::hint::black_box(peek_fp_first);
    let b: unsafe fn(*const u8, u8) -> u8 = std::hint::black_box(peek_checked);
    let v = unsafe { a(&x, 1) } + unsafe { b(&x, 1) };
    assert!(v == 6);
}

#[kani::proof]
#[kani::stub_verified(peek_fp_first)]
#[kani::stub_verified(peek_checked)]
fn caller() {
    direct_body()
}

#[kani::proof]
#[kani::stub_verified(peek_fp_first)]
#[kani::stub_verified(peek_checked)]
fn caller_fnptr() {
    fnptr_body()
}
