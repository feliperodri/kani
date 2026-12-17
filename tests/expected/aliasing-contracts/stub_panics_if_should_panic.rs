// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --cbmc-args --object-bits 12

//! A `panics_if` clause, whose panic a `should_panic` caller expects, in a stub reached through a
//! function pointer. The contract is right and its proof verifies, but the body writes through a
//! pointer derived from a shared reference before it panics (undefined behavior in Miri). The
//! stub's gate fails where it starts, before the clause's panic.

#[kani::panics_if(v > 3)]
#[kani::footprint(wr(p))]
#[kani::modifies(p)]
unsafe fn f(p: *mut u8, v: u8) {
    unsafe { *p = v };
    if v > 3 {
        panic!("big");
    }
}

#[kani::proof_for_contract(f)]
fn check_f() {
    let mut a: u8 = kani::any();
    let v: u8 = kani::any();
    kani::assume(v <= 3);
    unsafe { f(&raw mut a, v) };
}

fn body() {
    let x: u8 = 0;
    let p = &x as *const u8 as *mut u8;
    let h: unsafe fn(*mut u8, u8) = std::hint::black_box(f);
    unsafe { h(p, 7) };
}

#[kani::proof]
#[kani::should_panic]
#[kani::stub_verified(f)]
fn caller() {
    body()
}
