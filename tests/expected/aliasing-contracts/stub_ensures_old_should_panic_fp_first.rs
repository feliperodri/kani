// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --cbmc-args --object-bits 12

//! `stub_ensures_old_should_panic` with the footprint above the `ensures` clause: the attributes
//! expand top-down, and the stub still starts before the remembered values.

fn small(v: u8) -> u8 {
    if v > 3 {
        panic!("big");
    }
    v
}

#[kani::footprint(wr(p))]
#[kani::modifies(p)]
#[kani::ensures(|_| old(small(v)) == v)]
unsafe fn f(p: *mut u8, v: u8) {
    unsafe { *p = v };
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
