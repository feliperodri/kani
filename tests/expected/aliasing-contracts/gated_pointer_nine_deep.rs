// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --cbmc-args --object-bits 12

//! A raw pointer nine structs deep in an argument, past the depth that the placement check for
//! lifting the gate (not in this version) enumerates, which makes the argument unknown there. The
//! call passes two pointers into `x`; the body's write disables `s`, which the stub misses: GATED.

#[derive(Clone, Copy)]
struct L1(L2);
#[derive(Clone, Copy)]
struct L2(L3);
#[derive(Clone, Copy)]
struct L3(L4);
#[derive(Clone, Copy)]
struct L4(L5);
#[derive(Clone, Copy)]
struct L5(L6);
#[derive(Clone, Copy)]
struct L6(L7);
#[derive(Clone, Copy)]
struct L7(L8);
#[derive(Clone, Copy)]
struct L8(L9);
#[derive(Clone, Copy)]
struct L9(*const u8);

fn wrap(q: *const u8) -> L1 {
    L1(L2(L3(L4(L5(L6(L7(L8(L9(q)))))))))
}

#[kani::footprint(rd(p))]
#[kani::modifies(p)]
unsafe fn store_if_same(p: *mut u8, d: L1) -> u8 {
    let q = d.0.0.0.0.0.0.0.0.0;
    if core::ptr::eq(p as *const u8, q) {
        unsafe { *p = 1 };
    }
    unsafe { *p }
}

#[kani::proof_for_contract(store_if_same)]
fn check_store_if_same() {
    let mut a: u8 = kani::any();
    let b: u8 = kani::any();
    let _ = unsafe { store_if_same(&raw mut a, wrap(&b)) };
}

#[kani::proof]
#[kani::stub_verified(store_if_same)]
fn caller() {
    let mut x = 0u8;
    let px = &raw mut x;
    let s = unsafe { &*px };
    let _v = unsafe { store_if_same(px, wrap(px as *const u8)) };
    let _w = *s;
}
