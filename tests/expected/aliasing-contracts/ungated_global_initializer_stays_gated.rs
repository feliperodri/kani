// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! A pointer into a global that the caller reaches without naming it: the initial data of the
//! static `P` points into `Y`, and the caller loads it and passes it. The body names `Y` and
//! writes only where `p` points there, which no proof's pointer does. The check of globals marks
//! the tracked object as global when it is chosen, however the program reaches it, and the gate
//! does not cover the call. The pointer that initial data holds has the root tag of `Y`, as in
//! Miri, so the caller's own reference to `Y` is checked, and only the gate fails. Miri: the write
//! through `p` disables `s`, and reading `s` is undefined behavior.

static mut Y: u8 = 0;

struct SyncPtr(*mut u8);
unsafe impl Sync for SyncPtr {}

static P: SyncPtr = SyncPtr(&raw mut Y);

#[cfg_attr(kani, kani::footprint(rd(p)))]
unsafe fn f(p: *mut u8) -> u8 {
    if p == &raw mut Y {
        unsafe { *p = 9 };
    }
    unsafe { *p }
}

#[cfg(kani)]
#[kani::proof_for_contract(f)]
#[kani::pointer_harness(1)]
fn check_f() {
    let mut a: u8 = kani::any();
    let _ = unsafe { f(&raw mut a) };
}

fn caller_body() {
    let py = P.0;
    let s: &u8 = unsafe { &*py };
    let _ = unsafe { f(py) };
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
