// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options --no-unwinding-checks --cbmc-args --object-bits 12

//! With `--no-unwinding-checks`, the proof's unwind bound cuts the executions that write; the
//! ungated mode counts no footprint proof from a run without unwinding checks: GATED.

#[kani::requires(n <= 8)]
#[kani::footprint(rd(p))]
#[kani::modifies(p)]
unsafe fn scan(p: *mut u8, n: u8) -> u8 {
    let mut i = 0;
    let mut v = 0;
    while i < n {
        if i == 5 {
            unsafe { *p = 1 };
        }
        v = unsafe { *p };
        i += 1;
    }
    v
}

#[kani::proof_for_contract(scan)]
#[kani::unwind(3)]
fn check_scan() {
    let mut a: u8 = kani::any();
    let _ = unsafe { scan(&raw mut a, kani::any()) };
}

#[kani::proof]
#[kani::unwind(10)]
#[kani::stub_verified(scan)]
fn caller() {
    let mut x = 0u8;
    let px = &raw mut x;
    let s = unsafe { &*px };
    let _v = unsafe { scan(px, 6) };
    let _w = *s;
}
