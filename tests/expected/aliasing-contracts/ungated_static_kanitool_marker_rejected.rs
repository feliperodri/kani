// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! A program static with the marker of the state of Kani's checks (`kanitool::fn_marker`), which
//! the havoc of the statics leaves out by marker: in the ungated mode too, a `kanitool` attribute
//! that Kani's macros did not write is a compile error, so the program cannot keep its static out
//! of the havoc. Without the rejection, the harness's 0 would stay in the static, the proof would
//! verify and the caller would verify with the stub. Miri: the caller's read through the shared
//! reference after the call is undefined behavior.

#[cfg_attr(kani, kanitool::fn_marker = "KaniUntypedWriteState")]
static mut FLAG: u8 = 0;

#[cfg_attr(kani, kani::footprint(rd(static FLAG), rd(p)))]
#[cfg_attr(kani, kani::modifies(p))]
unsafe fn f(p: *mut u8) {
    if unsafe { FLAG } == 1 {
        unsafe { *p = 7 }
    } else {
        let _ = unsafe { *p };
    }
}

#[cfg(kani)]
#[kani::proof_for_contract(f)]
#[kani::pointer_harness(1)]
fn check_f() {
    unsafe { FLAG = 0 };
    let mut a: u8 = kani::any();
    unsafe { f(&raw mut a) }
}

fn caller_body() {
    unsafe { FLAG = 1 };
    let mut x = 0u8;
    let px = &raw mut x;
    let s: &u8 = unsafe { &*px };
    unsafe { f(px) };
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
