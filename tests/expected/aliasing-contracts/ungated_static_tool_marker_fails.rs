// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! A program static with a `fn_marker` of another, registered tool, which names the state of
//! Kani's checks: only `kanitool::fn_marker` is Kani's marker, so the static is the program's and
//! the havoc of the statics gives it every value. The proof reaches the write through `p` where
//! the static is 1 and fails, and the caller is GATED. Miri: the caller's read through the shared
//! reference after the call is undefined behavior.

#![cfg_attr(not(kani), feature(register_tool))]
#![register_tool(mytool)]

#[mytool::fn_marker = "KaniUntypedWriteState"]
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
