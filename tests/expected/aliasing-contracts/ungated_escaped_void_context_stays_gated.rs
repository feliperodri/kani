// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! A C-style callback context: a by-value argument holds `data: *mut c_void`, which points to a
//! `Ctx` that holds a pointer. The body casts `data` back and writes only where `ctx.end` is
//! `p`, which no proof's run has. The caller stores `p` in the context before the call: the
//! escape bit keeps the gate closed (GATED). Miri: reading `s` is undefined behavior.

use std::ffi::c_void;

struct Ctx {
    end: *const u8,
}

struct Cb {
    data: *mut c_void,
}

#[cfg_attr(kani, kani::footprint(rd(p), rd(cb.data.bytes[0..8])))]
unsafe fn f(p: *mut u8, cb: Cb) -> u8 {
    let ctx = cb.data as *const Ctx;
    if p as *const u8 == unsafe { (*ctx).end } {
        unsafe { *p = 9 };
    }
    unsafe { *p }
}

#[cfg(kani)]
#[kani::proof_for_contract(f)]
#[kani::pointer_harness(1)]
fn check_f() {
    let mut a: u8 = kani::any();
    let b: u8 = kani::any();
    let mut ctx = Ctx { end: &raw const b };
    let cb = Cb { data: &raw mut ctx as *mut c_void };
    let _ = unsafe { f(&raw mut a, cb) };
}

fn caller_body() {
    let mut x = 0u8;
    let px = &raw mut x;
    let s: &u8 = unsafe { &*px };
    let mut ctx = Ctx { end: px };
    let cb = Cb { data: &raw mut ctx as *mut c_void };
    let _ = unsafe { f(px, cb) };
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
