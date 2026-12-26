// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options

//! `walk` calls through a function pointer that it receives by value, without recursion: the caller
//! passes `writer`, which writes through `p`. The proof's harness can only pass `None`, so its runs
//! never make the call. Kani counts such a call as one that may recurse, so the stub stays GATED in
//! the ungated mode, although the proof verifies. Miri: the write disables `s`, and reading `s` is
//! undefined behavior. The stub only reads.

#[derive(Clone, Copy)]
struct Hook(Option<unsafe fn(*mut u8, u8, Hook)>);

unsafe fn writer(p: *mut u8, _n: u8, _h: Hook) {
    unsafe { *p = 1 };
}

#[cfg_attr(kani, kani::footprint(rd(p)))]
unsafe fn walk(p: *mut u8, n: u8, h: Hook) {
    match h.0 {
        Some(next) if n > 0 => unsafe { next(p, n - 1, h) },
        Some(_) => {}
        None => {}
    }
    let _v = unsafe { *p };
}

#[cfg(kani)]
#[kani::proof_for_contract(walk)]
#[kani::pointer_harness(1)]
fn check_walk() {
    let mut a: u8 = kani::any();
    unsafe { walk(&raw mut a, kani::any(), Hook(None)) };
}

fn caller_body() {
    let mut x = 0u8;
    let px = &raw mut x;
    let s: &u8 = unsafe { &*px };
    unsafe { walk(px, 1, Hook(Some(writer))) };
    let _v = *s;
}

#[cfg(kani)]
#[kani::proof]
#[kani::stub_verified(walk)]
fn caller() {
    caller_body()
}

fn main() {
    caller_body()
}
