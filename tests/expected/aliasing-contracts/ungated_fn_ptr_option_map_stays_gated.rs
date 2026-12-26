// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options

//! `walk` passes its function pointer to `Option::map`, which calls it through the shim of `<fn(..)
//! as FnOnce>::call_once`. The proof's harness passes `None`. The caller passes `tramp`, which
//! writes through `p` and calls `walk` back: the write happens in an inner frame of the cycle `walk
//! -> map -> tramp -> walk`. Kani reads the bodies of `map` and of the shim, finds the call through
//! the pointer, and counts it as one that may recurse, so the stub stays GATED in the ungated mode.
//! Miri: the write disables `s`, and reading `s` is undefined behavior. The stub only reads.

#[derive(Clone, Copy)]
struct Hook(Option<fn((*mut u8, u8, Hook))>);

#[allow(dead_code)]
fn noop(_: (*mut u8, u8, Hook)) {}

fn tramp((p, n, h): (*mut u8, u8, Hook)) {
    unsafe { *p = 1 };
    unsafe { walk(p, n, h) }
}

#[cfg_attr(kani, kani::footprint(rd(p)))]
unsafe fn walk(p: *mut u8, n: u8, h: Hook) {
    if let Some(next) = h.0 {
        if n > 0 {
            let _ = Some((p, n - 1, h)).map(next);
        }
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
    unsafe { walk(px, 1, Hook(Some(tramp))) };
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
