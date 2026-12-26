// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options

//! `walk` is generic over `G: Fn`, and the proof and the caller use `G = fn(*mut u8, u8)`: the call
//! `next(..)` goes through the shim of `<fn(..) as Fn>::call`, which calls through the pointer. The
//! caller passes `tramp`, which calls `walk` back with a hook; only the inner frame (`n == 0` with
//! a hook) writes through `p`. Kani reads the shim's body, finds the call through the pointer
//! there, and counts it as one that may recurse, so the stub stays GATED in the ungated mode. Miri:
//! the write disables `s`, and reading `s` is undefined behavior. The stub only reads.

type F = fn(*mut u8, u8);

fn tramp(p: *mut u8, n: u8) {
    unsafe { walk::<F>(p, n, Some(tramp as F)) }
}

#[cfg_attr(kani, kani::footprint(rd(p)))]
unsafe fn walk<G: Fn(*mut u8, u8) + Copy>(p: *mut u8, n: u8, h: Option<G>) {
    match h {
        Some(next) if n > 0 => next(p, n - 1),
        Some(_) => unsafe { *p = 1 },
        None => {}
    }
    let _v = unsafe { *p };
}

#[cfg(kani)]
#[kani::proof_for_contract(walk)]
#[kani::pointer_harness(1)]
fn check_walk() {
    let mut a: u8 = kani::any();
    unsafe { walk::<F>(&raw mut a, kani::any(), None) };
}

fn caller_body() {
    let mut x = 0u8;
    let px = &raw mut x;
    let s: &u8 = unsafe { &*px };
    unsafe { walk::<F>(px, 1, Some(tramp as F)) };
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
