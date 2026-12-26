// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options

//! `walk` recurses through a `&dyn Fn` argument: the caller passes a closure (one byte of captures)
//! that calls `walk` back with a hook, and only the inner frame (`n == 0` with a hook) writes
//! through `p`. The call of a `dyn` method is one that Kani cannot follow, which it counts as one
//! that may recurse, so the stub stays GATED in the ungated mode (the gate's check of the call,
//! which counts the `&dyn` argument's data pointer, would keep it gated too). Miri: the write
//! disables `s`, and reading `s` is undefined behavior. The stub only reads.

fn tramp(p: *mut u8, n: u8) {
    unsafe { walk(p, n, Some(&tramp)) }
}

#[cfg_attr(kani, kani::footprint(rd(p)))]
unsafe fn walk(p: *mut u8, n: u8, h: Option<&dyn Fn(*mut u8, u8)>) {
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
    unsafe { walk(&raw mut a, kani::any(), None) };
}

fn caller_body() {
    let mut x = 0u8;
    let px = &raw mut x;
    let s: &u8 = unsafe { &*px };
    let k = 1u8;
    let again = move |p: *mut u8, n: u8| {
        let _ = k;
        tramp(p, n)
    };
    unsafe { walk(px, 1, Some(&again)) };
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
