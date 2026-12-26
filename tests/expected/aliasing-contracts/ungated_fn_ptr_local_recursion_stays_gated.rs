// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options

//! `walk` calls itself through a local function pointer that it makes from itself; the hook only
//! says whether to recurse, and only the inner frame (`n == 0` with a hook) writes through `p`. The
//! search for recursion sees the function pointer made in the body, and the call through it counts
//! as one that may recurse too: the stub stays GATED in the ungated mode. Miri: the write disables
//! `s`, and reading `s` is undefined behavior. The stub only reads.

#[derive(Clone, Copy)]
struct Hook(Option<unsafe fn(*mut u8, u8, Hook)>);

unsafe fn other(_p: *mut u8, _n: u8, _h: Hook) {}

#[cfg_attr(kani, kani::footprint(rd(p)))]
unsafe fn walk(p: *mut u8, n: u8, h: Hook) {
    let me: unsafe fn(*mut u8, u8, Hook) = walk;
    match h.0 {
        Some(_) if n > 0 => unsafe { me(p, n - 1, h) },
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
    unsafe { walk(&raw mut a, kani::any(), Hook(None)) };
}

fn caller_body() {
    let mut x = 0u8;
    let px = &raw mut x;
    let s: &u8 = unsafe { &*px };
    unsafe { walk(px, 1, Hook(Some(other))) };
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
