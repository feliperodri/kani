// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options

//! `walk` never calls through its function pointer argument: it writes through `p` when the pointer
//! is `Some`. The proof's harness can only pass `None` (Kani has no `kani::Arbitrary` for function
//! pointers), so its runs never write. The gate takes a value that holds a function pointer as one
//! it cannot check, since no proof covers the function pointers that a caller passes, and the stub
//! stays GATED in the ungated mode. Miri: the write disables `s`, and reading `s` is undefined
//! behavior. The stub only reads.

#[derive(Clone, Copy)]
struct Hook(Option<fn()>);

fn noop() {}

#[cfg_attr(kani, kani::footprint(rd(p)))]
unsafe fn walk(p: *mut u8, h: Hook) {
    if h.0.is_some() {
        unsafe { *p = 1 };
    }
    let _v = unsafe { *p };
}

#[cfg(kani)]
#[kani::proof_for_contract(walk)]
#[kani::pointer_harness(1)]
fn check_walk() {
    let mut a: u8 = kani::any();
    unsafe { walk(&raw mut a, Hook(None)) };
}

fn caller_body() {
    let mut x = 0u8;
    let px = &raw mut x;
    let s: &u8 = unsafe { &*px };
    unsafe { walk(px, Hook(Some(noop))) };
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
