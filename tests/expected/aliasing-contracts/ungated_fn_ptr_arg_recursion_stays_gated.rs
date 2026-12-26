// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options

//! `walk` recurses through a function pointer that it receives by value (`Hook`, a struct that
//! holds an `Option` of a function pointer): the caller passes `walk` itself, and only an inner
//! frame (reached with `n == 0` and a hook) writes through `p`. The proof's harness can only pass
//! `None` (Kani has no `kani::Arbitrary` for function pointers), so its runs never make the call,
//! and the search for recursion sees no edge for a call through a pointer. Kani counts such a call
//! as one that may recurse, so the stub stays GATED in the ungated mode, although the proof
//! verifies. Miri: the inner frame's write disables the caller's shared reborrow `s`, and reading
//! `s` is undefined behavior. The stub only reads.

#[derive(Clone, Copy)]
struct Hook(Option<unsafe fn(*mut u8, u8, Hook)>);

#[cfg_attr(kani, kani::footprint(rd(p)))]
unsafe fn walk(p: *mut u8, n: u8, h: Hook) {
    match h.0 {
        Some(next) if n > 0 => unsafe { next(p, n - 1, h) },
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
    unsafe { walk(px, 1, Hook(Some(walk))) };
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
