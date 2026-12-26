// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options

//! `walk` recurses through an `Option` of a function pointer in a `static mut` that its footprint
//! does not name; the caller sets it to `walk` itself, and only the inner frame (`n == 0` with a
//! hook) writes through `p`. The proof's start gives the static any value, so the proof makes the
//! call through the pointer, and it fails; and the stub stays GATED in the ungated mode, since Kani
//! counts such a call as one that may recurse. Miri: the write disables the caller's shared
//! reborrow `s`, and reading `s` is undefined behavior.

static mut NEXT: Option<unsafe fn(*mut u8, u8)> = None;

#[cfg_attr(kani, kani::footprint(rd(p)))]
unsafe fn walk(p: *mut u8, n: u8) {
    match unsafe { NEXT } {
        Some(next) if n > 0 => unsafe { next(p, n - 1) },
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
    unsafe { walk(&raw mut a, kani::any()) };
}

fn caller_body() {
    let mut x = 0u8;
    let px = &raw mut x;
    let s: &u8 = unsafe { &*px };
    unsafe { NEXT = Some(walk) };
    unsafe { walk(px, 1) };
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
