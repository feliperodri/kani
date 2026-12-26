// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! A pointer stored in a static before the call: `pp: *const usize` points to the static, whose
//! stored pointer the paths of the arguments do not list. The proof's harness stores a pointer to
//! its own object there, but in the ungated mode the proof's top-level call gives every writable
//! static any value, so the proof also runs with `*pp == p`, where the body writes through `p`,
//! which the footprint does not declare: the proof fails. The caller stores `p` there. The escape
//! bit, set where the caller stores `p` in the static, keeps the gate closed (GATED), and the check
//! of globals fails too where the tracked object is the static. Miri: the write through `p`
//! disables `s`, and reading `s` is undefined behavior.

static mut CELL: *const u8 = core::ptr::null();

#[cfg_attr(kani, kani::footprint(rd(p), rd(pp)))]
unsafe fn f(p: *mut u8, pp: *const usize) -> u8 {
    if p as *const u8 == unsafe { *(pp as *const *const u8) } {
        unsafe { *p = 9 };
    }
    unsafe { *p }
}

#[cfg(kani)]
#[kani::proof_for_contract(f)]
#[kani::pointer_harness(4)]
fn check_f() {
    let mut a: u8 = kani::any();
    let b: u8 = kani::any();
    unsafe { CELL = &raw const b };
    let _ = unsafe { f(&raw mut a, &raw const CELL as *const usize) };
}

fn caller_body() {
    let mut x = 0u8;
    let px = &raw mut x;
    let s: &u8 = unsafe { &*px };
    unsafe { CELL = px };
    let _ = unsafe { f(px, &raw const CELL as *const usize) };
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
