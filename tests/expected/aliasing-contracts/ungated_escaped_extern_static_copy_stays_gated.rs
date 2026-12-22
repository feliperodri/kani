// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! The bytes of an `extern` static, whose initial data Kani does not know (CBMC makes it
//! nondeterministic), are copied into memory that an erased argument of the stub reaches. A copy
//! out of an `extern` static counts as one that may move a pointer into any object (GATED). Miri
//! cannot run it: the static has no definition.

static mut Y: u8 = 0;

extern "C" {
    static EXT: *mut u8;
}

#[cfg_attr(kani, kani::footprint(rd(pp)))]
unsafe fn f(pp: *const usize) -> u8 {
    let loaded = unsafe { *(pp as *const *mut u8) };
    if loaded == &raw mut Y {
        unsafe { *loaded = 9 };
    }
    0
}

#[cfg(kani)]
#[kani::proof_for_contract(f)]
#[kani::pointer_harness(4)]
fn check_f() {
    let b: u8 = kani::any();
    let cell: *const u8 = &raw const b;
    let _ = unsafe { f(&raw const cell as *const usize) };
}

fn caller_body() {
    let s: &u8 = unsafe { &*(&raw const Y) };
    let mut cell: usize = 0;
    unsafe {
        core::ptr::copy_nonoverlapping(
            &raw const EXT as *const u8,
            &raw mut cell as *mut u8,
            core::mem::size_of::<usize>(),
        )
    };
    let _ = unsafe { f(&raw const cell as *const usize) };
    let _v = *s;
}

#[cfg(kani)]
#[kani::proof]
#[kani::stub_verified(f)]
fn caller() {
    caller_body()
}
