// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! Twin of `ungated_static_reserved_name_fails_closed` with a footprint that is right for every value of
//! the static (the write where it is 1): the proof still fails closed, as no havoc gives the static
//! the values a caller may leave in it (the rule's precision cost; `ungated_static_normal_name_verified`
//! is this program with a static of an ordinary name). Miri: no undefined behavior.

#[unsafe(no_mangle)]
static mut __CPROVER_user_flag: u8 = 0;

#[cfg_attr(kani, kani::footprint(rd(static __CPROVER_user_flag), if unsafe { __CPROVER_user_flag } == 1 { wr(q) } else { rd(q) }))]
#[cfg_attr(kani, kani::modifies(q))]
unsafe fn peek(q: *mut u8) -> u8 {
    if unsafe { __CPROVER_user_flag } == 1 {
        unsafe { *q = 9 };
    }
    unsafe { *q }
}

#[cfg(kani)]
#[kani::proof_for_contract(peek)]
#[kani::pointer_harness(1)]
fn check_peek() {
    let mut c: u8 = kani::any();
    let _ = unsafe { peek(&raw mut c) };
}

fn caller_body() {
    unsafe { __CPROVER_user_flag = 0 };
    let mut y = 0u8;
    let py = &raw mut y;
    let s: &u8 = unsafe { &*py };
    let _ = unsafe { peek(py) };
    let _v = *s;
}

#[cfg(kani)]
#[kani::proof]
#[kani::stub_verified(peek)]
fn caller() {
    caller_body()
}

fn main() {
    caller_body()
}
