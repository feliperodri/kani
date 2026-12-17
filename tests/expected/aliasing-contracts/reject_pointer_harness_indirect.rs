// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --cbmc-args --object-bits 12

//! The generated pointers replace the arguments of the harness's own calls of the function: a call
//! through a helper would not get them.

#[kani::footprint(rd(p))]
#[kani::requires(true)]
unsafe fn peek_once(p: *const u8) -> u8 {
    unsafe { *p }
}

unsafe fn call_peek(p: *const u8) -> u8 {
    unsafe { peek_once(p) }
}

#[kani::proof_for_contract(peek_once)]
#[kani::pointer_harness(1)]
fn check_peek_once() {
    let x: u8 = kani::any();
    unsafe { call_peek(&x as *const u8) };
}
