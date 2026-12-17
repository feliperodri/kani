// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z loop-contracts
//! As `ub_loop_contract_root_constant_index`, with the reborrow of byte 1 inside the loop, in the
//! iteration that returns: the reborrow is a foreign read of a byte the loop does not write, and
//! the write through the returned pointer at byte 0 is undefined behavior.
#![feature(stmt_expr_attributes)]
#![feature(proc_macro_hygiene)]

#[inline(never)]
fn f(x: &mut [u8; 2], p: *mut [u8; 2]) -> *mut u8 {
    let xp: *mut [u8; 2] = &raw mut *x;
    let mut i: u8 = 0;
    #[kani::loop_invariant(i <= 1)]
    #[kani::loop_modifies(&i, xp)]
    while i < 3 {
        x[0] = i;
        if i == 1 {
            let z: &mut u8 = unsafe { &mut (*p)[1] };
            return z as *mut u8;
        }
        i += 1;
    }
    core::ptr::null_mut()
}

#[kani::proof]
fn ub_loop_contract_root_constant_index_early_return() {
    let mut arr = [0u8; 2];
    let p: *mut [u8; 2] = &raw mut arr;
    let x: &mut [u8; 2] = unsafe { &mut *p };
    let zp = f(x, p);
    unsafe { *zp.sub(1) = 5 };
}
