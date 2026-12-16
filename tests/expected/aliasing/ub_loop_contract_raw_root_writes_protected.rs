// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z loop-contracts
//! A loop with a contract that writes, through a raw pointer, a byte inside the range of a
//! protected reference: a foreign write to the reference while its protector is active, which is
//! undefined behavior. The raw pointer's root counts at its pointee's byte, so the head lets the
//! loop's write reach the reference's slot there.
#![feature(stmt_expr_attributes)]
#![feature(proc_macro_hygiene)]

#[inline(never)]
fn f(x: &mut [u8; 2], p: *mut u8) -> u8 {
    let q: *mut u8 = unsafe { p.add(1) };
    let mut i: u8 = 0;
    #[kani::loop_invariant(i <= 2)]
    #[kani::loop_modifies(&i, q)]
    while i < 2 {
        if i == 1 {
            unsafe { *q = 3 };
        }
        i += 1;
    }
    x[0]
}

#[kani::proof]
fn ub_loop_contract_raw_root_writes_protected() {
    let mut arr = [0u8; 3];
    let p: *mut u8 = arr.as_mut_ptr();
    let x: &mut [u8; 2] = unsafe { &mut *(p as *mut [u8; 2]) };
    let _ = f(x, p);
}
