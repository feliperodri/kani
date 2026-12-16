// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z loop-contracts
//! As `ok_loop_contract_raw_root_drop_reaches_past`, with a mutable reference to the last two
//! bytes of the array, created before the loop. The drop's write of the last byte is a foreign
//! write for that reference, so its write after the loop is undefined behavior.
#![feature(stmt_expr_attributes)]
#![feature(proc_macro_hygiene)]

struct D(u8);

impl Drop for D {
    fn drop(&mut self) {
        unsafe { *(self as *mut D as *mut u8).add(3) = 9 }
    }
}

#[inline(never)]
fn f(p: *mut D) {
    let w = p as *mut [u8; 4];
    let mut i: u8 = 0;
    #[kani::loop_invariant(i <= 2)]
    #[kani::loop_modifies(&i, w)]
    while i < 2 {
        unsafe { *p = D(i) };
        i += 1;
    }
}

#[kani::proof]
fn ub_loop_contract_raw_root_drop_reaches_past() {
    let mut arr = [0u8; 4];
    let p = arr.as_mut_ptr();
    let x: &mut [u8; 2] = unsafe { &mut *(p.add(2) as *mut [u8; 2]) };
    x[0] = 1;
    f(p as *mut D);
    x[1] = 5;
}
