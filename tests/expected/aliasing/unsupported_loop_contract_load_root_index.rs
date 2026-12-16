// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z loop-contracts -Z unstable-options --cbmc-args --object-bits 12
//! A loop with a contract, run twice inside a plain loop, that writes through a pointer it loads
//! from an array at an index given by a local. The pointer's tag is loaded from memory at that
//! index, whose local holds the first run's value where the second run starts, so that the pointer
//! saved there names another object than the one the loop writes. Such a loaded tag is no root:
//! the head forgets every stored tag, and the write after the loops through the pointer the second
//! run stored, derived from a shared reference, cannot be checked (undefined behavior in Miri).
//! The unwinding bound, for the plain loop, also makes CBMC's contract library report unwinding
//! assertions.
#![feature(stmt_expr_attributes)]
#![feature(proc_macro_hygiene)]

use std::ptr::addr_of_mut;

#[kani::proof]
#[kani::unwind(4)]
fn unsupported_loop_contract_load_root_index() {
    let mut x: u8 = 0;
    let good: *mut u8 = addr_of_mut!(x);
    let bad: *mut u8 = &x as *const u8 as *mut u8;
    let mut z0: [*mut u8; 1] = [good];
    let mut z1: [*mut u8; 1] = [good];
    let src: [*mut [*mut u8; 1]; 2] = [addr_of_mut!(z0), addr_of_mut!(z1)];
    let mut j: usize = 0;
    while j < 2 {
        let mut q: *mut [*mut u8; 1] = src[j];
        let mut i: u8 = 0;
        #[kani::loop_invariant(i <= 2)]
        while i < 2 {
            q = src[j];
            unsafe { (*q)[0] = if i == 1 { bad } else { good } };
            i += 1;
        }
        j += 1;
    }
    let v = z1[0];
    if v == good {
        unsafe { *v = 1 };
    }
}
