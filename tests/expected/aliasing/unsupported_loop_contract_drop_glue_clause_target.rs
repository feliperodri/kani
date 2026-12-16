// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z loop-contracts -Z unstable-options --cbmc-args --object-bits 12
//! A loop with a contract and a modifies clause that names an array of pointers. A value dropped in
//! each iteration writes, in its drop, through a pointer the loop copies into it from memory, into
//! that array: the second iteration stores a pointer derived from a shared reference, which the
//! code after the loop writes through (undefined behavior in Miri). No root names the array (the
//! store copies a loaded tag, and the drop's loads do not count), but the head forgets the objects
//! of the clause's targets, so the write cannot be checked.
#![feature(stmt_expr_attributes)]
#![feature(proc_macro_hygiene)]
#![allow(unused)]
use std::ptr::addr_of_mut;
struct W {
    p: *mut [*mut u8; 1],
    v: *mut u8,
}
impl Drop for W {
    fn drop(&mut self) {
        unsafe { (*self.p)[0] = self.v };
    }
}
#[kani::proof]
fn unsupported_loop_contract_drop_glue_clause_target() {
    let mut x: u8 = 0;
    let good: *mut u8 = addr_of_mut!(x);
    let bad: *mut u8 = &x as *const u8 as *mut u8;
    let mut z: [*mut u8; 1] = [good];
    let pz: *mut [*mut u8; 1] = addr_of_mut!(z);
    let src: [*mut [*mut u8; 1]; 1] = [pz];
    let mut i: u8 = 0;
    #[kani::loop_invariant(i <= 2)]
    #[kani::loop_modifies(&i, pz)]
    while i < 2 {
        let _w = W { p: src[0], v: if i == 0 { good } else { bad } };
        i += 1;
    }
    let v = z[0];
    if v == good {
        unsafe { *v = 1 };
    }
}
