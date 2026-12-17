// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z loop-contracts
//! As `ok_loop_contract_root_constant_index`, with a struct: the loop writes field `a` of a
//! protected reference, and after the loop another pointer reborrows field `b`. The root of the
//! reference's tag counts only at field `a`'s bytes.
#![feature(stmt_expr_attributes)]
#![feature(proc_macro_hygiene)]

struct Pair {
    a: u8,
    b: u8,
}

#[inline(never)]
fn f(x: &mut Pair, p: *mut Pair) -> *mut u8 {
    let xp: *mut Pair = &raw mut *x;
    let mut i: u8 = 0;
    #[kani::loop_invariant(i <= 2)]
    #[kani::loop_modifies(&i, xp)]
    while i < 2 {
        x.a = i;
        i += 1;
    }
    let z: &mut u8 = unsafe { &mut (*p).b };
    z as *mut u8
}

#[kani::proof]
fn ok_loop_contract_root_field() {
    let mut pair = Pair { a: 0, b: 0 };
    let p: *mut Pair = &raw mut pair;
    let x: &mut Pair = unsafe { &mut *p };
    let zp = f(x, p);
    unsafe { *zp = 5 };
}
