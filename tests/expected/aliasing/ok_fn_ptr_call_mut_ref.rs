// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! Control for `ub_transmuted_fn_ptr_ref_to_raw`: functions called through function pointers of
//! their own types, with mutable references and a `Box`, which they write through. Miri accepts
//! the program; the checks retag each argument at the pointer's type and again at the callee's,
//! and verify it.

#[inline(never)]
fn bump(p: &mut u8) {
    *p += 1;
}

#[inline(never)]
fn bump_box(mut b: Box<u8>) -> u8 {
    *b += 1;
    *b
}

#[cfg_attr(kani, kani::proof)]
fn ok_fn_ptr_call_mut_ref() {
    let f: fn(&mut u8) = bump;
    let mut x = 0u8;
    f(&mut x);
    f(&mut x);
    assert!(x == 2);
    let g: fn(Box<u8>) -> u8 = bump_box;
    assert!(g(Box::new(4)) == 5);
}

fn main() {
    ok_fn_ptr_call_mut_ref()
}
