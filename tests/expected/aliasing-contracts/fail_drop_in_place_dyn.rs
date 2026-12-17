// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --cbmc-args --object-bits 12

//! A footprint proof fails closed at `drop_in_place` of a trait object: the harness's type has no
//! drop glue, but a caller's type may write through its argument when it is dropped.

trait Shape {
    fn sides(&self) -> u8 {
        0
    }
}

struct Plain(u8);
impl Shape for Plain {}

#[kani::footprint()]
unsafe fn destroy_shape(p: *mut dyn Shape) {
    unsafe { core::ptr::drop_in_place(p) }
}

#[kani::proof_for_contract(destroy_shape)]
fn check_destroy_shape() {
    let mut x = Plain(kani::any());
    unsafe { destroy_shape(&mut x as *mut Plain as *mut dyn Shape) };
}
