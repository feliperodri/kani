// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! Control (Miri accepts): a protected `&Cell` argument is exposed in the function, and a pointer
//! created from its address writes after the function returns. A `Cell`'s protector end performs
//! no access, and the exposed `Cell` allows the write.

use std::cell::Cell;

fn expose(c: &Cell<u32>) -> usize {
    let _ = c.get();
    c as *const Cell<u32> as usize
}

#[kani::proof]
fn control_ok_cell_arg_exposed() {
    let x = Cell::new(1u32);
    let a = expose(&x);
    let p = std::ptr::with_exposed_provenance_mut::<u32>(a);
    unsafe { *p = 3 };
    assert_eq!(x.get(), 3);
}
