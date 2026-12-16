// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! A `Drop` impl keeps a pointer derived from its `&mut self`. Assigning `x` drops its old value
//! in place, then writes the new value through `x`'s root, which disables the drop's `&mut self`
//! tag: the later write through the kept pointer is undefined behavior, although the program
//! never takes `x`'s address.

use std::cell::Cell;

struct D(Cell<u8>);

static mut LEAK: *const Cell<u8> = 0 as *const Cell<u8>;

impl Drop for D {
    fn drop(&mut self) {
        unsafe { LEAK = &self.0 as *const Cell<u8> };
    }
}

#[cfg_attr(kani, kani::proof)]
fn ub_drop_leaked_pointer_after_assign() {
    let mut x = D(Cell::new(1));
    x = D(Cell::new(2));
    unsafe { (*LEAK).set(5) };
    std::mem::forget(x);
}

fn main() {
    ub_drop_leaked_pointer_after_assign()
}
