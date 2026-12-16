// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! `ub_drop_leaked_pointer_after_assign`, with the write through the pointer the drop kept done
//! by a function that gets `x` by value: the assignment's write through `x`'s root already
//! disabled the drop's `&mut self` tag, so the write is undefined behavior.

use std::cell::Cell;

struct D(Cell<u8>);

static mut LEAK: *const Cell<u8> = 0 as *const Cell<u8>;

impl Drop for D {
    fn drop(&mut self) {
        unsafe { LEAK = &self.0 as *const Cell<u8> };
    }
}

#[inline(never)]
fn consume(d: D) {
    unsafe { (*LEAK).set(5) };
    std::mem::forget(d);
}

#[cfg_attr(kani, kani::proof)]
fn ub_drop_leaked_pointer_after_assign_then_moved() {
    let mut x = D(Cell::new(1));
    x = D(Cell::new(2));
    consume(x);
}

fn main() {
    ub_drop_leaked_pointer_after_assign_then_moved()
}
