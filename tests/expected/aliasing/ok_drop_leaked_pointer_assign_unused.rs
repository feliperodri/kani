// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! Control for `ub_drop_leaked_pointer_after_assign`: the `Drop` impl keeps a pointer derived
//! from its `&mut self`, and the assignment's write through `x`'s root disables it, but the
//! program never uses that pointer again, so it is fine and the checks verify it.

use std::cell::Cell;

struct D(Cell<u8>);

static mut LEAK: *const Cell<u8> = 0 as *const Cell<u8>;

impl Drop for D {
    fn drop(&mut self) {
        unsafe { LEAK = &self.0 as *const Cell<u8> };
    }
}

#[cfg_attr(kani, kani::proof)]
fn ok_drop_leaked_pointer_assign_unused() {
    let mut x = D(Cell::new(1));
    x = D(Cell::new(2));
    x.0.set(3);
    assert!(x.0.get() == 3);
    assert!(unsafe { !LEAK.is_null() });
    std::mem::forget(x);
}

fn main() {
    ok_drop_leaked_pointer_assign_unused()
}
