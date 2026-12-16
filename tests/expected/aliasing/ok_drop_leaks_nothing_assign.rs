// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! Control for `ub_drop_leaked_pointer_after_assign`: the `Drop` impl reads and writes its value
//! through `&mut self` but keeps no pointer, so the assignment's write through `x`'s root and the
//! later uses of `x` are fine, and the checks verify the program.

use std::cell::Cell;

struct D(Cell<u8>);

static mut DROPPED: u8 = 0;

impl Drop for D {
    fn drop(&mut self) {
        self.0.set(self.0.get() + 1);
        unsafe { DROPPED = self.0.get() };
    }
}

#[cfg_attr(kani, kani::proof)]
fn ok_drop_leaks_nothing_assign() {
    let mut x = D(Cell::new(1));
    x = D(Cell::new(2));
    x.0.set(7);
    assert!(x.0.get() == 7);
    assert!(unsafe { DROPPED } == 2);
    std::mem::forget(x);
}

fn main() {
    ok_drop_leaks_nothing_assign()
}
