// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks

// `Box::assume_init` transmutes `Box<MaybeUninit<Cell<u8>>>` into `Box<Cell<u8>>`: Miri retags the
// Box at both types. The two pointees cover the same byte, all inside an `UnsafeCell`, so the
// checks perform both retags. Miri accepts the program.
use std::cell::Cell;

#[kani::proof]
fn ok_box_new_uninit_assume_init_cell() {
    let mut b = Box::<Cell<u8>>::new_uninit();
    b.write(Cell::new(1));
    let b = unsafe { b.assume_init() };
    b.set(2);
    assert_eq!(b.get(), 2);
}
