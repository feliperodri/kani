// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z uninit-checks

// Control for `ub_uninit_checks_heap_read_unwritten`: both elements of the heap block are written
// before they are read, through a raw pointer and through a reference the aliasing checks track.

use std::alloc::{Layout, alloc, dealloc};

fn body() {
    unsafe {
        let layout = Layout::new::<[u16; 2]>();
        let p = alloc(layout).cast::<u16>();
        assert!(!p.is_null());
        p.write(1);
        p.add(1).write(2);
        let first = &mut *p;
        *first += 1;
        let second = p.add(1).read();
        assert_eq!(*first + second, 4);
        dealloc(p.cast(), layout);
    }
}

fn main() {
    body();
}

#[cfg(kani)]
#[kani::proof]
fn ok_uninit_checks_heap_write_then_read() {
    body();
}
