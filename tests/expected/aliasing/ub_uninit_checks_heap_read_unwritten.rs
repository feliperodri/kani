// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z uninit-checks

// A read of a heap element that was never written, next to a reference the aliasing checks
// track. Skipping the aliasing monitor in the memory initialization checks must keep this check
// in the program's own code.

use std::alloc::{Layout, alloc, dealloc};

fn body() {
    unsafe {
        let layout = Layout::new::<[u16; 2]>();
        let p = alloc(layout).cast::<u16>();
        assert!(!p.is_null());
        p.write(1);
        let first = &mut *p;
        *first += 1;
        let second = p.add(1).read(); // the second element was never written
        std::hint::black_box((*first, second));
        dealloc(p.cast(), layout);
    }
}

fn main() {
    body();
}

#[cfg(kani)]
#[kani::proof]
fn ub_uninit_checks_heap_read_unwritten() {
    body();
}
