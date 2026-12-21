// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks --default-unwind 8
//! A `Vec` of raw pointers that grows past its capacity moves them with `realloc`, with their
//! provenance: the first one, made from a mutable reference, is disabled by a write through its
//! parent, so the write through it after the growth is undefined behavior.
#[kani::proof]
fn ub_vec_of_pointers_grows_stale() {
    let mut x = 0u32;
    let base = &raw mut x;
    let mut ptrs: Vec<*mut u32> = Vec::new();
    ptrs.push(unsafe { &mut *base });
    for _ in 0..5 {
        ptrs.push(base);
    }
    unsafe {
        *base = 1;
        *ptrs[0] = 2;
    }
}
