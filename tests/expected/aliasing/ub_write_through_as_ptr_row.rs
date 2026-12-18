// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! A mutable row made from `as_ptr` of a `&mut [u64]` (a shared reborrow), then written: the row's
//! pointer only has read permission, so the write is undefined behavior. `as_mut_ptr` is the fix
//! (`ok_write_through_as_mut_ptr_row`). Miri: UB, a write access through a Frozen tag.

fn double_row(data: &mut [u64], start: usize, len: usize) {
    let row = unsafe { std::slice::from_raw_parts_mut(data.as_ptr().add(start) as *mut u64, len) };
    for v in row.iter_mut() {
        *v = v.wrapping_mul(2);
    }
}

#[kani::proof]
#[kani::unwind(3)]
fn ub_write_through_as_ptr_row() {
    let mut m: [u64; 4] = kani::any();
    double_row(&mut m, 2, 2);
}
