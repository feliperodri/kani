// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! As `ub_write_through_as_ptr_row`, with the row made from `as_mut_ptr`: the write is allowed.
//! Miri: no UB.

fn double_row(data: &mut [u64], start: usize, len: usize) {
    let row = unsafe { std::slice::from_raw_parts_mut(data.as_mut_ptr().add(start), len) };
    for v in row.iter_mut() {
        *v = v.wrapping_mul(2);
    }
}

#[kani::proof]
#[kani::unwind(3)]
fn ok_write_through_as_mut_ptr_row() {
    let mut m: [u64; 4] = kani::any();
    double_row(&mut m, 2, 2);
}
