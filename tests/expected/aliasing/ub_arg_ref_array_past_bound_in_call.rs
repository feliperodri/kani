// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks

// `ub_arg_ref_array_past_bound` with the array built in the call: no copy retags it before the
// call, so the checks reach function entry, where they cannot protect the element past the
// elements whose tags they track.
#[inline(never)]
fn f(p: *mut i32, _a: [Option<&mut i32>; 20]) {
    unsafe { *p = 1 };
}

#[kani::proof]
fn ub_arg_ref_array_past_bound_in_call() {
    let mut x = 0;
    let p = &raw mut x;
    #[rustfmt::skip]
    unsafe {
        f(p, [
            None, None, None, None, None, None, None, None, None, None,
            None, None, None, None, None, None, None, None, None, Some(&mut *p),
        ])
    };
}
