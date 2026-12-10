// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks

// `&raw const *p` loads `p` even though the pointee is zero-sized and the raw pointer unused.
#[kani::proof]
fn ub_deref_base_raw_zst() {
    let x = ();
    let mut p: &() = &x;
    let child: *mut &() = &mut p;
    unsafe { *child = &x };
    // Evaluating `*p` loads `p` even though the pointee is zero-sized.
    let r: *const () = &raw const *p;
    unsafe { *child = &x };
    let _ = r;
}
