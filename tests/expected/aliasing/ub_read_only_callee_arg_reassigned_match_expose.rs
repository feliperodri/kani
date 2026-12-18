// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! As `ub_read_only_callee_arg_reassigned_match_write`, with an arm that exposes the argument: the
//! exposed tag is the callee's entry tag, which the caller's later write disables, and nothing else
//! in the allocation is exposed, so the read through a pointer made from the address is undefined
//! behavior.

#[inline(never)]
fn f(mut flag: bool, x: &mut u8) -> u8 {
    let v = *x;
    match flag {
        true => {
            let _ = (&raw const *x).expose_provenance();
        }
        false => {}
    }
    flag = false;
    let _ = flag;
    v
}

#[kani::proof]
fn ub_read_only_callee_arg_reassigned_match_expose() {
    let mut a = 0u8;
    let addr = (&raw const a).addr();
    let r = &mut a;
    let _ = f(true, r);
    *r = 1;
    let p = std::ptr::with_exposed_provenance::<u8>(addr);
    let _v = unsafe { *p };
}
