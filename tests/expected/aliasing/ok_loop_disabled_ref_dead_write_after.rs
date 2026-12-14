// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z loop-contracts
//! A loop with a contract writes through `p`, which disables `r`, a reference created from `p`
//! before the loop. After the loop, `r` is written only if `i == 0`, which the loop's exit
//! (`i == 3`) rules out. Miri accepts the program, and the checks verify it: they check the write
//! where it would run, after the loop. (The watched-tag monitor's `usable` clauses, on with
//! `KANI_ALIASING_LOOP_USABLE=1`, report it where an iteration ends instead: a false alarm.)
#![cfg_attr(kani, feature(stmt_expr_attributes, proc_macro_hygiene))]

#[cfg_attr(kani, kani::proof)]
fn ok_loop_disabled_ref_dead_write_after() {
    let mut x = 0u8;
    let p = &mut x as *mut u8;
    let r = unsafe { &mut *p };
    let mut i: u8 = 0;
    #[cfg_attr(kani, kani::loop_invariant(i <= 3))]
    #[cfg_attr(kani, kani::loop_modifies(&i, p))]
    while i < 3 {
        unsafe {
            *p = 1;
        }
        i += 1;
    }
    if i == 0 {
        *r = 2;
    }
}

fn main() {
    ok_loop_disabled_ref_dead_write_after()
}
