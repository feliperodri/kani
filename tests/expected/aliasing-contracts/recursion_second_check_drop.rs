// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --cbmc-args --object-bits 12

//! A second check from a drop: `bump` takes `t` by value and does not consume it, so it drops `t`
//! after the contract check ended, inside the outer call, and the drop calls `bump` again. That
//! inner call would start a second check (`SECOND_CHECK`), not a re-entry that the stub replaces:
//! the harness fails with that reason.

struct Tok<'a> {
    p: &'a mut u8,
}

impl Drop for Tok<'_> {
    fn drop(&mut self) {
        if *self.p == 0 {
            *self.p = 1;
            let mut y: u8 = 1;
            bump(Tok { p: &mut y }, 0);
        }
    }
}

#[kani::footprint(rd(t), wr(t))]
#[kani::requires(true)]
fn bump(t: Tok, n: u8) -> u8 {
    let v = *t.p;
    v.wrapping_add(n)
}

#[kani::proof_for_contract(bump)]
fn check_bump() {
    let mut x: u8 = kani::any();
    let _ = bump(Tok { p: &mut x }, kani::any());
}
