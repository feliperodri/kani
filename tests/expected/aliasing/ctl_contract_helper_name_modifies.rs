// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z function-contracts

// Control, not a Tree Borrows case (Miri accepts the program). With the aliasing checks, the goto
// functions of the aliasing model get a `__VERIFIER_` prefix, which hides them from CBMC's contract
// instrumentation. A user module that is also named `kani::aliasing` used to get it too, so a
// write outside the `modifies` clause made there went unchecked. The write below is outside it,
// and the contract check must fail.
mod ordinary {
    pub mod kani {
        pub mod aliasing {
            #[inline(never)]
            pub fn write(p: *mut u8) {
                unsafe { *p = 1 };
            }
        }
    }
}

#[kani::modifies(a)]
fn f(a: &mut u8, b: &mut u8) {
    *a = 1;
    ordinary::kani::aliasing::write(b as *mut u8);
}

#[kani::proof_for_contract(f)]
fn ctl_contract_helper_name_modifies() {
    let mut a = 0u8;
    let mut b = 0u8;
    f(&mut a, &mut b);
}
