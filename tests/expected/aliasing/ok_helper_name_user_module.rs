// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks

// The same code as `ub_helper_name_user_module` and `ub_helper_name_generic_arg`, without the
// conflicting write: the checks instrument a user module named `kani::aliasing`, and a generic
// function instantiated with a type of it, and accept what Tree Borrows accepts. A reference
// passed into the module keeps its tag across the call.
mod ordinary {
    pub mod kani {
        pub mod aliasing {
            pub struct Marker;

            #[inline(never)]
            pub fn write_through(r: &mut u8) {
                *r = 2;
            }

            #[inline(never)]
            pub fn read_after_child_write() -> u8 {
                let mut byte = 0u8;
                let parent = &raw mut byte;
                let child = unsafe { &mut *parent };
                *child = 1;
                unsafe { *parent }
            }
        }
    }
}

#[inline(never)]
fn reborrow_and_write<T>(r: &mut u8) {
    let child = &mut *r;
    *child = 3;
    *r += 1;
}

#[kani::proof]
fn ok_helper_name_user_module() {
    let mut x = 0u8;
    ordinary::kani::aliasing::write_through(&mut x);
    assert_eq!(x, 2);
    assert_eq!(ordinary::kani::aliasing::read_after_child_write(), 1);
    reborrow_and_write::<ordinary::kani::aliasing::Marker>(&mut x);
    assert_eq!(x, 4);
}

fn main() {
    ok_helper_name_user_module();
}
