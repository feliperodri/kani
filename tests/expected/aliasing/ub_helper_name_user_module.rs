// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks

// A user module that is also named `kani::aliasing` is ordinary code, which the checks must
// instrument like any other; they used to take it for their own model and skip it (a false
// VERIFIED). Its function writes through a parent pointer, which disables the child reference
// it then reads through.
mod ordinary {
    pub mod kani {
        pub mod aliasing {
            #[inline(never)]
            pub fn read_after_parent_write() -> u8 {
                let mut byte = 0u8;
                let parent = &raw mut byte;
                let child = unsafe { &mut *parent };
                unsafe { *parent = 1 };
                *child
            }
        }
    }
}

#[kani::proof]
fn ub_helper_name_user_module() {
    assert_eq!(ordinary::kani::aliasing::read_after_parent_write(), 1);
}

fn main() {
    ub_helper_name_user_module();
}
