// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks

// An ordinary generic function whose type argument is defined in a user module named
// `kani::aliasing`: its instance's name contains that path, which the checks used to take for
// their own model, so they skipped it (a false VERIFIED). It writes through a parent pointer,
// which disables the child reference it then reads through.
mod ordinary {
    pub mod kani {
        pub mod aliasing {
            pub struct Marker;
        }
    }
}

#[inline(never)]
fn read_after_parent_write<T>() -> u8 {
    let mut byte = 0u8;
    let parent = &raw mut byte;
    let child = unsafe { &mut *parent };
    unsafe { *parent = 1 };
    *child
}

#[kani::proof]
fn ub_helper_name_generic_arg() {
    assert_eq!(read_after_parent_write::<ordinary::kani::aliasing::Marker>(), 1);
}

fn main() {
    ub_helper_name_generic_arg();
}
