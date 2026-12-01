// Extracted verbatim from verify-rust-std Challenge 14 (vstd/library/core/src/convert/num.rs,
// `mod verify`), run on the toolchain's own core, because Soteria cannot compile harnesses inside
// `core`. Only change: the float harnesses are `proof` instead of `proof_for_contract`, with the
// contract's `requires` assumed explicitly.
#![allow(unused)]
#![feature(f16, f128)]
use std::num::NonZero;
use std::convert::TryFrom;
mod verify {
    use super::*;

    // Generates harnesses for `NonZero::<target>::try_from(NonZero<source>)`.
    // Since the function may be fallible or infallible depending on `source` and `target`,
    // this macro supports generating both cases.
    macro_rules! generate_nonzero_int_try_from_nonzero_int_harness {
        // Passing two identities - one for pass and one for panic - generates harnesses
        // for fallible cases.
        ($source:ty => $target:ty, $harness_pass:ident, $harness_panic:ident $(,)?) => {
            #[kani::proof]
            pub fn $harness_pass() {
                let x_inner: $source = kani::any_where(|&v| {
                    (v > 0 && (v as u128) <= (<$target>::MAX as u128))
                        || (v < 0 && (v as i128) >= (<$target>::MIN as i128))
                });
                let x = NonZero::new(x_inner).unwrap();
                let _ = NonZero::<$target>::try_from(x).unwrap();
            }

            #[kani::proof]
            #[kani::should_panic]
            pub fn $harness_panic() {
                let x_inner: $source = kani::any_where(|&v| {
                    (v > 0 && (v as u128) > (<$target>::MAX as u128))
                        || (v < 0 && (v as i128) < (<$target>::MIN as i128))
                        || (v == 0)
                });
                let x = NonZero::new(x_inner).unwrap();
                let _ = NonZero::<$target>::try_from(x).unwrap();
            }
        };
        // Passing a single identity generates harnesses for infallible cases.
        ($source:ty => $target:ty, $harness_infallible:ident $(,)?) => {
            #[kani::proof]
            pub fn $harness_infallible() {
                let x: NonZero<$source> = kani::any();
                let _ = NonZero::<$target>::try_from(x).unwrap();
            }
        };
    }

    // This bundles the calls to `generate_nonzero_int_try_from_nonzero_int_harness`
    // macro into segregated namespaces for better organization and usability.
    // Conversions from the source type to the target types inside the first pair
    // of square brackets are fallible, while those to the second pairs are
    // infallible.
    macro_rules! generate_nonzero_int_try_from_nonzero_int_harnesses {
        ($ns:ident, $source:ty => ([$($target:tt),* $(,)?], [$($infallible:tt),* $(,)?] $(,)?)) => {
            mod $ns {
                use super::*;

                $(
                    mod $target {
                        use super::*;

                        generate_nonzero_int_try_from_nonzero_int_harness!(
                            $source => $target,
                            check_nonzero_int_try_from_nonzero_int,
                            check_nonzero_int_try_from_nonzero_int_should_panic,
                        );
                    }
                )*
                $(
                    mod $infallible {
                        use super::*;

                        generate_nonzero_int_try_from_nonzero_int_harness!(
                            $source => $infallible,
                            check_nonzero_int_try_from_nonzero_int_infallible,
                        );
                    }
                )*
            }
        };
    }

    // unsigned non-zero integer -> non-zero integer fallible
    #[cfg(any(target_pointer_width = "32", target_pointer_width = "64"))]
    generate_nonzero_int_try_from_nonzero_int_harnesses!(
        check_nonzero_int_try_from_u16,
        u16 => (
            [u8, i8, i16],
            [isize],
        )
    );

    #[cfg(target_pointer_width = "16")]
    generate_nonzero_int_try_from_nonzero_int_harnesses!(
        check_nonzero_int_try_from_u16,
        u16 => (
            [u8, i8, i16, isize],
            [],
        )
    );

    #[cfg(target_pointer_width = "64")]
    generate_nonzero_int_try_from_nonzero_int_harnesses!(
        check_nonzero_int_try_from_u32,
        u32 => (
            [u8, u16, i8, i16, i32],
            [usize, isize],
        )
    );

    #[cfg(target_pointer_width = "32")]
    generate_nonzero_int_try_from_nonzero_int_harnesses!(
        check_nonzero_int_try_from_u32,
        u32 => (
            [u8, u16, i8, i16, i32, isize],
            [usize],
        )
    );

    #[cfg(target_pointer_width = "16")]
    generate_nonzero_int_try_from_nonzero_int_harnesses!(
        check_nonzero_int_try_from_u32,
        u32 => (
            [u8, u16, usize, i8, i16, i32, isize],
            [],
        )
    );

    #[cfg(target_pointer_width = "64")]
    generate_nonzero_int_try_from_nonzero_int_harnesses!(
        check_nonzero_int_try_from_u64,
        u64 => (
            [u8, u16, u32, i8, i16, i32, i64, isize],
            [usize],
        )
    );

    #[cfg(any(target_pointer_width = "16", target_pointer_width = "32"))]
    generate_nonzero_int_try_from_nonzero_int_harnesses!(
        check_nonzero_int_try_from_u64,
        u64 => (
            [u8, u16, u32, usize, i8, i16, i32, i64, isize],
            [],
        )
    );

    generate_nonzero_int_try_from_nonzero_int_harnesses!(
        check_nonzero_int_try_from_u128,
        u128 => (
            [u8, u16, u32, u64, usize, i8, i16, i32, i64, i128, isize],
            [],
        )
    );

    // signed non-zero integer -> non-zero integer fallible
    generate_nonzero_int_try_from_nonzero_int_harnesses!(
        check_nonzero_int_try_from_i8,
        i8 => (
            [u8, u16, u32, u64, u128, usize],
            [],
        )
    );

    generate_nonzero_int_try_from_nonzero_int_harnesses!(
        check_nonzero_int_try_from_i16,
        i16 => (
            [u8, u16, u32, u64, u128, usize, i8],
            [],
        )
    );

    #[cfg(any(target_pointer_width = "32", target_pointer_width = "64"))]
    generate_nonzero_int_try_from_nonzero_int_harnesses!(
        check_nonzero_int_try_from_i32,
        i32 => (
            [u8, u16, u32, u64, u128, usize, i8, i16],
            [isize],
        )
    );

    #[cfg(target_pointer_width = "16")]
    generate_nonzero_int_try_from_nonzero_int_harnesses!(
        check_nonzero_int_try_from_i32,
        i32 => (
            [u8, u16, u32, u64, u128, usize, i8, i16, isize],
            [],
        )
    );

    #[cfg(target_pointer_width = "64")]
    generate_nonzero_int_try_from_nonzero_int_harnesses!(
        check_nonzero_int_try_from_i64,
        i64 => (
            [u8, u16, u32, u64, u128, usize, i8, i16, i32],
            [isize],
        )
    );

    #[cfg(any(target_pointer_width = "16", target_pointer_width = "32"))]
    generate_nonzero_int_try_from_nonzero_int_harnesses!(
        check_nonzero_int_try_from_i64,
        i64 => (
            [u8, u16, u32, u64, u128, usize, i8, i16, i32, isize],
            [],
        )
    );

    generate_nonzero_int_try_from_nonzero_int_harnesses!(
        check_nonzero_int_try_from_i128,
        i128 => (
            [u8, u16, u32, u64, u128, usize, i8, i16, i32, i64, isize],
            [],
        )
    );

    // Generate harnesses for `<Float as FloatToInt<Int>>::to_int_unchecked(self)`.
    macro_rules! generate_float_to_int_harness {
        ($Float:ty => $Int:ty, $harness:ident) => {
            #[kani::proof] // was proof_for_contract(<$Float>::to_int_unchecked)
            pub fn $harness() {
                let x: $Float = kani::any();
                // requires: self.is_finite() && float_to_int_in_range::<Self, Int>(self), written with
                // open bounds; it may also exclude Int::MIN where `MIN as Float - 1` rounds to MIN.
                kani::assume(x.is_finite() && x > (<$Int>::MIN as $Float) - (1.0 as $Float)
                    && x < (<$Int>::MAX as $Float) + (1.0 as $Float));
                let _: $Int = unsafe { x.to_int_unchecked() };
            }
        };
    }

    // This bundles the calls to `generate_float_to_int_harness` macro into segregated
    // namespaces for better organization and usability.
    macro_rules! generate_float_to_int_harnesses {
        ($ns:ident, $(($Float:tt => $($Int:tt),+ $(,)?)),+ $(,)?) => {
            mod $ns {
                use super::*;

                $(
                    mod $Float {
                        use super::*;

                        $(
                            mod $Int {
                                use super::*;

                                generate_float_to_int_harness!(
                                    $Float => $Int,
                                    check_float_to_int_unchecked
                                );
                            }
                        )+
                    }
                )+
            }
        };
    }

    // float -> integer unchecked
    generate_float_to_int_harnesses!(
        check_f16_to_int_unchecked,
        (f16 => u8, u16, u32, u64, u128, usize, i8, i16, i32, i64, i128, isize),
        (f32 => u8, u16, u32, u64, u128, usize, i8, i16, i32, i64, i128, isize),
        (f64 => u8, u16, u32, u64, u128, usize, i8, i16, i32, i64, i128, isize),
        (f128 => u8, u16, u32, u64, u128, usize, i8, i16, i32, i64, i128, isize),
    );
}

