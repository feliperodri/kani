// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks

//! `transmute` from cve-rs (https://github.com/Speykious/cve-rs, `src/transmute.rs` and
//! `src/lifetime_expansion.rs` at 54ba036), in safe Rust: rust-lang/rust#25860 lets a reference
//! into an enum outlive a write of the whole enum. The write through `dummy` disables the stale
//! reference `ref_to_b`, and reading through it after that is UB. Its callee is reached through a
//! function pointer, and the references pass through `black_box`.

#![deny(unsafe_code)]

use std::hint::black_box;

const STATIC_UNIT: &&() = &&();

#[inline(never)]
fn lifetime_translator_mut<'a, 'b, T: ?Sized>(_val_a: &'a &'b (), val_b: &'b mut T) -> &'a mut T {
    val_b
}

fn expand_mut<'a, 'b, T: ?Sized>(x: &'a mut T) -> &'b mut T {
    let f: for<'x> fn(_, &'x mut T) -> &'b mut T = lifetime_translator_mut;
    f(STATIC_UNIT, x)
}

fn transmute<A, B>(obj: A) -> B {
    #[allow(dead_code)]
    enum DummyEnum<A, B> {
        A(Option<Box<A>>),
        B(Option<Box<B>>),
    }

    #[inline(never)]
    fn transmute_inner<A, B>(dummy: &mut DummyEnum<A, B>, obj: A) -> B {
        let DummyEnum::B(ref_to_b) = dummy else { unreachable!() };
        let ref_to_b = expand_mut(ref_to_b);
        *dummy = DummyEnum::A(Some(Box::new(obj)));
        black_box(dummy);
        *ref_to_b.take().unwrap()
    }

    transmute_inner(black_box(&mut DummyEnum::B(None)), obj)
}

#[kani::proof]
fn ub_cve_rs_transmute() {
    let x: i32 = transmute::<f32, i32>(420.69);
    assert_eq!(x, 420.69f32.to_bits() as i32);
}
