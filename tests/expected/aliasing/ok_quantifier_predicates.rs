// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z quantifiers

//! Quantifiers with the aliasing checks. Kani encodes a quantifier by the value of its predicate,
//! which the program does not run: the predicate's code has no Tree Borrows events, and it uses
//! copies of the predicate's closure and of the functions it calls without the aliasing checks.

#[kani::proof]
fn ok_forall_no_capture() {
    assert!(kani::forall!(|i in (0, 8)| i < 8));
}

#[kani::proof]
fn ok_forall_reads_captured_array() {
    let digits: [u8; 8] = kani::any();
    kani::assume(kani::forall!(|i in (0, 8)| digits[i] <= 9));
    assert!(digits[0] <= 9);
}

#[kani::proof]
fn ok_forall_arithmetic() {
    let k: u8 = kani::any();
    kani::assume(k < 100);
    assert!(kani::forall!(|i in (0, 8)| i + (k as usize) < 200));
}

#[kani::proof]
fn ok_exists_reads_captured_array() {
    let mut values: [u8; 4] = kani::any();
    values[2] = 7;
    assert!(kani::exists!(|i in (0, 4)| values[i] == 7));
}

#[inline(never)]
fn is_digit(d: u8) -> bool {
    d <= 9
}

/// The predicate calls a function, which the program also calls.
#[kani::proof]
fn ok_forall_calls_function() {
    let digits: [u8; 8] = kani::any();
    kani::assume(kani::forall!(|i in (0, 8)| is_digit(digits[i])));
    assert!(is_digit(digits[7]));
}

/// A closure that both the predicate and the program call: the program's call keeps its checks.
#[kani::proof]
fn ok_closure_called_in_quantifier_and_as_code() {
    let digits: [u8; 4] = kani::any();
    let read = |i: usize| digits[i] <= 9;
    kani::assume(kani::forall!(|i in (0, 4)| read(i)));
    assert!(read(3));
}
