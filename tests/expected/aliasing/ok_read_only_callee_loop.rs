// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! Read-only functions called in a loop, with writes through the caller's reference between the
//! calls: the functions get no entry tags, and every access is allowed.

#[inline(never)]
fn count_zero(s: &[u8; 4]) -> usize {
    let mut n = 0;
    let mut i = 0;
    while i < s.len() {
        if s[i] == 0 {
            n += 1;
        }
        i += 1;
    }
    n
}

#[inline(never)]
fn same(a: &u8, b: &u8) -> bool {
    *a == *b
}

#[kani::proof]
#[kani::unwind(6)]
fn ok_read_only_callee_loop() {
    let mut a = [1u8, 2, 3, 4];
    let s = &mut a;
    let mut k = 0;
    while k < 4 {
        assert!(count_zero(s) == k);
        s[k] = 0;
        k += 1;
    }
    assert!(same(&s[0], &s[1]));
    assert!(a == [0u8; 4]);
}
