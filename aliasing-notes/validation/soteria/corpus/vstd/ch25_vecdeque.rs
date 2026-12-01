// verify-rust-std Challenge 25 (VecDeque, PR #681) safe-function list, as public-API harnesses run on
// the toolchain's own `std::collections::VecDeque` (the PR changes no function body, so the code is
// the same). Soteria cannot compile harnesses inside `alloc` and has no loop invariants, so the deque
// is built through the public API with a bounded symbolic capacity (<= 4) and a symbolic sequence of
// pushes and pops that reaches both the contiguous and the wrapped layout. Tree Borrows is checked by
// Soteria on every access. Elements are `Box<u8>` where moves and drops matter.
#![allow(unused)]
use std::collections::VecDeque;

const CAP: usize = 4;

fn any_small(max: usize) -> usize { let n: usize = kani::any(); kani::assume(n <= max); n }

/// Symbolic capacity <= CAP, then `k` pushes, `j` pops from the front, `m` more pushes: head lands
/// anywhere, and the layout wraps when `j > 0` and `k - j + m > cap - j`.
fn any_deque<T>(mut mk: impl FnMut(usize) -> T) -> VecDeque<T> {
    let mut d = VecDeque::with_capacity(any_small(CAP));
    let cap = d.capacity();
    let k = any_small(cap);
    for i in 0..k { d.push_back(mk(i)); }
    let j = any_small(k);
    for _ in 0..j { d.pop_front(); }
    let m = any_small(cap - d.len());
    for i in 0..m { d.push_back(mk(10 + i)); }
    d
}
fn bx(i: usize) -> Box<u8> { Box::new(i as u8) }
fn by(i: usize) -> u8 { i as u8 }

#[kani::proof] fn get() { let d = any_deque(by); let i = any_small(CAP); if let Some(x) = d.get(i) { let _ = *x; } }
#[kani::proof] fn get_mut() { let mut d = any_deque(by); let i = any_small(CAP); if let Some(x) = d.get_mut(i) { *x += 1; } }
#[kani::proof] fn swap() { let mut d = any_deque(bx); if d.len() > 0 { let (i, j) = (any_small(d.len() - 1), any_small(d.len() - 1)); d.swap(i, j); } }
#[kani::proof] fn as_slices() { let d = any_deque(by); let (a, b) = d.as_slices(); let _ = (a.iter().count(), b.iter().count()); }
#[kani::proof] fn as_mut_slices() { let mut d = any_deque(by); let (a, b) = d.as_mut_slices(); for x in a.iter_mut().chain(b.iter_mut()) { *x += 1; } }
#[kani::proof] fn range() { let d = any_deque(by); let s = any_small(d.len()); let e = s + any_small(d.len() - s); for x in d.range(s..e) { let _ = *x; } }
#[kani::proof] fn range_mut() { let mut d = any_deque(by); let s = any_small(d.len()); let e = s + any_small(d.len() - s); for x in d.range_mut(s..e) { *x += 1; } }
#[kani::proof] fn drain() { let mut d = any_deque(bx); let s = any_small(d.len()); let e = s + any_small(d.len() - s); let n = d.drain(s..e).count(); assert!(n == e - s); }
#[kani::proof] fn pop_front() { let mut d = any_deque(bx); let _ = d.pop_front(); let _ = d.front(); }
#[kani::proof] fn pop_back() { let mut d = any_deque(bx); let _ = d.pop_back(); let _ = d.back(); }
#[kani::proof] fn push_front() { let mut d = any_deque(bx); d.push_front(bx(99)); assert!(**d.front().unwrap() == 99); }
#[kani::proof] fn push_back() { let mut d = any_deque(bx); d.push_back(bx(99)); assert!(**d.back().unwrap() == 99); }
#[kani::proof] fn insert() { let mut d = any_deque(bx); let i = any_small(d.len()); d.insert(i, bx(99)); assert!(**d.get(i).unwrap() == 99); }
#[kani::proof] fn remove() { let mut d = any_deque(bx); if d.len() > 0 { let i = any_small(d.len() - 1); assert!(d.remove(i).is_some()); } }
#[kani::proof] fn split_off() { let mut d = any_deque(bx); let at = any_small(d.len()); let t = d.split_off(at); assert!(d.len() == at); drop(t); }
#[kani::proof] fn append() { let mut d = any_deque(bx); let mut o = any_deque(bx); let n = d.len() + o.len(); d.append(&mut o); assert!(d.len() == n && o.is_empty()); }
#[kani::proof] fn retain_mut() { let mut d = any_deque(bx); d.retain_mut(|x| { **x += 1; kani::any() }); }
#[kani::proof] fn resize_with() { let mut d = any_deque(bx); let n = any_small(CAP + 2); d.resize_with(n, || bx(7)); assert!(d.len() == n); }
#[kani::proof] fn make_contiguous() { let mut d = any_deque(bx); let n = d.len(); let s = d.make_contiguous(); assert!(s.len() == n); }
#[kani::proof] fn rotate_left() { let mut d = any_deque(bx); let n = any_small(d.len()); d.rotate_left(n); }
#[kani::proof] fn rotate_right() { let mut d = any_deque(bx); let n = any_small(d.len()); d.rotate_right(n); }
#[kani::proof] fn truncate() { let mut d = any_deque(bx); let n = any_small(CAP); d.truncate(n); }
#[kani::proof] fn shrink_to() { let mut d = any_deque(bx); let n = any_small(CAP); d.shrink_to(n); let _ = d.make_contiguous(); }
#[kani::proof] fn reserve() { let mut d = any_deque(bx); let n = any_small(CAP); d.reserve(n); d.push_back(bx(1)); }
#[kani::proof] fn grow_wrapped() { let mut d = any_deque(bx); for i in 0..3 { d.push_back(bx(i)); } let _ = d.as_slices(); }

// Sanity check that Tree Borrows violations are reported in this setup (must FAIL).
#[kani::proof] fn tb_canary() { let mut d: VecDeque<u8> = VecDeque::with_capacity(2); d.push_back(1);
    let (a, _) = d.as_mut_slices(); let r = &mut a[0]; let p = r as *mut u8; let r2 = unsafe { &mut *p };
    unsafe { *p = 2 }; *r2 = 3; }
// The same aliasing shape through VecDeque's own API: a slice from `as_slices` used after `as_mut_slices` (rejected by the borrow checker, so via raw pointers). Must FAIL.
#[kani::proof] fn tb_canary_api() { let mut d: VecDeque<u8> = VecDeque::with_capacity(2); d.push_back(1);
    let s = d.as_slices().0.as_ptr(); let (m, _) = d.as_mut_slices(); m[0] = 5; let _ = unsafe { *s }; }
