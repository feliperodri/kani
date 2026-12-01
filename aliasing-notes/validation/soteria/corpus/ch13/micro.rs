#![allow(unused)]
#[kani::proof] #[kani::unwind(3)]
fn writes_1() { let mut x = 0u32; let p = &mut x as *mut u32; for i in 0..1 { unsafe { *p = i; } } }
#[kani::proof] #[kani::unwind(3)]
fn retags_1() { let mut x = 0u32; for i in 0..1 { let r = &mut x; *r = i; } }
#[inline(never)] fn callee_1(r: &mut u32) { *r += 1; }
#[kani::proof] #[kani::unwind(3)]
fn calls_1() { let mut x = 0u32; for _ in 0..1 { callee_1(&mut x); } }
#[kani::proof] #[kani::unwind(3)]
fn vec_push_1() { let mut v: Vec<u8> = Vec::with_capacity(1); for i in 0..1 { v.push(i as u8); } }

#[kani::proof] #[kani::unwind(10)]
fn writes_8() { let mut x = 0u32; let p = &mut x as *mut u32; for i in 0..8 { unsafe { *p = i; } } }
#[kani::proof] #[kani::unwind(10)]
fn retags_8() { let mut x = 0u32; for i in 0..8 { let r = &mut x; *r = i; } }
#[inline(never)] fn callee_8(r: &mut u32) { *r += 1; }
#[kani::proof] #[kani::unwind(10)]
fn calls_8() { let mut x = 0u32; for _ in 0..8 { callee_8(&mut x); } }
#[kani::proof] #[kani::unwind(10)]
fn vec_push_8() { let mut v: Vec<u8> = Vec::with_capacity(8); for i in 0..8 { v.push(i as u8); } }

#[kani::proof] #[kani::unwind(66)]
fn writes_64() { let mut x = 0u32; let p = &mut x as *mut u32; for i in 0..64 { unsafe { *p = i; } } }
#[kani::proof] #[kani::unwind(66)]
fn retags_64() { let mut x = 0u32; for i in 0..64 { let r = &mut x; *r = i; } }
#[inline(never)] fn callee_64(r: &mut u32) { *r += 1; }
#[kani::proof] #[kani::unwind(66)]
fn calls_64() { let mut x = 0u32; for _ in 0..64 { callee_64(&mut x); } }
#[kani::proof] #[kani::unwind(66)]
fn vec_push_64() { let mut v: Vec<u8> = Vec::with_capacity(64); for i in 0..64 { v.push(i as u8); } }
