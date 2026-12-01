// A `&mut` argument that was never written sees a foreign read, then is written: UB under Tree
// Borrows' protector rules (reserved, conflicted), and under Stacked Borrows.
#[inline(never)]
fn f(a: &mut i32, p: *const i32) {
    let _v = unsafe { *p };
    *a = 1;
}

#[cfg_attr(kani, kani::proof)]
fn main() {
    let mut x = 0;
    let p = &mut x as *mut i32;
    f(unsafe { &mut *p }, p);
}
