// UB under Stacked Borrows (the read through `p` pops `a`), fine under Tree Borrows (`a` is
// still reserved: it was never written).
#[cfg_attr(kani, kani::proof)]
fn main() {
    let mut x = 0;
    let p = &mut x as *mut i32;
    let a = unsafe { &mut *p };
    let _v = unsafe { *p };
    *a = 1;
}
