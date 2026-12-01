// After `a` is written, a read through the parent freezes it; writing through it again is UB.
#[cfg_attr(kani, kani::proof)]
fn main() {
    let mut x = 0;
    let p = &mut x as *mut i32;
    let a = unsafe { &mut *p };
    *a = 1;
    let _v = unsafe { *p };
    *a = 2;
}
