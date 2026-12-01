#[cfg_attr(kani, kani::proof)]
fn main() {
    let mut x = 0;
    let p = &mut x as *mut i32;
    let r = unsafe { &mut *p };
    unsafe { *p = 1 };
    let _v = *r;
}
