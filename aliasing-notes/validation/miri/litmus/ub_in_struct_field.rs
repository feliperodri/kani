// The reference is stored in a struct; Kani loses its tag (wildcard) and misses the UB.
struct Holder<'a> {
    r: &'a mut i32,
}

#[cfg_attr(kani, kani::proof)]
fn main() {
    let mut x = 0;
    let p = &mut x as *mut i32;
    let h = Holder { r: unsafe { &mut *p } };
    unsafe { *p = 1 };
    *h.r = 2;
}
