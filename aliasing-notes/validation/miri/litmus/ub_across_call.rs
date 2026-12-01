// The returned reference is the argument's; the parent's write disables it.
#[inline(never)]
fn id(r: &mut i32) -> &mut i32 {
    r
}

#[cfg_attr(kani, kani::proof)]
fn main() {
    let mut x = 0;
    let p = &mut x as *mut i32;
    let r = id(unsafe { &mut *p });
    unsafe { *p = 1 };
    *r = 2;
}
