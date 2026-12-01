// Two sibling mutable references; writing through one disables the other.
#[cfg_attr(kani, kani::proof)]
fn main() {
    let mut x = 0;
    let p = &mut x as *mut i32;
    let a = unsafe { &mut *p };
    let b = unsafe { &mut *p };
    *b = 1;
    *a = 2;
}
