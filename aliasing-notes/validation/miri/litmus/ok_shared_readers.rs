#[cfg_attr(kani, kani::proof)]
fn main() {
    let mut x = 1;
    let p = &mut x as *mut i32;
    let a = unsafe { &*p };
    let b = unsafe { &*p };
    assert_eq!(*a + *b, 2);
    unsafe { *p = 3 };
    assert_eq!(x, 3);
}
