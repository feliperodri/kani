#[cfg_attr(kani, kani::proof)]
fn main() {
    let mut b = Box::new(0);
    let r = unsafe { &mut *(&mut *b as *mut i32) };
    *b = 1;
    *r = 2;
}
