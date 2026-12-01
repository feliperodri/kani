// More references to the same location than Kani tracks at once.
#[cfg_attr(kani, kani::proof)]
#[cfg_attr(kani, kani::unwind(71))]
fn main() {
    let mut x = 0u32;
    let p = &mut x as *mut u32;
    for _ in 0..70 {
        let r = unsafe { &mut *p };
        *r += 1;
    }
    assert_eq!(x, 70);
}
