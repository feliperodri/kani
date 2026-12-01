#[cfg_attr(kani, kani::proof)]
fn main() {
    let mut x = 0;
    let r = &mut x;
    let r2 = &mut *r;
    *r2 = 1;
    *r = 2;
    assert_eq!(x, 2);
}
