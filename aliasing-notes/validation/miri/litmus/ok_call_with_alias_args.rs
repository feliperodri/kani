#[inline(never)]
fn add(a: &mut i32, b: &i32) {
    *a += *b;
}

#[cfg_attr(kani, kani::proof)]
fn main() {
    let mut x = 1;
    let y = 2;
    add(&mut x, &y);
    let r = &mut x;
    add(r, &y);
    assert_eq!(x, 5);
}
