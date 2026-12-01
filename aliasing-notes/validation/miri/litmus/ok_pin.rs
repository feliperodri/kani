use std::pin::Pin;

#[cfg_attr(kani, kani::proof)]
fn main() {
    let mut x = 1u32;
    let mut pinned = Pin::new(&mut x);
    *pinned.as_mut().get_mut() += 1;
    let r = Pin::into_inner(pinned);
    *r += 1;
    assert_eq!(x, 3);
}
