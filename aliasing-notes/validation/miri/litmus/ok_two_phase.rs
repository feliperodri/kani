#[cfg_attr(kani, kani::proof)]
fn main() {
    let mut v = Vec::with_capacity(2);
    v.push(1usize);
    v.push(v.len());
    assert_eq!(v[1], 1);
}
