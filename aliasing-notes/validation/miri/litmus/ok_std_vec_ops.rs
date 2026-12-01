#[cfg_attr(kani, kani::proof)]
#[cfg_attr(kani, kani::unwind(5))]
fn main() {
    let mut v = vec![3u8, 1, 2];
    v.swap(0, 2);
    v.retain(|x| *x != 1);
    v.insert(0, 9);
    let last = v.pop();
    v.extend_from_slice(&[7, 7]);
    v.truncate(3);
    assert_eq!(last, Some(3));
    assert_eq!(v, [9, 2, 7]);
}
