#[cfg_attr(kani, kani::proof)]
fn main() {
    let mut a = String::from("a");
    let mut b = String::from("bb");
    std::mem::swap(&mut a, &mut b);
    let old = std::mem::replace(&mut a, String::new());
    let t = std::mem::take(&mut b);
    assert_eq!(old.len(), 2);
    assert_eq!(t.len(), 1);
}
