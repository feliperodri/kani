#[cfg_attr(kani, kani::proof)]
fn main() {
    let mut o = Some(5i32);
    if let Some(v) = o.as_mut() {
        *v += 1;
    }
    let r = &mut o;
    *r = None;
    assert!(o.is_none());
}
