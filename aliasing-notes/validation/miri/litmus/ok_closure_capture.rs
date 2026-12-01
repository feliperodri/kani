#[cfg_attr(kani, kani::proof)]
fn main() {
    let mut count = 0;
    let mut inc = || count += 1;
    inc();
    inc();
    let r = &count;
    assert_eq!(*r, 2);
}
