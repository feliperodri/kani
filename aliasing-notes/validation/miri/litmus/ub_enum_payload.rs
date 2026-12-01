// A reference into an enum's payload is invalidated by overwriting the enum.
#[cfg_attr(kani, kani::proof)]
fn main() {
    let mut o = Some(5i32);
    let p = &mut o as *mut Option<i32>;
    let r = match unsafe { &mut *p } {
        Some(v) => v,
        None => return,
    };
    unsafe { *p = Some(6) };
    *r = 1;
}
