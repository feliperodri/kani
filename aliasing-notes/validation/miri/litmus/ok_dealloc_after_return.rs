use std::alloc::{Layout, alloc, dealloc};

#[inline(never)]
fn f(r: &mut u8) {
    *r = 1;
}

#[cfg_attr(kani, kani::proof)]
fn main() {
    unsafe {
        let p = alloc(Layout::new::<u8>());
        *p = 0;
        f(&mut *p);
        dealloc(p, Layout::new::<u8>());
    }
}
