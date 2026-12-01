// A reborrow `&*p` is a read access through p's tag (Tree Borrows retags read the parent).
// That foreign read freezes the active `a`, so the later write through `a` is UB in Miri.
fn main() {
    let mut x = 0u8;
    let p = &mut x as *mut u8;
    let a = unsafe { &mut *p };
    *a = 1;
    let _b = unsafe { *p }; // control: an explicit read instead of a retag
    *a = 2;
}
