// Stand-in for Miri's tests/utils for the Kani port: the borrow-tracker debugging hooks become
// no-ops (they print state and name tags; they do not access memory), so the same file runs
// under Kani and under Miri.
#![allow(dead_code, unused_macros, unused_macro_rules, unused_imports)]

macro_rules! alloc_id {
    ($ptr:expr) => {
        $crate::utils::miri_get_alloc_id($ptr as *const _ as *const ())
    };
}
macro_rules! print_state {
    ($alloc_id:expr) => {
        print_state!($alloc_id, false);
    };
    ($alloc_id:expr, $show:expr) => {
        $crate::utils::miri_print_borrow_state($alloc_id, $show);
    };
}
macro_rules! name {
    ($ptr:expr, $name:expr) => { name!($ptr => 0, $name); };
    ($ptr:expr) => { name!($ptr => 0, stringify!($ptr)); };
    ($ptr:expr => $nth_parent:expr) => { name!($ptr => $nth_parent, stringify!($ptr)); };
    ($ptr:expr => $nth_parent:expr, $name:expr) => {
        let _ = ($ptr as *const _ as *const (), $nth_parent, $name);
    };
}

pub unsafe fn miri_get_alloc_id(_ptr: *const ()) -> u64 { 0 }
pub unsafe fn miri_print_borrow_state(_alloc_id: u64, _show_unnamed: bool) {}
pub fn run_provenance_gc() {}
