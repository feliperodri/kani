// Extracted from verify-rust-std Challenge 6 (vstd/library/core/src/ptr/non_null.rs, `mod verify`):
// a sample of 26 of its 96 harnesses, run on the toolchain's own `std::ptr::NonNull`, because Soteria
// cannot compile harnesses inside `core`. Changes: `proof_for_contract` -> `proof` (contracts not
// checked); Kani's `PointerGenerator` is replaced by the shim below (a nondeterministic N-byte buffer
// and a nondeterministic in-bounds offset); `any_in_bounds` returns aligned pointers, because the
// `requires` of the aligned operations (`can_write`/`can_dereference`) would prune unaligned ones,
// and the `*_unaligned` harnesses use `any_in_bounds_unaligned`.
#![allow(unused)]
#![feature(ptr_metadata)]
use std::num::NonZeroUsize;
use std::ptr::{self, null_mut, NonNull};
use std::mem;

pub struct ArbitraryPointer<T> { pub ptr: *mut T }
pub struct PointerGenerator<const N: usize> { buf: [u8; N] }
impl<const N: usize> PointerGenerator<N> {
    pub fn new() -> Self { PointerGenerator { buf: kani::any() } }
    pub fn any_in_bounds_unaligned<T>(&mut self) -> ArbitraryPointer<T> {
        let size = mem::size_of::<T>();
        let off: usize = kani::any();
        kani::assume(off <= N && size <= N - off);
        ArbitraryPointer { ptr: unsafe { self.buf.as_mut_ptr().add(off) } as *mut T }
    }
    // bytes from `p` to the end of the buffer (for the `same_allocation` part of `add`'s requires)
    pub fn remaining(&self, p: *const u8) -> usize { N - (p as usize - self.buf.as_ptr() as usize) }
    pub fn any_in_bounds<T>(&mut self) -> ArbitraryPointer<T> {
        let p = self.any_in_bounds_unaligned::<T>();
        kani::assume(p.ptr.is_aligned());
        p
    }
}

#[repr(packed, C)]
struct Packed { _padding: u8, unaligned: u32 }

// core's `impl<T> kani::Arbitrary for NonNull<T>` (orphan rule: cannot be an impl here)
fn any_nonnull<T>() -> NonNull<T> {
    let ptr: *mut T = kani::any::<usize>() as *mut T;
    kani::assume(!ptr.is_null());
    NonNull::new(ptr).expect("Non-null pointer expected")
}

trait SampleTrait { fn get_value(&self) -> i32; }
struct SampleStruct { value: i32 }
impl SampleTrait for SampleStruct { fn get_value(&self) -> i32 { self.value } }

    // pub const unsafe fn new_unchecked(ptr: *mut T) -> Self
    #[kani::proof] // was proof_for_contract(NonNull::new_unchecked)
    pub fn non_null_check_new_unchecked() {
        let raw_ptr = kani::any::<usize>() as *mut i32;
        kani::assume(!raw_ptr.is_null()); // requires (assumed, as proof_for_contract does)
        unsafe {
            let _ = NonNull::new_unchecked(raw_ptr);
        }
    }

    // pub const fn new(ptr: *mut T) -> Option<Self>
    #[kani::proof] // was proof_for_contract(NonNull::new)
    pub fn non_null_check_new() {
        let mut x: i32 = kani::any();
        let xptr = &mut x;
        let maybe_null_ptr = if kani::any() { xptr as *mut i32 } else { null_mut() };
        let _ = NonNull::new(maybe_null_ptr);
    }

    // pub const unsafe fn read(self) -> T where T: Sized
    #[kani::proof] // was proof_for_contract(NonNull::read)
    pub fn non_null_check_read() {
        let ptr_u8: *mut u8 = &mut kani::any();
        let nonnull_ptr_u8 = NonNull::new(ptr_u8).unwrap();
        unsafe {
            let result = nonnull_ptr_u8.read();
            kani::assert(*ptr_u8 == result, "read returns the correct value");
        }

        // array example
        const ARR_LEN: usize = 10000;
        let mut generator = PointerGenerator::<ARR_LEN>::new();
        let raw_ptr: *mut i8 = generator.any_in_bounds().ptr;
        let nonnull_ptr = unsafe { NonNull::new(raw_ptr).unwrap() };
        unsafe {
            let result = nonnull_ptr.read();
            kani::assert(*nonnull_ptr.as_ptr() == result, "read returns the correct value");
        }
    }

    // pub unsafe fn read_volatile(self) -> T where T: Sized
    #[kani::proof] // was proof_for_contract(NonNull::read_volatile)
    pub fn non_null_check_read_volatile() {
        let ptr_u8: *mut u8 = &mut kani::any();
        let nonnull_ptr_u8 = NonNull::new(ptr_u8).unwrap();
        unsafe {
            let result = nonnull_ptr_u8.read_volatile();
            kani::assert(*ptr_u8 == result, "read returns the correct value");
        }

        // array example
        const ARR_LEN: usize = 10000;
        let mut generator = PointerGenerator::<ARR_LEN>::new();
        let raw_ptr: *mut i8 = generator.any_in_bounds_unaligned().ptr;
        let nonnull_ptr = unsafe { NonNull::new(raw_ptr).unwrap() };
        unsafe {
            let result = nonnull_ptr.read_volatile();
            kani::assert(*nonnull_ptr.as_ptr() == result, "read returns the correct value");
        }
    }

    // pub const unsafe fn read_unaligned(self) -> T where T: Sized
    #[kani::proof] // was proof_for_contract(NonNull::read_unaligned)
    pub fn non_null_check_read_unaligned() {
        // unaligned pointer
        let mut generator = PointerGenerator::<10000>::new();
        let unaligned_ptr: *mut u8 = generator.any_in_bounds_unaligned().ptr;
        let unaligned_nonnull_ptr = NonNull::new(unaligned_ptr).unwrap();
        unsafe {
            let result = unaligned_nonnull_ptr.read_unaligned();
            kani::assert(
                *unaligned_nonnull_ptr.as_ptr() == result,
                "read returns the correct value",
            );
        }

        // read an unaligned value from a packed struct
        let unaligned_value: u32 = kani::any();
        let packed = Packed { _padding: kani::any::<u8>(), unaligned: unaligned_value };

        let unaligned_ptr = ptr::addr_of!(packed.unaligned);
        let nonnull_packed_ptr = NonNull::new(unaligned_ptr as *mut u32).unwrap();
        let v = unsafe { nonnull_packed_ptr.read_unaligned() };
        assert_eq!(v, unaligned_value);
    }

    // pub const unsafe fn add(self, count: usize) -> Self
    #[kani::proof] // was proof_for_contract(NonNull::add)
    pub fn non_null_check_add() {
        const SIZE: usize = 100000;
        let mut generator = PointerGenerator::<100000>::new();
        let raw_ptr: *mut i8 = generator.any_in_bounds().ptr;
        let ptr = unsafe { NonNull::new(raw_ptr).unwrap() };
        // Create a non-deterministic count value
        let count: usize = kani::any();
        // requires (assumed, as proof_for_contract does): the offset stays in the allocation
        kani::assume(count <= generator.remaining(raw_ptr as *const u8));

        unsafe {
            let result = ptr.add(count);
        }
    }

    // pub fn addr(self) -> NonZero<usize>
    #[kani::proof] // was proof_for_contract(NonNull::addr)
    pub fn non_null_check_addr() {
        // Create NonNull pointer & get pointer address
        let x = kani::any::<usize>() as *mut i32;
        let Some(nonnull_xptr) = NonNull::new(x) else {
            return;
        };
        let address = nonnull_xptr.addr();
    }

    #[kani::proof] // was proof_for_contract(NonNull::as_mut)
    pub fn non_null_check_as_mut() {
        let mut x: i32 = kani::any();
        if let Some(mut ptr) = NonNull::new(&mut x as *mut i32) {
            unsafe {
                let result = ptr.as_mut();
            }
        }
    }

    #[kani::proof] // was proof_for_contract(NonNull::as_ref)
    pub fn non_null_check_as_ref() {
        let mut x: i32 = kani::any();
        if let Some(ptr) = NonNull::new(&mut x as *mut i32) {
            unsafe {
                let _ = ptr.as_ref();
            }
        }
    }

    #[kani::proof] // was proof_for_contract(NonNull::replace)
    pub fn non_null_check_replace() {
        let mut x: i32 = kani::any();
        let mut y: i32 = kani::any();

        let origin_ptr = NonNull::new(&mut x as *mut i32).unwrap();
        unsafe {
            let captured_original = ptr::read(origin_ptr.as_ptr());
            let replaced = origin_ptr.replace(y);
            let after_replace = ptr::read(origin_ptr.as_ptr());

            assert_eq!(captured_original, replaced);
            assert_eq!(after_replace, y)
        }
    }

    #[kani::proof] // was proof_for_contract(NonNull::drop_in_place)
    pub fn non_null_check_drop_in_place() {
        struct Droppable {
            value: i32,
        }
        impl Drop for Droppable {
            fn drop(&mut self) {}
        }

        let mut droppable = Droppable { value: kani::any() };
        let ptr = NonNull::new(&mut droppable as *mut Droppable).unwrap();
        unsafe {
            ptr.drop_in_place();
        }
    }

    #[kani::proof] // was proof_for_contract(NonNull::swap)
    pub fn non_null_check_swap() {
        let mut a: i32 = kani::any();
        let mut b: i32 = kani::any();

        let ptr_a = NonNull::new(&mut a as *mut i32).unwrap();
        let ptr_b = NonNull::new(&mut b as *mut i32).unwrap();

        unsafe {
            let old_a = ptr::read(ptr_a.as_ptr());
            let old_b = ptr::read(ptr_b.as_ptr());
            ptr_a.swap(ptr_b);
            // Verify that the values have been swapped.
            let new_a = ptr::read(ptr_a.as_ptr());
            let new_b = ptr::read(ptr_b.as_ptr());
            assert_eq!(old_a, new_b);
            assert_eq!(old_b, new_a);
        }
    }

    #[kani::proof] // was proof_for_contract(NonNull::as_ptr)
    pub fn non_null_check_as_ptr() {
        // Create a non-null pointer to a random value
        let non_null_ptr: *mut i32 = kani::any::<usize>() as *mut i32;
        if let Some(ptr) = NonNull::new(non_null_ptr) {
            let result = ptr.as_ptr();
        }
    }

    #[kani::proof] // was proof_for_contract(NonNull::<T>::cast)
    pub fn non_null_check_cast() {
        // Create a non-null pointer to a random value
        let non_null_ptr: *mut i32 = kani::any::<usize>() as *mut i32;
        if let Some(ptr) = NonNull::new(non_null_ptr) {
            let result: NonNull<u8> = ptr.cast();
        }
    }

    #[kani::proof]
    pub fn non_null_check_len() {
        // Create a non-deterministic NonNull pointer using kani::any()
        let non_null_ptr: NonNull<i8> = any_nonnull(); // core: impl Arbitrary for NonNull<T>
        // Create a non-deterministic size using kani::any()
        let size: usize = kani::any();
        // Create a NonNull slice from the non-null pointer and size
        let non_null_slice: NonNull<[i8]> = NonNull::slice_from_raw_parts(non_null_ptr, size);

        // Perform the length check
        let len = non_null_slice.len();
        assert!(len == size);
    }

    #[kani::proof]
    pub fn non_null_check_is_empty() {
        // Create a non-deterministic NonNull pointer using kani::any()
        let non_null_ptr: NonNull<i8> = any_nonnull(); // core: impl Arbitrary for NonNull<T>
        // Create a non-deterministic size using kani::any(), constrained to zero
        let size: usize = 0;

        // Create a NonNull slice from the non-null pointer and size
        let non_null_slice: NonNull<[i8]> =
            unsafe { NonNull::slice_from_raw_parts(non_null_ptr, size) };

        // Perform the is_empty check
        let is_empty = non_null_slice.is_empty();
        assert!(is_empty);
    }

    #[kani::proof] // was proof_for_contract(NonNull::write)
    pub fn non_null_check_write_unit() {
        // Create a pointer generator for the given type with appropriate byte size
        let mut generator = PointerGenerator::<1>::new();

        // Get a raw pointer from the generator
        let raw_ptr: *mut () = generator.any_in_bounds().ptr;

        // Create a non-null pointer from the raw pointer
        let ptr = NonNull::new(raw_ptr).unwrap();

        // Create a non-deterministic value to write
        let new_value: () = kani::any();

        unsafe {
            // Perform the volatile write operation
            ptr.write(new_value);

            // Read back the value and assert it's correct
            assert_eq!(ptr.as_ptr().read(), new_value);
        }
    }

    macro_rules! generate_write_harness {
        ($type:ty, $harness_name:ident) => {
            #[kani::proof] // was proof_for_contract(NonNull::write)
            pub fn $harness_name() {
                // Create a pointer generator for the given type with appropriate byte size
                const ARR_SIZE: usize = mem::size_of::<$type>() * 100;
                let mut generator = PointerGenerator::<ARR_SIZE>::new();

                // Get a raw pointer from the generator
                let raw_ptr: *mut $type = generator.any_in_bounds().ptr;

                // Create a non-null pointer from the raw pointer
                let ptr = NonNull::new(raw_ptr).unwrap();

                // Create a non-deterministic value to write
                let new_value: $type = kani::any();

                unsafe {
                    // Perform the volatile write operation
                    ptr.write(new_value);

                    // Read back the value and assert it's correct
                    assert_eq!(ptr.as_ptr().read(), new_value);
                }
            }
        };
    }

    macro_rules! generate_write_unaligned_harness {
        ($type:ty, $harness_name:ident) => {
            #[kani::proof] // was proof_for_contract(NonNull::write_unaligned)
            pub fn $harness_name() {
                // Create a pointer generator for the given type with appropriate byte size
                const ARR_SIZE: usize = mem::size_of::<$type>() * 100;
                let mut generator = PointerGenerator::<ARR_SIZE>::new();

                // Get a raw pointer from the generator
                let raw_ptr: *mut $type = generator.any_in_bounds_unaligned().ptr;

                // Create a non-null pointer from the raw pointer
                let ptr = NonNull::new(raw_ptr).unwrap();

                // Create a non-deterministic value to write
                let new_value: $type = kani::any();

                unsafe {
                    // Perform the volatile write operation
                    ptr.write_unaligned(new_value);

                    // Read back the value and assert it's correct
                    assert_eq!(ptr.as_ptr().read_unaligned(), new_value);
                }
            }
        };
    }

    macro_rules! generate_write_volatile_harness {
        ($type:ty, $harness_name:ident) => {
            #[kani::proof] // was proof_for_contract(NonNull::write_volatile)
            pub fn $harness_name() {
                // Create a pointer generator for the given type with appropriate byte size
                const ARR_SIZE: usize = mem::size_of::<$type>() * 100;
                let mut generator = PointerGenerator::<ARR_SIZE>::new();

                // Get a raw pointer from the generator
                let raw_ptr: *mut $type = generator.any_in_bounds().ptr;

                // Create a non-null pointer from the raw pointer
                let ptr = NonNull::new(raw_ptr).unwrap();

                // Create a non-deterministic value to write
                let new_value: $type = kani::any();

                unsafe {
                    // Perform the volatile write operation
                    ptr.write_volatile(new_value);

                    // Read back the value and assert it's correct
                    assert_eq!(ptr.as_ptr().read_volatile(), new_value);
                }
            }
        };
    }

    generate_write_harness!(i8, non_null_check_write_i8);
    generate_write_harness!(i32, non_null_check_write_i32);
    generate_write_harness!(u64, non_null_check_write_u64);
    generate_write_harness!(u128, non_null_check_write_u128);
    generate_write_unaligned_harness!(i8, non_null_check_write_unaligned_i8);
    generate_write_unaligned_harness!(u32, non_null_check_write_unaligned_u32);
    generate_write_unaligned_harness!(i64, non_null_check_write_unaligned_i64);
    generate_write_volatile_harness!(i16, non_null_check_write_volatile_i16);
    generate_write_volatile_harness!(usize, non_null_check_write_volatile_usize);

