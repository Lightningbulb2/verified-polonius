//! `dladdr` without the name of the function. rustc asks which file an address of its library is from, to find its other
//! files. The C library's `dladdr` finds that out at once, but then it also goes through the 23,000 names of the library,
//! to say which function it is. Nobody wants to know, and for an empty crate that is 5% of all the work.

use std::ffi::{c_char, c_int, c_void};
use std::ptr;

#[repr(C)]
pub struct Info {
    file: *const c_char,
    file_start: *const c_void,
    name: *const c_char,
    start: *const c_void,
}

/// The beginning of the C library's `struct dl_phdr_info`.
#[repr(C)]
struct Object {
    offset: usize,
    file: *const c_char,
    segments: *const Segment,
    num_segments: u16,
}

/// `Elf64_Phdr`.
#[repr(C)]
struct Segment {
    kind: u32,
    flags: u32,
    file_offset: u64,
    address: usize,
    physical_address: u64,
    bytes_in_file: u64,
    bytes: usize,
    alignment: u64,
}

const LOADED: u32 = 1;

extern "C" {
    fn dl_iterate_phdr(
        each: extern "C" fn(&Object, usize, *mut c_void) -> c_int,
        data: *mut c_void,
    ) -> c_int;
    static program_invocation_name: *const c_char;
}

struct Search {
    address: usize,
    /// The name of the file, and where it is in memory.
    found: Option<(*const c_char, usize)>,
}

/// Stops with 1 if the address belongs to this object. `search` is a `Search`.
extern "C" fn look_into(object: &Object, _size: usize, search: *mut c_void) -> c_int {
    // SAFETY: that is what `dladdr` passes on, and nobody else uses it now.
    let search = unsafe { &mut *search.cast::<Search>() };
    // SAFETY: this is how many there are.
    let segments =
        unsafe { std::slice::from_raw_parts(object.segments, object.num_segments.into()) };
    let loaded = segments.iter().filter(|it| it.kind == LOADED);
    let mut starts = loaded.clone().map(|it| object.offset.wrapping_add(it.address));
    if !loaded.clone().any(|it| {
        search.address.wrapping_sub(object.offset.wrapping_add(it.address)) < it.bytes
    }) {
        return 0;
    }
    search.found = starts.next().map(|start| (object.file, start & !0xfff));
    1
}

/// See `man dladdr`. The library of rustc calls this one, because the program comes before the C library.
///
/// # Safety
/// `info` must be valid for writes.
#[no_mangle]
pub unsafe extern "C" fn dladdr(address: *const c_void, info: *mut Info) -> c_int {
    let mut search = Search { address: address as usize, found: None };
    // SAFETY: the callback gets what the C library promises, and the search.
    unsafe { dl_iterate_phdr(look_into, (&raw mut search).cast()) };
    let Some((mut file, start)) = search.found else { return 0 };
    // SAFETY: a string of the C library, and the program itself has an empty one.
    unsafe {
        if file.is_null() || *file == 0 {
            file = program_invocation_name;
        }
        info.write(Info {
            file,
            file_start: start as *const c_void,
            name: ptr::null(),
            start: ptr::null(),
        });
    }
    1
}
