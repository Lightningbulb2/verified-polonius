//! `realpath` that remembers the folder of the last file. rustc asks for the real path of every library that it may load.
//! That is 42 files for an empty crate, all in the same folder. The C library looks at every folder on the way to each of
//! them, to see whether it is a symbolic link.

use std::ffi::{c_char, c_int, c_void, CStr};
use std::io;
use std::sync::Mutex;

extern "C" {
    /// The C library's `realpath`. Its result is new, and for `free`.
    fn canonicalize_file_name(path: *const c_char) -> *mut c_char;
    fn readlink(path: *const c_char, target: *mut c_char, size: usize) -> isize;
    fn strcpy(to: *mut c_char, from: *const c_char) -> *mut c_char;
    fn strdup(text: *const c_char) -> *mut c_char;
    fn free(memory: *mut c_void);
}

const NOT_A_LINK: c_int = 22; // EINVAL

/// The last folder, and its real path with a slash at the end.
static LAST: Mutex<(Vec<u8>, Vec<u8>)> = Mutex::new((Vec::new(), Vec::new()));

/// The real path of a file with an absolute path, if the file itself is not a link and there is no error.
fn in_folder(path: &[u8]) -> Option<Vec<u8>> {
    let slash = path.iter().rposition(|&byte| byte == b'/').filter(|&slash| slash > 0)?;
    let (folder, name) = (&path[..slash], &path[slash + 1..]);
    if path[0] != b'/' || matches!(name, b"" | b"." | b"..") {
        return None;
    }
    let mut last = LAST.lock().ok()?;
    if last.0 != folder {
        let folder = [folder, b"\0"].concat();
        // SAFETY: `folder` ends with 0, and so does the answer, which belongs to us.
        let real = unsafe {
            let real = canonicalize_file_name(folder.as_ptr().cast());
            if real.is_null() {
                return None;
            }
            let mut copy = CStr::from_ptr(real).to_bytes().to_vec();
            free(real.cast());
            if copy != b"/" {
                copy.push(b'/');
            }
            copy
        };
        *last = (folder[..slash].to_vec(), real);
    }
    let file = [&last.1, name, b"\0"].concat();
    let mut target = 0;
    // SAFETY: `file` ends with 0, and there is room for one byte.
    let length = unsafe { readlink(file.as_ptr().cast(), &raw mut target, 1) };
    (length < 0 && io::Error::last_os_error().raw_os_error() == Some(NOT_A_LINK)).then_some(file)
}

/// See `man realpath`. The library of rustc calls this one, because the program comes before the C library.
///
/// # Safety
/// `path` must be null or a string, and `resolved` null or valid for writes of `PATH_MAX` bytes.
#[no_mangle]
pub unsafe extern "C" fn realpath(path: *const c_char, resolved: *mut c_char) -> *mut c_char {
    // SAFETY: as promised above. All strings end with 0.
    unsafe {
        let found = if path.is_null() { None } else { in_folder(CStr::from_ptr(path).to_bytes()) };
        let new = match found {
            Some(file) => strdup(file.as_ptr().cast()),
            None => canonicalize_file_name(path),
        };
        if new.is_null() || resolved.is_null() {
            return new;
        }
        strcpy(resolved, new);
        free(new.cast());
        resolved
    }
}
