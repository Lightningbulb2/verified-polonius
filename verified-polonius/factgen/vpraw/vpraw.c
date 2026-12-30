/* vpraw: runs the Lean checker on raw tables read from stdin, one function after the other.
 *
 * The bundle format stores numbers of rows, so it cannot express a table whose length is not a
 * multiple of the row size. This driver passes bytes to `vp_check_raw` exactly as they come.
 *
 * Request:  5 counts (points, origins, loans, variables, paths), then 19 tables in the order of
 *           docs/FORMAT.md, each as its length in bytes followed by the bytes.
 * Response: length in bytes, then the answer as encoded by VP/Ffi.lean.
 * All numbers are little-endian u32. The program ends at the end of the input.
 *
 * With VPRAW_COVERAGE each response goes on with the length and contents of a table that says how
 * often each branch of the checker's C code ran: one byte per branch, 0 for never, then 1, 2, 3 and
 * 4..8 for 4-7, 8-15, 16-31, 32-127 and more. Then two numbers from the exact stage, 0 if it was not
 * reached: how many origins matter there, and how many slots they got. `--list` prints the address of
 * each branch.
 */
#include <lean/lean.h>

/* Lean ships a C compiler but no libc headers. */
extern long read(int, void *, size_t);
extern long write(int, const void *, size_t);
__attribute__((noreturn)) extern void _exit(int);
__attribute__((noreturn)) extern void abort(void);
extern size_t strlen(const char *);

extern void lean_initialize_runtime_module(void);
extern lean_object *initialize_vp_VP_Ffi(uint8_t builtin);
extern lean_object *vp_check_raw(uint32_t, uint32_t, uint32_t, uint32_t, uint32_t,
    lean_object *, lean_object *, lean_object *, lean_object *, lean_object *, lean_object *,
    lean_object *, lean_object *, lean_object *, lean_object *, lean_object *, lean_object *,
    lean_object *, lean_object *, lean_object *, lean_object *, lean_object *, lean_object *,
    lean_object *);

static void say(const char *text) { (void)!write(2, text, strlen(text)); }

__attribute__((noreturn)) void vpraw_failed(const char *file, int line, const char *condition) {
    char digits[12];
    int i = 11;
    digits[i] = 0;
    do digits[--i] = '0' + line % 10; while (line /= 10);
    say("ASSERTION FAILED: "); say(condition); say(" at "); say(file); say(":"); say(digits + i);
    say("\n");
    abort();
}

static void put(const uint8_t *from, size_t bytes);

#ifdef VPRAW_COVERAGE
/* clang's -fsanitize-coverage=trace-pc-guard,pc-table calls these. */
#define MAX_BRANCHES (1 << 16)
static uint32_t branches, runs[MAX_BRANCHES];
static const uintptr_t *addresses;
extern const char __executable_start[];

void __sanitizer_cov_trace_pc_guard_init(uint32_t *start, uint32_t *stop) {
    if (start == stop || *start) return;
    for (uint32_t *g = start; g < stop; g++) *g = ++branches;
    if (branches >= MAX_BRANCHES) { say("vpraw: too many branches\n"); _exit(3); }
}
void __sanitizer_cov_pcs_init(const uintptr_t *start, const uintptr_t *stop) {
    (void)stop;
    addresses = start;
}
void __sanitizer_cov_trace_pc_guard(uint32_t *guard) {
    if (*guard) runs[*guard - 1]++;
}

/* The linker sends the call of `slots?` in Exact.lean here (--wrap). */
static uint32_t members, slots;
extern lean_object *__real_lp_vp_VP_Exact_slots_x3f(lean_object *, lean_object *, lean_object *,
    lean_object *, lean_object *, lean_object *);
lean_object *__wrap_lp_vp_VP_Exact_slots_x3f(lean_object *f, lean_object *cfg, lean_object *us,
    lean_object *ks, lean_object *lo, lean_object *s) {
    members = (uint32_t)lean_array_size(ks);
    lean_object *r = __real_lp_vp_VP_Exact_slots_x3f(f, cfg, us, ks, lo, s);
    if (!lean_is_scalar(r)) slots = (uint32_t)lean_unbox(lean_ctor_get(lean_ctor_get(r, 0), 2));
    return r;
}

static void list_branches(void) {
    for (uint32_t i = 0; i < branches; i++) {
        char line[24];
        uintptr_t address = addresses[2 * i] - (uintptr_t)__executable_start;
        int n = 0;
        line[n++] = '0'; line[n++] = 'x';
        for (int shift = 44; shift >= 0; shift -= 4) line[n++] = "0123456789abcdef"[address >> shift & 15];
        line[n++] = ' ';
        line[n++] = addresses[2 * i + 1] & 1 ? 'f' : '-'; /* f: the beginning of a function */
        line[n++] = '\n';
        put((const uint8_t *)line, (size_t)n);
    }
}

static void put_coverage(void) {
    static uint8_t table[4 + MAX_BRANCHES + 8];
    uint32_t size = branches + 8;
    for (int i = 0; i < 4; i++) table[i] = (uint8_t)(size >> 8 * i);
    for (uint32_t i = 0; i < branches; i++) {
        uint32_t n = runs[i];
        table[4 + i] = (uint8_t)(n < 4 ? n : n < 8 ? 4 : n < 16 ? 5 : n < 32 ? 6 : n < 128 ? 7 : 8);
        runs[i] = 0;
    }
    for (int i = 0; i < 4; i++) {
        table[4 + branches + (uint32_t)i] = (uint8_t)(members >> 8 * i);
        table[8 + branches + (uint32_t)i] = (uint8_t)(slots >> 8 * i);
    }
    members = slots = 0;
    put(table, 4 + size);
}
#endif

static uint8_t in[1 << 16];
static size_t have, used;

/* Reads `bytes` bytes. Returns 0 if the input ends before the first of them. */
static int get(void *to, size_t bytes) {
    uint8_t *p = to;
    size_t done = 0;
    while (done < bytes) {
        if (used == have) {
            long n = read(0, in, sizeof in);
            if (n <= 0) {
                if (done == 0) return 0;
                say("vpraw: input ends inside a function\n");
                _exit(3);
            }
            have = (size_t)n;
            used = 0;
        }
        p[done++] = in[used++];
    }
    return 1;
}

static void must_get(void *to, size_t bytes) {
    if (bytes && !get(to, bytes)) {
        say("vpraw: input ends inside a function\n");
        _exit(3);
    }
}

static void put(const uint8_t *from, size_t bytes) {
    while (bytes) {
        long n = write(1, from, bytes);
        if (n <= 0) _exit(3);
        from += n;
        bytes -= (size_t)n;
    }
}

int main(int argc, char **argv) {
#ifdef VPRAW_COVERAGE
    if (argc == 2 && strlen(argv[1]) == 6) {
        list_branches();
        return 0;
    }
#endif
    (void)argc; (void)argv;
    lean_initialize_runtime_module();
    lean_object *r = initialize_vp_VP_Ffi(1);
    if (!lean_io_result_is_ok(r)) {
        lean_io_result_show_error(r);
        return 3;
    }
    lean_dec_ref(r);
    lean_io_mark_end_initialization();
#ifdef VPRAW_COVERAGE
    for (uint32_t i = 0; i < branches; i++) runs[i] = 0;
#endif

    uint32_t n[5];
    while (get(n, sizeof n)) {
        lean_object *t[19];
        for (int i = 0; i < 19; i++) {
            uint32_t bytes;
            must_get(&bytes, sizeof bytes);
            t[i] = lean_alloc_sarray(1, bytes, bytes);
            must_get(lean_sarray_cptr(t[i]), bytes);
        }
        lean_object *out = vp_check_raw(n[0], n[1], n[2], n[3], n[4],
            t[0], t[1], t[2], t[3], t[4], t[5], t[6], t[7], t[8],
            t[9], t[10], t[11], t[12], t[13], t[14], t[15], t[16], t[17], t[18]);
        /* One write for the length and the answer: the reader waits for both. */
        size_t size = lean_sarray_size(out);
        lean_object *all = lean_alloc_sarray(1, size + 4, size + 4);
        uint8_t *b = lean_sarray_cptr(all);
        for (int i = 0; i < 4; i++) b[i] = (uint8_t)(size >> 8 * i);
        for (size_t i = 0; i < size; i++) b[4 + i] = lean_sarray_cptr(out)[i];
        put(b, size + 4);
        lean_dec(all);
        lean_dec(out);
#ifdef VPRAW_COVERAGE
        put_coverage();
#endif
    }
    return 0;
}
