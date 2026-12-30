/* C interface to the verified checker. See rust/verified-polonius for the Rust side. */
#include <lean/lean.h>
#include <stddef.h>
#include <stdint.h>

extern void lean_initialize_runtime_module(void);
extern void lean_initialize_thread(void);
extern void lean_finalize_thread(void);
extern lean_object *VP_INIT(uint8_t builtin);

extern lean_object *vp_check_raw(uint32_t, uint32_t, uint32_t, uint32_t, uint32_t,
    lean_object *, lean_object *, lean_object *, lean_object *, lean_object *, lean_object *,
    lean_object *, lean_object *, lean_object *, lean_object *, lean_object *, lean_object *,
    lean_object *, lean_object *, lean_object *, lean_object *, lean_object *, lean_object *,
    lean_object *);
extern lean_object *vp_check_both_raw(uint32_t, uint32_t, uint32_t, uint32_t, uint32_t,
    lean_object *, lean_object *, lean_object *, lean_object *, lean_object *, lean_object *,
    lean_object *, lean_object *, lean_object *, lean_object *, lean_object *, lean_object *,
    lean_object *, lean_object *, lean_object *, lean_object *, lean_object *, lean_object *,
    lean_object *, lean_object *, lean_object *);
extern uint8_t vp_accept(lean_obj_arg, uint8_t);

#ifdef VP_USE_MALLOC
/* The memory of Lean objects comes from the malloc of the program that this is linked into. These are all
   functions of Lean's own memory manager (mimalloc) that its runtime and the checker call, so the linker
   leaves that out, and the time it needs when a program starts. */
extern void *malloc(size_t);
extern void free(void *);
void *mi_malloc(size_t bytes) { return malloc(bytes); }
void *mi_malloc_small(size_t bytes) { return malloc(bytes); }
void *mi_new_n(size_t count, size_t size) {
    size_t bytes;
    void *p = __builtin_mul_overflow(count, size, &bytes) ? 0 : malloc(bytes);
    if (!p) lean_internal_panic_out_of_memory();
    return p;
}
void mi_free(void *p) { free(p); }
void mi_free_size(void *p, size_t bytes) { free(p); }
#endif

#ifdef VP_WITHOUT_INIT
/* This takes the place of the function that sets up all of Lean's standard library, which takes longer than to check a
   small function. The checker needs only one object from there that has to be set up: the empty byte array. Whoever
   uses this has to make sure of that (see rustc/build.sh). */
extern lean_object *l_ByteArray_empty;
lean_object *initialize_Init(uint8_t builtin) {
    l_ByteArray_empty = lean_alloc_sarray(1, 0, 0);
    lean_mark_persistent(l_ByteArray_empty);
    return lean_io_result_mk_ok(lean_box(0));
}
#endif

/* Returns 0 on success. Call once, before anything else except vp_quick. */
int vp_init(void) {
#ifndef VP_USE_MALLOC
    /* Lean's memory manager (mimalloc 2.2.3) reserves addresses in ranges of 1 GB, where it never
       finds room for a block of more than 64 MB. It gets such blocks straight from the system then,
       and forgets to give them back. In a range of 64 GB (addresses, not memory) it finds room. */
    mi_option_set(mi_option_arena_reserve, 64L << 20); /* in KiB */
#endif
    lean_initialize_runtime_module();
    lean_object *r = VP_INIT(1);
    int bad = !lean_io_result_is_ok(r);
    lean_dec_ref(r);
    if (!bad) lean_io_mark_end_initialization();
    return bad;
}

/* Every thread other than the one that called vp_init brackets its calls with these. */
void vp_thread_start(void) { lean_initialize_thread(); }
void vp_thread_end(void) { lean_finalize_thread(); }

/* A table of `bytes` bytes, to be filled through vp_data before use. */
lean_object *vp_table(size_t bytes) { return lean_alloc_sarray(1, bytes, bytes); }
uint8_t *vp_data(lean_object *o) { return lean_sarray_cptr(o); }
size_t vp_len(lean_object *o) { return lean_sarray_size(o); }
void vp_drop(lean_object *o) { lean_dec(o); }

/* Checks the function with these 19 tables (docs/FORMAT.md order), which stay the caller's; returns
   the encoded result. */
lean_object *vp_run(const uint32_t n[5], lean_object *const t[19]) {
    for (int i = 0; i < 19; i++) lean_inc(t[i]); /* Lean frees its arguments */
    return vp_check_raw(n[0], n[1], n[2], n[3], n[4],
        t[0], t[1], t[2], t[3], t[4], t[5], t[6], t[7], t[8],
        t[9], t[10], t[11], t[12], t[13], t[14], t[15], t[16], t[17], t[18]);
}

/* The same with both rule sets (lean/VP/Alpha.lean); consumes the last two tables. */
lean_object *vp_run_both(const uint32_t n[5], lean_object *const t[19],
    lean_object *forward_only, lean_object *backward_only) {
    for (int i = 0; i < 19; i++) lean_inc(t[i]);
    return vp_check_both_raw(n[0], n[1], n[2], n[3], n[4],
        t[0], t[1], t[2], t[3], t[4], t[5], t[6], t[7], t[8],
        t[9], t[10], t[11], t[12], t[13], t[14], t[15], t[16], t[17], t[18],
        forward_only, backward_only);
}

/* Frees the 19 tables. */
void vp_drop_tables(lean_object *const t[19]) {
    size_t bytes = 0;
    for (int i = 0; i < 19; i++) {
        bytes += lean_sarray_size(t[i]);
        lean_dec(t[i]);
    }
#ifndef VP_USE_MALLOC
    /* Few functions are this big. The next ones don't need the memory, but the caller might. */
    if (bytes >= 16 << 20) mi_collect(true);
#endif
}

/* The quick check, for an outline of n words. They come after 24 bytes that the caller has left free: there
   Lean has the header of a byte table. (Allocating a table and copying the words takes too long for the largest ones.) */
_Static_assert(offsetof(lean_sarray_object, m_data) == 24, "other header");
uint8_t vp_quick(void *table, size_t n, uint8_t conditions) {
    lean_sarray_object *o = table;
    lean_set_st_header(&o->m_header, LeanScalarArray, 1);
    o->m_header.m_rc = 0; /* then Lean does not count references to it, and never frees it */
    o->m_size = o->m_capacity = 4 * n;
    return vp_accept(&o->m_header, conditions);
}
