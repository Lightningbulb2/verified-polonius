/* Included before lean.h in the checked build: a failed assertion ends the program. */
__attribute__((noreturn)) void vpraw_failed(const char *file, int line, const char *condition);
#define assert(expr) { if (__builtin_expect(!(expr), 0)) vpraw_failed(__FILE__, __LINE__, #expr); }
