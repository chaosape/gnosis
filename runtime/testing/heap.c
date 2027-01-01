#include "heap.h"

#include <assert.h>
#include <string.h>

static void success(void) {
    gnosis_heap_enter(16);
    int64_t a = gnosis_heap_malloc(9);
    assert(a == INT64_C(4294967296));
    int64_t p = gnosis_heap_offset(a, 1);
    gnosis_heap_store64(p, INT64_MIN);
    assert(gnosis_heap_load32(gnosis_heap_offset(p, 4)) == INT32_MIN);
    int64_t bytes = gnosis_heap_readBytes(p, 8);
    gnosis_heap_store32(p, -1);
    assert(gnosis_heap_load64(p) == INT64_MIN + UINT32_MAX);
    for (int i = 0; i < 15; ++i) {
        int64_t z = gnosis_heap_malloc(0);
        gnosis_heap_writeBytes(z, gnosis_heap_readBytes(z, 0));
        gnosis_heap_free(z);
    }
    /* Force table growth on realloc. The old low bytes and the
       snapshot must remain distinct. */
    int64_t b = gnosis_heap_realloc(a, 16);
    assert(b != a && gnosis_heap_load32(gnosis_heap_offset(b, 1)) == -1);
    gnosis_heap_writeBytes(b, bytes);
    assert(gnosis_heap_load64(b) == INT64_MIN);
    gnosis_heap_free(b);
    assert(gnosis_heap_leave(-1) == -1);
}

int main(int argc, char **argv) {
    if (argc == 1) {
        success();
        success();
        return 0;
    }
    const char *op = argv[1];
    gnosis_heap_enter(16);
    int64_t p = gnosis_heap_malloc(8);
    if (!strcmp(op, "uninitialized")) gnosis_heap_load64(p);
    else if (!strcmp(op, "overflow")) gnosis_heap_calloc(INT64_MAX, INT64_MAX);
    else if (!strcmp(op, "limit")) gnosis_heap_malloc(17);
    else if (!strcmp(op, "offset")) gnosis_heap_offset(gnosis_heap_offset(p, UINT32_MAX), 1);
    else if (!strcmp(op, "bounds")) gnosis_heap_store64(gnosis_heap_offset(p, 1), 0);
    else if (!strcmp(op, "base")) gnosis_heap_free(gnosis_heap_offset(p, 1));
    else if (!strcmp(op, "partial")) gnosis_heap_writeBytes(p, gnosis_heap_literal(1));
    else if (!strcmp(op, "leak")) gnosis_heap_leave(0);
    else if (!strcmp(op, "stale")) {
        gnosis_heap_realloc(p, 16);
        gnosis_heap_store32(p, 0);
    } else if (!strcmp(op, "grow")) {
        gnosis_heap_store64(p, 0);
        gnosis_heap_load64(gnosis_heap_offset(gnosis_heap_realloc(p, 16), 1));
    } else if (!strcmp(op, "double")) {
        gnosis_heap_free(p);
        gnosis_heap_free(p);
    }
    return 1;
}
