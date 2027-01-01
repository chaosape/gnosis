/* Standalone host for the unary i64 heap ABI. Keep the return value
   separate from the program's stdout stream. */
#include "heap.h"

#include <errno.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>

int main(int argc, char **argv) {
    if (argc != 2) {
        fprintf(stderr, "usage: %s INTEGER\n", argv[0]);
        return 2;
    }
    char *end;
    errno = 0;
    intmax_t x = strtoimax(argv[1], &end, 10);
    if (errno || end == argv[1] || *end || x < INT64_MIN || x > INT64_MAX) {
        fputs("expected a signed 64-bit integer\n", stderr);
        return 2;
    }
    int64_t result = gnosis_heap_main(x);
    fprintf(stderr, "%" PRId64 "\n", result);
    return 0;
}
