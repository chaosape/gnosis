#define _POSIX_C_SOURCE 200809L
#include "gnosis.h"
#include <errno.h>
#include <fcntl.h>
#include <stdlib.h>
#include <unistd.h>

_Static_assert(sizeof(void *) == 8 && sizeof(size_t) == 8, "64-bit ABI required");

void *gnosis_alloc(uint64_t bytes) { return malloc(bytes); }
void gnosis_release(void *cell) { free(cell); }

int32_t gnosis_rng_open(void) {
    int fd;
    do {
        fd = open("/dev/urandom", O_RDONLY | O_CLOEXEC);
    } while (fd < 0 && errno == EINTR);
    return fd;
}

int32_t gnosis_rng_draw(int32_t handle, int32_t *out) {
    unsigned char *dst = (unsigned char *)out;
    size_t left = sizeof(*out);
    while (left) {
        ssize_t n = read(handle, dst, left);
        if (n < 0 && errno == EINTR) continue;
        if (n <= 0) return -1;
        dst += n;
        left -= (size_t)n;
    }
    return 0;
}

int32_t gnosis_rng_close(int32_t handle) {
    return close(handle);
}

int64_t gnosis_stdout_write(const char *buf, uint64_t len) {
    ssize_t n;
    do {
        n = write(STDOUT_FILENO, buf, len);
    } while (n < 0 && errno == EINTR);
    return n;
}
