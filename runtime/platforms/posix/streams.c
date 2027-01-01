#define _POSIX_C_SOURCE 200809L
#include "streams.h"
#include <errno.h>
#include <limits.h>
#include <stddef.h>
#include <stdio.h>
#include <inttypes.h>
#include <stdlib.h>
#include <unistd.h>
#include <sys/stat.h>

/* Use tokens instead of exposing an unchecked pointer to the caller.
   Each read issues a view of exactly the bytes received. */
struct buffer {
    struct buffer *next;
    int64_t id;
    size_t capacity;
    size_t valid;
    /* The identity belongs to the initialized window, even after
       the input descriptor has been closed or reused. */
    dev_t device;
    ino_t inode;
    uint64_t regular;
    unsigned char data[];
};

#include "registry.h"
#include "window.h"
#include "transfer.h"

static struct buffer *buffers;
static uint64_t next_id = 1;

static struct buffer *lookup(int64_t token) {
    for (struct buffer *b = buffers; b; b = b->next)
        if (b->id == token) return b;
    return NULL;
}

int64_t gnosis_buffer_new(int64_t capacity) {
    if (!can_allocate_buffer(next_id, capacity)) {
        errno = EINVAL;
        return -1;
    }
    struct buffer *b = malloc(sizeof(*b) + (size_t)capacity);
    if (!b) return -1;
    b->id = (int64_t)next_id++;
    b->capacity = (size_t)capacity;
    b->valid = 0;
    b->regular = 0;
    b->next = buffers;
    buffers = b;
    return b->id;
}

void gnosis_buffer_free(int64_t token) {
    struct buffer **link = &buffers;
    while (*link && (*link)->id != token) link = &(*link)->next;
    if (!*link) abort();
    struct buffer *b = *link;
    *link = b->next;
    free(b);
}

static int identify(int fd, struct stat *info) {
    int result;
    do {
        result = fstat(fd, info);
    } while (result < 0 && errno == EINTR);
    return result;
}

int64_t gnosis_stream_read(int32_t fd, int64_t token, int64_t count) {
    struct buffer *b = lookup(token);
    if (!can_read_buffer(b, count)) {
        errno = EINVAL;
        return -1;
    }
    struct stat source;
    b->valid = 0;
    if (identify(fd, &source) < 0) return -1;
    b->regular = S_ISREG(source.st_mode);
    b->device = source.st_dev;
    b->inode = source.st_ino;
    ssize_t n = transfer_read(fd, b->data, (size_t)count);
    b->valid = n > 0 ? (size_t)n : 0;
    return n;
}

int64_t gnosis_stream_write(int32_t fd, int64_t token, int64_t offset, int64_t count) {
    struct buffer *b = lookup(token);
    if (!can_write_buffer(b, offset, count)) {
        errno = EINVAL;
        return -1;
    }
    /* Fail before writing any part of a window back into its source.
       Descriptor numbers alone miss duplicated descriptors and hard links. */
    if (b->regular) {
        struct stat target;
        if (identify(fd, &target) < 0) return -1;
        if (S_ISREG(target.st_mode) && b->device == target.st_dev &&
            b->inode == target.st_ino) {
            errno = EINVAL;
            return -1;
        }
    }
    ssize_t n = transfer_write(fd, b->data + offset, (size_t)count);
    if (n == 0) errno = EIO;
    return n;
}

int32_t gnosis_stream_close(int32_t fd) {
    if (fd <= STDERR_FILENO) {
        errno = EBADF;
        return -1;
    }
    return close(fd);
}

int64_t gnosis_buffer_byte(int64_t token, int64_t offset) {
    struct buffer *b = lookup(token);
    if (!can_load_byte(b, offset)) {
        errno = EINVAL;
        return -1;
    }
    return b->data[offset];
}

static int32_t put_all(int32_t fd, const void *data, size_t remaining) {
    const unsigned char *p = data;
    while (remaining) {
        ssize_t n = transfer_write(fd, p, remaining);
        if (n == 0) errno = EIO;
        if (n <= 0) return -1;
        p += n;
        remaining -= (size_t)n;
    }
    return 0;
}

int32_t gnosis_stream_put_byte(int32_t fd, int64_t byte) {
    if (byte < 0 || byte > UINT8_MAX) {
        errno = EINVAL;
        return -1;
    }
    unsigned char c = (unsigned char)byte;
    /* The caller can finish a partially failed row before reporting.
       Do not let a later successful write replace the last failure. */
    int saved = errno;
    int32_t status = put_all(fd, &c, 1);
    if (status == 0) errno = saved;
    return status;
}

int32_t gnosis_stream_put_int(int32_t fd, int64_t value) {
    int saved = errno;
    char text[32];
    int n = snprintf(text, sizeof(text), "%" PRId64, value);
    if (n < 0 || (size_t)n >= sizeof(text)) {
        errno = EIO;
        return -1;
    }
    int32_t status = put_all(fd, text, (size_t)n);
    if (status == 0) errno = saved;
    return status;
}
