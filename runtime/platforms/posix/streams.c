#define _POSIX_C_SOURCE 200809L
#include "streams.h"
#include <errno.h>
#include <limits.h>
#include <stdlib.h>
#include <unistd.h>

/* Use tokens instead of exposing an unchecked pointer to the caller.
   Each read issues a view of exactly the bytes received. */
struct buffer {
    struct buffer *next;
    int64_t id;
    size_t capacity;
    size_t valid;
    unsigned char data[];
};

static struct buffer *buffers;
static uint64_t next_id = 1;

static struct buffer *lookup(int64_t token) {
    for (struct buffer *b = buffers; b; b = b->next)
        if (b->id == token) return b;
    return NULL;
}

int64_t gnosis_buffer_new(int64_t capacity) {
    if (capacity <= 0 || (uint64_t)capacity > SIZE_MAX - sizeof(struct buffer) ||
        next_id > INT64_MAX) {
        errno = EINVAL;
        return -1;
    }
    struct buffer *b = malloc(sizeof(*b) + (size_t)capacity);
    if (!b) return -1;
    b->id = (int64_t)next_id++;
    b->capacity = (size_t)capacity;
    b->valid = 0;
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

int64_t gnosis_stream_read(int32_t fd, int64_t token, int64_t count) {
    struct buffer *b = lookup(token);
    if (!b || count <= 0 || (uint64_t)count > b->capacity || count > SSIZE_MAX) {
        errno = EINVAL;
        return -1;
    }
    ssize_t n;
    do {
        n = read(fd, b->data, (size_t)count);
    } while (n < 0 && errno == EINTR);
    b->valid = n > 0 ? (size_t)n : 0;
    return n;
}

int64_t gnosis_stream_write(int32_t fd, int64_t token, int64_t offset, int64_t count) {
    struct buffer *b = lookup(token);
    if (!b || offset < 0 || (uint64_t)offset > b->valid || count <= 0 ||
        (uint64_t)count > b->valid - (size_t)offset || count > SSIZE_MAX) {
        errno = EINVAL;
        return -1;
    }
    ssize_t n;
    do {
        n = write(fd, b->data + offset, (size_t)count);
    } while (n < 0 && errno == EINTR);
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
