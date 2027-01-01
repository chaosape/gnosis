/* Inject repeated interruptions, stale errno on success and a real error. */
#include "streams.h"
#include <assert.h>
#include <errno.h>
#include <unistd.h>

static unsigned reads, writes;
static int pipes[2];
static unsigned char *start;

ssize_t __wrap_read(int fd, void *data, size_t length) {
    assert(fd == pipes[0] && length == 4);
    if (!reads) start = data;
    assert(start == data);
    ++reads;
    errno = EINTR;
    if (reads < 3) return -1;
    if (reads == 3) {
        start[0] = 0xaa;
        start[1] = 0xbb;
        return 2;
    }
    assert(reads == 4);
    errno = EIO;
    return -1;
}

ssize_t __wrap_write(int fd, const void *data, size_t length) {
    assert(fd == pipes[1] && data == start + 1 && length == 1);
    assert(*(const unsigned char *)data == 0xbb);
    ++writes;
    errno = EINTR;
    if (writes < 3) return -1;
    if (writes == 3) return 1;
    assert(writes == 4);
    errno = EIO;
    return -1;
}

int main(void) {
    assert(pipe(pipes) == 0);
    int64_t b = gnosis_buffer_new(4);
    assert(b > 0);
    assert(gnosis_stream_read(pipes[0], b, 4) == 2 && reads == 3);
    assert(gnosis_buffer_byte(b, 0) == 0xaa);
    assert(gnosis_buffer_byte(b, 1) == 0xbb);
    assert(gnosis_buffer_byte(b, 2) == -1);
    assert(gnosis_stream_write(pipes[1], b, 1, 1) == 1 && writes == 3);
    assert(gnosis_stream_write(pipes[1], b, 1, 1) == -1 && writes == 4);
    assert(errno == EIO);
    assert(gnosis_stream_read(pipes[0], b, 4) == -1 && reads == 4);
    assert(errno == EIO);
    assert(gnosis_buffer_byte(b, 0) == -1);
    gnosis_buffer_free(b);
    close(pipes[0]);
    close(pipes[1]);
    return 0;
}
