/* ABI regression tests for the native buffer registry. */
#include "streams.h"
#include <assert.h>
#include <limits.h>
#include <unistd.h>

int main(void) {
    int pipes[2];
    assert(pipe(pipes) == 0);
    int64_t b = gnosis_buffer_new(4);
    int64_t c = gnosis_buffer_new(8);
    assert(b > 0 && c > 0 && b != c);
    assert(gnosis_buffer_byte(b, 0) == -1);
    assert(gnosis_buffer_new(-1) == -1);
    assert(gnosis_buffer_new(0) == -1);
    /* Unlink a middle node. Both neighbors must remain addressable. */
    int64_t head = gnosis_buffer_new(2);
    assert(head > c);
    gnosis_buffer_free(c);
    assert(gnosis_stream_read(pipes[0], c, 1) == -1);
    assert(write(pipes[1], "H", 1) == 1);
    assert(gnosis_stream_read(pipes[0], head, 1) == 1);
    assert(gnosis_buffer_byte(head, 0) == 'H');
    assert(gnosis_stream_write(pipes[1], b, 0, 1) == -1);
    assert(write(pipes[1], "abcdX", 5) == 5);
    assert(gnosis_stream_read(pipes[0], b, 5) == -1);
    assert(gnosis_stream_read(pipes[0], b, 4) == 4);
    assert(gnosis_buffer_byte(b, -1) == -1);
    assert(gnosis_buffer_byte(b, 0) == 'a');
    assert(gnosis_buffer_byte(b, 3) == 'd');
    assert(gnosis_buffer_byte(b, 4) == -1);
    assert(gnosis_stream_write(pipes[1], b, 3, 2) == -1);
    assert(gnosis_stream_write(pipes[1], b, INT64_MAX, 1) == -1);
    assert(gnosis_stream_write(pipes[1], b, 1, INT64_MAX) == -1);
    assert(gnosis_stream_write(pipes[1], b, 1, 2) == 2);
    assert(gnosis_stream_read(pipes[0], b, 1) == 1);
    /* A short read invalidates the preceding tail for stream output. */
    assert(gnosis_stream_write(pipes[1], b, 1, 1) == -1);
    assert(gnosis_stream_write(pipes[1], b, 0, 1) == 1);
    assert(gnosis_buffer_byte(b, 0) == 'X');
    assert(gnosis_buffer_byte(b, 1) == -1);
    gnosis_buffer_free(b);
    assert(gnosis_buffer_byte(b, 0) == -1);
    assert(gnosis_stream_write(pipes[1], b, 0, 1) == -1);
    assert(gnosis_stream_read(pipes[0], b, 1) == -1);
    int64_t fresh = gnosis_buffer_new(4);
    assert(fresh > head);
    assert(gnosis_stream_write(pipes[1], c, 0, 1) == -1);
    assert(gnosis_stream_write(pipes[1], fresh, 0, 1) == -1);
    char result[3];
    assert(read(pipes[0], result, sizeof(result)) == 3);
    assert(result[0] == 'b' && result[1] == 'c' && result[2] == 'X');
    assert(gnosis_buffer_byte(head, 0) == 'H');
    gnosis_buffer_free(head);
    gnosis_buffer_free(fresh);
    assert(gnosis_stream_put_byte(pipes[1], 256) == -1);
    assert(gnosis_stream_put_byte(pipes[1], 255) == 0);
    assert(gnosis_stream_put_int(pipes[1], INT64_MIN) == 0);
    unsigned char output[21];
    assert(read(pipes[0], output, sizeof(output)) == 21);
    assert(output[0] == 255);
    for (int i = 0; i < 20; ++i) assert(output[i + 1] == "-9223372036854775808"[i]);
    assert(close(pipes[0]) == 0);
    assert(close(pipes[1]) == 0);
    return 0;
}
