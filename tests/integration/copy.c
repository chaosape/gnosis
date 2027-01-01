/* Execute the linked object with controlled transfers, including repeated
   full then short reads. Compare every accepted byte with the input. */
#include "streams.h"
#include <assert.h>
#include <stdint.h>

static uint8_t data[2], input[4];
static int next, live, refusals, consumed, valid, sent, fault, partial;

int64_t gnosis_buffer_new(int64_t capacity) {
    assert(capacity == 2 && !live);
    if (refusals) {
        --refusals;
        return -1;
    }
    return live = 1;
}

void gnosis_buffer_free(int64_t id) {
    assert(id == 1 && live);
    live = 0;
}

int64_t gnosis_stream_read(int32_t fd, int64_t id, int64_t size) {
    assert(fd == 0 && id == 1 && live && size == 2 && sent == consumed);
    if (next == 3) {
        valid = 0;
        return fault == 1 ? -1 : 0;
    }
    valid = next++ == 0 ? 2 : 1;
    for (int i = 0; i < valid; ++i) data[i] = input[consumed++];
    return valid;
}

int64_t gnosis_buffer_byte(int64_t id, int64_t offset) {
    assert(id == 1 && live && offset == 0 && valid == 1);
    return data[offset];
}

int32_t gnosis_stream_put_byte(int32_t fd, int64_t b) {
    assert(fd == 1 && live && sent < consumed && b == input[sent]);
    if (fault == 2 && sent == 3) return -1;
    ++sent;
    return 0;
}

int64_t gnosis_stream_write(int32_t fd, int64_t id, int64_t offset, int64_t size) {
    assert(fd == 1 && id == 1 && live && valid == 2);
    assert(offset == sent && offset >= 0 && size > 0 && offset + size == valid);
    if (fault == 3) return -1;
    if (fault == 4) return 0;
    if (fault == 5 && offset > 0) return -1;
    if (fault == 6 && offset > 0) return 0;
    int n = partial ? 1 : (int)size;
    for (int i = 0; i < n; ++i) {
        assert(data[offset + i] == input[sent]);
        ++sent;
    }
    return n;
}

int main(void) {
    for (int b = 0; b < 256; ++b) {
        input[0] = 255;
        input[1] = 0;
        input[2] = b;
        input[3] = 255 - b;
        for (partial = 0; partial <= 1; ++partial) {
            for (fault = 0; fault < 7; ++fault) {
                next = live = consumed = sent = valid = 0;
                refusals = b % 3;
                int failed = fault && (partial || fault < 5);
                assert(gnosis_main(1) == failed);
                assert(!refusals && !live && sent <= consumed);
                if (!failed) assert(consumed == 4 && sent == 4);
            }
        }
    }
    return 0;
}
