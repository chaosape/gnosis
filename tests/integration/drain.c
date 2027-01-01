/* Repeated full and short reads overwrite the same allocation. */
#include "streams.h"
#include <assert.h>
#include <stdint.h>

int32_t gnosis_main(int32_t argc);
static int live, closed, fail, delay, next;
static unsigned mask;

int64_t gnosis_buffer_new(int64_t n) {
    assert(n == 2 && !live && !closed);
    if (delay) {
        --delay;
        return -1;
    }
    return live = 1;
}

int64_t gnosis_stream_read(int32_t fd, int64_t token, int64_t n) {
    assert(fd == 0 && token == 1 && n == 2 && live && next <= 8);
    if (next == 8) {
        ++next;
        return fail ? -1 : 0;
    }
    return 1 + ((mask >> next++) & 1);
}

void gnosis_buffer_free(int64_t id) {
    assert(id == 1 && live && next == 9);
    live = 0;
    closed = 1;
}

int main(void) {
    for (mask = 0; mask < 256; ++mask) {
        for (fail = 0; fail <= 1; ++fail) {
            next = live = closed = 0;
            delay = mask % 7;
            assert(gnosis_main(1) == fail);
            assert(closed && !live && !delay);
        }
    }
    return 0;
}
