/* Vary each allocation and both output replies independently.
   Observe the caller's private handle at every service boundary. */
#include "streams.h"
#include <assert.h>
#include <stdint.h>

int32_t gnosis_main(int32_t argc);

static unsigned delays[3], issued, live, outputs, failed;

int64_t gnosis_buffer_new(int64_t size) {
    const int64_t sizes[] = {8, 12, 16};
    assert(issued < 3 && size == sizes[issued] && !outputs);
    if (delays[issued]) {
        --delays[issued];
        return -1;
    }
    live |= 1u << ++issued;
    return issued;
}

int32_t gnosis_stream_put_byte(int32_t fd, int64_t byte) {
    assert(fd == 1 && issued == 3 && outputs < 2);
    if (!outputs) assert(live == 14 && byte == 65);
    else assert(live == ((failed & 1) ? 14u : 10u) && byte == 10);
    return (failed & (1u << outputs++)) ? -1 : 0;
}

void gnosis_buffer_free(int64_t id) {
    assert(id > 0 && id <= 3 && (live & (1u << id)));
    if (id == 3) assert(outputs == 2 && live == 8);
    if (id == 2) assert(outputs == ((failed & 1) ? 2u : 1u));
    if (id == 1) assert(outputs == 2 && (live & 8));
    live &= ~(1u << id);
}

int main(void) {
    const unsigned retry[] = {0, 1, 41, 511};
    for (unsigned k = 0; k < 256; ++k) {
        issued = live = outputs = 0;
        failed = k & 3;
        for (unsigned i = 0; i < 3; ++i) delays[i] = retry[(k >> (2*i+2)) & 3];
        assert(gnosis_main((int32_t)k) == (int32_t)((failed & 1) + (failed >> 1)));
        assert(!live && outputs == 2 && issued == 3);
    }
    return 0;
}
