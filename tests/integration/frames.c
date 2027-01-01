/* Inject failures into each allocation and both call sites. Observe
   the release order and live identities at each service boundary. */
#include "streams.h"
#include <assert.h>
#include <stdint.h>

int32_t gnosis_main(int32_t argc);

static unsigned denied[4], failed, issued, mask, releases;
static int alternate, selected, sent;

int64_t gnosis_buffer_new(int64_t size) {
    const int64_t sizes[] = {0, 8, 12, 16};
    assert(!selected && issued < 3 && size == sizes[issued + 1]);
    if (denied[issued + 1]) {
        --denied[issued + 1];
        return -1;
    }
    mask |= 1u << ++issued;
    return issued;
}

int32_t gnosis_stream_put_byte(int32_t fd, int64_t byte) {
    assert(fd == 1 && !sent && issued == 3);
    if (!selected) {
        assert(mask == 14 && byte == 65);
        selected = 1;
        return alternate ? -1 : 0;
    }
    assert(mask == (alternate ? 10u : 6u) && byte == 10);
    if (failed) {
        --failed;
        return -1;
    }
    sent = 1;
    return 0;
}

void gnosis_buffer_free(int64_t id) {
    assert(selected && id >= 1 && id <= 3 && (mask & (1u << id)));
    if (!releases) assert(!sent && id == (alternate ? 2 : 3));
    else if (releases == 1) assert(sent && id == (alternate ? 3 : 1));
    else assert(sent && id == (alternate ? 1 : 2));
    mask &= ~(1u << id);
    ++releases;
}

int main(void) {
    const unsigned delays[] = {0, 1, 17, 257};
    for (unsigned k = 0; k < 512; ++k) {
        issued = releases = mask = 0;
        selected = sent = 0;
        alternate = k & 1;
        for (unsigned i = 1; i <= 3; ++i) denied[i] = delays[(k >> (2*i-1)) & 3];
        failed = delays[(k >> 7) & 3];
        assert(gnosis_main((int32_t)k) == 0);
        assert(!mask && sent && !failed && releases == 3);
    }
    return 0;
}
