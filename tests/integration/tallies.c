/* Vary allocation and output failures independently. Check ownership
   on every callback and observe the i32 result before shell truncation. */
#include <assert.h>
#include <stdint.h>
#include "streams.h"

int32_t gnosis_main(int32_t argc);

static int32_t deny, fail, live, sent, released;

int64_t gnosis_buffer_new(int64_t size) {
    assert(size == 8 && !live && !released);
    if (deny) {
        --deny;
        return -1;
    }
    live = 1;
    return 1;
}

int32_t gnosis_stream_put_byte(int32_t fd, int64_t byte) {
    assert(fd == 1 && byte == 10 && live && !sent);
    if (fail) {
        --fail;
        return -1;
    }
    sent = 1;
    return 0;
}

void gnosis_buffer_free(int64_t id) {
    assert(id == 1 && live && sent);
    live = 0;
    released = 1;
}

int main(void) {
    const int32_t budgets[] = {0, 1, 2, 257, 65537};
    for (unsigned i = 0; i < sizeof budgets / sizeof budgets[0]; ++i) {
        for (unsigned j = 0; j < sizeof budgets / sizeof budgets[0]; ++j) {
            deny = budgets[i];
            fail = budgets[j];
            released = sent = 0;
            assert(gnosis_main(0) == budgets[j]);
            assert(!deny && !fail && !live && released && sent);
        }
    }
    return 0;
}
