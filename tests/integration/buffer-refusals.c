/* Run the exact compiled entry with a first refusal. Check each call
   and that cleanup happened before the caller observed a return. */
#include <assert.h>
#include <stdint.h>

int32_t gnosis_main(int32_t argc);

static int refuse_second;
static int calls;

int64_t gnosis_buffer_new(int64_t n) {
    switch (calls++) {
    case 0: assert(n == 8); return -1;
    case 1: assert(n == 8); return 1;
    case 2: assert(n == 4); return refuse_second ? -1 : 2;
    default: assert(0); return -1;
    }
}

void gnosis_buffer_free(int64_t id) {
    if (calls == 3 && !refuse_second) {
        assert(id == 2);
    } else {
        assert(calls == (refuse_second ? 3 : 4));
        assert(id == 1);
    }
    ++calls;
}

int main(void) {
    assert(gnosis_main(0) == 0);
    assert(calls == 5);
    calls = 0;
    refuse_second = 1;
    assert(gnosis_main(17) == 1);
    assert(calls == 4);
    return 0;
}
