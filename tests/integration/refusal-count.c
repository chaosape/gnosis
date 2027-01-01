/* Observe the full i32 return word before the shell truncates it. */
#include <assert.h>
#include <stdint.h>

int32_t gnosis_main(int32_t argc);

static int32_t remaining, live, releases;

int64_t gnosis_buffer_new(int64_t size) {
    assert(size == 8 && !live && !releases);
    if (remaining) {
        --remaining;
        return -1;
    }
    live = 1;
    return 1;
}

void gnosis_buffer_free(int64_t id) {
    assert(id == 1 && live);
    live = 0;
    ++releases;
}

int main(void) {
    const int32_t budgets[] = {0, 1, 2, 17, 257, 65537};
    for (unsigned i = 0; i < sizeof budgets / sizeof *budgets; ++i) {
        remaining = budgets[i];
        releases = 0;
        assert(gnosis_main(i) == budgets[i]);
        assert(!remaining && !live && releases == 1);
    }
    return 0;
}
