#include <signal.h>
#include <stdint.h>

/* The LLVM entry point owns the entire list and RNG lifecycle. */
extern int32_t random_sum(uint32_t count);

int main(int argc, char **argv) {
    if (argc != 2 || !argv[1][0]) return 2;
    uint32_t count = 0;
    for (const char *p = argv[1]; *p; ++p) {
        if (*p < '0' || *p > '9') return 2;
        uint32_t digit = (uint32_t)(*p - '0');
        if (count > (UINT32_MAX - digit) / 10) return 2;
        count = count * 10 + digit;
    }
    /* A closed pipe must reach the same error path as other failed writes. */
    if (signal(SIGPIPE, SIG_IGN) == SIG_ERR) return 1;
    return random_sum(count);
}
