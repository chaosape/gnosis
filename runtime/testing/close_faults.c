/* Test the outcome in which close consumes a descriptor and reports
   a delayed error. Link only into tests with --wrap=close. */
#include <errno.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>

int __real_close(int fd);

int __wrap_close(int fd) {
    static int injected;
    int result = __real_close(fd);
    if (result == 0 && fd > STDERR_FILENO && !injected) {
        const char *mode = getenv("GNOSIS_CLOSE_TEST");
        if (mode && strcmp(mode, "first") == 0) {
            injected = 1;
            errno = EIO;
            return -1;
        }
    }
    return result;
}
