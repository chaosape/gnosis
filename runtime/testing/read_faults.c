/* Link only into tests with --wrap=read. Split stdin reads and
   optionally fail after the first successful prefix. */
#include <errno.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>

ssize_t __real_read(int fd, void *bytes, size_t length);

ssize_t __wrap_read(int fd, void *bytes, size_t length) {
    static int interrupted;
    static int received;
    const char *mode = getenv("GNOSIS_READ_TEST");
    if (fd == STDIN_FILENO && mode) {
        if (!interrupted) {
            interrupted = 1;
            errno = EINTR;
            return -1;
        }
        if (received && strcmp(mode, "error") == 0) {
            errno = EIO;
            return -1;
        }
        if (length > 2) length = 2;
        ssize_t n = __real_read(fd, bytes, length);
        if (n > 0) received = 1;
        return n;
    }
    return __real_read(fd, bytes, length);
}
