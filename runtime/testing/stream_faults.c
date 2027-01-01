/* Link only into tests with --wrap=write. The program and the buffer
   checks run unchanged. Each call to write can accept at most two bytes. */
#include <errno.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>

ssize_t __real_write(int fd, const void *bytes, size_t length);

ssize_t __wrap_write(int fd, const void *bytes, size_t length) {
    static int accepted;
    static int before_fault = 2;
    if (fd == STDOUT_FILENO) {
        const char *mode = getenv("GNOSIS_WRITE_TEST");
        /* Fail exactly the third attempt, then allow writes again. */
        if (mode && strcmp(mode, "third") == 0 && before_fault >= 0 && before_fault-- == 0) {
            errno = EIO;
            return -1;
        }
        if (mode && strcmp(mode, "zero") == 0) return 0;
        if (mode && strcmp(mode, "error") == 0 && accepted) {
            errno = EIO;
            return -1;
        }
        if (length > 2) length = 2;
        ssize_t result = __real_write(fd, bytes, length);
        if (result > 0) accepted = 1;
        if (mode && strcmp(mode, "third") == 0 && result > 0) errno = EINTR;
        return result;
    }
    return __real_write(fd, bytes, length);
}
