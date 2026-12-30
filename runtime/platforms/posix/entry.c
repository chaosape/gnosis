#define _POSIX_C_SOURCE 200809L
#include "streams.h"
#include <errno.h>
#include <fcntl.h>
#include <signal.h>
#include <stdio.h>
#include <string.h>
#include <unistd.h>

static char **arguments;
static int argument_count;

int main(int argc, char **argv) {
    if (argc < 1 || signal(SIGPIPE, SIG_IGN) == SIG_ERR) return 1;
    arguments = argv;
    argument_count = argc;
    return gnosis_main(argc - 1);
}

int32_t gnosis_open_input_arg(int32_t index) {
    if (index <= 0 || index >= argument_count) {
        errno = EINVAL;
        return -1;
    }
    int fd;
    do {
        fd = open(arguments[index], O_RDONLY | O_CLOEXEC);
    } while (fd < 0 && errno == EINTR);
    /* A closed standard descriptor must stay closed. */
    if (fd >= 0 && fd <= STDERR_FILENO) {
        int moved = fcntl(fd, F_DUPFD_CLOEXEC, STDERR_FILENO + 1);
        int saved = errno;
        close(fd);
        errno = saved;
        return moved;
    }
    return fd;
}

void gnosis_report_error(int32_t index) {
    int saved = errno;
    const char *message = strerror(saved ? saved : EIO);
    if (index > 0 && index < argument_count)
        fprintf(stderr, "%s: %s: %s\n", arguments[0], arguments[index], message);
    else
        fprintf(stderr, "%s: %s\n", arguments[0], message);
}

int64_t gnosis_arg_byte(int32_t index, int64_t offset) {
    if (index < 1 || index >= argument_count || offset < 0 ||
        (uint64_t)offset >= strlen(arguments[index])) return -1;
    return (unsigned char)arguments[index][offset];
}
