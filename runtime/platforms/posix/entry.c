#define _POSIX_C_SOURCE 200809L
#include "streams.h"
#include <errno.h>
#include <fcntl.h>
#include <signal.h>
#include <stdio.h>
#include <string.h>
#include <unistd.h>

/* Only stream programs declaring this optional ABI select an input
   suffix. Other programs (including inline CLI users) see raw argv. */
extern int32_t gnosis_inputs(int32_t count) __attribute__((weak));

static const char *program_name;
static int input_view;
static char **arguments;
static int argument_count;

int main(int argc, char **argv) {
    if (argc < 1 || signal(SIGPIPE, SIG_IGN) == SIG_ERR) return 1;
    program_name = argv[0];
    arguments = argv;
    argument_count = argc;
    if (gnosis_inputs) {
        int32_t first = gnosis_inputs(argc - 1);
        if (first == -1) return 0; /* Help was printed by the selector. */
        if (first < 1 || first > argc) return 1;
        arguments += first - 1;
        argument_count -= first - 1;
        input_view = 1;
    }
    return gnosis_main(argument_count - 1);
}

int32_t gnosis_open_input_arg(int32_t index) {
    if (index <= 0 || index >= argument_count) {
        errno = EINVAL;
        return -1;
    }
    int fd;
    if (input_view && strcmp(arguments[index], "-") == 0) {
        /* The stream entry owns and closes this handle. Keep stdin open. */
        do {
            fd = fcntl(STDIN_FILENO, F_DUPFD_CLOEXEC, STDERR_FILENO + 1);
        } while (fd < 0 && errno == EINTR);
        return fd;
    }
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
        fprintf(stderr, "%s: %s: %s\n", program_name, arguments[index], message);
    else
        fprintf(stderr, "%s: %s\n", program_name, message);
}

int64_t gnosis_arg_byte(int32_t index, int64_t offset) {
    if (index < 1 || index >= argument_count || offset < 0 ||
        (uint64_t)offset >= strlen(arguments[index])) return -1;
    return (unsigned char)arguments[index][offset];
}
