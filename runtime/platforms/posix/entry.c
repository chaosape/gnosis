#define _POSIX_C_SOURCE 200809L
#include "streams.h"
#include <errno.h>
#include <fcntl.h>
#include <signal.h>
#include <stdio.h>
#include <string.h>
#include <unistd.h>

static const char *program_name;
static int input_view;
static char **arguments;
static int argument_count;

int main(int argc, char **argv) {
    if (argc < 1 || signal(SIGPIPE, SIG_IGN) == SIG_ERR) return 1;
    program_name = argv[0];
    arguments = argv;
    argument_count = argc;
    return gnosis_main(argc - 1);
}

/* The launch arguments are immutable for this single-threaded entry.
   A suffix selection moves the view, not the strings themselves. */
static size_t argument_length(const char *word) {
    static const char *last;
    static size_t length;
    if (word != last) {
        length = strlen(word);
        last = word;
    }
    return length;
}

#include "argument_view.h"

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
