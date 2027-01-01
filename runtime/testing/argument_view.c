/* Test the actual launcher, including an empty suffix and raw high bytes. */
#define _POSIX_C_SOURCE 200809L
#include "streams.h"
#include <assert.h>
#include <errno.h>
#include <fcntl.h>
#include <unistd.h>

static void reject(int32_t i) {
    errno = 0;
    assert(gnosis_select_inputs(i) == -1);
    assert(errno == EINVAL);
}

int32_t gnosis_main(int32_t count) {
    assert(count == 0 || count == 3);
    reject(INT32_MIN);
    reject(0);
    reject(count + 2);
    reject(INT32_MAX);
    assert(gnosis_arg_byte(INT32_MIN, 0) == -1);
    assert(gnosis_arg_byte(INT32_MAX, 0) == -1);
    assert(gnosis_arg_byte(1, 0) == -1);
    if (!count) {
        assert(gnosis_select_inputs(1) == 0);
        reject(1);
        return 0;
    }

    assert(gnosis_arg_byte(2, 0) == '-');
    assert(gnosis_arg_byte(3, 0) == 255);
    assert(gnosis_arg_byte(3, 1) == 'x');
    assert(gnosis_arg_byte(3, 2) == -1);
    assert(gnosis_select_inputs(2) == 2);
    reject(2);
    assert(gnosis_arg_byte(1, 0) == '-');
    assert(gnosis_arg_byte(2, 0) == 255);
    assert(gnosis_arg_byte(2, INT64_MIN) == -1);
    assert(gnosis_arg_byte(2, INT64_MAX) == -1);
    assert(gnosis_arg_byte(3, 0) == -1);
    int fd = gnosis_open_input_arg(1);
    assert(fd > STDERR_FILENO);
    assert(fcntl(fd, F_GETFD) == FD_CLOEXEC);
    assert(gnosis_stream_close(fd) == 0);
    assert(fcntl(STDIN_FILENO, F_GETFD) != -1);
    return 0;
}
