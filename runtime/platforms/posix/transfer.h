/* Generated from Runtime.Transfer for the Linux stream service. */
static ssize_t transfer_read(int fd, void *bytes, size_t length) {
    ssize_t n;
    do {
        n = read(fd, bytes, length);
    } while (n < 0 && errno == EINTR);
    return n;
}

static ssize_t transfer_write(int fd, const void *bytes, size_t length) {
    ssize_t n;
    do {
        n = write(fd, bytes, length);
    } while (n < 0 && errno == EINTR);
    return n;
}
