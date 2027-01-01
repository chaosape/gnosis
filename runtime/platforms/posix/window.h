/* Generated from Runtime.Window. Included once by streams.c. */
static int can_read_buffer(const struct buffer *b, int64_t count) {
    return b && count > 0 &&
           (uint64_t)count <= b->capacity &&
           count <= SSIZE_MAX;
}

static int can_load_byte(const struct buffer *b, int64_t offset) {
    return b && offset >= 0 &&
           (uint64_t)offset < b->valid;
}

static int can_write_buffer(const struct buffer *b, int64_t offset, int64_t count) {
    return b && offset >= 0 &&
           (uint64_t)offset <= b->valid &&
           count > 0 &&
           (uint64_t)count <= b->valid - (size_t)offset &&
           count <= SSIZE_MAX;
}
