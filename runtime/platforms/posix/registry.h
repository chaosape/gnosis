/* Generated from Runtime.Registry for the Linux buffer service. */
_Static_assert(CHAR_BIT == 8 && sizeof(void *) == 8, "expected 64-bit Linux ABI");
_Static_assert(SIZE_MAX == UINT64_MAX && SSIZE_MAX == INT64_MAX, "wrong transfer widths");
_Static_assert(_Alignof(struct buffer) == 8 && offsetof(struct buffer, next) == 0 &&
               offsetof(struct buffer, id) == 8, "wrong buffer link layout");
_Static_assert(sizeof(struct buffer) == 56 && offsetof(struct buffer, data) == 56,
               "wrong buffer header layout");

static int can_allocate_buffer(uint64_t next, int64_t capacity) {
    return capacity > 0 &&
           (uint64_t)capacity <= SIZE_MAX - sizeof(struct buffer) &&
           next <= INT64_MAX;
}

void gnosis_buffer_free(int64_t token) {
    struct buffer **link = &buffers;
    while ((*link && (*link)->id != token)) link = &(*link)->next;
    if (!*link) abort();
    struct buffer *b = *link;
    *link = b->next;
    free(b);
}
