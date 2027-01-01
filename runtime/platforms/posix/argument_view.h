/* Generated from Runtime.Arguments. Included once by entry.c. */
int32_t gnosis_select_inputs(int32_t index) {
    if (input_view) { errno = EINVAL; return -1; }
    if (index < 1) { errno = EINVAL; return -1; }
    if (argument_count < index) { errno = EINVAL; return -1; }
    arguments += (index - 1);
    argument_count = (argument_count - (index - 1));
    input_view = 1;
    return (argument_count - 1);
}

int64_t gnosis_arg_byte(int32_t index, int64_t offset) {
    if (index < 1) { return -1; }
    if (index >= argument_count) { return -1; }
    if (offset < 0) { return -1; }
    if ((uint64_t)offset >= argument_length(arguments[index])) { return -1; }
    return (unsigned char)arguments[index][offset];
}
