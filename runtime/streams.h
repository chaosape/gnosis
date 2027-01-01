#ifndef GNOSIS_STREAMS_H
#define GNOSIS_STREAMS_H
#include <stdint.h>

/* Generated from Runtime.StreamABI. Single-threaded Linux bootstrap.
   Process arguments start at one. Select the first argument of the
   new suffix with gnosis_select_inputs. It returns its size or -1.
   Buffer tokens are positive. Counts are signed to represent failure.
   Byte reads return 0..255 or -1. Scalar writes retry short writes
   and return 0 or -1. */
int32_t gnosis_main(int32_t count);
int64_t gnosis_buffer_new(int64_t capacity);
void gnosis_buffer_free(int64_t token);
int32_t gnosis_open_input_arg(int32_t index);
int64_t gnosis_stream_read(int32_t fd, int64_t token, int64_t count);
int64_t gnosis_stream_write(int32_t fd, int64_t token, int64_t offset, int64_t count);
int32_t gnosis_stream_close(int32_t fd);
void gnosis_report_error(int32_t index);
int64_t gnosis_buffer_byte(int64_t token, int64_t offset);
int64_t gnosis_arg_byte(int32_t index, int64_t offset);
int32_t gnosis_stream_put_byte(int32_t fd, int64_t byte);
int32_t gnosis_stream_put_int(int32_t fd, int64_t value);
int32_t gnosis_select_inputs(int32_t first);
#endif
