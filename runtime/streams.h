#ifndef GNOSIS_STREAMS_H
#define GNOSIS_STREAMS_H

#include <stdint.h>

/* Single-threaded Linux bootstrap ABI. Process arguments start at one.
   Positive buffer tokens denote live allocations. Counts are signed so a
   negative result can represent failure. */
int32_t gnosis_main(int32_t count);
int32_t gnosis_open_input_arg(int32_t index);
void gnosis_report_error(int32_t index);
int64_t gnosis_buffer_new(int64_t capacity);
void gnosis_buffer_free(int64_t token);
int64_t gnosis_stream_read(int32_t fd, int64_t token, int64_t count);
int64_t gnosis_stream_write(int32_t fd, int64_t token, int64_t offset, int64_t count);
int32_t gnosis_stream_close(int32_t fd);

#endif
