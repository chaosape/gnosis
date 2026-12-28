#ifndef GNOSIS_H
#define GNOSIS_H

#include <stdint.h>

/* Synchronous ABI for the first LLVM example on 64-bit Linux. */
void *gnosis_alloc(uint64_t bytes);
void gnosis_release(void *cell);

/* Open returns a nonnegative handle or -1. Draw and close return 0 on
   success. The caller may use *out only after a successful draw. */
int32_t gnosis_rng_open(void);
int32_t gnosis_rng_draw(int32_t handle, int32_t *out);
int32_t gnosis_rng_close(int32_t handle);

/* Accept at most len bytes and return the count, or -1 on failure.
   The buffer is borrowed only for the duration of this call. */
int64_t gnosis_stdout_write(const char *buf, uint64_t len);

#endif
