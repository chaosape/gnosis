/* Generated from Runtime.HeapABI. */
#ifndef GNOSIS_HEAP_H
#define GNOSIS_HEAP_H
#include <stdint.h>
int64_t gnosis_heap_main(int64_t);
void gnosis_heap_enter(int64_t);
int64_t gnosis_heap_leave(int64_t);
int64_t gnosis_heap_literal(int64_t);
int64_t gnosis_heap_append(int64_t, int32_t);
int64_t gnosis_heap_malloc(int64_t);
int64_t gnosis_heap_calloc(int64_t, int64_t);
int64_t gnosis_heap_realloc(int64_t, int64_t);
void gnosis_heap_free(int64_t);
int64_t gnosis_heap_offset(int64_t, int64_t);
void gnosis_heap_store32(int64_t, int32_t);
void gnosis_heap_store64(int64_t, int64_t);
int32_t gnosis_heap_load32(int64_t);
int64_t gnosis_heap_load64(int64_t);
void gnosis_heap_writeBytes(int64_t, int64_t);
int64_t gnosis_heap_readBytes(int64_t, int64_t);
#endif
