/* Single-threaded implementation of Runtime.HeapABI. Handles are scoped
   to one call. A retired allocation keeps its slot until the call ends. */
#include "heap.h"

#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define MAX_BYTES 1048576u
#define ID_UNIT (INT64_C(1) << 32)

struct block {
    uint8_t *data;
    uint8_t *initialized;
    size_t size;
};

struct vector {
    uint8_t *data;
    size_t size;
    size_t used;
};

static struct {
    int active;
    size_t limit, budget;
    struct block *blocks;
    size_t issued, capacity;
    struct vector *vectors;
    size_t count, slots;
} arena;

static void require(int ok) {
    if (!ok) {
        fputs("gnosis: invalid heap operation or resource limit exceeded\n", stderr);
        exit(125);
    }
}

static void *allocate(size_t n) {
    void *p = calloc(n ? n : 1, 1);
    require(p != NULL);
    return p;
}

static void *grow(void *p, size_t *capacity, size_t width) {
    size_t n = *capacity ? *capacity * 2 : 16;
    require(n > *capacity && n <= SIZE_MAX / width);
    p = realloc(p, n * width);
    require(p != NULL);
    *capacity = n;
    return p;
}

void gnosis_heap_enter(int64_t limit) {
    require(!arena.active && limit >= 0 && limit <= MAX_BYTES);
    arena.active = 1;
    arena.limit = (size_t)limit;
    arena.budget = MAX_BYTES;
}

int64_t gnosis_heap_leave(int64_t result) {
    require(arena.active);
    for (size_t i = 0; i < arena.issued; ++i)
        require(arena.blocks[i].data == NULL);
    for (size_t i = 0; i < arena.count; ++i)
        free(arena.vectors[i].data);
    free(arena.blocks);
    free(arena.vectors);
    arena.blocks = NULL;
    arena.vectors = NULL;
    arena.issued = arena.capacity = arena.count = arena.slots = 0;
    arena.active = 0;
    return result;
}

static void charge(size_t n) {
    require(arena.active && n <= arena.budget);
    arena.budget -= n;
}

static struct block *live(int64_t p) {
    require(arena.active && p >= ID_UNIT && (uint64_t)(p / ID_UNIT) <= arena.issued);
    struct block *b = &arena.blocks[p / ID_UNIT - 1];
    require(b->data != NULL);
    return b;
}

int64_t gnosis_heap_malloc(int64_t n) {
    require(n >= 0 && (uint64_t)n <= arena.limit && arena.issued < INT32_MAX);
    charge((size_t)n);
    if (arena.issued == arena.capacity)
        arena.blocks = grow(arena.blocks, &arena.capacity, sizeof *arena.blocks);
    arena.blocks[arena.issued++] = (struct block){allocate(n), allocate(n), (size_t)n};
    return (int64_t)arena.issued * ID_UNIT;
}

int64_t gnosis_heap_calloc(int64_t count, int64_t width) {
    /* Sizes use the unsigned bit pattern of each ABI word. Check the
       product before multiplying, including either zero factor. */
    uint64_t c = (uint64_t)count, w = (uint64_t)width;
    require(!w || c <= arena.limit / w);
    int64_t p = gnosis_heap_malloc((int64_t)(c * w));
    struct block *b = live(p);
    memset(b->initialized, 1, b->size);
    return p;
}

void gnosis_heap_free(int64_t p) {
    require((uint32_t)p == 0);
    struct block *b = live(p);
    free(b->data);
    free(b->initialized);
    *b = (struct block){0};
}

int64_t gnosis_heap_realloc(int64_t p, int64_t n) {
    require((uint32_t)p == 0);
    /* Copy the descriptor before growing the table can move it. */
    struct block old = *live(p);
    int64_t q = gnosis_heap_malloc(n);
    struct block *b = live(q);
    size_t common = old.size < b->size ? old.size : b->size;
    memcpy(b->data, old.data, common);
    memcpy(b->initialized, old.initialized, common);
    gnosis_heap_free(p);
    return q;
}

int64_t gnosis_heap_offset(int64_t p, int64_t n) {
    require(arena.active && p >= ID_UNIT && n >= 0 && n <= UINT32_MAX - (uint32_t)p);
    return p + n;
}

static void store(int64_t p, const uint8_t *data, size_t n) {
    struct block *b = live(p);
    size_t i = (uint32_t)p;
    require(i <= b->size && n <= b->size - i);
    charge(n);
    memcpy(b->data + i, data, n);
    memset(b->initialized + i, 1, n);
}

static const uint8_t *load(int64_t p, size_t n) {
    struct block *b = live(p);
    size_t i = (uint32_t)p;
    require(i <= b->size && n <= b->size - i);
    charge(n);
    require(!memchr(b->initialized + i, 0, n));
    return b->data + i;
}

static void put(int64_t p, uint64_t v, size_t n) {
    uint8_t bytes[8];
    for (size_t i = 0; i < n; ++i) bytes[i] = (uint8_t)(v >> (8 * i));
    store(p, bytes, n);
}

static uint64_t get(int64_t p, size_t n) {
    const uint8_t *bytes = load(p, n);
    uint64_t v = 0;
    for (size_t i = 0; i < n; ++i) v |= (uint64_t)bytes[i] << (8 * i);
    return v;
}

void gnosis_heap_store32(int64_t p, int32_t v) { put(p, (uint32_t)v, 4); }
void gnosis_heap_store64(int64_t p, int64_t v) { put(p, (uint64_t)v, 8); }

int32_t gnosis_heap_load32(int64_t p) {
    uint32_t bits = (uint32_t)get(p, 4);
    int32_t result;
    memcpy(&result, &bits, sizeof result);
    return result;
}

int64_t gnosis_heap_load64(int64_t p) {
    uint64_t bits = get(p, 8);
    int64_t result;
    memcpy(&result, &bits, sizeof result);
    return result;
}

static struct vector *vector(int64_t id) {
    require(arena.active && id > 0 && (uint64_t)id <= arena.count);
    return &arena.vectors[id - 1];
}

static int64_t snapshot(size_t n, const uint8_t *data) {
    require(arena.count < INT64_MAX);
    if (arena.count == arena.slots)
        arena.vectors = grow(arena.vectors, &arena.slots, sizeof *arena.vectors);
    struct vector *v = &arena.vectors[arena.count++];
    *v = (struct vector){allocate(n), n, data ? n : 0};
    if (data) memcpy(v->data, data, n);
    return (int64_t)arena.count;
}

int64_t gnosis_heap_literal(int64_t n) {
    require(arena.active && n >= 0 && (uint64_t)n <= arena.budget);
    return snapshot(n, NULL);
}

int64_t gnosis_heap_append(int64_t id, int32_t byte) {
    struct vector *v = vector(id);
    require(byte >= 0 && byte <= 255 && v->used < v->size);
    v->data[v->used++] = (uint8_t)byte;
    return id;
}

int64_t gnosis_heap_readBytes(int64_t p, int64_t n) {
    require(n >= 0);
    return snapshot(n, load(p, n));
}

void gnosis_heap_writeBytes(int64_t p, int64_t id) {
    struct vector *v = vector(id);
    require(v->used == v->size);
    store(p, v->data, v->size);
}
