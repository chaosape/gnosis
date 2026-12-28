/* Link this in place of the platform services. The LLVM object is identical. */
#include "gnosis.h"
#include <stdlib.h>
#include <string.h>
#include <unistd.h>

static const char *scenario;
static int opened, failed_draw, writes;
static unsigned live, draws;
static void *cells[3];
static int32_t values[3] = {7, 2, 5};

static void require(int condition) {
    if (!condition) _Exit(97);
}

static int is_case(const char *name) {
    return scenario && strcmp(scenario, name) == 0;
}

static void check_exit(void) {
    require(!opened && !live && !failed_draw);
}

int32_t gnosis_rng_open(void) {
    require(!scenario && atexit(check_exit) == 0);
    scenario = getenv("GNOSIS_CASE");
    if (!scenario) scenario = "normal";
    if (is_case("open-error")) return -1;
    if (is_case("high")) values[0] = values[1] = INT32_MAX;
    if (is_case("low")) values[0] = values[1] = INT32_MIN;
    if (is_case("cancel")) values[1] = -7;
    opened = 1;
    return 42;
}

void *gnosis_alloc(uint64_t bytes) {
    require(opened && live == draws && live < 3 && bytes == 16);
    if ((is_case("alloc-first") && live == 0) ||
        (is_case("alloc-second") && live == 1)) return NULL;
    void *cell = malloc(bytes);
    require(cell != NULL);
    memset(cell, 0xa5, bytes);
    cells[live++] = cell;
    return cell;
}

int32_t gnosis_rng_draw(int32_t handle, int32_t *out) {
    require(opened && handle == 42 && live == draws + 1 && !failed_draw);
    if ((is_case("draw-first") && draws == 0) ||
        (is_case("draw-second") && draws == 1) ||
        (is_case("draw-last") && draws == 2)) {
        failed_draw = 1;
        return -1;
    }
    *out = values[draws++];
    return 0;
}

void gnosis_release(void *cell) {
    require(live && cell == cells[live - 1]);
    --live;
    if (failed_draw) {
        /* Do not inspect an uninitialized payload or link. */
        failed_draw = 0;
    } else {
        int32_t value;
        void *next;
        memcpy(&value, cell, sizeof(value));
        memcpy(&next, (char *)cell + 8, sizeof(next));
        require(value == values[live] && next == (live ? cells[live - 1] : NULL));
    }
    free(cell);
}

int32_t gnosis_rng_close(int32_t handle) {
    require(opened && handle == 42 && !failed_draw);
    opened = 0;
    return is_case("close-error") ? -1 : 0;
}

int64_t gnosis_stdout_write(const char *buf, uint64_t len) {
    require(scenario && !opened && !live && len > 0 && len <= 21);
    require(++writes <= 21);
    if (is_case("zero-write")) return 0;
    if (is_case("write-error")) return -1;
    if (is_case("prefix-error") && writes > 1) return -1;
    if (is_case("short") || is_case("prefix-error")) len = 1;
    return write(STDOUT_FILENO, buf, len);
}
