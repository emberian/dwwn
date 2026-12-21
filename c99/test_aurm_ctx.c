/* Reentrant byte API test. Copyright (c) 2026. Released under AGPL-3.0. */
#define _POSIX_C_SOURCE 200809L /* clock_gettime under -std=c99 */
#include "aurorac_micro.h"
#include <pthread.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

typedef struct {
    uint8_t bytes[AURM_MAX_INPUT_BYTES];
    size_t len;
    const uint8_t *pin;
} Fixture;

typedef struct {
    const Fixture *first, *second;
} Pair;

static int load_fixture(Fixture *f, const char *path, const uint8_t *pin) {
    FILE *in = fopen(path, "rb");
    if (!in) return 0;
    f->pin = pin;
    f->len = fread(f->bytes, 1, sizeof f->bytes, in);
    int ok = f->len && fgetc(in) == EOF && !ferror(in);
    return fclose(in) == 0 && ok;
}

/* Exercise two independent contexts with the same read-only inputs in
 * opposite order. Reuse each after both early and late parse failures. */
static void *exercise(void *arg) {
    const Pair *pair = arg;
    AurmCtx ctx;
    memset(&ctx, 0xa5, sizeof ctx);
    for (unsigned i = 0; i < 512; ++i) {
        const Fixture *a = i % 2 ? pair->first : pair->second;
        const Fixture *b = i % 2 ? pair->second : pair->first;
        if (!aurm_verify_bytes(&ctx, a->bytes, a->len, a->pin) ||
            aurm_verify_bytes(&ctx, b->bytes, b->len - 1, b->pin) ||
            aurm_verify_bytes(&ctx, b->bytes, b->len, a->pin) ||
            aurm_verify_bytes(&ctx, a->bytes, SIZE_MAX, a->pin) ||
            !aurm_verify_bytes(&ctx, b->bytes, b->len, b->pin) ||
            !aurm_verify_bytes(&ctx, ctx.input, b->len, b->pin)) return arg;
        /* A bundle satisfies the goal it establishes and no other. */
        AurmGoal own, other;
        if (!aurm_verify_claim(&ctx, a->bytes, a->len, a->pin, &own) ||
            !aurm_verify_claim(&ctx, b->bytes, b->len, b->pin, &other) ||
            !aurm_verify_goal(&ctx, a->bytes, a->len, a->pin, &own) ||
            aurm_verify_goal(&ctx, a->bytes, a->len, a->pin, &other) ||
            aurm_verify_goal(&ctx, a->bytes, a->len, a->pin, NULL)) return arg;
        own.env[i % 48] ^= 1;
        if (aurm_verify_goal(&ctx, a->bytes, a->len, a->pin, &own)) return arg;
    }
    return NULL;
}

int main(int argc, char **argv) {
    if (argc == 2 && !strcmp(argv[1], "--size")) {
        printf("%zu\n", sizeof(AurmCtx));
        return 0;
    }
    /* --time <limit in microseconds> <file>...: each file is verified 64
     * times from a dirty context. Print the mean and fail above the limit.
     * The verdict itself is checked elsewhere. */
    if (argc >= 4 && !strcmp(argv[1], "--time")) {
        static Fixture f;
        static AurmCtx ctx;
        long limit = strtol(argv[2], NULL, 10);
        int slow = 0;
        memset(&ctx, 0xa5, sizeof ctx);
        for (int k = 3; k < argc; ++k) {
            struct timespec a, b;
            if (!load_fixture(&f, argv[k], NULL)) return 2;
            int verdict = 0;
            clock_gettime(CLOCK_MONOTONIC, &a);
            for (unsigned i = 0; i < 64; ++i) verdict = aurm_verify_bytes(&ctx, f.bytes, f.len, NULL);
            clock_gettime(CLOCK_MONOTONIC, &b);
            long us = (long)((b.tv_sec - a.tv_sec) * 1000000 + (b.tv_nsec - a.tv_nsec) / 1000) / 64;
            printf("%s\t%s\t%ld us\n", argv[k], verdict ? "ACCEPT" : "REJECT", us);
            slow |= us > limit;
        }
        return slow;
    }
    Fixture plain, pinned;
    uint8_t pin[48];
    if (argc != 4 || strlen(argv[3]) != sizeof(pin) * 2) return 2;
    for (size_t i = 0; i < sizeof pin; ++i)
        if (sscanf(argv[3] + 2 * i, "%2hhx", &pin[i]) != 1) return 2;
    if (!load_fixture(&plain, argv[1], NULL) || !load_fixture(&pinned, argv[2], pin)) return 2;

    Pair pairs[] = {{&plain, &pinned}, {&pinned, &plain}};
    pthread_t worker;
    if (pthread_create(&worker, NULL, exercise, &pairs[0])) return 2;
    void *a = exercise(&pairs[1]), *b = NULL;
    if (pthread_join(worker, &b)) return 2;
    if (a || b) return 1;
    puts("Concurrent AURM verification and context reuse passed");
    return 0;
}
