/* Reentrant byte API test. Copyright (c) 2026. Released under AGPL-3.0. */
#include "aurorac_micro.h"
#include <pthread.h>
#include <stdio.h>
#include <string.h>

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
    }
    return NULL;
}

int main(int argc, char **argv) {
    if (argc == 2 && !strcmp(argv[1], "--size")) {
        printf("%zu\n", sizeof(AurmCtx));
        return 0;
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
