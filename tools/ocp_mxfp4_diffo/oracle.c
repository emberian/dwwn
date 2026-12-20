/* SPDX-License-Identifier: AGPL-3.0
 * Independent OCP MX v1.0 oracle for Driver.lean, using C99 integer operations.
 * A block with raw scales b,c contributes dot32 * 2^(b+c) in units of 2^-256.
 */
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum { LIMBS = 9, MAX_G = 8192 };
typedef struct { uint64_t w[LIMBS]; } magnitude;
typedef struct { uint8_t bytes[16], scale; } block;
static unsigned row;
static char tag[32];
#define CHECK(p) do { if (!(p)) { \
    fprintf(stderr, "case %u (%s), line %d failed: %s\n", row, tag, __LINE__, #p); \
    exit(EXIT_FAILURE); } } while (0)

static int twice_e2m1(unsigned n) {
    static const int mag[] = {0,1,2,3,4,6,8,12};
    return (n & 8) ? -mag[n & 7] : mag[n & 7];
}

static int32_t dot32(block x, block w) {
    int32_t d = 0;
    for (unsigned i = 0; i < 32; ++i) {
        unsigned shift = 4 * (i % 2);
        d += twice_e2m1(x.bytes[i/2] >> shift) * twice_e2m1(w.bytes[i/2] >> shift);
    }
    return d;
}

static void add_word(magnitude *a, unsigned j, uint64_t v) {
    while (v) {
        CHECK(j < LIMBS);
        a->w[j] += v;
        v = (a->w[j++] < v);
    }
}

static void add_shifted(magnitude *a, uint64_t v, unsigned shift) {
    unsigned j = shift / 64, r = shift % 64;
    add_word(a, j, v << r);
    if (r) add_word(a, j + 1, v >> (64 - r));
}

/* Return the sign of p-n and set out to its absolute value. */
static int subtract(magnitude *out, const magnitude *p, const magnitude *n) {
    int k = LIMBS - 1;
    while (k >= 0 && p->w[k] == n->w[k]) --k;
    int neg = k >= 0 && p->w[k] < n->w[k];
    uint64_t borrow = 0;
    for (int j = 0; j < LIMBS; ++j) {
        uint64_t a = (neg ? n : p)->w[j], b = (neg ? p : n)->w[j];
        out->w[j] = a - b - borrow;
        borrow = a < b || (a == b && borrow);
    }
    CHECK(!borrow);
    return neg;
}

static unsigned bit(const magnitude *m, unsigned i) {
    return (m->w[i/64] >> (i % 64)) & 1;
}

/* BF16 smallest normal is bit 130, smallest subnormal is bit 123. */
static uint16_t rne(const magnitude *m, int neg) {
    unsigned sign = neg ? 0x8000 : 0;
    int top = 64 * LIMBS - 1;
    while (top >= 0 && !bit(m, top)) --top;
    if (top >= 384) return sign | 0x7f80;
    int low = top < 130 ? 123 : top - 7;
    unsigned enc = top < 130 ? 0 : (unsigned)(top - 129) << 7;
    for (int j = 0; j < 7; ++j) enc |= bit(m, low + j) << j;
    if (bit(m, low - 1)) {
        unsigned odd_or_sticky = enc & 1;
        for (int j = 0; j < low - 1; ++j) odd_or_sticky |= bit(m, j);
        enc += odd_or_sticky; /* Includes carry into the next binade or infinity. */
    }
    return sign | enc;
}

static int64_t number(void) {
    int64_t value;
    CHECK(scanf("%" SCNd64, &value) == 1);
    return value;
}

static uint8_t byte(void) {
    int64_t v = number();
    CHECK(v >= 0 && v <= 255);
    return (uint8_t)v;
}

static unsigned read_blocks(block *a) {
    int64_t len = number();
    CHECK(0 <= len && len <= MAX_G);
    for (int g = 0; g < len; ++g) {
        a[g].scale = byte();
        for (int j = 0; j < 16; ++j) a[g].bytes[j] = byte();
    }
    return (unsigned)len;
}

static unsigned fast_rows, wide_rows, rejected;
static unsigned char scales[256][256], nibs[16][16], spans[509];

/* Missing edge cases must fail the run even if all surviving rows agree. */
static struct { const char *name; unsigned left; } groups[] = {
    {"nibbles", 256}, {"positive", 65536}, {"negative", 65536},
    {"empty", 1}, {"shortX", 1}, {"shortW", 1}, {"lateNaN", 1},
    {"zeroSpan", 1}, {"mixed", 1}, {"span", 509},
    {"limit64", 2}, {"limit65", 2}, {"bound8192", 2},
    {"carry", 2}, {"borrow", 2}, {"cancel", 1}, {"residual", 1},
    {"halfway", 1}, {"decisive", 1}, {"rne", 36}, {"lanes", 256}
};

static uint16_t verify(void) {
    static block x[MAX_G], w[MAX_G];
    int32_t d[MAX_G];
    unsigned e[MAX_G], low = 509, high = 0;
    unsigned nx = read_blocks(x), nw = read_blocks(w);
    int valid = nx == nw;
    for (unsigned g = 0; g < nx && g < nw; ++g) {
        valid &= x[g].scale != 255 && w[g].scale != 255;
        d[g] = dot32(x[g], w[g]);
        CHECK(number() == d[g]);
    }
    if (nx == 1 && nw == 1) {
        if (d[0] == 4608 || d[0] == -4608)
            scales[x->scale][w->scale] |= d[0] > 0 ? 1 : 2;
        nibs[x->bytes[0] & 15][w->bytes[0] & 15] = 1;
    }
    CHECK(number() == valid);
    if (!valid) {
        CHECK(number() == 0 && number() == -1); /* No fast pair or BF16. */
        ++rejected;
        return 0;
    }
    magnitude p = {{0}}, n = {{0}}, m;
    for (unsigned g = 0; g < nx; ++g) {
        e[g] = x[g].scale + w[g].scale;
        if (!d[g]) continue;
        if (e[g] < low) low = e[g];
        if (e[g] > high) high = e[g];
        add_shifted(d[g] < 0 ? &n : &p, d[g] < 0 ? -d[g] : d[g], e[g]);
    }
    int neg = subtract(&m, &p, &n);
    CHECK(number() == neg);
    for (int j = 0; j < LIMBS; ++j) {
        uint64_t word;
        CHECK(scanf("%" SCNu64, &word) == 1 && word == m.w[j]);
    }
    uint16_t bits = rne(&m, neg);
    CHECK(number() == bits); /* Explicit round of the Lean exact result. */

    if (low == 509) low = 0;
    if (!strcmp(tag, "span")) spans[high - low] = 1;
    int fast = nx <= 64 && high - low <= 44;
    CHECK(number() == fast);
    if (fast) {
        int64_t acc = 0;
        for (unsigned g = 0; g < nx; ++g)
            if (d[g]) acc += d[g] * (INT64_C(1) << (e[g] - low));
        CHECK(number() == acc && number() == low);
        ++fast_rows;
    } else ++wide_rows;
    CHECK(number() == bits); /* Actual dispatched result. */
    return bits;
}

int main(void) {
    const size_t count = sizeof groups / sizeof groups[0];
    CHECK(number() == -18432 && number() == 43670);
    CHECK(number() == 256 && number() == 8 && number() == 32768 && number() == 512);
    for (int i = 0; i < 16; ++i) CHECK(number() == twice_e2m1(i));
    for (int b = 0; b < 256; ++b) CHECK(number() == (b == 255 ? 999 : b - 127));
    for (int i = 0; i < 32; ++i) /* Distinct bytes, low nibble first. */
        CHECK(number() == (i % 2 ? 15 - i/2 : i/2));
    for (int i = 0; i < 32; ++i) CHECK(number() == (i % 2 ? 15 : 0));
    for (;;) {
        CHECK(scanf("%31s", tag) == 1);
        if (!strcmp(tag, "end")) break;
        ++row;
        size_t i = 0;
        while (i < count && strcmp(tag, groups[i].name)) ++i;
        CHECK(i < count && groups[i].left);
        --groups[i].left;
        uint16_t bits = verify();
        if (!strcmp(tag, "decisive")) CHECK(bits == 0x3f81);
        if (!strcmp(tag, "halfway")) CHECK(bits == 0x3f80);
        if (!strcmp(tag, "residual") || !strcmp(tag, "carry")) CHECK(bits == 0);
    }
    CHECK(scanf("%31s", tag) == EOF && !ferror(stdin));
    for (int i = 0; i < 16; ++i)
        for (int j = 0; j < 16; ++j) CHECK(nibs[i][j]);
    for (int i = 0; i < 256; ++i)
        for (int j = 0; j < 256; ++j) CHECK(scales[i][j] == 3);
    for (size_t i = 0; i < count; ++i) CHECK(groups[i].left == 0);
    for (int j = 0; j <= 508; ++j) CHECK(spans[j]);
    CHECK(fast_rows == 130606 && wide_rows == 518 && rejected == 1025);
    printf("All %u rows matched. The signed 64-bit path accepted %u rows, "
           "%u used exact replay and %u were rejected.\n\n", row, fast_rows, wide_rows, rejected);
    return 0;
}
