// SPDX-License-Identifier: AGPL-3.0-only
/* Linux x86-64 driver for the three loop kernels. Compile with
   gcc -std=c99 -O3 -march=native -mpclmul -mavx2 -pthread -Wall -Wextra -Werror
   Use 'verify', 'vectors' or 'bench K N T P REPS'. */
#define _POSIX_C_SOURCE 200809L
#include <fcntl.h>
#include <immintrin.h>
#include <inttypes.h>
#include <pthread.h>
#include <stdbool.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <unistd.h>

typedef struct { uint64_t w[3]; } gf;
typedef struct { uint64_t *w[3]; } soa;
typedef struct { gf g0, g2; } gruen;
typedef struct { uint64_t w[4]; } hash256;

/* FieldsSoA.gf192MulExec uses the tower (X^64 + 0x1b, Z^3 + Z + 1).
   The portable scalar reference reduces after each shift by X. */
static inline uint64_t gf_mul64(uint64_t a, uint64_t b) {
    uint64_t s = 0;
    for (unsigned i = 0; i < 64; ++i) {
        s ^= b & (0 - (a & 1));
        b = (b << 1) ^ (UINT64_C(0x1b) & (0 - (b >> 63)));
        a >>= 1;
    }
    return s;
}

static inline gf gf_mul(gf a, gf b) {
    uint64_t p0 = gf_mul64(a.w[0], b.w[0]);
    uint64_t p1 = gf_mul64(a.w[1], b.w[1]);
    uint64_t p2 = gf_mul64(a.w[2], b.w[2]);
    uint64_t p01 = gf_mul64(a.w[0] ^ a.w[1], b.w[0] ^ b.w[1]);
    uint64_t p02 = gf_mul64(a.w[0] ^ a.w[2], b.w[0] ^ b.w[2]);
    uint64_t p12 = gf_mul64(a.w[1] ^ a.w[2], b.w[1] ^ b.w[2]);
    return (gf){{p0 ^ p12 ^ p1 ^ p2, p01 ^ p0 ^ p12, p02 ^ p0 ^ p1}};
}

static inline gf gf_add(gf a, gf b) {
    for (int k = 0; k < 3; ++k) a.w[k] ^= b.w[k];
    return a;
}

static inline gf gf_get(soa a, size_t i) {
    return (gf){{a.w[0][i], a.w[1][i], a.w[2][i]}};
}

static inline gf gf_fold_one(soa t, gf r, soa out, size_t j) {
    gf v = gf_add(gf_get(t, 2*j), gf_mul(r, gf_get(t, 2*j+1)));
    for (int k = 0; k < 3; ++k) out.w[k][j] = v.w[k];
    return v;
}

static inline void gf_consume(gruen *g, gf v, gf e0, gf e1) {
    g->g0 = gf_add(g->g0, gf_mul(e0, v));
    g->g2 = gf_add(g->g2, gf_mul(gf_add(e0, e1), v));
}

/* Each 128-bit half holds one unreduced polynomial. A pair of YMMs
   contains products for (0,2) and (1,3) respectively. */
typedef struct { __m256i even, odd; } gf_wide;
typedef struct { __m256i w[3]; } gf_vec;
typedef struct { gf_wide w[3]; } gf_product;

static inline gf_wide gf_clmul4(__m256i a, __m256i b) {
#ifdef __VPCLMULQDQ__
    return (gf_wide){_mm256_clmulepi64_epi128(a, b, 0x00),
                     _mm256_clmulepi64_epi128(a, b, 0x11)};
#else
    __m128i a0 = _mm256_castsi256_si128(a), a1 = _mm256_extracti128_si256(a, 1);
    __m128i b0 = _mm256_castsi256_si128(b), b1 = _mm256_extracti128_si256(b, 1);
    return (gf_wide){
        _mm256_set_m128i(_mm_clmulepi64_si128(a1, b1, 0x00), _mm_clmulepi64_si128(a0, b0, 0x00)),
        _mm256_set_m128i(_mm_clmulepi64_si128(a1, b1, 0x11), _mm_clmulepi64_si128(a0, b0, 0x11))
    };
#endif
}

static inline gf_wide gf_xor_wide(gf_wide a, gf_wide b) {
    return (gf_wide){_mm256_xor_si256(a.even, b.even), _mm256_xor_si256(a.odd, b.odd)};
}

static inline gf_product gf_mul4(gf_vec a, gf_vec b) {
    gf_wide p0 = gf_clmul4(a.w[0], b.w[0]);
    gf_wide p1 = gf_clmul4(a.w[1], b.w[1]);
    gf_wide p2 = gf_clmul4(a.w[2], b.w[2]);
    gf_wide p01 = gf_clmul4(_mm256_xor_si256(a.w[0], a.w[1]), _mm256_xor_si256(b.w[0], b.w[1]));
    gf_wide p02 = gf_clmul4(_mm256_xor_si256(a.w[0], a.w[2]), _mm256_xor_si256(b.w[0], b.w[2]));
    gf_wide p12 = gf_clmul4(_mm256_xor_si256(a.w[1], a.w[2]), _mm256_xor_si256(b.w[1], b.w[2]));
    gf_wide t = gf_xor_wide(p0, p12);
    return (gf_product){{gf_xor_wide(t, gf_xor_wide(p1, p2)),
                         gf_xor_wide(t, p01), gf_xor_wide(gf_xor_wide(p0, p1), p02)}};
}

/* FieldsSoA.reduce128_0x1b. Combine the two high-part folds by linearity. */
static inline __m256i gf_reduce4(gf_wide p) {
    __m256i l = _mm256_unpacklo_epi64(p.even, p.odd);
    __m256i h = _mm256_unpackhi_epi64(p.even, p.odd);
    __m256i x = _mm256_xor_si256(_mm256_xor_si256(h, _mm256_srli_epi64(h, 60)),
                    _mm256_xor_si256(_mm256_srli_epi64(h, 61), _mm256_srli_epi64(h, 63)));
    __m256i y = _mm256_xor_si256(x, _mm256_slli_epi64(x, 1));
    return _mm256_xor_si256(l, _mm256_xor_si256(y, _mm256_slli_epi64(y, 3)));
}

static inline __m256i gf_load4(const uint64_t *p) {
    __m256i x;
    memcpy(&x, p, sizeof x);
    return x;
}

static inline gf_vec gf_fold4(soa t, gf_vec r, soa out, size_t j) {
    gf_vec a, b;
    for (int k = 0; k < 3; ++k) {
        __m256i x = gf_load4(t.w[k] + 2*j);
        __m256i y = gf_load4(t.w[k] + 2*j + 4);
        /* Unpack within 128-bit halves, then transpose the middle pair. */
        a.w[k] = _mm256_permute4x64_epi64(_mm256_unpacklo_epi64(x, y), 0xd8);
        b.w[k] = _mm256_permute4x64_epi64(_mm256_unpackhi_epi64(x, y), 0xd8);
    }
    gf_product p = gf_mul4(r, b);
    for (int k = 0; k < 3; ++k) {
        a.w[k] = _mm256_xor_si256(a.w[k], gf_reduce4(p.w[k]));
        memcpy(out.w[k] + j, &a.w[k], sizeof a.w[k]);
    }
    return a;
}

static inline void gf_accum4(gf_product *s, gf_vec x, gf_vec y) {
    gf_product p = gf_mul4(x, y);
    for (int k = 0; k < 3; ++k) s->w[k] = gf_xor_wide(s->w[k], p.w[k]);
}

static inline gf gf_sum4(gf_product s) {
    gf sum;
    for (int k = 0; k < 3; ++k) {
        __m256i x = gf_reduce4(s.w[k]);
        uint64_t lane[4];
        memcpy(lane, &x, sizeof x);
        sum.w[k] = lane[0] ^ lane[1] ^ lane[2] ^ lane[3];
    }
    return sum;
}

/* Output indices [begin,end) lie in [0,N/2). Read-only tables are disjoint
   from the output. Only T0 reads back the materialized fold. */
static gruen fold_range(int tier, soa t, gf r, soa even, soa odd, soa out,
                        size_t begin, size_t end) {
    gruen g = {0};
    size_t j = begin;
    if (tier == 0) {
        for (; j < end; ++j) gf_fold_one(t, r, out, j);
        for (j = begin; j < end; ++j)
            gf_consume(&g, gf_get(out, j), gf_get(even, j), gf_get(odd, j));
        return g;
    }
    if (tier >= 2) {
        gf_vec rv;
        for (int k = 0; k < 3; ++k) rv.w[k] = _mm256_set1_epi64x((long long)r.w[k]);
        /* Polynomial reduction is XOR-linear. Defer both dot reductions
           until the end of the tile, preserving all 128 product bits. */
        gf_product s0 = {0}, s2 = {0};
        for (; end - j >= 4; j += 4) {
            gf_vec v = gf_fold4(t, rv, out, j), e0, delta;
            for (int k = 0; k < 3; ++k) {
                e0.w[k] = gf_load4(even.w[k] + j);
                delta.w[k] = _mm256_xor_si256(e0.w[k], gf_load4(odd.w[k] + j));
            }
            gf_accum4(&s0, e0, v);
            gf_accum4(&s2, delta, v);
        }
        g.g0 = gf_sum4(s0);
        g.g2 = gf_sum4(s2);
    }
    for (; j < end; ++j) {
        gf v = gf_fold_one(t, r, out, j);
        gf_consume(&g, v, gf_get(even, j), gf_get(odd, j));
    }
    return g;
}
/* Keccak-f[1600], specialized to the two single-block Merkle encodings.
   The permutation schedule is shared by 1- and 4-message instantiations.
   Each AVX2 word stores one state position across four independent hashes. */
static const uint64_t k_rc[24] = {
    0x0000000000000001, 0x0000000000008082, 0x800000000000808a, 0x8000000080008000,
    0x000000000000808b, 0x0000000080000001, 0x8000000080008081, 0x8000000000008009,
    0x000000000000008a, 0x0000000000000088, 0x0000000080008009, 0x000000008000000a,
    0x000000008000808b, 0x800000000000008b, 0x8000000000008089, 0x8000000000008003,
    0x8000000000008002, 0x8000000000000080, 0x000000000000800a, 0x800000008000000a,
    0x8000000080008081, 0x8000000000008080, 0x0000000080000001, 0x8000000080008008
};

static inline __m256i k_splat(uint64_t u) {
    return _mm256_broadcastq_epi64(_mm_loadu_si64(&u));
}

#define K_PERMUTE(NAME, WORD, XOR, ANDNOT, ROT, CONST)                         \
static void NAME(WORD s[25]) {                                                 \
    for (unsigned r = 0; r < 24; ++r) {                                        \
        WORD c[5], d[5], b[25];                                                \
        for (unsigned x = 0; x < 5; ++x)                                       \
            c[x] = XOR(XOR(s[x], s[x+5]), XOR(s[x+10], XOR(s[x+15], s[x+20])));\
        for (unsigned x = 0; x < 5; ++x)                                       \
            d[x] = XOR(c[(x+4)%5], ROT(c[(x+1)%5], 1));                        \
        for (unsigned y = 0; y < 25; y += 5)                                   \
            for (unsigned x = 0; x < 5; ++x) s[y+x] = XOR(s[y+x], d[x]);       \
        /* rhoPiS, in destination order. All rotate counts are in 1..63. */   \
        b[0] = s[0];            b[1] = ROT(s[6], 44);  b[2] = ROT(s[12], 43);  \
        b[3] = ROT(s[18], 21);  b[4] = ROT(s[24], 14); b[5] = ROT(s[3], 28);   \
        b[6] = ROT(s[9], 20);   b[7] = ROT(s[10], 3);  b[8] = ROT(s[16], 45);  \
        b[9] = ROT(s[22], 61);  b[10] = ROT(s[1], 1);  b[11] = ROT(s[7], 6);   \
        b[12] = ROT(s[13], 25); b[13] = ROT(s[19], 8); b[14] = ROT(s[20], 18); \
        b[15] = ROT(s[4], 27);  b[16] = ROT(s[5], 36); b[17] = ROT(s[11], 10); \
        b[18] = ROT(s[17], 15); b[19] = ROT(s[23], 56); b[20] = ROT(s[2], 62); \
        b[21] = ROT(s[8], 55);  b[22] = ROT(s[14], 39); b[23] = ROT(s[15], 41);\
        b[24] = ROT(s[21], 2);                                                 \
        for (unsigned y = 0; y < 25; y += 5) {                                 \
            s[y]   = XOR(b[y],   ANDNOT(b[y+1], b[y+2]));                      \
            s[y+1] = XOR(b[y+1], ANDNOT(b[y+2], b[y+3]));                      \
            s[y+2] = XOR(b[y+2], ANDNOT(b[y+3], b[y+4]));                      \
            s[y+3] = XOR(b[y+3], ANDNOT(b[y+4], b[y]));                        \
            s[y+4] = XOR(b[y+4], ANDNOT(b[y],   b[y+1]));                      \
        }                                                                      \
        s[0] = XOR(s[0], CONST(k_rc[r]));                                      \
    }                                                                          \
}
#define K_XOR(a,b) ((a) ^ (b))
#define K_ANDNOT(a,b) (~(a) & (b))
#define K_ROL(a,k) (((a) << (k)) | ((a) >> (64-(k))))
#define K_CONST(u) (u)
#define K_ROL4(a,k) _mm256_or_si256(_mm256_slli_epi64(a,k), _mm256_srli_epi64(a,64-(k)))
K_PERMUTE(k_f1, uint64_t, K_XOR, K_ANDNOT, K_ROL, K_CONST)
K_PERMUTE(k_f4, __m256i, _mm256_xor_si256, _mm256_andnot_si256, K_ROL4, k_splat)
#undef K_ROL4
#undef K_CONST
#undef K_ROL
#undef K_ANDNOT
#undef K_XOR
#undef K_PERMUTE

/* This transpose is its own inverse. Use it at both boundaries of k_f4. */
static inline void k_transpose(__m256i *v) {
    __m256i a = _mm256_unpacklo_epi64(v[0], v[1]);
    __m256i b = _mm256_unpackhi_epi64(v[0], v[1]);
    __m256i c = _mm256_unpacklo_epi64(v[2], v[3]);
    __m256i d = _mm256_unpackhi_epi64(v[2], v[3]);
    v[0] = _mm256_permute2x128_si256(a, c, 0x20);
    v[1] = _mm256_permute2x128_si256(b, d, 0x20);
    v[2] = _mm256_permute2x128_si256(a, c, 0x31);
    v[3] = _mm256_permute2x128_si256(b, d, 0x31);
}

/* One four-word payload per leaf, two child digests per parent. The domain
   byte precedes the 0x01 pad byte. The rate ends at bit 63 of word 16.
   Only the leaf uses a finalization tag in capacity word 17. */
static void k_level(int tier, const hash256 *src, hash256 *dst, size_t n, unsigned arity) {
    const uint64_t pad = arity == 1 ? 0x0100 : 0x0101;
    const uint64_t end = UINT64_C(1) << 63;
    size_t i = 0;
    if (tier >= 2) {
        for (; n-i >= 4; i += 4) {
            __m256i s[25] = {0};
            for (unsigned j = 0; j < arity; ++j) {
                for (unsigned p = 0; p < 4; ++p)
                    memcpy(s + 4*j + p, src[arity*(i+p)+j].w, sizeof(*s));
                k_transpose(s + 4*j);
            }
            s[4*arity] = k_splat(pad);
            s[16] = k_splat(end);
            if (arity == 1) s[17] = k_splat(pad);
            k_f4(s);
            k_transpose(s);
            for (unsigned p = 0; p < 4; ++p)
                memcpy(dst[i+p].w, s+p, sizeof(*s));
        }
    }
    for (; i < n; ++i) {
        uint64_t s[25] = {0};
        for (unsigned j = 0; j < arity; ++j)
            memcpy(s + 4*j, src[arity*i+j].w, 4*sizeof(*s));
        s[4*arity] = pad;
        s[16] = end;
        if (arity == 1) s[17] = pad;
        k_f1(s);
        memcpy(dst[i].w, s, 4*sizeof(*s));
    }
}

/* Heap slices [base,base+width) stay disjoint across workers on every
   level. The barrier before merkle_top publishes all count subtree roots. */
static void k_reduce(int tier, hash256 *nodes, size_t base, size_t width) {
    while (width > 1) {
        k_level(tier, nodes + base, nodes + base/2, width/2, 2);
        base /= 2;
        width /= 2;
    }
}

/* n and count are powers of two, id < count <= n, nodes has 2*n entries. */
static void merkle_subtree(int tier, const hash256 *payload, hash256 *nodes,
                           size_t n, size_t count, size_t id) {
    size_t width = n / count, off = id * width;
    k_level(tier, payload + off, nodes + n + off, width, 1);
    k_reduce(tier, nodes, n + off, width);
}

static void merkle_top(int tier, hash256 *nodes, size_t count) {
    k_reduce(tier, nodes, count, count);
}
/* Shared read-only sBPF region 4. Each independent program starts with a
 * different accumulator. Every aligned load must stay inside the region
 * with the same 32-bit tag. No read occurs on a zero trip. */
static inline uint64_t win_step(uint64_t acc, uint64_t word) {
    return acc >> 63 ? acc ^ word : acc + word;
}

static bool window_batch(int tier, const uint64_t *mem, size_t words,
                         uint64_t base, size_t n, uint64_t *regs,
                         size_t begin, size_t end) {
    if (begin >= end || n == 0) return true;
    if (tier == 0) {
        for (size_t p = begin; p < end; ++p) {
            uint64_t acc = regs[p], addr = base;
            for (size_t i = 0; i < n; ++i, addr += 8) {
                const size_t ix = (uint32_t)addr / 8;
                if (addr >> 32 != 4 || (addr & 7) || ix >= words) return false;
                acc = win_step(acc, mem[ix]);
            }
            regs[p] = acc;
        }
        return true;
    }

    /* Keep adj_base arithmetic in the unsigned address ring. Use the
     * region origin as index zero and form a C pointer only after checking
     * the entire span. Subtraction avoids overflow for very large n. */
    const uint64_t adj_base = UINT64_C(0) - (UINT64_C(4) << 32);
    const uint64_t off = base + adj_base;
    const size_t region_words = (size_t)1 << 29;
    const size_t limit = words < region_words ? words : region_words;
    if ((off & 7) || off / 8 >= limit || n > limit - off / 8) return false;
    const uint64_t *src = mem + off / 8;
    size_t p = begin;
    if (tier >= 2) {
        for (; end - p >= 4; p += 4) {
            __m256i acc = _mm256_loadu_si256((const __m256i_u *)(regs + p));
            for (size_t i = 0; i < n; ++i) {
                const __m128i word = _mm_loadl_epi64((const __m128i_u *)(src + i));
                const __m256i x = _mm256_broadcastq_epi64(word);
                const __m256i mask = _mm256_cmpgt_epi64(_mm256_setzero_si256(), acc);
                acc = _mm256_blendv_epi8(_mm256_add_epi64(acc, x),
                                         _mm256_xor_si256(acc, x), mask);
            }
            _mm256_storeu_si256((__m256i_u *)(regs + p), acc);
        }
    }
    for (; p < end; ++p) {
        uint64_t acc = regs[p];
        for (size_t i = 0; i < n; ++i) acc = win_step(acc, src[i]);
        regs[p] = acc;
    }
    return true;
}

/* Each invocation publishes a fresh job at the first barrier. At the second
   barrier the leader may read partials and merge the Merkle frontier. */
enum { MAX_WORKERS = 24, PROGRAMS = 64, TILE = 1024 };
#define TAG (UINT64_C(4) << 32)
static void check(bool ok, const char *msg) {
    if (!ok) {
        fprintf(stderr, "%s\n", msg);
        exit(EXIT_FAILURE);
    }
}

static void *storage(size_t count, size_t size) {
    void *p = NULL;
    if (!count) count = 1;
    check(count <= SIZE_MAX / size && !posix_memalign(&p, 64, count * size), "allocation failed");
    return p;
}

static uint64_t word(size_t i) {
    return (i + UINT64_C(1)) * UINT64_C(0x9e3779b97f4a7c15);
}

static soa table(size_t n, size_t seed) {
    soa a;
    for (int k = 0; k < 3; ++k) {
        a.w[k] = storage(n, sizeof(uint64_t));
        for (size_t i = 0; i < n; ++i) a.w[k][i] = word(seed + 3*i + k);
    }
    return a;
}

typedef struct {
    int kernel, tier;
    size_t n, trees;
    soa t, even, odd, out;
    gf r;
    gruen sums;
    hash256 *data, *nodes;
    uint64_t *mem, regs[PROGRAMS];
} job;

static job prepare(int kernel, size_t n) {
    job j = {.kernel = kernel, .n = n};
    switch (kernel) {
    case 1:
        j.t = table(n, 0);
        j.even = table(n/2, 3*n);
        j.odd = table(n/2, 5*n);
        j.r = (gf){{word(7*n), word(7*n+1), word(7*n+2)}};
        j.out = table(n/2, 9*n);
        break;
    case 2:
        /* buildMerkleTree256 uses the largest full power-of-two prefix. */
        j.n = 1;
        while (j.n <= n/2) j.n *= 2;
        j.data = storage(j.n, sizeof(hash256));
        j.nodes = storage(2*j.n, sizeof(hash256));
        for (size_t i = 0; i < j.n; ++i)
            for (int k = 0; k < 4; ++k) j.data[i].w[k] = word(4*i+k);
        break;
    case 3:
        j.mem = storage(n+1, sizeof(uint64_t));
        for (size_t i = 0; i <= n; ++i) j.mem[i] = word(i);
        break;
    }
    return j;
}

static void cleanup(job *j) {
    for (int k = 0; k < 3; ++k) {
        free(j->t.w[k]); free(j->even.w[k]); free(j->odd.w[k]); free(j->out.w[k]);
    }
    free(j->data); free(j->nodes); free(j->mem);
}

typedef struct pool pool;
typedef struct {
    pool *owner;
    size_t id;
    gruen partial;
} worker;
struct pool {
    pthread_barrier_t barrier;
    pthread_t threads[MAX_WORKERS];
    worker w[MAX_WORKERS];
    size_t count;
    job *work;
};

static void execute(worker *w) {
    job *j = w->owner->work;
    size_t id = w->id, p = w->owner->count;
    switch (j->kernel) {
    case 1: {
        gruen s = {0};
        size_t n = j->n/2;
        if (j->tier == 3) {
            for (size_t i = id*TILE; i < n; i += p*TILE) {
                size_t end = n-i < TILE ? n : i+TILE;
                gruen a = fold_range(2, j->t, j->r, j->even, j->odd, j->out, i, end);
                s.g0 = gf_add(s.g0, a.g0);
                s.g2 = gf_add(s.g2, a.g2);
            }
        } else {
            s = fold_range(j->tier, j->t, j->r, j->even, j->odd, j->out, 0, n);
        }
        w->partial = s;
        break;
    }
    case 2:
        for (size_t i = id; i < j->trees; i += p)
            merkle_subtree(j->tier, j->data, j->nodes, j->n, j->trees, i);
        break;
    case 3: {
        size_t lo = 4*((PROGRAMS/4)*id/p), hi = 4*((PROGRAMS/4)*(id+1)/p);
        for (size_t i = lo; i < hi; ++i) j->regs[i] = word(i+1);
        check(window_batch(j->tier, j->mem, j->n+1, TAG+8, j->n, j->regs, lo, hi),
              "unexpected scan fault");
        break;
    }
    }
}

static void barrier(pool *p) {
    int rc = pthread_barrier_wait(&p->barrier);
    check(!rc || rc == PTHREAD_BARRIER_SERIAL_THREAD, "barrier failed");
}

static void *thread_main(void *arg) {
    worker *w = arg;
    for (;;) {
        barrier(w->owner);
        if (!w->owner->work) return NULL;
        execute(w);
        barrier(w->owner);
    }
}

static void start_pool(pool *p, size_t count) {
    p->count = count;
    check(!pthread_barrier_init(&p->barrier, NULL, (unsigned)count), "barrier init failed");
    for (size_t i = 0; i < count; ++i) {
        p->w[i] = (worker){.owner=p, .id=i};
        if (i) check(!pthread_create(&p->threads[i], NULL, thread_main, &p->w[i]), "create failed");
    }
}

static void stop_pool(pool *p) {
    p->work = NULL;
    if (p->count > 1) barrier(p);
    for (size_t i = 1; i < p->count; ++i)
        check(!pthread_join(p->threads[i], NULL), "join failed");
    check(!pthread_barrier_destroy(&p->barrier), "barrier destroy failed");
}

static void run(pool *p, job *j, int tier) {
    p->work = j;
    j->tier = tier;
    j->trees = 1;
    if (j->kernel == 2)
        while (j->trees < p->count && j->trees < j->n) j->trees *= 2;
    if (p->count > 1) barrier(p);
    execute(p->w);
    if (p->count > 1) barrier(p);
    if (j->kernel == 1) {
        j->sums = p->w[0].partial;
        for (size_t i = 1; i < p->count; ++i) {
            j->sums.g0 = gf_add(j->sums.g0, p->w[i].partial.g0);
            j->sums.g2 = gf_add(j->sums.g2, p->w[i].partial.g2);
        }
    }
    if (j->kernel == 2) merkle_top(tier, j->nodes, j->trees);
}

/* Equality checks cover every word, including intermediate heap nodes. */
static void compare(const job *a, const job *b) {
    size_t n = a->n;
    if (a->kernel == 1) {
        for (int k = 0; k < 3; ++k) {
            check(!memcmp(a->out.w[k], b->out.w[k], n/2 * sizeof(uint64_t)), "fold mismatch");
            check(a->sums.g0.w[k] == b->sums.g0.w[k] && a->sums.g2.w[k] == b->sums.g2.w[k],
                  "Gruen mismatch");
        }
    } else if (a->kernel == 2) {
        for (size_t i = 1; i < 2*n; ++i)
            check(!memcmp(a->nodes[i].w, b->nodes[i].w, sizeof(hash256)), "Merkle mismatch");
    } else check(!memcmp(a->regs, b->regs, sizeof(a->regs)), "window mismatch");
}

static void verify_size(int kernel, size_t n) {
    static const size_t workers[] = {1,4,8,16,24};
    pool p;
    job a = prepare(kernel,n), b = prepare(kernel,n);
    start_pool(&p, 1);
    run(&p, &a, 0);
    if (kernel != 2) { run(&p, &b, 1); compare(&a, &b); }
    run(&p, &b, 2);
    compare(&a, &b);
    stop_pool(&p);
    for (size_t z = 0; z < sizeof(workers)/sizeof(*workers); ++z) {
        /* Poison the previous output so skipped work cannot pass. */
        if (kernel == 1)
            for (int k = 0; k < 3; ++k) memset(b.out.w[k], 0xa5, n/2*sizeof(uint64_t));
        if (kernel == 2) memset(b.nodes, 0xa5, 2*b.n*sizeof(hash256));
        if (kernel == 3) memset(b.regs, 0xa5, sizeof(b.regs));
        start_pool(&p, workers[z]);
        run(&p, &b, 3);
        compare(&a, &b);
        stop_pool(&p);
    }
    cleanup(&a); cleanup(&b);
    printf("K%d N=%zu OK\n", kernel, n);
}

static void verify(void) {
    for (int k = 1; k <= 3; ++k) {
        for (size_t i = k == 2 ? 1 : 0; i <= 12; ++i) verify_size(k, i);
        verify_size(k, 65539);
    }
    verify_size(1, 1<<16); verify_size(1, 1<<18); verify_size(1, 1<<20);
    verify_size(2, 1<<14); verify_size(2, 1<<16);
    verify_size(3, 1000000);
    uint64_t mem[4] = {1,2,3,4};
    const uint64_t bases[] = {TAG, TAG+4, TAG+8, TAG-8, TAG+UINT32_MAX-7, UINT64_MAX};
    for (size_t i = 0; i < sizeof(bases)/sizeof(*bases); ++i)
        for (size_t n = 0; n < 6; ++n) {
            uint64_t a[5] = {1, 0, UINT64_MAX, 7, 9};
            uint64_t b[5], c[5];
            memcpy(b, a, sizeof(a)); memcpy(c, a, sizeof(a));
            bool ok = window_batch(0, mem, 4, bases[i], n, a, 0, 5);
            check(ok == window_batch(1, mem, 4, bases[i], n, b, 0, 5) &&
                  ok == window_batch(2, mem, 4, bases[i], n, c, 0, 5) &&
                  !memcmp(a,b,sizeof(a)) && !memcmp(a,c,sizeof(a)), "fault mismatch");
        }
}

static uint64_t output(const job *j, bool print) {
    uint64_t d = 0;
#define TAKE(x) do { uint64_t v_ = (x); d = (d ^ v_) * UINT64_C(1099511628211); \
                     if (print) printf("%" PRIu64 "\n", v_); } while (0)
    if (j->kernel == 1) {
        for (size_t i = 0; i < j->n/2; ++i)
            for (int k = 0; k < 3; ++k) TAKE(j->out.w[k][i]);
        for (int k = 0; k < 3; ++k) TAKE(j->sums.g0.w[k]);
        for (int k = 0; k < 3; ++k) TAKE(j->sums.g2.w[k]);
    } else if (j->kernel == 2) {
        for (size_t i = 1; i < 2*j->n; ++i)
            for (int k = 0; k < 4; ++k) TAKE(j->nodes[i].w[k]);
    } else for (int k = 0; k < PROGRAMS; ++k) TAKE(j->regs[k]);
#undef TAKE
    return d;
}

static void vectors(void) {
    pool p;
    start_pool(&p, 4);
    for (int k = 1; k <= 3; ++k) {
        job j = prepare(k, k == 1 ? 11 : k == 2 ? 16 : 13);
        run(&p, &j, 3);
        output(&j, true);
        cleanup(&j);
    }
    stop_pool(&p);
}

static double now(void) {
    struct timespec t;
    check(!clock_gettime(CLOCK_MONOTONIC, &t), "no clock");
    return t.tv_sec + 1e-9 * t.tv_nsec;
}

static void control(int ctl, int ack, const char *cmd) {
    if (ctl < 0) return;
    char buf[32];
    check(write(ctl, cmd, strlen(cmd)) == (ssize_t)strlen(cmd) &&
          read(ack, buf, sizeof(buf)) >= 4 && !memcmp(buf, "ack\n", 4), "perf handshake failed");
}

static size_t number(const char *s, size_t max) {
    char *end;
    unsigned long n = strtoul(s, &end, 10);
    check(s != end && !*end && n <= max, "bad argument");
    return n;
}

int main(int argc, char **argv) {
    if (argc == 2 && !strcmp(argv[1], "verify")) { verify(); return 0; }
    if (argc == 2 && !strcmp(argv[1], "vectors")) { vectors(); return 0; }
    check(argc == 7 && !strcmp(argv[1], "bench"), "usage: verify | vectors | bench K N T P REPS");
    int k = (int)number(argv[2], 3), tier = (int)number(argv[4], 3);
    size_t n = number(argv[3], 1<<24), count = number(argv[5], MAX_WORKERS);
    size_t reps = number(argv[6], 100000);
    check(k && count && reps && (tier == 3 || count == 1) && (k != 2 || (n && tier != 1)),
          "invalid benchmark configuration");
    int ctl = -1, ack = -1;
    if (getenv("AURORA_PERF_CTL")) {
        check(getenv("AURORA_PERF_ACK") != NULL, "missing perf ack");
        ctl = open(getenv("AURORA_PERF_CTL"), O_RDWR);
        ack = open(getenv("AURORA_PERF_ACK"), O_RDWR);
        check(ctl >= 0 && ack >= 0, "cannot open perf FIFO");
    }
    pool p;
    job j = prepare(k, n);
    start_pool(&p, count);
    run(&p, &j, tier);
    control(ctl, ack, "enable\n");
    double t0 = now();
    for (size_t r = 0; r < reps; ++r) run(&p, &j, tier);
    double seconds = (now()-t0)/reps;
    control(ctl, ack, "disable\n");
    stop_pool(&p);
    if (ctl >= 0) { close(ctl); close(ack); }
    printf("{\"seconds\":%.12g,\"digest\":\"%016" PRIx64 "\"}\n", seconds, output(&j, false));
    cleanup(&j);
    return 0;
}
