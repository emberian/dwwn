// SPDX-License-Identifier: AGPL-3.0-only
// Linear sumcheck over Fp61. Addresses and packed nibbles are low-bit first.
// Run tools/spliteq_svo_bench.py on Linux to test and collect PMU data.
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef uint64_t F;
#define P UINT64_C(0x1fc0000000000001)
enum { MAX_M = 25, MAX_K = 5 };

static inline F add(F a, F b) { F t = a+b; return t >= P ? t-P : t; }
static inline F sub(F a, F b) { return a >= b ? a-b : a+P-b; }

// Same reduction as fp61MulExec, with native wide integer multiplication.
// 127 * 2^54 = -1 mod P. All arguments and results are canonical residues.
static inline F mul(F a, F b) {
    const F mask = (UINT64_C(1)<<54)-1;
    __uint128_t t = (__uint128_t)a*b;
    F x0 = (F)t & mask, x1 = (F)(t >> 54) & mask, x2 = (F)(t >> 108);
    F y1 = ((x2%127)<<54) + x1;
    return sub(sub(x0 + ((y1%127)<<54), y1/127), (x2/127)<<54);
}

static inline F twice(F a) { return add(a,a); }
static inline F lerp(F a, F b, F c) { return add(a,mul(sub(b,a),c)); }

static uint64_t next(uint64_t *s) {
    *s ^= *s << 13;
    *s ^= *s >> 7;
    *s ^= *s << 17;
    return *s;
}

static void *allocate(size_t bytes) {
    void *p = malloc(bytes);
    if (!p) { perror("malloc"); exit(1); }
    return p;
}

// Count heap payload only, independently of allocator rounding and physical RSS.
// Q is allocated just once. The two split tables can overlap in time.
static size_t q_bytes, eq_bytes, eq_peak, live_peak;

static F *table(size_t count, int is_eq) {
    size_t bytes = count*sizeof(F);
    F *p = allocate(bytes);
    if (is_eq) eq_bytes += bytes;
    else q_bytes += bytes;
    if (eq_bytes > eq_peak) eq_peak = eq_bytes;
    if (q_bytes + eq_bytes > live_peak) live_peak = q_bytes + eq_bytes;
    return p;
}

static void free_eq(F *p, size_t count) {
    free(p);
    eq_bytes -= count*sizeof(F);
}

// Build both children from a single product, one multiplication per internal node.
static F *eq_table(const F *w, unsigned m) {
    F *t = table((size_t)1 << m,1);
    t[0] = 1;
    for (unsigned j = 0; j < m; ++j) {
        size_t half = (size_t)1 << j;
        for (size_t i = 0; i < half; ++i) {
            F hi = mul(t[i],w[j]);
            t[i+half] = hi;
            t[i] = sub(t[i],hi);
        }
    }
    return t;
}

typedef struct { F bin[7]; } Bins;

static inline void deposit(Bins *b, unsigned nib, F wt) {
    unsigned mag = nib & 7;
    if (mag) {
        F *slot = &b->bin[mag-1];
        // Select the sign without branching. P represents -0 here.
        // add reduces once, which suffices even for (P-1)+P.
        const F signed_wt[2] = {wt,P-wt};
        *slot = add(*slot,signed_wt[nib>>3]);
    }
}

// Doubled E2M1 magnitudes. Factor the 3, 6 and 12 terms together.
static inline F combine(const Bins *b) {
    const F *v = b->bin;
    F a = add(v[0],twice(add(v[1],twice(add(v[3],twice(v[5]))))));
    F t = add(v[2],twice(add(v[4],twice(v[6]))));
    return add(a,add(t,twice(t)));
}

static void fold(F *q, size_t half, F challenge) {
    for (size_t i = 0; i < half; ++i)
        q[i] = lerp(q[2*i],q[2*i+1],challenge);
}

// For each low prefix b, compute sum_h eq(w_suffix,h) Q(h,b).
// The inner row scans consecutive bytes, updating one histogram per prefix.
// Each entire round reads exactly N/2 packed bytes.
static void packed_round(const uint8_t *packed, const F *w, const F *c,
                         unsigned m, unsigned j, F ends[2]) {
    unsigned suffix = m-j-1, r = (suffix+1)/2;
    size_t rows = (size_t)1 << (suffix-r), cols = (size_t)1 << r;
    size_t width = (size_t)2 << j;
    F *right = eq_table(w+j+1,r), *left = eq_table(w+j+1+r,suffix-r);
    F totals[1 << MAX_K] = {0};
    for (size_t i = 0; i < rows; ++i) {
        Bins bins[1 << MAX_K];
        memset(bins,0,width*sizeof(Bins));
        for (size_t h = 0; h < cols; ++h) {
            F wt = right[h];
            for (size_t b = 0; b < width; b += 2) {
                unsigned byte = *packed++;
                deposit(&bins[b],byte&15,wt);
                deposit(&bins[b+1],byte>>4,wt);
            }
        }
        for (size_t b = 0; b < width; ++b)
            totals[b] = add(totals[b],mul(left[i],combine(&bins[b])));
    }
    free_eq(left,rows);
    free_eq(right,cols);
    for (unsigned i = 0; i < j; ++i) fold(totals,width>>(i+1),c[i]);
    ends[0] = totals[0];
    ends[1] = totals[1];
}

// First materialization after k challenges. This is also one sequential pass.
static F *continuation(const uint8_t *packed, const F *c, unsigned m, unsigned k) {
    size_t n = (size_t)1 << (m-k);
    F *q = table(n,0), *weight = eq_table(c,k);
    for (size_t i = 0; i < n; ++i) {
        Bins b = {0};
        for (size_t j = 0; j < ((size_t)1<<k); j += 2) {
            unsigned byte = *packed++;
            deposit(&b,byte&15,weight[j]);
            deposit(&b,byte>>4,weight[j+1]);
        }
        q[i] = combine(&b);
    }
    free_eq(weight,(size_t)1 << k);
    return q;
}

static F *unpack(const uint8_t *packed, unsigned m) {
    static const F palette[16] = {
        0,1,2,3,4,6,8,12, 0,P-1,P-2,P-3,P-4,P-6,P-8,P-12
    };
    size_t n = (size_t)1 << m;
    F *q = table(n,0);
    for (size_t i = 0; i < n; ++i)
        q[i] = palette[(packed[i/2] >> (4*(i&1))) & 15];
    return q;
}

static void dense_round(const F *q, const F *suffix, unsigned bits, F ends[2]) {
    size_t half = (size_t)1 << bits;
    F *eq = eq_table(suffix,bits);
    F a = 0, b = 0;
    for (size_t i = 0; i < half; ++i) {
        a = add(a,mul(q[2*i],eq[i]));
        b = add(b,mul(q[2*i+1],eq[i]));
    }
    free_eq(eq,half);
    ends[0] = a;
    ends[1] = b;
}

static void prove(const uint8_t *packed, const F *w, const F *c, unsigned m, unsigned k) {
    F gamma = 1;
    F *q = k ? NULL : unpack(packed,m);
    for (unsigned j = 0; j < m; ++j) {
        F end[2];
        if (j < k) packed_round(packed,w,c,m,j,end);
        else dense_round(q,w+j+1,m-j-1,end);

        // gamma * ((1-w_j) + (2w_j-1)t) * (end[0] + (end[1]-end[0])t)
        F a = mul(gamma,sub(1,w[j])), b = mul(gamma,sub(twice(w[j]),1));
        F d = sub(end[1],end[0]);
        printf("%"PRIu64" %"PRIu64" %"PRIu64"\n",
               mul(a,end[0]),add(mul(b,end[0]),mul(a,d)),mul(b,d));

        gamma = add(a,mul(b,c[j]));
        if (j >= k) fold(q,(size_t)1 << (m-j-1),c[j]);
        else if (j+1 == k) q = continuation(packed,c,m,k);
    }
    printf("%"PRIu64"\n",mul(gamma,q[0]));
    free(q);
}

int main(int argc, char **argv) {
    unsigned m, k;
    uint64_t seed;
    if (argc != 4 || sscanf(argv[1],"%u",&m) != 1 || sscanf(argv[2],"%u",&k) != 1 ||
        sscanf(argv[3],"%"SCNu64,&seed) != 1 || m > MAX_M || k > MAX_K || k > m) {
        fprintf(stderr,"usage: %s m[0..25] k[0..min(m,5)] seed\n",argv[0]);
        return 2;
    }
    F w[MAX_M], c[MAX_M];
    size_t nbytes = (((size_t)1<<m)+1)/2;
    uint8_t *packed = allocate(nbytes);
    for (size_t i = 0; i < nbytes; ++i) packed[i] = (uint8_t)next(&seed);
    for (unsigned j = 0; j < m; ++j) w[j] = next(&seed)%P;
    for (unsigned j = 0; j < m; ++j) c[j] = next(&seed)%P;
    prove(packed,w,c,m,k);
    if (eq_bytes) abort();
    fprintf(stderr,"HEAP %zu %zu %zu\n",q_bytes,eq_peak,live_peak);
    free(packed);
    return 0;
}
