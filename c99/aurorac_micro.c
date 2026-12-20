/*
 * aurorac_micro.c — Standalone Zero-GC C99 Micro-Kernel Verifier for AURM v2 Bundles
 *
 * Copyright (c) 2026. Released under AGPL-3.0.
 * Fixed-capacity storage. Wire framing follows Aurora.MicroKernel.AuroracMicro.
 */

#include <stdint.h>
#include <stddef.h>
#include <fcntl.h>
#include <unistd.h>
#include <errno.h>
#include <string.h>

#define AURM_MAGIC            0x4D525541u /* "AURM" little-endian */
#define AURM_VERSION          2u
#define AURM_MAX_ARENA_BYTES  153600u     /* 150 KiB hard SpaceBank ceiling */

#define MAX_INPUT_BYTES       16384u
#define MAX_CAM_NODES         256u
#define MAX_ENV_ENTRIES       64u
#define MAX_CONV_STEPS        256u
#define MAX_GNODES            256u
#define MAX_GCHILDREN         2048u
#define MAX_RULES             32u
#define MAX_RULE_PREMS        256u
#define MAX_SCHEMAS           256u
#define MAX_SCHILDREN         512u
#define MAX_DERIV_STEPS       256u
#define MAX_BINDS_PER_STEP    16u
#define MAX_ARITY             8u
#define MAX_SCHEMA_DEPTH      16u

/* ArenaNode24 tag 0 is a variable. Tags 1..24 are AuroraOp.tag5. */
#define CAM_BVAR     0u
#define CAM_CUT      12u
#define CAM_CONST    13u
#define CAM_PRIM     14u
#define MAX_EDGES    2048u
#define POLY_CAP     1024u
#define MAX_DEGREE   16u

/* ConvTape opcodes */
#define OP_REFL               0u
#define OP_SYMM               1u
#define OP_TRANS              2u
#define OP_PRIM64_BIN         3u
#define OP_DELTA_UNFOLD       4u
#define OP_BETA_CUT           5u
#define OP_SWEEP_CONG         6u
#define OP_NORM_EVAL          7u
#define OP_CONG_KIDS          8u
#define OP_NORM_POLY_EQ       9u

/* SchemaTerm tags */
#define SCH_MVAR              0u
#define SCH_SYM               1u

typedef struct {
    uint64_t value;    /* variable, symbol id, literal or binary opcode */
    uint16_t header, bytes, off;
    uint8_t tag, kind, arity, opaque, marker;
} CamNode;

static uint16_t g_child[MAX_EDGES];
static uint64_t g_scope[MAX_EDGES];
static uint16_t g_edges;

typedef struct {
    uint32_t sym_id;
    uint16_t body_h;
    uint8_t  env_sealed;
    uint8_t  unfold_allowed;
} EnvEntry;

typedef struct {
    uint32_t sym_tag;
    uint16_t child_off;
    uint8_t  arity;
    uint8_t  pad;
} GNode;

typedef struct {
    uint32_t sym_tag;
    uint16_t var_or_off;
    uint8_t  kind;
    uint8_t  arity;
} SchemaNode;

typedef struct {
    uint32_t rule_id;
    uint16_t lob_cost;
    uint16_t prem_off;
    uint16_t concl_s;
    uint8_t  min_trust;
    uint8_t  prem_cnt;
} RuleEntry;

typedef struct {
    uint16_t var_id;
    uint16_t ground_h;
} HandleBind;

/* Static SpaceBank arena */
static uint8_t    g_input[MAX_INPUT_BYTES];
static CamNode    g_cam[MAX_CAM_NODES];
static EnvEntry   g_env[MAX_ENV_ENTRIES];
static uint16_t   g_conv_lhs[MAX_CONV_STEPS];
static uint16_t   g_conv_rhs[MAX_CONV_STEPS];
static uint16_t   g_uf[MAX_CAM_NODES];
static GNode      g_gnodes[MAX_GNODES];
static uint16_t   g_gchildren[MAX_GCHILDREN];
static RuleEntry  g_rules[MAX_RULES];
static uint16_t   g_rule_prems[MAX_RULE_PREMS];
static SchemaNode g_schemas[MAX_SCHEMAS];
static uint16_t   g_schildren[MAX_SCHILDREN];
static uint16_t   g_deriv_concl[MAX_DERIV_STEPS];

typedef struct {
    const uint8_t *buf;
    size_t         len;
    size_t         pos;
} Reader;

static int rd_u8(Reader *r, uint8_t *out) {
    if (r->pos + 1u > r->len) return 0;
    *out = r->buf[r->pos++];
    return 1;
}

static int rd_u16(Reader *r, uint16_t *out) {
    if (r->pos + 2u > r->len) return 0;
    *out = (uint16_t)((uint16_t)r->buf[r->pos] |
                      ((uint16_t)r->buf[r->pos + 1u] << 8));
    r->pos += 2u;
    return 1;
}

static int rd_u32(Reader *r, uint32_t *out) {
    if (r->pos + 4u > r->len) return 0;
    *out = (uint32_t)r->buf[r->pos] |
           ((uint32_t)r->buf[r->pos + 1u] << 8) |
           ((uint32_t)r->buf[r->pos + 2u] << 16) |
           ((uint32_t)r->buf[r->pos + 3u] << 24);
    r->pos += 4u;
    return 1;
}

static int rd_u64(Reader *r, uint64_t *out) {
    uint32_t lo = 0, hi = 0;
    if (!rd_u32(r, &lo) || !rd_u32(r, &hi)) return 0;
    *out = (uint64_t)lo | ((uint64_t)hi << 32);
    return 1;
}

static int rd_word(Reader *r, uint64_t *out) {
    uint8_t x;
    if (!rd_u8(r, &x)) return 0;
    if (x == 255u) return rd_u64(r, out) && *out >= 255u;
    *out = x;
    return 1;
}

static uint16_t child(const CamNode *nd, unsigned k) {
    return g_child[nd->off + k];
}

/* Headers include the canonical field sequence, weight, hidden flag and arity.
 * Scopes are uniquely determined by those fields and checked on input. */
static int same_head(const CamNode *a, const CamNode *b) {
    return a->bytes == b->bytes &&
           !memcmp(g_input + a->header, g_input + b->header, a->bytes);
}

static int cam_node_equal(const CamNode *a, const CamNode *b) {
    return same_head(a, b) &&
           !memcmp(g_child + a->off, g_child + b->off, a->arity * sizeof(uint16_t));
}

static int lit_node(const CamNode *nd) {
    return !nd->opaque && nd->tag == CAM_PRIM && nd->kind == 1u;
}

static int bin_node(const CamNode *nd) {
    return !nd->opaque && nd->tag == CAM_PRIM && nd->kind == 2u;
}

/* Inverse of AuroraOp.fields with exact field counts and operator valences.
 * No valid arity exceeds 255, so a frame has at most 257 fields. */
static int parse_cam(Reader *r, uint16_t i) {
    CamNode *nd = &g_cam[i];
    uint16_t n;
    uint64_t f[257] = {0}, weight;
    uint8_t hidden;
    unsigned k;
    nd->header = (uint16_t)r->pos;
    if (!rd_u16(r, &n) || !n || n > 257u) return 0;
    for (k = 0; k < n; ++k)
        if (!rd_word(r, &f[k])) return 0;
    if (f[0] > 24u || !rd_word(r, &weight) || !rd_u8(r, &hidden) ||
        hidden > 1u || !rd_u8(r, &nd->arity)) return 0;
    nd->bytes = (uint16_t)(r->pos - nd->header);
    nd->tag = (uint8_t)f[0];
    nd->value = f[1];
    nd->opaque = nd->tag >= 16u || weight != 1u || hidden;
    nd->marker = 0;
    nd->off = g_edges;
    unsigned ar = nd->arity;
    if (g_edges + ar > MAX_EDGES) return 0;
    switch (nd->tag) {
    case 0: if (n != 2 || ar || weight != 1) return 0; break;
    case 1: if (n != 3 || ar || f[2] > 1) return 0; break;
    case 2: if (n != 1 || ar != 3) return 0; break;
    case 3: if (n != 2 || ar != f[1]) return 0; break;
    case 4: case 5: case 7: if (n != 3 || ar != f[2]) return 0; break;
    case 6: if (n < 2 || ar != n || f[1] < 1 || f[1] > 4) return 0; break;
    case 8: if (ar + 1 != n) return 0; break;
    case 9: if (n != 3 || !ar || ar - 1 != f[2]) return 0; break;
    case 10:
        if (n != 2 || f[1] < 1 || f[1] > 4 || ar != (f[1] <= 2 ? 2u : 1u)) return 0;
        break;
    case 11: if (n != 2 || ar != 1 || f[1] < 1 || f[1] > 10) return 0; break;
    case 12: if (n != 2 || ar != 3 || f[1] < 1 || f[1] > 4) return 0; break;
    case 13: if (n != 4 || ar || f[2] > 1 || !f[3] || f[3] > 4) return 0; break;
    case 14:
        if (n != 3) return 0;
        if (f[1] == 1 && !ar) nd->value = f[2];
        else if (f[1] == 2 && ar == 2 && f[2] && f[2] <= 5) nd->value = f[2] - 1;
        else return 0;
        nd->kind = (uint8_t)f[1];
        break;
    case 15: if (n != 2 || ar != 2) return 0; break;
    case 16: if (n != 2 || ar) return 0; break;
    case 17: if (n != 3 || ar != 2) return 0; break;
    case 18: if (n != 4 || ar != 2 || f[1] > 255 || f[3] > 1) return 0; break;
    case 19: if (n != 3 || ar != 1 || !f[1] || f[1] > 6) return 0; break;
    case 20:
        if (n != 4 || ar != 2 || !f[1] || f[1] > 6 || !f[2] || f[2] > 6) return 0;
        break;
    case 21: if (n != 2 || ar != 3 || f[1] > 1) return 0; break;
    case 22: if (n != 3 || ar != 3) return 0; break;
    case 23: if (n < 2 || f[1] > 1 || ar != n - 1u + f[1]) return 0; break;
    case 24: if (n != 5 || f[4] > 1 || ar != (f[4] ? 3u : 1u)) return 0; break;
    default: return 0;
    }
    for (k = 0; k < ar; ++k) {
        uint64_t scope = 0;
        switch (nd->tag) {
        case 6: scope = k < 2 ? k : f[k]; break;
        case 8: scope = f[k + 1]; break;
        case 12: scope = k == 2; break;
        case 17: case 18: case 22: scope = k != 0; break;
        case 19: scope = 1; break;
        case 20: scope = k == 1 ? 2 : 0; break;
        case 24: scope = k == 2 ? 2 : 0; break;
        default: break;
        }
        if (!rd_word(r, &g_scope[g_edges]) || g_scope[g_edges] != scope ||
            !rd_u16(r, &g_child[g_edges]) || g_child[g_edges] >= i) return 0;
        if (nd->opaque && scope) nd->marker = 1;
        ++g_edges;
    }
    for (k = 0; k < i; ++k)
        if (cam_node_equal(&g_cam[k], nd)) return 0;
    return 1;
}

static uint64_t eval_bin_prim64(uint8_t op, uint64_t a, uint64_t b) {
    switch (op) {
        case 0u: return a + b;
        case 1u: return a - b;
        case 2u: return a * b;
        case 3u: return a ^ b;
        case 4u: return a & b;
        default: return 0u;
    }
}

static uint16_t uf_find(uint16_t n, uint16_t x) {
    uint16_t fuel = n;
    while (fuel > 0u) {
        uint16_t p = g_uf[x];
        if (p == x) return x;
        x = p;
        fuel--;
    }
    return x;
}

static void uf_union(uint16_t n, uint16_t x, uint16_t y) {
    uint16_t rx = uf_find(n, x);
    uint16_t ry = uf_find(n, y);
    if (rx != ry && rx < n && ry < n) {
        g_uf[rx] = ry;
    }
}

/* Like abtCongUnderUF: root hits are sufficient, then recurse by scope.
 * Strictly decreasing child handles bound the recursion. */
static int congruent(uint16_t n, uint16_t x, uint16_t y) {
    const CamNode *a = &g_cam[x], *b = &g_cam[y];
    if (uf_find(n, x) == uf_find(n, y)) return 1;
    if (!same_head(a, b)) return 0;
    for (unsigned k = 0; k < a->arity; ++k)
        if (!congruent(n, child(a, k), child(b, k))) return 0;
    return 1;
}

static int check_sweep_cong(uint16_t n, uint16_t count, uint16_t x, uint16_t y) {
    uint16_t i, j;
    for (i = 0; i < n; ++i) g_uf[i] = i;
    for (i = 0; i < count; ++i) uf_union(n, g_conv_lhs[i], g_conv_rhs[i]);
    if (congruent(n, x, y)) return 1;
    for (i = 0; i < n; ++i)
        for (j = i; j > 0; --j)
            if (congruent(n, j - 1, i)) {
                uf_union(n, i, j - 1);
                break;
            }
    return congruent(n, x, y);
}

static int check_kids(Reader *r, uint16_t i, const CamNode *a, const CamNode *b) {
    uint16_t count, slot;
    if ((!a->opaque && a->tag == CAM_BVAR) || !same_head(a, b) ||
        !rd_u16(r, &count) || count != a->arity + a->marker) return 0;
    if (a->marker) {
        /* The first arm of a scoped extension is the closed zero marker. */
        if (!rd_u16(r, &slot) || slot >= i) return 0;
        const CamNode *z = &g_cam[g_conv_lhs[slot]];
        if (!lit_node(z) || z->value || g_conv_lhs[slot] != g_conv_rhs[slot]) return 0;
    }
    for (unsigned k = 0; k < a->arity; ++k)
        if (!rd_u16(r, &slot) || slot >= i ||
            g_conv_lhs[slot] != child(a, k) || g_conv_rhs[slot] != child(b, k)) return 0;
    return 1;
}

static int eval_prim64_node(uint16_t h, uint16_t fuel, uint64_t *out) {
    const CamNode *nd = &g_cam[h];
    if (!fuel) return 0;
    if (lit_node(nd)) {
        *out = nd->value;
        return 1;
    }
    if (!bin_node(nd)) return 0;
    uint64_t a, b;
    if (!eval_prim64_node(child(nd, 0), fuel - 1, &a) ||
        !eval_prim64_node(child(nd, 1), fuel - 1, &b)) return 0;
    *out = eval_bin_prim64((uint8_t)nd->value, a, b);
    return 1;
}

/* One traversal handles substitution and capture-avoiding lifting. Any
 * depth above UINT64_MAX encloses every representable variable. */
static int subst_eq(uint16_t target, uint16_t src, uint16_t prod,
                    uint64_t depth, uint64_t lift, int shifting) {
    const CamNode *t = &g_cam[target], *s = &g_cam[src];
    if (s->tag == CAM_BVAR && !s->opaque) {
        uint64_t v = s->value;
        if (!shifting && v == depth) return subst_eq(target, prod, prod, 0, depth, 1);
        if (t->tag != CAM_BVAR || t->opaque) return 0;
        if (v < depth) return t->value == v;
        if (!shifting) return t->value == v - 1;
        return v <= UINT64_MAX - lift && t->value == v + lift;
    }
    if (!same_head(t, s)) return 0;
    for (unsigned k = 0; k < s->arity; ++k) {
        uint64_t d = g_scope[s->off + k];
        uint16_t x = child(t, k), y = child(s, k);
        if (depth > UINT64_MAX - d) {
            if (x != y) return 0;
        } else if (!subst_eq(x, y, prod, depth + d, lift, shifting)) return 0;
    }
    return 1;
}

/* Normal forms are contiguous slices of a fixed pool. Coefficients wrap
 * modulo 2^64. Atom numbers are collision-resolved CAM handles (0..255). */
typedef struct {
    uint64_t coeff;
    uint8_t degree, atoms[MAX_DEGREE];
} Term;
typedef struct { uint16_t off, len; } Poly;
static Term g_terms[POLY_CAP];
static Poly g_poly[MAX_CAM_NODES];
static uint8_t g_need[MAX_CAM_NODES];

static int mono_cmp(const Term *a, const Term *b) {
    unsigned n = a->degree < b->degree ? a->degree : b->degree;
    int c = memcmp(a->atoms, b->atoms, n);
    return c ? c : (int)a->degree - (int)b->degree;
}

/* Bounds checked for the entire unmerged result before insertion. */
static void add_term(Poly *p, Term t) {
    if (!t.coeff) return;
    Term *base = g_terms + p->off;
    unsigned j = 0;
    while (j < p->len && mono_cmp(&base[j], &t) < 0) ++j;
    if (j < p->len && !mono_cmp(&base[j], &t)) {
        base[j].coeff += t.coeff;
        if (!base[j].coeff) {
            --p->len;
            memmove(base + j, base + j + 1, (p->len - j) * sizeof(Term));
        }
    } else {
        memmove(base + j + 1, base + j, (p->len - j) * sizeof(Term));
        base[j] = t;
        ++p->len;
    }
}

static int combine(Poly *p, Poly x, Poly y, unsigned op) {
    unsigned count = op == 2 ? (unsigned)x.len * y.len : (unsigned)x.len + y.len;
    if (p->off + count > POLY_CAP) return 0;
    if (op != 2) {
        for (unsigned i = 0; i < x.len; ++i) add_term(p, g_terms[x.off + i]);
        for (unsigned j = 0; j < y.len; ++j) {
            Term t = g_terms[y.off + j];
            if (op == 1) t.coeff = 0 - t.coeff;
            add_term(p, t);
        }
        return 1;
    }
    for (unsigned i = 0; i < x.len; ++i) {
        const Term *a = &g_terms[x.off + i];
        for (unsigned j = 0; j < y.len; ++j) {
            const Term *b = &g_terms[y.off + j];
            if (a->degree + b->degree > MAX_DEGREE) return 0;
            Term t = {a->coeff * b->coeff, 0, {0}};
            unsigned u = 0, v = 0;
            while (u < a->degree || v < b->degree)
                t.atoms[t.degree++] =
                    (v == b->degree || (u < a->degree && a->atoms[u] <= b->atoms[v]))
                    ? a->atoms[u++] : b->atoms[v++];
            add_term(p, t);
        }
    }
    return 1;
}

static int check_poly(uint16_t n, uint16_t l, uint16_t r) {
    memset(g_need, 0, n);
    g_need[l] = g_need[r] = 1;
    for (unsigned i = n; i-- > 0;) {
        const CamNode *nd = &g_cam[i];
        if (g_need[i] && bin_node(nd) && nd->value <= 2)
            g_need[child(nd, 0)] = g_need[child(nd, 1)] = 1;
    }
    uint16_t used = 0;
    for (unsigned i = 0; i < n; ++i) {
        if (!g_need[i]) continue;
        if (used == POLY_CAP) return 0;
        const CamNode *nd = &g_cam[i];
        Poly *p = &g_poly[i];
        p->off = used;
        p->len = 0;
        if (bin_node(nd) && nd->value <= 2) {
            if (!combine(p, g_poly[child(nd, 0)], g_poly[child(nd, 1)], (unsigned)nd->value))
                return 0;
        } else if (lit_node(nd)) {
            add_term(p, (Term){nd->value, 0, {0}});
        } else {
            add_term(p, (Term){1, 1, {(uint8_t)i}});
        }
        used += p->len;
    }
    Poly x = g_poly[l], y = g_poly[r];
    if (x.len != y.len) return 0;
    for (unsigned i = 0; i < x.len; ++i) {
        Term *a = &g_terms[x.off + i], *b = &g_terms[y.off + i];
        if (a->coeff != b->coeff || mono_cmp(a, b)) return 0;
    }
    return 1;
}

static int parse_schema_term(Reader *r, uint16_t *schema_cnt, uint16_t *schild_cnt,
                             uint8_t depth, uint16_t *out_idx) {
    uint8_t kind = 0u;
    if (depth == 0u || !rd_u8(r, &kind)) return 0;
    if (*schema_cnt >= MAX_SCHEMAS) return 0;
    uint16_t idx = (*schema_cnt)++;
    SchemaNode *sn = &g_schemas[idx];
    memset(sn, 0, sizeof(*sn));
    sn->kind = kind;
    if (kind == SCH_MVAR) {
        uint16_t v = 0u;
        if (!rd_u16(r, &v)) return 0;
        sn->var_or_off = v;
        *out_idx = idx;
        return 1;
    } else if (kind == SCH_SYM) {
        uint32_t tag = 0u;
        uint8_t arity = 0u;
        uint16_t tmp_kids[MAX_ARITY];
        uint8_t k;
        if (!rd_u32(r, &tag) || !rd_u8(r, &arity) || arity > MAX_ARITY) return 0;
        for (k = 0u; k < arity; k++) {
            if (!parse_schema_term(r, schema_cnt, schild_cnt, (uint8_t)(depth - 1u), &tmp_kids[k])) {
                return 0;
            }
        }
        if ((uint32_t)(*schild_cnt) + (uint32_t)arity > MAX_SCHILDREN) return 0;
        sn->sym_tag = tag;
        sn->arity = arity;
        sn->var_or_off = *schild_cnt;
        for (k = 0u; k < arity; k++) {
            g_schildren[(*schild_cnt)++] = tmp_kids[k];
        }
        *out_idx = idx;
        return 1;
    }
    return 0;
}

static int lookup_bind(const HandleBind *binds, uint8_t bind_cnt, uint16_t var_id, uint16_t *out_h) {
    uint8_t i;
    for (i = 0u; i < bind_cnt; i++) {
        if (binds[i].var_id == var_id) {
            *out_h = binds[i].ground_h;
            return 1;
        }
    }
    return 0;
}

static int match_schema_handle(uint16_t gnode_cnt, const HandleBind *binds, uint8_t bind_cnt,
                               uint16_t schema_idx, uint16_t gh, uint8_t depth) {
    if (depth == 0u || gh >= gnode_cnt) return 0;
    const SchemaNode *sn = &g_schemas[schema_idx];
    if (sn->kind == SCH_MVAR) {
        uint16_t bound_h = 0u;
        if (!lookup_bind(binds, bind_cnt, sn->var_or_off, &bound_h)) return 0;
        return bound_h == gh;
    } else if (sn->kind == SCH_SYM) {
        const GNode *gn = &g_gnodes[gh];
        uint8_t k;
        if (gn->sym_tag != sn->sym_tag || gn->arity != sn->arity) return 0;
        for (k = 0u; k < sn->arity; k++) {
            uint16_t ch = g_gchildren[gn->child_off + k];
            uint16_t sc = g_schildren[sn->var_or_off + k];
            if (ch >= gh) return 0;
            if (!match_schema_handle(gnode_cnt, binds, bind_cnt, sc, ch, (uint8_t)(depth - 1u))) {
                return 0;
            }
        }
        return 1;
    }
    return 0;
}

static int verify_aurm_bundle(const uint8_t *buf, size_t len) {
    Reader r;
    r.buf = buf;
    r.len = len;
    r.pos = 0u;

    /* 1. Header (20 bytes) */
    uint32_t magic = 0u, max_arena_bytes = 0u, lob_budget = 0u, reserved = 0u;
    uint16_t version = 0u;
    uint8_t max_trust = 0u, flags = 0u;
    if (!rd_u32(&r, &magic) || !rd_u16(&r, &version) ||
        !rd_u8(&r, &max_trust) || !rd_u8(&r, &flags) ||
        !rd_u32(&r, &max_arena_bytes) || !rd_u32(&r, &lob_budget) ||
        !rd_u32(&r, &reserved)) {
        return 0;
    }
    if (magic != AURM_MAGIC || version != AURM_VERSION ||
        max_trust > 4u || flags != 0u || reserved != 0u ||
        max_arena_bytes > AURM_MAX_ARENA_BYTES) {
        return 0;
    }

    /* 2. Flat CamArena */
    uint16_t cam_cnt = 0u, i = 0u, j = 0u;
    if (!rd_u16(&r, &cam_cnt) || cam_cnt > MAX_CAM_NODES) return 0;
    g_edges = 0;
    for (i = 0; i < cam_cnt; ++i)
        if (!parse_cam(&r, i)) return 0;

    /* 3. Authoritative GlobalEnv + UnfoldSet */
    uint16_t env_cnt = 0u;
    if (!rd_u16(&r, &env_cnt) || env_cnt > MAX_ENV_ENTRIES) return 0;
    for (i = 0u; i < env_cnt; i++) {
        EnvEntry *e = &g_env[i];
        if (!rd_u32(&r, &e->sym_id) || !rd_u16(&r, &e->body_h) ||
            !rd_u8(&r, &e->env_sealed) || !rd_u8(&r, &e->unfold_allowed)) {
            return 0;
        }
        if (e->body_h >= cam_cnt || e->env_sealed > 1u || e->unfold_allowed > 1u) return 0;
        for (j = 0u; j < i; j++) {
            if (g_env[j].sym_id == e->sym_id) return 0;
        }
    }

    /* 4. ConvTape */
    uint32_t poly_charge = 0;
    uint16_t conv_cnt = 0u, target_lhs = 0u, target_rhs = 0u;
    if (!rd_u16(&r, &conv_cnt) || !rd_u16(&r, &target_lhs) || !rd_u16(&r, &target_rhs)) return 0;
    if (conv_cnt == 0u || conv_cnt > MAX_CONV_STEPS ||
        target_lhs >= cam_cnt || target_rhs >= cam_cnt) {
        return 0;
    }

    for (i = 0u; i < conv_cnt; i++) {
        uint8_t op = 0u;
        if (!rd_u8(&r, &op)) return 0;
        if (op == OP_REFL) {
            uint16_t h = 0u;
            if (!rd_u16(&r, &h) || h >= cam_cnt) return 0;
            g_conv_lhs[i] = h;
            g_conv_rhs[i] = h;
        } else if (op == OP_SYMM) {
            uint16_t prev = 0u;
            if (!rd_u16(&r, &prev) || prev >= i) return 0;
            g_conv_lhs[i] = g_conv_rhs[prev];
            g_conv_rhs[i] = g_conv_lhs[prev];
        } else if (op == OP_TRANS) {
            uint16_t lidx = 0u, ridx = 0u;
            if (!rd_u16(&r, &lidx) || !rd_u16(&r, &ridx) || lidx >= i || ridx >= i) return 0;
            if (g_conv_rhs[lidx] != g_conv_lhs[ridx]) return 0;
            g_conv_lhs[i] = g_conv_lhs[lidx];
            g_conv_rhs[i] = g_conv_rhs[ridx];
        } else if (op == OP_PRIM64_BIN) {
            uint8_t bop = 0u;
            uint16_t lh = 0u, rh = 0u;
            if (!rd_u8(&r, &bop) || !rd_u16(&r, &lh) || !rd_u16(&r, &rh)) return 0;
            if (bop > 4u || lh >= cam_cnt || rh >= cam_cnt) return 0;
            const CamNode *ln = &g_cam[lh];
            const CamNode *rn = &g_cam[rh];
            if (!bin_node(ln) || ln->value != bop || !lit_node(rn)) return 0;
            const CamNode *a = &g_cam[child(ln, 0)];
            const CamNode *b = &g_cam[child(ln, 1)];
            if (!lit_node(a) || !lit_node(b)) return 0;
            if (rn->value != eval_bin_prim64(bop, a->value, b->value)) return 0;
            g_conv_lhs[i] = lh;
            g_conv_rhs[i] = rh;
        } else if (op == OP_DELTA_UNFOLD) {
            uint16_t lh = 0u, rh = 0u;
            int found = 0;
            if (!rd_u16(&r, &lh) || !rd_u16(&r, &rh) || lh >= cam_cnt || rh >= cam_cnt) return 0;
            const CamNode *ln = &g_cam[lh];
            if (ln->opaque || ln->tag != CAM_CONST) return 0;
            for (j = 0u; j < env_cnt; j++) {
                if (g_env[j].sym_id == ln->value) {
                    /* Authoritative environment-owned seal check (ignores the call-site flag) */
                    if (g_env[j].env_sealed != 0u && g_env[j].unfold_allowed == 0u) return 0;
                    if (g_env[j].body_h != rh) return 0;
                    found = 1;
                    break;
                }
            }
            if (!found) return 0;
            g_conv_lhs[i] = lh;
            g_conv_rhs[i] = rh;
        } else if (op == OP_BETA_CUT) {
            uint16_t lh = 0u, rh = 0u;
            if (!rd_u16(&r, &lh) || !rd_u16(&r, &rh) || lh >= cam_cnt || rh >= cam_cnt) return 0;
            const CamNode *ln = &g_cam[lh];
            if (ln->opaque || ln->tag != CAM_CUT) return 0;
            if (!subst_eq(rh, child(ln, 2), child(ln, 0), 0, 0, 0)) return 0;
            g_conv_lhs[i] = lh;
            g_conv_rhs[i] = rh;
        } else if (op == OP_CONG_KIDS || op == OP_NORM_POLY_EQ) {
            uint16_t lh, rh;
            if (!rd_u16(&r, &lh) || !rd_u16(&r, &rh) || lh >= cam_cnt || rh >= cam_cnt) return 0;
            if (op == OP_CONG_KIDS) {
                if (!check_kids(&r, i, &g_cam[lh], &g_cam[rh])) return 0;
            } else {
                poly_charge = 32768;
                if (!check_poly(cam_cnt, lh, rh)) return 0;
            }
            g_conv_lhs[i] = lh;
            g_conv_rhs[i] = rh;
        } else if (op == OP_SWEEP_CONG) {
            uint16_t lh = 0u, rh = 0u;
            if (!rd_u16(&r, &lh) || !rd_u16(&r, &rh) || lh >= cam_cnt || rh >= cam_cnt) return 0;
            if (!check_sweep_cong(cam_cnt, i, lh, rh)) return 0;
            g_conv_lhs[i] = lh;
            g_conv_rhs[i] = rh;
        } else if (op == OP_NORM_EVAL) {
            uint16_t lh = 0u, rh = 0u, fuel = 0u;
            uint64_t vl = 0u, vr = 0u;
            if (!rd_u16(&r, &lh) || !rd_u16(&r, &rh) || !rd_u16(&r, &fuel)) return 0;
            if (lh >= cam_cnt || rh >= cam_cnt) return 0;
            if (!eval_prim64_node(lh, fuel, &vl) || !eval_prim64_node(rh, fuel, &vr)) return 0;
            if (vl != vr) return 0;
            g_conv_lhs[i] = lh;
            g_conv_rhs[i] = rh;
        } else {
            return 0;
        }
    }
    if (g_conv_lhs[conv_cnt - 1u] != target_lhs || g_conv_rhs[conv_cnt - 1u] != target_rhs) {
        return 0;
    }

    /* 5. GroundArena */
    uint16_t gnode_cnt = 0u, gchild_cnt = 0u;
    if (!rd_u16(&r, &gnode_cnt) || gnode_cnt > MAX_GNODES) return 0;
    for (i = 0u; i < gnode_cnt; i++) {
        GNode *gn = &g_gnodes[i];
        uint8_t k;
        if (!rd_u32(&r, &gn->sym_tag) || !rd_u8(&r, &gn->arity) || gn->arity > MAX_ARITY) return 0;
        if ((uint32_t)gchild_cnt + (uint32_t)gn->arity > MAX_GCHILDREN) return 0;
        gn->child_off = gchild_cnt;
        for (k = 0u; k < gn->arity; k++) {
            uint16_t ch = 0u;
            if (!rd_u16(&r, &ch) || ch >= i) return 0;
            g_gchildren[gchild_cnt++] = ch;
        }
    }

    /* 6. RuleSchema table */
    uint16_t rule_cnt = 0u, rprem_cnt = 0u, schema_cnt = 0u, schild_cnt = 0u;
    if (!rd_u16(&r, &rule_cnt) || rule_cnt > MAX_RULES) return 0;
    for (i = 0u; i < rule_cnt; i++) {
        RuleEntry *re = &g_rules[i];
        uint8_t k;
        if (!rd_u32(&r, &re->rule_id) || !rd_u8(&r, &re->min_trust) ||
            !rd_u16(&r, &re->lob_cost) || !rd_u8(&r, &re->prem_cnt)) {
            return 0;
        }
        if (re->min_trust > 4u || re->prem_cnt > MAX_ARITY) return 0;
        if ((uint32_t)rprem_cnt + (uint32_t)re->prem_cnt > MAX_RULE_PREMS) return 0;
        re->prem_off = rprem_cnt;
        for (k = 0u; k < re->prem_cnt; k++) {
            uint16_t sidx = 0u;
            if (!parse_schema_term(&r, &schema_cnt, &schild_cnt, MAX_SCHEMA_DEPTH, &sidx)) return 0;
            g_rule_prems[rprem_cnt++] = sidx;
        }
        if (!parse_schema_term(&r, &schema_cnt, &schild_cnt, MAX_SCHEMA_DEPTH, &re->concl_s)) {
            return 0;
        }
    }

    /* 7. CamHandle-Indexed ArenaDerivTape */
    uint16_t deriv_cnt = 0u, target_concl = 0u;
    if (!rd_u16(&r, &deriv_cnt) || !rd_u16(&r, &target_concl)) return 0;
    if (deriv_cnt == 0u || deriv_cnt > MAX_DERIV_STEPS || target_concl >= gnode_cnt) return 0;

    uint32_t lob_rem = lob_budget;
    for (i = 0u; i < deriv_cnt; i++) {
        uint16_t rule_idx = 0u, concl_h = 0u;
        uint8_t bind_cnt = 0u, prem_cnt = 0u, k = 0u;
        HandleBind binds[MAX_BINDS_PER_STEP];
        if (!rd_u16(&r, &rule_idx) || rule_idx >= rule_cnt) return 0;
        const RuleEntry *re = &g_rules[rule_idx];
        if (re->min_trust > max_trust || (uint32_t)re->lob_cost > lob_rem) return 0;
        if (!rd_u8(&r, &bind_cnt) || bind_cnt > MAX_BINDS_PER_STEP) return 0;
        for (k = 0u; k < bind_cnt; k++) {
            if (!rd_u16(&r, &binds[k].var_id) || !rd_u16(&r, &binds[k].ground_h)) return 0;
            if (binds[k].ground_h >= gnode_cnt) return 0;
        }
        if (!rd_u8(&r, &prem_cnt) || prem_cnt != re->prem_cnt) return 0;
        for (k = 0u; k < prem_cnt; k++) {
            uint16_t pidx = 0u;
            if (!rd_u16(&r, &pidx) || pidx >= i) return 0;
            uint16_t prem_gh = g_deriv_concl[pidx];
            if (!match_schema_handle(gnode_cnt, binds, bind_cnt,
                                     g_rule_prems[re->prem_off + k], prem_gh, MAX_SCHEMA_DEPTH)) {
                return 0;
            }
        }
        if (!rd_u16(&r, &concl_h) || concl_h >= gnode_cnt) return 0;
        if (!match_schema_handle(gnode_cnt, binds, bind_cnt, re->concl_s, concl_h, MAX_SCHEMA_DEPTH)) {
            return 0;
        }
        lob_rem -= (uint32_t)re->lob_cost;
        g_deriv_concl[i] = concl_h;
    }

    if (g_deriv_concl[deriv_cnt - 1u] != target_concl) return 0;

    /* Reject trailing garbage bytes */
    if (r.pos != r.len) return 0;

    /* 8. SpaceBank quota watermark check */
    uint32_t used_arena_bytes =
        (uint32_t)len + cam_cnt * 32u + g_edges * 10u +
        env_cnt * 8u + conv_cnt * 4u + gnode_cnt * 24u +
        rule_cnt * 28u + schema_cnt * 10u + deriv_cnt * 2u + poly_charge;
    if (used_arena_bytes > max_arena_bytes || max_arena_bytes > AURM_MAX_ARENA_BYTES) {
        return 0;
    }

    return 1;
}

/* Unbuffered descriptor IO avoids heap-backed stream buffers. */
static int check_input(int fd) {
    size_t n = 0;
    uint8_t extra;
    for (;;) {
        ssize_t got = n == MAX_INPUT_BYTES ? read(fd, &extra, 1) :
                      read(fd, g_input + n, MAX_INPUT_BYTES - n);
        if (got < 0 && errno == EINTR) continue;
        if (got == 0) return verify_aurm_bundle(g_input, n);
        if (got < 0 || n == MAX_INPUT_BYTES) return 0;
        n += (size_t)got;
    }
}

int main(int argc, char **argv) {
    int fd = (argc < 2 || !strcmp(argv[1], "-")) ? STDIN_FILENO : open(argv[1], O_RDONLY);
    int ok = fd >= 0 && check_input(fd);
    if (fd >= 0 && fd != STDIN_FILENO) close(fd);
    if (write(STDOUT_FILENO, ok ? "ACCEPT\n" : "REJECT\n", 7) != 7) return 2;
    return ok ? 0 : 1;
}
