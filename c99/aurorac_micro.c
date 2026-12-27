/*
 * aurorac_micro.c — Standalone Zero-GC C99 Micro-Kernel Verifier for AURM v2 Bundles
 *
 * Copyright (c) 2026. Released under AGPL-3.0.
 * Fixed-capacity storage. Wire framing follows Aurora.MicroKernel.AuroracMicro.
 */

#include "aurorac_micro.h"
#include <string.h>

#ifndef AURM_NO_MAIN
#include <fcntl.h>
#include <unistd.h>
#include <errno.h>
#endif

#define AURM_MAGIC            0x4D525541u /* "AURM" little-endian */
#define AURM_VERSION          2u
#define AURM_MAX_ARENA_BYTES  153600u     /* 150 KiB hard SpaceBank ceiling */

/* ArenaNode24 tag 0 is a variable. Tags 1..24 are AuroraOp.tag5. */
#define CAM_BVAR     0u
#define CAM_CUT      12u
#define CAM_CONST    13u
#define CAM_PRIM     14u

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
    uint16_t var_id;
    uint16_t ground_h;
} HandleBind;

static int rd_u8(AurmCtx *ctx, uint8_t *out) {
    if (ctx->pos + 1u > ctx->len) return 0;
    *out = ctx->input[ctx->pos++];
    return 1;
}

static int rd_u16(AurmCtx *ctx, uint16_t *out) {
    if (ctx->pos + 2u > ctx->len) return 0;
    *out = (uint16_t)((uint16_t)ctx->input[ctx->pos] |
                      ((uint16_t)ctx->input[ctx->pos + 1u] << 8));
    ctx->pos += 2u;
    return 1;
}

static int rd_u32(AurmCtx *ctx, uint32_t *out) {
    if (ctx->pos + 4u > ctx->len) return 0;
    *out = (uint32_t)ctx->input[ctx->pos] |
           ((uint32_t)ctx->input[ctx->pos + 1u] << 8) |
           ((uint32_t)ctx->input[ctx->pos + 2u] << 16) |
           ((uint32_t)ctx->input[ctx->pos + 3u] << 24);
    ctx->pos += 4u;
    return 1;
}

static int rd_u64(AurmCtx *ctx, uint64_t *out) {
    uint32_t lo = 0, hi = 0;
    if (!rd_u32(ctx, &lo) || !rd_u32(ctx, &hi)) return 0;
    *out = (uint64_t)lo | ((uint64_t)hi << 32);
    return 1;
}

static int rd_word(AurmCtx *ctx, uint64_t *out) {
    uint8_t x;
    if (!rd_u8(ctx, &x)) return 0;
    if (x == 255u) return rd_u64(ctx, out) && *out >= 255u;
    *out = x;
    return 1;
}

static uint16_t child(AurmCtx *ctx, const AurmCamNode *nd, unsigned k) {
    return ctx->child[nd->off + k];
}

/* Headers include the canonical field sequence, weight, hidden flag and arity.
 * Scopes are uniquely determined by those fields and checked on input. */
static int same_head(AurmCtx *ctx, const AurmCamNode *a, const AurmCamNode *b) {
    return a->bytes == b->bytes &&
           !memcmp(ctx->input + a->header, ctx->input + b->header, a->bytes);
}

static int cam_node_equal(AurmCtx *ctx, const AurmCamNode *a, const AurmCamNode *b) {
    return same_head(ctx, a, b) &&
           !memcmp(ctx->child + a->off, ctx->child + b->off, a->arity * sizeof(uint16_t));
}

static int lit_node(AurmCtx *ctx, const AurmCamNode *nd) {
    (void)ctx;
    return !nd->opaque && nd->tag == CAM_PRIM && nd->kind == 1u;
}

static int bin_node(AurmCtx *ctx, const AurmCamNode *nd) {
    (void)ctx;
    return !nd->opaque && nd->tag == CAM_PRIM && nd->kind == 2u;
}

/* Inverse of AuroraOp.fields with exact field counts and operator valences.
 * No valid arity exceeds 255, so a frame has at most 257 fields. */
static int parse_cam(AurmCtx *ctx, uint16_t i) {
    AurmCamNode *nd = &ctx->cam[i];
    uint16_t n;
    uint64_t f[257] = {0}, weight;
    uint8_t hidden;
    unsigned k;
    nd->header = (uint16_t)ctx->pos;
    if (!rd_u16(ctx, &n) || !n || n > 257u) return 0;
    for (k = 0; k < n; ++k)
        if (!rd_word(ctx, &f[k])) return 0;
    if (f[0] > 24u || !rd_word(ctx, &weight) || !rd_u8(ctx, &hidden) ||
        hidden > 1u || !rd_u8(ctx, &nd->arity)) return 0;
    nd->bytes = (uint16_t)(ctx->pos - nd->header);
    nd->tag = (uint8_t)f[0];
    nd->value = f[1];
    nd->opaque = nd->tag >= 16u || weight != 1u || (hidden && nd->tag != CAM_BVAR);
    nd->loose = nd->tag == CAM_BVAR;
    nd->u.max_loose = nd->loose ? nd->value : 0;
    nd->hidden = hidden;
    nd->taint = hidden || (nd->tag == 18 && f[3]) || (nd->tag == 21 && f[1]);
    nd->off = ctx->edges;
    unsigned ar = nd->arity;
    if (ctx->edges + ar > AURM_MAX_EDGES) return 0;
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
    case 13:
        if (n != 4 || ar || f[2] > 1 || !f[3] || f[3] > 4) return 0;
        nd->kind = !f[2] && f[3] == 1;
        break;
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
        if (!rd_word(ctx, &ctx->scope[ctx->edges]) || ctx->scope[ctx->edges] != scope ||
            !rd_u16(ctx, &ctx->child[ctx->edges]) || ctx->child[ctx->edges] >= i) return 0;
        uint16_t h = ctx->child[ctx->edges];
        if (ctx->cam[h].loose && ctx->cam[h].u.max_loose >= scope) {
            uint64_t v = ctx->cam[h].u.max_loose - scope;
            if (v > nd->u.max_loose) nd->u.max_loose = v;
            nd->loose = 1;
        }
        nd->taint |= ctx->cam[h].taint;
        ++ctx->edges;
    }
    /* Refuse a second copy of any node. Equality is decided on the full
     * contents. The hash only chooses where to look first. */
    uint32_t hash = 2166136261u;
    for (k = 0; k < nd->bytes; ++k) hash = (hash ^ ctx->input[nd->header + k]) * 16777619u;
    for (k = 0; k < ar; ++k) hash = (hash ^ ctx->child[nd->off + k]) * 16777619u;
    for (k = hash % (2 * AURM_MAX_CAM_NODES); ctx->scratch.slot[k];
         k = (k + 1) % (2 * AURM_MAX_CAM_NODES))
        if (cam_node_equal(ctx, &ctx->cam[ctx->scratch.slot[k] - 1u], nd)) return 0;
    ctx->scratch.slot[k] = (uint16_t)(i + 1u);
    return 1;
}

static uint64_t eval_bin_prim64(AurmCtx *ctx, uint8_t op, uint64_t a, uint64_t b) {
    (void)ctx;
    switch (op) {
        case 0u: return a + b;
        case 1u: return a - b;
        case 2u: return a * b;
        case 3u: return a ^ b;
        case 4u: return a & b;
        default: return 0u;
    }
}

static uint16_t uf_find(AurmCtx *ctx, uint16_t n, uint16_t x) {
    uint16_t fuel = n;
    while (fuel > 0u) {
        uint16_t p = ctx->scratch.sweep.uf[x];
        if (p == x) return x;
        x = p;
        fuel--;
    }
    return x;
}

static void uf_union(AurmCtx *ctx, uint16_t n, uint16_t x, uint16_t y) {
    uint16_t rx = uf_find(ctx, n, x);
    uint16_t ry = uf_find(ctx, n, y);
    if (rx != ry && rx < n && ry < n) {
        ctx->scratch.sweep.uf[rx] = ry;
    }
}

/* Work allowed for one beta step or one congruence sweep. A traversal that
 * meets every open node at a single binder depth needs at most one call per
 * edge, so four passes over the arena cover the three beta traversals and
 * the lifted copies of the producer. Exhaustion refuses the bundle. */
static uint32_t step_work(AurmCtx *ctx, uint16_t n) {
    return 4u * ((uint32_t)ctx->edges + n) + 16u;
}

/* Like abtCongUnderUF: root hits are sufficient, then recurse by scope.
 * Strictly decreasing child handles bound the depth of the recursion. Only
 * the latest successful mate for each left handle is cached. Failed
 * probes and evictions can revisit a pair. Every recursive call is paid
 * for, including those revisits. */
static int congruent(AurmCtx *ctx, uint16_t n, uint16_t x, uint16_t y) {
    const AurmCamNode *a = &ctx->cam[x], *b = &ctx->cam[y];
    if (uf_find(ctx, n, x) == uf_find(ctx, n, y)) return 1;
    if (!same_head(ctx, a, b)) return 0;
    if (ctx->scratch.sweep.has_mate[x] && ctx->scratch.sweep.mate[x] == y) return 1;
    for (unsigned k = 0; k < a->arity; ++k) {
        uint16_t l = child(ctx, a, k), r = child(ctx, b, k);
        unsigned j = 0;
        while (j < k && (child(ctx, a, j) != l || child(ctx, b, j) != r)) ++j;
        if (j < k) continue;
        if (!ctx->work) {
            ctx->spent = 1;
            return 0;
        }
        --ctx->work;
        if (!congruent(ctx, n, l, r)) return 0;
    }
    ctx->scratch.sweep.has_mate[x] = 1;
    ctx->scratch.sweep.mate[x] = y;
    return 1;
}

static int check_sweep_cong(AurmCtx *ctx, uint16_t n, uint16_t count, uint16_t x, uint16_t y) {
    uint16_t i, j;
    for (i = 0; i < n; ++i) ctx->scratch.sweep.uf[i] = i;
    memset(ctx->scratch.sweep.has_mate, 0, n);
    ctx->work = step_work(ctx, n);
    ctx->spent = 0;
    for (i = 0; i < count; ++i) uf_union(ctx, n, ctx->conv_lhs[i], ctx->conv_rhs[i]);
    if (congruent(ctx, n, x, y)) return 1;
    for (i = 0; i < n; ++i)
        for (j = i; j > 0; --j)
            if (congruent(ctx, n, j - 1, i)) {
                uf_union(ctx, n, i, j - 1);
                break;
            }
    return congruent(ctx, n, x, y) && !ctx->spent;
}

static int check_kids(AurmCtx *ctx, uint16_t i, const AurmCamNode *a, const AurmCamNode *b) {
    uint16_t count, slot;
    if ((!a->opaque && a->tag == CAM_BVAR) || !same_head(ctx, a, b) ||
        !rd_u16(ctx, &count) || count != a->arity) return 0;
    for (unsigned k = 0; k < a->arity; ++k)
        if (!rd_u16(ctx, &slot) || slot >= i ||
            ctx->conv_lhs[slot] != child(ctx, a, k) || ctx->conv_rhs[slot] != child(ctx, b, k)) return 0;
    return 1;
}

/* Evaluate both operands' purity even at bitwise atoms. All child handles
 * are strictly earlier, so the cached values include every descendant. */
static int is_pure_prim64_node(AurmCtx *ctx, const AurmCamNode *nd) {
    if (nd->opaque || nd->hidden) return 0;
    if (nd->tag == CAM_BVAR || lit_node(ctx, nd)) return 1;
    if (nd->tag == CAM_CONST) return nd->kind == 1;
    return bin_node(ctx, nd) && ctx->cam[child(ctx, nd, 0)].pure && ctx->cam[child(ctx, nd, 1)].pure;
}

/* Mirror resolveWordAliases. Local edges are topological, environment
 * references are resolved one layer at a time, starting at the empty set. */
static void resolve_word_aliases(AurmCtx *ctx, uint16_t n, uint16_t env_cnt) {
    if (!env_cnt) return;
    uint8_t prev[AURM_MAX_CAM_NODES] = {0};
    for (unsigned pass = 0; pass <= env_cnt; ++pass) {
        for (unsigned i = 0; i < n; ++i) {
            AurmCamNode *nd = &ctx->cam[i];
            nd->pure = is_pure_prim64_node(ctx, nd);
            if (nd->tag == CAM_CONST && nd->pure) {
                for (unsigned j = 0; j < env_cnt; ++j) {
                    if (ctx->env[j].sym_id == nd->value) {
                        nd->pure = !ctx->env[j].env_sealed && prev[ctx->env[j].body_h];
                        break;
                    }
                }
            }
        }
        for (unsigned i = 0; i < n; ++i) prev[i] = ctx->cam[i].pure;
    }
}

/* least[i] is at most every free variable of a loose node i. A child under
 * s binders contributes its own bound lowered by s, or zero when a binder
 * may have captured its smallest variable. */
static void beta_begin(AurmCtx *ctx, uint16_t n) {
    memset(ctx->scratch.beta.seen, 0, n);
    ctx->work = step_work(ctx, n);
    ctx->spent = 0;
    for (unsigned i = 0; i < n; ++i) {
        const AurmCamNode *nd = &ctx->cam[i];
        uint64_t least = nd->tag == CAM_BVAR ? nd->value : UINT64_MAX;
        for (unsigned k = 0; k < nd->arity; ++k) {
            const AurmCamNode *c = &ctx->cam[child(ctx, nd, k)];
            uint64_t s = ctx->scope[nd->off + k], low = ctx->scratch.beta.least[child(ctx, nd, k)];
            if (!c->loose || c->u.max_loose < s) continue;
            low = low >= s ? low - s : 0;
            if (low < least) least = low;
        }
        ctx->scratch.beta.least[i] = least;
    }
}

/* Every call of the three beta traversals pays one unit, including calls
 * answered from a table. After exhaustion all answers are refusals and the
 * caller must refuse the step. */
static int beta_pay(AurmCtx *ctx) {
    if (!ctx->work) {
        ctx->spent = 1;
        return 0;
    }
    --ctx->work;
    return 1;
}

/* Does the public variable bound at this depth occur below h, counting
 * only occurrences under an arithmetic node unless inside is set? A node
 * whose free variables all lie below the depth, or all above it, cannot
 * contain it. A node already searched at the same depth without success is
 * not searched again. */
static int uses_bound_word(AurmCtx *ctx, uint16_t h, uint64_t depth, int inside) {
    const AurmCamNode *nd = &ctx->cam[h];
    uint8_t bit = (uint8_t)(4u << inside);
    if (!beta_pay(ctx)) return 0;
    if (!nd->loose || nd->u.max_loose < depth || depth < ctx->scratch.beta.least[h]) return 0;
    if (nd->tag == CAM_BVAR) return !nd->hidden && inside && nd->value == depth;
    if ((ctx->scratch.beta.seen[h] & bit) && ctx->scratch.beta.absent[inside][h] == depth) return 0;
    for (unsigned i = 0; i < nd->arity; ++i) {
        uint64_t d = ctx->scope[nd->off + i];
        if (depth <= UINT64_MAX - d &&
            uses_bound_word(ctx, child(ctx, nd, i), depth + d, inside || bin_node(ctx, nd))) return 1;
    }
    ctx->scratch.beta.seen[h] |= bit;
    ctx->scratch.beta.absent[inside][h] = depth;
    return 0;
}

/* Mirror Judge.cutValueHead. Opaque extensions lower to cocases whose
 * final arm has zero scope, never the lambda shape [0, 0, 1]. */
static int is_cut_value(AurmCtx *ctx, const AurmCamNode *nd) {
    if (nd->tag == CAM_BVAR) return 1;
    if (nd->opaque) return 0;
    switch (nd->tag) {
    case 1: case 2: case 3: case 4: case 7: return 1;
    case 8: return nd->arity == 3 && !ctx->scope[nd->off] &&
                   !ctx->scope[nd->off + 1] && ctx->scope[nd->off + 2] == 1;
    case 11: return nd->value == 5 || nd->value == 7 || nd->value == 9;
    case CAM_PRIM: return lit_node(ctx, nd);
    case 10:
        if (nd->value != 2) return nd->value == 1;
        break;
    case 5: break;
    default: return 0;
    }
    for (unsigned k = 0; k < nd->arity; ++k)
        if (!ctx->cam[child(ctx, nd, k)].is_value) return 0;
    return 1;
}

/* A shared closed subexpression is evaluated once. Zero height means
 * open or non-arithmetic. The height is the exact minimum successful fuel.
 * The cached value shares storage with max_loose. A node with a height has
 * no variable below it, so it is never loose. */
static void cache_prim64(AurmCtx *ctx, AurmCamNode *nd) {
    nd->pure = is_pure_prim64_node(ctx, nd);
    nd->is_value = is_cut_value(ctx, nd);
    nd->height = 0;
    if (lit_node(ctx, nd)) {
        nd->u.evaluated = nd->value;
        nd->height = 1;
    } else if (bin_node(ctx, nd)) {
        const AurmCamNode *a = &ctx->cam[child(ctx, nd, 0)], *b = &ctx->cam[child(ctx, nd, 1)];
        if (a->height && b->height) {
            nd->height = 1 + (a->height > b->height ? a->height : b->height);
            nd->u.evaluated = eval_bin_prim64(ctx, (uint8_t)nd->value, a->u.evaluated, b->u.evaluated);
        }
    }
}

static int eval_prim64_node(AurmCtx *ctx, uint16_t h, uint16_t fuel, uint64_t *out) {
    const AurmCamNode *nd = &ctx->cam[h];
    if (!nd->height || nd->height > fuel) return 0;
    *out = nd->u.evaluated;
    return 1;
}

/* One traversal handles substitution and capture-avoiding lifting. Any
 * depth above UINT64_MAX encloses every representable variable.
 *
 * The arena holds no two equal nodes, so a term has at most one handle.
 * Where neither operation can reach a variable of src the result is src
 * itself, and the test is handle equality. Otherwise the first successful
 * comparison of src at a depth records the handle of its image, and a later
 * visit at the same depth compares handles. When every free variable of src
 * lies beyond the depth, substitution lowers them all and lifting raises
 * them all, whatever the depth is, so such a visit also matches a recorded
 * one of the same kind. A failed comparison refuses the step, so only
 * successes are ever looked up. */
static int subst_eq(AurmCtx *ctx, uint16_t target, uint16_t src, uint16_t prod,
                    uint64_t depth, uint64_t lift, int shifting) {
    const AurmCamNode *t = &ctx->cam[target], *s = &ctx->cam[src];
    uint8_t bit = (uint8_t)(1u << shifting), beyond_bit = (uint8_t)(16u << shifting);
    if (!beta_pay(ctx)) return 0;
    if (!s->loose || s->u.max_loose < depth || (shifting && !lift)) return target == src;
    /* Lifting moves a variable equal to the depth. Substitution replaces it. */
    int beyond = shifting ? depth <= ctx->scratch.beta.least[src] : depth < ctx->scratch.beta.least[src];
    if ((ctx->scratch.beta.seen[src] & bit) &&
        (ctx->scratch.beta.depth[shifting][src] == depth ||
         (beyond && (ctx->scratch.beta.seen[src] & beyond_bit))) &&
        (!shifting || ctx->scratch.beta.lift[src] == lift))
        return ctx->scratch.beta.image[shifting][src] == target;
    if (s->tag == CAM_BVAR && !s->opaque) {
        uint64_t v = s->value;
        if (!shifting && v == depth) {
            if (!s->hidden) {
                if (!subst_eq(ctx, target, prod, prod, 0, depth, 1)) return 0;
            } else {
                /* Substitution descends through hiddenVar's unary wrapper.
                 * Only a lifted public variable fits its single variable child. */
                const AurmCamNode *p = &ctx->cam[prod];
                if (!(t->tag == CAM_BVAR && t->hidden && p->tag == CAM_BVAR &&
                      !p->hidden && p->value <= UINT64_MAX - depth &&
                      t->value == p->value + depth)) return 0;
            }
        } else {
            if (t->tag != CAM_BVAR || t->hidden != s->hidden) return 0;
            if (!shifting) {
                if (t->value != v - 1) return 0;
            } else if (v > UINT64_MAX - lift || t->value != v + lift) return 0;
        }
    } else {
        if (!same_head(ctx, t, s)) return 0;
        for (unsigned k = 0; k < s->arity; ++k) {
            uint64_t d = ctx->scope[s->off + k];
            uint16_t x = child(ctx, t, k), y = child(ctx, s, k);
            if (depth > UINT64_MAX - d) {
                if (x != y) return 0;
            } else if (!subst_eq(ctx, x, y, prod, depth + d, lift, shifting)) return 0;
        }
    }
    ctx->scratch.beta.seen[src] =
        (uint8_t)((ctx->scratch.beta.seen[src] & ~beyond_bit) | bit | (beyond ? beyond_bit : 0));
    ctx->scratch.beta.depth[shifting][src] = depth;
    if (shifting) ctx->scratch.beta.lift[src] = lift;
    ctx->scratch.beta.image[shifting][src] = target;
    return 1;
}

/* The ring laws are sound for words. A definition that unfolds to itself
 * plus one would make every pair of literals convertible under them. So a
 * tape that uses the ring normalizer needs every definition it could unfold
 * to bottom out: its body mentions only constants that are undefined,
 * cannot be unfolded, or are already known to bottom out. Each round
 * settles at least one more definition or stops. */
static int env_grounded(AurmCtx *ctx, uint16_t n, uint16_t env_cnt) {
    uint8_t *ref = ctx->scratch.env.ref, *ok = ctx->scratch.env.ok;
    uint8_t settled[AURM_MAX_ENV_ENTRIES];
    unsigned left = 0;
    for (unsigned j = 0; j < env_cnt; ++j) {
        settled[j] = ctx->env[j].env_sealed && !ctx->env[j].unfold_allowed;
        left += !settled[j];
    }
    for (unsigned i = 0; i < n; ++i) {
        const AurmCamNode *nd = &ctx->cam[i];
        ref[i] = AURM_MAX_ENV_ENTRIES;
        if (!nd->opaque && nd->tag == CAM_CONST)
            for (unsigned j = 0; j < env_cnt; ++j)
                if (ctx->env[j].sym_id == nd->value) {
                    ref[i] = (uint8_t)j;
                    break;
                }
    }
    while (left) {
        unsigned before = left;
        for (unsigned i = 0; i < n; ++i) {
            const AurmCamNode *nd = &ctx->cam[i];
            ok[i] = ref[i] == AURM_MAX_ENV_ENTRIES || settled[ref[i]];
            for (unsigned k = 0; k < nd->arity; ++k) ok[i] &= ok[child(ctx, nd, k)];
        }
        for (unsigned j = 0; j < env_cnt; ++j)
            if (!settled[j] && ok[ctx->env[j].body_h]) {
                settled[j] = 1;
                --left;
            }
        if (left == before) return 0;
    }
    return 1;
}

static int mono_cmp(const AurmTerm *a, const AurmTerm *b) {
    unsigned n = a->degree < b->degree ? a->degree : b->degree;
    for (unsigned i = 0; i < n; ++i)
        if (a->atoms[i] != b->atoms[i])
            return (int)a->atoms[i] - (int)b->atoms[i];
    return (int)a->degree - (int)b->degree;
}

/* Heap sort uses the reserved product slice itself. Keep one pending
 * term while moving the larger child up at each level. */
static void sift_down(AurmTerm *base, unsigned i, unsigned n) {
    const AurmTerm t = base[i];
    while (i < n / 2) {
        unsigned j = 2 * i + 1;
        if (j + 1 < n && mono_cmp(&base[j], &base[j + 1]) < 0) ++j;
        if (mono_cmp(&t, &base[j]) >= 0) break;
        base[i] = base[j];
        i = j;
    }
    base[i] = t;
}

static uint16_t sort_products(AurmTerm *base, unsigned n) {
    for (unsigned i = n / 2; i; --i) sift_down(base, i - 1, n);
    for (unsigned end = n; end > 1;) {
        const AurmTerm top = base[0];
        base[0] = base[--end];
        base[end] = top;
        sift_down(base, 0, end);
    }
    /* Word addition wraps, so summing each equal run once gives the same
     * coefficient as inserting the terms in any order. */
    uint16_t len = 0;
    for (unsigned i = 0; i < n;) {
        AurmTerm t = base[i++];
        while (i < n && !mono_cmp(&t, &base[i])) t.coeff += base[i++].coeff;
        if (t.coeff) base[len++] = t;
    }
    return len;
}

/* Both inputs are canonical and precede the empty destination. Reserve
 * before cancellation, then charge only the surviving prefix. */
static int combine(AurmCtx *ctx, AurmPoly *p, AurmPoly x, AurmPoly y, unsigned op) {
    unsigned count = op == 2 ? (unsigned)x.len * y.len : (unsigned)x.len + y.len;
    if (p->off + count > AURM_POLY_CAP) return 0;
    const AurmTerm *left = ctx->scratch.ring.terms + x.off;
    const AurmTerm *right = ctx->scratch.ring.terms + y.off;
    AurmTerm *out = ctx->scratch.ring.terms + p->off;
    if (op != 2) {
        unsigned i = 0, j = 0;
        while (i < x.len || j < y.len) {
            int cmp = i == x.len ? 1 : j == y.len ? -1 : mono_cmp(&left[i], &right[j]);
            if (cmp < 0) {
                out[p->len++] = left[i++];
            } else {
                AurmTerm t = right[j++];
                if (op == 1) t.coeff = 0 - t.coeff;
                if (cmp == 0) t.coeff += left[i++].coeff;
                if (t.coeff) out[p->len++] = t;
            }
        }
        return 1;
    }
    unsigned n = 0;
    for (unsigned i = 0; i < x.len; ++i) {
        const AurmTerm *a = &left[i];
        for (unsigned j = 0; j < y.len; ++j) {
            const AurmTerm *b = &right[j];
            if (a->degree + b->degree > AURM_MAX_DEGREE) return 0;
            AurmTerm t = {a->coeff * b->coeff, 0, {0}};
            if (!t.coeff) continue;
            unsigned u = 0, v = 0;
            while (u < a->degree || v < b->degree)
                t.atoms[t.degree++] =
                    (v == b->degree || (u < a->degree && a->atoms[u] <= b->atoms[v]))
                    ? a->atoms[u++] : b->atoms[v++];
            out[n++] = t;
        }
    }
    p->len = sort_products(out, n);
    return 1;
}

static int check_poly(AurmCtx *ctx, uint16_t n, uint16_t l, uint16_t r) {
    if (!ctx->cam[l].pure || !ctx->cam[r].pure) return 0;
    memset(ctx->scratch.ring.need, 0, n);
    ctx->scratch.ring.need[l] = ctx->scratch.ring.need[r] = 1;
    for (unsigned i = n; i-- > 0;) {
        const AurmCamNode *nd = &ctx->cam[i];
        if (ctx->scratch.ring.need[i] && bin_node(ctx, nd) && nd->value <= 2)
            ctx->scratch.ring.need[child(ctx, nd, 0)] = ctx->scratch.ring.need[child(ctx, nd, 1)] = 1;
    }
    uint16_t used = 0;
    for (unsigned i = 0; i < n; ++i) {
        if (!ctx->scratch.ring.need[i]) continue;
        if (!ctx->cam[i].pure || used == AURM_POLY_CAP) return 0;
        const AurmCamNode *nd = &ctx->cam[i];
        AurmPoly *p = &ctx->scratch.ring.poly[i];
        p->off = used;
        p->len = 0;
        if (bin_node(ctx, nd) && nd->value <= 2) {
            if (!combine(ctx, p, ctx->scratch.ring.poly[child(ctx, nd, 0)],
                         ctx->scratch.ring.poly[child(ctx, nd, 1)], (unsigned)nd->value))
                return 0;
        } else if (lit_node(ctx, nd)) {
            if (nd->value) {
                ctx->scratch.ring.terms[used] = (AurmTerm){nd->value, 0, {0}};
                p->len = 1;
            }
        } else {
            ctx->scratch.ring.terms[used] = (AurmTerm){1, 1, {(uint16_t)i}};
            p->len = 1;
        }
        used += p->len;
    }
    AurmPoly x = ctx->scratch.ring.poly[l], y = ctx->scratch.ring.poly[r];
    if (x.len != y.len) return 0;
    for (unsigned i = 0; i < x.len; ++i) {
        AurmTerm *a = &ctx->scratch.ring.terms[x.off + i], *b = &ctx->scratch.ring.terms[y.off + i];
        if (a->coeff != b->coeff || mono_cmp(a, b)) return 0;
    }
    return 1;
}

static int parse_schema_term(AurmCtx *ctx, uint16_t *schema_cnt, uint16_t *schild_cnt,
                             uint8_t depth, uint16_t *out_idx) {
    uint8_t kind = 0u;
    if (depth == 0u || !rd_u8(ctx, &kind)) return 0;
    if (*schema_cnt >= AURM_MAX_SCHEMAS) return 0;
    uint16_t idx = (*schema_cnt)++;
    AurmSchemaNode *sn = &ctx->scratch.deriv.schemas[idx];
    memset(sn, 0, sizeof(*sn));
    sn->kind = kind;
    if (kind == SCH_MVAR) {
        uint16_t v = 0u;
        if (!rd_u16(ctx, &v)) return 0;
        sn->var_or_off = v;
        *out_idx = idx;
        return 1;
    } else if (kind == SCH_SYM) {
        uint32_t tag = 0u;
        uint8_t arity = 0u;
        uint16_t tmp_kids[AURM_MAX_ARITY];
        uint8_t k;
        if (!rd_u32(ctx, &tag) || !rd_u8(ctx, &arity) || arity > AURM_MAX_ARITY) return 0;
        for (k = 0u; k < arity; k++) {
            if (!parse_schema_term(ctx, schema_cnt, schild_cnt, (uint8_t)(depth - 1u), &tmp_kids[k])) {
                return 0;
            }
        }
        if ((uint32_t)(*schild_cnt) + (uint32_t)arity > AURM_MAX_SCHILDREN) return 0;
        sn->sym_tag = tag;
        sn->arity = arity;
        sn->var_or_off = *schild_cnt;
        for (k = 0u; k < arity; k++) {
            ctx->scratch.deriv.schildren[(*schild_cnt)++] = tmp_kids[k];
        }
        *out_idx = idx;
        return 1;
    }
    return 0;
}

static int lookup_bind(AurmCtx *ctx, const HandleBind *binds, uint8_t bind_cnt,
                       uint16_t var_id, uint16_t *out_h) {
    (void)ctx;
    uint8_t i;
    for (i = 0u; i < bind_cnt; i++) {
        if (binds[i].var_id == var_id) {
            *out_h = binds[i].ground_h;
            return 1;
        }
    }
    return 0;
}

static int match_schema_handle(AurmCtx *ctx, uint16_t gnode_cnt, const HandleBind *binds, uint8_t bind_cnt,
                               uint16_t schema_idx, uint16_t gh, uint8_t depth) {
    if (depth == 0u || gh >= gnode_cnt) return 0;
    const AurmSchemaNode *sn = &ctx->scratch.deriv.schemas[schema_idx];
    if (sn->kind == SCH_MVAR) {
        uint16_t bound_h = 0u;
        if (!lookup_bind(ctx, binds, bind_cnt, sn->var_or_off, &bound_h)) return 0;
        return bound_h == gh;
    } else if (sn->kind == SCH_SYM) {
        const AurmGNode *gn = &ctx->scratch.deriv.gnodes[gh];
        uint8_t k;
        if (gn->sym_tag != sn->sym_tag || gn->arity != sn->arity) return 0;
        for (k = 0u; k < sn->arity; k++) {
            uint16_t ch = ctx->scratch.deriv.gchildren[gn->child_off + k];
            uint16_t sc = ctx->scratch.deriv.schildren[sn->var_or_off + k];
            if (ch >= gh) return 0;
            if (!match_schema_handle(ctx, gnode_cnt, binds, bind_cnt, sc, ch, (uint8_t)(depth - 1u))) {
                return 0;
            }
        }
        return 1;
    }
    return 0;
}

/* A stable binary radix pass per ID bit gives a fixed 32n bound.
 * Sorting scratch keys leaves the order of the actual environment alone. */
static int distinct_env_ids(AurmCtx *ctx, uint16_t n) {
    uint32_t keys[AURM_MAX_ENV_ENTRIES], tmp[AURM_MAX_ENV_ENTRIES];
    for (unsigned i = 0; i < n; ++i) keys[i] = ctx->env[i].sym_id;
    for (unsigned bit = 0; bit < 32; ++bit) {
        unsigned out = 0;
        for (unsigned b = 0; b < 2; ++b)
            for (unsigned i = 0; i < n; ++i)
                if (((keys[i] >> bit) & 1u) == b) tmp[out++] = keys[i];
        memcpy(keys, tmp, n * sizeof(*keys));
    }
    for (unsigned i = 1; i < n; ++i)
        if (keys[i - 1] == keys[i]) return 0;
    return 1;
}

/* Match the complete decoded schema, including order and variable identity.
 * The only leaf is the fact obtained from the final checked conversion. */
static int conv_schema(AurmCtx *ctx, uint16_t idx, int variables, uint16_t l, uint16_t r) {
    const AurmSchemaNode *s = &ctx->scratch.deriv.schemas[idx];
    if (s->kind != SCH_SYM || s->sym_tag != 101 || s->arity != 2) return 0;
    for (unsigned k = 0; k < 2; ++k) {
        const AurmSchemaNode *a = &ctx->scratch.deriv.schemas[ctx->scratch.deriv.schildren[s->var_or_off + k]];
        uint16_t v = k ? r : l;
        if (variables) {
            if (a->kind != SCH_MVAR || a->var_or_off != v) return 0;
        } else if (a->kind != SCH_SYM || a->arity || a->sym_tag != v) return 0;
    }
    return 1;
}

static int trusted_kernel_rules(AurmCtx *ctx, uint16_t count, uint16_t l, uint16_t r) {
    if (count != 2) return 0;
    const AurmRuleEntry *fact = &ctx->scratch.deriv.rules[0], *sym = &ctx->scratch.deriv.rules[1];
    return fact->rule_id == 0 && fact->min_trust == 0 && fact->lob_cost == 0 &&
           fact->prem_cnt == 0 && conv_schema(ctx, fact->concl_s, 0, l, r) &&
           sym->rule_id == 1 && sym->min_trust == 1 && sym->lob_cost == 1 &&
           sym->prem_cnt == 1 && conv_schema(ctx, ctx->scratch.deriv.rule_prems[sym->prem_off], 1, 0, 1) &&
           conv_schema(ctx, sym->concl_s, 1, 1, 0);
}

static uint64_t rol64(AurmCtx *ctx, uint64_t x, unsigned n) {
    (void)ctx;
    return n ? (x << n) | (x >> (64 - n)) : x;
}

/* Keccak-f[1600], lane x + 5*y. */
static void keccak_f1600(AurmCtx *ctx, uint64_t a[25]) {
    static const uint64_t rc[24] = {
        0x0000000000000001ULL, 0x0000000000008082ULL, 0x800000000000808aULL,
        0x8000000080008000ULL, 0x000000000000808bULL, 0x0000000080000001ULL,
        0x8000000080008081ULL, 0x8000000000008009ULL, 0x000000000000008aULL,
        0x0000000000000088ULL, 0x0000000080008009ULL, 0x000000008000000aULL,
        0x000000008000808bULL, 0x800000000000008bULL, 0x8000000000008089ULL,
        0x8000000000008003ULL, 0x8000000000008002ULL, 0x8000000000000080ULL,
        0x000000000000800aULL, 0x800000008000000aULL, 0x8000000080008081ULL,
        0x8000000000008080ULL, 0x0000000080000001ULL, 0x8000000080008008ULL
    };
    static const uint8_t rho[25] = {
         0,  1, 62, 28, 27, 36, 44,  6, 55, 20,  3, 10, 43,
        25, 39, 41, 45, 15, 21,  8, 18,  2, 61, 56, 14
    };
    for (unsigned r = 0; r < 24; ++r) {
        uint64_t c[5], b[25];
        for (unsigned x = 0; x < 5; ++x)
            c[x] = a[x] ^ a[x+5] ^ a[x+10] ^ a[x+15] ^ a[x+20];
        for (unsigned x = 0; x < 5; ++x) {
            uint64_t d = c[(x+4)%5] ^ rol64(ctx, c[(x+1)%5], 1);
            for (unsigned y = 0; y < 5; ++y) {
                unsigned i = x + 5*y;
                b[y + 5*((2*x + 3*y)%5)] = rol64(ctx, a[i] ^ d, rho[i]);
            }
        }
        for (unsigned j = 0; j < 25; j += 5)
            for (unsigned x = 0; x < 5; ++x)
                a[j+x] = b[j+x] ^ (~b[j+(x+1)%5] & b[j+(x+2)%5]);
        a[0] ^= rc[r];
    }
}

/* Keccak-384(tag || u32le(n) || n bytes) with an eight byte ASCII tag.
 * The message is absorbed in pieces. */
static void sponge_begin(AurmCtx *ctx, uint64_t a[25], unsigned *p, uint64_t tag, size_t n) {
    (void)ctx;
    memset(a, 0, 25 * sizeof *a);
    a[0] = tag;
    a[1] = n;
    *p = 12;
}

static void sponge_absorb(AurmCtx *ctx, uint64_t a[25], unsigned *p, const uint8_t *bytes, size_t n) {
    for (size_t i = 0; i < n; ++i) {
        a[*p/8] ^= (uint64_t)bytes[i] << (8*(*p%8));
        if (++*p == 104) {
            keccak_f1600(ctx, a);
            *p = 0;
        }
    }
}

static void sponge_end(AurmCtx *ctx, uint64_t a[25], unsigned p, uint8_t out[48]) {
    a[p/8] ^= UINT64_C(1) << (8*(p%8));
    a[12] ^= UINT64_C(1) << 63;
    keccak_f1600(ctx, a);
    for (unsigned i = 0; i < 48; ++i)
        out[i] = (uint8_t)(a[i/8] >> (8*(i%8)));
}

#define TAG_RULES UINT64_C(0x324c55524d525541) /* "AURMRUL2" */
#define TAG_TERM  UINT64_C(0x324d52544d525541) /* "AURMTRM2" */
#define TAG_ENV   UINT64_C(0x32564e454d525541) /* "AURMENV2" */

/* The section starts at the u16 rule count. The parser accepts exactly
 * one representation of every field, including nested schema arities. */
static void compute_rules_digest384(AurmCtx *ctx, const uint8_t *section, size_t n, uint8_t out[48]) {
    uint64_t a[25];
    unsigned p;
    sponge_begin(ctx, a, &p, TAG_RULES, n);
    sponge_absorb(ctx, a, &p, section, n);
    sponge_end(ctx, a, p, out);
}

/* A term's digest covers its canonical header bytes followed by the digests
 * of its children, so it does not depend on handle numbering. The header
 * fixes the arity and every scope. Only nodes below the two endpoints and
 * the definition bodies are hashed. An entry of the environment digest is
 * its u32 symbol, its two flag bytes and the digest of its body. */
static void goal_digests(AurmCtx *ctx, uint16_t n, uint16_t env_cnt,
                         uint16_t l, uint16_t r, AurmGoal *g) {
    uint8_t (*digest)[48] = ctx->scratch.goal.digest;
    uint8_t *need = ctx->scratch.goal.need;
    uint64_t a[25];
    unsigned p;
    memset(need, 0, n);
    need[l] = need[r] = 1;
    for (unsigned j = 0; j < env_cnt; ++j) need[ctx->env[j].body_h] = 1;
    for (unsigned i = n; i-- > 0;) {
        const AurmCamNode *nd = &ctx->cam[i];
        if (need[i])
            for (unsigned k = 0; k < nd->arity; ++k) need[child(ctx, nd, k)] = 1;
    }
    for (unsigned i = 0; i < n; ++i) {
        const AurmCamNode *nd = &ctx->cam[i];
        if (!need[i]) continue;
        sponge_begin(ctx, a, &p, TAG_TERM, nd->bytes + 48u * nd->arity);
        sponge_absorb(ctx, a, &p, ctx->input + nd->header, nd->bytes);
        for (unsigned k = 0; k < nd->arity; ++k)
            sponge_absorb(ctx, a, &p, digest[child(ctx, nd, k)], 48);
        sponge_end(ctx, a, p, digest[i]);
    }
    memcpy(g->lhs, digest[l], 48);
    memcpy(g->rhs, digest[r], 48);
    sponge_begin(ctx, a, &p, TAG_ENV, 54u * env_cnt);
    for (unsigned j = 0; j < env_cnt; ++j) {
        const AurmEnvEntry *e = &ctx->env[j];
        uint8_t head[6] = {(uint8_t)e->sym_id, (uint8_t)(e->sym_id >> 8), (uint8_t)(e->sym_id >> 16),
                           (uint8_t)(e->sym_id >> 24), e->env_sealed, e->unfold_allowed};
        sponge_absorb(ctx, a, &p, head, sizeof head);
        sponge_absorb(ctx, a, &p, digest[e->body_h], 48);
    }
    sponge_end(ctx, a, p, g->env);
}

/* The derivation ends at the fact for the replayed pair, not its mirror. */
static int concludes_pair(AurmCtx *ctx, uint16_t concl, uint16_t l, uint16_t r) {
    const AurmGNode *g = &ctx->scratch.deriv.gnodes[concl];
    if (g->sym_tag != 101 || g->arity != 2) return 0;
    const AurmGNode *x = &ctx->scratch.deriv.gnodes[ctx->scratch.deriv.gchildren[g->child_off]];
    const AurmGNode *y = &ctx->scratch.deriv.gnodes[ctx->scratch.deriv.gchildren[g->child_off + 1]];
    return !x->arity && x->sym_tag == l && !y->arity && y->sym_tag == r;
}

static int goal_matches(AurmCtx *ctx, const AurmGoal *proved, const AurmGoal *goal) {
    (void)ctx;
    return proved->max_trust <= goal->max_trust && !memcmp(proved->lhs, goal->lhs, 48) &&
           !memcmp(proved->rhs, goal->rhs, 48) && !memcmp(proved->env, goal->env, 48);
}

#ifndef AURM_NO_MAIN
static int parse_digest(AurmCtx *ctx, const char *s, uint8_t out[48]) {
    (void)ctx;
    if (strlen(s) != 96) return 0;
    for (unsigned i = 0; i < 96; ++i) {
        unsigned c = (unsigned char)s[i];
        if ('0' <= c && c <= '9') c -= '0';
        else if ('a' <= c && c <= 'f') c -= 'a' - 10;
        else if ('A' <= c && c <= 'F') c -= 'A' - 10;
        else return 0;
        if (i % 2) out[i/2] |= (uint8_t)c;
        else out[i/2] = (uint8_t)(c << 4);
    }
    return 1;
}

#endif

int aurm_verify_claim(AurmCtx *ctx, const uint8_t *buf, size_t len, const uint8_t *pin,
                      AurmGoal *proved) {
    if (!ctx || !buf || len > sizeof(ctx->input)) return 0;
    if (buf != ctx->input) memmove(ctx->input, buf, len);
    ctx->len = len;
    ctx->pos = 0u;

    /* 1. Header (20 bytes) */
    uint32_t magic = 0u, max_arena_bytes = 0u, lob_budget = 0u, reserved = 0u;
    uint16_t version = 0u;
    uint8_t max_trust = 0u, flags = 0u;
    if (!rd_u32(ctx, &magic) || !rd_u16(ctx, &version) ||
        !rd_u8(ctx, &max_trust) || !rd_u8(ctx, &flags) ||
        !rd_u32(ctx, &max_arena_bytes) || !rd_u32(ctx, &lob_budget) ||
        !rd_u32(ctx, &reserved)) {
        return 0;
    }
    if (magic != AURM_MAGIC || version != AURM_VERSION ||
        max_trust > 4u || flags != (pin != NULL) || reserved != 0u ||
        max_arena_bytes > AURM_MAX_ARENA_BYTES) {
        return 0;
    }

    /* 2. Flat CamArena */
    uint16_t cam_cnt = 0u, i = 0u, j = 0u;
    if (!rd_u16(ctx, &cam_cnt) || cam_cnt > AURM_MAX_CAM_NODES) return 0;
    ctx->edges = 0;
    memset(ctx->scratch.slot, 0, sizeof ctx->scratch.slot);
    for (i = 0; i < cam_cnt; ++i) {
        if (!parse_cam(ctx, i)) return 0;
        cache_prim64(ctx, &ctx->cam[i]);
    }

    /* 3. Authoritative GlobalEnv + UnfoldSet */
    uint16_t env_cnt = 0u;
    if (!rd_u16(ctx, &env_cnt) || env_cnt > AURM_MAX_ENV_ENTRIES) return 0;
    for (i = 0u; i < env_cnt; i++) {
        AurmEnvEntry *e = &ctx->env[i];
        if (!rd_u32(ctx, &e->sym_id) || !rd_u16(ctx, &e->body_h) ||
            !rd_u8(ctx, &e->env_sealed) || !rd_u8(ctx, &e->unfold_allowed)) {
            return 0;
        }
        if (e->body_h >= cam_cnt || ctx->cam[e->body_h].loose ||
            e->env_sealed > 1u || e->unfold_allowed > 1u) return 0;
    }
    if (!distinct_env_ids(ctx, env_cnt)) return 0;
    if (proved)
        for (i = 1u; i < env_cnt; i++)
            if (ctx->env[i - 1u].sym_id >= ctx->env[i].sym_id) return 0;
    resolve_word_aliases(ctx, cam_cnt, env_cnt);

    /* 4. ConvTape */
    uint32_t poly_charge = 0;
    int unsafe_scalar_subst = 0;
    uint16_t conv_cnt = 0u, target_lhs = 0u, target_rhs = 0u;
    if (!rd_u16(ctx, &conv_cnt) || !rd_u16(ctx, &target_lhs) || !rd_u16(ctx, &target_rhs)) return 0;
    if (conv_cnt == 0u || conv_cnt > AURM_MAX_CONV_STEPS ||
        target_lhs >= cam_cnt || target_rhs >= cam_cnt) {
        return 0;
    }

    for (i = 0u; i < conv_cnt; i++) {
        uint8_t op = 0u;
        if (!rd_u8(ctx, &op)) return 0;
        if (op == OP_REFL) {
            uint16_t h = 0u;
            if (!rd_u16(ctx, &h) || h >= cam_cnt) return 0;
            ctx->conv_lhs[i] = h;
            ctx->conv_rhs[i] = h;
        } else if (op == OP_SYMM) {
            uint16_t prev = 0u;
            if (!rd_u16(ctx, &prev) || prev >= i) return 0;
            ctx->conv_lhs[i] = ctx->conv_rhs[prev];
            ctx->conv_rhs[i] = ctx->conv_lhs[prev];
        } else if (op == OP_TRANS) {
            uint16_t lidx = 0u, ridx = 0u;
            if (!rd_u16(ctx, &lidx) || !rd_u16(ctx, &ridx) || lidx >= i || ridx >= i) return 0;
            if (ctx->conv_rhs[lidx] != ctx->conv_lhs[ridx]) return 0;
            ctx->conv_lhs[i] = ctx->conv_lhs[lidx];
            ctx->conv_rhs[i] = ctx->conv_rhs[ridx];
        } else if (op == OP_PRIM64_BIN) {
            uint8_t bop = 0u;
            uint16_t lh = 0u, rh = 0u;
            if (!rd_u8(ctx, &bop) || !rd_u16(ctx, &lh) || !rd_u16(ctx, &rh)) return 0;
            if (bop > 4u || lh >= cam_cnt || rh >= cam_cnt) return 0;
            const AurmCamNode *ln = &ctx->cam[lh];
            const AurmCamNode *rn = &ctx->cam[rh];
            if (!bin_node(ctx, ln) || ln->value != bop || !lit_node(ctx, rn)) return 0;
            const AurmCamNode *a = &ctx->cam[child(ctx, ln, 0)];
            const AurmCamNode *b = &ctx->cam[child(ctx, ln, 1)];
            if (!lit_node(ctx, a) || !lit_node(ctx, b)) return 0;
            if (rn->value != eval_bin_prim64(ctx, bop, a->value, b->value)) return 0;
            ctx->conv_lhs[i] = lh;
            ctx->conv_rhs[i] = rh;
        } else if (op == OP_DELTA_UNFOLD) {
            uint16_t lh = 0u, rh = 0u;
            int found = 0;
            if (!rd_u16(ctx, &lh) || !rd_u16(ctx, &rh) || lh >= cam_cnt || rh >= cam_cnt) return 0;
            const AurmCamNode *ln = &ctx->cam[lh];
            if (ln->opaque || ln->tag != CAM_CONST) return 0;
            for (j = 0u; j < env_cnt; j++) {
                if (ctx->env[j].sym_id == ln->value) {
                    /* Authoritative environment-owned seal check (ignores the call-site flag) */
                    if (ctx->env[j].env_sealed != 0u && ctx->env[j].unfold_allowed == 0u) return 0;
                    if (ctx->env[j].body_h != rh) return 0;
                    found = 1;
                    break;
                }
            }
            if (!found) return 0;
            ctx->conv_lhs[i] = lh;
            ctx->conv_rhs[i] = rh;
        } else if (op == OP_BETA_CUT) {
            uint16_t lh = 0u, rh = 0u;
            if (!rd_u16(ctx, &lh) || !rd_u16(ctx, &rh) || lh >= cam_cnt || rh >= cam_cnt) return 0;
            const AurmCamNode *ln = &ctx->cam[lh];
            if (ln->opaque || ln->tag != CAM_CUT) return 0;
            if ((ln->value == 1 || ln->value == 3) && !ctx->cam[child(ctx, ln, 0)].is_value) return 0;
            if (ctx->cam[child(ctx, ln, 1)].taint || (ln->taint && !ctx->cam[rh].taint)) return 0;
            beta_begin(ctx, cam_cnt);
            if (ctx->cam[child(ctx, ln, 0)].taint && !uses_bound_word(ctx, child(ctx, ln, 2), 0, 1)) return 0;
            if (!ctx->cam[child(ctx, ln, 0)].pure && uses_bound_word(ctx, child(ctx, ln, 2), 0, 0))
                unsafe_scalar_subst = 1;
            if (ctx->spent ||
                !subst_eq(ctx, rh, child(ctx, ln, 2), child(ctx, ln, 0), 0, 0, 0)) return 0;
            ctx->conv_lhs[i] = lh;
            ctx->conv_rhs[i] = rh;
        } else if (op == OP_CONG_KIDS || op == OP_NORM_POLY_EQ) {
            uint16_t lh, rh;
            if (!rd_u16(ctx, &lh) || !rd_u16(ctx, &rh) || lh >= cam_cnt || rh >= cam_cnt) return 0;
            if (op == OP_CONG_KIDS) {
                if (!check_kids(ctx, i, &ctx->cam[lh], &ctx->cam[rh])) return 0;
            } else {
                poly_charge = 49152;
                if (!check_poly(ctx, cam_cnt, lh, rh)) return 0;
            }
            ctx->conv_lhs[i] = lh;
            ctx->conv_rhs[i] = rh;
        } else if (op == OP_SWEEP_CONG) {
            uint16_t lh = 0u, rh = 0u;
            if (!rd_u16(ctx, &lh) || !rd_u16(ctx, &rh) || lh >= cam_cnt || rh >= cam_cnt) return 0;
            if (!check_sweep_cong(ctx, cam_cnt, i, lh, rh)) return 0;
            ctx->conv_lhs[i] = lh;
            ctx->conv_rhs[i] = rh;
        } else if (op == OP_NORM_EVAL) {
            uint16_t lh = 0u, rh = 0u, fuel = 0u;
            uint64_t vl = 0u, vr = 0u;
            if (!rd_u16(ctx, &lh) || !rd_u16(ctx, &rh) || !rd_u16(ctx, &fuel)) return 0;
            if (lh >= cam_cnt || rh >= cam_cnt) return 0;
            if (!eval_prim64_node(ctx, lh, fuel, &vl) || !eval_prim64_node(ctx, rh, fuel, &vr)) return 0;
            if (vl != vr) return 0;
            ctx->conv_lhs[i] = lh;
            ctx->conv_rhs[i] = rh;
        } else {
            return 0;
        }
    }
    if (poly_charge && (unsafe_scalar_subst || !env_grounded(ctx, cam_cnt, env_cnt))) return 0;
    if (ctx->conv_lhs[conv_cnt - 1u] != target_lhs || ctx->conv_rhs[conv_cnt - 1u] != target_rhs) {
        return 0;
    }
    /* The digest table shares scratch with the derivation phase below. */
    if (proved) {
        goal_digests(ctx, cam_cnt, env_cnt, target_lhs, target_rhs, proved);
        proved->max_trust = max_trust;
    }

    /* 5. GroundArena */
    uint16_t gnode_cnt = 0u, gchild_cnt = 0u;
    if (!rd_u16(ctx, &gnode_cnt) || gnode_cnt > AURM_MAX_GNODES) return 0;
    for (i = 0u; i < gnode_cnt; i++) {
        AurmGNode *gn = &ctx->scratch.deriv.gnodes[i];
        uint8_t k;
        if (!rd_u32(ctx, &gn->sym_tag) || !rd_u8(ctx, &gn->arity) || gn->arity > AURM_MAX_ARITY) return 0;
        if ((uint32_t)gchild_cnt + (uint32_t)gn->arity > AURM_MAX_GCHILDREN) return 0;
        gn->child_off = gchild_cnt;
        for (k = 0u; k < gn->arity; k++) {
            uint16_t ch = 0u;
            if (!rd_u16(ctx, &ch) || ch >= i) return 0;
            ctx->scratch.deriv.gchildren[gchild_cnt++] = ch;
        }
    }

    /* 6. RuleSchema table */
    const size_t rule_start = ctx->pos;
    uint16_t rule_cnt = 0u, rprem_cnt = 0u, schema_cnt = 0u, schild_cnt = 0u;
    if (!rd_u16(ctx, &rule_cnt) || rule_cnt > AURM_MAX_RULES) return 0;
    for (i = 0u; i < rule_cnt; i++) {
        AurmRuleEntry *re = &ctx->scratch.deriv.rules[i];
        uint8_t k;
        if (!rd_u32(ctx, &re->rule_id) || !rd_u8(ctx, &re->min_trust) ||
            !rd_u16(ctx, &re->lob_cost) || !rd_u8(ctx, &re->prem_cnt)) {
            return 0;
        }
        if (re->min_trust > 4u || re->prem_cnt > AURM_MAX_ARITY) return 0;
        if ((uint32_t)rprem_cnt + (uint32_t)re->prem_cnt > AURM_MAX_RULE_PREMS) return 0;
        re->prem_off = rprem_cnt;
        for (k = 0u; k < re->prem_cnt; k++) {
            uint16_t sidx = 0u;
            if (!parse_schema_term(ctx, &schema_cnt, &schild_cnt, AURM_MAX_SCHEMA_DEPTH, &sidx)) return 0;
            ctx->scratch.deriv.rule_prems[rprem_cnt++] = sidx;
        }
        if (!parse_schema_term(ctx, &schema_cnt, &schild_cnt, AURM_MAX_SCHEMA_DEPTH, &re->concl_s)) {
            return 0;
        }
    }

    if (pin) {
        uint8_t digest[48];
        compute_rules_digest384(ctx, ctx->input + rule_start, ctx->pos - rule_start, digest);
        if (memcmp(pin, digest, sizeof digest)) return 0;
    } else if (!trusted_kernel_rules(ctx, rule_cnt, target_lhs, target_rhs)) return 0;

    /* 7. CamHandle-Indexed ArenaDerivTape */
    uint16_t deriv_cnt = 0u, target_concl = 0u;
    if (!rd_u16(ctx, &deriv_cnt) || !rd_u16(ctx, &target_concl)) return 0;
    if (deriv_cnt == 0u || deriv_cnt > AURM_MAX_DERIV_STEPS || target_concl >= gnode_cnt) return 0;

    uint32_t lob_rem = lob_budget;
    for (i = 0u; i < deriv_cnt; i++) {
        uint16_t rule_idx = 0u, concl_h = 0u;
        uint8_t bind_cnt = 0u, prem_cnt = 0u, k = 0u;
        HandleBind binds[AURM_MAX_BINDS_PER_STEP];
        if (!rd_u16(ctx, &rule_idx) || rule_idx >= rule_cnt) return 0;
        const AurmRuleEntry *re = &ctx->scratch.deriv.rules[rule_idx];
        if (re->min_trust > max_trust || (uint32_t)re->lob_cost > lob_rem) return 0;
        if (!rd_u8(ctx, &bind_cnt) || bind_cnt > AURM_MAX_BINDS_PER_STEP) return 0;
        for (k = 0u; k < bind_cnt; k++) {
            if (!rd_u16(ctx, &binds[k].var_id) || !rd_u16(ctx, &binds[k].ground_h)) return 0;
            if (binds[k].ground_h >= gnode_cnt) return 0;
        }
        if (!rd_u8(ctx, &prem_cnt) || prem_cnt != re->prem_cnt) return 0;
        for (k = 0u; k < prem_cnt; k++) {
            uint16_t pidx = 0u;
            if (!rd_u16(ctx, &pidx) || pidx >= i) return 0;
            uint16_t prem_gh = ctx->scratch.deriv.deriv_concl[pidx];
            if (!match_schema_handle(ctx, gnode_cnt, binds, bind_cnt,
                                     ctx->scratch.deriv.rule_prems[re->prem_off + k],
                                     prem_gh, AURM_MAX_SCHEMA_DEPTH)) {
                return 0;
            }
        }
        if (!rd_u16(ctx, &concl_h) || concl_h >= gnode_cnt) return 0;
        if (!match_schema_handle(ctx, gnode_cnt, binds, bind_cnt, re->concl_s, concl_h, AURM_MAX_SCHEMA_DEPTH)) {
            return 0;
        }
        lob_rem -= (uint32_t)re->lob_cost;
        ctx->scratch.deriv.deriv_concl[i] = concl_h;
    }

    if (ctx->scratch.deriv.deriv_concl[deriv_cnt - 1u] != target_concl) return 0;
    if (proved && !pin && !concludes_pair(ctx, target_concl, target_lhs, target_rhs)) return 0;

    /* Reject trailing garbage bytes */
    if (ctx->pos != ctx->len) return 0;

    /* 8. SpaceBank quota watermark check */
    uint32_t used_arena_bytes =
        (uint32_t)len + cam_cnt * 48u + ctx->edges * 10u +
        env_cnt * 8u + conv_cnt * 4u + gnode_cnt * 24u +
        rule_cnt * 28u + schema_cnt * 10u + deriv_cnt * 2u + poly_charge;
    if (used_arena_bytes > max_arena_bytes || max_arena_bytes > AURM_MAX_ARENA_BYTES) {
        return 0;
    }

    return 1;
}

int aurm_verify_bytes(AurmCtx *ctx, const uint8_t *buf, size_t len, const uint8_t *pin) {
    return aurm_verify_claim(ctx, buf, len, pin, NULL);
}

int aurm_verify_goal(AurmCtx *ctx, const uint8_t *buf, size_t len, const uint8_t *pin,
                     const AurmGoal *goal) {
    AurmGoal proved;
    return goal && aurm_verify_claim(ctx, buf, len, pin, &proved) && goal_matches(ctx, &proved, goal);
}

#ifndef AURM_NO_MAIN
/* Unbuffered descriptor IO avoids heap-backed stream buffers. */
static int check_input(AurmCtx *ctx, int fd, const uint8_t *pin, AurmGoal *proved) {
    size_t n = 0;
    while (n < sizeof ctx->input) {
        size_t remaining = sizeof ctx->input - n;
        ssize_t got = read(fd, ctx->input + n, remaining);
        if (got < 0 && errno == EINTR) continue;
        if (got < 0 || (size_t)got > remaining) return 0;
        if (!got) return aurm_verify_claim(ctx, ctx->input, n, pin, proved);
        n += (size_t)got;
    }
    /* A full buffer is valid only if the next read observes EOF. */
    uint8_t extra;
    ssize_t got;
    do {
        got = read(fd, &extra, 1);
    } while (got < 0 && errno == EINTR);
    return got == 0 && aurm_verify_claim(ctx, ctx->input, n, pin, proved);
}

static char *put_hex(AurmCtx *ctx, char *out, const uint8_t d[48]) {
    (void)ctx;
    for (unsigned i = 0; i < 48; ++i) {
        *out++ = "0123456789abcdef"[d[i] >> 4];
        *out++ = "0123456789abcdef"[d[i] & 15];
    }
    *out++ = ' ';
    return out;
}

/* aurorac-micro [--rule-digest D] [--goal LHS RHS ENV TRUST | --print-goal] [file | -] */
int main(int argc, char **argv) {
    AurmCtx storage;
    AurmCtx *ctx = &storage;
    uint8_t digest[48];
    const uint8_t *pin = NULL;
    AurmGoal goal, proved;
    int mode = 0;
    int i = 1;
    if (i < argc && !strcmp(argv[i], "--rule-digest")) {
        if (i + 1 >= argc || !parse_digest(ctx, argv[i + 1], digest)) return 2;
        pin = digest;
        i += 2;
    }
    if (i < argc && !strcmp(argv[i], "--goal")) {
        if (i + 4 >= argc || !parse_digest(ctx, argv[i + 1], goal.lhs) ||
            !parse_digest(ctx, argv[i + 2], goal.rhs) || !parse_digest(ctx, argv[i + 3], goal.env) ||
            argv[i + 4][0] < '0' || argv[i + 4][0] > '4' || argv[i + 4][1]) return 2;
        goal.max_trust = (uint8_t)(argv[i + 4][0] - '0');
        mode = 1;
        i += 5;
    } else if (i < argc && !strcmp(argv[i], "--print-goal")) {
        mode = 2;
        i += 1;
    }
    if (argc > i + 1) return 2;
    int fd = (i == argc || !strcmp(argv[i], "-")) ? STDIN_FILENO : open(argv[i], O_RDONLY);
    int ok = fd >= 0 && check_input(ctx, fd, pin, mode ? &proved : NULL);
    if (fd >= 0 && fd != STDIN_FILENO) close(fd);
    if (ok && mode == 1) ok = goal_matches(ctx, &proved, &goal);
    if (ok && mode == 2) {
        /* The four words are the arguments of --goal for this bundle. */
        char line[3 * 97 + 2], *end = line;
        end = put_hex(ctx, end, proved.lhs);
        end = put_hex(ctx, end, proved.rhs);
        end = put_hex(ctx, end, proved.env);
        *end++ = (char)('0' + proved.max_trust);
        *end++ = '\n';
        return write(STDOUT_FILENO, line, sizeof line) == (ssize_t)sizeof line ? 0 : 2;
    }
    if (write(STDOUT_FILENO, ok ? "ACCEPT\n" : "REJECT\n", 7) != 7) return 2;
    return ok ? 0 : 1;
}
#endif
