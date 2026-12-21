/* AURM v2 reentrant verifier. Copyright (c) 2026. Released under AGPL-3.0. */
#ifndef AURORAC_MICRO_H
#define AURORAC_MICRO_H

#include <stdint.h>
#include <stddef.h>

#define AURM_MAX_INPUT_BYTES       16384u
#define AURM_MAX_CAM_NODES         1024u
#define AURM_MAX_ENV_ENTRIES       64u
#define AURM_MAX_CONV_STEPS        1024u
#define AURM_MAX_GNODES            256u
#define AURM_MAX_GCHILDREN         2048u
#define AURM_MAX_RULES             32u
#define AURM_MAX_RULE_PREMS        256u
#define AURM_MAX_SCHEMAS           256u
#define AURM_MAX_SCHILDREN         512u
#define AURM_MAX_DERIV_STEPS       256u
#define AURM_MAX_BINDS_PER_STEP    16u
#define AURM_MAX_ARITY             8u
#define AURM_MAX_SCHEMA_DEPTH      16u

#define AURM_MAX_EDGES    2048u
#define AURM_POLY_CAP     1024u
#define AURM_MAX_DEGREE   16u

typedef struct {
    uint64_t value;    /* variable, symbol id, literal or binary opcode */
    /* A node with nonzero height is closed arithmetic and caches its value.
     * A loose node records its greatest free de Bruijn index instead. */
    union { uint64_t evaluated, max_loose; } u;
    uint16_t header, bytes, off, height;
    uint8_t tag, kind, arity;
    uint8_t opaque : 1, hidden : 1, taint : 1, pure : 1, is_value : 1, loose : 1;
} AurmCamNode;

typedef struct {
    uint32_t sym_id;
    uint16_t body_h;
    uint8_t  env_sealed;
    uint8_t  unfold_allowed;
} AurmEnvEntry;

typedef struct {
    uint32_t sym_tag;
    uint16_t child_off;
    uint8_t  arity;
    uint8_t  pad;
} AurmGNode;

typedef struct {
    uint32_t sym_tag;
    uint16_t var_or_off;
    uint8_t  kind;
    uint8_t  arity;
} AurmSchemaNode;

typedef struct {
    uint32_t rule_id;
    uint16_t lob_cost;
    uint16_t prem_off;
    uint16_t concl_s;
    uint8_t  min_trust;
    uint8_t  prem_cnt;
} AurmRuleEntry;

typedef struct {
    uint64_t coeff;
    uint8_t degree;
    uint16_t atoms[AURM_MAX_DEGREE];
} AurmTerm;
typedef struct { uint16_t off, len; } AurmPoly;

/* Caller-owned storage. No initialization required, including after a refusal.
 * Fields describe internal layout only. No pointers survive a call. */
typedef struct AurmCtx {
    size_t len, pos;
    uint8_t input[AURM_MAX_INPUT_BYTES];
    AurmCamNode cam[AURM_MAX_CAM_NODES];
    AurmEnvEntry env[AURM_MAX_ENV_ENTRIES];
    uint16_t conv_lhs[AURM_MAX_CONV_STEPS];
    uint16_t conv_rhs[AURM_MAX_CONV_STEPS];
    uint16_t child[AURM_MAX_EDGES];
    uint64_t scope[AURM_MAX_EDGES];
    uint16_t edges;
    /* Calls left to the running beta step or congruence sweep, and whether
     * it asked for more. */
    uint8_t spent;
    uint32_t work;
    /* Environment closure, individual conversion instructions and derivation
     * replay have disjoint scratch lifetimes. All referenced entries are
     * initialized within their own phase. The input and CAM stay live throughout. */
    union {
        /* Parsing. Open addressing over node contents, storing handle + 1.
         * Twice the node capacity keeps probe sequences short. */
        uint16_t slot[2 * AURM_MAX_CAM_NODES];
        /* One beta step. Each node remembers the last binder depth at which
         * a traversal finished and, for the two comparisons, the unique
         * handle of the result. least is a lower bound on the node's free
         * variables: below it the result does not depend on the depth. */
        struct {
            uint64_t depth[2][AURM_MAX_CAM_NODES];  /* substitution, lifting */
            uint64_t lift[AURM_MAX_CAM_NODES];
            uint64_t absent[2][AURM_MAX_CAM_NODES]; /* arithmetic only, any use */
            uint64_t least[AURM_MAX_CAM_NODES];
            uint16_t image[2][AURM_MAX_CAM_NODES];
            uint8_t seen[AURM_MAX_CAM_NODES];
        } beta;
        /* One congruence sweep. A recorded mate stays congruent while the
         * forest only gains unions. */
        struct {
            uint16_t uf[AURM_MAX_CAM_NODES];
            uint16_t mate[AURM_MAX_CAM_NODES];
            uint8_t has_mate[AURM_MAX_CAM_NODES];
        } sweep;
        /* Definition check. ref is the entry a constant node names, or
         * AURM_MAX_ENV_ENTRIES for none. */
        struct {
            uint8_t ref[AURM_MAX_CAM_NODES];
            uint8_t ok[AURM_MAX_CAM_NODES];
        } env;
        struct {
            uint8_t digest[AURM_MAX_CAM_NODES][48];
            uint8_t need[AURM_MAX_CAM_NODES];
        } goal;
        struct {
            AurmTerm terms[AURM_POLY_CAP];
            AurmPoly poly[AURM_MAX_CAM_NODES];
            uint8_t need[AURM_MAX_CAM_NODES];
        } ring;
        struct {
            AurmGNode gnodes[AURM_MAX_GNODES];
            uint16_t gchildren[AURM_MAX_GCHILDREN];
            AurmRuleEntry rules[AURM_MAX_RULES];
            uint16_t rule_prems[AURM_MAX_RULE_PREMS];
            AurmSchemaNode schemas[AURM_MAX_SCHEMAS];
            uint16_t schildren[AURM_MAX_SCHILDREN];
            uint16_t deriv_concl[AURM_MAX_DERIV_STEPS];
        } deriv;
    } scratch;
} AurmCtx;

/* What an accepted bundle establishes, independently of its handle numbering.
 * lhs and rhs are structural digests of the two conversion endpoints, env of
 * the definitions the conversion may unfold, and max_trust the ceiling the
 * derivation was replayed under. See AURM.md for the exact preimages. */
typedef struct {
    uint8_t lhs[48], rhs[48], env[48];
    uint8_t max_trust;
} AurmGoal;

/* Returns 1 for acceptance, 0 for refusal. Pass NULL for the built-in
 * two rules, or a caller-owned 48-byte rule digest outside the context.
 * Different calls may share read-only input but require distinct contexts
 * while running concurrently. Input may also be staged in ctx->input.
 * Acceptance means the file contains some valid conversion between terms
 * and under definitions of its own choosing. Use aurm_verify_goal to check
 * a claim the caller already has. */
int aurm_verify_bytes(AurmCtx *ctx, const uint8_t *buf, size_t len, const uint8_t *pin);

/* As above, and report what was established. Definitions must be listed in
 * strictly increasing symbol order. With the built-in rules the derivation
 * must conclude the conversion fact for the replayed pair itself. */
int aurm_verify_claim(AurmCtx *ctx, const uint8_t *buf, size_t len, const uint8_t *pin,
                      AurmGoal *proved);

/* Accept only a bundle that establishes the caller's own endpoints under
 * the caller's own environment, at a trust ceiling no higher than goal's. */
int aurm_verify_goal(AurmCtx *ctx, const uint8_t *buf, size_t len, const uint8_t *pin,
                     const AurmGoal *goal);

#endif
