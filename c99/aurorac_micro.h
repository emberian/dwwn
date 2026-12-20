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
    uint64_t evaluated;
    uint16_t header, bytes, off, height;
    uint8_t tag, kind, arity, opaque;
    uint8_t hidden, taint, pure, is_value;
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
    /* Environment closure, individual conversion instructions and derivation
     * replay have disjoint scratch lifetimes. All referenced entries are
     * initialized within their own phase. The input and CAM stay live throughout. */
    union {
        struct {
            /* A separate loose bit handles both zero and UINT64_MAX. */
            uint64_t max_loose[AURM_MAX_CAM_NODES];
            uint8_t loose[AURM_MAX_CAM_NODES];
        } env;
        uint16_t uf[AURM_MAX_CAM_NODES];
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

/* Returns 1 for acceptance, 0 for refusal. Pass NULL for the built-in
 * two rules, or a caller-owned 48-byte rule digest outside the context.
 * Different calls may share read-only input but require distinct contexts
 * while running concurrently. Input may also be staged in ctx->input. */
int aurm_verify_bytes(AurmCtx *ctx, const uint8_t *buf, size_t len, const uint8_t *pin);

#endif
