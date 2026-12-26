/* SPDX-License-Identifier: AGPL-3.0-only
 * Exercise private pool operations without adding a production test API. */
#define AURM_NO_MAIN
#include "aurorac_micro.c"
#include <stdio.h>
#include <time.h>

static int boundaries(AurmCtx *ctx) {
    AurmTerm *a = ctx->scratch.ring.terms;
    const AurmPoly x = {0, 2}, y = {2, 2};
    /* (1 + x)(1 - x) = 1 - x^2. Four terms are charged even though
     * both cross terms cancel. Constants precede nonempty monomials. */
    a[0] = a[2] = (AurmTerm){1, 0, {0}};
    a[1] = (AurmTerm){1, 1, {7}};
    a[3] = (AurmTerm){UINT64_MAX, 1, {7}};
    AurmPoly z = {AURM_POLY_CAP - 3, 0};
    if (combine(ctx, &z, x, y, 2) || combine(ctx, &z, x, y, 1)) return 0;
    --z.off;
    const AurmTerm *out = a + z.off;
    if (!combine(ctx, &z, x, y, 2) || z.len != 2 ||
        out[0].coeff != 1 || out[0].degree ||
        out[1].coeff != UINT64_MAX || out[1].degree != 2 ||
        out[1].atoms[0] != 7 || out[1].atoms[1] != 7) return 0;
    z.len = 0;
    if (!combine(ctx, &z, x, y, 1) || z.len != 1 || out[0].coeff != 2 ||
        out[0].degree != 1 || out[0].atoms[0] != 7) return 0;
    z.len = 0;
    if (!combine(ctx, &z, x, y, 0) || z.len != 1 || out[0].coeff != 2 ||
        out[0].degree != 0) return 0;
    z.len = 0;
    if (!combine(ctx, &z, x, (AurmPoly){2, 0}, 2) || z.len) return 0;

    /* Even a coefficient product that wraps to zero must pass the degree test. */
    const AurmPoly u = {0, 1}, v = {1, 1};
    a[0] = a[1] = (AurmTerm){UINT64_C(1) << 32, 8, {0}};
    if (!combine(ctx, &z, u, v, 2) || z.len) return 0;
    a[1].degree = 9;
    if (combine(ctx, &z, u, v, 2)) return 0;
    a[1] = (AurmTerm){3, 8, {0}};
    return combine(ctx, &z, u, v, 2) && z.len == 1 &&
           out[0].coeff == (UINT64_C(3) << 32) && out[0].degree == 16;
}

/* At the handle interface, (x + y)^2 - (x^2 + y^2) = 0 + 2xy, not xy.
 * Include the literal-zero case and both orders of the mixed monomial. */
static int shared_square(AurmCtx *ctx) {
    ctx->cam[0] = ctx->cam[1] = (AurmCamNode){.tag = CAM_BVAR, .pure = 1};
    ctx->cam[1].value = 1;
    ctx->cam[2] = ctx->cam[3] = (AurmCamNode){.tag = CAM_PRIM, .kind = 1, .pure = 1};
    ctx->cam[3].value = 2;
    const uint16_t ops[][3] = {
        {0, 0, 1}, {2, 4, 4}, {2, 0, 0}, {2, 1, 1}, {0, 6, 7},
        {1, 5, 8}, {2, 0, 1}, {2, 3, 10}, {0, 2, 11}
    };
    for (unsigned i = 0; i < sizeof ops / sizeof *ops; ++i) {
        ctx->cam[4 + i] = (AurmCamNode){.tag = CAM_PRIM, .kind = 2, .pure = 1,
                                        .arity = 2, .off = 2*i, .value = ops[i][0]};
        ctx->child[2*i] = ops[i][1];
        ctx->child[2*i + 1] = ops[i][2];
    }
    return check_poly(ctx, 13, 9, 12) && !check_poly(ctx, 13, 9, 10);
}

int main(void) {
    static AurmCtx ctx;
    if (!boundaries(&ctx) || !shared_square(&ctx)) return 1;
    /* Multiply disjoint sums with the larger handles first. The product
     * arrives column-major, while canonical output is row-major. */
    AurmTerm *a = ctx.scratch.ring.terms;
    const AurmPoly x = {24, 24}, y = {0, 24};
    for (unsigned i = 0; i < 48; ++i)
        a[i] = (AurmTerm){i + 1, 1, {(uint16_t)i}};
    const clock_t start = clock();
    for (unsigned n = 0; n < 512; ++n) {
        AurmPoly z = {AURM_POLY_CAP - 576, 0};
        a[0].coeff = n + 1;
        if (!combine(&ctx, &z, x, y, 2) || z.len != 576) return 1;
        for (unsigned i = 0; i < 24; ++i)
            for (unsigned j = 24; j < 48; ++j) {
                const AurmTerm *t = &a[z.off + i*24 + j - 24];
                if (t->degree != 2 || t->atoms[0] != i || t->atoms[1] != j ||
                    t->coeff != (i ? i + 1 : n + 1) * (j + 1)) return 1;
            }
    }
    printf("AURM 512 products of 24 x 24 terms with checks: %.3f ms CPU\n",
           1000.0 * (clock() - start) / CLOCKS_PER_SEC);
    return 0;
}
