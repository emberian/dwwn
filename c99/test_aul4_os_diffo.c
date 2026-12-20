/* SPDX-License-Identifier: AGPL-3.0-only
 * Hosted runner for aurora-pbt --os-vectors. Link against the freestanding
 * object. diffo_harness.py repeats the identical run for each mutant object.
 * Exit 1 only on an observed mismatch, 2 on malformed input or runner errors. */
#include "aul4_os_fastpath.h"

#include <errno.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum { MAX_WORDS = 256, MAX_KEYS = 32, MAX_READS = 15 };
typedef struct { uint64_t v[MAX_WORDS]; size_t n; } words;

static void put(words *w, uint64_t x)
{
    if (w->n == MAX_WORDS)
        exit(2);
    w->v[w->n++] = x;
}

static bool parse(char *p, words *input, words *expected)
{
    words *w = input;
    for (;;) {
        if (*p == '=' && p[1] == '\t' && w == input) {
            w = expected;
            p += 2;
        }
        if (*p < '0' || *p > '9')
            return false;
        char *end;
        errno = 0;
        uintmax_t value = strtoumax(p, &end, 10);
        if (errno || value > UINT64_MAX)
            return false;
        put(w, (uint64_t)value);
        if (*end == '\n' && !end[1])
            return w == expected;
        if (*end != '\t')
            return false;
        p = end + 1;
    }
}

typedef struct {
    const uint64_t *entries;
    size_t count, n;
    uint64_t trace[MAX_READS];
} memory;

static uint64_t read_pte(void *ctx, uint64_t addr)
{
    memory *m = ctx;
    if (m->n == MAX_READS)
        exit(2);
    m->trace[m->n++] = addr;
    for (size_t i = 0; i < m->count; ++i)
        if (m->entries[2*i] == addr)
            return m->entries[2*i+1];
    return 0;
}

static void put_msg(words *w, aul4_msg msg)
{
    for (size_t i = 0; i < msg.count; ++i)
        put(w, msg.words[i]);
}

static void ipc(const uint64_t *v, words *w)
{
    aul4_endpoint ep = {(aul4_queue)v[0], v+6, (size_t)v[1], v[3]};
    aul4_msg msg = {v+8, 2};
    aul4_delivery d;
    bool ok = aul4_ipc_fastpath_rendezvous(&ep, v[4], msg, v[2], v[5], &d);
    put(w, ok);
    put(w, ep.queue);
    put(w, ep.count);
    put(w, ep.count ? ep.waiters[0] : 0);
    if (!ok)
        return;
    put(w, d.target);
    put(w, d.badge);
    put(w, d.charged);
    put(w, d.reply.id);
    put(w, d.reply.caller);
    put(w, d.reply.callee);
    put(w, d.reply.linear);
    put(w, d.reply.consumed);
    put_msg(w, d.msg);

    const uint64_t reply[] = {v[9], v[8]};
    aul4_msg result;
    uint64_t target;
    ok = aul4_consume_reply(&d.reply, (aul4_msg){reply, 2}, &target, &result);
    put(w, ok);
    if (ok) {
        put(w, target);
        put(w, d.reply.linear);
        put(w, d.reply.consumed);
        aul4_msg second;
        put(w, aul4_consume_reply(&d.reply, msg, &target, &second));
        put_msg(w, result);
    }
}

static void epoch(uint64_t g, size_t target, unsigned shape, words *w)
{
    const size_t p = shape == 1 ? 3 : shape == 2 ? 5 : 1;
    aurora_epoch_slot slots[] = {
        {g,   0,                    0, 0, true, false},
        {g+1, g,                    0, 1, true, true},
        {g+2, g+p+(shape == 3),     p, 2, true, true},
        {g+3, g+2,                  2, 3, true, true},
        {g+4, g,                    0, 1, true, true}
    };
    for (size_t i = 0; i < 5; ++i)
        put(w, aurora_epoch_cap_live(slots, 5, i, g+i));
    aurora_epoch_arena_revoke_o1(slots, 5, target);
    for (size_t i = 0; i < 5; ++i)
        put(w, aurora_epoch_cap_live(slots, 5, i, g+i));
    for (size_t i = 0; i < 5; ++i)
        put(w, slots[i].gen);
}

static bool evaluate(const char *tag, const uint64_t *v, size_t n, words *w)
{
    if (!strcmp(tag, "walk")) {
        if (n < 7 || v[6] > (MAX_WORDS-7)/2 || n != 7+2*v[6])
            return false;
        memory m = {v+7, (size_t)v[6], 0, {0}};
        aul4_page page;
        put(w, aul4_sv39_check_canonical(v[0]));
        bool ok = aul4_walk_twostage_adu(v[0], v[1], v[2], v[3], v[4], v[5], read_pte, &m, &page);
        put(w, ok);
        put(w, ok ? page.page_base + (v[0] & 4095) : 0);
        put(w, ok ? page.perms : 0);
        if (ok) {
            const uint64_t vpn = v[0] >> 12;
            const aul4_tlb_slot fill = {true, page};
            aul4_page cached;
            put(w, aul4_direct_tlb_lookup(&fill, 1, vpn, vpn, &cached) == AUL4_HIT
                   && cached.store_ready);
        }
        for (size_t i = 0; i < m.n; ++i)
            put(w, m.trace[i]);
    } else if (!strcmp(tag, "tlb") && n == 2) {
        const aul4_tlb_slot slots[] = {
            {true, {0x12345000, AUL4_R | AUL4_X, false}}, {false, {0, 0, false}},
            {true, {0x45678000, AUL4_R | AUL4_W, true}}
        };
        aul4_page page;
        aul4_tlb_result status = aul4_direct_tlb_lookup(slots, 3, v[0], v[1], &page);
        put(w, status);
        if (status == AUL4_HIT) {
            put(w, page.page_base);
            put(w, page.perms);
        }
    } else if (!strcmp(tag, "ipc") && n == 10 && v[0] <= 2 && v[1] <= 2) {
        ipc(v, w);
    } else if (!strcmp(tag, "notify") && n == 2) {
        put(w, aul4_notify_signal(v[0], v[1]));
    } else if (!strcmp(tag, "epoch") && n == 3 && v[1] <= 5 && v[2] <= 3) {
        epoch(v[0], (size_t)v[1], (unsigned)v[2], w);
    } else if (!strcmp(tag, "lease") && n == 5 && v[1] <= 2 && v[3] <= 3) {
        aurora_gen_lease s = {v[2], (aurora_lease_state)v[1], v[0]};
        put(w, aurora_gen_lease_validate(&s, v[4]));
        put(w, aurora_gen_lease_step(&s, (aurora_lease_op)v[3], v[4]));
        put(w, s.state);
        put(w, s.gen);
    } else if (!strcmp(tag, "merge")) {
        if (n < 2 || v[0] > MAX_KEYS || v[1] > MAX_KEYS - v[0] || n != 2+4*(v[0]+v[1]))
            return false;
        aurora_nullifier keys[MAX_KEYS], out[MAX_KEYS];
        const size_t count = (size_t)(v[0]+v[1]);
        for (size_t i = 0; i < count; ++i)
            for (size_t j = 0; j < 4; ++j)
                keys[i].limb[j] = v[2+4*i+j];
        bool ok = aurora_mode_b_merge_nullifiers(keys, v[0], keys+v[0], v[1], out, MAX_KEYS);
        put(w, ok);
        if (ok)
            for (size_t i = 0; i < count; ++i)
                for (size_t j = 0; j < 4; ++j)
                    put(w, out[i].limb[j]);
    } else if (!strcmp(tag, "past") && n == 2) {
        aurora_u128 p = aurora_past_8x8_recombine_clmul64(v[0], v[1]);
        put(w, aurora_past_8x8_recombine_u64(v[0], v[1]));
        put(w, p.lo);
        put(w, p.hi);
    } else {
        return false;
    }
    return true;
}

/* Representation guards with no Lean Nat counterpart. */
static bool check_bounds(void)
{
    aurora_epoch_slot slots[] = {
        {UINT64_MAX, 0, 0, 1, true, false}, {0, UINT64_MAX, 0, 1, true, true}
    };
    aurora_gen_lease s = {UINT64_MAX, AURORA_CANCELING, true};
    aurora_nullifier key = {{1,2,3,4}}, out;
    memory empty = {NULL, 0, 0, {0}};
    aul4_page page;
    return !aul4_walk_twostage_adu(0, UINT64_C(1) << 41, 0, true, false, false,
                                   read_pte, &empty, &page) && !empty.n
        && !aurora_epoch_cap_live(slots, 2, 1, 0)
        && !aurora_epoch_arena_revoke_o1(slots, 2, 0) && slots[0].gen == UINT64_MAX
        && !aurora_gen_lease_step(&s, AURORA_REAP, UINT64_MAX)
        && s.gen == UINT64_MAX && s.state == AURORA_CANCELING
        && !aurora_mode_b_merge_nullifiers(&key, 1, &key, 0, &out, 0);
}

int main(void)
{
    char line[8192];
    size_t count = 0;
    if (!check_bounds()) {
        fputs("C representation guard failed\n", stderr);
        return 2;
    }
    while (fgets(line, sizeof line, stdin)) {
        char *fields = strchr(line, '\t');
        if (!fields)
            return 2;
        *fields++ = '\0';
        words input = {{0},0}, expected = {{0},0}, actual = {{0},0};
        if (!parse(fields, &input, &expected) || !evaluate(line, input.v, input.n, &actual)) {
            fprintf(stderr, "invalid vector at row %zu\n", count+1);
            return 2;
        }
        size_t i = 0;
        while (i < actual.n && i < expected.n && actual.v[i] == expected.v[i])
            ++i;
        if (i != actual.n || i != expected.n) {
            printf("mismatch\t%zu\t%s\t%zu\t", count, line, i);
            if (i < expected.n) printf("%" PRIu64, expected.v[i]); else printf("end");
            putchar('\t');
            if (i < actual.n) printf("%" PRIu64, actual.v[i]); else printf("end");
            putchar('\n');
            return 1;
        }
        ++count;
    }
    if (ferror(stdin) || !count)
        return 2;
    printf("matched\t%zu\n", count);
    return 0;
}
