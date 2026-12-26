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
#include <time.h>

enum { MAX_WORDS = 16384, MAX_KEYS = 32, MAX_READS = 15 };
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

static void epoch(uint64_t g, size_t target, unsigned shape, words *w)
{
    const size_t p = shape == 1 ? 3 : shape == 2 ? 5 : 1;
    aurora_epoch_slot slots[] = {
        {g,   0,                    0, 0, true, false},
        {g+1, g,                    0, 1, true, true},
        {g+2, g+p-(shape == 3),     p, 2, true, true},
        {g+3, g+2,                  2, 3, true, true},
        {g+4, g,                    0, 1, true, true}
    };
    bool before[5];
    for (size_t i = 0; i < 5; ++i)
        before[i] = aurora_epoch_cap_live(slots, 5, i, g+i);
    put(w, aurora_epoch_arena_revoke_o1(slots, 5, target));
    for (size_t i = 0; i < 5; ++i)
        put(w, before[i]);
    for (size_t i = 0; i < 5; ++i)
        put(w, aurora_epoch_cap_live(slots, 5, i, g+i));
    for (size_t i = 0; i < 5; ++i)
        put(w, slots[i].gen);
}

/* Tables for one kernel instance. Objects created by a script start at 100. */
enum { OBJS = 140, SLOTS = 64, REPLIES = 32, FIRST_OBJ = 100, FIRST_SLOT = 19 };
typedef struct {
    aul4_tcb tcbs[OBJS];
    aul4_endpoint eps[OBJS];
    aul4_notification ntfns[OBJS];
    aul4_sched_ctx scheds[OBJS];
    aul4_cnode cnodes[OBJS];
    aul4_region alloc[OBJS];
    aul4_bank banks[OBJS];
    aurora_epoch_slot epochs[SLOTS];
    uint64_t badges[SLOTS];
    aul4_reply_slot replies[REPLIES];
    aul4_refill refills[3][4];
} kernel_storage;

static aul4_kernel empty_kernel(kernel_storage *m)
{
    memset(m, 0, sizeof *m);
    return (aul4_kernel){
        .tcbs = m->tcbs, .eps = m->eps, .ntfns = m->ntfns, .scheds = m->scheds,
        .cnodes = m->cnodes, .alloc = m->alloc, .banks = m->banks, .max_objs = OBJS,
        .epochs = m->epochs, .badges = m->badges, .max_slots = SLOTS,
        .replies = m->replies, .max_replies = REPLIES,
        .next_obj = FIRST_OBJ, .next_slot = FIRST_SLOT
    };
}

static aul4_cap object_cap(aul4_kind kind, uint64_t obj, uint16_t rights, uint64_t slot)
{
    return (aul4_cap){AUL4_CAP_OBJECT, kind, rights, obj, UINT64_C(1) << 32, slot, 0};
}

static aul4_cap node_cap(uint64_t node, uint64_t slot)
{
    return (aul4_cap){AUL4_CAP_NODE, AUL4_CNODE, UINT16_MAX, node, UINT64_MAX, slot, 0};
}

/* The same state as KernelScript.bootState. The dump taken before the first
 * event of every row compares the two. */
static aul4_kernel boot_kernel(kernel_storage *m, uint64_t variant)
{
    aul4_kernel k = empty_kernel(m);
    k.root = (aul4_boot_region){1, 0x1000, 0x2000, 0x1000};
    m->banks[0].present = m->banks[1].present = true;
    for (size_t i = 0; i < FIRST_SLOT; ++i)
        m->epochs[i].present = true;
    m->epochs[11] = (aurora_epoch_slot){0, 0, 0, 1, true, true};
    m->badges[0] = 42;
    m->badges[1] = 4;
    m->badges[6] = 0x55;
    m->badges[11] = 9;
    m->badges[13] = 21;
    m->badges[15] = 8;
    m->badges[16] = 77;
    m->badges[18] = UINT64_C(0x8000000000000001);

    for (size_t i = 10; i <= 16; ++i)
        m->cnodes[i].present = true;
    aul4_cap *c = m->cnodes[10].slots;
    c[0] = object_cap(AUL4_ENDPOINT, 20, AUL4_SEND | AUL4_GRANT, 0);
    c[1] = object_cap(AUL4_NOTIFICATION, 30, AUL4_SEND | AUL4_GRANT, 1);
    c[2] = object_cap(AUL4_UNTYPED, 1, AUL4_MANAGE | AUL4_GRANT, 2);
    c[3] = node_cap(13, 5);
    c[4] = object_cap(AUL4_ENDPOINT, 21, AUL4_SEND, 6);
    c[4].max_wcet = 88;
    c[5] = object_cap(AUL4_ENDPOINT, 20, AUL4_SEND | AUL4_RECV | AUL4_GRANT, 7);
    c[5].gen = 1; /* never the current generation */
    c[6] = object_cap(AUL4_ENDPOINT, 20, AUL4_RECV, 8);
    c[7] = object_cap(AUL4_ENDPOINT, 21, AUL4_SEND | AUL4_RECV | AUL4_GRANT, 9);
    c[8] = node_cap(14, 10);
    m->cnodes[13].guard[0] = 7;
    m->cnodes[13].guard[1] = 3;
    m->cnodes[13].guard_len = 2;
    m->cnodes[13].slots[2] = object_cap(AUL4_ENDPOINT, 20, AUL4_SEND, 11);
    m->cnodes[13].slots[4] = node_cap(10, 12);
    m->cnodes[14].bank_gen = 1; /* bank 0 is at generation 0 */
    m->cnodes[14].slots[0] = object_cap(AUL4_ENDPOINT, 20, AUL4_SEND, 0);
    c = m->cnodes[11].slots;
    c[0] = object_cap(AUL4_ENDPOINT, 20, AUL4_RECV, 3);
    c[1] = object_cap(AUL4_NOTIFICATION, 30, AUL4_RECV, 4);
    c[2] = object_cap(AUL4_ENDPOINT, 21, AUL4_SEND | AUL4_RECV, 13);
    m->cnodes[15].guard[0] = 5;
    m->cnodes[15].guard_len = 1;
    c = m->cnodes[15].slots;
    c[0] = object_cap(AUL4_ENDPOINT, 21, AUL4_RECV, 14);
    c[1] = object_cap(AUL4_NOTIFICATION, 30, AUL4_SEND | AUL4_RECV, 15);
    c = m->cnodes[16].slots;
    c[0] = object_cap(AUL4_ENDPOINT, 20, AUL4_SEND | AUL4_RECV | AUL4_GRANT, 17);
    c[1] = object_cap(AUL4_NOTIFICATION, 30, AUL4_SEND | AUL4_RECV, 18);
    c[3] = object_cap(AUL4_ENDPOINT, 20, AUL4_SEND, 16);

    m->tcbs[1] = (aul4_tcb){.present = true, .cspace_root = 10, .has_sc = true, .cur_sc = 40};
    m->tcbs[2] = (aul4_tcb){.present = true, .cspace_root = 11, .passive = true,
                            .has_ntfn = true, .bound_ntfn = 30};
    m->tcbs[3] = (aul4_tcb){.present = true, .cspace_root = 12, .has_sc = true, .cur_sc = 41};
    m->tcbs[4] = (aul4_tcb){.present = true, .cspace_root = 15, .passive = true};
    m->tcbs[5] = (aul4_tcb){.present = true, .cspace_root = 16, .has_sc = true, .cur_sc = 42,
                            .fault_handler = {3}, .fault_len = 1};
    m->tcbs[6] = (aul4_tcb){.present = true, .cspace_root = 10};
    m->eps[20].present = m->eps[21].present = true;
    m->ntfns[30] = (aul4_notification){.present = true, .has_bound = true, .bound = 2};

    m->refills[0][0] = (aul4_refill){300, 0};
    m->refills[0][1] = (aul4_refill){100, 50};
    m->refills[1][0] = (aul4_refill){1000, 0};
    m->refills[2][0] = (aul4_refill){200, 0};
    m->scheds[40] = (aul4_sched_ctx){true, false, 1, 400, 1000, 0, m->refills[0], 2, 3};
    m->scheds[41] = (aul4_sched_ctx){true, false, 3, 1000, 10000, 0, m->refills[1], 1, 4};
    m->scheds[42] = (aul4_sched_ctx){true, false, 5, 200, 500, 0, m->refills[2], 1, 2};
    k.vm = (aul4_vm){.hyp = !(variant & 2), .fpu = !(variant & 4), .in_vs = variant & 1,
                     .vs_resident = true, .guest = 5, .vs_owner = variant & 8 ? 1 : 5,
                     .satp = 0x111, .hgatp = 0x222, .vmm_satp = 0x333};
    return k;
}

static void put_fifo(const aul4_kernel *k, const aul4_fifo *q, words *w)
{
    put(w, q->count);
    uint64_t at = q->head;
    for (size_t i = 0; i < q->count; ++i, at = k->tcbs[at].next)
        put(w, at);
}

static void put_words(words *w, const uint64_t *v, size_t n)
{
    put(w, n);
    for (size_t i = 0; i < n; ++i)
        put(w, v[i]);
}

/* KernelScript.dumpState. Identifiers that no script can touch are left out. */
static void dump_state(const aul4_kernel *k, words *w)
{
    for (size_t i = 1; i <= 6; ++i) {
        const aul4_tcb *t = &k->tcbs[i];
        put(w, t->wait);
        put(w, t->wait == AUL4_READY ? 0 : t->wait_on);
        put(w, t->has_sc ? t->cur_sc : 0);
        put(w, t->badge);
        put_words(w, t->regs.w, t->regs.count);
        if (t->wait == AUL4_WAIT_SEND) {
            put(w, t->out_badge);
            put_words(w, t->outbox.w, t->outbox.count);
        }
    }
    for (size_t i = 20; i < k->next_obj; ++i) {
        if (k->eps[i].present) {
            put(w, i);
            put(w, !k->eps[i].queue.count ? 0 : k->eps[i].senders ? 1 : 2);
            put_fifo(k, &k->eps[i].queue, w);
        }
        if (k->ntfns[i].present) {
            put(w, i);
            put(w, k->ntfns[i].badge);
            put_fifo(k, &k->ntfns[i].queue, w);
        }
    }
    for (size_t i = 40; i <= 42; ++i) {
        const aul4_sched_ctx *sc = &k->scheds[i];
        put(w, sc->owner);
        bool more = sc->donated;
        for (uint64_t id = sc->top_reply; more; id = k->replies[id].parent) {
            put(w, id + 1);
            put(w, k->replies[id].caller);
            more = k->replies[id].has_parent;
        }
        put(w, 0);
        put(w, sc->count);
        for (size_t j = 0; j < sc->count; ++j) {
            put(w, sc->refills[j].amount);
            put(w, sc->refills[j].eligible_at);
        }
    }
    put(w, k->vm.in_vs);
    put(w, k->vm.parked);
    put(w, k->vm.satp);
    put(w, k->vm.hgatp);
    put(w, k->vm.fpu_resident ? k->vm.fpu_owner : 0);
    put(w, k->now);
}

/* KernelScript.dumpAuthority: every stored capability, the allocation table
 * and the derivation arena. */
static void dump_authority(const aul4_kernel *k, words *w)
{
    for (size_t i = 10; i < k->next_obj; ++i) {
        if (k->cnodes[i].present) {
            put(w, i);
            for (size_t j = 0; j < 16; ++j) {
                const aul4_cap *c = &k->cnodes[i].slots[j];
                if (c->tag == AUL4_CAP_EMPTY)
                    continue;
                put(w, j + 1);
                put(w, c->tag == AUL4_CAP_NODE ? 0 : c->kind);
                put(w, c->obj);
                put(w, c->tag == AUL4_CAP_NODE ? 0 : c->rights);
                put(w, c->slot);
                put(w, c->gen);
            }
            put(w, 0);
        }
        if (k->alloc[i].present) {
            put(w, i);
            put(w, k->alloc[i].parent);
            put(w, k->alloc[i].base);
            put(w, k->alloc[i].size);
            put(w, k->alloc[i].is_untyped);
        }
    }
    put(w, k->root.watermark);
    put(w, k->next_obj);
    put(w, k->next_slot);
    for (size_t i = 0; i < k->next_slot; ++i) {
        put(w, k->epochs[i].depth);
        put(w, k->epochs[i].gen);
        put(w, k->badges[i]);
    }
}

static void put_result(aul4_result r, words *w)
{
    put(w, r.status);
    if (r.status == AUL4_ERROR || r.status == AUL4_RETYPED ||
        r.status == AUL4_DELIVERED || r.status == AUL4_REPLIED)
        put(w, r.subject);
    if (r.status == AUL4_DELIVERED || r.status == AUL4_RECEIVED)
        put(w, r.badge);
    if (r.status == AUL4_DELIVERED || r.status == AUL4_RECEIVED || r.status == AUL4_REPLIED)
        put_words(w, r.msg.words, r.msg.count);
}

typedef struct { const uint64_t *v; size_t n; bool bad; } cursor;

static uint64_t take(cursor *c)
{
    if (!c->n) {
        c->bad = true;
        return 0;
    }
    --c->n;
    return *c->v++;
}

static aul4_cptr take_cptr(cursor *c, uint8_t *nibs)
{
    const size_t n = (size_t)take(c);
    if (n > 64)
        c->bad = true;
    for (size_t i = 0; i < n && !c->bad; ++i)
        nibs[i] = (uint8_t)take(c);
    return (aul4_cptr){nibs, c->bad ? 0 : n};
}

static aul4_msg take_msg(cursor *c)
{
    const size_t n = (size_t)take(c);
    if (n > c->n) {
        c->bad = true;
        return (aul4_msg){NULL, 0};
    }
    const aul4_msg m = {c->v, n};
    c->v += n;
    c->n -= n;
    return m;
}

/* Replay KernelScript.encode: a boot variant, then one event after another. */
static bool kernel_script(const uint64_t *v, size_t n, words *w)
{
    static kernel_storage store;
    cursor in = {v, n, false};
    aul4_kernel k = boot_kernel(&store, take(&in));
    dump_state(&k, w);
    dump_authority(&k, w);
    while (in.n && !in.bad) {
        uint8_t nibs[64];
        aul4_cptr p;
        aul4_msg msg;
        aul4_result r;
        const uint64_t op = take(&in), t = take(&in);
        switch (op) {
        case 0: p = take_cptr(&in, nibs); msg = take_msg(&in); r = aul4_sys_send(&k, t, p, msg); break;
        case 1: p = take_cptr(&in, nibs); r = aul4_sys_recv(&k, t, p); break;
        case 2: p = take_cptr(&in, nibs); msg = take_msg(&in); r = aul4_sys_call(&k, t, p, msg); break;
        case 3: msg = take_msg(&in); r = aul4_sys_reply(&k, t, msg); break;
        case 4: p = take_cptr(&in, nibs); msg = take_msg(&in); r = aul4_sys_reply_recv(&k, t, p, msg); break;
        case 5: p = take_cptr(&in, nibs); r = aul4_sys_signal(&k, t, p); break;
        case 6: p = take_cptr(&in, nibs); r = aul4_sys_wait(&k, t, p); break;
        case 7: {
            p = take_cptr(&in, nibs);
            const aul4_kind kind = (aul4_kind)take(&in);
            const uint64_t size = take(&in);
            r = aul4_sys_retype(&k, t, p, kind, size, (uint8_t)take(&in));
            break;
        }
        case 8: {
            p = take_cptr(&in, nibs);
            const uint8_t dest = (uint8_t)take(&in);
            const uint64_t badge = take(&in);
            r = aul4_sys_mint(&k, t, p, dest, badge, (uint16_t)take(&in));
            break;
        }
        case 9: r = aul4_sys_revoke(&k, t, (uint8_t)take(&in)); break;
        case 10: {
            aul4_trap trap;
            trap.htval = take(&in);
            trap.htinst = take(&in);
            trap.vsepc = take(&in);
            trap.scause = take(&in);
            r = aul4_vm_exit(&k, t, trap);
            break;
        }
        case 11: r = aul4_use_fpu(&k, t); break;
        case 12: r = (aul4_result){aul4_tick(&k, t) ? AUL4_DONE : AUL4_ERROR, AUL4_CAPACITY, 0, {NULL, 0}}; break;
        default: return false;
        }
        put_result(r, w);
        dump_state(&k, w);
    }
    dump_authority(&k, w);
    return !in.bad;
}

/* A notification on its own, through the same system calls. Thread 1 signals
 * through derivation slot 0, whose badge is set before each signal, and any
 * thread may wait. Row threads are offset to stay clear of thread 1. */
static bool notify(const uint64_t *v, size_t n, words *w)
{
    if (n < 4 || v[0] > 2 || v[1] > 10 || n != 2 + 2*v[1])
        return false;
    static kernel_storage store;
    aul4_kernel k = empty_kernel(&store);
    const uint8_t sig[] = {0}, wait[] = {1}, ep[] = {2};
    const uint64_t offset = 60, bound = 44 + offset;
    store.banks[0].present = store.epochs[0].present = true;
    store.cnodes[10].present = store.eps[20].present = true;
    store.cnodes[10].slots[0] = object_cap(AUL4_NOTIFICATION, 30, AUL4_SEND, 0);
    store.cnodes[10].slots[1] = object_cap(AUL4_NOTIFICATION, 30, AUL4_RECV, 0);
    store.cnodes[10].slots[2] = object_cap(AUL4_ENDPOINT, 20, AUL4_RECV, 0);
    for (size_t i = 0; i < OBJS; ++i) {
        store.tcbs[i].present = true;
        store.tcbs[i].cspace_root = 10;
    }
    aul4_notification *nt = &store.ntfns[30];
    *nt = (aul4_notification){.present = true, .has_bound = v[0] != 0, .bound = bound};
    if (v[0] == 2 && aul4_sys_recv(&k, bound, (aul4_cptr){ep, 1}).status != AUL4_BLOCKED)
        return false;
    for (size_t i = 2; i < n; i += 2) {
        aul4_result r;
        if (v[i] > 1 || (v[i] && v[i+1] + offset >= OBJS))
            return false;
        if (v[i]) {
            r = aul4_sys_wait(&k, v[i+1] + offset, (aul4_cptr){wait, 1});
        } else {
            store.badges[0] = v[i+1];
            r = aul4_sys_signal(&k, 1, (aul4_cptr){sig, 1});
        }
        const bool delivered = r.status == AUL4_DELIVERED || r.status == AUL4_RECEIVED;
        put(w, nt->queue.count ? 1 : nt->badge ? 2 : 0);
        put(w, nt->badge);
        put(w, nt->queue.count);
        uint64_t at = nt->queue.head;
        for (size_t j = 0; j < nt->queue.count; ++j, at = store.tcbs[at].next)
            put(w, at - offset);
        put(w, nt->has_bound + (nt->has_bound && store.tcbs[bound].wait == AUL4_WAIT_RECV));
        put(w, delivered);
        put(w, delivered ? r.subject - offset : 0);
        put(w, delivered ? r.badge : 0);
    }
    return true;
}

static bool evaluate(const char *tag, const uint64_t *v, size_t n, words *w)
{
    if (!strcmp(tag, "walk")) {
        if (n < 9 || v[8] > (MAX_WORDS-9)/2 || n != 9+2*v[8])
            return false;
        memory m = {v+9, (size_t)v[8], 0, {0}};
        aul4_page page;
        put(w, aul4_sv39_check_canonical(v[0]));
        bool ok = aul4_walk_twostage_adu(v[0], v[1], v[2], v[3], v[4], (aul4_access)v[5],
                                          v[6], v[7], read_pte, &m, &page);
        put(w, ok);
        put(w, ok ? page.page_base + (v[0] & 4095) : 0);
        put(w, ok ? page.perms : 0);
        if (ok) {
            const uint64_t vpn = v[0] >> 12;
            const aul4_tlb_slot fill = {true, page};
            aul4_page cached;
            put(w, aul4_direct_tlb_lookup(&fill, 1, vpn, vpn, &cached) == AUL4_HIT
                   && (cached.perms & AUL4_W));
        }
        for (size_t i = 0; i < m.n; ++i)
            put(w, m.trace[i]);
    } else if (!strcmp(tag, "tlb") && n == 2) {
        const aul4_tlb_slot slots[] = {
            {true, {0x12345000, AUL4_R | AUL4_X}}, {false, {0, 0}},
            {true, {0x45678000, AUL4_R | AUL4_W}}
        };
        aul4_page page;
        aul4_tlb_result status = aul4_direct_tlb_lookup(slots, 3, v[0], v[1], &page);
        put(w, status);
        if (status == AUL4_HIT) {
            put(w, page.page_base);
            put(w, page.perms);
        }
    } else if (!strcmp(tag, "kernel") && n >= 1) {
        return kernel_script(v, n, w);
    } else if (!strcmp(tag, "notify")) {
        return notify(v, n, w);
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
        {UINT64_MAX, 0, 0, 0, true, false}, {0, UINT64_MAX, 0, 1, true, true}
    };
    aurora_gen_lease s = {UINT64_MAX, AURORA_CANCELING, true};
    aurora_nullifier key = {{1,2,3,4}}, out;
    memory empty = {NULL, 0, 0, {0}};
    aul4_page page;
    return !aul4_walk_twostage_adu(0, UINT64_C(1) << 41, 0, true, false, AUL4_R, false, false,
                                   read_pte, &empty, &page) && !empty.n
        && !aurora_epoch_cap_live(slots, 2, 0, UINT64_MAX)
        && !aurora_epoch_cap_live(slots, 2, 1, 0)
        && !aurora_epoch_arena_revoke_o1(slots, 2, 0) && slots[0].gen == UINT64_MAX
        && !slots[0].present
        && !aurora_gen_lease_step(&s, AURORA_REAP, UINT64_MAX)
        && s.gen == UINT64_MAX && s.state == AURORA_CANCELING
        && !aurora_mode_b_merge_nullifiers(&key, 1, &key, 0, &out, 0);
}

/* Bounds of the tables and buffers. Each refusal must leave the state alone. */
static bool check_kernel_bounds(void)
{
    static kernel_storage store, before;
    aul4_kernel k = boot_kernel(&store, 0);
    const uint8_t ep[] = {0}, un[] = {2}, wide[] = {16}, unbadged[] = {7};
    const uint64_t words[AUL4_MAX_REGS + 1] = {0};
    const aul4_msg empty = {NULL, 0}, too_long = {words, AUL4_MAX_REGS + 1};
    const aul4_cptr p = {ep, 1}, u = {un, 1};
    const uint64_t slots = k.next_slot;
    before = store;
#define REFUSED(e, code) do { \
        const aul4_result r_ = (e); \
        if (r_.status != AUL4_ERROR || r_.subject != (uint64_t)(code) || \
            memcmp(&before, &store, sizeof store)) \
            return false; \
    } while (0)
    REFUSED(aul4_sys_send(&k, 1, p, too_long), AUL4_CAPACITY);
    REFUSED(aul4_sys_call(&k, 1, p, too_long), AUL4_CAPACITY);
    REFUSED(aul4_sys_reply(&k, 1, too_long), AUL4_CAPACITY);
    REFUSED(aul4_sys_send(&k, 1, (aul4_cptr){wide, 1}, empty), AUL4_INVALID_CAP);
    REFUSED(aul4_sys_send(&k, OBJS, p, empty), AUL4_NO_THREAD);
    REFUSED(aul4_sys_revoke(&k, 1, 16), AUL4_INVALID_CAP);
    REFUSED(aul4_sys_mint(&k, 1, (aul4_cptr){unbadged, 1}, 16, 0, 0), AUL4_INVALID_CAP);
    REFUSED(aul4_sys_retype(&k, 1, u, AUL4_ENDPOINT, 0, 16), AUL4_INVALID_CAP);
    REFUSED(aul4_sys_retype(&k, 1, u, (aul4_kind)5, 0, 10), AUL4_INVALID_CAP);
    k.next_slot = SLOTS;
    REFUSED(aul4_sys_mint(&k, 1, (aul4_cptr){unbadged, 1}, 10, 0, 0), AUL4_CAPACITY);
    REFUSED(aul4_sys_retype(&k, 1, u, AUL4_ENDPOINT, 0, 10), AUL4_CAPACITY);
    k.next_slot = slots;
    k.next_obj = OBJS;
    REFUSED(aul4_sys_retype(&k, 1, u, AUL4_ENDPOINT, 0, 10), AUL4_CAPACITY);
    k.next_obj = FIRST_OBJ;
    if (aul4_sys_recv(&k, 2, p).status != AUL4_BLOCKED)
        return false;
    before = store;
    k.next_reply = REPLIES;
    REFUSED(aul4_sys_call(&k, 1, p, empty), AUL4_CAPACITY);
    k.next_reply = 0;
    k.now = UINT64_MAX - 5; /* The replenishment time would wrap. */
    REFUSED(aul4_sys_call(&k, 1, p, empty), AUL4_NO_RENDEZVOUS);
#undef REFUSED
    return !aul4_tick(&k, 6) && k.now == UINT64_MAX - 5 && aul4_tick(&k, 5) && k.now == UINT64_MAX;
}

/* A signal removes the bound receiver without disturbing its neighbors.
 * Exercise a real thread zero, a new binding to the former successor, and
 * repeated tail cancellation behind a stable prefix of 128 receivers. */
static bool check_receiver_queue(void)
{
    static kernel_storage store;
    aul4_kernel k = boot_kernel(&store, 0);
    const uint8_t ep[] = {0}, signal[] = {1};
    const aul4_cptr p = {ep, 1}, sig = {signal, 1};
    const aul4_msg none = {NULL, 0};
    aul4_fifo *q = &k.eps[20].queue;
    k.tcbs[0] = (aul4_tcb){.present = true, .cspace_root = 11};
    if (aul4_sys_recv(&k, 0, p).status != AUL4_BLOCKED ||
        aul4_sys_recv(&k, 2, p).status != AUL4_BLOCKED ||
        aul4_sys_recv(&k, 5, p).status != AUL4_BLOCKED ||
        aul4_sys_signal(&k, 1, sig).subject != 2 ||
        q->count != 2 || q->head != 0 || q->tail != 5 || k.tcbs[0].next != 5)
        return false;
    k.tcbs[2].has_ntfn = false;
    k.tcbs[5].has_ntfn = true;
    k.tcbs[5].bound_ntfn = 30;
    k.ntfns[30].bound = 5;
    if (aul4_sys_signal(&k, 1, sig).subject != 5 ||
        q->count != 1 || q->head != 0 || q->tail != 0 ||
        aul4_sys_recv(&k, 5, p).status != AUL4_BLOCKED ||
        aul4_sys_send(&k, 1, p, none).subject != 0 ||
        aul4_sys_signal(&k, 1, sig).subject != 5 || q->count)
        return false;
    for (unsigned i = 7; i < 135; ++i) {
        k.tcbs[i] = (aul4_tcb){.present = true, .cspace_root = 11};
        if (aul4_sys_recv(&k, i, p).status != AUL4_BLOCKED)
            return false;
    }
    const clock_t start = clock();
    for (unsigned i = 0; i < 100000; ++i) {
        if (aul4_sys_recv(&k, 5, p).status != AUL4_BLOCKED)
            return false;
        const aul4_result r = aul4_sys_signal(&k, 1, sig);
        if (r.status != AUL4_DELIVERED || r.subject != 5 || r.badge != 4 ||
            q->count != 128 || q->tail != 134)
            return false;
    }
    printf("FIFO 100000 receive/signal pairs behind 128 waiters: %.3f ms CPU\n",
           1000.0 * (clock() - start) / CLOCKS_PER_SEC);
    for (unsigned i = 7; i < 135; ++i) {
        const aul4_result r = aul4_sys_send(&k, 1, p, none);
        if (r.status != AUL4_DELIVERED || r.subject != i)
            return false;
    }
    if (q->count) return false;

    /* A caller can supply just the forward chain. A stale tail link is
     * never evidence of a predecessor, even if it names the right id. */
    *q = (aul4_fifo){7, 8, 3};
    k.tcbs[7].wait = k.tcbs[5].wait = k.tcbs[8].wait = AUL4_WAIT_RECV;
    k.tcbs[7].next = k.tcbs[8].next = 5;
    k.tcbs[5].next = k.tcbs[5].out_badge = 8;
    k.tcbs[8].out_badge = 0;
    const aul4_result r = aul4_sys_signal(&k, 1, sig);
    if (r.status != AUL4_DELIVERED || r.subject != 5 || q->count != 2 ||
        q->head != 7 || q->tail != 8 || k.tcbs[7].next != 8 ||
        k.tcbs[8].out_badge != 7)
        return false;

    /* dropRecv leaves a send queue alone, even when a bound thread was
     * provisioned with matching wait_on but is absent from that queue. */
    k.eps[20].senders = true;
    k.tcbs[7].wait = k.tcbs[8].wait = AUL4_WAIT_SEND;
    k.tcbs[7].out_badge = 41;
    k.tcbs[8].out_badge = 42;
    k.tcbs[5].wait = AUL4_WAIT_RECV;
    return aul4_sys_signal(&k, 1, sig).status == AUL4_DELIVERED && q->count == 2 &&
           k.tcbs[7].out_badge == 41 && k.tcbs[8].out_badge == 42;
}

static bool check_retirement(void)
{
    aurora_epoch_slot slot = {.gen = UINT64_MAX - 1, .present = true};
    return aurora_epoch_cap_live(&slot, 1, 0, slot.gen)
        && aurora_epoch_arena_revoke_o1(&slot, 1, 0)
        && !slot.present && slot.gen == UINT64_MAX
        && !aurora_epoch_cap_live(&slot, 1, 0, slot.gen)
        && !aurora_epoch_arena_revoke_o1(&slot, 1, 0);
}

/* A sparse 16 KiB G root and two 4 KiB tables. Count PTE and payload reads
 * together so a rejected stream cannot even start a walk unnoticed. */
typedef struct {
    uint64_t payload, reads, writes, last_addr;
    bool dirty, poisoned;
} boot_ram;

static bool boot_hue(void *ctx, uint64_t pfn, uint64_t *hue)
{
    (void)ctx;
    if (pfn != 10 && pfn != 11)
        return false;
    *hue = pfn == 10 ? 7 : 8;
    return true;
}

static uint64_t boot_read(void *ctx, uint64_t addr)
{
    boot_ram *ram = ctx;
    ++ram->reads;
    switch (addr) {
    case 0x6000: return (8 << 10) | 1; /* Root index 1024 needs Sv39x4. */
    case 0x8000: return ((ram->poisoned ? 10 : 9) << 10) | 1;
    case 0x9000: return (10 << 10) | (ram->dirty ? 0xd7 : 0x57);
    case 0x9008: return (11 << 10) | 0xd7;
    case 0xa000: return (10 << 10) | 0xd7; /* Forged PTE in a DMA buffer. */
    case 0xaff8: return ram->payload;
    default: return 0;
    }
}

static void boot_write(void *ctx, uint64_t addr, uint64_t value)
{
    boot_ram *ram = ctx;
    ++ram->writes;
    ram->last_addr = addr;
    ram->payload = value;
}

static bool check_boot(void)
{
    boot_ram ram = {.dirty = true};
    const uint64_t gen = UINT64_C(0x100000001);
    aul4_stream stream = {true, 0x4000, 7, {gen, AURORA_IDLE, true}};
    aul4_iommu io = {&stream, 1, boot_hue, boot_read, boot_write, &ram};
    const uint64_t gpa = (UINT64_C(1) << 40) + 4088;
    aul4_dma_op burst[] = {
        {gpa, 42, AUL4_W}, {gpa, 0, AUL4_R},
        {gpa + 8, 99, AUL4_W}, /* Mapped, owned by a different hue. */
        {gpa, 13, AUL4_W}
    };
    aul4_dma_op misaligned = {gpa + 1, 7, AUL4_W};
    if (aul4_dma_burst(&io, 0, gen, burst, 4) || ram.reads || ram.writes ||
        !aurora_gen_lease_step(&stream.lease, AURORA_ACQUIRE, 0) ||
        aul4_dma_burst(&io, 1, gen, burst, 4) ||
        aul4_dma_burst(&io, 0, 1, burst, 4) ||
        aul4_dma_burst(&io, 0, gen, &misaligned, 1) || ram.reads || ram.writes)
        return false;
    stream.mapped = false;
    if (aul4_dma_burst(&io, 0, gen, burst, 4) || ram.reads || ram.writes)
        return false;
    stream.mapped = true;
    if (aul4_dma_burst(&io, 0, gen, burst, 4) != 2 || ram.reads != 10 || ram.writes != 1 ||
        burst[1].word != 42 || ram.payload != 42 || ram.last_addr != 0xaff8)
        return false;
    ram.dirty = false;
    if (aul4_dma_burst(&io, 0, gen, burst, 1))
        return false;
    ram.dirty = true;
    ram.poisoned = true;
    const uint64_t before = ram.reads;
    if (aul4_dma_burst(&io, 0, gen, burst, 1) || ram.reads != before + 2 || ram.writes != 1)
        return false;
    ram.poisoned = false;

    /* Three potential holders. Two ACK, one defers. DMA must drain too. */
    aul4_tlb_slot tlb[3];
    aul4_hart h[3];
    for (size_t i = 0; i < 3; ++i) {
        tlb[i] = (aul4_tlb_slot){true, {0xa000, AUL4_R}};
        h[i] = (aul4_hart){5, true, &tlb[i], 1};
    }
    aul4_shootdown s = {h, 3, 5, false};
    aul4_page mapping;
    const uint64_t reads = ram.reads;
    h[2].active = false;
    if (aul4_hart_lookup(&s, 1, 0, 0, &mapping) != AUL4_HIT ||
        !aul4_publish_invalidation(&s) || aul4_publish_invalidation(&s) ||
        aul4_ack_ipi(&s, 1, 5) || !aul4_ack_ipi(&s, 0, 6) ||
        aul4_hart_lookup(&s, 0, 0, 0, &mapping) != AUL4_MISS ||
        !h[1].live || aul4_hart_lookup(&s, 1, 0, 0, &mapping) != AUL4_MISS ||
        aul4_hart_lookup(&s, 2, 0, 0, &mapping) != AUL4_MISS ||
        !aurora_gen_lease_step(&stream.lease, AURORA_CANCEL, stream.lease.gen) ||
        aul4_dma_burst(&io, 0, gen, burst, 4) || aul4_recycle_frame(&s, &io) ||
        !aurora_gen_lease_step(&stream.lease, AURORA_REAP, stream.lease.gen) ||
        aul4_recycle_frame(&s, &io) || !aul4_ack_ipi(&s, 1, 6) ||
        !aul4_recycle_frame(&s, &io) || aul4_recycle_frame(&s, &io) ||
        h[0].live || h[1].live || !h[2].live || !aul4_reenter(&s, 2) || !h[2].active || h[2].seen != 6 ||
        aul4_hart_lookup(&s, 2, 0, 0, &mapping) != AUL4_MISS)
        return false;
    if (stream.mapped || aul4_dma_burst(&io, 0, stream.lease.gen, burst, 4))
        return false;
    stream.mapped = true; /* Kernel reprovisions the port after recycle. */
    if (!aurora_gen_lease_step(&stream.lease, AURORA_ACQUIRE, 0) ||
        aul4_dma_burst(&io, 0, gen, burst, 4) || ram.reads != reads || ram.writes != 1 ||
        !aul4_publish_invalidation(&s) || !aul4_ack_ipi(&s, 0, 7) ||
        !aul4_ack_ipi(&s, 1, 7) || !aul4_ack_ipi(&s, 2, 7) ||
        aul4_recycle_frame(&s, &io) || !aurora_gen_lease_step(&stream.lease, AURORA_COMPLETE, stream.lease.gen) ||
        aul4_recycle_frame(&s, &io) || !aurora_gen_lease_step(&stream.lease, AURORA_REAP, stream.lease.gen) ||
        !aul4_recycle_frame(&s, &io))
        return false;
    h[1].seen = 8;
    if (aul4_publish_invalidation(&s))
        return false;
    s.generation = UINT64_MAX;
    if (aul4_publish_invalidation(&s))
        return false;

    return true;
}

int main(int argc, char **argv)
{
    if (argc == 2 && !strcmp(argv[1], "--boot"))
        return check_boot() ? 0 : 2;
    if (argc == 2 && !strcmp(argv[1], "--bounds"))
        return check_bounds() && check_retirement() && check_kernel_bounds() &&
               check_receiver_queue() && check_boot() ? 0 : 2;
    static char line[1 << 18];
    static words input, expected, actual;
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
        input.n = expected.n = actual.n = 0;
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
