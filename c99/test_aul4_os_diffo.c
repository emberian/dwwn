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

static bool lookup(void *ctx, uint64_t tid, aul4_tcb *tcb)
{
    const uint64_t *v = ctx;
    *tcb = (aul4_tcb){tid == v[6] ? v[10] : 9, true};
    return true;
}

static uint64_t eligible(const aul4_sched_ctx *sc, uint64_t now)
{
    uint64_t total = 0;
    for (size_t i = 0; i < sc->count; ++i)
        if (sc->refills[i].eligible_at <= now)
            total += sc->refills[i].amount;
    return total;
}

static void ipc(const uint64_t *v, words *w)
{
    aul4_reply_slot slots[8] = {0};
    const uint64_t id = v[5];
    slots[id].occupied = v[11];
    slots[id].cap = (aul4_reply_cap){id, v[4], v[6], false, true};
    aul4_refill refills[2] = {{v[2], 0}};
    aul4_ipc_kernel st = {slots, 8, 3, lookup, (void *)v,
                          {v[4], v[2], 10000, refills, 1, 2, false, 0}};
    uint64_t waiters[] = {v[6], v[7]};
    aul4_endpoint ep = {9, (aul4_queue)v[0], waiters, (size_t)v[1]};
    aul4_endpoint original = ep;
    aul4_endpoint_cap cap = {v[8], v[3], v[9]};
    aul4_msg msg = {v+13, (size_t)v[12]};
    aul4_delivery d;
    bool ok = aul4_ipc_fastpath_rendezvous(&st, &ep, cap, v[4], msg, 0, id, &d);
    put(w, ok);
    put(w, ep.queue);
    put(w, ep.count);
    put(w, ep.count ? ep.waiters[0] : 0);
    put(w, st.sc.owner);
    put(w, eligible(&st.sc, 0));
    put(w, eligible(&st.sc, 10000));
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
    put_msg(w, (aul4_msg){d.regs, d.count});

    uint64_t reply[AUL4_MAX_REGS], target;
    for (size_t i = 0; i < msg.count; ++i)
        reply[i] = msg.words[msg.count - 1 - i];
    aul4_msg result;
    aul4_reply_cap forged = d.reply;
    ++forged.caller;
    put(w, aul4_consume_reply(&st, forged, msg, &target, &result));
    ok = aul4_consume_reply(&st, d.reply, (aul4_msg){reply, msg.count}, &target, &result);
    put(w, ok);
    if (ok) {
        put(w, target);
        put(w, slots[id].cap.linear);
        put(w, slots[id].cap.consumed);
        aul4_msg second;
        put(w, aul4_consume_reply(&st, d.reply, msg, &target, &second));
        put(w, aul4_ipc_fastpath_rendezvous(&st, &original, cap, v[4], msg, 0, id, &d));
        put_msg(w, result);
        put(w, st.sc.owner);
    }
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

/* Run a stateful trace. Serialize every live queue element and delivery,
 * including zero-valued badges and thread IDs, after each step. */
static bool notify(const uint64_t *v, size_t n, words *w)
{
    if (n < 4 || v[0] > 2 || v[1] > 10 || n != 2 + 2*v[1])
        return false;
    uint64_t queue[10];
    aul4_notification nt = {.waiters = queue, .capacity = 10, .has_bound = v[0] != 0,
                            .bound_blocked = v[0] == 2, .bound_tid = 44};
    for (size_t i = 2; i < n; i += 2) {
        if (v[i] > 1)
            return false;
        aul4_wakeup event = {0};
        const aul4_notify_result r = v[i] ? aul4_notify_wait(&nt, v[i+1], &event)
                                            : aul4_notify_signal(&nt, v[i+1], &event);
        if (r == AUL4_REJECTED) {
            put(w, UINT64_MAX);
            break;
        }
        put(w, nt.state);
        put(w, nt.badge);
        put(w, nt.count);
        for (size_t j = 0; j < nt.count; ++j)
            put(w, nt.waiters[(nt.head+j) % nt.capacity]);
        put(w, nt.has_bound + nt.bound_blocked);
        put(w, r == AUL4_DELIVERED);
        put(w, event.tid);
        put(w, event.badge);
    }
    return true;
}

static bool sample_tcb(void *ctx, uint64_t tid, aul4_tcb *tcb)
{
    (void)ctx;
    *tcb = (aul4_tcb){3, tid != 1};
    return true;
}

typedef struct {
    aul4_reply_slot slots[13];
    aul4_refill refills[4];
    uint64_t receivers[3], waiters[4];
} kernel_storage;

static aul4_kernel sample_kernel(kernel_storage *store)
{
    store->refills[0] = (aul4_refill){1000, 0};
    store->receivers[0] = 2;
    store->receivers[1] = 3;
    store->receivers[2] = 4;
    return (aul4_kernel){
        .ipc = {store->slots, 13, 3, sample_tcb, NULL,
                {1, 1000, 10000, store->refills, 1, 4, false, 0}},
        .endpoint = {9, AUL4_RECV, store->receivers, 3},
        .ntfn = {.waiters = store->waiters, .capacity = 4, .has_bound = true,
                 .bound_tid = 3, .bound_blocked = true}
    };
}

/* One explicit wake, one bound wake in the middle of the endpoint FIFO,
 * then two dependent calls followed by replies in reverse order. */
static void kernel_trace(uint64_t x, uint64_t y, words *w)
{
    kernel_storage store = {0};
    aul4_kernel k = sample_kernel(&store);
    uint64_t now = x % 4096;
    const uint64_t regs[] = {x, y, 7, 8}, replies[] = {1, 2};
    const aul4_msg msg = {regs, (size_t)(y % 5)}, empty = {0};
    aul4_wakeup first, second;
    aul4_delivery a, b;
    uint64_t target1, target2;
    aul4_msg result;
    if (aul4_kernel_wait(&k, 6, &first) != AUL4_PENDING ||
        aul4_kernel_signal(&k, x, &first) != AUL4_DELIVERED ||
        aul4_kernel_signal(&k, y, &second) != AUL4_DELIVERED ||
        !aul4_kernel_call(&k, (aul4_endpoint_cap){9, x, true}, 1, msg, now, 11, &a) ||
        !aul4_kernel_call(&k, (aul4_endpoint_cap){9, y, true}, 2, empty, now, 12, &b) ||
        !aul4_kernel_reply(&k, 4, b.reply, (aul4_msg){replies, 1}, &target1, &result) ||
        !aul4_kernel_reply(&k, 2, a.reply, (aul4_msg){replies+1, 1}, &target2, &result)) {
        put(w, 0);
        return;
    }
    put(w, first.tid);
    put(w, first.badge);
    put(w, second.tid);
    put(w, second.badge);
    put(w, a.target);
    put(w, a.charged);
    put(w, b.target);
    put(w, b.charged);
    put(w, target1);
    put(w, target2);
    put(w, k.ipc.sc.owner);
    put(w, eligible(&k.ipc.sc, now));
    put(w, eligible(&k.ipc.sc, now + 10000));
    put(w, k.endpoint.count);
    put(w, k.ntfn.count);
    put(w, aul4_kernel_reply(&k, 2, a.reply, empty, &target2, &result));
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
    } else if (!strcmp(tag, "ipc") && n >= 13 && v[0] <= 2 && v[1] <= 2 &&
               v[5] < 8 && v[12] == n - 13) {
        ipc(v, w);
    } else if (!strcmp(tag, "kernel") && n == 2) {
        kernel_trace(v[0], v[1], w);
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

static bool check_ring(void)
{
    uint64_t ids[2];
    aul4_notification nt = {.waiters = ids, .capacity = 2};
    aul4_wakeup event = {0};
    if (aul4_notify_wait(&nt, 11, &event) != AUL4_PENDING ||
        aul4_notify_wait(&nt, 22, &event) != AUL4_PENDING ||
        aul4_notify_wait(&nt, 33, &event) != AUL4_REJECTED || nt.count != 2 ||
        aul4_notify_signal(&nt, 1, &event) != AUL4_DELIVERED || event.tid != 11 ||
        aul4_notify_wait(&nt, 33, &event) != AUL4_PENDING ||
        aul4_notify_signal(&nt, 2, &event) != AUL4_DELIVERED || event.tid != 22 ||
        aul4_notify_signal(&nt, 0, &event) != AUL4_DELIVERED || event.tid != 33 ||
        event.badge != 0 || nt.state != AUL4_N_IDLE || nt.badge || nt.count)
        return false;
    nt.state = AUL4_N_WAITING;
    nt.count = 1;
    nt.badge = 42;
    return aul4_notify_signal(&nt, 4, &event) == AUL4_REJECTED &&
           aul4_notify_wait(&nt, 2, &event) == AUL4_REJECTED && nt.badge == 42 && nt.count == 1;
}

static bool check_nested(void)
{
    aul4_reply_slot slots[3] = {0};
    aul4_refill refills[3] = {{4, 300}, {40, 0}, {121, 0}};
    uint64_t priorities[11] = {0};
    aul4_ipc_kernel st = {slots, 3, 3, lookup, priorities,
                          {1, 165, 100, refills, 3, 3, false, 0}};
    uint64_t waiters[] = {2, 3, 1};
    aul4_endpoint ep = {9, AUL4_RECV, waiters, 3};
    const aul4_endpoint_cap cap = {9, 12, true};
    aul4_msg msg = {0}, reply;
    aul4_delivery a, b, c;
    uint64_t tid;
    /* The first debit skips the future entry and spans two eligible ones.
     * The second coalesces the charge into a full queue's final refill. */
    return !aul4_ipc_fastpath_rendezvous(&st, &ep, cap, 1, msg, UINT64_MAX, 0, &a)
        && !slots[0].occupied && st.sc.owner == 1 && ep.count == 3
        && aul4_ipc_fastpath_rendezvous(&st, &ep, cap, 1, msg, 0, 0, &a)
        && st.sc.owner == 2 && eligible(&st.sc, 0) == 81 && eligible(&st.sc, 100) == 161
        && aul4_ipc_fastpath_rendezvous(&st, &ep, cap, 2, msg, 1, 1, &b)
        && st.sc.owner == 3 && eligible(&st.sc, 100) == 1 && eligible(&st.sc, 101) == 161
        && !aul4_ipc_fastpath_rendezvous(&st, &ep, cap, 3, msg, 101, 2, &c)
        && !aul4_consume_reply(&st, a.reply, msg, &tid, &reply)
        && !slots[2].occupied && ep.count == 1 && eligible(&st.sc, 300) == 165
        && aul4_consume_reply(&st, b.reply, msg, &tid, &reply) && st.sc.owner == 2
        && aul4_consume_reply(&st, a.reply, msg, &tid, &reply) && st.sc.owner == 1
        && !st.sc.donated
        && !aul4_ipc_fastpath_rendezvous(&st, &ep, cap, 1, msg, 300, 2, &c);
}

static bool check_kernel_guards(void)
{
    kernel_storage store = {0};
    aul4_kernel k = sample_kernel(&store);
    const aul4_endpoint_cap cap = {9, 7, true};
    const aul4_msg msg = {0};
    aul4_msg result;
    aul4_wakeup wake;
    aul4_delivery a, b;
    uint64_t tid;
    return aul4_kernel_wait(&k, 2, &wake) == AUL4_REJECTED
        && aul4_kernel_wait(&k, 1, &wake) == AUL4_PENDING
        && aul4_kernel_wait(&k, 1, &wake) == AUL4_REJECTED
        && !aul4_kernel_call(&k, cap, 1, msg, 8, 11, &a)
        && k.now == 0 && !store.slots[11].occupied && k.ntfn.count == 1
        && aul4_kernel_signal(&k, 3, &wake) == AUL4_DELIVERED && wake.tid == 1
        && aul4_kernel_call(&k, cap, 1, msg, 8, 11, &a)
        && aul4_kernel_wait(&k, 1, &wake) == AUL4_REJECTED
        && !aul4_kernel_call(&k, cap, 2, msg, 7, 12, &b)
        && k.now == 8 && !store.slots[12].occupied && k.endpoint.count == 2
        && !aul4_kernel_reply(&k, 5, a.reply, msg, &tid, &result)
        && aul4_kernel_wait(&k, 2, &wake) == AUL4_PENDING
        && !aul4_kernel_reply(&k, 2, a.reply, msg, &tid, &result)
        && aul4_kernel_signal(&k, 4, &wake) == AUL4_DELIVERED && wake.tid == 2
        && aul4_kernel_call(&k, cap, 2, msg, 8, 12, &b)
        && !k.ntfn.bound_blocked && b.target == 3
        && !aul4_kernel_reply(&k, 2, a.reply, msg, &tid, &result)
        && aul4_kernel_reply(&k, 3, b.reply, msg, &tid, &result) && tid == 2
        && aul4_kernel_reply(&k, 2, a.reply, msg, &tid, &result) && tid == 1
        && eligible(&k.ipc.sc, 8) == 840;
}

/* A server blocked trying to send cannot reply or wait on a notification.
 * The pending reply stays valid until the server actually becomes runnable. */
static bool check_sleeping_sender(void)
{
    kernel_storage store = {0};
    aul4_kernel k = sample_kernel(&store);
    const aul4_msg msg = {0};
    aul4_msg result;
    aul4_delivery d;
    uint64_t target, senders[] = {2};
    aul4_wakeup wake;
    if (!aul4_kernel_call(&k, (aul4_endpoint_cap){9, 7, true}, 1, msg, 0, 11, &d))
        return false;
    k.endpoint = (aul4_endpoint){9, AUL4_SEND, senders, 1};
    k.ntfn.bound_blocked = false;
    if (aul4_kernel_wait(&k, 2, &wake) != AUL4_REJECTED ||
        aul4_kernel_reply(&k, 2, d.reply, msg, &target, &result) ||
        !k.ipc.sc.donated || store.slots[11].cap.consumed)
        return false;
    k.endpoint = (aul4_endpoint){9, AUL4_IDLE, NULL, 0};
    return aul4_kernel_reply(&k, 2, d.reply, msg, &target, &result) && target == 1;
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

static bool check_exit(aul4_trap trap, bool accept)
{
    kernel_storage store = {0};
    aul4_kernel k = sample_kernel(&store);
    aul4_vm vm = {
        .hyp = true, .mcs = true, .in_vs = true, .vs_resident = true,
        .guest = 1, .vs_owner = 1, .fpu_owner = 7,
        .hgatp = UINT64_C(0x8000000000000004), .satp = 0,
        .vmm_satp = UINT64_C(0x8000000000008000), .vmm = 2, .virtio_page = 0x10001,
        .cap = {9, 77, true}
    };
    aul4_delivery d = {0};
    const uint64_t root = vm.hgatp;
    /* Refuse before mutation, including when the final budget test fails. */
    aul4_vm missing = vm;
    missing.vs_resident = false;
    aul4_vm foreign = vm;
    foreign.vs_owner = 9;
    aul4_vm native = vm;
    native.in_vs = false;
    aul4_vm no_hyp = vm;
    no_hyp.hyp = false;
    aul4_vm no_mcs = vm;
    no_mcs.mcs = false;
    if (aul4_vm_exit(&k, &missing, trap, 8, 11, &d) ||
        aul4_vm_exit(&k, &foreign, trap, 8, 11, &d) ||
        aul4_vm_exit(&k, &native, trap, 8, 11, &d) ||
        aul4_vm_exit(&k, &no_hyp, trap, 8, 11, &d) ||
        aul4_vm_exit(&k, &no_mcs, trap, 8, 11, &d))
        return false;
    vm.vmm = 3;
    if (aul4_vm_exit(&k, &vm, trap, 8, 11, &d))
        return false;
    vm.vmm = 2;
    store.refills[0].amount = 111;
    if (aul4_vm_exit(&k, &vm, trap, 8, 11, &d) || store.refills[0].amount != 111)
        return false;
    store.refills[0].amount = 1000;
    if (k.now || k.endpoint.count != 3 || k.ipc.sc.owner != 1 || store.slots[11].occupied ||
        vm.hgatp != root || vm.satp || !vm.in_vs || d.count)
        return false;
    if (aul4_vm_exit(&k, &vm, trap, 8, 11, &d) != accept ||
        vm.vs_owner != 1 || vm.fpu_owner != 7)
        return false;
    if (!accept)
        return !k.now && k.endpoint.count == 3 && k.ipc.sc.owner == 1 && !store.slots[11].occupied
            && eligible(&k.ipc.sc, 8) == 1000 && vm.in_vs && vm.hgatp == root && !vm.satp && !d.count;
    uint64_t target;
    aul4_msg reply;
    return !vm.in_vs && !vm.hgatp && vm.satp == vm.vmm_satp
        && d.target == 2 && d.badge == 77 && d.count == 4 && d.charged == 112
        && d.regs[0] == trap.htval && d.regs[1] == trap.htinst
        && d.regs[2] == trap.vsepc && d.regs[3] == trap.scause
        && AUL4_EXIT_CYCLES < 250 && k.now == 8 && k.endpoint.count == 2
        && k.ipc.sc.owner == 2 && eligible(&k.ipc.sc, 8) == 888
        && eligible(&k.ipc.sc, 10008) == 1000
        && aul4_kernel_reply(&k, 2, d.reply, (aul4_msg){0}, &target, &reply)
        && target == 1 && k.ipc.sc.owner == 1;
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

    aul4_trap trap = {.vsepc = 0x80200120, .scause = 10, .a7 = 0x54494d45};
    if (!check_exit(trap, true))
        return false;
    trap.a6 = 1;
    if (!check_exit(trap, false))
        return false;
    trap.a7 = 0;
    if (!check_exit(trap, true))
        return false;
    trap.scause = 22;
    if (!check_exit(trap, false))
        return false;
    trap.instruction = 0x10500073;
    if (!check_exit(trap, true))
        return false;
    trap.scause = 23;
    trap.htval = 0x10001050 >> 2;
    trap.htinst = 0x00b02023;
    if (!check_exit(trap, false))
        return false;
    trap.instruction = 0x4023; /* STORE opcode with reserved funct3. */
    if (!check_exit(trap, false))
        return false;
    trap.instruction = 0x04b52823;
    if (!check_exit(trap, true))
        return false;
    trap.htval += 1024;
    return check_exit(trap, false);
}

int main(int argc, char **argv)
{
    if (argc == 2 && !strcmp(argv[1], "--boot"))
        return check_boot() ? 0 : 2;
    if (argc == 2 && !strcmp(argv[1], "--bounds"))
        return check_bounds() && check_ring() && check_nested() && check_retirement()
            && check_kernel_guards() && check_sleeping_sender() && check_boot() ? 0 : 2;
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
