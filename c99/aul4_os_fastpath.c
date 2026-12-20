/* SPDX-License-Identifier: AGPL-3.0-only */
#include "aul4_os_fastpath.h"

enum { PTE_V = 1, PTE_U = 16, PTE_A = 64, PTE_D = 128 };

bool aul4_sv39_check_canonical(uint64_t va)
{
    const uint64_t hi = va >> 38;
    return hi == 0 || hi == 0x3ffffff;
}

/* DecodedPte.decodeFor computes all three access rights, including on
 * load fills. SUM grants supervisor data access only. */
static uint8_t permissions(uint64_t raw, bool user, bool sum, bool mxr)
{
    if (user ? !(raw & PTE_U) : (!sum && (raw & PTE_U)))
        return 0;
    if (!(raw & PTE_A))
        return 0;
    uint8_t result = 0;
    if ((raw & AUL4_R) || (mxr && (raw & AUL4_X)))
        result |= AUL4_R;
    if ((raw & AUL4_W) && (raw & PTE_D))
        result |= AUL4_W;
    if ((raw & AUL4_X) && (user || !(raw & PTE_U)))
        result |= AUL4_X;
    return result;
}

typedef struct {
    aul4_phys_read read;
    void *ctx;
    uint64_t g_root;
    bool user, sum, mxr, g_mxr;
} walk_env;

/* Fixed two frames at most. Only VS descents translate PTE addresses via G. */
static bool walk(const walk_env *env, bool vs, uint64_t table, uint64_t vpn,
                 aul4_access access, aul4_page *out)
{
    if (!vs && (vpn >> 29))
        return false;
    for (int shift = 18; shift >= 0; shift -= 9) {
        const unsigned mask = (!vs && shift == 18) ? 2047 : 511;
        const uint64_t offset = ((vpn >> shift) & mask) * 8;
        if (table > UINT64_MAX - offset)
            return false;
        uint64_t addr = table + offset;
        if (vs) {
            aul4_page mapping;
            if (!walk(env, false, env->g_root, addr >> 12, AUL4_R, &mapping))
                return false;
            addr = mapping.page_base + (addr & 4095);
        }
        const uint64_t raw = env->read(env->ctx, addr);
        if ((raw >> 54) || !(raw & PTE_V) || ((raw & AUL4_W) && !(raw & AUL4_R)))
            return false;

        const uint64_t ppn = (raw >> 10) & UINT64_C(0xfffffffffff);
        if (raw & (AUL4_R | AUL4_X)) {
            const uint64_t low = (UINT64_C(1) << shift) - 1;
            const uint8_t rights = permissions(raw, !vs || env->user, vs && env->sum,
                                               vs ? env->mxr : env->g_mxr);
            if ((ppn & low) || !(rights & access))
                return false;
            out->page_base = (ppn | (vpn & low)) << 12;
            out->perms = rights;
            return true;
        }
        if (raw & (PTE_U | PTE_A | PTE_D))
            return false;
        table = ppn << 12;
    }
    return false;
}

bool aul4_walk_twostage_adu(uint64_t va, uint64_t vs_root, uint64_t g_root,
                           bool user, bool sum, aul4_access access, bool mxr, bool g_mxr,
                           aul4_phys_read read, void *ctx, aul4_page *out)
{
    const walk_env env = {read, ctx, g_root, user, sum, mxr, g_mxr};
    aul4_page guest, host;
    if (!aul4_sv39_check_canonical(va) || (vs_root & 4095) || (g_root & 16383) ||
        (access != AUL4_R && access != AUL4_W && access != AUL4_X) ||
        !walk(&env, true, vs_root, va >> 12, access, &guest) ||
        !walk(&env, false, g_root, guest.page_base >> 12, access, &host))
        return false;
    host.perms &= guest.perms;
    *out = host;
    return true;
}

aul4_tlb_result aul4_direct_tlb_lookup(const aul4_tlb_slot *slots, size_t count,
                                       uint64_t base_vpn, uint64_t vpn, aul4_page *out)
{
    if (vpn < base_vpn || vpn - base_vpn >= count)
        return AUL4_MISS;
    const aul4_tlb_slot *slot = &slots[vpn - base_vpn];
    if (!slot->present)
        return AUL4_CACHED_FAULT;
    *out = slot->page;
    return AUL4_HIT;
}

/* consumeWcet on a bounded refill queue. Check all arithmetic and eligibility
 * before modifying any entry. Draining makes room for exactly the charge
 * within the budget cap, even when the last slot must be coalesced. */
static bool consume_wcet(aul4_sched_ctx *sc, uint64_t now, uint64_t charge)
{
    if (!sc->period || now > UINT64_MAX - sc->period || sc->count > sc->max_refills)
        return false;
    uint64_t total = 0, budget = 0;
    for (size_t i = 0; i < sc->count; ++i) {
        const aul4_refill r = sc->refills[i];
        if (r.amount > sc->budget - total)
            return false;
        total += r.amount;
        if (r.eligible_at <= now)
            budget += r.amount;
    }
    if (budget < charge)
        return false;

    uint64_t need = charge;
    size_t kept = 0;
    for (size_t i = 0; i < sc->count; ++i) {
        aul4_refill r = sc->refills[i];
        if (need && r.eligible_at <= now) {
            if (need >= r.amount) {
                need -= r.amount;
                continue;
            }
            r.amount -= need;
            need = 0;
        }
        sc->refills[kept++] = r;
    }
    const uint64_t due = now + sc->period;
    if (kept < sc->max_refills) {
        sc->refills[kept++] = (aul4_refill){charge, due};
    } else {
        aul4_refill *last = &sc->refills[kept - 1];
        last->amount += charge;
        if (last->eligible_at < due)
            last->eligible_at = due;
    }
    sc->count = kept;
    return true;
}

/* Refuse a donor back-edge, an invalid link, or a malformed cycle. */
static bool outside_donors(const aul4_ipc_kernel *st, uint64_t tid)
{
    uint64_t sender = st->sc.owner;
    if (!st->sc.donated)
        return true;
    size_t id = st->sc.top_reply;
    for (size_t left = st->count; left; --left) {
        if (id >= st->count)
            return false;
        const aul4_reply_slot *s = &st->replies[id];
        if (!s->occupied || s->cap.id != id || !s->cap.linear || s->cap.consumed ||
            s->cap.callee != sender || s->cap.caller == tid)
            return false;
        if (!s->has_parent)
            return true;
        sender = s->cap.caller;
        id = s->parent;
    }
    return false;
}

bool aul4_ipc_fastpath_rendezvous(aul4_ipc_kernel *st, aul4_endpoint *ep,
                                  aul4_endpoint_cap cap, uint64_t sender, aul4_msg msg,
                                  uint64_t now, uint64_t reply_id, aul4_delivery *out)
{
    aul4_tcb receiver;
    if (ep->queue != AUL4_RECV || !ep->count || msg.count > AUL4_MAX_REGS ||
        cap.id != ep->id || !cap.can_write || !st->lookup(st->ctx, ep->waiters[0], &receiver) ||
        !receiver.passive || receiver.priority < st->ready_priority ||
        reply_id >= st->count || st->replies[reply_id].occupied)
        return false;
    const uint64_t tid = ep->waiters[0];
    const uint64_t charge = AUL4_IPC_BASE + AUL4_PER_REG * msg.count;
    if (st->sc.owner != sender || sender == tid || !outside_donors(st, tid) ||
        !consume_wcet(&st->sc, now, charge))
        return false;
    ++ep->waiters;
    if (--ep->count == 0)
        ep->queue = AUL4_IDLE;
    out->target = tid;
    out->badge = cap.badge;
    out->count = msg.count;
    for (size_t i = 0; i < msg.count; ++i)
        out->regs[i] = msg.words[i];
    out->charged = charge;
    out->reply = (aul4_reply_cap){reply_id, sender, tid, true, false};
    aul4_sched_ctx *sc = &st->sc;
    aul4_reply_slot *slot = &st->replies[reply_id];
    slot->cap = out->reply;
    slot->occupied = true;
    slot->has_parent = sc->donated;
    slot->parent = sc->donated ? sc->top_reply : 0;
    sc->owner = tid;
    sc->donated = true;
    sc->top_reply = (size_t)reply_id;
    return true;
}

bool aul4_consume_reply(aul4_ipc_kernel *st, aul4_reply_cap cap, aul4_msg msg,
                        uint64_t *target, aul4_msg *out)
{
    if (cap.id >= st->count || !st->replies[cap.id].occupied || !cap.linear || cap.consumed)
        return false;
    aul4_sched_ctx *sc = &st->sc;
    if (!sc->donated || sc->top_reply != cap.id || sc->owner != cap.callee)
        return false;
    const aul4_reply_slot *slot = &st->replies[cap.id];
    aul4_reply_cap *saved = &st->replies[cap.id].cap;
    if (saved->id != cap.id || saved->caller != cap.caller || saved->callee != cap.callee ||
        saved->linear != cap.linear || saved->consumed != cap.consumed)
        return false;
    saved->linear = false;
    saved->consumed = true;
    sc->owner = cap.caller;
    sc->donated = slot->has_parent;
    sc->top_reply = slot->parent;
    *target = cap.caller;
    *out = msg;
    return true;
}

static bool notification_valid(const aul4_notification *nt)
{
    if ((!nt->has_bound && nt->bound_blocked) || nt->count > nt->capacity ||
        (nt->capacity && (!nt->waiters || nt->head >= nt->capacity)))
        return false;
    switch (nt->state) {
    case AUL4_N_IDLE:    return !nt->count && !nt->badge;
    case AUL4_N_WAITING: return nt->count && !nt->badge;
    case AUL4_N_ACTIVE:  return !nt->count && nt->badge;
    }
    return false;
}

aul4_notify_result aul4_notify_signal(aul4_notification *nt, uint64_t incoming,
                                       aul4_wakeup *event)
{
    if (!notification_valid(nt))
        return AUL4_REJECTED;
    if (nt->state == AUL4_N_WAITING) {
        event->tid = nt->waiters[nt->head];
        if (++nt->head == nt->capacity)
            nt->head = 0;
        if (--nt->count == 0)
            nt->state = AUL4_N_IDLE;
    } else if (nt->state == AUL4_N_IDLE && nt->has_bound && nt->bound_blocked) {
        event->tid = nt->bound_tid;
    } else {
        nt->badge |= incoming;
        nt->state = nt->badge ? AUL4_N_ACTIVE : AUL4_N_IDLE;
        return AUL4_PENDING;
    }
    if (nt->has_bound && nt->bound_tid == event->tid)
        nt->bound_blocked = false;
    nt->badge = 0; /* wake */
    event->badge = incoming;
    return AUL4_DELIVERED;
}

aul4_notify_result aul4_notify_wait(aul4_notification *nt, uint64_t caller,
                                     aul4_wakeup *event)
{
    if (!notification_valid(nt))
        return AUL4_REJECTED;
    if (nt->state == AUL4_N_ACTIVE) {
        event->tid = caller;
        event->badge = nt->badge;
        nt->badge = 0; /* consume */
        nt->state = AUL4_N_IDLE;
        return AUL4_DELIVERED;
    }
    if (nt->count == nt->capacity)
        return AUL4_REJECTED;
    const size_t room = nt->capacity - nt->head;
    const size_t tail = nt->count < room ? nt->head + nt->count : nt->count - room;
    nt->waiters[tail] = caller;
    ++nt->count;
    nt->state = AUL4_N_WAITING;
    return AUL4_PENDING;
}

static bool queued(const aul4_endpoint *ep, aul4_queue kind, uint64_t tid)
{
    if (ep->queue == kind)
        for (size_t i = 0; i < ep->count; ++i)
            if (ep->waiters[i] == tid)
                return true;
    return false;
}

static bool sleeping(const aul4_kernel *k, uint64_t tid)
{
    const aul4_notification *nt = &k->ntfn;
    if (!notification_valid(nt) || queued(&k->endpoint, AUL4_RECV, tid) ||
        queued(&k->endpoint, AUL4_SEND, tid) || !outside_donors(&k->ipc, tid))
        return true;
    size_t slot = nt->head;
    for (size_t i = 0; i < nt->count; ++i) {
        if (nt->waiters[slot] == tid)
            return true;
        if (++slot == nt->capacity)
            slot = 0;
    }
    return false;
}

static void refresh_binding(aul4_kernel *k)
{
    k->ntfn.bound_blocked = k->ntfn.has_bound &&
        queued(&k->endpoint, AUL4_RECV, k->ntfn.bound_tid);
}

bool aul4_kernel_call(aul4_kernel *k, aul4_endpoint_cap cap, uint64_t caller, aul4_msg msg,
                      uint64_t now, uint64_t id, aul4_delivery *out)
{
    if (now < k->now || sleeping(k, caller) ||
        !aul4_ipc_fastpath_rendezvous(&k->ipc, &k->endpoint, cap, caller, msg, now, id, out))
        return false;
    k->now = now;
    refresh_binding(k);
    return true;
}

bool aul4_kernel_reply(aul4_kernel *k, uint64_t server, aul4_reply_cap cap,
                       aul4_msg msg, uint64_t *target, aul4_msg *out)
{
    return server == cap.callee && !sleeping(k, server) &&
           aul4_consume_reply(&k->ipc, cap, msg, target, out);
}

aul4_notify_result aul4_kernel_signal(aul4_kernel *k, uint64_t badge, aul4_wakeup *event)
{
    if (!notification_valid(&k->ntfn))
        return AUL4_REJECTED;
    refresh_binding(k);
    aul4_notify_result r = aul4_notify_signal(&k->ntfn, badge, event);
    aul4_endpoint *ep = &k->endpoint;
    if (r == AUL4_DELIVERED && ep->queue == AUL4_RECV) {
        size_t kept = 0;
        for (size_t i = 0; i < ep->count; ++i)
            if (ep->waiters[i] != event->tid)
                ep->waiters[kept++] = ep->waiters[i];
        ep->count = kept;
        if (!kept)
            ep->queue = AUL4_IDLE;
        refresh_binding(k);
    }
    return r;
}

aul4_notify_result aul4_kernel_wait(aul4_kernel *k, uint64_t caller, aul4_wakeup *event)
{
    if (sleeping(k, caller))
        return AUL4_REJECTED;
    aul4_notify_result r = aul4_notify_wait(&k->ntfn, caller, event);
    if (r != AUL4_REJECTED)
        refresh_binding(k);
    return r;
}

bool aurora_epoch_cap_live(const aurora_epoch_slot *slots, size_t count,
                           size_t index, uint64_t minted_gen)
{
    unsigned child_depth = 4;
    for (unsigned fuel = 4; fuel; --fuel) {
        if (index >= count)
            return false;
        const aurora_epoch_slot *slot = &slots[index];
        if (!slot->present || slot->gen == UINT64_MAX || slot->depth >= child_depth || slot->gen != minted_gen)
            return false;
        if (!slot->has_parent)
            return true;
        child_depth = slot->depth;
        index = slot->parent;
        minted_gen = slot->parent_gen;
    }
    return false;
}

bool aurora_epoch_arena_revoke_o1(aurora_epoch_slot *slots, size_t count, size_t index)
{
    if (index >= count || !slots[index].present)
        return false;
    if (slots[index].gen == UINT64_MAX) {
        slots[index].present = false;
        return false;
    }
    ++slots[index].gen;
    if (slots[index].gen == UINT64_MAX)
        slots[index].present = false;
    return true;
}

bool aurora_gen_lease_validate(const aurora_gen_lease *slot, uint64_t cap_gen)
{
    return slot->state == AURORA_IN_FLIGHT && slot->gen == cap_gen;
}

bool aurora_gen_lease_step(aurora_gen_lease *slot, aurora_lease_op op, uint64_t gen)
{
    switch (op) {
    case AURORA_ACQUIRE:
        if (slot->state != AURORA_IDLE)
            return false;
        slot->state = AURORA_IN_FLIGHT;
        return true;
    case AURORA_REAP:
        if (slot->state != AURORA_CANCELING || gen != slot->gen)
            return false;
        break;
    case AURORA_COMPLETE:
    case AURORA_CANCEL:
        if (!aurora_gen_lease_validate(slot, gen))
            return false;
        if (slot->needs_drain_fence) {
            slot->state = AURORA_CANCELING;
            return true;
        }
        break;
    default:
        return false;
    }
    if (slot->gen == UINT64_MAX)
        return false;
    ++slot->gen;
    slot->state = AURORA_IDLE;
    return true;
}

bool aul4_publish_invalidation(aul4_shootdown *s)
{
    if (s->pending || s->generation == UINT64_MAX)
        return false;
    for (size_t i = 0; i < s->count; ++i)
        if (s->harts[i].seen > s->generation)
            return false;
    ++s->generation;
    s->pending = true;
    return true;
}

static void flush_hart(aul4_hart *h, uint64_t generation)
{
    h->live = 0;
    h->seen = generation;
}

bool aul4_ack_ipi(aul4_shootdown *s, size_t hart, uint64_t generation)
{
    if (!s->pending || s->generation != generation || hart >= s->count)
        return false;
    flush_hart(&s->harts[hart], generation);
    return true;
}

bool aul4_reenter(aul4_shootdown *s, size_t hart)
{
    if (hart >= s->count || s->harts[hart].active)
        return false;
    aul4_hart *h = &s->harts[hart];
    if (h->seen != s->generation)
        flush_hart(h, s->generation);
    h->active = true;
    return true;
}

aul4_tlb_result aul4_hart_lookup(const aul4_shootdown *s, size_t hart,
                                  uint64_t base_vpn, uint64_t vpn, aul4_page *out)
{
    if (s->pending || hart >= s->count)
        return AUL4_MISS;
    const aul4_hart *h = &s->harts[hart];
    if (!h->active || h->seen != s->generation)
        return AUL4_MISS;
    return aul4_direct_tlb_lookup(h->tlb, h->live, base_vpn, vpn, out);
}

bool aul4_recycle_frame(aul4_shootdown *s, aul4_iommu *io)
{
    if (!s->pending)
        return false;
    for (size_t i = 0; i < s->count; ++i)
        if (s->harts[i].active && s->harts[i].seen != s->generation)
            return false;
    for (size_t i = 0; i < io->count; ++i)
        if (io->streams[i].lease.state != AURORA_IDLE)
            return false;
    s->pending = false;
    for (size_t i = 0; i < io->count; ++i)
        io->streams[i].mapped = false;
    return true;
}

/* Do not let a descriptor redirect a page-table read into a DMA frame. */
static uint64_t read_protected_pte(void *ctx, uint64_t addr)
{
    const aul4_iommu *io = ctx;
    uint64_t hue;
    return io->hue(io->ctx, addr >> 12, &hue) ? 0 : io->read(io->ctx, addr);
}

size_t aul4_dma_burst(const aul4_iommu *io, size_t stream, uint64_t gen,
                      aul4_dma_op *ops, size_t n)
{
    if (stream >= io->count)
        return 0;
    const aul4_stream entry = io->streams[stream];
    if (!entry.mapped || !entry.lease.needs_drain_fence ||
        !aurora_gen_lease_validate(&entry.lease, gen) ||
        (entry.root & 16383))
        return 0;
    const walk_env env = {read_protected_pte, (void *)io, entry.root, true, false, false, false};
    for (size_t i = 0; i < n; ++i) {
        const uint64_t iova = ops[i].iova;
        const aul4_access access = ops[i].access;
        aul4_page page;
        uint64_t hue;
        if ((access != AUL4_R && access != AUL4_W) || (iova & 7) ||
            !walk(&env, false, entry.root, iova >> 12, access, &page) ||
            !io->hue(io->ctx, page.page_base >> 12, &hue) || hue != entry.hue)
            return i;
        const uint64_t addr = page.page_base + (iova & 4095);
        if (access == AUL4_R)
            ops[i].word = io->read(io->ctx, addr);
        else
            io->write(io->ctx, addr, ops[i].word);
    }
    return n;
}

static bool supported_trap(aul4_trap t, uint64_t virtio_page)
{
    switch (t.scause) {
    case 10: /* VS ECALL, SBI set_timer */
        return !t.a7 || (t.a7 == 0x54494d45 && !t.a6);
    case 22: /* Virtual instruction, WFI */
        return t.instruction == 0x10500073;
    case 23: /* Store guest-page fault. htval holds GPA shifted by two. */
        /* RV64 integer stores SB, SH, SW and SD use funct3 = 0..3. */
        return (t.instruction & 0x7f) == 0x23 && ((t.instruction >> 12) & 7) < 4 &&
               (t.htval >> 10) == virtio_page;
    default:
        return false;
    }
}

bool aul4_vm_exit(aul4_kernel *k, aul4_vm *vm, aul4_trap trap,
                  uint64_t now, uint64_t id, aul4_delivery *out)
{
    if (!vm->hyp || !vm->mcs || !vm->in_vs || !vm->vs_resident || vm->vs_owner != vm->guest ||
        !supported_trap(trap, vm->virtio_page) || k->endpoint.queue != AUL4_RECV ||
        !k->endpoint.count || k->endpoint.waiters[0] != vm->vmm)
        return false;
    const uint64_t regs[] = {trap.htval, trap.htinst, trap.vsepc, trap.scause};
    if (!aul4_kernel_call(k, vm->cap, vm->guest, (aul4_msg){regs, 4}, now, id, out))
        return false;
    vm->hgatp = 0;
    vm->satp = vm->vmm_satp;
    vm->in_vs = false;
    return true;
}

static int compare(const aurora_nullifier *a, const aurora_nullifier *b)
{
    for (int i = 3; i >= 0; --i)
        if (a->limb[i] != b->limb[i])
            return a->limb[i] < b->limb[i] ? -1 : 1;
    return 0;
}

bool aurora_mode_b_merge_nullifiers(const aurora_nullifier *a, size_t na,
                                    const aurora_nullifier *b, size_t nb,
                                    aurora_nullifier *out, size_t capacity)
{
    if (na > capacity || nb > capacity - na)
        return false;
    size_t i = 0, j = 0, k = 0;
    while (i < na || j < nb) {
        const aurora_nullifier *next;
        if (j == nb || (i < na && compare(&a[i], &b[j]) < 0))
            next = &a[i++];
        else
            next = &b[j++];
        /* Also enforce the strict-order premises within each input, including tails. */
        if (k && compare(&out[k - 1], next) >= 0)
            return false;
        out[k++] = *next;
    }
    return true;
}

typedef enum { INTEGER_CARRY, GF2_POLY_XOR } brick_mode;

static uint16_t brick(brick_mode mode, uint8_t a, uint8_t b)
{
    if (mode == INTEGER_CARRY)
        return (uint16_t)((unsigned)a * b);
    uint16_t acc = 0;
    for (unsigned k = 0; k < 8; ++k)
        if ((b >> k) & 1u)
            acc ^= (uint16_t)((unsigned)a << k);
    return acc;
}

/* Accumulate each of the 64 weighted 16-bit products into two 64-bit limbs.
 * The diagonal at shift 56 straddles the limb boundary in both modes. */
static aurora_u128 recombine(brick_mode mode, uint64_t a, uint64_t b)
{
    aurora_u128 acc = {0, 0};
    for (unsigned i = 0; i < 8; ++i) {
        for (unsigned j = 0; j < 8; ++j) {
            const uint64_t p = brick(mode, (uint8_t)(a >> (8*i)), (uint8_t)(b >> (8*j)));
            const unsigned shift = 8 * (i + j);
            const uint64_t lo = shift < 64 ? p << shift : 0;
            const uint64_t hi = shift >= 64 ? p << (shift - 64) : (shift == 56 ? p >> 8 : 0);
            if (mode == GF2_POLY_XOR) {
                acc.lo ^= lo;
                acc.hi ^= hi;
            } else {
                acc.lo += lo;
                acc.hi += hi + (acc.lo < lo);
            }
        }
    }
    return acc;
}

uint64_t aurora_past_8x8_recombine_u64(uint64_t a, uint64_t b)
{
    return recombine(INTEGER_CARRY, a, b).lo;
}

aurora_u128 aurora_past_8x8_recombine_clmul64(uint64_t a, uint64_t b)
{
    return recombine(GF2_POLY_XOR, a, b);
}
