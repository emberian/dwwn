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

/* The kernel. Each function follows the Lean definition of the same name in
 * Aul4.Kernel.Syscall, checks in the same order, and writes only after the
 * last check. */

static aul4_result refuse(aul4_error e)
{
    return (aul4_result){AUL4_ERROR, (uint64_t)e, 0, {NULL, 0}};
}

static aul4_result plain(aul4_status status)
{
    return (aul4_result){status, 0, 0, {NULL, 0}};
}

static bool bank_live(const aul4_kernel *k, uint64_t bank, uint64_t gen)
{
    for (unsigned fuel = 5; fuel; --fuel) { /* maxDepth + 1 */
        if (bank >= k->max_objs || !k->banks[bank].present || k->banks[bank].gen != gen)
            return false;
        if (!k->banks[bank].has_parent)
            return true;
        gen = k->banks[bank].parent_gen;
        bank = k->banks[bank].parent;
    }
    return false;
}

/* KernelState.lookupCap: guarded resolution from the thread's own root node.
 * The pointer must be consumed exactly. Every node must sit in a live bank and
 * every capability on the path must be live in the derivation arena. */
static const aul4_cap *lookup_cap(const aul4_kernel *k, const aul4_tcb *t, aul4_cptr p)
{
    uint64_t id = t->cspace_root;
    size_t at = 0;
    for (unsigned hops = 16; hops; --hops) {
        if (id >= k->max_objs || !k->cnodes[id].present)
            return NULL;
        const aul4_cnode *node = &k->cnodes[id];
        if (!bank_live(k, node->bank, node->bank_gen))
            return NULL;
        if (p.count - at <= node->guard_len)
            return NULL;
        for (size_t i = 0; i < node->guard_len; ++i)
            if (p.nib[at + i] != node->guard[i])
                return NULL;
        at += node->guard_len;
        const uint8_t index = p.nib[at++];
        if (index >= 16)
            return NULL;
        const aul4_cap *cap = &node->slots[index];
        if (cap->tag == AUL4_CAP_EMPTY ||
            !aurora_epoch_cap_live(k->epochs, k->max_slots, cap->slot, cap->gen))
            return NULL;
        if (cap->tag == AUL4_CAP_OBJECT)
            return at == p.count ? cap : NULL;
        id = cap->obj;
    }
    return NULL;
}

/* KernelState.lookupObj: the kind and the rights the operation needs. */
static const aul4_cap *lookup_obj(const aul4_kernel *k, const aul4_tcb *t, aul4_cptr p,
                                  aul4_kind kind, uint16_t need)
{
    const aul4_cap *cap = lookup_cap(k, t, p);
    if (!cap || cap->kind != kind || (cap->rights & need) != need || cap->obj >= k->max_objs)
        return NULL;
    return cap;
}

/* Only a thread that exists and is not blocked acts. */
static bool may_run(const aul4_kernel *k, uint64_t thread, aul4_result *why)
{
    if (thread >= k->max_objs || !k->tcbs[thread].present) {
        *why = refuse(AUL4_NO_THREAD);
        return false;
    }
    if (k->tcbs[thread].wait != AUL4_READY) {
        *why = refuse(AUL4_NOT_RUNNABLE);
        return false;
    }
    return true;
}

static void push(aul4_kernel *k, aul4_fifo *q, uint64_t thread)
{
    if (q->count++)
        k->tcbs[q->tail].next = thread;
    else
        q->head = thread;
    q->tail = thread;
}

static uint64_t pop(const aul4_kernel *k, aul4_fifo *q)
{
    const uint64_t thread = q->head;
    q->head = k->tcbs[thread].next;
    if (--q->count && k->tcbs[thread].wait == AUL4_WAIT_RECV)
        k->tcbs[q->head].out_badge = 0;
    return thread;
}

/* The receive queue alone supports cancellation. A receiver has no
 * outgoing message, so its out_badge word holds the previous thread id.
 * For an imported forward-only queue, index the chain on the first miss.
 * Ignore the last next field: a tail may still name a former successor. */
static bool receiver_prev(aul4_kernel *k, const aul4_fifo *q, uint64_t thread, uint64_t *prev)
{
    const aul4_tcb *t = &k->tcbs[thread];
    const uint64_t p = t->out_badge;
    if (p < k->max_objs && p != q->tail && k->tcbs[p].present &&
        k->tcbs[p].wait == AUL4_WAIT_RECV && k->tcbs[p].wait_on == t->wait_on &&
        k->tcbs[p].next == thread) {
        *prev = p;
        return true;
    }
    uint64_t at = q->head;
    bool found = false;
    for (size_t i = 1; i < q->count; ++i) {
        const uint64_t next = k->tcbs[at].next;
        k->tcbs[next].out_badge = at;
        if (next == thread) {
            *prev = at;
            found = true;
        }
        at = next;
    }
    return found;
}

/* EndpointQueueState.dropRecv. Thread zero is valid: membership at an
 * end is determined by the queue's head and tail, never a sentinel. */
static void unlink_thread(aul4_kernel *k, aul4_fifo *q, uint64_t thread)
{
    const aul4_tcb *t = &k->tcbs[thread];
    if (!q->count || t->wait != AUL4_WAIT_RECV || k->eps[t->wait_on].senders)
        return;
    uint64_t prev = 0;
    const uint64_t next = t->next;
    if (thread == q->head) {
        q->head = next;
    } else {
        if (!receiver_prev(k, q, thread, &prev))
            return;
        k->tcbs[prev].next = next;
    }
    if (thread == q->tail)
        q->tail = prev;
    else
        k->tcbs[next].out_badge = prev;
    --q->count;
}

static void block(aul4_tcb *t, aul4_wait wait, uint64_t on)
{
    t->wait = wait;
    t->wait_on = on;
}

static void copy(aul4_buffer *to, aul4_msg from)
{
    to->count = from.count;
    for (size_t i = 0; i < from.count; ++i)
        to->w[i] = from.words[i];
}

static aul4_msg registers(const aul4_tcb *t)
{
    return (aul4_msg){t->regs.w, t->regs.count};
}

static aul4_result deliver(aul4_kernel *k, aul4_status status, uint64_t thread,
                           aul4_msg msg, uint64_t badge)
{
    aul4_tcb *t = &k->tcbs[thread];
    copy(&t->regs, msg);
    t->badge = badge;
    t->wait = AUL4_READY;
    return (aul4_result){status, thread, badge, registers(t)};
}

aul4_result aul4_sys_send(aul4_kernel *k, uint64_t thread, aul4_cptr cptr, aul4_msg msg)
{
    aul4_result r;
    if (!may_run(k, thread, &r))
        return r;
    if (msg.count > AUL4_MAX_REGS)
        return refuse(AUL4_CAPACITY);
    aul4_tcb *t = &k->tcbs[thread];
    const aul4_cap *cap = lookup_obj(k, t, cptr, AUL4_ENDPOINT, AUL4_SEND);
    if (!cap || !k->eps[cap->obj].present)
        return refuse(AUL4_INVALID_CAP);
    aul4_endpoint *ep = &k->eps[cap->obj];
    const uint64_t badge = k->badges[cap->slot];
    if (ep->queue.count && !ep->senders)
        return deliver(k, AUL4_DELIVERED, pop(k, &ep->queue), msg, badge);
    ep->senders = true;
    push(k, &ep->queue, thread);
    copy(&t->outbox, msg);
    t->out_badge = badge;
    block(t, AUL4_WAIT_SEND, cap->obj);
    return plain(AUL4_BLOCKED);
}

static const aul4_cap *recv_cap(const aul4_kernel *k, const aul4_tcb *t, aul4_cptr cptr)
{
    const aul4_cap *cap = lookup_obj(k, t, cptr, AUL4_ENDPOINT, AUL4_RECV);
    return cap && k->eps[cap->obj].present ? cap : NULL;
}

/* With a validated endpoint, receiving can deliver or block but cannot fail. */
static aul4_result receive(aul4_kernel *k, uint64_t thread, const aul4_cap *cap)
{
    aul4_tcb *t = &k->tcbs[thread];
    if (t->has_ntfn && t->bound_ntfn < k->max_objs) {
        aul4_notification *nt = &k->ntfns[t->bound_ntfn];
        if (nt->present && nt->has_bound && nt->bound == thread && nt->badge) {
            const uint64_t badge = nt->badge;
            nt->badge = 0; /* consume by receive */
            return deliver(k, AUL4_RECEIVED, thread, (aul4_msg){NULL, 0}, badge);
        }
    }
    aul4_endpoint *ep = &k->eps[cap->obj];
    if (ep->queue.count && ep->senders) {
        aul4_tcb *sender = &k->tcbs[pop(k, &ep->queue)];
        sender->wait = AUL4_READY;
        return deliver(k, AUL4_RECEIVED, thread,
                       (aul4_msg){sender->outbox.w, sender->outbox.count}, sender->out_badge);
    }
    ep->senders = false;
    t->out_badge = ep->queue.count ? ep->queue.tail : 0;
    push(k, &ep->queue, thread);
    block(t, AUL4_WAIT_RECV, cap->obj);
    return plain(AUL4_BLOCKED);
}

aul4_result aul4_sys_recv(aul4_kernel *k, uint64_t thread, aul4_cptr cptr)
{
    aul4_result r;
    if (!may_run(k, thread, &r))
        return r;
    const aul4_cap *cap = recv_cap(k, &k->tcbs[thread], cptr);
    return cap ? receive(k, thread, cap) : refuse(AUL4_INVALID_CAP);
}

/* The refill queue totals at most the budget, so the sums cannot overflow. */
static bool can_charge(const aul4_sched_ctx *sc, uint64_t now, uint64_t amount)
{
    uint64_t total = 0, eligible = 0;
    if (!sc->period || !sc->max_refills || now > UINT64_MAX - sc->period ||
        sc->count > sc->max_refills)
        return false;
    for (size_t i = 0; i < sc->count; ++i) {
        const aul4_refill r = sc->refills[i];
        if (r.amount > sc->budget - total)
            return false;
        total += r.amount;
        if (r.eligible_at <= now)
            eligible += r.amount;
    }
    return amount <= eligible;
}

/* Aurora.OS.consumeWcet after can_charge: drain eligible refills in order, then
 * return the amount one period later. Draining leaves room for it within the
 * budget; a full queue folds it into the last refill. */
static void charge(aul4_sched_ctx *sc, uint64_t now, uint64_t amount)
{
    uint64_t need = amount;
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
        sc->refills[kept++] = (aul4_refill){amount, due};
    } else {
        aul4_refill *last = &sc->refills[kept - 1];
        last->amount += amount;
        if (last->eligible_at < due)
            last->eligible_at = due;
    }
    sc->count = kept;
}

static aul4_sched_ctx *running_on(aul4_kernel *k, const aul4_tcb *t)
{
    if (!t->has_sc || t->cur_sc >= k->max_objs || !k->scheds[t->cur_sc].present)
        return NULL;
    return &k->scheds[t->cur_sc];
}

/* sysCall: the caller's context is charged and handed to a passive receiver
 * that is already waiting. A thread blocked in receive is on no reply stack,
 * so the donation cannot close a cycle. */
static aul4_result call(aul4_kernel *k, uint64_t thread, bool exit, aul4_cptr cptr, aul4_msg msg)
{
    aul4_tcb *t = &k->tcbs[thread];
    const aul4_cap *cap = lookup_obj(k, t, cptr, AUL4_ENDPOINT, AUL4_SEND);
    if (!cap || !k->eps[cap->obj].present)
        return refuse(AUL4_INVALID_CAP);
    aul4_endpoint *ep = &k->eps[cap->obj];
    aul4_sched_ctx *sc = running_on(k, t);
    if (!sc)
        return refuse(AUL4_NO_SCHED_CTX);
    const uint64_t cost = AUL4_IPC_BASE + AUL4_PER_REG * msg.count;
    if ((!exit && k->vm.in_vs) || cost > cap->max_wcet)
        return refuse(AUL4_DENIED);
    if (!ep->queue.count || ep->senders || !k->tcbs[ep->queue.head].passive ||
        sc->owner != thread || !can_charge(sc, k->now, cost))
        return refuse(AUL4_NO_RENDEZVOUS);
    if (k->tcbs[ep->queue.head].has_sc)
        return refuse(AUL4_BUSY);
    if (k->next_reply >= k->max_replies)
        return refuse(AUL4_CAPACITY);

    const uint64_t badge = k->badges[cap->slot], context = t->cur_sc;
    const uint64_t receiver = pop(k, &ep->queue), reply = k->next_reply++;
    charge(sc, k->now, cost);
    k->replies[reply] = (aul4_reply_slot){true, sc->donated, thread, receiver, sc->top_reply};
    sc->donated = true;
    sc->top_reply = reply;
    sc->owner = receiver;
    t->has_sc = false;
    block(t, AUL4_WAIT_REPLY, context);
    k->tcbs[receiver].has_sc = true;
    k->tcbs[receiver].cur_sc = context;
    if (exit) {
        aul4_vm *vm = &k->vm;
        vm->parked = true;
        vm->parked_satp = vm->satp;
        vm->parked_hgatp = vm->hgatp;
        vm->in_vs = false;
        vm->hgatp = 0;
        vm->satp = vm->vmm_satp;
    }
    return deliver(k, AUL4_DELIVERED, receiver, msg, badge);
}

aul4_result aul4_sys_call(aul4_kernel *k, uint64_t thread, aul4_cptr cptr, aul4_msg msg)
{
    aul4_result r;
    if (!may_run(k, thread, &r))
        return r;
    if (msg.count > AUL4_MAX_REGS)
        return refuse(AUL4_CAPACITY);
    return call(k, thread, false, cptr, msg);
}

/* sysReply: answer the innermost call made on the context this thread runs on.
 * The kernel holds the reply slot, and spends it. */
static aul4_result reply(aul4_kernel *k, uint64_t thread, aul4_msg msg, const aul4_cptr *recv)
{
    aul4_result r;
    if (!may_run(k, thread, &r))
        return r;
    if (msg.count > AUL4_MAX_REGS)
        return refuse(AUL4_CAPACITY);
    aul4_tcb *t = &k->tcbs[thread];
    aul4_sched_ctx *sc = running_on(k, t);
    if (!sc)
        return refuse(AUL4_NO_SCHED_CTX);
    if (!sc->donated || !k->replies[sc->top_reply].live)
        return refuse(AUL4_NO_CALLER);
    aul4_reply_slot *slot = &k->replies[sc->top_reply];
    if (slot->callee != thread)
        return refuse(AUL4_DENIED);
    /* Preserve reply error priority, then validate the receive before spending
     * the reply. The reply changes neither the CSpace nor the endpoint. */
    const aul4_cap *cap = recv ? recv_cap(k, t, *recv) : NULL;
    if (recv && !cap)
        return refuse(AUL4_INVALID_CAP);

    const uint64_t caller = slot->caller;
    slot->live = false;
    sc->donated = slot->has_parent;
    sc->top_reply = slot->parent;
    sc->owner = caller;
    k->tcbs[caller].has_sc = true;
    k->tcbs[caller].cur_sc = t->cur_sc;
    t->has_sc = false;
    aul4_vm *vm = &k->vm;
    if (vm->parked && caller == vm->guest) {
        vm->parked = false;
        vm->in_vs = true;
        vm->satp = vm->parked_satp;
        vm->hgatp = vm->parked_hgatp;
    }
    r = deliver(k, AUL4_REPLIED, caller, msg, 0);
    return cap ? receive(k, thread, cap) : r;
}

aul4_result aul4_sys_reply(aul4_kernel *k, uint64_t thread, aul4_msg msg)
{
    return reply(k, thread, msg, NULL);
}

aul4_result aul4_sys_reply_recv(aul4_kernel *k, uint64_t thread, aul4_cptr cptr, aul4_msg msg)
{
    return reply(k, thread, msg, &cptr);
}

/* notifySignal: an explicit waiter first, then the bound thread if it is
 * blocked in a receive, else accumulate. */
aul4_result aul4_sys_signal(aul4_kernel *k, uint64_t thread, aul4_cptr cptr)
{
    aul4_result r;
    if (!may_run(k, thread, &r))
        return r;
    const aul4_cap *cap = lookup_obj(k, &k->tcbs[thread], cptr, AUL4_NOTIFICATION, AUL4_SEND);
    if (!cap || !k->ntfns[cap->obj].present)
        return refuse(AUL4_INVALID_CAP);
    aul4_notification *nt = &k->ntfns[cap->obj];
    const uint64_t incoming = k->badges[cap->slot];
    const aul4_msg none = {NULL, 0};
    if (nt->queue.count)
        return deliver(k, AUL4_DELIVERED, pop(k, &nt->queue), none, incoming);
    if (!nt->badge && nt->has_bound && k->tcbs[nt->bound].wait == AUL4_WAIT_RECV) {
        unlink_thread(k, &k->eps[k->tcbs[nt->bound].wait_on].queue, nt->bound);
        return deliver(k, AUL4_DELIVERED, nt->bound, none, incoming);
    }
    nt->badge |= incoming;
    return plain(AUL4_DONE);
}

aul4_result aul4_sys_wait(aul4_kernel *k, uint64_t thread, aul4_cptr cptr)
{
    aul4_result r;
    if (!may_run(k, thread, &r))
        return r;
    aul4_tcb *t = &k->tcbs[thread];
    const aul4_cap *cap = lookup_obj(k, t, cptr, AUL4_NOTIFICATION, AUL4_RECV);
    if (!cap || !k->ntfns[cap->obj].present)
        return refuse(AUL4_INVALID_CAP);
    aul4_notification *nt = &k->ntfns[cap->obj];
    if (nt->badge) {
        const uint64_t badge = nt->badge;
        nt->badge = 0; /* consume by wait */
        return deliver(k, AUL4_RECEIVED, thread, (aul4_msg){NULL, 0}, badge);
    }
    push(k, &nt->queue, thread);
    block(t, AUL4_WAIT_NTFN, cap->obj);
    return plain(AUL4_BLOCKED);
}

/* The next free address of a region: past its cursor and past every child. */
static bool region_cursor(const aul4_kernel *k, uint64_t region, uint64_t *mark, uint64_t *limit)
{
    if (region == k->root.id) {
        *mark = k->root.watermark;
        *limit = k->root.limit;
    } else {
        const aul4_region *r = &k->alloc[region];
        if (!r->present || !r->is_untyped)
            return false;
        *mark = r->base;
        *limit = r->base + r->size;
    }
    for (size_t i = 0; i < k->next_obj; ++i) {
        const aul4_region *c = &k->alloc[i];
        if (c->present && c->parent == region && c->base + c->size > *mark)
            *mark = c->base + c->size;
    }
    return true;
}

/* sysRetype: carve an object and put its original capability in an empty slot
 * of the caller's root node. */
aul4_result aul4_sys_retype(aul4_kernel *k, uint64_t thread, aul4_cptr untyped, aul4_kind kind,
                            uint64_t size, uint8_t dest)
{
    aul4_result r;
    if (!may_run(k, thread, &r))
        return r;
    const aul4_tcb *t = &k->tcbs[thread];
    const aul4_cap *cap = lookup_obj(k, t, untyped, AUL4_UNTYPED, AUL4_MANAGE);
    if (!cap || dest >= 16 || kind < AUL4_ENDPOINT || kind > AUL4_UNTYPED)
        return refuse(AUL4_INVALID_CAP);
    aul4_cap *slot = &k->cnodes[t->cspace_root].slots[dest];
    if (slot->tag != AUL4_CAP_EMPTY)
        return refuse(AUL4_SLOT_OCCUPIED);
    const uint64_t bytes = kind == AUL4_UNTYPED ? size : kind == AUL4_CNODE ? 1024 : 64;
    const uint64_t region = cap->obj, id = k->next_obj;
    uint64_t mark, limit;
    if (!region_cursor(k, region, &mark, &limit) || !bytes || mark > limit ||
        bytes > limit - mark)
        return refuse(AUL4_NO_MEMORY);
    if (id >= k->max_objs || k->next_slot >= k->max_slots)
        return refuse(AUL4_CAPACITY);

    k->alloc[id] = (aul4_region){true, kind == AUL4_UNTYPED, region, mark, bytes};
    if (region == k->root.id)
        k->root.watermark = mark + bytes;
    k->epochs[k->next_slot] = (aurora_epoch_slot){0, 0, 0, 0, true, false};
    k->badges[k->next_slot] = 0;
    *slot = (aul4_cap){kind == AUL4_CNODE ? AUL4_CAP_NODE : AUL4_CAP_OBJECT, kind, UINT16_MAX,
                       id, UINT64_MAX, k->next_slot, 0};
    switch (kind) {
    case AUL4_ENDPOINT:
        k->eps[id].present = true;
        k->eps[id].queue.count = 0;
        break;
    case AUL4_NOTIFICATION:
        k->ntfns[id].present = true;
        k->ntfns[id].has_bound = false;
        k->ntfns[id].badge = 0;
        k->ntfns[id].queue.count = 0;
        break;
    case AUL4_CNODE:
        k->cnodes[id].present = true;
        k->cnodes[id].guard_len = 0;
        k->cnodes[id].bank = region;
        k->cnodes[id].bank_gen = k->banks[region].gen;
        for (size_t i = 0; i < 16; ++i)
            k->cnodes[id].slots[i].tag = AUL4_CAP_EMPTY;
        break;
    case AUL4_UNTYPED:
        k->banks[id] = (aul4_bank){true, true, region, 0, k->banks[region].gen};
        break;
    }
    ++k->next_slot;
    k->next_obj = id + 1;
    return (aul4_result){AUL4_RETYPED, id, 0, {NULL, 0}};
}

/* sysMint: the same object, rights no greater than the source's, under a fresh
 * child of the source's derivation slot. */
aul4_result aul4_sys_mint(aul4_kernel *k, uint64_t thread, aul4_cptr src, uint8_t dest,
                          uint64_t badge, uint16_t rights)
{
    aul4_result r;
    if (!may_run(k, thread, &r))
        return r;
    const aul4_tcb *t = &k->tcbs[thread];
    const aul4_cap *cap = lookup_cap(k, t, src);
    if (!cap || dest >= 16)
        return refuse(AUL4_INVALID_CAP);
    if (!(cap->rights & AUL4_GRANT))
        return refuse(AUL4_DENIED);
    aul4_cap *slot = &k->cnodes[t->cspace_root].slots[dest];
    if (slot->tag != AUL4_CAP_EMPTY)
        return refuse(AUL4_SLOT_OCCUPIED);
    const uint8_t depth = k->epochs[cap->slot].depth;
    if (depth >= 3)
        return refuse(AUL4_DERIVATION_DEPTH);
    if (k->next_slot >= k->max_slots)
        return refuse(AUL4_CAPACITY);
    const uint64_t child = k->next_slot++, inherited = k->badges[cap->slot];
    k->epochs[child] = (aurora_epoch_slot){0, cap->gen, (size_t)cap->slot,
                                           (uint8_t)(depth + 1), true, true};
    k->badges[child] = inherited ? inherited : badge;
    *slot = *cap;
    slot->rights = cap->rights & rights;
    slot->slot = child;
    slot->gen = 0;
    return plain(AUL4_DONE);
}

static bool carved_below(const aul4_kernel *k, uint64_t id, uint64_t region)
{
    while (id != k->root.id && k->alloc[id].present) {
        id = k->alloc[id].parent;
        if (id == region)
            return true;
    }
    return false;
}

static void wake_all(aul4_kernel *k, aul4_fifo *q)
{
    while (q->count)
        k->tcbs[pop(k, q)].wait = AUL4_READY;
}

/* Delete everything carved below a region. A child's identifier is greater
 * than its parent's, so going down never cuts a path still to be followed. */
static void revoke_region(aul4_kernel *k, uint64_t region)
{
    for (uint64_t id = k->next_obj; id-- > 0;) {
        if (!k->alloc[id].present || !carved_below(k, id, region))
            continue;
        if (k->eps[id].present)
            wake_all(k, &k->eps[id].queue);
        if (k->ntfns[id].present)
            wake_all(k, &k->ntfns[id].queue);
        k->eps[id].present = false;
        k->ntfns[id].present = false;
        k->cnodes[id].present = false;
        k->alloc[id].present = false;
    }
    if (region == k->root.id)
        k->root.watermark = k->root.base;
    ++k->banks[region].gen;
}

/* sysRevoke: on an untyped capability, everything carved below that region.
 * On any other, every capability derived from this one and every other holder
 * of its derivation slot; the caller's own slot moves to the next generation. */
aul4_result aul4_sys_revoke(aul4_kernel *k, uint64_t thread, uint8_t slot)
{
    aul4_result r;
    if (!may_run(k, thread, &r))
        return r;
    const aul4_tcb *t = &k->tcbs[thread];
    if (slot >= 16 || t->cspace_root >= k->max_objs || !k->cnodes[t->cspace_root].present)
        return refuse(AUL4_INVALID_CAP);
    aul4_cnode *node = &k->cnodes[t->cspace_root];
    aul4_cap *cap = &node->slots[slot];
    if (!bank_live(k, node->bank, node->bank_gen) || cap->tag != AUL4_CAP_OBJECT ||
        !aurora_epoch_cap_live(k->epochs, k->max_slots, cap->slot, cap->gen))
        return refuse(AUL4_INVALID_CAP);
    if (cap->kind == AUL4_UNTYPED) {
        if (!(cap->rights & AUL4_MANAGE))
            return refuse(AUL4_DENIED);
        revoke_region(k, cap->obj);
    } else {
        /* At the last generation the slot is retired and cap goes dead too. */
        aurora_epoch_arena_revoke_o1(k->epochs, k->max_slots, cap->slot);
        ++cap->gen;
    }
    return plain(AUL4_DONE);
}

aul4_result aul4_vm_exit(aul4_kernel *k, uint64_t thread, aul4_trap trap)
{
    if (thread >= k->max_objs || !k->tcbs[thread].present)
        return refuse(AUL4_NO_THREAD);
    const aul4_tcb *t = &k->tcbs[thread];
    const aul4_vm *vm = &k->vm;
    if (t->wait != AUL4_READY || !vm->hyp || !vm->in_vs || !vm->vs_resident ||
        vm->vs_owner != thread)
        return refuse(AUL4_DENIED);
    const uint64_t words[] = {trap.htval, trap.htinst, trap.vsepc, trap.scause};
    return call(k, thread, true, (aul4_cptr){t->fault_handler, t->fault_len},
                (aul4_msg){words, 4});
}

aul4_result aul4_use_fpu(aul4_kernel *k, uint64_t thread)
{
    if (!k->vm.fpu || thread >= k->max_objs || !k->tcbs[thread].present ||
        k->tcbs[thread].wait != AUL4_READY)
        return refuse(AUL4_DENIED);
    k->vm.fpu_resident = true;
    k->vm.fpu_owner = thread;
    return plain(AUL4_DONE);
}

bool aul4_tick(aul4_kernel *k, uint64_t dt)
{
    if (dt > UINT64_MAX - k->now)
        return false;
    k->now += dt;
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
