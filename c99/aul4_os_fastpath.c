/* SPDX-License-Identifier: AGPL-3.0-only */
#include "aul4_os_fastpath.h"

enum { PTE_V = 1, PTE_U = 16, PTE_A = 64, PTE_D = 128, RWX = 14 };

bool aul4_sv39_check_canonical(uint64_t va)
{
    const uint64_t hi = va >> 38;
    return hi == 0 || hi == 0x3ffffff;
}

static bool permits(uint64_t raw, bool user, bool sum, bool store)
{
    if (user ? !(raw & PTE_U) : (!sum && (raw & PTE_U)))
        return false;
    if (!(raw & PTE_A))
        return false;
    return store ? (raw & AUL4_W) && (raw & PTE_D) : (raw & (AUL4_R | AUL4_X)) != 0;
}

typedef struct {
    aul4_phys_read read;
    void *ctx;
    uint64_t g_root;
} walk_env;

/* Fixed two frames at most. Only VS descents translate PTE addresses via G. */
static bool walk(const walk_env *env, bool vs, uint64_t table, uint64_t vpn,
                 bool user, bool sum, bool store, aul4_page *out)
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
            if (!walk(env, false, env->g_root, addr >> 12, true, false, false, &mapping)
                || !(mapping.perms & AUL4_R))
                return false;
            addr = mapping.page_base + (addr & 4095);
        }
        const uint64_t raw = env->read(env->ctx, addr);
        if (!(raw & PTE_V) || ((raw & AUL4_W) && !(raw & AUL4_R)))
            return false;

        const uint64_t ppn = (raw >> 10) & UINT64_C(0xfffffffffff);
        if (raw & (AUL4_R | AUL4_X)) {
            const uint64_t low = (UINT64_C(1) << shift) - 1;
            if ((ppn & low) || !permits(raw, user, sum, store))
                return false;
            out->page_base = (ppn | (vpn & low)) << 12;
            out->perms = (uint8_t)(raw & RWX);
            out->store_ready = (raw & AUL4_W) && (raw & PTE_D);
            return true;
        }
        table = ppn << 12;
    }
    return false;
}

bool aul4_walk_twostage_adu(uint64_t va, uint64_t vs_root, uint64_t g_root,
                           bool user, bool sum, bool store, aul4_phys_read read,
                           void *ctx, aul4_page *out)
{
    const walk_env env = {read, ctx, g_root};
    aul4_page guest, host;
    if (!aul4_sv39_check_canonical(va) ||
        !walk(&env, true, vs_root, va >> 12, user, sum, store, &guest) ||
        !walk(&env, false, g_root, guest.page_base >> 12, true, false, store, &host))
        return false;
    host.perms &= guest.perms;
    host.store_ready = host.store_ready && guest.store_ready;
    if (!store && !(host.perms & (AUL4_R | AUL4_X)))
        return false;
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

bool aul4_ipc_fastpath_rendezvous(aul4_endpoint *ep, uint64_t sender, aul4_msg msg,
                                  uint64_t budget, uint64_t reply_id, aul4_delivery *out)
{
    if (budget < AUL4_IPC_CHARGE || ep->queue != AUL4_RECV || !ep->count)
        return false;
    const uint64_t receiver = *ep->waiters++;
    if (--ep->count == 0)
        ep->queue = AUL4_IDLE;
    out->target = receiver;
    out->badge = ep->badge;
    out->msg = msg;
    out->charged = AUL4_IPC_CHARGE;
    out->reply = (aul4_reply_cap){reply_id, sender, receiver, true, false};
    return true;
}

bool aul4_consume_reply(aul4_reply_cap *cap, aul4_msg msg, uint64_t *target, aul4_msg *out)
{
    if (!cap->linear || cap->consumed)
        return false;
    cap->linear = false;
    cap->consumed = true;
    *target = cap->caller;
    *out = msg;
    return true;
}

uint64_t aul4_notify_signal(uint64_t badge, uint64_t incoming)
{
    return badge | incoming;
}

bool aurora_epoch_cap_live(const aurora_epoch_slot *slots, size_t count,
                           size_t index, uint64_t minted_gen)
{
    unsigned child_depth = 4;
    for (unsigned fuel = 4; fuel; --fuel) {
        if (index >= count)
            return false;
        const aurora_epoch_slot *slot = &slots[index];
        if (!slot->present || slot->depth >= child_depth || slot->gen != minted_gen)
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
    if (index >= count || !slots[index].present || slots[index].gen == UINT64_MAX)
        return false;
    ++slots[index].gen;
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
        if (op == AURORA_CANCEL && slot->needs_drain_fence) {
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
