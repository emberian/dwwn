/* SPDX-License-Identifier: AGPL-3.0-only */
#ifndef AUL4_OS_FASTPATH_H
#define AUL4_OS_FASTPATH_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

/* Callers own all storage and serialize state transitions. Addresses are bytes.
 * A PhysMem reader returns the raw PTE word (zero for unmapped memory). */
typedef uint64_t (*aul4_phys_read)(void *ctx, uint64_t addr);
enum { AUL4_R = 2, AUL4_W = 4, AUL4_X = 8 };
typedef struct {
    uint64_t page_base;
    uint8_t perms; /* raw intersection, R/W/X in PTE bit positions */
    bool store_ready; /* W and D at both stages, even on a non-store fill */
} aul4_page;

bool aul4_sv39_check_canonical(uint64_t va);
/* VS privilege comes from user/SUM. G accesses use U, and VS PTE fetches
 * require G read permission. Non-stores use the model's R-or-X rule.
 * On success add va & 4095 to page_base for the host byte address.
 * G addresses must fit 41 bits. This data-access model has no instruction
 * fetch operation, so the X bit alone does not authorize execution. */
bool aul4_walk_twostage_adu(uint64_t va, uint64_t vs_root, uint64_t g_root,
                           bool user, bool sum, bool store, aul4_phys_read read,
                           void *ctx, aul4_page *out);

typedef struct { bool present; aul4_page page; } aul4_tlb_slot;
typedef enum { AUL4_MISS, AUL4_CACHED_FAULT, AUL4_HIT } aul4_tlb_result;
/* Distinguish outside the window from a negative translation. The region
 * executor must use the same privilege, SUM and translation context,
 * invalidate on fences or PTE edits, check R for loads and store_ready
 * for stores. A non-store fill can have raw W with D clear. */
aul4_tlb_result aul4_direct_tlb_lookup(const aul4_tlb_slot *slots, size_t count,
                                       uint64_t base_vpn, uint64_t vpn, aul4_page *out);

enum { AUL4_IPC_CHARGE = 96 };
typedef enum { AUL4_IDLE, AUL4_SEND, AUL4_RECV } aul4_queue;
typedef struct {
    aul4_queue queue;
    const uint64_t *waiters;
    size_t count;
    uint64_t badge;
} aul4_endpoint;
/* Borrowed register bank, valid through delivery. Keep the reply slot unique
 * in kernel storage. The caller supplies a fresh id and SchedCtx.remBudget,
 * checks receiver priority and limits the message to available registers
 * without any capability transfer. The charge is the model's accounting. */
typedef struct { const uint64_t *words; size_t count; } aul4_msg;
typedef struct {
    uint64_t id, caller, callee;
    bool linear, consumed;
} aul4_reply_cap;
typedef struct {
    uint64_t target, badge, charged;
    aul4_msg msg;
    aul4_reply_cap reply;
} aul4_delivery;
bool aul4_ipc_fastpath_rendezvous(aul4_endpoint *ep, uint64_t sender, aul4_msg msg,
                                  uint64_t budget, uint64_t reply_id, aul4_delivery *out);
bool aul4_consume_reply(aul4_reply_cap *cap, aul4_msg msg, uint64_t *target, aul4_msg *out);
uint64_t aul4_notify_signal(uint64_t badge, uint64_t incoming);

typedef struct {
    uint64_t gen, parent_gen;
    size_t parent;
    uint8_t depth; /* 0..3 */
    bool present, has_parent;
} aurora_epoch_slot;
bool aurora_epoch_cap_live(const aurora_epoch_slot *slots, size_t count,
                           size_t index, uint64_t minted_gen);
/* Generation increments never wrap. On exhaustion, retire the slot externally
 * before reuse. A rejected mutation leaves the slot unchanged. */
bool aurora_epoch_arena_revoke_o1(aurora_epoch_slot *slots, size_t count, size_t index);

typedef enum { AURORA_IDLE, AURORA_IN_FLIGHT, AURORA_CANCELING } aurora_lease_state;
typedef struct {
    uint64_t gen;
    aurora_lease_state state;
    bool needs_drain_fence;
} aurora_gen_lease;
typedef enum { AURORA_ACQUIRE, AURORA_COMPLETE, AURORA_CANCEL, AURORA_REAP } aurora_lease_op;
bool aurora_gen_lease_validate(const aurora_gen_lease *slot, uint64_t cap_gen);
/* ACQUIRE mints slot->gen. For REAP, supply only a completed hardware drain
 * generation after device-specific barriers. This state machine performs no I/O. */
bool aurora_gen_lease_step(aurora_gen_lease *slot, aurora_lease_op op, uint64_t gen);

typedef struct { uint64_t limb[4]; } aurora_nullifier; /* least significant first */
/* Non-overlapping output, valid for na + nb entries only on success. */
bool aurora_mode_b_merge_nullifiers(const aurora_nullifier *a, size_t na,
                                    const aurora_nullifier *b, size_t nb,
                                    aurora_nullifier *out, size_t capacity);

typedef struct { uint64_t lo, hi; } aurora_u128;
uint64_t aurora_past_8x8_recombine_u64(uint64_t a, uint64_t b);
aurora_u128 aurora_past_8x8_recombine_clmul64(uint64_t a, uint64_t b);

#endif
