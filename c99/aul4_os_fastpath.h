/* SPDX-License-Identifier: AGPL-3.0-only */
#ifndef AUL4_OS_FASTPATH_H
#define AUL4_OS_FASTPATH_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

/* Callers own all storage and serialize state transitions. Addresses are bytes.
 * A PhysMem reader returns the raw PTE word (zero for unmapped memory). */
typedef uint64_t (*aul4_phys_read)(void *ctx, uint64_t addr);
typedef enum { AUL4_R = 2, AUL4_W = 4, AUL4_X = 8 } aul4_access;
typedef struct {
    uint64_t page_base;
    uint8_t perms; /* Effective R/W/X, including privilege, MXR, A and D. */
} aul4_page;

bool aul4_sv39_check_canonical(uint64_t va);
/* G accesses use U. VS PTE reads use the G load policy. On success add
 * va & 4095 to page_base for the host byte address. G addresses fit 41 bits.
 * VS/G roots must be 4/16 KiB aligned. Svnapot and Svpbmt are disabled. */
bool aul4_walk_twostage_adu(uint64_t va, uint64_t vs_root, uint64_t g_root,
                           bool user, bool sum, aul4_access access, bool mxr, bool g_mxr,
                           aul4_phys_read read, void *ctx, aul4_page *out);

typedef struct { bool present; aul4_page page; } aul4_tlb_slot;
typedef enum { AUL4_MISS, AUL4_CACHED_FAULT, AUL4_HIT } aul4_tlb_result;
/* A miss differs from a cached fault. Reuse only under identical translation
 * and privilege settings. Invalidate on fences or PTE edits. On every hit,
 * test the requested bit in perms. A load fill on a clean page lacks W.
 * Negative entries are specific to the access type. Rewalk on changes. */
aul4_tlb_result aul4_direct_tlb_lookup(const aul4_tlb_slot *slots, size_t count,
                                       uint64_t base_vpn, uint64_t vpn, aul4_page *out);

enum { AUL4_MAX_REGS = 4, AUL4_IPC_BASE = 80, AUL4_PER_REG = 8 };
typedef enum { AUL4_IDLE, AUL4_SEND, AUL4_RECV } aul4_queue;
typedef struct { uint64_t priority; bool passive; } aul4_tcb;
typedef bool (*aul4_tcb_lookup)(void *ctx, uint64_t tid, aul4_tcb *tcb);
typedef struct {
    uint64_t id;
    aul4_queue queue;
    uint64_t *waiters; /* TIDs only. Resolve priority at the rendezvous. */
    size_t count;
} aul4_endpoint;
typedef struct { uint64_t id, badge; bool can_write; } aul4_endpoint_cap;
typedef struct { const uint64_t *words; size_t count; } aul4_msg;
typedef struct {
    uint64_t id, caller, callee;
    bool linear, consumed;
} aul4_reply_cap;
typedef struct {
    bool occupied;
    aul4_reply_cap cap;
    bool has_parent;
    size_t parent;
} aul4_reply_slot;

typedef struct { uint64_t amount, eligible_at; } aul4_refill;
typedef struct {
    uint64_t owner, budget, period;
    aul4_refill *refills;
    size_t count, max_refills;
    /* Nested donations form a stack of live reply slots. */
    bool donated;
    size_t top_reply;
} aul4_sched_ctx;
typedef struct {
    aul4_reply_slot *replies; /* Kernel-owned, indexed by reply id. Never reuse spent ids. */
    size_t count;
    uint64_t ready_priority;
    aul4_tcb_lookup lookup;
    void *ctx;
    aul4_sched_ctx sc;
} aul4_ipc_kernel;
typedef struct {
    uint64_t target, badge, charged;
    uint64_t regs[AUL4_MAX_REGS];
    size_t count;
    aul4_reply_cap reply;
} aul4_delivery;
/* Register-only call to a passive server. Drain eligible refills and donate
 * the caller's SC until reply. Rejection leaves kernel and endpoint intact. */
bool aul4_ipc_fastpath_rendezvous(aul4_ipc_kernel *st, aul4_endpoint *ep,
                                  aul4_endpoint_cap cap, uint64_t sender, aul4_msg msg,
                                  uint64_t now, uint64_t reply_id, aul4_delivery *out);
/* The caller retains the reply payload through delivery. */
bool aul4_consume_reply(aul4_ipc_kernel *st, aul4_reply_cap cap, aul4_msg msg,
                        uint64_t *target, aul4_msg *out);

typedef enum { AUL4_N_IDLE, AUL4_N_WAITING, AUL4_N_ACTIVE } aul4_notification_state;
typedef struct {
    aul4_notification_state state;
    uint64_t badge; /* Nonzero exactly in Active. */
    uint64_t *waiters; /* Caller-owned ring, nonempty exactly in Waiting. */
    size_t capacity, head, count;
    bool has_bound, bound_blocked; /* Snapshot endpoint receive status at signal entry. */
    uint64_t bound_tid;
} aul4_notification;
typedef struct { uint64_t tid, badge; } aul4_wakeup;
typedef enum { AUL4_REJECTED, AUL4_PENDING, AUL4_DELIVERED } aul4_notify_result;
/* Only DELIVERED writes event. PENDING means a signal was handled without
 * wakeup or a wait was enqueued. Invalid encodings and enqueue on a full
 * ring are rejected without mutation. A bound wake clears bound_blocked. */
aul4_notify_result aul4_notify_signal(aul4_notification *nt, uint64_t incoming,
                                       aul4_wakeup *event);
aul4_notify_result aul4_notify_wait(aul4_notification *nt, uint64_t caller,
                                     aul4_wakeup *event);

/* Shared state for the IPC and notification actions of stepAul4Kernel.
 * Endpoint entries and notification ring occupy disjoint mutable storage.
 * Only an admitted call advances now. A bound wake cancels its receive. */
typedef struct {
    aul4_ipc_kernel ipc;
    aul4_endpoint endpoint;
    aul4_notification ntfn;
    uint64_t now;
} aul4_kernel;

bool aul4_kernel_call(aul4_kernel *k, aul4_endpoint_cap cap, uint64_t caller, aul4_msg msg,
                      uint64_t now, uint64_t id, aul4_delivery *out);
bool aul4_kernel_reply(aul4_kernel *k, uint64_t server, aul4_reply_cap cap,
                       aul4_msg msg, uint64_t *target, aul4_msg *out);
aul4_notify_result aul4_kernel_signal(aul4_kernel *k, uint64_t badge, aul4_wakeup *event);
aul4_notify_result aul4_kernel_wait(aul4_kernel *k, uint64_t caller, aul4_wakeup *event);

typedef struct {
    uint64_t gen, parent_gen;
    size_t parent;
    uint8_t depth; /* 0..3 */
    bool present, has_parent;
} aurora_epoch_slot;
bool aurora_epoch_cap_live(const aurora_epoch_slot *slots, size_t count,
                           size_t index, uint64_t minted_gen);
/* UINT64_MAX permanently retires a slot, including on the last increment.
 * A slot imported at that generation is already dead and cannot be revoked. */
bool aurora_epoch_arena_revoke_o1(aurora_epoch_slot *slots, size_t count, size_t index);

typedef enum { AURORA_IDLE, AURORA_IN_FLIGHT, AURORA_CANCELING } aurora_lease_state;
typedef struct {
    uint64_t gen;
    aurora_lease_state state;
    bool needs_drain_fence;
} aurora_gen_lease;
typedef enum { AURORA_ACQUIRE, AURORA_COMPLETE, AURORA_CANCEL, AURORA_REAP } aurora_lease_op;
bool aurora_gen_lease_validate(const aurora_gen_lease *slot, uint64_t cap_gen);
/* ACQUIRE mints slot->gen. COMPLETE and CANCEL both defer DMA release.
 * For REAP, supply only a completed hardware drain
 * generation after device-specific barriers. This state machine performs no I/O. */
bool aurora_gen_lease_step(aurora_gen_lease *slot, aurora_lease_op op, uint64_t gen);

/* Boot/trap model. The caller serializes all transitions. Generation numbers
 * never wrap. One global fence covers every ASID and VMID. A descheduled
 * hart cannot execute until reentry has invalidated any stale translations.
 * Each hart owns disjoint TLB storage. Only the live prefix is searchable. */
typedef struct {
    uint64_t seen;
    bool active;
    aul4_tlb_slot *tlb;
    size_t live;
} aul4_hart;
typedef struct {
    aul4_hart *harts;
    size_t count;
    uint64_t generation;
    bool pending;
} aul4_shootdown;
bool aul4_publish_invalidation(aul4_shootdown *s);
bool aul4_ack_ipi(aul4_shootdown *s, size_t hart, uint64_t generation);
bool aul4_reenter(aul4_shootdown *s, size_t hart);
aul4_tlb_result aul4_hart_lookup(const aul4_shootdown *s, size_t hart,
                                  uint64_t base_vpn, uint64_t vpn, aul4_page *out);

/* Stream and lease tables are kernel-owned. A DMA descriptor supplies only
 * an IOVA, direction and payload. The device identity comes from the bus.
 * hue returns false for protected frames, including all page tables. */
typedef struct {
    bool mapped;
    uint64_t root, hue;
    aurora_gen_lease lease;
} aul4_stream;
typedef struct {
    aul4_stream *streams;
    size_t count;
    bool (*hue)(void *ctx, uint64_t pfn, uint64_t *value);
    aul4_phys_read read;
    void (*write)(void *ctx, uint64_t addr, uint64_t value);
    void *ctx;
} aul4_iommu;
typedef struct {
    uint64_t iova, word;
    aul4_access access;
} aul4_dma_op;
/* Return the number of successful operations before the first fault. */
size_t aul4_dma_burst(const aul4_iommu *io, size_t stream, uint64_t gen,
                      aul4_dma_op *ops, size_t n);
/* Success consumes the publication and withdraws all stream mappings. */
bool aul4_recycle_frame(aul4_shootdown *s, aul4_iommu *io);

typedef struct {
    uint64_t htval, htinst, vsepc, scause;
    uint64_t a7, a6;
    uint32_t instruction; /* Original instruction, distinct from htinst. */
} aul4_trap;
typedef struct {
    bool hyp, mcs, in_vs, vs_resident;
    uint64_t guest, vs_owner, fpu_owner;
    uint64_t hgatp, satp, vmm_satp, vmm, virtio_page;
    aul4_endpoint_cap cap;
} aul4_vm;
/* On success out->charged is the MCS debit. The cycle model additionally
 * accounts for two root writes and four trap-register reads. */
enum { AUL4_EXIT_CYCLES = AUL4_IPC_BASE + 4 * AUL4_PER_REG + 2 * 32 + 4 * 4 };
bool aul4_vm_exit(aul4_kernel *k, aul4_vm *vm, aul4_trap trap,
                  uint64_t now, uint64_t id, aul4_delivery *out);

typedef struct { uint64_t limb[4]; } aurora_nullifier; /* least significant first */
/* Non-overlapping output, valid for na + nb entries only on success. */
bool aurora_mode_b_merge_nullifiers(const aurora_nullifier *a, size_t na,
                                    const aurora_nullifier *b, size_t nb,
                                    aurora_nullifier *out, size_t capacity);

typedef struct { uint64_t lo, hi; } aurora_u128;
uint64_t aurora_past_8x8_recombine_u64(uint64_t a, uint64_t b);
aurora_u128 aurora_past_8x8_recombine_clmul64(uint64_t a, uint64_t b);

#endif
