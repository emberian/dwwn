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

/* A capability pointer: nibbles resolved from the calling thread's own root
 * capability node. A value of 16 or more never resolves. */
typedef struct { const uint8_t *nib; size_t count; } aul4_cptr;
/* Representation bound on one message. The Lean kernel has none. */
enum { AUL4_MAX_REGS = 8, AUL4_MAX_GUARD = 8, AUL4_IPC_BASE = 80, AUL4_PER_REG = 8 };
typedef struct { const uint64_t *words; size_t count; } aul4_msg;
typedef struct { uint64_t w[AUL4_MAX_REGS]; size_t count; } aul4_buffer;

typedef enum { AUL4_ENDPOINT = 1, AUL4_NOTIFICATION, AUL4_CNODE, AUL4_UNTYPED } aul4_kind;
enum { AUL4_SEND = 1, AUL4_RECV = 2, AUL4_GRANT = 4, AUL4_MANAGE = 8 };
/* One slot of a capability node. NODE descends into another node. slot and gen
 * name the derivation slot and the generation the capability was minted at. */
typedef enum { AUL4_CAP_EMPTY, AUL4_CAP_OBJECT, AUL4_CAP_NODE } aul4_cap_tag;
typedef struct {
    aul4_cap_tag tag;
    aul4_kind kind;
    uint16_t rights;
    uint64_t obj, max_wcet, slot, gen;
} aul4_cap;
typedef struct {
    bool present;
    uint8_t guard[AUL4_MAX_GUARD];
    size_t guard_len;
    uint64_t bank, bank_gen;
    aul4_cap slots[16];
} aul4_cnode;

typedef enum {
    AUL4_READY, AUL4_WAIT_RECV, AUL4_WAIT_SEND, AUL4_WAIT_NTFN, AUL4_WAIT_REPLY
} aul4_wait;
/* Each thread waits in at most one queue. The out_badge word is the
 * message badge in WAIT_SEND and the previous receiver id in WAIT_RECV.
 * Only non-head receivers have a predecessor. Initialize this word to
 * zero when supplying a receive queue with just the forward links. */
typedef struct {
    bool present, passive, has_sc, has_ntfn;
    uint64_t cspace_root, cur_sc, bound_ntfn;
    aul4_wait wait;
    uint64_t wait_on, next;
    uint8_t fault_handler[AUL4_MAX_GUARD];
    size_t fault_len;
    aul4_buffer regs, outbox;
    uint64_t badge, out_badge;
} aul4_tcb;
typedef struct { uint64_t head, tail; size_t count; } aul4_fifo;
typedef struct { bool present, senders; aul4_fifo queue; } aul4_endpoint;
/* At most one of queue and badge is nonzero. */
typedef struct {
    bool present, has_bound;
    uint64_t bound, badge;
    aul4_fifo queue;
} aul4_notification;

typedef struct { uint64_t amount, eligible_at; } aul4_refill;
/* The calls made on a context and not yet answered form a stack of reply
 * slots, linked through parent. */
typedef struct {
    bool present, donated;
    uint64_t owner, budget, period, top_reply;
    aul4_refill *refills;
    size_t count, max_refills;
} aul4_sched_ctx;
typedef struct {
    bool live, has_parent;
    uint64_t caller, callee, parent;
} aul4_reply_slot;

/* One allocation below the boot untyped region, indexed by object id. */
typedef struct {
    bool present, is_untyped;
    uint64_t parent, base, size;
} aul4_region;
/* One storage bank per untyped region, and bank 0 for the boot nodes. */
typedef struct {
    bool present, has_parent;
    uint64_t parent, gen, parent_gen;
} aul4_bank;
typedef struct { uint64_t id, base, limit, watermark; } aul4_boot_region;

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


/* Guest world switch. The register banks themselves stay in the trap stub. */
typedef struct {
    bool hyp, fpu, in_vs, parked, vs_resident, fpu_resident;
    uint64_t guest, vs_owner, fpu_owner;
    uint64_t satp, hgatp, vmm_satp, parked_satp, parked_hgatp;
} aul4_vm;
typedef struct { uint64_t htval, htinst, vsepc, scause; } aul4_trap;

/* The state of Aul4.KernelState. The caller owns the tables, provisions threads
 * and scheduling contexts at boot, and serializes entry. Objects are indexed
 * by identifier below max_objs, derivation slots below max_slots, replies
 * below max_replies. Running out of any table is an error, never a reuse. */
typedef struct {
    aul4_tcb *tcbs;
    aul4_endpoint *eps;
    aul4_notification *ntfns;
    aul4_sched_ctx *scheds;
    aul4_cnode *cnodes;
    aul4_region *alloc;
    aul4_bank *banks;
    size_t max_objs;
    aul4_boot_region root;
    aurora_epoch_slot *epochs;
    uint64_t *badges; /* Badge of each derivation slot, fixed when it is minted. */
    size_t max_slots;
    aul4_reply_slot *replies;
    size_t max_replies;
    uint64_t next_obj, next_slot, next_reply, now;
    aul4_vm vm;
} aul4_kernel;

typedef enum {
    AUL4_DONE, AUL4_BLOCKED, AUL4_DELIVERED, AUL4_RECEIVED, AUL4_REPLIED, AUL4_RETYPED,
    AUL4_ERROR
} aul4_status;
typedef enum {
    AUL4_NO_THREAD, AUL4_NOT_RUNNABLE, AUL4_INVALID_CAP, AUL4_DENIED, AUL4_NO_SCHED_CTX,
    AUL4_NO_RENDEZVOUS, AUL4_NO_CALLER, AUL4_SLOT_OCCUPIED, AUL4_NO_MEMORY,
    AUL4_DERIVATION_DEPTH, AUL4_BUSY,
    AUL4_CAPACITY /* A bound of this representation, with no Lean counterpart. */
} aul4_error;
/* subject is the thread delivered or replied to, the object created, or the
 * aul4_error. msg points into the receiving thread's registers. */
typedef struct {
    aul4_status status;
    uint64_t subject, badge;
    aul4_msg msg;
} aul4_result;

/* Every entry names the calling thread, taken from the hart, and what it wants
 * by capability pointer. No entry takes a capability, an object identifier, a
 * reply identifier or a clock value, and the badge a receiver sees is the one
 * recorded for the slot the pointer resolved to. An error changes nothing. */
aul4_result aul4_sys_send(aul4_kernel *k, uint64_t thread, aul4_cptr cptr, aul4_msg msg);
aul4_result aul4_sys_recv(aul4_kernel *k, uint64_t thread, aul4_cptr cptr);
aul4_result aul4_sys_call(aul4_kernel *k, uint64_t thread, aul4_cptr cptr, aul4_msg msg);
aul4_result aul4_sys_reply(aul4_kernel *k, uint64_t thread, aul4_msg msg);
/* Returns the result of the receive. The reply shows in the caller's state. */
aul4_result aul4_sys_reply_recv(aul4_kernel *k, uint64_t thread, aul4_cptr cptr, aul4_msg msg);
aul4_result aul4_sys_signal(aul4_kernel *k, uint64_t thread, aul4_cptr cptr);
aul4_result aul4_sys_wait(aul4_kernel *k, uint64_t thread, aul4_cptr cptr);
aul4_result aul4_sys_retype(aul4_kernel *k, uint64_t thread, aul4_cptr untyped, aul4_kind kind,
                            uint64_t size, uint8_t dest);
/* badge is the minter's choice for a derived capability it may grant, and is
 * ignored when the source already carries one. */
aul4_result aul4_sys_mint(aul4_kernel *k, uint64_t thread, aul4_cptr src, uint8_t dest,
                          uint64_t badge, uint16_t rights);
aul4_result aul4_sys_revoke(aul4_kernel *k, uint64_t thread, uint8_t slot);
/* A trap of the resident guest calls the endpoint its fault handler resolves to. */
aul4_result aul4_vm_exit(aul4_kernel *k, uint64_t thread, aul4_trap trap);
aul4_result aul4_use_fpu(aul4_kernel *k, uint64_t thread);
bool aul4_tick(aul4_kernel *k, uint64_t dt);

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

typedef struct { uint64_t limb[4]; } aurora_nullifier; /* least significant first */
/* Non-overlapping output, valid for na + nb entries only on success. */
bool aurora_mode_b_merge_nullifiers(const aurora_nullifier *a, size_t na,
                                    const aurora_nullifier *b, size_t nb,
                                    aurora_nullifier *out, size_t capacity);

typedef struct { uint64_t lo, hi; } aurora_u128;
uint64_t aurora_past_8x8_recombine_u64(uint64_t a, uint64_t b);
aurora_u128 aurora_past_8x8_recombine_clmul64(uint64_t a, uint64_t b);

#endif
