module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Prelude.Basic
public import Aurora.Core.ModesAndGrades
public import Aurora.Core.BunchedUmem
public import Aurora.Core.Syntax
public import Aurora.Core.JudgeSpec

/-!
# `Aurora.OS.Kernel` — The Five-Primitive Semantic OS, `CapNode16` Merkle, `EpochArena`, `GenLeaseSlot`, & Pareto `RatchetGate`

Mechanizes the five orthogonal runtime, capability, real-time, continuation, and upgrade primitives
of the Aurora Semantic OS with **zero** host closures in capabilities or parked continuations and
**zero** parallel IR twins:

1. **16-Ary Fixed-Guard `CapNode16`, Full-Width `Digest384` (`48 B`), 5 `DataLeafKind`s, Closure-Free
   `MembranePolicy`, Suffix-Forwarding `resolveCap`, & Header-Framed `192 B` 4-Level Binary Merkle**:
   - Full-width 384-bit `Digest384` (`6 × UInt64 = 48 B`) alongside `Hash256` (`4 × UInt64`);
   - Declarative first-order `MembranePolicy` with transitive intersection/min `compose`
     (`MembranePolicy.compose_attenuates`);
   - Five `DataLeafKind` leaves (`.rwTwistPage`, `.roShoutPage`, `.confluentJoin`, `.anchoredCells`,
     `.fheRegion`) with zero-authority proof (`resolveCap_dataLeaf_cannot_invoke`);
   - Suffix-forwarding `resolveCap` and `admitCapCall` supporting `.cellEndpoint`, `.remoteMount`,
     and Yoneda `.soonMount` promise pipelining (`soonMount_pipelining_preserves_membrane_and_order`);
   - Header-framed `192 B` (`4 × 48 B`) 4-level binary Merkle spine binding `(guardPrefix, bankId)`
     via `slot.val.testBit 0..3` (`capNode16MerkleProof_verifies`, `verifyCapNodeMerkle4_binding`,
     `capNode16_header_spoof_rejected`).

2. **Hierarchical `SpaceBankTable` CDT & Upward-Only `EpochArena` ($D \le 4$)**:
   - Multi-level `SpaceBankTable` (`parentBank`, `alive`, quotas, bounded depth) where $O(1)$
     `revokeBank` transitively severs every descendant `MountStub` subtree
     (`revokeBank_severs_descendant_subtree`), while content-pinned `.roShoutPage` `Sensory` mounts
     survive revoking their producer bank (`roSensory_survives_producer_bank_revocation`,
     `roSensory_immune`);
   - Upward-only `EpochArena` (`depth : Fin 4`, `parent.depth < child.depth`) proving local
     2-bit cycle-freedom (`epochArena_acyclic`) and $O(1)$ generation-bump revocation
     (`epochArena_revoke_o1_sound`).

3. **Sporadic `seL4-RT` `(budgetB, periodT, maxRefills)` `SchedCtx` + Upstream Band Boost**:
   - Load-bearing sliding-window refill queue (`Replenishment`), coalescing/capping
     `replenishSporadic`, time-indexed `consumeWcet` (`consumeWcet_total_Replenished_le_budgetB`),
     and monotone priority inheritance (`boostBand_monotone`).

4. **Unified `GenLeaseSlot(needsDrainFence : Bool)` & Honest `DelimitedResumption` / `SoonSlot`**:
   - Unifies `DragonsNet` 3-state DMA `LeaseLifecycle` (`cancel_never_releases`,
     `reap_requires_matching_gen`) with `SoonSlot` drain fencing (`soonSlot_abort_dma_enters_cancelingDrain`);
   - Enforces `ownerBank` liveness, WCET budget sufficiency, `st.meter := r.continuationBudget`,
     multi-shot `.omega` replay (`resumeSoonSlot_omega_multishot`), 1-shot `.linExact` consumption
     (`soonSlot_stale_gen_rejected`), and coherent WCET-checked syntactic migration
     (`migrateResumption_preserves_grade_and_gen`, `migrateResumption_eval_sound`).

5. **Signed Multi-Asset `DeltaVec` + `BeltHeader`, Collision-Free AST Digests, & Pareto `RatchetGate`**:
   - Conservation-checked `DeltaVec` (`deltaVec_add_conserves_zeroSum`) bound into `BeltHeader`
     (`detectEquivocation_never_slashes_honest`);
   - Complete structural 256-bit AST digests (`exprStructuralDigest`, `termStructuralDigest`)
     distinguishing de Bruijn indices, operators, ring constants, all bitvector limbs, `CapVal`
     fields, and `RegWriteBatch` entries (`termStructuralDigest_distinguishes_ops`);
   - Observable-projection `ParetoRatchetCert` + `FloorLiveCert` + multi-step `RatchetChain`
     (`ratchet_chain_preserves_floor_and_drops_cost`, `empty_bundle_spoof_refused`,
     `paretoRatchetCert_nontrivial_witness`) and fully parameterized `ratchetCostJudgeSpec`
     (`ratchetCostJudge_rejects_forged_digest`).
-/

public section

namespace Aurora.OS

open Aurora.Core
open Aurora.Core.Umem
open Aurora.Core.Syntax
open Aurora.Core.Judge

/-! ## 1. Full-Width `Digest384` (`48 B`), Closure-Free `MembranePolicy`, & 5 `DataLeafKind`s -/

/-- Full-width 256-bit cryptographic digest unified with `Aurora.Prelude.Hash256` (`4 × UInt64`). -/
abbrev Digest256 := Hash256

/- Full-width 384-bit cryptographic digest (`6 × UInt64 = 48 B`, QROM collision-resistant carrier)
and collision-resistance predicates re-exported from `Aurora.Prelude.Basic` (`0` duplicate struct twins). -/
export Aurora.Prelude
  (Digest384 digest384Eq digest384Eq_eq_true_iff defaultCompress384
   Digest384Collision digest384Collision_closed_witness
   MerkleStep384 computeMerkleRoot384 verifyMerklePath384 verifyMerklePath384_binding)

/-- Declarative, first-order, closure-free membrane attenuation policy attached to capability
edges, mounts, endpoints, and promises. -/
structure MembranePolicy where
  allowedTagMask  : BitVec 64
  attenuateRights : BitVec 16
  maxCallWcet     : Nat
  readOnlySensory : Bool
  deriving DecidableEq, Repr, Inhabited

namespace MembranePolicy

/-- Top/permissive membrane carrying all tag bits, all rights, explicit WCET ceiling, and write allowance. -/
@[expose] def permissive (wcetCap : Nat) : MembranePolicy :=
  { allowedTagMask  := BitVec.allOnes 64
    attenuateRights := BitVec.allOnes 16
    maxCallWcet     := wcetCap
    readOnlySensory := false }

/-- Total first-order membrane authorization check on `(tagIdx, reqRights, callWcet, isWrite)`. -/
@[expose] def allows (p : MembranePolicy) (tagIdx : Fin 64)
    (reqRights : BitVec 16) (callWcet : Nat) (isWrite : Bool) : Bool :=
  p.allowedTagMask.getLsbD tagIdx.val &&
  ((p.attenuateRights &&& reqRights) == reqRights) &&
  decide (callWcet ≤ p.maxCallWcet) &&
  !(p.readOnlySensory && isWrite)

/-- Transitive membrane composition across capability hops: intersects tag masks and rights bits,
takes minimum WCET budget ceiling, and monotonically latches `readOnlySensory`. -/
@[expose] def compose (outer inner : MembranePolicy) : MembranePolicy :=
  { allowedTagMask  := outer.allowedTagMask &&& inner.allowedTagMask
    attenuateRights := outer.attenuateRights &&& inner.attenuateRights
    maxCallWcet     := Nat.min outer.maxCallWcet inner.maxCallWcet
    readOnlySensory := outer.readOnlySensory || inner.readOnlySensory }

private theorem bv16_and_sub_left (a b r : BitVec 16)
    (h : ((a &&& b) &&& r) = r) : (a &&& r) = r ∧ (b &&& r) = r := by
  constructor
  · apply BitVec.eq_of_getLsbD_eq
    intro i _
    have hBit := congrArg (fun x => x.getLsbD i) h
    rw [BitVec.getLsbD_and, BitVec.getLsbD_and] at hBit
    rw [BitVec.getLsbD_and]
    cases ha : a.getLsbD i <;> cases hb : b.getLsbD i <;> cases hr : r.getLsbD i <;> simp_all
  · apply BitVec.eq_of_getLsbD_eq
    intro i _
    have hBit := congrArg (fun x => x.getLsbD i) h
    rw [BitVec.getLsbD_and, BitVec.getLsbD_and] at hBit
    rw [BitVec.getLsbD_and]
    cases ha : a.getLsbD i <;> cases hb : b.getLsbD i <;> cases hr : r.getLsbD i <;> simp_all

/-- **Transitive Membrane Attenuation (`MembranePolicy.compose_attenuates`):**
Any call admitted by `compose outer inner` is simultaneously admitted by BOTH `outer` and `inner`;
no downstream hop can ever amplify authority beyond an enclosing membrane. -/
theorem compose_attenuates (outer inner : MembranePolicy)
    (tagIdx : Fin 64) (reqRights : BitVec 16) (callWcet : Nat) (isWrite : Bool)
    (hAllow : (compose outer inner).allows tagIdx reqRights callWcet isWrite = true) :
    outer.allows tagIdx reqRights callWcet isWrite = true ∧
    inner.allows tagIdx reqRights callWcet isWrite = true := by
  unfold allows at hAllow ⊢
  unfold compose at hAllow
  simp only [Bool.and_eq_true, Bool.not_eq_true',
    BitVec.getLsbD_and, beq_iff_eq, decide_eq_true_eq] at hAllow ⊢
  obtain ⟨⟨⟨⟨hTagO, hTagI⟩, hRights⟩, hWcet⟩, hRo⟩ := hAllow
  obtain ⟨hRightsO, hRightsI⟩ := bv16_and_sub_left outer.attenuateRights inner.attenuateRights reqRights hRights
  have hWcetO : callWcet ≤ outer.maxCallWcet := Nat.le_trans hWcet (Nat.min_le_left _ _)
  have hWcetI : callWcet ≤ inner.maxCallWcet := Nat.le_trans hWcet (Nat.min_le_right _ _)
  have hRoO : (outer.readOnlySensory && isWrite) = false := by
    cases hIsW : isWrite <;> cases hO : outer.readOnlySensory <;> simp_all
  have hRoI : (inner.readOnlySensory && isWrite) = false := by
    cases hIsW : isWrite <;> cases hI : inner.readOnlySensory <;> simp_all
  exact ⟨⟨⟨⟨hTagO, hRightsO⟩, hWcetO⟩, hRoO⟩, ⟨⟨⟨hTagI, hRightsI⟩, hWcetI⟩, hRoI⟩⟩

theorem compose_assoc (a b c : MembranePolicy) :
    compose (compose a b) c = compose a (compose b c) := by
  cases a; cases b; cases c
  simp only [compose, BitVec.and_assoc, Nat.min_assoc, Bool.or_assoc]

end MembranePolicy

/-- Five passive memory/data leaf kinds occupying `CapTarget.dataLeaf`:
- `.rwTwistPage`: mutable Twist-RAM page committed by 384-bit root;
- `.roShoutPage`: persistent `!` Sensory page pinned directly to its Stage-0 pre-butterfly `H(sub)` root;
- `.confluentJoin`: monotone lattice register cell;
- `.anchoredCells`: content-anchored trace cells committed by 384-bit digest;
- `.fheRegion`: encrypted RNS ciphertext region committed by 384-bit digest. -/
inductive DataLeafKind where
  | rwTwistPage   (pageRoot : Digest384)
  | roShoutPage   (codewordSubroot : Digest384)
  | confluentJoin (latticeVal : UInt64)
  | anchoredCells (cellDigest : Digest384)
  | fheRegion     (rnsDigest : Digest384)
  deriving DecidableEq, Repr, Inhabited

/-- Target descriptor occupying one slot of a 16-ary `CapNode16` (zero host closures). -/
inductive CapTarget where
  | empty
  | dataLeaf     (leaf : DataLeafKind)
  | subNode      (nodeId : Nat)
  | cellEndpoint (interfaceVk : Hash256) (endpointId : Nat) (wcet : Nat) (membrane : MembranePolicy)
  | remoteMount  (portalId : Nat) (remotePrefix : List Nib) (membrane : MembranePolicy)
  | soonMount    (slotIdx : Nat) (expectedGen : Nat) (interfaceVk : Hash256) (membrane : MembranePolicy)
  | mountStub    (childBank : Nat) (subrootIdx : Nat) (membrane : MembranePolicy)
  deriving DecidableEq, Repr, Inhabited

/-- 16-ary fixed-guard capability node bound to an owning `SpaceBank`. -/
structure CapNode16 where
  guardPrefix : List Nib
  bankId      : Nat
  slots       : Fin 16 → CapTarget

/-- Outcome of bounded suffix-forwarding capability lookup (`resolveCap`). -/
inductive CapResolveResult where
  | endpoint      (interfaceVk : Hash256) (endpointId : Nat) (wcet : Nat)
                  (remainingSuffix : List Nib) (membrane : MembranePolicy)
  | remote        (portalId : Nat) (fullRemotePath : List Nib) (membrane : MembranePolicy)
  | soonPipelined (slotIdx : Nat) (expectedGen : Nat) (interfaceVk : Hash256)
                  (remainingSuffix : List Nib) (membrane : MembranePolicy)
  | passiveData   (leaf : DataLeafKind) (remainingSuffix : List Nib) (membrane : MembranePolicy)
  | revokedBank   (bankId : Nat)
  | guardMismatch
  | notFound
  | hopLimitExceeded
  deriving DecidableEq, Repr, Inhabited

/-! ## 2. Hierarchical `SpaceBankTable` CDT & Upward-Only `EpochArena` ($D \le 4$) -/

/-- One bank node in the hierarchical `SpaceBankTable` capability derivation tree. -/
structure SpaceBankEntry where
  parentBank    : Option Nat
  alive         : Bool
  quotaBytesRem : Nat
  quotaNodesRem : Nat
  depth         : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Hierarchical `SpaceBankTable` enforcing bounded-depth ancestor liveness checks. -/
structure SpaceBankTable where
  maxDepth : Nat
  entries  : Nat → Option SpaceBankEntry

/-- Walk the ancestor chain of `bankId` up to `fuel` steps, returning `true` iff every bank
along the chain up to the root exists and has `alive = true`. -/
@[expose] def isBankLiveAux (entries : Nat → Option SpaceBankEntry) : Nat → Nat → Bool
  | 0, _ => false
  | fuel + 1, bankId =>
    match entries bankId with
    | none => false
    | some e =>
      if !e.alive then
        false
      else
        match e.parentBank with
        | none => true
        | some parentId => isBankLiveAux entries fuel parentId

/-- Full ancestor-chain liveness check for `bankId` in `tbl`. -/
@[expose] def isBankLive (tbl : SpaceBankTable) (bankId : Nat) : Bool :=
  isBankLiveAux tbl.entries (tbl.maxDepth + 1) bankId

/-- $O(1)$ `SpaceBank` revocation flipping a single bank entry's `alive` bit to `false`
without mutating any host `CapNode16` or scanning descendants. -/
@[expose] def revokeBank (tbl : SpaceBankTable) (targetBank : Nat) : SpaceBankTable :=
  { tbl with
    entries := fun b =>
      if b == targetBank then
        match tbl.entries b with
        | none => none
        | some e => some { e with alive := false }
      else
        tbl.entries b }

/-- Ancestor relation `IsBankAncestor entries anc desc`: `anc` lies on the parent chain of `desc`. -/
inductive IsBankAncestor (entries : Nat → Option SpaceBankEntry) : Nat → Nat → Prop where
  | self (b : Nat) : IsBankAncestor entries b b
  | step (anc mid desc : Nat) (e : SpaceBankEntry)
      (hEntry : entries desc = some e)
      (hParent : e.parentBank = some mid)
      (hAnc : IsBankAncestor entries anc mid) :
      IsBankAncestor entries anc desc

/-- Closed non-vacuous witness establishing `IsBankAncestor` for a 2-level parent-child bank pair. -/
theorem isBankAncestor_closed_witness :
    let rootE : SpaceBankEntry := ⟨none, true, 4096, 64, 0⟩
    let childE : SpaceBankEntry := ⟨some 0, true, 1024, 16, 1⟩
    let entries : Nat → Option SpaceBankEntry := fun b =>
      if b == 0 then some rootE else if b == 1 then some childE else none
    IsBankAncestor entries 0 1 :=
  IsBankAncestor.step 0 0 1 ⟨some 0, true, 1024, 16, 1⟩ rfl rfl (IsBankAncestor.self 0)

theorem revokeBank_kills_descendant_aux (tbl : SpaceBankTable) (targetBank desc : Nat)
    (hAnc : IsBankAncestor tbl.entries targetBank desc) :
    ∀ fuel, isBankLiveAux (revokeBank tbl targetBank).entries fuel desc = false := by
  induction hAnc with
  | self =>
    intro fuel
    cases fuel with
    | zero => rfl
    | succ fuel' =>
      simp only [isBankLiveAux, revokeBank, beq_self_eq_true, ↓reduceIte]
      cases hE : tbl.entries targetBank with
      | none => rfl
      | some e => rfl
  | step mid desc e hEntry hParent _ ih =>
    intro fuel
    cases fuel with
    | zero => rfl
    | succ fuel' =>
      simp only [isBankLiveAux, revokeBank]
      cases hEq : (desc == targetBank) with
      | true =>
        simp only [↓reduceIte, hEntry]
        rfl
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, hEntry]
        cases e.alive with
        | false => rfl
        | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hParent]
          exact ih fuel'

theorem revokeBank_kills_descendant (tbl : SpaceBankTable) (targetBank desc : Nat)
    (hAnc : IsBankAncestor tbl.entries targetBank desc) :
    isBankLive (revokeBank tbl targetBank) desc = false :=
  revokeBank_kills_descendant_aux tbl targetBank desc hAnc (tbl.maxDepth + 1)

/-- Consume `guardPrefix` from `nibbles`, definitionally unified with `Aurora.Core.Umem.stripGuardNibs`. -/
abbrev stripGuardPrefix : List Nib → List Nib → Option (List Nib) :=
  Aurora.Core.Umem.stripGuardNibs

/-- Definitional `rfl` weld uniting `Aurora.OS.stripGuardPrefix` and `Aurora.Core.Umem.stripGuardNibs`. -/
theorem stripGuardPrefix_eq_stripGuardNibs :
    stripGuardPrefix = Aurora.Core.Umem.stripGuardNibs :=
  rfl

/-- Bounded suffix-forwarding capability traversal accumulating transitive `MembranePolicy`
attenuation across `.mountStub` and terminal targets (`maxHops` strictly decremented at every hop).
Never rejects non-empty remaining suffixes on `.cellEndpoint`, `.remoteMount`, or `.soonMount`. -/
@[expose] def resolveCapAux (banks : SpaceBankTable) (nodes : Nat → Option CapNode16)
    (accMembrane : MembranePolicy) :
    Nat → Nat → List Nib → CapResolveResult
  | 0, _, _ => .hopLimitExceeded
  | hops + 1, nodeId, nibbles =>
    match nodes nodeId with
    | none => .notFound
    | some node =>
      if !(isBankLive banks node.bankId) then
        .revokedBank node.bankId
      else
        match stripGuardPrefix node.guardPrefix nibbles with
        | none => .guardMismatch
        | some [] => .notFound
        | some (idx :: rest) =>
          match node.slots idx with
          | .empty => .notFound
          | .dataLeaf leaf =>
            .passiveData leaf rest accMembrane
          | .cellEndpoint vk epId wcet m =>
            .endpoint vk epId wcet rest (MembranePolicy.compose accMembrane m)
          | .remoteMount portalId rPrefix m =>
            .remote portalId (rPrefix ++ rest) (MembranePolicy.compose accMembrane m)
          | .soonMount slotIdx expGen vk m =>
            .soonPipelined slotIdx expGen vk rest (MembranePolicy.compose accMembrane m)
          | .subNode nextId =>
            resolveCapAux banks nodes accMembrane hops nextId rest
          | .mountStub childBank subrootIdx m =>
            if !(isBankLive banks childBank) then
              .revokedBank childBank
            else
              resolveCapAux banks nodes (MembranePolicy.compose accMembrane m) hops subrootIdx rest

/-- Entry point for suffix-forwarding capability resolution starting from `initMembrane`. -/
@[expose] def resolveCap (banks : SpaceBankTable) (nodes : Nat → Option CapNode16)
    (initMembrane : MembranePolicy) (maxHops rootId : Nat) (nibbles : List Nib) : CapResolveResult :=
  resolveCapAux banks nodes initMembrane maxHops rootId nibbles

/-- **Zero-Authority `DataLeaf` Invariant (`resolveCap_dataLeaf_cannot_invoke`):**
Any `.dataLeaf` slot (across all 5 `DataLeafKind`s and any trailing suffix `rest`) resolves strictly
to `.passiveData` and can never produce an invocable `.endpoint`, `.remote`, or `.soonPipelined`. -/
theorem resolveCap_dataLeaf_cannot_invoke
    (banks : SpaceBankTable) (nodes : Nat → Option CapNode16)
    (initMem : MembranePolicy) (hops rootId : Nat)
    (idx : Nib) (rest : List Nib) (leaf : DataLeafKind) (node : CapNode16)
    (hRoot : nodes rootId = some node)
    (hAlive : isBankLive banks node.bankId = true)
    (hGuard : node.guardPrefix = [])
    (hLeaf : node.slots idx = .dataLeaf leaf) :
    resolveCap banks nodes initMem (hops + 1) rootId (idx :: rest) =
      .passiveData leaf rest initMem := by
  simp [resolveCap, resolveCapAux, hRoot, hAlive, hGuard, stripGuardNibs, hLeaf]

/-- **Transitive $O(1)$ Hierarchical `SpaceBank` Subtree Revocation (`revokeBank_severs_descendant_subtree`):**
Flipping `targetBank.alive := false` in $O(1)$ transitively severs EVERY `.mountStub childBank subRoot m`
whose `childBank` descends from `targetBank` in `SpaceBankTable`, without mutating any host `CapNode16`. -/
theorem revokeBank_severs_descendant_subtree
    (banks : SpaceBankTable) (nodes : Nat → Option CapNode16)
    (initMem stubMem : MembranePolicy)
    (hops rootId targetBank childBank subRoot : Nat)
    (idx : Nib) (rest : List Nib) (node : CapNode16)
    (hAnc : IsBankAncestor banks.entries targetBank childBank)
    (hRoot : nodes rootId = some node)
    (hHostAlive : isBankLive (revokeBank banks targetBank) node.bankId = true)
    (hGuard : node.guardPrefix = [])
    (hMount : node.slots idx = .mountStub childBank subRoot stubMem) :
    resolveCap (revokeBank banks targetBank) nodes initMem (hops + 1) rootId (idx :: rest) =
      .revokedBank childBank := by
  have hChildDead : isBankLive (revokeBank banks targetBank) childBank = false :=
    revokeBank_kills_descendant banks targetBank childBank hAnc
  simp [resolveCap, resolveCapAux, hRoot, hHostAlive, hGuard, stripGuardNibs, hMount, hChildDead]

/-- Direct corollary for immediate child-bank revocation (`childBank = targetBank`). -/
theorem revokeBank_o1_severs_mount
    (banks : SpaceBankTable) (nodes : Nat → Option CapNode16)
    (initMem stubMem : MembranePolicy)
    (hops rootId childBank subRoot : Nat)
    (idx : Nib) (rest : List Nib) (node : CapNode16)
    (hRoot : nodes rootId = some node)
    (hHostAlive : isBankLive (revokeBank banks childBank) node.bankId = true)
    (hGuard : node.guardPrefix = [])
    (hMount : node.slots idx = .mountStub childBank subRoot stubMem) :
    resolveCap (revokeBank banks childBank) nodes initMem (hops + 1) rootId (idx :: rest) =
      .revokedBank childBank :=
  revokeBank_severs_descendant_subtree banks nodes initMem stubMem hops rootId childBank childBank
    subRoot idx rest node (IsBankAncestor.self childBank) hRoot hHostAlive hGuard hMount

/-- **Content-Addressed `.roShoutPage` Survival Under Producer-Bank Revocation
(`roSensory_survives_producer_bank_revocation`):**
Because a persistent `!` Sensory `.roShoutPage` leaf is pinned directly to its Stage-0 pre-butterfly
`Digest384` codeword subroot inside a live consumer node, revoking the child `producerBank` that
originally produced the page leaves the sensory mount completely live and resolvable. -/
theorem roSensory_survives_producer_bank_revocation
    (banks : SpaceBankTable) (nodes : Nat → Option CapNode16)
    (initMem : MembranePolicy)
    (hops rootId producerBank : Nat) (codewordSubroot : Digest384)
    (idx : Nib) (rest : List Nib) (node : CapNode16)
    (hRoot : nodes rootId = some node)
    (hConsumerAlive : isBankLive (revokeBank banks producerBank) node.bankId = true)
    (hGuard : node.guardPrefix = [])
    (hSensory : node.slots idx = .dataLeaf (.roShoutPage codewordSubroot)) :
    resolveCap (revokeBank banks producerBank) nodes initMem (hops + 1) rootId (idx :: rest) =
      .passiveData (.roShoutPage codewordSubroot) rest initMem := by
  simp [resolveCap, resolveCapAux, hRoot, hConsumerAlive, hGuard, stripGuardNibs, hSensory]

/-- **`Sensory` Persistence Immunity (`roSensory_immune`):**
Content-addressed `roSensory` memory views carry zero exclusive ownership (`hasExcl = false`) and
survive `pcmCore` extraction unchanged. -/
theorem roSensory_immune (digest : ByteArray) :
    hasExcl (.roSensory digest) = false ∧ pcmCore (.roSensory digest) = .roSensory digest :=
  ⟨rfl, rfl⟩

/-- Project a bounded `CapNode16` capability graph into its corresponding compressed-guard
`Aurora.Core.Umem.UmemView` tree, preserving multi-nibble `(guardPrefix, bankId)` headers. -/
@[expose] def capNodeToUmemView (nodes : Nat → Option CapNode16) : Nat → Nat → UmemView
  | 0, _ => .hole
  | hops + 1, nodeId =>
    match nodes nodeId with
    | none => .hole
    | some node =>
      .capNode (nibsToGuardBits node.guardPrefix) node.guardPrefix.length node.bankId (fun i =>
        match node.slots i with
        | .empty => .hole
        | .dataLeaf (.roShoutPage _) => .roSensory ByteArray.empty
        | .dataLeaf _ => .exclLeaf (.rwTwistPage 12)
        | .cellEndpoint _ epId _ _ => .exclLeaf (.anchoredCell (ByteArray.mk #[UInt8.ofNat epId]))
        | .remoteMount portalId _ _ => .exclLeaf (.anchoredCell (ByteArray.mk #[UInt8.ofNat portalId]))
        | .soonMount slotIdx expGen _ _ => .exclLeaf (.soonSlot slotIdx expGen)
        | .subNode nextId => capNodeToUmemView nodes hops nextId
        | .mountStub _ subrootIdx _ => capNodeToUmemView nodes hops subrootIdx)

/-- **Capability Resolution / `UmemView` Guard-Stripping Agreement (`resolveCap_agrees_with_resolveGuardedView`):**
Across arbitrary multi-hop `.subNode` and `.mountStub` chains with compressed multi-nibble
`guardPrefix`es over live banks, `resolveCap` agrees identically with `Aurora.Core.Umem.resolveGuardedView`
on the projected `UmemView` (for `.soonPipelined`, `.endpoint`, `.passiveData`, `.guardMismatch`,
and `.hopLimitExceeded`). -/
theorem resolveCap_agrees_with_resolveGuardedView
    (banks : SpaceBankTable) (nodes : Nat → Option CapNode16)
    (hAllLive : ∀ b, isBankLive banks b = true) :
    (hops : Nat) → (initMem : MembranePolicy) → (rootId : Nat) → (nibbles : List Nib) →
    match resolveCap banks nodes initMem hops rootId nibbles with
    | .soonPipelined slotIdx expGen _ [] _ =>
        resolveGuardedView nibbles (capNodeToUmemView nodes hops rootId) =
          some (.exclLeaf (.soonSlot slotIdx expGen))
    | .endpoint _ epId _ [] _ =>
        resolveGuardedView nibbles (capNodeToUmemView nodes hops rootId) =
          some (.exclLeaf (.anchoredCell (ByteArray.mk #[UInt8.ofNat epId])))
    | .passiveData (.roShoutPage _) [] _ =>
        resolveGuardedView nibbles (capNodeToUmemView nodes hops rootId) =
          some (.roSensory ByteArray.empty)
    | .passiveData _ [] _ =>
        resolveGuardedView nibbles (capNodeToUmemView nodes hops rootId) =
          some (.exclLeaf (.rwTwistPage 12))
    | .guardMismatch =>
        resolveGuardedView nibbles (capNodeToUmemView nodes hops rootId) = none
    | .hopLimitExceeded =>
        resolveGuardedView nibbles (capNodeToUmemView nodes hops rootId) = none
    | _ => True
  | 0, _, _, _ => rfl
  | hops + 1, initMem, rootId, nibbles => by
    unfold resolveCap resolveCapAux
    cases hNode : nodes rootId with
    | none => trivial
    | some node =>
      have hLive : isBankLive banks node.bankId = true := hAllLive node.bankId
      have hGuard : guardBitsToNibs (nibsToGuardBits node.guardPrefix) node.guardPrefix.length =
          node.guardPrefix := guardBitsToNibs_nibsToGuardBits node.guardPrefix
      simp only [hLive, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases hStrip : stripGuardPrefix node.guardPrefix nibbles with
      | none =>
        unfold capNodeToUmemView
        rw [hNode]
        unfold resolveGuardedView
        have hS : stripGuardNibs node.guardPrefix nibbles = none := hStrip
        rw [hGuard, hS]
      | some rem =>
        cases rem with
        | nil => trivial
        | cons idx rest =>
          have hViewStep :
              resolveGuardedView nibbles (capNodeToUmemView nodes (hops + 1) rootId) =
              resolveGuardedView rest
                (match node.slots idx with
                  | .empty => .hole
                  | .dataLeaf (.roShoutPage _) => .roSensory ByteArray.empty
                  | .dataLeaf _ => .exclLeaf (.rwTwistPage 12)
                  | .cellEndpoint _ epId _ _ => .exclLeaf (.anchoredCell (ByteArray.mk #[UInt8.ofNat epId]))
                  | .remoteMount portalId _ _ => .exclLeaf (.anchoredCell (ByteArray.mk #[UInt8.ofNat portalId]))
                  | .soonMount slotIdx expGen _ _ => .exclLeaf (.soonSlot slotIdx expGen)
                  | .subNode nextId => capNodeToUmemView nodes hops nextId
                  | .mountStub _ subrootIdx _ => capNodeToUmemView nodes hops subrootIdx) := by
            conv => lhs; unfold capNodeToUmemView
            rw [hNode]
            conv => lhs; unfold resolveGuardedView
            have hS : stripGuardNibs node.guardPrefix nibbles = some (idx :: rest) := hStrip
            rw [hGuard, hS]
            rfl
          rw [hViewStep]
          clear hViewStep
          dsimp only
          cases hSlot : node.slots idx with
          | empty => trivial
          | dataLeaf leaf =>
            cases rest with
            | cons _ _ => cases leaf <;> trivial
            | nil => cases leaf <;> rfl
          | cellEndpoint vk epId wcet m =>
            cases rest with
            | cons _ _ => trivial
            | nil => rfl
          | remoteMount portalId rPrefix m => trivial
          | soonMount slotIdx expGen vk m =>
            cases rest with
            | cons _ _ => trivial
            | nil => rfl
          | subNode nextId =>
            exact resolveCap_agrees_with_resolveGuardedView banks nodes hAllLive
              hops initMem nextId rest
          | mountStub childBank subrootIdx m =>
            have hCLive : isBankLive banks childBank = true := hAllLive childBank
            simp only [hCLive, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            exact resolveCap_agrees_with_resolveGuardedView banks nodes hAllLive
              hops (MembranePolicy.compose initMem m) subrootIdx rest

/-! ### Upward-Only `EpochArena` ($D \le 4$, `Fin 4` Local Depth Acyclicity & $O(1)$ Slot Revocation) -/

/-- Fine-grained CDT capability slot in `EpochArena`, storing its 2-bit depth (`Fin 4`),
optional upward parent `(parentSlotIdx, expectedParentGen)`, and current epoch generation `curGen`. -/
structure EpochSlot where
  depth      : Fin 4
  parentSlot : Option (Nat × Nat)
  curGen     : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Derived capability token referencing an `EpochArena` slot at `mintedGen`. -/
structure DerivedCapEpoch where
  slotIdx   : Nat
  mintedGen : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Fine-grained upward-only capability derivation arena ($D \le 4$). -/
structure EpochArena where
  slots : Nat → Option EpochSlot

/-- Local 2-bit upward-only invariant: every parent pointer strictly decreases `depth : Fin 4`,
guaranteeing cycle-freedom locally without global `kheap` invariants. -/
@[expose] def EpochArenaUpwardOnly (arena : EpochArena) : Prop :=
  ∀ sId e pId pGen pe,
    arena.slots sId = some e →
    e.parentSlot = some (pId, pGen) →
    arena.slots pId = some pe →
    pe.depth.val < e.depth.val

/-- Closed non-vacuous witness establishing `EpochArenaUpwardOnly` on a 2-level arena. -/
theorem epochArenaUpwardOnly_closed_witness :
    let rootSlot : EpochSlot := ⟨⟨0, by decide⟩, none, 1⟩
    let childSlot : EpochSlot := ⟨⟨1, by decide⟩, some (0, 1), 1⟩
    let arena : EpochArena :=
      { slots := fun i => if i == 0 then some rootSlot else if i == 1 then some childSlot else none }
    EpochArenaUpwardOnly arena := by
  intro rootSlot childSlot arena sId e pId pGen pe hS hP hPE
  dsimp [arena] at hS hPE
  by_cases h0 : sId = 0
  · subst h0
    simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hS
    subst hS
    cases hP
  · by_cases h1 : sId = 1
    · subst h1
      have h10 : (1 == 0) = false := rfl
      simp only [h10, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Option.some.injEq] at hS
      subst hS
      simp only [childSlot, Option.some.injEq, Prod.mk.injEq] at hP
      obtain ⟨rfl, rfl⟩ := hP
      simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hPE
      subst hPE
      decide
    · have hf0 : (sId == 0) = false := beq_eq_false_iff_ne.mpr h0
      have hf1 : (sId == 1) = false := beq_eq_false_iff_ne.mpr h1
      simp only [hf0, hf1, Bool.false_eq_true, ↓reduceIte] at hS
      cases hS

/-- Non-empty upward parent-chain path from `child` to `anc` inside `EpochArena`, recording
generation binding along every edge. -/
inductive EpochParentPath (arena : EpochArena) : Nat → Nat → Nat → Nat → Prop where
  | one (child anc childGen ancGen : Nat) (e : EpochSlot)
      (hChild : arena.slots child = some e)
      (hCur : e.curGen = childGen)
      (hPar : e.parentSlot = some (anc, ancGen)) :
      EpochParentPath arena child childGen anc ancGen
  | cons (child mid anc childGen midGen ancGen : Nat) (e : EpochSlot)
      (hChild : arena.slots child = some e)
      (hCur : e.curGen = childGen)
      (hPar : e.parentSlot = some (mid, midGen))
      (hRest : EpochParentPath arena mid midGen anc ancGen) :
      EpochParentPath arena child childGen anc ancGen

/-- Closed non-vacuous witness establishing `EpochParentPath` on a 2-level arena. -/
theorem epochParentPath_closed_witness :
    let rootSlot : EpochSlot := ⟨⟨0, by decide⟩, none, 1⟩
    let childSlot : EpochSlot := ⟨⟨1, by decide⟩, some (0, 1), 1⟩
    let arena : EpochArena :=
      { slots := fun i => if i == 0 then some rootSlot else if i == 1 then some childSlot else none }
    EpochParentPath arena 1 1 0 1 :=
  EpochParentPath.one 1 0 1 1 ⟨⟨1, by decide⟩, some (0, 1), 1⟩ rfl rfl rfl

private theorem epochParentPath_strict_depth (arena : EpochArena)
    (hUp : EpochArenaUpwardOnly arena) {child anc childGen ancGen : Nat}
    (hPath : EpochParentPath arena child childGen anc ancGen) :
    ∀ ec ea, arena.slots child = some ec → arena.slots anc = some ea → ea.depth.val < ec.depth.val := by
  induction hPath with
  | one child anc childGen ancGen e hChild _ hPar =>
    intro ec ea hEc hEa
    rw [hChild] at hEc
    injection hEc with hEq
    rw [← hEq]
    exact hUp child e anc ancGen ea hChild hPar hEa
  | cons child mid anc childGen midGen ancGen e hChild _ hPar hRest ih =>
    intro ec ea hEc hEa
    rw [hChild] at hEc
    injection hEc with hEq
    rw [← hEq]
    cases hMid : arena.slots mid with
    | none =>
      cases hRest with
      | one _ _ _ _ _ hM _ _ => rw [hMid] at hM; cases hM
      | cons _ _ _ _ _ _ _ hM _ _ _ => rw [hMid] at hM; cases hM
    | some em =>
      have h1 : em.depth.val < e.depth.val := hUp child e mid midGen em hChild hPar hMid
      have h2 : ea.depth.val < em.depth.val := ih em ea hMid hEa
      exact Nat.lt_trans h2 h1

/-- **Local 2-Bit `Fin 4` Cycle-Freedom (`epochArena_acyclic`):**
Under `EpochArenaUpwardOnly`, no live slot can ever be a strict ancestor of itself in `EpochArena`. -/
theorem epochArena_acyclic (arena : EpochArena) (hUp : EpochArenaUpwardOnly arena)
    (s g₁ g₂ : Nat) (e : EpochSlot) (hSlot : arena.slots s = some e) :
    ¬ EpochParentPath arena s g₁ s g₂ := by
  intro hCycle
  have hLt := epochParentPath_strict_depth arena hUp hCycle e e hSlot hSlot
  exact Nat.lt_irrefl _ hLt

/-- Check liveness of `(slotIdx, expectedGen)` up to `fuel` upward hops in `EpochArena`. -/
@[expose] def isEpochCapLiveAux (arena : EpochArena) : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | fuel + 1, slotIdx, expectedGen =>
    match arena.slots slotIdx with
    | none => false
    | some e =>
      if e.curGen != expectedGen then
        false
      else
        match e.parentSlot with
        | none => true
        | some (pIdx, pGen) => isEpochCapLiveAux arena fuel pIdx pGen

/-- Bounded $D \le 4$ capability epoch check (`4` hops cover all depths `0..3`). -/
@[expose] def isEpochCapLive (arena : EpochArena) (cap : DerivedCapEpoch) : Bool :=
  isEpochCapLiveAux arena 4 cap.slotIdx cap.mintedGen

/-- $O(1)$ fine-grained revocation incrementing ONLY `targetSlot.curGen + 1`. -/
@[expose] def revokeEpochSlot (arena : EpochArena) (targetSlot : Nat) : EpochArena :=
  { slots := fun s =>
      if s == targetSlot then
        match arena.slots s with
        | none => none
        | some e => some { e with curGen := e.curGen + 1 }
      else
        arena.slots s }

theorem revokeEpochSlot_preserves_upwardOnly (arena : EpochArena) (targetSlot : Nat)
    (hUp : EpochArenaUpwardOnly arena) :
    EpochArenaUpwardOnly (revokeEpochSlot arena targetSlot) := by
  intro sId e pId pGen pe hS hP hPE
  simp only [revokeEpochSlot] at hS hPE
  have hS' : ∃ e0, arena.slots sId = some e0 ∧ e.depth = e0.depth ∧ e.parentSlot = e0.parentSlot := by
    by_cases hs : (sId == targetSlot) = true
    · simp only [hs, ↓reduceIte] at hS
      cases h0 : arena.slots sId with
      | none => simp [h0] at hS
      | some e0 =>
        simp only [h0, Option.some.injEq] at hS
        rw [← hS]
        exact ⟨e0, rfl, rfl, rfl⟩
    · simp only [hs, Bool.false_eq_true, ↓reduceIte] at hS
      exact ⟨e, hS, rfl, rfl⟩
  have hPE' : ∃ pe0, arena.slots pId = some pe0 ∧ pe.depth = pe0.depth := by
    by_cases hp : (pId == targetSlot) = true
    · simp only [hp, ↓reduceIte] at hPE
      cases h0 : arena.slots pId with
      | none => simp [h0] at hPE
      | some pe0 =>
        simp only [h0, Option.some.injEq] at hPE
        rw [← hPE]
        exact ⟨pe0, rfl, rfl⟩
    · simp only [hp, Bool.false_eq_true, ↓reduceIte] at hPE
      exact ⟨pe, hPE, rfl⟩
  obtain ⟨e0, hE0, hDepE, hParE⟩ := hS'
  obtain ⟨pe0, hPe0, hDepPe⟩ := hPE'
  rw [hDepE, hDepPe]
  rw [hParE] at hP
  exact hUp sId e0 pId pGen pe0 hE0 hP hPe0

private theorem revokeEpochSlot_kills_direct (arena : EpochArena) (targetSlot oldGen : Nat)
    (e : EpochSlot) (hSlot : arena.slots targetSlot = some e) (hGen : e.curGen = oldGen) :
    ∀ fuel, isEpochCapLiveAux (revokeEpochSlot arena targetSlot) fuel targetSlot oldGen = false := by
  intro fuel
  cases fuel with
  | zero => rfl
  | succ fuel' =>
    have hNe : (oldGen + 1 != oldGen) = true := by
      simp only [bne_iff_ne]
      exact Nat.ne_of_gt (Nat.lt_succ_self oldGen)
    simp only [isEpochCapLiveAux, revokeEpochSlot, beq_self_eq_true, ↓reduceIte, hSlot, hGen, hNe]

private theorem revokeEpochSlot_kills_path (arena : EpochArena)
    {child childGen targetSlot oldGen : Nat}
    (hPath : EpochParentPath arena child childGen targetSlot oldGen) :
    ∀ (et : EpochSlot), arena.slots targetSlot = some et → et.curGen = oldGen →
    ∀ fuel, isEpochCapLiveAux (revokeEpochSlot arena targetSlot) fuel child childGen = false := by
  induction hPath with
  | one child anc childGen ancGen e hChild hCur hPar =>
    intro et hTarget hTargetGen fuel
    cases fuel with
    | zero => rfl
    | succ fuel' =>
      simp only [isEpochCapLiveAux, revokeEpochSlot]
      cases hEq : (child == anc) with
      | true =>
        simp only [↓reduceIte, hChild, hCur]
        have hNe : (childGen + 1 != childGen) = true := by
          simp only [bne_iff_ne]; exact Nat.ne_of_gt (Nat.lt_succ_self childGen)
        simp only [hNe, ↓reduceIte]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, hChild, hCur, bne_self_eq_false, hPar]
        exact revokeEpochSlot_kills_direct arena anc ancGen et hTarget hTargetGen fuel'
  | cons child mid anc childGen midGen ancGen e hChild hCur hPar _ ih =>
    intro et hTarget hTargetGen fuel
    cases fuel with
    | zero => rfl
    | succ fuel' =>
      simp only [isEpochCapLiveAux, revokeEpochSlot]
      cases hEq : (child == anc) with
      | true =>
        simp only [↓reduceIte, hChild, hCur]
        have hNe : (childGen + 1 != childGen) = true := by
          simp only [bne_iff_ne]; exact Nat.ne_of_gt (Nat.lt_succ_self childGen)
        simp only [hNe, ↓reduceIte]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, hChild, hCur, bne_self_eq_false, hPar]
        exact ih et hTarget hTargetGen fuel'

/-- **$O(1)$ `EpochArena` Revocation Soundness (`epochArena_revoke_o1_sound`):**
Incrementing `targetSlot.curGen` by `+ 1` in $O(1)$ immediately invalidates BOTH capabilities
minted directly at `targetSlot` AND all derived descendant capabilities along any upward path
through `targetSlot`. -/
theorem epochArena_revoke_o1_sound (arena : EpochArena) (targetSlot oldGen : Nat)
    (et : EpochSlot) (hTarget : arena.slots targetSlot = some et) (hTargetGen : et.curGen = oldGen) :
    isEpochCapLive (revokeEpochSlot arena targetSlot) ⟨targetSlot, oldGen⟩ = false ∧
    (∀ child childGen, EpochParentPath arena child childGen targetSlot oldGen →
      isEpochCapLive (revokeEpochSlot arena targetSlot) ⟨child, childGen⟩ = false) := by
  refine ⟨revokeEpochSlot_kills_direct arena targetSlot oldGen et hTarget hTargetGen 4, ?_⟩
  intro child childGen hPath
  exact revokeEpochSlot_kills_path arena hPath et hTarget hTargetGen 4

/-! ## 3. Header-Framed `192 B` (`4 × 48 B`) 4-Level Binary Intra-`CapNode16` Merkle Spine -/

/-- Wire size in bytes of the 4-level binary `Digest384` sibling opening (`4 × 48 B = 192 B`). -/
@[expose] def capNodeMerkle4SiblingWireBytes : Nat := 192

/-- Header-framed 4-level binary intra-`CapNode16` Merkle opening certificate:
carries the node header `(guardPrefix, bankId)`, `slotIdx : Fin 16`, `leafDigest : Digest384`,
the `192 B` (`4 × 48 B`) `Digest384` sibling spine `(sib0..sib3)`, and `expectedRoot : Digest384`. -/
structure CapNodeMerkle4Cert where
  slotIdx      : Fin 16
  guardPrefix  : List Nib
  bankId       : Nat
  leafDigest   : Digest384
  sib0         : Digest384
  sib1         : Digest384
  sib2         : Digest384
  sib3         : Digest384
  expectedRoot : Digest384
  deriving DecidableEq, Repr, Inhabited

/-- Domain-separated collision-injective `Digest384` commitment to `guardPrefix : List Nib`. -/
@[expose] def encodeGuardPrefixDigest (H : Digest384 → Digest384 → Digest384) :
    List Nib → Digest384
  | [] => H ⟨0, 0, 0, 0, 0, 0⟩ ⟨0, 0, 0, 0, 0, 0⟩
  | n :: rest =>
    H ⟨1, UInt64.ofNat n.val, 0, 0, 0, 0⟩ (encodeGuardPrefixDigest H rest)

/-- Domain-separated collision-injective `Digest384` commitment to an arbitrary `Nat` (`bankId`)
via full base-$2^{64}$ limbs (zero 64-bit truncation). -/
@[expose] def encodeNatDigest (H : Digest384 → Digest384 → Digest384) : Nat → Digest384
  | 0 => H ⟨2, 0, 0, 0, 0, 0⟩ ⟨2, 0, 0, 0, 0, 0⟩
  | n + 1 =>
    H ⟨3, UInt64.ofNat ((n + 1) % UInt64.size), 0, 0, 0, 0⟩
      (encodeNatDigest H ((n + 1) / UInt64.size))
termination_by n => n
decreasing_by
  exact Nat.div_lt_self (Nat.succ_pos n) (by decide)

/-- Header digest binding `(guardPrefix, bankId)` into `Digest384`. -/
@[expose] def capNodeHeaderDigest (H : Digest384 → Digest384 → Digest384)
    (guardPrefix : List Nib) (bankId : Nat) : Digest384 :=
  H (encodeGuardPrefixDigest H guardPrefix) (encodeNatDigest H bankId)

/-- Single binary Merkle tree reduction layer (`2 * k → k`). -/
@[expose] def pairLayer384 (H : Digest384 → Digest384 → Digest384) {k : Nat}
    (arr : Fin (2 * k) → Digest384) (i : Fin k) : Digest384 :=
  H (arr ⟨2 * i.val, by omega⟩) (arr ⟨2 * i.val + 1, by omega⟩)

/-- 4-level binary Merkle spine root over the 16 `Digest384` slot commitments. -/
@[expose] def capNode16SpineRoot (H : Digest384 → Digest384 → Digest384)
    (slots : Fin 16 → Digest384) : Digest384 :=
  let l1 : Fin 8 → Digest384 := pairLayer384 (k := 8) H slots
  let l2 : Fin 4 → Digest384 := pairLayer384 (k := 4) H l1
  let l3 : Fin 2 → Digest384 := pairLayer384 (k := 2) H l2
  pairLayer384 (k := 1) H l3 ⟨0, by decide⟩

/-- Header-framed `CapNode16` root binding `(guardPrefix, bankId)` with the 4-level slot spine. -/
@[expose] def capNode16MerkleRoot (H : Digest384 → Digest384 → Digest384)
    (guardPrefix : List Nib) (bankId : Nat) (slots : Fin 16 → Digest384) : Digest384 :=
  H (capNodeHeaderDigest H guardPrefix bankId) (capNode16SpineRoot H slots)

/-- One binary Merkle step controlled directly by bit `isOdd = idx.testBit k`:
when `isOdd = false` (left child), hashes `H cur sib`; when `isOdd = true` (right child), `H sib cur`. -/
@[expose] def merkleStep384 (H : Digest384 → Digest384 → Digest384)
    (isOdd : Bool) (cur sib : Digest384) : Digest384 :=
  if isOdd then H sib cur else H cur sib

/-- Recompute the 4-level spine root from `(leaf, sib0..sib3)` using `slotIdx.val.testBit 0..3`. -/
@[expose] def computeCapNodeSpine4 (H : Digest384 → Digest384 → Digest384)
    (slotIdx : Fin 16) (leaf sib0 sib1 sib2 sib3 : Digest384) : Digest384 :=
  let h1 := merkleStep384 H (slotIdx.val.testBit 0) leaf sib0
  let h2 := merkleStep384 H (slotIdx.val.testBit 1) h1 sib1
  let h3 := merkleStep384 H (slotIdx.val.testBit 2) h2 sib2
  merkleStep384 H (slotIdx.val.testBit 3) h3 sib3

/-- Verify a header-framed `192 B` 4-level binary intra-`CapNode16` Merkle opening against `expectedRoot`. -/
@[expose] def verifyCapNodeMerkle4 (H : Digest384 → Digest384 → Digest384)
    (cert : CapNodeMerkle4Cert) : Bool :=
  let spine := computeCapNodeSpine4 H cert.slotIdx cert.leafDigest cert.sib0 cert.sib1 cert.sib2 cert.sib3
  let computed := H (capNodeHeaderDigest H cert.guardPrefix cert.bankId) spine
  digest384Eq computed cert.expectedRoot

/-- Sibling index helper using bit-testing `n.testBit 0`. -/
@[expose] def sibIndex (n : Nat) : Nat :=
  if n.testBit 0 then n - 1 else n + 1

/-- Extract the header-framed `192 B` 4-level Merkle opening certificate for slot `idx : Fin 16`. -/
@[expose] def extractCapNodeMerkle4 (H : Digest384 → Digest384 → Digest384)
    (guardPrefix : List Nib) (bankId : Nat)
    (slots : Fin 16 → Digest384) (idx : Fin 16) : CapNodeMerkle4Cert :=
  let l1 : Fin 8 → Digest384 := pairLayer384 H slots
  let l2 : Fin 4 → Digest384 := pairLayer384 H l1
  let l3 : Fin 2 → Digest384 := pairLayer384 H l2
  let s0 := slots ⟨sibIndex idx.val, by
    have hLt := idx.isLt
    unfold sibIndex
    rw [Nat.testBit_zero]
    cases hMod : (idx.val % 2 == 1) <;> simp_all <;> omega⟩
  let s1 := l1 ⟨sibIndex (idx.val / 2), by
    have hLt := idx.isLt
    unfold sibIndex
    rw [Nat.testBit_zero]
    cases hMod : ((idx.val / 2) % 2 == 1) <;> simp_all <;> omega⟩
  let s2 := l2 ⟨sibIndex (idx.val / 4), by
    have hLt := idx.isLt
    unfold sibIndex
    rw [Nat.testBit_zero]
    cases hMod : ((idx.val / 4) % 2 == 1) <;> simp_all <;> omega⟩
  let s3 := l3 ⟨sibIndex (idx.val / 8), by
    have hLt := idx.isLt
    unfold sibIndex
    rw [Nat.testBit_zero]
    cases hMod : ((idx.val / 8) % 2 == 1) <;> simp_all <;> omega⟩
  { slotIdx      := idx
    guardPrefix  := guardPrefix
    bankId       := bankId
    leafDigest   := slots idx
    sib0         := s0
    sib1         := s1
    sib2         := s2
    sib3         := s3
    expectedRoot := capNode16MerkleRoot H guardPrefix bankId slots }

private theorem testBit_eq_div_testBit_zero (n k : Nat) :
    n.testBit k = (n / 2 ^ k).testBit 0 := by
  simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.pow_zero, Nat.div_one]

private theorem pairLayer384_step_eq (H : Digest384 → Digest384 → Digest384) {k : Nat}
    (arr : Fin (2 * k) → Digest384) (i : Fin (2 * k))
    (hSib : sibIndex i.val < 2 * k) :
    merkleStep384 H (i.val.testBit 0) (arr i) (arr ⟨sibIndex i.val, hSib⟩) =
      pairLayer384 H arr ⟨i.val / 2, by omega⟩ := by
  unfold merkleStep384 pairLayer384
  by_cases hBit : i.val.testBit 0 = true
  · have hMod : i.val % 2 = 1 := by
      rw [Nat.testBit_zero] at hBit
      simpa [beq_iff_eq] using hBit
    have hSibEq : sibIndex i.val = i.val - 1 := by
      simp [sibIndex, hBit]
    have hEven : 2 * (i.val / 2) = sibIndex i.val := by omega
    have hOdd : 2 * (i.val / 2) + 1 = i.val := by omega
    simp only [hBit, ↓reduceIte]
    congr 1
    · exact congrArg arr (Fin.ext hEven.symm)
    · exact congrArg arr (Fin.ext hOdd.symm)
  · have hBitF : i.val.testBit 0 = false := Bool.eq_false_iff.mpr hBit
    have hMod : i.val % 2 = 0 := by
      rw [Nat.testBit_zero] at hBitF
      have hNe : i.val % 2 ≠ 1 := by simpa [beq_eq_false_iff_ne] using hBitF
      omega
    have hSibEq : sibIndex i.val = i.val + 1 := by
      simp [sibIndex, hBitF]
    have hEven : 2 * (i.val / 2) = i.val := by omega
    have hOdd : 2 * (i.val / 2) + 1 = sibIndex i.val := by omega
    simp only [hBitF, Bool.false_eq_true, ↓reduceIte]
    congr 1
    · exact congrArg arr (Fin.ext hEven.symm)
    · exact congrArg arr (Fin.ext hOdd.symm)

/-- **Header-Framed Intra-`CapNode16` Merkle Completeness (`capNode16MerkleProof_verifies`):**
Proved parametrically via `pairLayer384_step_eq` and `slot.val.testBit 0..3` (zero 16-arm case splits!). -/
theorem capNode16MerkleProof_verifies (H : Digest384 → Digest384 → Digest384)
    (guardPrefix : List Nib) (bankId : Nat) (slots : Fin 16 → Digest384) (idx : Fin 16) :
    verifyCapNodeMerkle4 H (extractCapNodeMerkle4 H guardPrefix bankId slots idx) = true := by
  unfold verifyCapNodeMerkle4
  rw [digest384Eq_eq_true_iff]
  dsimp only [extractCapNodeMerkle4, computeCapNodeSpine4, capNode16MerkleRoot, capNode16SpineRoot]
  have hb1 : idx.val.testBit 1 = (idx.val / 2).testBit 0 := testBit_eq_div_testBit_zero idx.val 1
  have hb2 : idx.val.testBit 2 = (idx.val / 4).testBit 0 := testBit_eq_div_testBit_zero idx.val 2
  have hb3 : idx.val.testBit 3 = (idx.val / 8).testBit 0 := testBit_eq_div_testBit_zero idx.val 3
  rw [pairLayer384_step_eq (k := 8) H slots idx]
  rw [hb1, pairLayer384_step_eq (k := 4) H (pairLayer384 (k := 8) H slots) ⟨idx.val / 2, by omega⟩]
  have hDiv4 : (idx.val / 2) / 2 = idx.val / 4 := by omega
  have hDiv8 : (idx.val / 4) / 2 = idx.val / 8 := by omega
  have hDiv16 : (idx.val / 8) / 2 = 0 := by have := idx.isLt; omega
  have hFin4 : (⟨(idx.val / 2) / 2, by omega⟩ : Fin 4) = ⟨idx.val / 4, by omega⟩ := Fin.ext hDiv4
  rw [hFin4, hb2, pairLayer384_step_eq (k := 2) H (pairLayer384 (k := 4) H (pairLayer384 (k := 8) H slots)) ⟨idx.val / 4, by omega⟩]
  have hFin8 : (⟨(idx.val / 4) / 2, by omega⟩ : Fin 2) = ⟨idx.val / 8, by omega⟩ := Fin.ext hDiv8
  rw [hFin8, hb3,
    pairLayer384_step_eq (k := 1) H (pairLayer384 (k := 2) H (pairLayer384 (k := 4) H (pairLayer384 (k := 8) H slots))) ⟨idx.val / 8, by omega⟩]
  have hFin0 : (⟨(idx.val / 8) / 2, by omega⟩ : Fin 1) = ⟨0, by decide⟩ := Fin.ext hDiv16
  rw [hFin0]

private theorem merkleStep384_binding (H : Digest384 → Digest384 → Digest384)
    (b : Bool) (c₁ s₁ c₂ s₂ : Digest384)
    (hEq : merkleStep384 H b c₁ s₁ = merkleStep384 H b c₂ s₂) :
    c₁ = c₂ ∨ Digest384Collision H := by
  by_cases hC : c₁ = c₂
  · exact Or.inl hC
  · right
    cases b with
    | false =>
      simp only [merkleStep384, Bool.false_eq_true, ↓reduceIte] at hEq
      exact ⟨c₁, s₁, c₂, s₂, Or.inl hC, hEq⟩
    | true =>
      simp only [merkleStep384, ↓reduceIte] at hEq
      exact ⟨s₁, c₁, s₂, c₂, Or.inr hC, hEq⟩

private theorem encodeGuardPrefixDigest_binding (H : Digest384 → Digest384 → Digest384) :
    (g₁ g₂ : List Nib) →
    encodeGuardPrefixDigest H g₁ = encodeGuardPrefixDigest H g₂ →
    g₁ = g₂ ∨ Digest384Collision H
  | [], [], _ => Or.inl rfl
  | [], n :: rest, hEq =>
    Or.inr ⟨⟨0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩,
            ⟨1, UInt64.ofNat n.val, 0, 0, 0, 0⟩, encodeGuardPrefixDigest H rest,
            Or.inl (by intro h; injection h with h0; exact absurd h0 (by decide)), hEq⟩
  | n :: rest, [], hEq =>
    Or.inr ⟨⟨1, UInt64.ofNat n.val, 0, 0, 0, 0⟩, encodeGuardPrefixDigest H rest,
            ⟨0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩,
            Or.inl (by intro h; injection h with h0; exact absurd h0 (by decide)), hEq⟩
  | n₁ :: r₁, n₂ :: r₂, hEq => by
    unfold encodeGuardPrefixDigest at hEq
    by_cases hN : n₁ = n₂
    · subst hN
      by_cases hR : encodeGuardPrefixDigest H r₁ = encodeGuardPrefixDigest H r₂
      · cases encodeGuardPrefixDigest_binding H r₁ r₂ hR with
        | inl hEqR => exact Or.inl (by rw [hEqR])
        | inr hCol => exact Or.inr hCol
      · exact Or.inr ⟨_, _, _, _, Or.inr hR, hEq⟩
    · have hU : UInt64.ofNat n₁.val ≠ UInt64.ofNat n₂.val := by
        intro hUeq
        have hToNat := congrArg UInt64.toNat hUeq
        have h1 : n₁.val < 2 ^ 64 := Nat.lt_trans n₁.isLt (by decide)
        have h2 : n₂.val < 2 ^ 64 := Nat.lt_trans n₂.isLt (by decide)
        change (BitVec.ofNat 64 n₁.val).toNat = (BitVec.ofNat 64 n₂.val).toNat at hToNat
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hToNat
        exact hN (Fin.ext hToNat)
      have hLeftNe :
          (⟨1, UInt64.ofNat n₁.val, 0, 0, 0, 0⟩ : Digest384) ≠
          ⟨1, UInt64.ofNat n₂.val, 0, 0, 0, 0⟩ := by
        intro hMk; injection hMk with _ hW1; exact hU hW1
      exact Or.inr ⟨_, _, _, _, Or.inl hLeftNe, hEq⟩

private theorem encodeNatDigest_binding (H : Digest384 → Digest384 → Digest384) :
    (n₁ n₂ : Nat) →
    encodeNatDigest H n₁ = encodeNatDigest H n₂ →
    n₁ = n₂ ∨ Digest384Collision H := by
  intro n₁
  induction n₁ using Nat.strongRecOn with
  | ind n₁ ih =>
    intro n₂ hEq
    cases n₁ with
    | zero =>
      cases n₂ with
      | zero => exact Or.inl rfl
      | succ m₂ =>
        unfold encodeNatDigest at hEq
        have hNe : (⟨2, 0, 0, 0, 0, 0⟩ : Digest384) ≠
            ⟨3, UInt64.ofNat ((m₂ + 1) % UInt64.size), 0, 0, 0, 0⟩ := by
          intro hMk; injection hMk with h0; exact absurd h0 (by decide)
        exact Or.inr ⟨_, _, _, _, Or.inl hNe, hEq⟩
    | succ m₁ =>
      cases n₂ with
      | zero =>
        unfold encodeNatDigest at hEq
        have hNe : (⟨3, UInt64.ofNat ((m₁ + 1) % UInt64.size), 0, 0, 0, 0⟩ : Digest384) ≠
            ⟨2, 0, 0, 0, 0, 0⟩ := by
          intro hMk; injection hMk with h0; exact absurd h0 (by decide)
        exact Or.inr ⟨_, _, _, _, Or.inl hNe, hEq⟩
      | succ m₂ =>
        have hEq' :
            H ⟨3, UInt64.ofNat ((m₁ + 1) % UInt64.size), 0, 0, 0, 0⟩
              (encodeNatDigest H ((m₁ + 1) / UInt64.size)) =
            H ⟨3, UInt64.ofNat ((m₂ + 1) % UInt64.size), 0, 0, 0, 0⟩
              (encodeNatDigest H ((m₂ + 1) / UInt64.size)) := by
          simpa [encodeNatDigest] using hEq
        by_cases hMod : (m₁ + 1) % UInt64.size = (m₂ + 1) % UInt64.size
        · by_cases hRecEq : encodeNatDigest H ((m₁ + 1) / UInt64.size) =
              encodeNatDigest H ((m₂ + 1) / UInt64.size)
          · have hLt : (m₁ + 1) / UInt64.size < m₁ + 1 :=
              Nat.div_lt_self (Nat.succ_pos m₁) (by decide)
            cases ih ((m₁ + 1) / UInt64.size) hLt ((m₂ + 1) / UInt64.size) hRecEq with
            | inr hCol => exact Or.inr hCol
            | inl hDivEq =>
              left
              have hA := Nat.div_add_mod (m₁ + 1) UInt64.size
              have hB := Nat.div_add_mod (m₂ + 1) UInt64.size
              rw [← hA, ← hB, hDivEq, hMod]
          · exact Or.inr ⟨_, _, _, _, Or.inr hRecEq, hEq'⟩
        · have hU : UInt64.ofNat ((m₁ + 1) % UInt64.size) ≠ UInt64.ofNat ((m₂ + 1) % UInt64.size) := by
            intro hUeq
            have hToNat := congrArg UInt64.toNat hUeq
            have hm1 : (m₁ + 1) % UInt64.size < 2 ^ 64 := Nat.mod_lt _ (by decide)
            have hm2 : (m₂ + 1) % UInt64.size < 2 ^ 64 := Nat.mod_lt _ (by decide)
            change (BitVec.ofNat 64 ((m₁ + 1) % UInt64.size)).toNat =
              (BitVec.ofNat 64 ((m₂ + 1) % UInt64.size)).toNat at hToNat
            rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm1, Nat.mod_eq_of_lt hm2] at hToNat
            exact hMod hToNat
          have hLeftNe :
              (⟨3, UInt64.ofNat ((m₁ + 1) % UInt64.size), 0, 0, 0, 0⟩ : Digest384) ≠
              ⟨3, UInt64.ofNat ((m₂ + 1) % UInt64.size), 0, 0, 0, 0⟩ := by
            intro hMk; injection hMk with _ hW1; exact hU hW1
          exact Or.inr ⟨_, _, _, _, Or.inl hLeftNe, hEq'⟩

private theorem capNodeHeaderDigest_binding (H : Digest384 → Digest384 → Digest384)
    (g₁ g₂ : List Nib) (b₁ b₂ : Nat)
    (hEq : capNodeHeaderDigest H g₁ b₁ = capNodeHeaderDigest H g₂ b₂) :
    (g₁ = g₂ ∧ b₁ = b₂) ∨ Digest384Collision H := by
  unfold capNodeHeaderDigest at hEq
  by_cases hG : encodeGuardPrefixDigest H g₁ = encodeGuardPrefixDigest H g₂
  · by_cases hB : encodeNatDigest H b₁ = encodeNatDigest H b₂
    · cases encodeGuardPrefixDigest_binding H g₁ g₂ hG with
      | inr hCol => exact Or.inr hCol
      | inl hGeq =>
        cases encodeNatDigest_binding H b₁ b₂ hB with
        | inr hCol => exact Or.inr hCol
        | inl hBeq => exact Or.inl ⟨hGeq, hBeq⟩
    · exact Or.inr ⟨_, _, _, _, Or.inr hB, hEq⟩
  · exact Or.inr ⟨_, _, _, _, Or.inl hG, hEq⟩

/-- **Header-Spoofing Refutation (`capNode16_header_spoof_rejected`):**
Two `CapNode16`s differing in either `guardPrefix` or `bankId` CANNOT share the same
`capNode16MerkleRoot` without constructively witnessing a 384-bit collision in `H`. -/
theorem capNode16_header_spoof_rejected (H : Digest384 → Digest384 → Digest384)
    (g₁ g₂ : List Nib) (b₁ b₂ : Nat) (s₁ s₂ : Fin 16 → Digest384)
    (hDiff : g₁ ≠ g₂ ∨ b₁ ≠ b₂)
    (hRootEq : capNode16MerkleRoot H g₁ b₁ s₁ = capNode16MerkleRoot H g₂ b₂ s₂) :
    Digest384Collision H := by
  unfold capNode16MerkleRoot at hRootEq
  by_cases hHdr : capNodeHeaderDigest H g₁ b₁ = capNodeHeaderDigest H g₂ b₂
  · cases capNodeHeaderDigest_binding H g₁ g₂ b₁ b₂ hHdr with
    | inr hCol => exact hCol
    | inl hGB =>
      obtain ⟨hG, hB⟩ := hGB
      cases hDiff with
      | inl hNeG => exact absurd hG hNeG
      | inr hNeB => exact absurd hB hNeB
  · exact ⟨capNodeHeaderDigest H g₁ b₁, capNode16SpineRoot H s₁,
           capNodeHeaderDigest H g₂ b₂, capNode16SpineRoot H s₂, Or.inl hHdr, hRootEq⟩

/-- **Header-Framed `192 B` Merkle Binding Soundness (`verifyCapNodeMerkle4_binding`):**
If two `192 B` Merkle openings for the same `slotIdx` verify against the same `expectedRoot`,
then either they agree on `(guardPrefix, bankId, leafDigest)` or they witness a 384-bit collision in `H`. -/
theorem verifyCapNodeMerkle4_binding (H : Digest384 → Digest384 → Digest384)
    (c₁ c₂ : CapNodeMerkle4Cert)
    (hSlot : c₁.slotIdx = c₂.slotIdx)
    (hRoot : c₁.expectedRoot = c₂.expectedRoot)
    (hV₁ : verifyCapNodeMerkle4 H c₁ = true)
    (hV₂ : verifyCapNodeMerkle4 H c₂ = true) :
    (c₁.guardPrefix = c₂.guardPrefix ∧ c₁.bankId = c₂.bankId ∧ c₁.leafDigest = c₂.leafDigest) ∨
      Digest384Collision H := by
  unfold verifyCapNodeMerkle4 at hV₁ hV₂
  have h1 := (digest384Eq_eq_true_iff _ _).mp hV₁
  have h2 := (digest384Eq_eq_true_iff _ _).mp hV₂
  have hTop : H (capNodeHeaderDigest H c₁.guardPrefix c₁.bankId)
      (computeCapNodeSpine4 H c₁.slotIdx c₁.leafDigest c₁.sib0 c₁.sib1 c₁.sib2 c₁.sib3) =
      H (capNodeHeaderDigest H c₂.guardPrefix c₂.bankId)
      (computeCapNodeSpine4 H c₂.slotIdx c₂.leafDigest c₂.sib0 c₂.sib1 c₂.sib2 c₂.sib3) :=
    h1.trans (hRoot.trans h2.symm)
  by_cases hHdr : capNodeHeaderDigest H c₁.guardPrefix c₁.bankId =
      capNodeHeaderDigest H c₂.guardPrefix c₂.bankId
  · by_cases hSpine :
        computeCapNodeSpine4 H c₁.slotIdx c₁.leafDigest c₁.sib0 c₁.sib1 c₁.sib2 c₁.sib3 =
        computeCapNodeSpine4 H c₂.slotIdx c₂.leafDigest c₂.sib0 c₂.sib1 c₂.sib2 c₂.sib3
    · cases capNodeHeaderDigest_binding H c₁.guardPrefix c₂.guardPrefix c₁.bankId c₂.bankId hHdr with
      | inr hCol => exact Or.inr hCol
      | inl hGB =>
        obtain ⟨hG, hB⟩ := hGB
        rw [← hSlot] at hSpine
        unfold computeCapNodeSpine4 at hSpine
        cases merkleStep384_binding H (c₁.slotIdx.val.testBit 3) _ c₁.sib3 _ c₂.sib3 hSpine with
        | inr hCol => exact Or.inr hCol
        | inl h3 =>
          cases merkleStep384_binding H (c₁.slotIdx.val.testBit 2) _ c₁.sib2 _ c₂.sib2 h3 with
          | inr hCol => exact Or.inr hCol
          | inl h2' =>
            cases merkleStep384_binding H (c₁.slotIdx.val.testBit 1) _ c₁.sib1 _ c₂.sib1 h2' with
            | inr hCol => exact Or.inr hCol
            | inl h1' =>
              cases merkleStep384_binding H (c₁.slotIdx.val.testBit 0) _ c₁.sib0 _ c₂.sib0 h1' with
              | inr hCol => exact Or.inr hCol
              | inl hLeaf => exact Or.inl ⟨hG, hB, hLeaf⟩
    · exact Or.inr ⟨capNodeHeaderDigest H c₁.guardPrefix c₁.bankId,
        computeCapNodeSpine4 H c₁.slotIdx c₁.leafDigest c₁.sib0 c₁.sib1 c₁.sib2 c₁.sib3,
        capNodeHeaderDigest H c₂.guardPrefix c₂.bankId,
        computeCapNodeSpine4 H c₂.slotIdx c₂.leafDigest c₂.sib0 c₂.sib1 c₂.sib2 c₂.sib3,
        Or.inr hSpine, hTop⟩
  · exact Or.inr ⟨capNodeHeaderDigest H c₁.guardPrefix c₁.bankId,
      computeCapNodeSpine4 H c₁.slotIdx c₁.leafDigest c₁.sib0 c₁.sib1 c₁.sib2 c₁.sib3,
      capNodeHeaderDigest H c₂.guardPrefix c₂.bankId,
      computeCapNodeSpine4 H c₂.slotIdx c₂.leafDigest c₂.sib0 c₂.sib1 c₂.sib2 c₂.sib3,
      Or.inl hHdr, hTop⟩

/-! ## 4. Real `seL4-RT` Sporadic `(budgetB, periodT, maxRefills)` `SchedCtx` & Suffix-Forwarding `admitCapCall` -/

/-- One sporadic replenishment entry `(amount, eligibleAt)` in a `SchedCtx` sliding window. -/
structure Replenishment where
  amount     : Nat
  eligibleAt : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Load-bearing sporadic real-time `seL4-RT` scheduling context `(budgetB, periodT, maxRefills, refills, band)`. -/
structure SchedCtx where
  budgetB    : Nat
  periodT    : Nat
  maxRefills : Nat
  refills    : List Replenishment
  band       : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Total budget currently tracked across all entries in a replenishment queue. -/
@[expose] def totalReplenishment : List Replenishment → Nat
  | [] => 0
  | r :: rs => r.amount + totalReplenishment rs

/-- Total currently eligible budget at wall-clock time `now`. -/
@[expose] def eligibleBudget (now : Nat) : List Replenishment → Nat
  | [] => 0
  | r :: rs =>
    (if r.eligibleAt ≤ now then r.amount else 0) + eligibleBudget now rs

/-- Current eligible head budget of `sc` at time `now`. -/
@[expose] def SchedCtx.headRefill (sc : SchedCtx) (now : Nat) : Nat :=
  eligibleBudget now sc.refills

/-- Structural sporadic-server well-formedness invariant: positive `maxRefills` & `periodT`,
bounded queue length `≤ maxRefills`, and total replenished mass `≤ budgetB`. -/
@[expose] def SchedCtxWellFormed (sc : SchedCtx) : Prop :=
  1 ≤ sc.maxRefills ∧ 1 ≤ sc.periodT ∧
  sc.refills.length ≤ sc.maxRefills ∧
  totalReplenishment sc.refills ≤ sc.budgetB

/-- Closed non-vacuous witness establishing `SchedCtxWellFormed`. -/
theorem schedCtxWellFormed_closed_witness :
    SchedCtxWellFormed ⟨100, 1000, 4, [⟨100, 0⟩], 1⟩ := by
  refine ⟨by decide, by decide, by decide, by decide⟩

/-- Coalesce an incoming replenishment into the tail entry when `maxRefills` is reached. -/
@[expose] def coalesceLastReplenishment (addAmt eligAt : Nat) :
    List Replenishment → List Replenishment
  | [] => [{ amount := addAmt, eligibleAt := eligAt }]
  | [r] => [{ amount := r.amount + addAmt, eligibleAt := Nat.max r.eligibleAt eligAt }]
  | r :: r2 :: rs => r :: coalesceLastReplenishment addAmt eligAt (r2 :: rs)

private theorem totalReplenishment_coalesceLast (addAmt eligAt : Nat) :
    (rs : List Replenishment) →
    totalReplenishment (coalesceLastReplenishment addAmt eligAt rs) =
      totalReplenishment rs + addAmt
  | [] => by simp [coalesceLastReplenishment, totalReplenishment]
  | [r] => by simp [coalesceLastReplenishment, totalReplenishment]
  | r :: r2 :: rs => by
    simp only [coalesceLastReplenishment, totalReplenishment,
      totalReplenishment_coalesceLast addAmt eligAt (r2 :: rs)]
    omega

private theorem length_coalesceLast_nonempty (addAmt eligAt : Nat) :
    (r : Replenishment) → (rs : List Replenishment) →
    (coalesceLastReplenishment addAmt eligAt (r :: rs)).length = (r :: rs).length
  | _, [] => rfl
  | _, r2 :: rs => by
    simp only [coalesceLastReplenishment, List.length_cons,
      length_coalesceLast_nonempty addAmt eligAt r2 rs]

private theorem totalReplenishment_append (xs ys : List Replenishment) :
    totalReplenishment (xs ++ ys) = totalReplenishment xs + totalReplenishment ys := by
  induction xs with
  | nil => simp [totalReplenishment]
  | cons x rest ih => simp [totalReplenishment, ih, Nat.add_assoc]

/-- Schedule a sporadic replenishment of `addAmt` at `eligibleAt`, clamping against `sc.budgetB`
and coalescing into the tail slot when `sc.refills.length ≥ sc.maxRefills`. -/
@[expose] def replenishSporadic (sc : SchedCtx) (addAmt eligibleAt : Nat) : SchedCtx :=
  let curTotal := totalReplenishment sc.refills
  let clamped := Nat.min addAmt (sc.budgetB - curTotal)
  if clamped == 0 || sc.maxRefills == 0 then
    sc
  else if sc.refills.length < sc.maxRefills then
    { sc with refills := sc.refills ++ [{ amount := clamped, eligibleAt := eligibleAt }] }
  else
    { sc with refills := coalesceLastReplenishment clamped eligibleAt sc.refills }

private theorem replenishSporadic_preserves_bounds (sc : SchedCtx) (addAmt eligAt : Nat)
    (hMax : 1 ≤ sc.maxRefills) (hLen : sc.refills.length ≤ sc.maxRefills)
    (hTot : totalReplenishment sc.refills ≤ sc.budgetB) :
    totalReplenishment (replenishSporadic sc addAmt eligAt).refills ≤ sc.budgetB ∧
    (replenishSporadic sc addAmt eligAt).refills.length ≤ sc.maxRefills := by
  unfold replenishSporadic
  dsimp only
  by_cases hSkip : (Nat.min addAmt (sc.budgetB - totalReplenishment sc.refills) == 0 || sc.maxRefills == 0) = true
  · simp only [hSkip, ↓reduceIte]
    exact ⟨hTot, hLen⟩
  · simp only [hSkip, Bool.false_eq_true, ↓reduceIte]
    by_cases hLt : sc.refills.length < sc.maxRefills
    · simp only [hLt, ↓reduceIte, totalReplenishment_append, totalReplenishment, List.length_append,
        List.length_singleton]
      have hMin : Nat.min addAmt (sc.budgetB - totalReplenishment sc.refills) ≤
          sc.budgetB - totalReplenishment sc.refills := Nat.min_le_right _ _
      omega
    · simp only [hLt, ↓reduceIte, totalReplenishment_coalesceLast]
      have hMin : Nat.min addAmt (sc.budgetB - totalReplenishment sc.refills) ≤
          sc.budgetB - totalReplenishment sc.refills := Nat.min_le_right _ _
      refine ⟨by omega, ?_⟩
      cases hRs : sc.refills with
      | nil =>
        simp only [hRs, List.length_nil] at hLt
        omega
      | cons r rest =>
        rw [length_coalesceLast_nonempty]
        rw [hRs] at hLen
        exact hLen

/-- Drain `need` units from currently eligible refills (`r.eligibleAt ≤ now`). -/
@[expose] def drainEligible (now : Nat) : Nat → List Replenishment → List Replenishment
  | 0, rs => rs
  | _, [] => []
  | need + 1, r :: rs =>
    if r.eligibleAt ≤ now then
      if need + 1 < r.amount then
        { r with amount := r.amount - (need + 1) } :: rs
      else
        drainEligible now ((need + 1) - r.amount) rs
    else
      r :: drainEligible now (need + 1) rs

private theorem drainEligible_length_le (now : Nat) :
    (rs : List Replenishment) → (need : Nat) → (drainEligible now need rs).length ≤ rs.length
  | [], 0 => Nat.le_refl 0
  | [], _ + 1 => Nat.le_refl 0
  | r :: rs, 0 => Nat.le_refl _
  | r :: rs, need + 1 => by
    unfold drainEligible
    split
    · split
      · simp
      · exact Nat.le_trans (drainEligible_length_le now rs _) (Nat.le_succ _)
    · simp only [List.length_cons]
      exact Nat.succ_le_succ (drainEligible_length_le now rs _)

private theorem drainEligible_total_le (now : Nat) :
    (rs : List Replenishment) → (need : Nat) →
    totalReplenishment (drainEligible now need rs) ≤ totalReplenishment rs
  | [], 0 => Nat.le_refl 0
  | [], _ + 1 => Nat.le_refl 0
  | r :: rs, 0 => Nat.le_refl _
  | r :: rs, need + 1 => by
    unfold drainEligible
    split
    · split
      · simp only [totalReplenishment]
        omega
      · exact Nat.le_trans (drainEligible_total_le now rs _) (by simp [totalReplenishment])
    · simp only [totalReplenishment]
      exact Nat.add_le_add_left (drainEligible_total_le now rs _) r.amount

/-- Sporadic `seL4-RT` WCET admission: drains `wcet` from refills eligible at `now` and schedules
a sporadic replenishment of `wcet` at `now + sc.periodT` (bounded by `maxRefills` and `budgetB`). -/
@[expose] def consumeWcet (sc : SchedCtx) (now wcet : Nat) : Option SchedCtx :=
  if wcet ≤ sc.headRefill now then
    let drained := drainEligible now wcet sc.refills
    some (replenishSporadic { sc with refills := drained } wcet (now + sc.periodT))
  else
    none

/-- **Sporadic Server Budget Conservation (`consumeWcet_total_Replenished_le_budgetB`):**
Consuming any admissible `wcet` preserves the sporadic-server invariants: total replenished mass
never exceeds `sc.budgetB`, queue length never exceeds `sc.maxRefills`, and `(budgetB, periodT)`
remain invariant. -/
theorem consumeWcet_total_Replenished_le_budgetB (sc sc' : SchedCtx) (now wcet : Nat)
    (hWf : SchedCtxWellFormed sc)
    (hConsume : consumeWcet sc now wcet = some sc') :
    totalReplenishment sc'.refills ≤ sc.budgetB ∧
    sc'.refills.length ≤ sc.maxRefills ∧
    SchedCtxWellFormed sc' := by
  obtain ⟨hMax, hPer, hLen, hTot⟩ := hWf
  unfold consumeWcet at hConsume
  split at hConsume
  · injection hConsume with hEq
    subst hEq
    have hDrLen : (drainEligible now wcet sc.refills).length ≤ sc.maxRefills :=
      Nat.le_trans (drainEligible_length_le now sc.refills wcet) hLen
    have hDrTot : totalReplenishment (drainEligible now wcet sc.refills) ≤ sc.budgetB :=
      Nat.le_trans (drainEligible_total_le now sc.refills wcet) hTot
    have hBounds := replenishSporadic_preserves_bounds
      { sc with refills := drainEligible now wcet sc.refills } wcet (now + sc.periodT)
      hMax hDrLen hDrTot
    have hMaxEq : (replenishSporadic { sc with refills := drainEligible now wcet sc.refills } wcet (now + sc.periodT)).maxRefills = sc.maxRefills := by
      unfold replenishSporadic; dsimp only; split
      · rfl
      · split <;> rfl
    have hPerEq : (replenishSporadic { sc with refills := drainEligible now wcet sc.refills } wcet (now + sc.periodT)).periodT = sc.periodT := by
      unfold replenishSporadic; dsimp only; split
      · rfl
      · split <;> rfl
    have hBudEq : (replenishSporadic { sc with refills := drainEligible now wcet sc.refills } wcet (now + sc.periodT)).budgetB = sc.budgetB := by
      unfold replenishSporadic; dsimp only; split
      · rfl
      · split <;> rfl
    refine ⟨hBounds.1, hBounds.2, ?_, ?_, ?_, ?_⟩
    · rw [hMaxEq]; exact hMax
    · rw [hPerEq]; exact hPer
    · rw [hMaxEq]; exact hBounds.2
    · rw [hBudEq]; exact hBounds.1
  · cases hConsume

/-- Upstream priority/band boost propagating caller demand across `SoonSlot` wait edges. -/
@[expose] def boostBand (serverSc callerSc : SchedCtx) : SchedCtx :=
  { serverSc with band := Nat.max serverSc.band callerSc.band }

theorem boostBand_monotone (serverSc callerSc : SchedCtx) :
    serverSc.band ≤ (boostBand serverSc callerSc).band ∧
    callerSc.band ≤ (boostBand serverSc callerSc).band :=
  ⟨Nat.le_max_left _ _, Nat.le_max_right _ _⟩

/-- Queued Yoneda promise-pipelined call awaiting resolution of a `.soonMount` slot. -/
structure PipelinedCall where
  interfaceVk     : Hash256
  tagIdx          : Fin 64
  reqRights       : BitVec 16
  callWcet        : Nat
  isWrite         : Bool
  remainingSuffix : List Nib
  membrane        : MembranePolicy
  seqNo           : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Outcome of capability call admission across local endpoints, remote portals, and Yoneda `.soonMount` queues. -/
inductive CapCallAdmitResult where
  | invokeEndpoint (endpointId : Nat) (remainingSuffix : List Nib)
                   (membrane : MembranePolicy) (nextSc : SchedCtx)
  | forwardRemote  (portalId : Nat) (fullRemotePath : List Nib)
                   (membrane : MembranePolicy) (nextSc : SchedCtx)
  | enqueuedSoon   (slotIdx : Nat) (expectedGen : Nat)
                   (queue : List PipelinedCall) (nextSc : SchedCtx)
  | refused
  deriving DecidableEq, Repr, Inhabited

/-- Suffix-forwarding capability admission gate checking `interfaceVk`, `wcet ≤ headRefill`,
and `membrane.allows`, and pipelining calls targeting `.soonMount` into FIFO promise queues. -/
@[expose] def admitCapCall (banks : SpaceBankTable) (nodes : Nat → Option CapNode16)
    (initMembrane : MembranePolicy) (maxHops rootId : Nat) (path : List Nib)
    (reqVk : Hash256) (tagIdx : Fin 64) (reqRights : BitVec 16)
    (callWcet : Nat) (isWrite : Bool) (now : Nat) (donatedSc : SchedCtx)
    (soonQueues : Nat → List PipelinedCall) : CapCallAdmitResult :=
  match resolveCap banks nodes initMembrane maxHops rootId path with
  | .endpoint vk epId epWcet remSuffix m =>
    let effWcet := Nat.max epWcet callWcet
    if (reqVk == vk) && m.allows tagIdx reqRights effWcet isWrite then
      match consumeWcet donatedSc now effWcet with
      | some sc' => .invokeEndpoint epId remSuffix m sc'
      | none => .refused
    else
      .refused
  | .remote portalId fullPath m =>
    if m.allows tagIdx reqRights callWcet isWrite then
      match consumeWcet donatedSc now callWcet with
      | some sc' => .forwardRemote portalId fullPath m sc'
      | none => .refused
    else
      .refused
  | .soonPipelined slotIdx expGen vk remSuffix m =>
    if (reqVk == vk) && m.allows tagIdx reqRights callWcet isWrite then
      match consumeWcet donatedSc now callWcet with
      | some sc' =>
        let q := soonQueues slotIdx
        let entry : PipelinedCall :=
          { interfaceVk     := vk
            tagIdx          := tagIdx
            reqRights       := reqRights
            callWcet        := callWcet
            isWrite         := isWrite
            remainingSuffix := remSuffix
            membrane        := m
            seqNo           := q.length }
        .enqueuedSoon slotIdx expGen (q ++ [entry]) sc'
      | none => .refused
    else
      .refused
  | .passiveData _ _ _ | .revokedBank _ | .guardMismatch | .notFound | .hopLimitExceeded =>
    .refused

/-- **Yoneda Promise Pipelining Membrane & FIFO Order Preservation
(`soonMount_pipelining_preserves_membrane_and_order`):**
Two consecutive calls routed through a `.mountStub` (with `outerMem`) into a `.soonMount`
(with `innerMem`) forward their distinct suffixes, preserve FIFO arrival ordering (`e1.seqNo < e2.seqNo`),
and satisfy BOTH `outerMem.allows` and `innerMem.allows` by transitive membrane attenuation. -/
theorem soonMount_pipelining_preserves_membrane_and_order
    (banks : SpaceBankTable) (nodes : Nat → Option CapNode16)
    (initMem outerMem innerMem : MembranePolicy)
    (hops rootId childBank subRoot slotIdx expGen : Nat)
    (vk : Hash256) (idxOuter idxInner : Nib) (suf₁ suf₂ : List Nib)
    (rootNode childNode : CapNode16)
    (tag₁ tag₂ : Fin 64) (rights₁ rights₂ : BitVec 16)
    (wcet₁ wcet₂ now : Nat) (isW₁ isW₂ : Bool)
    (sc₀ sc₁ sc₂ : SchedCtx) (q₀ : List PipelinedCall)
    (hRoot : nodes rootId = some rootNode)
    (hChild : nodes subRoot = some childNode)
    (hRootLive : isBankLive banks rootNode.bankId = true)
    (hChildBankLive : isBankLive banks childBank = true)
    (hChildNodeLive : isBankLive banks childNode.bankId = true)
    (hRootGuard : rootNode.guardPrefix = [])
    (hChildGuard : childNode.guardPrefix = [])
    (hStub : rootNode.slots idxOuter = .mountStub childBank subRoot outerMem)
    (hSoon : childNode.slots idxInner = .soonMount slotIdx expGen vk innerMem)
    (hAllow₁ : (MembranePolicy.compose (MembranePolicy.compose initMem outerMem) innerMem).allows
        tag₁ rights₁ wcet₁ isW₁ = true)
    (hAllow₂ : (MembranePolicy.compose (MembranePolicy.compose initMem outerMem) innerMem).allows
        tag₂ rights₂ wcet₂ isW₂ = true)
    (hSc₁ : consumeWcet sc₀ now wcet₁ = some sc₁)
    (hSc₂ : consumeWcet sc₁ now wcet₂ = some sc₂) :
    let mEff := MembranePolicy.compose (MembranePolicy.compose initMem outerMem) innerMem
    let queues₀ : Nat → List PipelinedCall := fun _ => q₀
    let r₁ := admitCapCall banks nodes initMem (hops + 2) rootId (idxOuter :: idxInner :: suf₁)
        vk tag₁ rights₁ wcet₁ isW₁ now sc₀ queues₀
    match r₁ with
    | .enqueuedSoon s₁ g₁ q₁ scMid =>
      let queues₁ : Nat → List PipelinedCall := fun s => if s == s₁ then q₁ else queues₀ s
      let r₂ := admitCapCall banks nodes initMem (hops + 2) rootId (idxOuter :: idxInner :: suf₂)
          vk tag₂ rights₂ wcet₂ isW₂ now scMid queues₁
      match r₂ with
      | .enqueuedSoon s₂ g₂ q₂ _ =>
        s₁ = slotIdx ∧ s₂ = slotIdx ∧ g₁ = expGen ∧ g₂ = expGen ∧
        q₂ = q₀ ++ [⟨vk, tag₁, rights₁, wcet₁, isW₁, suf₁, mEff, q₀.length⟩,
                    ⟨vk, tag₂, rights₂, wcet₂, isW₂, suf₂, mEff, q₀.length + 1⟩] ∧
        outerMem.allows tag₁ rights₁ wcet₁ isW₁ = true ∧
        innerMem.allows tag₁ rights₁ wcet₁ isW₁ = true ∧
        outerMem.allows tag₂ rights₂ wcet₂ isW₂ = true ∧
        innerMem.allows tag₂ rights₂ wcet₂ isW₂ = true
      | _ => False
    | _ => False := by
  have hRes : ∀ suf,
      resolveCap banks nodes initMem (hops + 2) rootId (idxOuter :: idxInner :: suf) =
      .soonPipelined slotIdx expGen vk suf
        (MembranePolicy.compose (MembranePolicy.compose initMem outerMem) innerMem) := by
    intro suf
    simp [resolveCap, resolveCapAux, hRoot, hRootLive, hRootGuard, stripGuardNibs, hStub,
      hChildBankLive, hChild, hChildNodeLive, hChildGuard, hSoon]
  have hAtt₁ := MembranePolicy.compose_attenuates (MembranePolicy.compose initMem outerMem) innerMem
    tag₁ rights₁ wcet₁ isW₁ hAllow₁
  have hAtt₁Outer := (MembranePolicy.compose_attenuates initMem outerMem
    tag₁ rights₁ wcet₁ isW₁ hAtt₁.1).2
  have hAtt₂ := MembranePolicy.compose_attenuates (MembranePolicy.compose initMem outerMem) innerMem
    tag₂ rights₂ wcet₂ isW₂ hAllow₂
  have hAtt₂Outer := (MembranePolicy.compose_attenuates initMem outerMem
    tag₂ rights₂ wcet₂ isW₂ hAtt₂.1).2
  dsimp only
  simp only [admitCapCall, hRes suf₁, beq_self_eq_true, hAllow₁, Bool.and_self, ↓reduceIte, hSc₁]
  simp only [hRes suf₂, beq_self_eq_true, hAllow₂, Bool.and_self, ↓reduceIte, hSc₂,
    List.length_append, List.length_singleton, List.append_assoc, List.cons_append, List.nil_append]
  exact ⟨trivial, trivial, trivial, trivial, trivial, hAtt₁Outer, hAtt₁.2, hAtt₂Outer, hAtt₂.2⟩

/-! ## 5. Unified `GenLeaseSlot(needsDrainFence : Bool)` & `DragonsNet` 3-State DMA Leases -/

/-- `DragonsNet` 3-state generational DMA lease lifecycle:
`.inFlight gen` → `.canceling gen` (software cancel requested; NIC hardware still owns DMA buffer!)
→ `.reaped gen` (hardware completion fence observed; buffer safely reclaimable). -/
inductive LeaseLifecycle where
  | inFlight  (gen : Nat)
  | canceling (gen : Nat)
  | reaped    (gen : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- Whether NIC DMA hardware may still read/write the lease's physical buffer. -/
@[expose] def leaseBufferOwnedByNic : LeaseLifecycle → Bool
  | .inFlight _  => true
  | .canceling _ => true
  | .reaped _    => false

/-- Whether the kernel/allocator may safely release or reuse the DMA buffer memory. -/
@[expose] def leaseMayReleaseBuffer : LeaseLifecycle → Bool
  | .reaped _    => true
  | .inFlight _  => false
  | .canceling _ => false

/-- Software cancel transition: moves `.inFlight gen` to `.canceling gen` without releasing memory. -/
@[expose] def cancelLease : LeaseLifecycle → Option LeaseLifecycle
  | .inFlight gen => some (.canceling gen)
  | .canceling _  => none
  | .reaped _     => none

/-- Hardware completion fence reap transition: moves `.canceling gen` to `.reaped gen` iff
the NIC hardware fence acknowledges the exact matching generation `gen`. -/
@[expose] def reapLease (hwFenceGen : Nat) : LeaseLifecycle → Option LeaseLifecycle
  | .canceling gen => if hwFenceGen == gen then some (.reaped gen) else none
  | .inFlight _    => none
  | .reaped _      => none

/-- Recycle a `.reaped gen` lease slot to `.inFlight (gen + 1)`, advancing generation to prevent ABA. -/
@[expose] def recycleReapedLease : LeaseLifecycle → Option LeaseLifecycle
  | .reaped gen  => some (.inFlight (gen + 1))
  | .inFlight _  => none
  | .canceling _ => none

/-- **DMA Use-After-Cancel Safety (`cancel_never_releases`):**
Canceling an in-flight `DragonsNet` DMA lease NEVER releases the physical buffer
(`leaseMayReleaseBuffer = false`) and leaves NIC ownership active (`leaseBufferOwnedByNic = true`)
until hardware reaping occurs. -/
theorem cancel_never_releases (st st' : LeaseLifecycle)
    (hCancel : cancelLease st = some st') :
    leaseMayReleaseBuffer st' = false ∧ leaseBufferOwnedByNic st' = true := by
  cases st with
  | inFlight g =>
    simp only [cancelLease, Option.some.injEq] at hCancel
    subst hCancel
    exact ⟨rfl, rfl⟩
  | canceling _ => cases hCancel
  | reaped _ => cases hCancel

/-- Hardware reaping strictly requires matching `hwFenceGen = gen` and produces a releasable `.reaped gen`. -/
theorem reap_requires_matching_gen (hwFenceGen gen : Nat) (st' : LeaseLifecycle)
    (hReap : reapLease hwFenceGen (.canceling gen) = some st') :
    hwFenceGen = gen ∧ st' = .reaped gen ∧ leaseMayReleaseBuffer st' = true := by
  unfold reapLease at hReap
  cases hEq : (hwFenceGen == gen) with
  | false => simp [hEq] at hReap
  | true =>
    simp only [hEq, ↓reduceIte, Option.some.injEq] at hReap
    subst hReap
    exact ⟨beq_iff_eq.mp hEq, rfl, rfl⟩

-- Re-export the canonical unified `GenLeaseSlot` automaton from `Aurora.Core.Umem` (zero duplicate struct twins).
export Aurora.Core.Umem
  (GenSlotState GenLeaseSlot genLeaseSlot_cancel_never_releases genLeaseSlot_reap_advances_gen_strictly)

/-- Projection from the unified `Aurora.Core.Umem.GenLeaseSlot` into `DragonsNet` `LeaseLifecycle`. -/
@[expose] def genLeaseSlotToLeaseLifecycle (slot : GenLeaseSlot) : Option LeaseLifecycle :=
  match slot.state with
  | .idle _      => none
  | .inFlight g  => some (.inFlight g)
  | .canceling g => some (.canceling g)

theorem genLeaseSlot_dma_cancel_never_releases (slot slot' : GenLeaseSlot) (capGen : Nat)
    (hFence : slot.needsDrainFence = true)
    (hCancel : slot.cancel capGen = some slot') :
    slot'.isReleased = false ∧
    slot'.state = .canceling slot.curGen ∧
    genLeaseSlotToLeaseLifecycle slot' = some (.canceling slot.curGen) := by
  obtain ⟨hRel, hSt, _⟩ := genLeaseSlot_cancel_never_releases slot slot' capGen hFence hCancel
  refine ⟨hRel, hSt, ?_⟩
  unfold genLeaseSlotToLeaseLifecycle
  rw [hSt]

theorem genLeaseSlot_reap_requires_matching_gen (slot slot' : GenLeaseSlot) (hwFenceGen : Nat)
    (hReap : slot.reap hwFenceGen = some slot') :
    hwFenceGen = slot.curGen ∧ slot'.isReleased = true ∧
    slot.curGen < slot'.curGen ∧ slot'.curGen = slot.curGen + 1 := by
  obtain ⟨hGen, hRel, hLt, hInc, _, _⟩ :=
    genLeaseSlot_reap_advances_gen_strictly slot slot' hwFenceGen hReap
  exact ⟨hGen, hRel, hLt, hInc⟩

/-! ## 6. Primitive 4: Honest `SoonSlot`, `DelimitedResumption`, Multi-Shot vs 1-Shot, & Coherent Migration -/

/-- Dynamic real-time cost profile pairing WCET steps (`costDynamicWcet`) with worst-case
memory-access count (`termMemAccessBound`). -/
structure DynamicWcetProfile where
  wcetSteps   : Nat
  memAccesses : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Worst-case dynamic memory-access upper bound (`memLoad`/`memStore`) folded over `Term`. -/
@[expose] def termMemAccessBound {Sig : AlgSig} {Φ : List (Ty Sig × SecrecyLabel)}
    {Δ : List (BindEntry Sig)} {pIn pOut : Nat} {ty : Ty Sig} {sec : SecrecyLabel} :
    Term Sig Φ Δ pIn pOut ty sec → Nat
  | .ret _ _ => 0
  | .letNeed _ _ _ _ body => termMemAccessBound body
  | .letPhi _ rhs body => termMemAccessBound rhs + termMemAccessBound body
  | .letPair _ _ _ _ _ _ body => termMemAccessBound body
  | .shiftCommit _ _ _ _ _ _ body => termMemAccessBound body
  | .squeezeChallenge _ _ _ body => termMemAccessBound body
  | .readReg _ _ _ body => termMemAccessBound body
  | .readPc _ _ body => termMemAccessBound body
  | .memLoad _ _ _ _ _ _ body => 1 + termMemAccessBound body
  | .memStore _ _ _ _ _ _ body => 1 + termMemAccessBound body
  | .specCapCheck _ _ _ _ onPass => termMemAccessBound onPass
  | .parCommit _ _ _ _ _ body => termMemAccessBound body
  | .gammaMux _ _ thenBr elseBr => Nat.max (termMemAccessBound thenBr) (termMemAccessBound elseBr)
  | .thetaLoop fuel _ _ step cont => fuel * termMemAccessBound step + termMemAccessBound cont
  | .bridgeCut _ _ _ _ _ _ _ _ body => termMemAccessBound body
  | .parkCut _ _ _ _ _ _ _ _ => 0
  | .fillCut _ _ _ _ _ _ _ _ body => termMemAccessBound body

/-- Compute the dynamic WCET + memory-access profile directly from `Aurora.Core.Syntax.Term`. -/
@[expose] def dynamicCostProfile {Sig : AlgSig} {Φ : List (Ty Sig × SecrecyLabel)}
    {Δ : List (BindEntry Sig)} {pIn pOut : Nat} {ty : Ty Sig} {sec : SecrecyLabel}
    (t : Term Sig Φ Δ pIn pOut ty sec) : DynamicWcetProfile :=
  { wcetSteps   := costDynamicWcet t
    memAccesses := termMemAccessBound t }

/-- Insert an unused `Φ`-binding `ins` after prefix `pre` inside a `PhiVar`. -/
@[expose] def weakenPhiVarAt {Sig : AlgSig} :
    (pre : List (Ty Sig × SecrecyLabel)) → (ins : Ty Sig × SecrecyLabel) →
    {tail : List (Ty Sig × SecrecyLabel)} → {ty : Ty Sig} → {sec : SecrecyLabel} →
    PhiVar (pre ++ tail) ty sec → PhiVar (pre ++ ins :: tail) ty sec
  | [], _, _, _, _, v => .there v
  | _ :: _, _, _, _, _, .here hSec => .here hSec
  | _ :: pre', ins, _, _, _, .there v => .there (weakenPhiVarAt pre' ins v)

/-- Insert an unused `Φ`-binding `ins` after prefix `pre` inside an `Expr`. -/
@[expose] def weakenPhiExprAt {Sig : AlgSig}
    (pre : List (Ty Sig × SecrecyLabel)) (ins : Ty Sig × SecrecyLabel)
    {tail : List (Ty Sig × SecrecyLabel)} {Δ : List (BindEntry Sig)}
    {ty : Ty Sig} {sec : SecrecyLabel} :
    Expr Sig (pre ++ tail) Δ ty sec → Expr Sig (pre ++ ins :: tail) Δ ty sec
  | .litUnit u => .litUnit u
  | .litBool b u => .litBool b u
  | .litWord v u => .litWord v u
  | .litAddr a u => .litAddr a u
  | .litCap c u => .litCap c u
  | .litAlg r x u => .litAlg r x u
  | .phiVar v u => .phiVar (weakenPhiVarAt pre ins v) u
  | .deltaVar v => .deltaVar v
  | .weakenSec hLe e => .weakenSec hLe (weakenPhiExprAt pre ins e)
  | .bvBin op sp a b => .bvBin op sp (weakenPhiExprAt pre ins a) (weakenPhiExprAt pre ins b)
  | .bvUlt sp a b => .bvUlt sp (weakenPhiExprAt pre ins a) (weakenPhiExprAt pre ins b)
  | .wordToAddr e => .wordToAddr (weakenPhiExprAt pre ins e)
  | .addrOffset off base => .addrOffset off (weakenPhiExprAt pre ins base)
  | .algNeg e => .algNeg (weakenPhiExprAt pre ins e)
  | .algScale k e => .algScale k (weakenPhiExprAt pre ins e)
  | .algBin op sp a b => .algBin op sp (weakenPhiExprAt pre ins a) (weakenPhiExprAt pre ins b)
  | .pair sp a b => .pair sp (weakenPhiExprAt pre ins a) (weakenPhiExprAt pre ins b)
  | .inl e => .inl (weakenPhiExprAt pre ins e)
  | .inr e => .inr (weakenPhiExprAt pre ins e)
  | .readCommitted e => .readCommitted (weakenPhiExprAt pre ins e)
  | .virtLift deg e => .virtLift deg (weakenPhiExprAt pre ins e)
  | .virtPullbackLin w e => .virtPullbackLin w (weakenPhiExprAt pre ins e)
  | .virtAdd sp u v => .virtAdd sp (weakenPhiExprAt pre ins u) (weakenPhiExprAt pre ins v)
  | .virtMul sp u v => .virtMul sp (weakenPhiExprAt pre ins u) (weakenPhiExprAt pre ins v)
  | .forceVirt e => .forceVirt (weakenPhiExprAt pre ins e)

@[expose] def weakenPhiRegBatchAt {Sig : AlgSig}
    (pre : List (Ty Sig × SecrecyLabel)) (ins : Ty Sig × SecrecyLabel)
    {tail : List (Ty Sig × SecrecyLabel)} :
    {Δ : List (BindEntry Sig)} →
    RegWriteBatch Sig (pre ++ tail) Δ → RegWriteBatch Sig (pre ++ ins :: tail) Δ
  | _, .nil u => .nil u
  | _, .cons regId sp val rest =>
    .cons regId sp (weakenPhiExprAt pre ins val) (weakenPhiRegBatchAt pre ins rest)

/-- Insert an unused `Φ`-binding `ins` after prefix `pre` throughout an entire `Aurora.Core.Syntax.Term`. -/
@[expose] def weakenPhiTermAt {Sig : AlgSig}
    (pre : List (Ty Sig × SecrecyLabel)) (ins : Ty Sig × SecrecyLabel)
    {tail : List (Ty Sig × SecrecyLabel)} {Δ : List (BindEntry Sig)}
    {pIn pOut : Nat} {ty : Ty Sig} {sec : SecrecyLabel} :
    Term Sig (pre ++ tail) Δ pIn pOut ty sec → Term Sig (pre ++ ins :: tail) Δ pIn pOut ty sec
  | .ret hP e => .ret hP (weakenPhiExprAt pre ins e)
  | .letNeed g hg sp rhs body =>
    .letNeed g hg sp (weakenPhiExprAt pre ins rhs) (weakenPhiTermAt pre ins body)
  | .letPhi (a := a) sp rhs body =>
    .letPhi sp (weakenPhiTermAt pre ins rhs) (weakenPhiTermAt ((a, .pub) :: pre) ins body)
  | .letPair g₁ g₂ hg₁ hg₂ sp scrut body =>
    .letPair g₁ g₂ hg₁ hg₂ sp (weakenPhiExprAt pre ins scrut) (weakenPhiTermAt pre ins body)
  | .shiftCommit holder tag g hg sp rhs body =>
    .shiftCommit holder tag g hg sp (weakenPhiExprAt pre ins rhs) (weakenPhiTermAt pre ins body)
  | .squeezeChallenge r hAdv dec body =>
    .squeezeChallenge r hAdv dec (weakenPhiTermAt ((.alg r, .pub) :: pre) ins body)
  | .readReg regId g hg body => .readReg regId g hg (weakenPhiTermAt pre ins body)
  | .readPc g hg body => .readPc g hg (weakenPhiTermAt pre ins body)
  | .memLoad space w g hg sp addr body =>
    .memLoad space w g hg sp (weakenPhiExprAt pre ins addr) (weakenPhiTermAt pre ins body)
  | .memStore space w spAV spR addr val body =>
    .memStore space w spAV spR (weakenPhiExprAt pre ins addr) (weakenPhiExprAt pre ins val)
      (weakenPhiTermAt pre ins body)
  | .specCapCheck bank req sp cap onPass =>
    .specCapCheck bank req sp (weakenPhiExprAt pre ins cap) (weakenPhiTermAt pre ins onPass)
  | .parCommit spRP spR regWrites nextPc uPc body =>
    .parCommit spRP spR (weakenPhiRegBatchAt pre ins regWrites)
      (nextPc.map (weakenPhiExprAt pre ins))
      (fun hNone => uPc (by cases nextPc <;> simp_all))
      (weakenPhiTermAt pre ins body)
  | .gammaMux sp cond thenBr elseBr =>
    .gammaMux sp (weakenPhiExprAt pre ins cond)
      (weakenPhiTermAt pre ins thenBr) (weakenPhiTermAt pre ins elseBr)
  | .thetaLoop fuel sp init step cont =>
    .thetaLoop fuel sp (weakenPhiExprAt pre ins init)
      (weakenPhiTermAt pre ins step) (weakenPhiTermAt pre ins cont)
  | .bridgeCut r₁ r₂ g₁ g₂ hg₁ hg₂ sp bits body =>
    .bridgeCut r₁ r₂ g₁ g₂ hg₁ hg₂ sp (weakenPhiExprAt pre ins bits) (weakenPhiTermAt pre ins body)
  | .parkCut slotIdx gen dTag negD expP dWords hP posW =>
    .parkCut slotIdx gen dTag negD expP dWords hP (weakenPhiExprAt pre ins posW)
  | .fillCut g₁ g₂ hg₁ hg₂ sp₁ sp₂ half plug resumeBody =>
    .fillCut g₁ g₂ hg₁ hg₂ sp₁ sp₂ (weakenPhiExprAt pre ins half) (weakenPhiExprAt pre ins plug)
      (weakenPhiTermAt pre ins resumeBody)

/-- Insert a runtime value `vIns` into `PhiEnv (pre ++ tail)` right after `pre`. -/
@[expose] def insertPhiEnvAt {Sig : AlgSig} :
    (pre : List (Ty Sig × SecrecyLabel)) → {ins : Ty Sig × SecrecyLabel} →
    {tail : List (Ty Sig × SecrecyLabel)} →
    ins.1.denote → PhiEnv (pre ++ tail) → PhiEnv (pre ++ ins :: tail)
  | [], _, _, vIns, env => .cons vIns env
  | _ :: pre', _, _, vIns, .cons v rest => .cons v (insertPhiEnvAt pre' vIns rest)

private theorem lookupPhi_weakenPhiVarAt {Sig : AlgSig} :
    (pre : List (Ty Sig × SecrecyLabel)) → (ins : Ty Sig × SecrecyLabel) →
    {tail : List (Ty Sig × SecrecyLabel)} → {ty : Ty Sig} → {sec : SecrecyLabel} →
    (vIns : ins.1.denote) → (φ : PhiEnv (pre ++ tail)) → (v : PhiVar (pre ++ tail) ty sec) →
    lookupPhi (insertPhiEnvAt pre vIns φ) (weakenPhiVarAt pre ins v) = lookupPhi φ v
  | [], _, _, _, _, _, _, _ => rfl
  | _ :: _, _, _, _, _, _, .cons _ _, .here _ => rfl
  | _ :: pre', ins, _, _, _, vIns, .cons _ rest, .there v =>
    lookupPhi_weakenPhiVarAt pre' ins vIns rest v

private theorem evalExpr_weakenPhiExprAt {Sig : AlgSig}
    (pre : List (Ty Sig × SecrecyLabel)) (ins : Ty Sig × SecrecyLabel)
    {tail : List (Ty Sig × SecrecyLabel)} {Δ : List (BindEntry Sig)}
    {ty : Ty Sig} {sec : SecrecyLabel}
    (vIns : ins.1.denote) (φ : PhiEnv (pre ++ tail)) (δ : DeltaEnv Δ)
    (e : Expr Sig (pre ++ tail) Δ ty sec) :
    evalExpr (insertPhiEnvAt pre vIns φ) δ (weakenPhiExprAt pre ins e) = evalExpr φ δ e := by
  induction e with
  | litUnit _ | litBool _ _ | litWord _ _ | litAddr _ _ | litCap _ _ | litAlg _ _ _ | deltaVar _ => rfl
  | phiVar v _ => exact lookupPhi_weakenPhiVarAt pre ins vIns φ v
  | weakenSec _ _ ih | readCommitted _ ih =>
    simp only [weakenPhiExprAt, evalExpr, ih]
  | wordToAddr _ ih | addrOffset _ _ ih | algNeg _ ih | algScale _ _ ih
  | inl _ ih | inr _ ih | virtLift _ _ ih | virtPullbackLin _ _ ih | forceVirt _ ih =>
    simp only [weakenPhiExprAt, evalExpr, ih]; rfl
  | bvBin _ sp _ _ iha ihb | bvUlt sp _ _ iha ihb | algBin _ sp _ _ iha ihb
  | pair sp _ _ iha ihb | virtAdd sp _ _ iha ihb | virtMul sp _ _ iha ihb =>
    simp only [weakenPhiExprAt, evalExpr, iha, ihb]; rfl

private theorem regWriteIds_weakenPhiRegBatchAt {Sig : AlgSig}
    (pre : List (Ty Sig × SecrecyLabel)) (ins : Ty Sig × SecrecyLabel)
    {tail : List (Ty Sig × SecrecyLabel)} :
    {Δ : List (BindEntry Sig)} → (rw : RegWriteBatch Sig (pre ++ tail) Δ) →
    regWriteIds (weakenPhiRegBatchAt pre ins rw) = regWriteIds rw
  | _, .nil _ => rfl
  | _, .cons _ _ _ rest => by
    simp only [weakenPhiRegBatchAt, regWriteIds, regWriteIds_weakenPhiRegBatchAt pre ins rest]

private theorem evalRegWriteBatch_weakenPhiRegBatchAt {Sig : AlgSig}
    (pre : List (Ty Sig × SecrecyLabel)) (ins : Ty Sig × SecrecyLabel)
    {tail : List (Ty Sig × SecrecyLabel)} (vIns : ins.1.denote) (φ : PhiEnv (pre ++ tail)) :
    {Δ : List (BindEntry Sig)} → (δ : DeltaEnv Δ) → (rw : RegWriteBatch Sig (pre ++ tail) Δ) →
    evalRegWriteBatch (insertPhiEnvAt pre vIns φ) δ (weakenPhiRegBatchAt pre ins rw) =
      evalRegWriteBatch φ δ rw
  | _, _, .nil _ => rfl
  | _, δ, .cons regId sp val rest => by
    simp only [weakenPhiRegBatchAt, evalRegWriteBatch, evalExpr_weakenPhiExprAt,
      evalRegWriteBatch_weakenPhiRegBatchAt pre ins vIns φ _ rest]

private theorem costDynamicWcet_weakenPhiTermAt {Sig : AlgSig}
    (ins : Ty Sig × SecrecyLabel) {tail : List (Ty Sig × SecrecyLabel)} :
    (pre : List (Ty Sig × SecrecyLabel)) →
    {Δ : List (BindEntry Sig)} → {pIn pOut : Nat} → {ty : Ty Sig} → {sec : SecrecyLabel} →
    (t : Term Sig (pre ++ tail) Δ pIn pOut ty sec) →
    costDynamicWcet (weakenPhiTermAt pre ins t) = costDynamicWcet t
  | pre, _, _, _, _, _, .ret _ _ => by
    simp only [weakenPhiTermAt, costDynamicWcet]
  | pre, _, _, _, _, _, .letNeed _ _ _ _ body => by
    simp only [weakenPhiTermAt, costDynamicWcet, costDynamicWcet_weakenPhiTermAt ins pre body]
  | pre, _, _, _, _, _, .letPhi (a := a) _ rhs body => by
    simp only [weakenPhiTermAt, costDynamicWcet, costDynamicWcet_weakenPhiTermAt ins pre rhs,
      costDynamicWcet_weakenPhiTermAt ins ((a, .pub) :: pre) body]
  | pre, _, _, _, _, _, .letPair _ _ _ _ _ _ body => by
    simp only [weakenPhiTermAt, costDynamicWcet, costDynamicWcet_weakenPhiTermAt ins pre body]
  | pre, _, _, _, _, _, .shiftCommit _ _ _ _ _ _ body => by
    simp only [weakenPhiTermAt, costDynamicWcet, costDynamicWcet_weakenPhiTermAt ins pre body]
  | pre, _, _, _, _, _, .squeezeChallenge r _ _ body => by
    simp only [weakenPhiTermAt, costDynamicWcet,
      costDynamicWcet_weakenPhiTermAt ins ((.alg r, .pub) :: pre) body]
  | pre, _, _, _, _, _, .readReg _ _ _ body => by
    simp only [weakenPhiTermAt, costDynamicWcet, costDynamicWcet_weakenPhiTermAt ins pre body]
  | pre, _, _, _, _, _, .readPc _ _ body => by
    simp only [weakenPhiTermAt, costDynamicWcet, costDynamicWcet_weakenPhiTermAt ins pre body]
  | pre, _, _, _, _, _, .memLoad _ _ _ _ _ _ body => by
    simp only [weakenPhiTermAt, costDynamicWcet, costDynamicWcet_weakenPhiTermAt ins pre body]
  | pre, _, _, _, _, _, .memStore _ _ _ _ _ _ body => by
    simp only [weakenPhiTermAt, costDynamicWcet, costDynamicWcet_weakenPhiTermAt ins pre body]
  | pre, _, _, _, _, _, .specCapCheck _ _ _ _ onPass => by
    simp only [weakenPhiTermAt, costDynamicWcet, costDynamicWcet_weakenPhiTermAt ins pre onPass]
  | pre, _, _, _, _, _, .parCommit _ _ rw _ _ body => by
    simp only [weakenPhiTermAt, costDynamicWcet, regWriteIds_weakenPhiRegBatchAt,
      costDynamicWcet_weakenPhiTermAt ins pre body]
  | pre, _, _, _, _, _, .gammaMux _ _ tBr eBr => by
    simp only [weakenPhiTermAt, costDynamicWcet, costDynamicWcet_weakenPhiTermAt ins pre tBr,
      costDynamicWcet_weakenPhiTermAt ins pre eBr]
  | pre, _, _, _, _, _, .thetaLoop _ _ _ step cont => by
    simp only [weakenPhiTermAt, costDynamicWcet, costDynamicWcet_weakenPhiTermAt ins pre step,
      costDynamicWcet_weakenPhiTermAt ins pre cont]
  | pre, _, _, _, _, _, .bridgeCut _ _ _ _ _ _ _ _ body => by
    simp only [weakenPhiTermAt, costDynamicWcet, costDynamicWcet_weakenPhiTermAt ins pre body]
  | pre, _, _, _, _, _, .parkCut _ _ _ _ _ _ _ _ => by
    simp only [weakenPhiTermAt, costDynamicWcet]
  | pre, _, _, _, _, _, .fillCut _ _ _ _ _ _ _ _ body => by
    simp only [weakenPhiTermAt, costDynamicWcet, costDynamicWcet_weakenPhiTermAt ins pre body]

private theorem evalSem_weakenPhiTermAt {Sig : AlgSig}
    (ins : Ty Sig × SecrecyLabel) {tail : List (Ty Sig × SecrecyLabel)} :
    (pre : List (Ty Sig × SecrecyLabel)) →
    {Δ : List (BindEntry Sig)} → {pIn pOut : Nat} → {ty : Ty Sig} → {sec : SecrecyLabel} →
    (t : Term Sig (pre ++ tail) Δ pIn pOut ty sec) →
    (vIns : ins.1.denote) → (φ : PhiEnv (pre ++ tail)) → (δ : DeltaEnv Δ) → (st : MachineState) →
    evalSem (insertPhiEnvAt pre vIns φ) δ st (weakenPhiTermAt pre ins t) = evalSem φ δ st t
  | pre, _, _, _, _, _, .ret _ e, vIns, φ, δ, st => by
    simp only [weakenPhiTermAt, evalSem, evalExpr_weakenPhiExprAt]
  | pre, _, _, _, _, _, .letNeed _ _ _ rhs body, vIns, φ, δ, st => by
    simp only [weakenPhiTermAt, evalSem, evalExpr_weakenPhiExprAt,
      evalSem_weakenPhiTermAt ins pre body vIns φ]
  | pre, _, _, _, _, _, .letPhi (a := a) sp rhs body, vIns, φ, δ, st => by
    simp only [weakenPhiTermAt, evalSem, evalSem_weakenPhiTermAt ins pre rhs vIns φ]
    cases hOut : (evalSem φ (splitDeltaEnv sp δ).1 st rhs).1 with
    | trapped _ _ => rfl
    | ok v stMid =>
      dsimp only
      have hRec := evalSem_weakenPhiTermAt ins ((a, .pub) :: pre) body vIns
        (PhiEnv.cons (ty := a) (sec := .pub) v φ) (splitDeltaEnv sp δ).2 stMid
      change evalSem (PhiEnv.cons v (insertPhiEnvAt pre vIns φ)) (splitDeltaEnv sp δ).2 stMid
        (weakenPhiTermAt ((a, .pub) :: pre) ins body) = _ at hRec
      rw [hRec]
  | pre, _, _, _, _, _, .letPair _ _ _ _ _ _ body, vIns, φ, δ, st => by
    simp only [weakenPhiTermAt, evalSem, evalExpr_weakenPhiExprAt,
      evalSem_weakenPhiTermAt ins pre body vIns φ]
  | pre, _, _, _, _, _, .shiftCommit _ _ _ _ _ _ body, vIns, φ, δ, st => by
    simp only [weakenPhiTermAt, evalSem, evalExpr_weakenPhiExprAt,
      evalSem_weakenPhiTermAt ins pre body vIns φ]
  | pre, _, _, _, _, _, .squeezeChallenge r _ _ body, vIns, φ, δ, st => by
    simp only [weakenPhiTermAt, evalSem]
    let k := Sig.challengeWords r
    let ws := squeezeWords st.sponge st.transcript st.squeezeCursor k
    let ch : (Ty.alg r).denote := Sig.decodeChallengeWords r ws
    let st' : MachineState :=
      { st with
        transcript := st.transcript ++ (squeezeDomainMarker st.squeezeCursor :: ws)
        squeezeCursor := st.squeezeCursor + k }
    have hRec := evalSem_weakenPhiTermAt ins ((.alg r, .pub) :: pre) body vIns
      (PhiEnv.cons (ty := .alg r) (sec := .pub) ch φ) δ st'
    change evalSem (PhiEnv.cons (ty := .alg r) (sec := .pub) ch (insertPhiEnvAt pre vIns φ)) δ st'
      (weakenPhiTermAt ((.alg r, .pub) :: pre) ins body) = _ at hRec
    dsimp only [st', ch, ws, k] at hRec
    rw [hRec]
  | pre, _, _, _, _, _, .readReg _ _ _ body, vIns, φ, δ, st => by
    simp only [weakenPhiTermAt, evalSem, evalSem_weakenPhiTermAt ins pre body vIns φ]
  | pre, _, _, _, _, _, .readPc _ _ body, vIns, φ, δ, st => by
    simp only [weakenPhiTermAt, evalSem, evalSem_weakenPhiTermAt ins pre body vIns φ]
  | pre, _, _, _, _, _, .memLoad _ _ _ _ _ _ body, vIns, φ, δ, st => by
    simp only [weakenPhiTermAt, evalSem, evalExpr_weakenPhiExprAt,
      evalSem_weakenPhiTermAt ins pre body vIns φ]
  | pre, _, _, _, _, _, .memStore _ _ _ _ _ _ body, vIns, φ, δ, st => by
    simp only [weakenPhiTermAt, evalSem, evalExpr_weakenPhiExprAt,
      evalSem_weakenPhiTermAt ins pre body vIns φ]
  | pre, _, _, _, _, _, .specCapCheck _ _ _ _ onPass, vIns, φ, δ, st => by
    simp only [weakenPhiTermAt, evalSem, evalExpr_weakenPhiExprAt,
      evalSem_weakenPhiTermAt ins pre onPass vIns φ]
  | pre, _, _, _, _, _, .parCommit _ _ regWrites nextPc _ body, vIns, φ, δ, st => by
    simp only [weakenPhiTermAt, evalSem, regWriteIds_weakenPhiRegBatchAt,
      evalRegWriteBatch_weakenPhiRegBatchAt, evalSem_weakenPhiTermAt ins pre body vIns φ]
    cases nextPc with
    | none => rfl
    | some pcExpr => simp only [Option.map, evalExpr_weakenPhiExprAt]
  | pre, _, _, _, _, _, .gammaMux sp cond thenBr elseBr, vIns, φ, δ, st => by
    simp only [weakenPhiTermAt, evalSem,
      evalSem_weakenPhiTermAt ins pre thenBr vIns φ,
      evalSem_weakenPhiTermAt ins pre elseBr vIns φ]
    rw [evalExpr_weakenPhiExprAt pre ins vIns φ (splitDeltaEnv sp δ).1 cond]
  | pre, _, _, _, _, _, .thetaLoop fuel sp _ step cont, vIns, φ, δ, st => by
    simp only [weakenPhiTermAt, evalSem, evalExpr_weakenPhiExprAt]
    have hStepEq :
        (fun acc curSt =>
          evalSem (insertPhiEnvAt pre vIns φ) (.cons (mkEntryVal .lin acc) .nil) curSt (weakenPhiTermAt pre ins step)) =
        (fun acc curSt =>
          evalSem φ (.cons (mkEntryVal .lin acc) .nil) curSt step) := by
      funext acc curSt; exact evalSem_weakenPhiTermAt ins pre step vIns φ _ curSt
    have hContEq :
        (fun doneVal sDone =>
          evalSem (insertPhiEnvAt pre vIns φ) (.cons (mkEntryVal .lin doneVal) (splitDeltaEnv sp δ).2) sDone (weakenPhiTermAt pre ins cont)) =
        (fun doneVal sDone =>
          evalSem φ (.cons (mkEntryVal .lin doneVal) (splitDeltaEnv sp δ).2) sDone cont) := by
      funext doneVal sDone; exact evalSem_weakenPhiTermAt ins pre cont vIns φ _ sDone
    rw [hStepEq, hContEq]
  | pre, _, _, _, _, _, .bridgeCut _ _ _ _ _ _ _ _ body, vIns, φ, δ, st => by
    simp only [weakenPhiTermAt, evalSem, evalExpr_weakenPhiExprAt,
      evalSem_weakenPhiTermAt ins pre body vIns φ]
  | pre, _, _, _, _, _, .parkCut _ _ _ _ _ _ _ _, vIns, φ, δ, st => by
    simp only [weakenPhiTermAt, evalSem, evalExpr_weakenPhiExprAt]
  | pre, _, _, _, _, _, .fillCut _ _ _ _ _ _ _ _ resumeBody, vIns, φ, δ, st => by
    simp only [weakenPhiTermAt, evalSem, evalExpr_weakenPhiExprAt,
      evalSem_weakenPhiTermAt ins pre resumeBody vIns φ]

/-- Suspended delimited continuation parked in a caller-owned `SoonSlot(slotIdx, gen)`,
represented with **zero host closures** as a first-order syntactic `Aurora.Core.Syntax.Term`
continuation (`resumeTerm`) plus `abortState` and `hasDmaInFlight` drain-fence flag. -/
structure DelimitedResumption (Sig : AlgSig) (Φ : List (Ty Sig × SecrecyLabel))
    (pIn pOut : Nat) (stateTy payloadTy : Ty Sig) where
  slotIdx            : Nat
  gen                : Nat
  ownerBank          : Nat
  continuationBudget : Nat
  hasDmaInFlight     : Bool
  pReleased          : UmemView
  pHeld              : UmemView
  resumeTerm         : Term Sig ((payloadTy, .pub) :: Φ) [] pIn pOut stateTy .pub
  abortState         : stateTy.denote

/-- Exact `SkewRig` resource grade of a captured continuation footprint `pHeld`:
- `hasExcl pHeld = false` $\implies$ duplicable `.omega` (`!Resumption`, multi-shot replay);
- `hasExcl pHeld = true` $\implies$ exact-once `.linExact` (non-droppable, 1-shot elimination). -/
@[expose] def resumptionGrade (pHeld : UmemView) : FIPGrade :=
  if hasExcl pHeld then .linExact else .omega

/-- **`pcmCore` Multi-Shot Characterization (`resumptionGrade_pcmCore_omega`):**
Restricting held continuation state to `pcmCore v` guarantees `.omega` multi-shot duplicability,
whereas any exclusive leaf forces `.linExact` exact-once elimination. -/
theorem resumptionGrade_pcmCore_omega (v : UmemView) (k : ExclKind) :
    resumptionGrade (pcmCore v) = .omega ∧
    resumptionGrade (.exclLeaf k) = .linExact := by
  have hNoExcl : hasExcl (pcmCore v) = false :=
    (pcmCore_eq_self_iff_no_excl (pcmCore v)).mp (pcmCore_idem v)
  simp [resumptionGrade, hNoExcl, hasExcl]

/-- Per-slot generational table entry in the kernel `SoonSlot` arena, wired directly to
`Aurora.Core.Umem.GenLeaseSlot`. -/
structure SoonSlotCell (Sig : AlgSig) (Φ : List (Ty Sig × SecrecyLabel))
    (pIn pOut : Nat) (stateTy payloadTy : Ty Sig) where
  lease   : GenLeaseSlot
  pending : Option (DelimitedResumption Sig Φ pIn pOut stateTy payloadTy)

inductive SlotOpResult (Sig : AlgSig) (Φ : List (Ty Sig × SecrecyLabel))
    (pIn pOut : Nat) (stateTy payloadTy : Ty Sig) where
  | ok             (nextSlot : SoonSlotCell Sig Φ pIn pOut stateTy payloadTy)
                   (outState : stateTy.denote) (stAfter : MachineState) (obs : StepObs)
  | trapped        (nextSlot : SoonSlotCell Sig Φ pIn pOut stateTy payloadTy)
                   (reason : TrapReason) (stAfter : MachineState) (obs : StepObs)
  | cancelingDrain (nextSlot : SoonSlotCell Sig Φ pIn pOut stateTy payloadTy)
  | staleGeneration
  | emptySlot
  | bankRevoked
  | missingContinuationBudget

/-- Park a first-order syntactic continuation into an idle `SoonSlot` at `slot.lease.curGen`, enforcing:
1. `slot.pending.isNone` and `slot.lease.isReleased` (never overwrites an in-flight/draining slot);
2. `isBankLive banks ownerBank = true` (owner bank liveness on `pHeld`);
3. `contBudget > 0` AND `(dynamicCostProfile resumeTerm).wcetSteps ≤ contBudget`;
4. `SplitView pReleased pHeld pTotal` spatial decomposition. -/
@[expose] def parkSoonSlot {Sig : AlgSig} {Φ : List (Ty Sig × SecrecyLabel)}
    {pIn pOut : Nat} {stateTy payloadTy : Ty Sig}
    (banks : SpaceBankTable)
    (slot : SoonSlotCell Sig Φ pIn pOut stateTy payloadTy)
    (slotIdx ownerBank contBudget : Nat) (hasDmaInFlight : Bool)
    (pRel pHeld pTot : UmemView) (_hSplit : SplitView pRel pHeld pTot)
    (resumeTerm : Term Sig ((payloadTy, .pub) :: Φ) [] pIn pOut stateTy .pub)
    (abortState : stateTy.denote) :
    Option (SoonSlotCell Sig Φ pIn pOut stateTy payloadTy × Nat) :=
  if slot.pending.isSome || !(isBankLive banks ownerBank) || contBudget == 0 ||
     decide (contBudget < (dynamicCostProfile resumeTerm).wcetSteps) then
    none
  else
    match slot.lease.acquire with
    | none => none
    | some (acqLease, gen) =>
      let r : DelimitedResumption Sig Φ pIn pOut stateTy payloadTy :=
        { slotIdx            := slotIdx
          gen                := gen
          ownerBank          := ownerBank
          continuationBudget := contBudget
          hasDmaInFlight     := hasDmaInFlight
          pReleased          := pRel
          pHeld              := pHeld
          resumeTerm         := resumeTerm
          abortState         := abortState }
      some ({ lease := { acqLease with needsDrainFence := hasDmaInFlight }, pending := some r }, gen)

/-- Resume a parked `SoonSlot` via reply `payload`:
- Checks `capGen == slot.lease.curGen`, `isBankLive banks r.ownerBank`, `r.continuationBudget > 0`, and
  `(dynamicCostProfile r.resumeTerm).wcetSteps ≤ r.continuationBudget`;
- Binds `st.meter := r.continuationBudget` before executing `evalSem`;
- For `.omega` (`!Resumption`, `hasExcl r.pHeld = false`), preserves `slot` for multi-shot replay;
- For `.linExact` (`hasExcl r.pHeld = true`), completes `slot.lease` to `.idle (gen + 1)`. -/
@[expose] def resumeSoonSlot {Sig : AlgSig} {Φ : List (Ty Sig × SecrecyLabel)}
    {pIn pOut : Nat} {stateTy payloadTy : Ty Sig}
    (banks : SpaceBankTable)
    (slot : SoonSlotCell Sig Φ pIn pOut stateTy payloadTy)
    (capGen : Nat) (payload : payloadTy.denote)
    (φ : PhiEnv Φ) (st : MachineState) :
    SlotOpResult Sig Φ pIn pOut stateTy payloadTy :=
  if capGen != slot.lease.curGen then
    .staleGeneration
  else
    match slot.pending with
    | none => .emptySlot
    | some r =>
      if !(isBankLive banks r.ownerBank) then
        .bankRevoked
      else if r.continuationBudget == 0 ||
              decide (r.continuationBudget < (dynamicCostProfile r.resumeTerm).wcetSteps) then
        .missingContinuationBudget
      else
        let nextSlot : SoonSlotCell Sig Φ pIn pOut stateTy payloadTy :=
          if resumptionGrade r.pHeld == .omega then
            slot
          else
            match slot.lease.complete capGen with
            | some doneLease => { lease := doneLease, pending := none }
            | none =>
              { lease := { slot.lease with state := .idle (slot.lease.curGen + 1) }, pending := none }
        let stMetered : MachineState := { st with meter := r.continuationBudget }
        let (out, obs) :=
          evalSem (PhiEnv.cons (ty := payloadTy) (sec := .pub) payload φ) .nil stMetered r.resumeTerm
        match out with
        | .ok outState stAfter => .ok nextSlot outState stAfter obs
        | .trapped reason stAfter => .trapped nextSlot reason stAfter obs

/-- Abort a parked `SoonSlot` via timeout or revocation, delegating directly to
`Aurora.Core.Umem.GenLeaseSlot.cancel`:
when `r.hasDmaInFlight = true` (`needsDrainFence = true`), transitions strictly through
`.canceling g` (`isReleased = false`) without prematurely freeing the DMA buffer; otherwise
releases immediately to `.idle (g + 1)`. -/
@[expose] def abortSoonSlot {Sig : AlgSig} {Φ : List (Ty Sig × SecrecyLabel)}
    {pIn pOut : Nat} {stateTy payloadTy : Ty Sig}
    (slot : SoonSlotCell Sig Φ pIn pOut stateTy payloadTy)
    (capGen : Nat) (st : MachineState) :
    SlotOpResult Sig Φ pIn pOut stateTy payloadTy :=
  if capGen != slot.lease.curGen then
    .staleGeneration
  else
    match slot.pending with
    | none => .emptySlot
    | some r =>
      let effLease : GenLeaseSlot := { slot.lease with needsDrainFence := r.hasDmaInFlight }
      match effLease.cancel capGen with
      | none => .staleGeneration
      | some nextLease =>
        if nextLease.isReleased then
          .ok { lease := nextLease, pending := none } r.abortState st StepObs.empty
        else
          .cancelingDrain { lease := nextLease, pending := none }

/-- Reap a `.canceling` `SoonSlot` once hardware confirms fence generation `hwFenceGen`,
delegating directly to `Aurora.Core.Umem.GenLeaseSlot.reap`. -/
@[expose] def reapSoonSlotDrain {Sig : AlgSig} {Φ : List (Ty Sig × SecrecyLabel)}
    {pIn pOut : Nat} {stateTy payloadTy : Ty Sig}
    (slot : SoonSlotCell Sig Φ pIn pOut stateTy payloadTy)
    (hwFenceGen : Nat) : Option (SoonSlotCell Sig Φ pIn pOut stateTy payloadTy) :=
  (slot.lease.reap hwFenceGen).map fun nextLease => { lease := nextLease, pending := none }

/-- **DMA Drain-Fence Safety on `SoonSlot` Abort (`soonSlot_abort_dma_enters_cancelingDrain`):**
Aborting a parked `SoonSlot` with `hasDmaInFlight = true` delegates to `GenLeaseSlot.cancel`,
never releases the DMA buffer (`isReleased = false`), and enters `.canceling g` awaiting hardware reap. -/
theorem soonSlot_abort_dma_enters_cancelingDrain {Sig : AlgSig} {Φ : List (Ty Sig × SecrecyLabel)}
    {pIn pOut : Nat} {stateTy payloadTy : Ty Sig}
    (g : Nat) (r : DelimitedResumption Sig Φ pIn pOut stateTy payloadTy)
    (hDma : r.hasDmaInFlight = true) (st : MachineState) :
    let liveSlot : SoonSlotCell Sig Φ pIn pOut stateTy payloadTy :=
      { lease := { needsDrainFence := true, state := .inFlight g }, pending := some r }
    abortSoonSlot liveSlot g st =
      .cancelingDrain { lease := { needsDrainFence := true, state := .canceling g }, pending := none } := by
  simp [abortSoonSlot, GenLeaseSlot.curGen, GenLeaseSlot.cancel, GenLeaseSlot.isReleased, hDma]

/-- **Multi-Shot Persistent `!Resumption` Replay (`resumeSoonSlot_omega_multishot`):**
When `resumptionGrade r.pHeld = .omega` (`hasExcl r.pHeld = false`), `resumeSoonSlot` keeps the
slot live at the same generation `g`, permitting repeated multi-shot invocations at `g`. -/
theorem resumeSoonSlot_omega_multishot {Sig : AlgSig} {Φ : List (Ty Sig × SecrecyLabel)}
    {pIn pOut : Nat} {stateTy payloadTy : Ty Sig}
    (banks : SpaceBankTable) (g : Nat)
    (r : DelimitedResumption Sig Φ pIn pOut stateTy payloadTy)
    (hLive : isBankLive banks r.ownerBank = true)
    (hBudgetPos : (r.continuationBudget == 0) = false)
    (hWcetOk : (dynamicCostProfile r.resumeTerm).wcetSteps ≤ r.continuationBudget)
    (hOmega : resumptionGrade r.pHeld = .omega)
    (p₁ p₂ : payloadTy.denote) (φ : PhiEnv Φ) (st : MachineState) :
    let liveSlot : SoonSlotCell Sig Φ pIn pOut stateTy payloadTy :=
      { lease := { needsDrainFence := r.hasDmaInFlight, state := .inFlight g }, pending := some r }
    match resumeSoonSlot banks liveSlot g p₁ φ st with
    | .ok postSlot _ stAfter _ =>
      postSlot = liveSlot ∧
      (match resumeSoonSlot banks postSlot g p₂ φ stAfter with
       | .ok _ _ _ _ | .trapped _ _ _ _ => True
       | _ => False)
    | .trapped postSlot _ stAfter _ =>
      postSlot = liveSlot ∧
      (match resumeSoonSlot banks postSlot g p₂ φ stAfter with
       | .ok _ _ _ _ | .trapped _ _ _ _ => True
       | _ => False)
    | _ => False := by
  have hNotLt : decide (r.continuationBudget < (dynamicCostProfile r.resumeTerm).wcetSteps) = false := by
    simp only [decide_eq_false_iff_not]; omega
  dsimp only
  simp only [resumeSoonSlot, GenLeaseSlot.curGen, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
    hLive, Bool.not_true, hBudgetPos, hNotLt, Bool.or_self, hOmega, beq_self_eq_true]
  cases (evalSem (PhiEnv.cons p₁ φ) .nil { st with meter := r.continuationBudget } r.resumeTerm).1 with
  | ok _ st1 =>
    refine ⟨rfl, ?_⟩
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
      hLive, Bool.not_true, hBudgetPos, hNotLt, Bool.or_self, hOmega, beq_self_eq_true]
    cases (evalSem (PhiEnv.cons p₂ φ) .nil { st1 with meter := r.continuationBudget } r.resumeTerm).1 <;> trivial
  | trapped _ st1 =>
    refine ⟨rfl, ?_⟩
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
      hLive, Bool.not_true, hBudgetPos, hNotLt, Bool.or_self, hOmega, beq_self_eq_true]
    cases (evalSem (PhiEnv.cons p₂ φ) .nil { st1 with meter := r.continuationBudget } r.resumeTerm).1 <;> trivial

/-- **1-Shot Generational Single-Elimination Safety (`soonSlot_stale_gen_rejected`):**
When `resumptionGrade r.pHeld = .linExact` (`hasExcl r.pHeld = true`), once `resumeSoonSlot`
eliminates `liveSlot` at generation `g`, any second attempt at `g` (resume OR abort) is
unconditionally rejected with `.staleGeneration`. -/
theorem soonSlot_stale_gen_rejected {Sig : AlgSig} {Φ : List (Ty Sig × SecrecyLabel)}
    {pIn pOut : Nat} {stateTy payloadTy : Ty Sig}
    (banks : SpaceBankTable) (g : Nat)
    (r : DelimitedResumption Sig Φ pIn pOut stateTy payloadTy)
    (hLive : isBankLive banks r.ownerBank = true)
    (hBudgetPos : (r.continuationBudget == 0) = false)
    (hWcetOk : (dynamicCostProfile r.resumeTerm).wcetSteps ≤ r.continuationBudget)
    (hLin : resumptionGrade r.pHeld = .linExact)
    (p₁ p₂ : payloadTy.denote) (φ : PhiEnv Φ) (st : MachineState) :
    let liveSlot : SoonSlotCell Sig Φ pIn pOut stateTy payloadTy :=
      { lease := { needsDrainFence := r.hasDmaInFlight, state := .inFlight g }, pending := some r }
    match resumeSoonSlot banks liveSlot g p₁ φ st with
    | .ok postSlot _ stAfter _ =>
      (match resumeSoonSlot banks postSlot g p₂ φ stAfter with | .staleGeneration => True | _ => False) ∧
      (match abortSoonSlot postSlot g stAfter with | .staleGeneration => True | _ => False)
    | .trapped postSlot _ stAfter _ =>
      (match resumeSoonSlot banks postSlot g p₂ φ stAfter with | .staleGeneration => True | _ => False) ∧
      (match abortSoonSlot postSlot g stAfter with | .staleGeneration => True | _ => False)
    | _ => False := by
  have hNe : (g != g + 1) = true := by
    simp only [bne_iff_ne]
    exact Nat.ne_of_lt (Nat.lt_succ_self g)
  have hNotLt : decide (r.continuationBudget < (dynamicCostProfile r.resumeTerm).wcetSteps) = false := by
    simp only [decide_eq_false_iff_not]; omega
  have hNotOmega : (resumptionGrade r.pHeld == .omega) = false := by
    rw [hLin]; rfl
  dsimp only
  simp only [resumeSoonSlot, GenLeaseSlot.curGen, GenLeaseSlot.complete, bne_self_eq_false,
    beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
    hLive, Bool.not_true, hBudgetPos, hNotLt, Bool.or_self, hNotOmega]
  cases (evalSem (PhiEnv.cons p₁ φ) .nil { st with meter := r.continuationBudget } r.resumeTerm).1 with
  | ok _ _ => simp [abortSoonSlot, GenLeaseSlot.curGen, hNe]
  | trapped _ _ => simp [abortSoonSlot, GenLeaseSlot.curGen, hNe]

/-- First-order syntactic migration adapter upgrading a parked `DelimitedResumption` across a
live `RatchetGate` code transition via syntactic `Term`s (zero host closures!), carrying:
- `abort_coherent`: proved coherence between `pushAbortExpr` and `pushState`;
- `adapterWcetSlack` & `slack_sufficient`: WCET slack bound guaranteeing migrated resumptions stay
  within `continuationBudget`. -/
structure SyntacticMigrationAdapter (Sig : AlgSig) (Φ : List (Ty Sig × SecrecyLabel))
    (pIn pOut : Nat) (oldStateTy newStateTy oldPayloadTy newPayloadTy : Ty Sig) where
  pullPayload      : Term Sig ((newPayloadTy, .pub) :: Φ) [] pIn pIn oldPayloadTy .pub
  pushState        : Term Sig ((oldStateTy, .pub) :: Φ) [] pOut pOut newStateTy .pub
  pushAbortExpr    : Expr Sig [] [⟨oldStateTy, .lin, .pub⟩] newStateTy .pub
  abort_coherent   : ∀ (v : oldStateTy.denote) (φ : PhiEnv Φ) (st : MachineState),
                       (evalSem (PhiEnv.cons (ty := oldStateTy) (sec := .pub) v φ) .nil st pushState).1 =
                         .ok (evalExpr .nil (.cons (mkEntryVal (ty := oldStateTy) (sec := .pub) .lin v) .nil)
                               pushAbortExpr) st
  adapterWcetSlack : Nat
  slack_sufficient : costDynamicWcet pullPayload + costDynamicWcet pushState ≤ adapterWcetSlack

/-- WCET-checked first-order syntactic continuation migration lens ($\mathsf{Resp}_{\text{old}} \multimap_L \mathsf{Resp}_{\text{new}}$):
refuses migration if `costDynamicWcet r.resumeTerm + adapter.adapterWcetSlack > r.continuationBudget`,
and otherwise composes `pullPayload`, `r.resumeTerm`, and `pushState` via `Term.letPhi` and
`weakenPhiTermAt`, preserving slot, generation, budget, DMA flag, and `SkewRig` footprint grade. -/
@[expose] def migrateResumption {Sig : AlgSig} {Φ : List (Ty Sig × SecrecyLabel)}
    {pIn pOut : Nat} {oldStateTy newStateTy oldPayloadTy newPayloadTy : Ty Sig}
    (adapter : SyntacticMigrationAdapter Sig Φ pIn pOut oldStateTy newStateTy oldPayloadTy newPayloadTy)
    (r : DelimitedResumption Sig Φ pIn pOut oldStateTy oldPayloadTy) :
    Option (DelimitedResumption Sig Φ pIn pOut newStateTy newPayloadTy) :=
  if decide (costDynamicWcet r.resumeTerm + adapter.adapterWcetSlack ≤ r.continuationBudget) then
    let rWeak := weakenPhiTermAt [(oldPayloadTy, .pub)] (newPayloadTy, .pub) r.resumeTerm
    let pushWeak :=
      weakenPhiTermAt [(oldStateTy, .pub)] (oldPayloadTy, .pub)
        (weakenPhiTermAt [(oldStateTy, .pub)] (newPayloadTy, .pub) adapter.pushState)
    some
      { slotIdx            := r.slotIdx
        gen                := r.gen
        ownerBank          := r.ownerBank
        continuationBudget := r.continuationBudget
        hasDmaInFlight     := r.hasDmaInFlight
        pReleased          := r.pReleased
        pHeld              := r.pHeld
        resumeTerm         := .letPhi .nil adapter.pullPayload (.letPhi .nil rWeak pushWeak)
        abortState         :=
          evalExpr .nil (.cons (mkEntryVal (ty := oldStateTy) (sec := .pub) .lin r.abortState) .nil)
            adapter.pushAbortExpr }
  else
    none

/-- **Migration Grade, Generation, & WCET Budget Preservation (`migrateResumption_preserves_grade_and_gen`):**
Every admitted `migrateResumption` preserves `resumptionGrade`, `slotIdx`, `gen`, `continuationBudget`,
`hasDmaInFlight`, AND proves `(dynamicCostProfile r'.resumeTerm).wcetSteps ≤ r'.continuationBudget`. -/
theorem migrateResumption_preserves_grade_and_gen
    {Sig : AlgSig} {Φ : List (Ty Sig × SecrecyLabel)}
    {pIn pOut : Nat} {oldStateTy newStateTy oldPayloadTy newPayloadTy : Ty Sig}
    (adapter : SyntacticMigrationAdapter Sig Φ pIn pOut oldStateTy newStateTy oldPayloadTy newPayloadTy)
    (r : DelimitedResumption Sig Φ pIn pOut oldStateTy oldPayloadTy)
    (r' : DelimitedResumption Sig Φ pIn pOut newStateTy newPayloadTy)
    (hMig : migrateResumption adapter r = some r') :
    resumptionGrade r'.pHeld = resumptionGrade r.pHeld ∧
    r'.slotIdx = r.slotIdx ∧
    r'.gen = r.gen ∧
    r'.continuationBudget = r.continuationBudget ∧
    (dynamicCostProfile r'.resumeTerm).wcetSteps ≤ r'.continuationBudget := by
  unfold migrateResumption at hMig
  split at hMig
  · rename_i hSlack
    have hSlackLe : costDynamicWcet r.resumeTerm + adapter.adapterWcetSlack ≤ r.continuationBudget :=
      of_decide_eq_true hSlack
    injection hMig with hEq
    subst hEq
    refine ⟨rfl, rfl, rfl, rfl, ?_⟩
    simp only [dynamicCostProfile, costDynamicWcet,
      costDynamicWcet_weakenPhiTermAt (newPayloadTy, .pub) [(oldPayloadTy, .pub)] r.resumeTerm,
      costDynamicWcet_weakenPhiTermAt (oldPayloadTy, .pub) [(oldStateTy, .pub)],
      costDynamicWcet_weakenPhiTermAt (newPayloadTy, .pub) [(oldStateTy, .pub)]]
    have hSuf := adapter.slack_sufficient
    omega
  · cases hMig

/-- **Syntactic Migration Semantic & Abort-Coherence Correctness (`migrateResumption_eval_sound`):**
Executing a migrated `DelimitedResumption`'s syntactic `resumeTerm` under `evalSem` composes
`adapter.pullPayload`, `r.resumeTerm`, and `adapter.pushState` sequentially with exact state
threading, AND `r'.abortState` agrees with executing `adapter.pushState` on `r.abortState`. -/
theorem migrateResumption_eval_sound
    {Sig : AlgSig} {Φ : List (Ty Sig × SecrecyLabel)}
    {pIn pOut : Nat} {oldStateTy newStateTy oldPayloadTy newPayloadTy : Ty Sig}
    (adapter : SyntacticMigrationAdapter Sig Φ pIn pOut oldStateTy newStateTy oldPayloadTy newPayloadTy)
    (r : DelimitedResumption Sig Φ pIn pOut oldStateTy oldPayloadTy)
    (r' : DelimitedResumption Sig Φ pIn pOut newStateTy newPayloadTy)
    (hMig : migrateResumption adapter r = some r')
    (newPay : newPayloadTy.denote) (oldPay : oldPayloadTy.denote)
    (oldStVal : oldStateTy.denote) (newStVal : newStateTy.denote)
    (φ : PhiEnv Φ) (st0 st1 st2 st3 : MachineState) (obs1 obs2 obs3 : StepObs)
    (hPull : evalSem (PhiEnv.cons newPay φ) .nil st0 adapter.pullPayload = (.ok oldPay st1, obs1))
    (hOrig : evalSem (PhiEnv.cons oldPay φ) .nil st1 r.resumeTerm = (.ok oldStVal st2, obs2))
    (hPush : evalSem (PhiEnv.cons oldStVal φ) .nil st2 adapter.pushState = (.ok newStVal st3, obs3)) :
    (evalSem (PhiEnv.cons newPay φ) .nil st0 r'.resumeTerm).1 = .ok newStVal st3 ∧
    (evalSem (PhiEnv.cons r.abortState φ) .nil st0 adapter.pushState).1 = .ok r'.abortState st0 := by
  unfold migrateResumption at hMig
  split at hMig
  · injection hMig with hEq
    subst hEq
    constructor
    · dsimp only [evalSem, splitDeltaEnv]
      rw [hPull]
      dsimp only
      have h1 := evalSem_weakenPhiTermAt (newPayloadTy, .pub) [(oldPayloadTy, .pub)] r.resumeTerm newPay (PhiEnv.cons oldPay φ) .nil st1
      change evalSem (PhiEnv.cons oldPay (PhiEnv.cons newPay φ)) .nil st1 _ = _ at h1
      rw [h1, hOrig]
      dsimp only
      have h2 := evalSem_weakenPhiTermAt (oldPayloadTy, .pub) [(oldStateTy, .pub)]
        (weakenPhiTermAt [(oldStateTy, .pub)] (newPayloadTy, .pub) adapter.pushState)
        oldPay (PhiEnv.cons oldStVal (PhiEnv.cons newPay φ)) .nil st2
      have h3 := evalSem_weakenPhiTermAt (newPayloadTy, .pub) [(oldStateTy, .pub)]
        adapter.pushState newPay (PhiEnv.cons oldStVal φ) .nil st2
      change evalSem (PhiEnv.cons oldStVal (PhiEnv.cons oldPay (PhiEnv.cons newPay φ))) .nil st2 _ = _ at h2
      change evalSem (PhiEnv.cons oldStVal (PhiEnv.cons newPay φ)) .nil st2 _ = _ at h3
      rw [h2, h3, hPush]
    · exact adapter.abort_coherent r.abortState φ st0
  · cases hMig

/-! ## 7. Primitive 5: Signed Multi-Asset `DeltaVec`, `BeltHeader`, Collision-Free AST Digests, & Pareto `RatchetGate` -/

/-- One signed multi-asset balance delta entry in a `DeltaVec`. -/
structure AssetDelta where
  assetId : Nat
  delta   : Int
  deriving DecidableEq, Repr, Inhabited

/-- Sorted multi-asset signed delta list carried by every `BeltHeader`. -/
abbrev DeltaVec := List AssetDelta

/-- Check whether `DeltaVec` is strictly sorted by ascending `assetId`. -/
@[expose] def deltaVecSorted : DeltaVec → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a.assetId < b.assetId) && deltaVecSorted (b :: rest)

/-- Total signed sum across all asset entries in a `DeltaVec`. -/
@[expose] def deltaVecSum : DeltaVec → Int
  | [] => 0
  | e :: rest => e.delta + deltaVecSum rest

/-- Lookup signed delta for `assetId` (`0` if absent). -/
@[expose] def deltaVecLookup (v : DeltaVec) (assetId : Nat) : Int :=
  match v with
  | [] => 0
  | e :: rest => if e.assetId == assetId then e.delta else deltaVecLookup rest assetId

/-- Sorted merge-addition of two multi-asset `DeltaVec`s, canceling exact zero-sum entries. -/
@[expose] def deltaVecAdd : DeltaVec → DeltaVec → DeltaVec
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys =>
    if x.assetId < y.assetId then
      x :: deltaVecAdd xs (y :: ys)
    else if y.assetId < x.assetId then
      y :: deltaVecAdd (x :: xs) ys
    else
      let s := x.delta + y.delta
      if s == 0 then deltaVecAdd xs ys
      else { assetId := x.assetId, delta := s } :: deltaVecAdd xs ys

/-- Exact zero-sum conservation predicate on `DeltaVec`. -/
@[expose] def DeltaVecZeroSum (v : DeltaVec) : Prop :=
  deltaVecSum v = 0

/-- Escrow-bounded non-negativity predicate: no asset delta drives an account's escrow negative. -/
@[expose] def DeltaVecEscrowBounded (escrow : Nat → Int) (v : DeltaVec) : Prop :=
  ∀ e, e ∈ v → 0 ≤ escrow e.assetId + e.delta

/-- Closed non-vacuous witness establishing `DeltaVecZeroSum`. -/
theorem deltaVecZeroSum_closed_witness :
    DeltaVecZeroSum [⟨0, 5⟩, ⟨1, -5⟩] := rfl

/-- Closed non-vacuous witness establishing `DeltaVecEscrowBounded`. -/
theorem deltaVecEscrowBounded_closed_witness :
    DeltaVecEscrowBounded (fun _ => 10) [⟨0, 5⟩, ⟨1, -5⟩] := by
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl <;> decide

theorem deltaVecSum_add : (u v : DeltaVec) →
    deltaVecSum (deltaVecAdd u v) = deltaVecSum u + deltaVecSum v
  | [], ys => by simp [deltaVecAdd, deltaVecSum]
  | x :: xs, [] => by simp [deltaVecAdd, deltaVecSum]
  | x :: xs, y :: ys => by
    unfold deltaVecAdd
    split
    · simp only [deltaVecSum, deltaVecSum_add xs (y :: ys)]
      omega
    · split
      · simp only [deltaVecSum, deltaVecSum_add (x :: xs) ys]
        omega
      · dsimp only
        cases hZero : (x.delta + y.delta == 0) with
        | true =>
          have hSum0 : x.delta + y.delta = 0 := beq_iff_eq.mp hZero
          simp only [↓reduceIte, deltaVecSum_add xs ys, deltaVecSum]
          omega
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, deltaVecSum, deltaVecSum_add xs ys]
          omega

/-- **Multi-Asset Zero-Sum Conservation (`deltaVec_add_conserves_zeroSum`):**
Merging any two zero-sum `DeltaVec`s strictly preserves exact zero-sum conservation. -/
theorem deltaVec_add_conserves_zeroSum (u v : DeltaVec)
    (hu : DeltaVecZeroSum u) (hv : DeltaVecZeroSum v) :
    DeltaVecZeroSum (deltaVecAdd u v) := by
  unfold DeltaVecZeroSum at hu hv ⊢
  rw [deltaVecSum_add u v, hu, hv]
  rfl

/-- Monotonic `BeltLatch` sequence header binding `(lairId, seq, stateDigest, deltaVec)`. -/
structure BeltHeader where
  lairId      : Nat
  seq         : Nat
  stateDigest : Digest256
  deltaVec    : DeltaVec
  deriving DecidableEq, Repr

/-- Self-proving 2-header equivocation detector: flags iff two headers at the identical
`(lairId, seq)` diverge in either their 256-bit `stateDigest` OR their multi-asset `deltaVec`. -/
@[expose] def detectEquivocation (h₁ h₂ : BeltHeader) : Bool :=
  (h₁.lairId == h₂.lairId) && (h₁.seq == h₂.seq) &&
    !((h₁.stateDigest == h₂.stateDigest) && (h₁.deltaVec == h₂.deltaVec))

/-- **Grief-Repellence Theorem (`detectEquivocation_never_slashes_honest`):**
Any honest actor emitting headers from a single-valued sequence history
`hist : Nat → Digest256 × DeltaVec` can **never** trigger `detectEquivocation = true`
on any pair of its own headers. -/
theorem detectEquivocation_never_slashes_honest
    (lairId : Nat) (hist : Nat → Digest256 × DeltaVec) (s₁ s₂ : Nat) :
    let h₁ : BeltHeader := { lairId := lairId, seq := s₁, stateDigest := (hist s₁).1, deltaVec := (hist s₁).2 }
    let h₂ : BeltHeader := { lairId := lairId, seq := s₂, stateDigest := (hist s₂).1, deltaVec := (hist s₂).2 }
    detectEquivocation h₁ h₂ = false := by
  dsimp only
  unfold detectEquivocation
  by_cases hSeq : s₁ = s₂
  · subst hSeq
    simp
  · have hNe : (s₁ == s₂) = false := beq_eq_false_iff_ne.mpr hSeq
    simp [hNe]

/-- Non-negative cost weights combining dynamic WCET and static circuit metrics. -/
structure CostWeights where
  wWcet       : Nat
  wCells      : Nat
  wDegree     : Nat
  wLookups    : Nat
  wBridgeCuts : Nat
  deriving DecidableEq, Repr, Inhabited

@[expose] def canonicalCostWeights : CostWeights :=
  { wWcet := 1, wCells := 10, wDegree := 4, wLookups := 3, wBridgeCuts := 5 }

/-- Domain-tagged 256-bit leaf constructor for AST structural hashing. -/
@[expose] def tagDigest256 (tag a b c : UInt64) : Digest256 :=
  defaultCompress256 ⟨tag, a, b, c⟩ ⟨0x6a09e667f3bcc908, 0xbb67ae8584caa73b, 0x3c6ef372fe94f82b, 0xa54ff53a5f1d36f1⟩

/-- Length-framed 256-bit fold over an arbitrary `List UInt64` (used for ring elements,
multi-limb `BitVec w`, and arbitrary `Nat` indices with zero truncation). -/
@[expose] def foldWordsDigest256 (tag : UInt64) (ws : List UInt64) : Digest256 :=
  ws.foldl (fun acc w => defaultCompress256 acc (tagDigest256 tag w 0 0))
    (tagDigest256 tag (UInt64.ofNat ws.length) 0 0)

/-- Exact de Bruijn index of a `PhiVar`. -/
@[expose] def phiVarIndex {Sig : AlgSig} {Φ : List (Ty Sig × SecrecyLabel)}
    {ty : Ty Sig} {sec : SecrecyLabel} : PhiVar Φ ty sec → Nat
  | .here _ => 0
  | .there v => 1 + phiVarIndex v

/-- Exact de Bruijn index of a `DeltaVar`. -/
@[expose] def deltaVarIndex {Sig : AlgSig} {Δ : List (BindEntry Sig)}
    {ty : Ty Sig} {sec : SecrecyLabel} : DeltaVar Δ ty sec → Nat
  | .here _ _ _ => 0
  | .there _ v => 1 + deltaVarIndex v

/-- Injectively tag each `BvBinOp` discriminant. -/
@[expose] def bvBinOpTag : BvBinOp → UInt64
  | .add    => 0
  | .sub    => 1
  | .mul    => 2
  | .bitXor => 3
  | .bitAnd => 4

/-- Injectively tag each `AlgBinOp` discriminant. -/
@[expose] def algBinOpTag : AlgBinOp → UInt64
  | .add => 0
  | .sub => 1
  | .mul => 2

/-- Injectively tag each `CommitHolder` discriminant. -/
@[expose] def commitHolderTag : CommitHolder → UInt64
  | .localProver     => 0
  | .blindedTwoParty => 1
  | .offlineDA       => 2

/-- Structural AST node count of an `Aurora.Core.Syntax.Expr`. -/
@[expose] def exprNodeCount {Sig : AlgSig} {Φ : List (Ty Sig × SecrecyLabel)}
    {Δ : List (BindEntry Sig)} {ty : Ty Sig} {sec : SecrecyLabel} :
    Expr Sig Φ Δ ty sec → Nat
  | .litUnit _ | .litBool _ _ | .litWord _ _ | .litAddr _ _ | .litCap _ _ | .litAlg _ _ _
  | .phiVar _ _ | .deltaVar _ => 1
  | .weakenSec _ e | .wordToAddr e | .addrOffset _ e | .algNeg e | .algScale _ e
  | .inl e | .inr e | .readCommitted e | .virtLift _ e | .virtPullbackLin _ e | .forceVirt e =>
    1 + exprNodeCount e
  | .bvBin _ _ a b | .bvUlt _ a b | .algBin _ _ a b | .pair _ a b | .virtAdd _ a b | .virtMul _ a b =>
    1 + exprNodeCount a + exprNodeCount b

/-- Structural AST node count of a `RegWriteBatch` (counting every `(regId, val)` entry). -/
@[expose] def regWriteBatchNodeCount {Sig : AlgSig} {Φ : List (Ty Sig × SecrecyLabel)} :
    {Δ : List (BindEntry Sig)} → RegWriteBatch Sig Φ Δ → Nat
  | _, .nil _ => 0
  | _, .cons _ _ val rest => 1 + exprNodeCount val + regWriteBatchNodeCount rest

/-- Structural AST node count of an `Aurora.Core.Syntax.Term` (strictly `≥ 1`). -/
@[expose] def termNodeCount {Sig : AlgSig} {Φ : List (Ty Sig × SecrecyLabel)}
    {Δ : List (BindEntry Sig)} {pIn pOut : Nat} {ty : Ty Sig} {sec : SecrecyLabel} :
    Term Sig Φ Δ pIn pOut ty sec → Nat
  | .ret _ e => 1 + exprNodeCount e
  | .letNeed _ _ _ rhs body => 1 + exprNodeCount rhs + termNodeCount body
  | .letPhi _ rhs body => 1 + termNodeCount rhs + termNodeCount body
  | .letPair _ _ _ _ _ scrut body => 1 + exprNodeCount scrut + termNodeCount body
  | .shiftCommit _ _ _ _ _ rhs body => 1 + exprNodeCount rhs + termNodeCount body
  | .squeezeChallenge _ _ _ body => 1 + termNodeCount body
  | .readReg _ _ _ body => 1 + termNodeCount body
  | .readPc _ _ body => 1 + termNodeCount body
  | .memLoad _ _ _ _ _ addr body => 1 + exprNodeCount addr + termNodeCount body
  | .memStore _ _ _ _ addr val body => 1 + exprNodeCount addr + exprNodeCount val + termNodeCount body
  | .specCapCheck _ _ _ cap onPass => 1 + exprNodeCount cap + termNodeCount onPass
  | .parCommit _ _ rw nextPc _ body =>
    let pcN := match nextPc with | none => 0 | some e => exprNodeCount e
    1 + regWriteBatchNodeCount rw + pcN + termNodeCount body
  | .gammaMux _ cond tBr eBr => 1 + exprNodeCount cond + termNodeCount tBr + termNodeCount eBr
  | .thetaLoop _ _ init step cont => 1 + exprNodeCount init + termNodeCount step + termNodeCount cont
  | .bridgeCut _ _ _ _ _ _ _ bits body => 1 + exprNodeCount bits + termNodeCount body
  | .parkCut _ _ _ _ _ _ _ posW => 1 + exprNodeCount posW
  | .fillCut _ _ _ _ _ _ half plug body => 1 + exprNodeCount half + exprNodeCount plug + termNodeCount body

theorem termNodeCount_pos {Sig : AlgSig} {Φ : List (Ty Sig × SecrecyLabel)}
    {Δ : List (BindEntry Sig)} {pIn pOut : Nat} {ty : Ty Sig} {sec : SecrecyLabel}
    (t : Term Sig Φ Δ pIn pOut ty sec) : 1 ≤ termNodeCount t := by
  cases t <;> simp only [termNodeCount] <;> omega

/-- Complete collision-free structural 256-bit Merkle digest of an `Aurora.Core.Syntax.Expr`:
hashes de Bruijn indices in `.phiVar`/`.deltaVar`, operator discriminants in `.bvBin`/`.algBin`,
ring element `encodeWords` in `.litAlg`/`.algScale`/`.virtPullbackLin`, ALL limbs of `BitVec w`,
and ALL fields of `CapVal`. -/
@[expose] def exprStructuralDigest {Sig : AlgSig} {Φ : List (Ty Sig × SecrecyLabel)}
    {Δ : List (BindEntry Sig)} {ty : Ty Sig} {sec : SecrecyLabel} :
    Expr Sig Φ Δ ty sec → Digest256
  | .litUnit _ => tagDigest256 1 0 0 0
  | .litBool b _ => tagDigest256 2 (if b then 1 else 0) 0 0
  | .litWord (w := w) v _ =>
    defaultCompress256 (tagDigest256 3 (UInt64.ofNat w) 0 0)
      (foldWordsDigest256 30 (natToWords v.toNat))
  | .litAddr a _ => tagDigest256 4 (UInt64.ofBitVec a) 0 0
  | .litCap c _ =>
    defaultCompress256
      (defaultCompress256 (foldWordsDigest256 50 (natToWords c.nodeId))
                          (foldWordsDigest256 51 (natToWords c.bankId)))
      (defaultCompress256 (tagDigest256 52 (UInt64.ofNat c.rightsBits.toNat) 0 0)
        (defaultCompress256 (foldWordsDigest256 53 (natToWords c.guardBits))
                            (foldWordsDigest256 54 (natToWords c.guardLen))))
  | .litAlg r x _ =>
    foldWordsDigest256 6 (Sig.encodeWords r x)
  | .phiVar v _ =>
    foldWordsDigest256 7 (natToWords (phiVarIndex v))
  | .deltaVar v =>
    foldWordsDigest256 8 (natToWords (deltaVarIndex v))
  | .weakenSec _ e => defaultCompress256 (tagDigest256 9 0 0 0) (exprStructuralDigest e)
  | .bvBin op _ a b =>
    defaultCompress256 (tagDigest256 10 (bvBinOpTag op) 0 0)
      (defaultCompress256 (exprStructuralDigest a) (exprStructuralDigest b))
  | .bvUlt _ a b =>
    defaultCompress256 (tagDigest256 11 0 0 0)
      (defaultCompress256 (exprStructuralDigest a) (exprStructuralDigest b))
  | .addrOffset off base =>
    defaultCompress256 (tagDigest256 12 (UInt64.ofBitVec off) 0 0) (exprStructuralDigest base)
  | .algNeg e => defaultCompress256 (tagDigest256 13 0 0 0) (exprStructuralDigest e)
  | .algScale (r := r) coeff e =>
    defaultCompress256 (foldWordsDigest256 14 (Sig.encodeWords r coeff)) (exprStructuralDigest e)
  | .algBin op _ a b =>
    defaultCompress256 (tagDigest256 15 (algBinOpTag op) 0 0)
      (defaultCompress256 (exprStructuralDigest a) (exprStructuralDigest b))
  | .pair _ a b =>
    defaultCompress256 (tagDigest256 16 0 0 0)
      (defaultCompress256 (exprStructuralDigest a) (exprStructuralDigest b))
  | .inl e => defaultCompress256 (tagDigest256 17 0 0 0) (exprStructuralDigest e)
  | .inr e => defaultCompress256 (tagDigest256 18 0 0 0) (exprStructuralDigest e)
  | .readCommitted e => defaultCompress256 (tagDigest256 19 0 0 0) (exprStructuralDigest e)
  | .virtLift deg e =>
    defaultCompress256 (foldWordsDigest256 20 (natToWords deg)) (exprStructuralDigest e)
  | .virtPullbackLin (r := r) weight e =>
    defaultCompress256 (foldWordsDigest256 21 (Sig.encodeWords r weight)) (exprStructuralDigest e)
  | .virtAdd _ u v =>
    defaultCompress256 (tagDigest256 22 0 0 0)
      (defaultCompress256 (exprStructuralDigest u) (exprStructuralDigest v))
  | .virtMul _ u v =>
    defaultCompress256 (tagDigest256 23 0 0 0)
      (defaultCompress256 (exprStructuralDigest u) (exprStructuralDigest v))
  | .wordToAddr e => defaultCompress256 (tagDigest256 25 0 0 0) (exprStructuralDigest e)
  | .forceVirt e => defaultCompress256 (tagDigest256 24 0 0 0) (exprStructuralDigest e)

/-- Structural 256-bit Merkle digest hashing EVERY `(regId, rhs)` entry of a `RegWriteBatch`. -/
@[expose] def regWriteBatchDigest {Sig : AlgSig} {Φ : List (Ty Sig × SecrecyLabel)} :
    {Δ : List (BindEntry Sig)} → RegWriteBatch Sig Φ Δ → Digest256
  | _, .nil _ => tagDigest256 200 0 0 0
  | _, .cons regId _ val rest =>
    defaultCompress256
      (defaultCompress256 (foldWordsDigest256 201 (natToWords regId)) (exprStructuralDigest val))
      (regWriteBatchDigest rest)

/-- Complete collision-free structural 256-bit cryptographic Merkle digest of an
`Aurora.Core.Syntax.Term`, binding every constructor, discriminant, phase, register write batch,
and sub-expression into `Digest256`. -/
@[expose] def termStructuralDigest {Sig : AlgSig} {Φ : List (Ty Sig × SecrecyLabel)}
    {Δ : List (BindEntry Sig)} {pIn pOut : Nat} {ty : Ty Sig} {sec : SecrecyLabel} :
    Term Sig Φ Δ pIn pOut ty sec → Digest256
  | .ret _ e =>
    defaultCompress256 (tagDigest256 101 (UInt64.ofNat pIn) (UInt64.ofNat pOut) 0) (exprStructuralDigest e)
  | .letNeed _ _ _ rhs body =>
    defaultCompress256 (tagDigest256 102 0 0 0)
      (defaultCompress256 (exprStructuralDigest rhs) (termStructuralDigest body))
  | .letPhi _ rhs body =>
    defaultCompress256 (tagDigest256 103 0 0 0)
      (defaultCompress256 (termStructuralDigest rhs) (termStructuralDigest body))
  | .letPair _ _ _ _ _ scrut body =>
    defaultCompress256 (tagDigest256 104 0 0 0)
      (defaultCompress256 (exprStructuralDigest scrut) (termStructuralDigest body))
  | .shiftCommit holder tagWord _ _ _ rhs body =>
    defaultCompress256 (tagDigest256 105 (commitHolderTag holder) tagWord (UInt64.ofNat pIn))
      (defaultCompress256 (exprStructuralDigest rhs) (termStructuralDigest body))
  | .squeezeChallenge _ _ _ body =>
    defaultCompress256 (tagDigest256 106 (UInt64.ofNat pIn) (UInt64.ofNat pOut) 0)
      (termStructuralDigest body)
  | .readReg regId _ _ body =>
    defaultCompress256 (foldWordsDigest256 107 (natToWords regId)) (termStructuralDigest body)
  | .readPc _ _ body =>
    defaultCompress256 (tagDigest256 108 0 0 0) (termStructuralDigest body)
  | .memLoad space width _ _ _ addr body =>
    defaultCompress256 (tagDigest256 109 (UInt64.ofNat space) (UInt64.ofNat width.byteCount) 0)
      (defaultCompress256 (exprStructuralDigest addr) (termStructuralDigest body))
  | .memStore space width _ _ addr val body =>
    defaultCompress256 (tagDigest256 110 (UInt64.ofNat space) (UInt64.ofNat width.byteCount) 0)
      (defaultCompress256 (defaultCompress256 (exprStructuralDigest addr) (exprStructuralDigest val))
        (termStructuralDigest body))
  | .specCapCheck bank req _ cap onPass =>
    defaultCompress256 (tagDigest256 111 (UInt64.ofNat bank) (UInt64.ofNat req.toNat) 0)
      (defaultCompress256 (exprStructuralDigest cap) (termStructuralDigest onPass))
  | .parCommit _ _ rw nextPc _ body =>
    let pcDig := match nextPc with
      | none => tagDigest256 1120 0 0 0
      | some e => defaultCompress256 (tagDigest256 1121 0 0 0) (exprStructuralDigest e)
    defaultCompress256 (tagDigest256 112 (UInt64.ofNat (regWriteIds rw).length) 0 0)
      (defaultCompress256 (regWriteBatchDigest rw)
        (defaultCompress256 pcDig (termStructuralDigest body)))
  | .gammaMux _ cond tBr eBr =>
    defaultCompress256 (tagDigest256 113 0 0 0)
      (defaultCompress256 (exprStructuralDigest cond)
        (defaultCompress256 (termStructuralDigest tBr) (termStructuralDigest eBr)))
  | .thetaLoop fuel _ init step cont =>
    defaultCompress256 (foldWordsDigest256 114 (natToWords fuel))
      (defaultCompress256 (exprStructuralDigest init)
        (defaultCompress256 (termStructuralDigest step) (termStructuralDigest cont)))
  | .bridgeCut _ _ _ _ _ _ _ bits body =>
    defaultCompress256 (tagDigest256 115 0 0 0)
      (defaultCompress256 (exprStructuralDigest bits) (termStructuralDigest body))
  | .parkCut slotIdx gen dTag _ _ _ _ posW =>
    defaultCompress256 (tagDigest256 116 (UInt64.ofNat slotIdx) (UInt64.ofNat gen) (UInt64.ofNat dTag))
      (exprStructuralDigest posW)
  | .fillCut _ _ _ _ _ _ half plug body =>
    defaultCompress256 (tagDigest256 117 0 0 0)
      (defaultCompress256 (defaultCompress256 (exprStructuralDigest half) (exprStructuralDigest plug))
        (termStructuralDigest body))

/-- **Concrete AST Digest Sensitivity (`termStructuralDigest_distinguishes_ops`):**
Verifies that `termStructuralDigest` strictly distinguishes:
1. `.bvBin .add` vs `.bvBin .sub` on identical operands;
2. Distinct `PhiVar` de Bruijn indices (`0` vs `1`);
3. Distinct `RegWriteBatch` entries in `.parCommit`. -/
theorem termStructuralDigest_distinguishes_ops :
    let tAdd : Term stdAlgSig [] [] 0 0 (.word 64) .pub :=
      .ret (Nat.le_refl 0) (.bvBin .add .nil (.litWord (7 : BitVec 64) .nil) (.litWord (3 : BitVec 64) .nil))
    let tSub : Term stdAlgSig [] [] 0 0 (.word 64) .pub :=
      .ret (Nat.le_refl 0) (.bvBin .sub .nil (.litWord (7 : BitVec 64) .nil) (.litWord (3 : BitVec 64) .nil))
    let tPhi0 : Term stdAlgSig [(.word 64, .pub), (.word 64, .pub)] [] 0 0 (.word 64) .pub :=
      .ret (Nat.le_refl 0) (.phiVar (.here rfl) .nil)
    let tPhi1 : Term stdAlgSig [(.word 64, .pub), (.word 64, .pub)] [] 0 0 (.word 64) .pub :=
      .ret (Nat.le_refl 0) (.phiVar (.there (.here rfl)) .nil)
    let tPar0 : Term stdAlgSig [] [] 0 0 .unit .pub :=
      .parCommit .nil .nil
        (.cons (sec := .pub) 0 .nil (.litWord (1 : BitVec 64) .nil) (.nil .nil))
        none (fun _ => .nil) (.ret (Nat.le_refl 0) (.litUnit .nil))
    let tPar1 : Term stdAlgSig [] [] 0 0 .unit .pub :=
      .parCommit .nil .nil
        (.cons (sec := .pub) 0 .nil (.litWord (2 : BitVec 64) .nil) (.nil .nil))
        none (fun _ => .nil) (.ret (Nat.le_refl 0) (.litUnit .nil))
    termStructuralDigest tAdd ≠ termStructuralDigest tSub ∧
    termStructuralDigest tPhi0 ≠ termStructuralDigest tPhi1 ∧
    termStructuralDigest tPar0 ≠ termStructuralDigest tPar1 := by
  cbv
  refine ⟨?_, ?_, ?_⟩ <;> (intro h; cases h)

/-! ### Observable State Projection (`ObsProj`), `FloorLiveCert`, `ParetoRatchetCert`, & Generalized `ratchetCostJudgeSpec` -/

/-- Observable machine state projection (`pc`, `regs`, `mem`, `transcript`), deliberately
excluding internal execution meter counters so cost-reducing optimizations inhabit ratchet certs
while still preventing register/memory/transcript spoofing. -/
structure ObsState where
  pc         : BitVec 64
  regs       : Nat → BitVec 64
  mem        : Nat → BitVec 64 → BitVec 64
  transcript : List UInt64

/-- Project `MachineState` onto its observable `ObsState` footprint (`ObsProj`). -/
@[expose] def obsProj (st : MachineState) : ObsState :=
  { pc := st.pc, regs := st.regs, mem := st.mem, transcript := st.transcript }

/-- Fully parameterized unspoofable `UpgradeBundle` over `(Sig, Φ, Δ, pIn, pOut, retTy, sec)`:
operational execution (`bundleExec`), dynamic/static cost (`dynamicCostProfile`, `bundleMeasure`),
and structural 256-bit digest (`termStructuralDigest`) all fold over the **exact same term**. -/
structure UpgradeBundle (Sig : AlgSig) (Φ : List (Ty Sig × SecrecyLabel))
    (Δ : List (BindEntry Sig)) (pIn pOut : Nat) (retTy : Ty Sig) (sec : SecrecyLabel) where
  codeDigest : Digest256
  term       : Term Sig Φ Δ pIn pOut retTy sec

/-- Operational transition semantics of an `UpgradeBundle` IS `evalSem` of `bundle.term`. -/
@[expose] def bundleExec {Sig : AlgSig} {Φ : List (Ty Sig × SecrecyLabel)}
    {Δ : List (BindEntry Sig)} {pIn pOut : Nat} {retTy : Ty Sig} {sec : SecrecyLabel}
    (b : UpgradeBundle Sig Φ Δ pIn pOut retTy sec)
    (φ : PhiEnv Φ) (δ : DeltaEnv Δ) (st : MachineState) :
    StepOutcome retTy.denote × StepObs :=
  evalSem φ δ st b.term

/-- Composite resource measure of an `UpgradeBundle` computed directly from `bundle.term`. -/
@[expose] def bundleMeasure {Sig : AlgSig} {Φ : List (Ty Sig × SecrecyLabel)}
    {Δ : List (BindEntry Sig)} {pIn pOut : Nat} {retTy : Ty Sig} {sec : SecrecyLabel}
    (w : CostWeights) (b : UpgradeBundle Sig Φ Δ pIn pOut retTy sec) : Nat :=
  let dp := dynamicCostProfile b.term
  let cm := costStaticCircuit b.term
  w.wWcet * dp.wcetSteps +
  w.wCells * cm.committedCells +
  w.wDegree * cm.maxDegree +
  w.wLookups * cm.lookupPorts +
  w.wBridgeCuts * cm.bridgeCuts

/-- **Genesis Unilateral-Exit Floor Liveness Certificate (`FloorLiveCert`):**
Certifies that `b` both preserves `FloorInv` on every terminating execution AND keeps the
genesis unilateral exit action `(exitPhi, exitDelta, exitState)` callable and value-preserving
(returning `exitValue` with observable post-state `exitObs`). -/
structure FloorLiveCert {Sig : AlgSig} {Φ : List (Ty Sig × SecrecyLabel)}
    {Δ : List (BindEntry Sig)} {pIn pOut : Nat} {retTy : Ty Sig} {sec : SecrecyLabel}
    (FloorInv : retTy.denote → ObsState → Prop)
    (b : UpgradeBundle Sig Φ Δ pIn pOut retTy sec) where
  exitPhi         : PhiEnv Φ
  exitDelta       : DeltaEnv Δ
  exitState       : MachineState
  exitValue       : retTy.denote
  exitObs         : ObsState
  floor_preserved : ∀ φ δ st v st' obs,
                      bundleExec b φ δ st = (.ok v st', obs) →
                      FloorInv v (obsProj st')
  exit_callable   : ∃ stExit' obsExit,
                      bundleExec b exitPhi exitDelta exitState = (.ok exitValue stExit', obsExit) ∧
                      obsProj stExit' = exitObs

/-- **Pareto Real-Time Bidirectional Ratchet Certificate (`ParetoRatchetCert`):**
Upgrades `oldB ↝ newB` strictly when:
1. Composite cost strictly drops (`0 < requiredDrop`, `bundleMeasure newB + requiredDrop ≤ bundleMeasure oldB`);
2. Real-time Pareto safety holds (`wcetSteps` and `memAccesses` NEVER increase);
3. Bidirectional simulation matches return value AND observable projection `obsProj st'`
   (excluding internal meter counters so genuine optimizations inhabit the cert!). -/
structure ParetoRatchetCert {Sig : AlgSig} {Φ : List (Ty Sig × SecrecyLabel)}
    {Δ : List (BindEntry Sig)} {pIn pOut : Nat} {retTy : Ty Sig} {sec : SecrecyLabel}
    (FloorInv : retTy.denote → ObsState → Prop)
    (oldB newB : UpgradeBundle Sig Φ Δ pIn pOut retTy sec) where
  requiredDrop  : Nat
  drop_pos      : 0 < requiredDrop
  cost_strict   : bundleMeasure canonicalCostWeights newB + requiredDrop ≤
                    bundleMeasure canonicalCostWeights oldB
  wcet_noninc   : (dynamicCostProfile newB.term).wcetSteps ≤
                    (dynamicCostProfile oldB.term).wcetSteps
  mem_noninc    : (dynamicCostProfile newB.term).memAccesses ≤
                    (dynamicCostProfile oldB.term).memAccesses
  forward_sim   : ∀ φ δ st v stNew obsNew,
                    bundleExec newB φ δ st = (.ok v stNew, obsNew) →
                    ∃ stOld obsOld, bundleExec oldB φ δ st = (.ok v stOld, obsOld) ∧
                      obsProj stNew = obsProj stOld
  backward_live : ∀ φ δ st v stOld obsOld,
                    bundleExec oldB φ δ st = (.ok v stOld, obsOld) →
                    ∃ stNew obsNew, bundleExec newB φ δ st = (.ok v stNew, obsNew) ∧
                      obsProj stNew = obsProj stOld
  floor_sound   : ∀ φ δ st v stOld obsOld,
                    bundleExec oldB φ δ st = (.ok v stOld, obsOld) →
                    FloorInv v (obsProj stOld)

/-- Transport a genesis `FloorLiveCert` across any `ParetoRatchetCert`, preserving the exact
unilateral exit input, return value, observable post-state, and `FloorInv`. -/
@[expose] def transportFloorLiveCert {Sig : AlgSig} {Φ : List (Ty Sig × SecrecyLabel)}
    {Δ : List (BindEntry Sig)} {pIn pOut : Nat} {retTy : Ty Sig} {sec : SecrecyLabel}
    {FloorInv : retTy.denote → ObsState → Prop}
    {oldB newB : UpgradeBundle Sig Φ Δ pIn pOut retTy sec}
    (cert : ParetoRatchetCert FloorInv oldB newB)
    (fl : FloorLiveCert FloorInv oldB) : FloorLiveCert FloorInv newB where
  exitPhi         := fl.exitPhi
  exitDelta       := fl.exitDelta
  exitState       := fl.exitState
  exitValue       := fl.exitValue
  exitObs         := fl.exitObs
  floor_preserved := by
    intro φ δ st v stNew obsNew hNew
    obtain ⟨stOld, obsOld, hOld, hObs⟩ := cert.forward_sim φ δ st v stNew obsNew hNew
    rw [hObs]
    exact cert.floor_sound φ δ st v stOld obsOld hOld
  exit_callable   := by
    obtain ⟨stExitOld, obsExitOld, hOld, hObsOld⟩ := fl.exit_callable
    obtain ⟨stExitNew, obsExitNew, hNew, hObsNew⟩ :=
      cert.backward_live fl.exitPhi fl.exitDelta fl.exitState fl.exitValue stExitOld obsExitOld hOld
    exact ⟨stExitNew, obsExitNew, hNew, hObsNew.trans hObsOld⟩

/-- **Pareto Ratchet Semantic Sandwich (`pareto_ratchet_sandwiches_semantics`):**
Every `ParetoRatchetCert` strictly lowers `bundleMeasure`, never increases `wcetSteps` or
`memAccesses`, preserves bidirectional `obsProj` reachability, and preserves `FloorInv`. -/
theorem pareto_ratchet_sandwiches_semantics
    {Sig : AlgSig} {Φ : List (Ty Sig × SecrecyLabel)} {Δ : List (BindEntry Sig)}
    {pIn pOut : Nat} {retTy : Ty Sig} {sec : SecrecyLabel}
    {FloorInv : retTy.denote → ObsState → Prop}
    {oldB newB : UpgradeBundle Sig Φ Δ pIn pOut retTy sec}
    (cert : ParetoRatchetCert FloorInv oldB newB)
    (φ : PhiEnv Φ) (δ : DeltaEnv Δ) (st : MachineState) :
    bundleMeasure canonicalCostWeights newB < bundleMeasure canonicalCostWeights oldB ∧
    (dynamicCostProfile newB.term).wcetSteps ≤ (dynamicCostProfile oldB.term).wcetSteps ∧
    (dynamicCostProfile newB.term).memAccesses ≤ (dynamicCostProfile oldB.term).memAccesses ∧
    (∀ v obsSt,
      (∃ stNew obsNew, bundleExec newB φ δ st = (.ok v stNew, obsNew) ∧ obsProj stNew = obsSt) ↔
      (∃ stOld obsOld, bundleExec oldB φ δ st = (.ok v stOld, obsOld) ∧ obsProj stOld = obsSt)) ∧
    (∀ v stNew obsNew, bundleExec newB φ δ st = (.ok v stNew, obsNew) → FloorInv v (obsProj stNew)) := by
  refine ⟨by have := cert.drop_pos; have := cert.cost_strict; omega,
    cert.wcet_noninc, cert.mem_noninc, ?_, ?_⟩
  · intro v obsSt
    constructor
    · rintro ⟨stNew, obsNew, hNew, hEq⟩
      obtain ⟨stOld, obsOld, hOld, hSim⟩ := cert.forward_sim φ δ st v stNew obsNew hNew
      exact ⟨stOld, obsOld, hOld, hSim.symm.trans hEq⟩
    · rintro ⟨stOld, obsOld, hOld, hEq⟩
      obtain ⟨stNew, obsNew, hNew, hSim⟩ := cert.backward_live φ δ st v stOld obsOld hOld
      exact ⟨stNew, obsNew, hNew, hSim.trans hEq⟩
  · intro v stNew obsNew hNew
    obtain ⟨stOld, obsOld, hOld, hSim⟩ := cert.forward_sim φ δ st v stNew obsNew hNew
    rw [hSim]
    exact cert.floor_sound φ δ st v stOld obsOld hOld

/-- **Empty-Bundle Cost-Spoofing Refutation (`empty_bundle_spoof_refused`):**
Because `obsProj` preserves register/memory/transcript effects and `bundleExec` IS `evalSem`,
replacing a stateful bundle `oldB` that writes register `0 ← 42` with a cheap constant `.ret`
bundle `spoofB` makes `ParetoRatchetCert` literally uninhabited (`False`). -/
theorem empty_bundle_spoof_refused :
    let d0 : Digest256 := ⟨1, 0, 0, 0⟩
    let d1 : Digest256 := ⟨2, 0, 0, 0⟩
    let oldTerm : Term stdAlgSig [] [] 0 0 (.word 64) .pub :=
      .parCommit .nil .nil
        (.cons (sec := .pub) 0 .nil (.litWord (42 : BitVec 64) .nil) (.nil .nil))
        none (fun _ => .nil)
        (.readReg 0 .lin ⟨by decide, by decide⟩
          (.ret (Nat.le_refl 0) (.deltaVar (.here rfl rfl .nil))))
    let spoofTerm : Term stdAlgSig [] [] 0 0 (.word 64) .pub :=
      .ret (Nat.le_refl 0) (.litWord (42 : BitVec 64) .nil)
    let oldB : UpgradeBundle stdAlgSig [] [] 0 0 (.word 64) .pub := ⟨d0, oldTerm⟩
    let spoofB : UpgradeBundle stdAlgSig [] [] 0 0 (.word 64) .pub := ⟨d1, spoofTerm⟩
    (ParetoRatchetCert (fun _ _ => True) oldB spoofB) → False := by
  intro d0 d1 oldTerm spoofTerm oldB spoofB cert
  let st0 : MachineState :=
    { pc := 0, regs := fun _ => 0, mem := fun _ _ => 0,
      transcript := [], sponge := defaultSponge, squeezeCursor := 0, meter := 8 }
  have hSpoof : bundleExec spoofB .nil .nil st0 = (.ok (42 : BitVec 64) st0, StepObs.empty) := rfl
  obtain ⟨stOld, obsOld, hOld, hObs⟩ :=
    cert.forward_sim .nil .nil st0 (42 : BitVec 64) st0 StepObs.empty hSpoof
  have hOldActual : (match (bundleExec oldB .nil .nil st0).1 with
      | .ok _ stAfter => stAfter.regs 0
      | .trapped _ _ => 0) = (42 : BitVec 64) := rfl
  rw [hOld] at hOldActual
  dsimp only at hOldActual
  have hRegEq : st0.regs 0 = stOld.regs 0 := congrArg (fun o => o.regs 0) hObs
  rw [hOldActual] at hRegEq
  dsimp [st0] at hRegEq
  have hNe : (0 : BitVec 64) ≠ (42 : BitVec 64) := by decide
  exact hNe hRegEq

/-- Multi-step Pareto ratchet upgrade chain `RatchetChain FloorInv b₀ bₖ`. -/
inductive RatchetChain {Sig : AlgSig} {Φ : List (Ty Sig × SecrecyLabel)}
    {Δ : List (BindEntry Sig)} {pIn pOut : Nat} {retTy : Ty Sig} {sec : SecrecyLabel}
    (FloorInv : retTy.denote → ObsState → Prop) :
    UpgradeBundle Sig Φ Δ pIn pOut retTy sec → UpgradeBundle Sig Φ Δ pIn pOut retTy sec → Type where
  | refl (b : UpgradeBundle Sig Φ Δ pIn pOut retTy sec) : RatchetChain FloorInv b b
  | step {b₀ b₁ b₂ : UpgradeBundle Sig Φ Δ pIn pOut retTy sec}
      (prev : RatchetChain FloorInv b₀ b₁)
      (cert : ParetoRatchetCert FloorInv b₁ b₂) :
      RatchetChain FloorInv b₀ b₂

@[expose] def totalChainDrop {Sig : AlgSig} {Φ : List (Ty Sig × SecrecyLabel)}
    {Δ : List (BindEntry Sig)} {pIn pOut : Nat} {retTy : Ty Sig} {sec : SecrecyLabel}
    {FloorInv : retTy.denote → ObsState → Prop}
    {b₀ bₖ : UpgradeBundle Sig Φ Δ pIn pOut retTy sec} :
    RatchetChain FloorInv b₀ bₖ → Nat
  | .refl _ => 0
  | .step prev cert => totalChainDrop prev + cert.requiredDrop

/-- Transport `FloorLiveCert` inductively across an entire `RatchetChain`. -/
@[expose] def transportChainFloorLive {Sig : AlgSig} {Φ : List (Ty Sig × SecrecyLabel)}
    {Δ : List (BindEntry Sig)} {pIn pOut : Nat} {retTy : Ty Sig} {sec : SecrecyLabel}
    {FloorInv : retTy.denote → ObsState → Prop}
    {b₀ bₖ : UpgradeBundle Sig Φ Δ pIn pOut retTy sec}
    (chain : RatchetChain FloorInv b₀ bₖ) (fl₀ : FloorLiveCert FloorInv b₀) :
    FloorLiveCert FloorInv bₖ :=
  match chain with
  | .refl _ => fl₀
  | .step prev cert => transportFloorLiveCert cert (transportChainFloorLive prev fl₀)

/-- **Multi-Turn Ratchet Trace Soundness & Genesis Floor Liveness
(`ratchet_chain_preserves_floor_and_drops_cost`):**
Across any sequence of live Pareto `RatchetGate` upgrades `b₀ ↝* bₖ`:
1. Cumulative composite cost drops by at least `totalChainDrop chain`;
2. Real-time Pareto WCET and memory-access bounds never increase (`bₖ ≤ b₀`);
3. Observable input-output semantics (`obsProj`) remain bidirectionally equivalent to `b₀`;
4. Any genesis `FloorLiveCert` unilateral exit action on `b₀` remains callable, value-preserving,
   and `FloorInv`-sound on `bₖ`. -/
theorem ratchet_chain_preserves_floor_and_drops_cost
    {Sig : AlgSig} {Φ : List (Ty Sig × SecrecyLabel)} {Δ : List (BindEntry Sig)}
    {pIn pOut : Nat} {retTy : Ty Sig} {sec : SecrecyLabel}
    {FloorInv : retTy.denote → ObsState → Prop}
    {b₀ bₖ : UpgradeBundle Sig Φ Δ pIn pOut retTy sec}
    (chain : RatchetChain FloorInv b₀ bₖ)
    (fl₀ : FloorLiveCert FloorInv b₀) :
    bundleMeasure canonicalCostWeights bₖ + totalChainDrop chain ≤
      bundleMeasure canonicalCostWeights b₀ ∧
    (dynamicCostProfile bₖ.term).wcetSteps ≤ (dynamicCostProfile b₀.term).wcetSteps ∧
    (dynamicCostProfile bₖ.term).memAccesses ≤ (dynamicCostProfile b₀.term).memAccesses ∧
    (∀ φ δ st v obsSt,
      (∃ stK obsK, bundleExec bₖ φ δ st = (.ok v stK, obsK) ∧ obsProj stK = obsSt) ↔
      (∃ st0 obs0, bundleExec b₀ φ δ st = (.ok v st0, obs0) ∧ obsProj st0 = obsSt)) ∧
    (∃ stExitK obsExitK,
      bundleExec bₖ fl₀.exitPhi fl₀.exitDelta fl₀.exitState = (.ok fl₀.exitValue stExitK, obsExitK) ∧
      obsProj stExitK = fl₀.exitObs) := by
  induction chain with
  | refl =>
    exact ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _,
      fun _ _ _ _ _ => Iff.rfl, fl₀.exit_callable⟩
  | step prev cert ih =>
    obtain ⟨hCostPrev, hWcetPrev, hMemPrev, hSimPrev, hExitPrev⟩ := ih
    refine ⟨?_, Nat.le_trans cert.wcet_noninc hWcetPrev, Nat.le_trans cert.mem_noninc hMemPrev, ?_, ?_⟩
    · simp only [totalChainDrop]
      have hStep := cert.cost_strict
      omega
    · intro φ δ st v obsSt
      have hStepSim := (pareto_ratchet_sandwiches_semantics cert φ δ st).2.2.2.1 v obsSt
      exact Iff.trans hStepSim (hSimPrev φ δ st v obsSt)
    · obtain ⟨stMid, obsMid, hMid, hObsMid⟩ := hExitPrev
      obtain ⟨stNew, obsNew, hNew, hObsNew⟩ :=
        cert.backward_live fl₀.exitPhi fl₀.exitDelta fl₀.exitState fl₀.exitValue stMid obsMid hMid
      exact ⟨stNew, obsNew, hNew, hObsNew.trans hObsMid⟩

/-- **Explicit Non-`refl` Inhabited `ParetoRatchetCert` & `FloorLiveCert` Witness
(`paretoRatchetCert_nontrivial_witness`):**
Demonstrates a real constant-folding & dead-binding elimination upgrade (`oldTerm` binds `x := 40`
via `letNeed` and computes `x + 2`, `bundleMeasure = 6`, `wcetSteps = 2` ↝ `newTerm` returns `42`
directly, `bundleMeasure = 1`, `wcetSteps = 1`), strictly lowering cost by `5` while preserving
observable semantics and genesis unilateral exit liveness! -/
@[expose] def witnessOldTerm : Term stdAlgSig [] [] 0 0 (.word 64) .pub :=
  .letNeed .lin ⟨by decide, by decide⟩ .nil (.litWord (40 : BitVec 64) .nil)
    (.ret (Nat.le_refl 0)
      (.bvBin .add
        (.cons (g₁ := .lin) (g₂ := .zero) (g := .lin) (by decide) (by decide) .nil)
        (.deltaVar (.here (sEntry := .pub) rfl rfl .nil))
        (.litWord (2 : BitVec 64) (.cons rfl .nil))))

@[expose] def witnessNewTerm : Term stdAlgSig [] [] 0 0 (.word 64) .pub :=
  .ret (Nat.le_refl 0) (.litWord (42 : BitVec 64) .nil)

@[expose] def witnessOldBundle : UpgradeBundle stdAlgSig [] [] 0 0 (.word 64) .pub :=
  ⟨termStructuralDigest witnessOldTerm, witnessOldTerm⟩

@[expose] def witnessNewBundle : UpgradeBundle stdAlgSig [] [] 0 0 (.word 64) .pub :=
  ⟨termStructuralDigest witnessNewTerm, witnessNewTerm⟩

@[expose] def witnessFloorInv (v : (Ty.word (Sig := stdAlgSig) 64).denote) (_ : ObsState) : Prop :=
  v = (42 : BitVec 64)

/-- Closed non-vacuous witness establishing `witnessFloorInv`. -/
theorem witnessFloorInv_closed_witness :
    witnessFloorInv (42 : BitVec 64) ⟨0, fun _ => 0, fun _ _ => 0, []⟩ := rfl

@[expose] def paretoRatchetCert_nontrivial_witness :
    ParetoRatchetCert witnessFloorInv witnessOldBundle witnessNewBundle where
  requiredDrop  := 5
  drop_pos      := by decide
  cost_strict   := by decide
  wcet_noninc   := by decide
  mem_noninc    := by decide
  forward_sim   := by
    intro φ δ st v stNew obsNew hNew
    cases φ; cases δ
    have hNewEq : bundleExec witnessNewBundle .nil .nil st = (.ok (42 : BitVec 64) st, StepObs.empty) := rfl
    rw [hNewEq] at hNew
    injection hNew with hOut _
    injection hOut with hV hSt
    subst hV; subst hSt
    exact ⟨st, StepObs.empty, rfl, rfl⟩
  backward_live := by
    intro φ δ st v stOld obsOld hOld
    cases φ; cases δ
    have hOldEq : bundleExec witnessOldBundle .nil .nil st = (.ok (42 : BitVec 64) st, StepObs.empty) := rfl
    rw [hOldEq] at hOld
    injection hOld with hOut _
    injection hOut with hV hSt
    subst hV; subst hSt
    exact ⟨st, StepObs.empty, rfl, rfl⟩
  floor_sound   := by
    intro φ δ st v stOld obsOld hOld
    cases φ; cases δ
    have hOldEq : bundleExec witnessOldBundle .nil .nil st = (.ok (42 : BitVec 64) st, StepObs.empty) := rfl
    rw [hOldEq] at hOld
    injection hOld with hOut _
    injection hOut with hV _
    exact hV.symm

@[expose] def witnessGenesisFloorLive :
    FloorLiveCert witnessFloorInv witnessOldBundle where
  exitPhi         := .nil
  exitDelta       := .nil
  exitState       := { pc := 0, regs := fun _ => 0, mem := fun _ _ => 0,
                       transcript := [], sponge := defaultSponge, squeezeCursor := 0, meter := 8 }
  exitValue       := (42 : BitVec 64)
  exitObs         := { pc := 0, regs := fun _ => 0, mem := fun _ _ => 0, transcript := [] }
  floor_preserved := by
    intro φ δ st v st' obs hExec
    cases φ; cases δ
    have hEq : bundleExec witnessOldBundle .nil .nil st = (.ok (42 : BitVec 64) st, StepObs.empty) := rfl
    rw [hEq] at hExec
    injection hExec with hOut _
    injection hOut with hV _
    exact hV.symm
  exit_callable   :=
    ⟨{ pc := 0, regs := fun _ => 0, mem := fun _ _ => 0,
       transcript := [], sponge := defaultSponge, squeezeCursor := 0, meter := 8 },
     StepObs.empty, rfl, rfl⟩

/-- Non-`refl` 1-step `RatchetChain` verifying strict cost drop (`6 → 1`) and genesis floor liveness. -/
theorem paretoRatchet_nontrivial_chain_sound :
    let ch : RatchetChain witnessFloorInv witnessOldBundle witnessNewBundle :=
      .step (.refl witnessOldBundle) paretoRatchetCert_nontrivial_witness
    totalChainDrop ch = 5 ∧
    bundleMeasure canonicalCostWeights witnessNewBundle <
      bundleMeasure canonicalCostWeights witnessOldBundle ∧
    (∃ stExitK obsExitK,
      bundleExec witnessNewBundle witnessGenesisFloorLive.exitPhi witnessGenesisFloorLive.exitDelta
        witnessGenesisFloorLive.exitState =
        (.ok witnessGenesisFloorLive.exitValue stExitK, obsExitK) ∧
      obsProj stExitK = witnessGenesisFloorLive.exitObs) := by
  let ch : RatchetChain witnessFloorInv witnessOldBundle witnessNewBundle :=
    .step (.refl witnessOldBundle) paretoRatchetCert_nontrivial_witness
  have hChain := ratchet_chain_preserves_floor_and_drops_cost ch witnessGenesisFloorLive
  exact ⟨rfl, by decide, hChain.2.2.2.2⟩

/-- Claim checked by `ratchetCostJudgeSpec`: `(oldCost, requiredDrop, maxAstNodes, claimedDigest)`. -/
structure RatchetCostClaim where
  oldCost       : Nat
  requiredDrop  : Nat
  maxAstNodes   : Nat
  claimedDigest : Digest256
  deriving DecidableEq, Repr

/-- Diagnostic refusal errors returned by `checkRatchetBundleCost`. -/
inductive RatchetJudgeErr where
  | insufficientBudget
  | astTooLarge
  | forgedCodeDigest
  | claimDigestMismatch
  | costDropUnmet
  deriving DecidableEq, Repr

/-- Exposed word-by-word equality on `Digest256` (`Hash256`) for transparent kernel reduction. -/
@[expose] def digest256Eq (a b : Digest256) : Bool :=
  (a.w0 == b.w0) && (a.w1 == b.w1) && (a.w2 == b.w2) && (a.w3 == b.w3)

theorem digest256Eq_eq_true_iff (a b : Digest256) : digest256Eq a b = true ↔ a = b := by
  cases a; cases b
  simp only [digest256Eq, Bool.and_eq_true, beq_iff_eq, Aurora.Prelude.Hash256.mk.injEq]
  constructor
  · rintro ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩; exact ⟨h0, h1, h2, h3⟩
  · rintro ⟨h0, h1, h2, h3⟩; exact ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩

private theorem uint64_ne_add_one (x : UInt64) : x ≠ x + 1 := by
  intro hEq
  have hNat := congrArg UInt64.toNat hEq
  rw [UInt64.toNat_add] at hNat
  have hLt : x.toNat < UInt64.size := x.toBitVec.isLt
  have hSize : UInt64.size = 18446744073709551616 := rfl
  have h1 : (1 : UInt64).toNat = 1 := rfl
  rw [h1] at hNat
  omega

/-- Check a candidate `UpgradeBundle` against `claim` under AST-traversal `budget`:
1. Requires `termNodeCount cand.term ≤ budget`;
2. Requires `termNodeCount cand.term ≤ claim.maxAstNodes`;
3. Recomputes `termStructuralDigest cand.term` and verifies BOTH `cand.codeDigest = computed`
   AND `computed = claim.claimedDigest`;
4. Verifies `bundleMeasure canonicalCostWeights cand + claim.requiredDrop ≤ claim.oldCost`. -/
@[expose] def checkRatchetBundleCost {Sig : AlgSig} {Φ : List (Ty Sig × SecrecyLabel)}
    {Δ : List (BindEntry Sig)} {pIn pOut : Nat} {retTy : Ty Sig} {sec : SecrecyLabel}
    (_ : ExecModel) (budget : Nat) (claim : RatchetCostClaim)
    (cand : UpgradeBundle Sig Φ Δ pIn pOut retTy sec) : JudgeVerdict RatchetJudgeErr :=
  let nodes := termNodeCount cand.term
  if budget < nodes then
    .refused .insufficientBudget
  else if claim.maxAstNodes < nodes then
    .refused .astTooLarge
  else
    let computedDigest := termStructuralDigest cand.term
    if !(digest256Eq cand.codeDigest computedDigest) then
      .refused .forgedCodeDigest
    else if !(digest256Eq computedDigest claim.claimedDigest) then
      .refused .claimDigestMismatch
    else
      let newCost := bundleMeasure canonicalCostWeights cand
      if decide (newCost + claim.requiredDrop ≤ claim.oldCost) then
        .ok
      else
        .refused .costDropUnmet

/-- **Forged-Digest Refusal Witness (`ratchetCostJudge_rejects_forged_digest`):**
A bundle whose declared `codeDigest` does not match the computed `termStructuralDigest cand.term`
is unconditionally refused with `.refused .forgedCodeDigest`. -/
theorem ratchetCostJudge_rejects_forged_digest :
    let t := witnessNewTerm
    let actualDig := termStructuralDigest t
    let forgedDig : Digest256 := { actualDig with w0 := actualDig.w0 + 1 }
    let cand : UpgradeBundle stdAlgSig [] [] 0 0 (.word 64) .pub := ⟨forgedDig, t⟩
    let claim : RatchetCostClaim := ⟨20, 5, 10, forgedDig⟩
    checkRatchetBundleCost .kernelOnly 10 claim cand = .refused .forgedCodeDigest :=
  rfl

/-- Fully generalized `JudgeSpec` for AST-structure and 256-bit digest-bound `UpgradeBundle`
cost-ratchet verification, parameterized over arbitrary `(Sig, Φ, Δ, pIn, pOut, retTy, sec)`
equipped with any inhabited `witnessTerm`. -/
@[expose] def ratchetCostJudgeSpec {Sig : AlgSig} {Φ : List (Ty Sig × SecrecyLabel)}
    {Δ : List (BindEntry Sig)} {pIn pOut : Nat} {retTy : Ty Sig} {sec : SecrecyLabel}
    (witnessTerm : Term Sig Φ Δ pIn pOut retTy sec) :
    JudgeSpec RatchetCostClaim (UpgradeBundle Sig Φ Δ pIn pOut retTy sec) RatchetJudgeErr where
  check := checkRatchetBundleCost
  Meaning := fun cl =>
    ∃ cand : UpgradeBundle Sig Φ Δ pIn pOut retTy sec,
      termNodeCount cand.term ≤ cl.maxAstNodes ∧
      cand.codeDigest = termStructuralDigest cand.term ∧
      termStructuralDigest cand.term = cl.claimedDigest ∧
      bundleMeasure canonicalCostWeights cand + cl.requiredDrop ≤ cl.oldCost
  sound := by
    intro _ b cl cand hOk
    unfold checkRatchetBundleCost at hOk
    dsimp only at hOk
    split at hOk
    · cases hOk
    · split at hOk
      · cases hOk
      · rename_i _ hNodes
        have hNodesLe : termNodeCount cand.term ≤ cl.maxAstNodes := Nat.le_of_not_lt hNodes
        split at hOk
        · cases hOk
        · rename_i hNoForge
          have hDig1 : cand.codeDigest = termStructuralDigest cand.term :=
            (digest256Eq_eq_true_iff _ _).mp (by simpa using hNoForge)
          split at hOk
          · cases hOk
          · rename_i hClaimMatch
            have hDig2 : termStructuralDigest cand.term = cl.claimedDigest :=
              (digest256Eq_eq_true_iff _ _).mp (by simpa using hClaimMatch)
            split at hOk
            · rename_i hCost
              exact ⟨cand, hNodesLe, hDig1, hDig2, of_decide_eq_true hCost⟩
            · cases hOk
  mono_budget := by
    intro m b₁ b₂ cl cand hLe hOk
    unfold checkRatchetBundleCost at hOk ⊢
    dsimp only at hOk ⊢
    split at hOk
    · cases hOk
    · rename_i hNotLt1
      have hNotLt2 : ¬ (b₂ < termNodeCount cand.term) := by omega
      simp only [hNotLt2, ↓reduceIte]
      exact hOk
  mono_trust := by
    intro _ _ _ _ _ _ hOk
    exact hOk
  bindsClaim := by
    let dig1 : Digest256 := termStructuralDigest witnessTerm
    let dig2 : Digest256 := { dig1 with w0 := dig1.w0 + 1 }
    let cand : UpgradeBundle Sig Φ Δ pIn pOut retTy sec := ⟨dig1, witnessTerm⟩
    let nNodes : Nat := termNodeCount witnessTerm
    let curCost : Nat := bundleMeasure canonicalCostWeights cand
    let clGood : RatchetCostClaim := ⟨curCost + 1, 1, nNodes, dig1⟩
    let clBad  : RatchetCostClaim := ⟨curCost + 1, 1, nNodes, dig2⟩
    have hDigSelf : digest256Eq (termStructuralDigest witnessTerm) (termStructuralDigest witnessTerm) = true :=
      (digest256Eq_eq_true_iff _ _).mpr rfl
    have hDigNe : dig1 ≠ dig2 := by
      intro hEq
      have hW0 : dig1.w0 = dig1.w0 + 1 := congrArg Aurora.Prelude.Hash256.w0 hEq
      exact uint64_ne_add_one dig1.w0 hW0
    have hDigDiff : digest256Eq (termStructuralDigest witnessTerm) dig2 = false := by
      cases h : digest256Eq (termStructuralDigest witnessTerm) dig2 with
      | false => rfl
      | true => exact absurd ((digest256Eq_eq_true_iff _ _).mp h) hDigNe
    refine ⟨clGood, clBad, cand, ?_, ?_, ?_⟩
    · intro hEq
      exact hDigNe (congrArg RatchetCostClaim.claimedDigest hEq)
    · refine ⟨.kernelOnly, nNodes, ?_⟩
      unfold checkRatchetBundleCost
      have hNotLt : ¬ (termNodeCount witnessTerm < termNodeCount witnessTerm) := Nat.lt_irrefl _
      change (if termNodeCount witnessTerm < termNodeCount witnessTerm then
          JudgeVerdict.refused RatchetJudgeErr.insufficientBudget
        else if termNodeCount witnessTerm < termNodeCount witnessTerm then
          .refused .astTooLarge
        else if !(digest256Eq (termStructuralDigest witnessTerm) (termStructuralDigest witnessTerm)) then
          .refused .forgedCodeDigest
        else if !(digest256Eq (termStructuralDigest witnessTerm) (termStructuralDigest witnessTerm)) then
          .refused .claimDigestMismatch
        else if decide (bundleMeasure canonicalCostWeights cand + 1 ≤
                        bundleMeasure canonicalCostWeights cand + 1) then
          .ok
        else .refused .costDropUnmet) = .ok
      simp only [hNotLt, ↓reduceIte, hDigSelf, Bool.not_true, Bool.false_eq_true,
        decide_eq_true (Nat.le_refl (bundleMeasure canonicalCostWeights cand + 1))]
    · intro _ b
      unfold checkRatchetBundleCost
      change (if b < termNodeCount witnessTerm then
          JudgeVerdict.refused RatchetJudgeErr.insufficientBudget
        else if termNodeCount witnessTerm < termNodeCount witnessTerm then
          .refused .astTooLarge
        else if !(digest256Eq (termStructuralDigest witnessTerm) (termStructuralDigest witnessTerm)) then
          .refused .forgedCodeDigest
        else if !(digest256Eq (termStructuralDigest witnessTerm) dig2) then
          .refused .claimDigestMismatch
        else if decide (bundleMeasure canonicalCostWeights cand + 1 ≤
                        bundleMeasure canonicalCostWeights cand + 1) then
          .ok
        else .refused .costDropUnmet) ≠ .ok
      by_cases hB : b < termNodeCount witnessTerm
      · simp only [hB, ↓reduceIte]; intro h; cases h
      · have hNotLt : ¬ (termNodeCount witnessTerm < termNodeCount witnessTerm) := Nat.lt_irrefl _
        simp only [hB, hNotLt, ↓reduceIte, hDigSelf, Bool.not_true, Bool.false_eq_true,
          hDigDiff, Bool.not_false]
        intro h; cases h
  inhabited_good := by
    let dig1 : Digest256 := termStructuralDigest witnessTerm
    let cand : UpgradeBundle Sig Φ Δ pIn pOut retTy sec := ⟨dig1, witnessTerm⟩
    let nNodes : Nat := termNodeCount witnessTerm
    let curCost : Nat := bundleMeasure canonicalCostWeights cand
    let clGood : RatchetCostClaim := ⟨curCost + 1, 1, nNodes, dig1⟩
    refine ⟨.kernelOnly, nNodes, clGood, cand, ?_⟩
    unfold checkRatchetBundleCost
    have hNotLt : ¬ (termNodeCount witnessTerm < termNodeCount witnessTerm) := Nat.lt_irrefl _
    have hDigSelf : digest256Eq (termStructuralDigest witnessTerm) (termStructuralDigest witnessTerm) = true :=
      (digest256Eq_eq_true_iff _ _).mpr rfl
    change (if termNodeCount witnessTerm < termNodeCount witnessTerm then
        JudgeVerdict.refused RatchetJudgeErr.insufficientBudget
      else if termNodeCount witnessTerm < termNodeCount witnessTerm then
        .refused .astTooLarge
      else if !(digest256Eq (termStructuralDigest witnessTerm) (termStructuralDigest witnessTerm)) then
        .refused .forgedCodeDigest
      else if !(digest256Eq (termStructuralDigest witnessTerm) (termStructuralDigest witnessTerm)) then
        .refused .claimDigestMismatch
      else if decide (bundleMeasure canonicalCostWeights cand + 1 ≤
                      bundleMeasure canonicalCostWeights cand + 1) then
        .ok
      else .refused .costDropUnmet) = .ok
    simp only [hNotLt, ↓reduceIte, hDigSelf, Bool.not_true, Bool.false_eq_true,
      decide_eq_true (Nat.le_refl (bundleMeasure canonicalCostWeights cand + 1))]
  planted_bad := by
    let dig1 : Digest256 := termStructuralDigest witnessTerm
    let cand : UpgradeBundle Sig Φ Δ pIn pOut retTy sec := ⟨dig1, witnessTerm⟩
    let nNodes : Nat := termNodeCount witnessTerm
    let curCost : Nat := bundleMeasure canonicalCostWeights cand
    let clGood : RatchetCostClaim := ⟨curCost + 1, 1, nNodes, dig1⟩
    refine ⟨.kernelOnly, 0, clGood, cand, .insufficientBudget, ?_⟩
    unfold checkRatchetBundleCost
    dsimp only [cand, clGood]
    have hPos : 0 < termNodeCount witnessTerm := termNodeCount_pos witnessTerm
    simp only [hPos, ↓reduceIte]

end Aurora.OS

end
