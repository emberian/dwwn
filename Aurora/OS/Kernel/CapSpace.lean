module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Prelude.Basic
public import Aurora.Core.BunchedUmem

public section
namespace Aurora.OS

open Aurora.Core
open Aurora.Core.Umem
open Aurora.Prelude (Hash256)

/-! ## 1. Full-Width `Digest384` (`48 B`), Closure-Free `MembranePolicy`, & 5 `DataLeafKind`s -/

/-- Full-width 256-bit cryptographic digest unified with `Aurora.Prelude.Hash256` (`4 × UInt64`). -/
abbrev Digest256 := Hash256

/- Full-width 384-bit cryptographic digest (`6 × UInt64 = 48 B`, QROM collision-resistant carrier)
and collision-resistance predicates re-exported from `Aurora.Prelude.Basic` (`0` duplicate struct twins). -/
export Aurora.Prelude
  (Digest384 digest384Eq digest384Eq_eq_true_iff defaultCompress384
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
  ∀ sId e pId pGen,
    arena.slots sId = some e →
    e.parentSlot = some (pId, pGen) →
    ∃ pe, arena.slots pId = some pe ∧ pe.depth.val < e.depth.val

/-- Closed non-vacuous witness establishing `EpochArenaUpwardOnly` on a 2-level arena. -/
theorem epochArenaUpwardOnly_closed_witness :
    let rootSlot : EpochSlot := ⟨⟨0, by decide⟩, none, 1⟩
    let childSlot : EpochSlot := ⟨⟨1, by decide⟩, some (0, 1), 1⟩
    let arena : EpochArena :=
      { slots := fun i => if i == 0 then some rootSlot else if i == 1 then some childSlot else none }
    EpochArenaUpwardOnly arena := by
  intro rootSlot childSlot arena sId e pId pGen hS hP
  dsimp [arena] at hS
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
      exact ⟨rootSlot, rfl, by decide⟩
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
    obtain ⟨ep, hEp, hlt⟩ := hUp child e anc ancGen hChild hPar
    rw [hEa, Option.some.injEq] at hEp
    exact hEp.symm ▸ hlt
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
      obtain ⟨ep, hEp, h1⟩ := hUp child e mid midGen hChild hPar
      rw [hMid, Option.some.injEq] at hEp
      subst ep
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
  intro sId e pId pGen hS hP
  simp only [revokeEpochSlot] at hS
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
  obtain ⟨e0, hE0, hDepE, hParE⟩ := hS'
  rw [hParE] at hP
  obtain ⟨pe, hpe, hlt⟩ := hUp sId e0 pId pGen hE0 hP
  rw [hDepE]
  simp only [revokeEpochSlot, hpe]
  split
  · exact ⟨_, rfl, hlt⟩
  · exact ⟨_, rfl, hlt⟩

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

/-- Mint only into an unused slot and only from a live parent. Requiring existing
parent pointers to resolve prevents adding a slot from reviving a dangling edge. -/
@[expose] def mintDerivedCap (arena : EpochArena) (parent : DerivedCapEpoch) (fresh : Nat) :
    Option (EpochArena × DerivedCapEpoch) :=
  match arena.slots parent.slotIdx, arena.slots fresh with
  | some p, none =>
    if isEpochCapLive arena parent then
      if h : p.depth.val + 1 < 4 then
        let child : EpochSlot := ⟨⟨p.depth.val + 1, h⟩, some (parent.slotIdx, parent.mintedGen), 0⟩
        some (⟨fun i => if i = fresh then some child else arena.slots i⟩, ⟨fresh, 0⟩)
      else none
    else none
  | _, _ => none

theorem mintDerivedCap_preserves_upwardOnly (arena arena' : EpochArena)
    (parent child : DerivedCapEpoch) (fresh : Nat)
    (hUp : EpochArenaUpwardOnly arena)
    (hm : mintDerivedCap arena parent fresh = some (arena', child)) :
    EpochArenaUpwardOnly arena' := by
  unfold mintDerivedCap at hm
  cases hp : arena.slots parent.slotIdx <;> cases hf : arena.slots fresh <;>
    simp only [hp, hf] at hm
  all_goals first | contradiction | skip
  split at hm
  case isFalse => contradiction
  split at hm
  case isFalse => contradiction
  simp only [Option.some.injEq, Prod.mk.injEq] at hm
  obtain ⟨rfl, rfl⟩ := hm
  intro s e i g he hi
  dsimp only at he ⊢
  split at he
  · cases he
    cases hi
    have hn : parent.slotIdx ≠ fresh := by intro h; rw [h, hf] at hp; cases hp
    rw [ite_eq_right hn]
    exact ⟨_, hp, Nat.lt_succ_self _⟩
  · obtain ⟨p, hP, hlt⟩ := hUp s e i g he hi
    have hn : i ≠ fresh := by intro h; rw [h, hf] at hP; cases hP
    rw [ite_eq_right hn]
    exact ⟨_, hP, hlt⟩

theorem mintDerivedCap_depth_and_reuse_rejected :
    let full : EpochArena := ⟨fun i => if i = 0 then some ⟨3, none, 0⟩ else none⟩
    let root : EpochArena := ⟨fun i => if i = 0 then some ⟨0, none, 0⟩ else none⟩
    mintDerivedCap full ⟨0, 0⟩ 1 = none ∧ mintDerivedCap root ⟨0, 0⟩ 0 = none ∧
      (mintDerivedCap root ⟨0, 0⟩ 1).any (fun p => isEpochCapLive p.1 p.2) = true :=
  ⟨rfl, rfl, rfl⟩

/-- A derivation root for a freshly created object: an unused slot at depth zero
with no parent. Slots already in the arena are left alone. -/
@[expose] def mintRootEpoch (arena : EpochArena) (fresh : Nat) : EpochArena :=
  ⟨fun i => if i = fresh then
      (match arena.slots i with
       | none => some ⟨0, none, 0⟩
       | some e => some e)
    else arena.slots i⟩

theorem mintRootEpoch_preserves_upwardOnly (arena : EpochArena) (fresh : Nat)
    (hUp : EpochArenaUpwardOnly arena) : EpochArenaUpwardOnly (mintRootEpoch arena fresh) := by
  intro s e i g he hi
  have old : ∀ j x, arena.slots j = some x → (mintRootEpoch arena fresh).slots j = some x := by
    intro j x hx
    simp only [mintRootEpoch]
    split
    · rename_i eq
      subst eq
      rw [hx]
    · exact hx
  simp only [mintRootEpoch] at he
  split at he
  · rename_i eq
    subst eq
    cases hs : arena.slots s with
    | none =>
      rw [hs] at he
      cases he
      cases hi
    | some x =>
      rw [hs] at he
      cases he
      obtain ⟨p, hp, lt⟩ := hUp s e i g hs hi
      exact ⟨p, old i p hp, lt⟩
  · obtain ⟨p, hp, lt⟩ := hUp s e i g he hi
    exact ⟨p, old i p hp, lt⟩

/-- A root minted into an unused slot is live at generation zero. -/
theorem mintRootEpoch_live (arena : EpochArena) (fresh : Nat) (unused : arena.slots fresh = none) :
    isEpochCapLive (mintRootEpoch arena fresh) ⟨fresh, 0⟩ = true := by
  simp [isEpochCapLive, isEpochCapLiveAux, mintRootEpoch, unused]

theorem mintRootEpoch_isSome_self (arena : EpochArena) (fresh : Nat) :
    ((mintRootEpoch arena fresh).slots fresh).isSome = true := by
  simp only [mintRootEpoch, ↓reduceIte]
  cases arena.slots fresh <;> rfl

/-- Minting never removes a slot from the arena. -/
theorem mintRootEpoch_isSome_mono (arena : EpochArena) (fresh i : Nat)
    (h : (arena.slots i).isSome = true) : ((mintRootEpoch arena fresh).slots i).isSome = true := by
  by_cases eq : i = fresh
  · rw [eq]
    exact mintRootEpoch_isSome_self arena fresh
  · simp only [mintRootEpoch, eq, ↓reduceIte]
    exact h

theorem mintDerivedCap_isSome {arena arena' : EpochArena} {parent child : DerivedCapEpoch}
    {fresh : Nat} (hm : mintDerivedCap arena parent fresh = some (arena', child)) :
    child.slotIdx = fresh ∧ (arena'.slots fresh).isSome = true ∧
      ∀ i, (arena.slots i).isSome = true → (arena'.slots i).isSome = true := by
  unfold mintDerivedCap at hm
  cases hp : arena.slots parent.slotIdx <;> cases hf : arena.slots fresh <;>
    simp only [hp, hf] at hm
  all_goals first | contradiction | skip
  split at hm
  case isFalse => contradiction
  split at hm
  case isFalse => contradiction
  simp only [Option.some.injEq, Prod.mk.injEq] at hm
  obtain ⟨rfl, rfl⟩ := hm
  refine ⟨rfl, by simp, ?_⟩
  intro i hi
  by_cases eq : i = fresh
  · simp [eq]
  · simp only [eq, ↓reduceIte]
    exact hi

theorem revokeEpochSlot_isSome (arena : EpochArena) (target i : Nat) :
    ((revokeEpochSlot arena target).slots i).isSome = (arena.slots i).isSome := by
  simp only [revokeEpochSlot]
  split
  · cases arena.slots i <;> rfl
  · rfl

/-! ### Slots only move forward

An arena operation never rewrites the parent of a slot and never lowers its
generation. A dead generation therefore stays dead, together with everything
derived from it, whatever happens later. -/

@[expose] def EpochArenaExtends (a b : EpochArena) : Prop :=
  ∀ i e, a.slots i = some e →
    ∃ e', b.slots i = some e' ∧ e'.parentSlot = e.parentSlot ∧ e.curGen ≤ e'.curGen

theorem EpochArenaExtends.refl (a : EpochArena) : EpochArenaExtends a a :=
  fun _ e h => ⟨e, h, rfl, Nat.le_refl _⟩

theorem EpochArenaExtends.trans {a b c : EpochArena} (h : EpochArenaExtends a b)
    (k : EpochArenaExtends b c) : EpochArenaExtends a c := fun i e he => by
  obtain ⟨e1, h1, p1, g1⟩ := h i e he
  obtain ⟨e2, h2, p2, g2⟩ := k i e1 h1
  exact ⟨e2, h2, p2.trans p1, Nat.le_trans g1 g2⟩

theorem revokeEpochSlot_extends (a : EpochArena) (target : Nat) :
    EpochArenaExtends a (revokeEpochSlot a target) := fun i e he => by
  simp only [revokeEpochSlot, he]
  split
  · exact ⟨_, rfl, rfl, Nat.le_succ _⟩
  · exact ⟨_, rfl, rfl, Nat.le_refl _⟩

theorem mintRootEpoch_extends (a : EpochArena) (fresh : Nat) :
    EpochArenaExtends a (mintRootEpoch a fresh) := fun i e he => by
  simp only [mintRootEpoch, he]
  split <;> exact ⟨_, rfl, rfl, Nat.le_refl _⟩

theorem mintDerivedCap_extends {a b : EpochArena} {parent child : DerivedCapEpoch} {fresh : Nat}
    (h : mintDerivedCap a parent fresh = some (b, child)) : EpochArenaExtends a b := by
  intro i e he
  unfold mintDerivedCap at h
  split at h
  · rename_i _ unused
    split at h
    · split at h
      · cases h
        have ne : i ≠ fresh := fun eq => by rw [eq, unused] at he; cases he
        exact ⟨e, (ite_eq_right ne).trans he, rfl, Nat.le_refl _⟩
      · cases h
    · cases h
  · cases h

/-- A live derivation epoch names an existing slot at its current generation. -/
theorem isEpochCapLiveAux_slot {arena : EpochArena} :
    ∀ {fuel slot gen : Nat}, isEpochCapLiveAux arena fuel slot gen = true →
      ∃ et, arena.slots slot = some et ∧ et.curGen = gen
  | 0, _, _, h => by cases h
  | fuel + 1, slot, gen, h => by
    unfold isEpochCapLiveAux at h
    split at h
    · cases h
    · rename_i et hs
      split at h
      · cases h
      · rename_i hgen
        exact ⟨et, hs, by simpa using hgen⟩

theorem isEpochCapLive_slot {arena : EpochArena} {e : DerivedCapEpoch}
    (h : isEpochCapLive arena e = true) :
    ∃ et, arena.slots e.slotIdx = some et ∧ et.curGen = e.mintedGen :=
  isEpochCapLiveAux_slot h

/-- Liveness of a slot is liveness of its whole parent chain: every ancestor
named by a parent pointer still has the generation the pointer recorded. -/
theorem isEpochCapLiveAux_ancestor {arena : EpochArena} {child childGen anc ancGen : Nat}
    (path : EpochParentPath arena child childGen anc ancGen) :
    ∀ {fuel : Nat}, isEpochCapLiveAux arena fuel child childGen = true →
      ∃ et, arena.slots anc = some et ∧ et.curGen = ancGen := by
  have up : ∀ {fuel s g p pg : Nat} {e : EpochSlot}, arena.slots s = some e →
      e.parentSlot = some (p, pg) → isEpochCapLiveAux arena fuel s g = true →
      ∃ fuel', isEpochCapLiveAux arena fuel' p pg = true := by
    intro fuel s g p pg e hs hp h
    cases fuel with
    | zero => cases h
    | succ fuel =>
      simp only [isEpochCapLiveAux, hs, hp] at h
      split at h
      · cases h
      · exact ⟨fuel, h⟩
  induction path with
  | one child anc childGen ancGen e hChild _ hPar =>
    intro fuel h
    obtain ⟨_, h'⟩ := up hChild hPar h
    exact isEpochCapLiveAux_slot h'
  | cons child mid anc childGen midGen ancGen e hChild _ hPar _ ih =>
    intro fuel h
    obtain ⟨_, h'⟩ := up hChild hPar h
    exact ih h'

/-- **A dead generation stays dead.** Once slot `target` has moved past `oldGen`,
no later arena accepts that generation or a capability whose parent chain, in
the later arena, passes through it. -/
theorem epochArena_dead_forever {now later : EpochArena} (ext : EpochArenaExtends now later)
    {target oldGen : Nat} {et : EpochSlot} (slot : now.slots target = some et)
    (dead : oldGen < et.curGen) {cap : DerivedCapEpoch} (live : isEpochCapLive later cap = true) :
    cap ≠ ⟨target, oldGen⟩ ∧
      ¬ EpochParentPath later cap.slotIdx cap.mintedGen target oldGen := by
  obtain ⟨e', h', _, grow⟩ := ext target et slot
  have past : ∀ e'', later.slots target = some e'' → e''.curGen ≠ oldGen := fun e'' h eq => by
    rw [h'] at h
    cases h
    exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le dead (eq ▸ grow))
  constructor
  · intro eq
    rw [eq] at live
    obtain ⟨e'', h, g⟩ := isEpochCapLive_slot live
    exact past e'' h g
  · intro path
    obtain ⟨e'', h, g⟩ := isEpochCapLiveAux_ancestor path live
    exact past e'' h g

/-- Target descriptor occupying one slot of a 16-ary `CapNode16` (zero host closures). -/
inductive CapTarget where
  | empty
  | dataLeaf     (leaf : DataLeafKind)
  | subNode      (nodeId : Nat) (epoch : DerivedCapEpoch)
  | cellEndpoint (interfaceVk : Hash256) (endpointId : Nat) (wcet : Nat) (membrane : MembranePolicy) (epoch : DerivedCapEpoch)
  | remoteMount  (portalId : Nat) (remotePrefix : List Nib) (interfaceVk : Hash256) (membrane : MembranePolicy) (epoch : DerivedCapEpoch)
  | soonMount    (slotIdx : Nat) (expectedGen : Nat) (interfaceVk : Hash256) (membrane : MembranePolicy) (epoch : DerivedCapEpoch)
  | mountStub    (childBank childGen : Nat) (subrootIdx : Nat) (membrane : MembranePolicy) (epoch : DerivedCapEpoch)
  deriving DecidableEq, Repr, Inhabited

/-- Lossless framing. Every alternative has fixed arity except the remote
prefix, which is the final component. Naturals are still arbitrary precision. -/
@[expose] def CapTarget.frame : CapTarget → List Nat
  | .empty => [0]
  | .dataLeaf (.rwTwistPage d) => 1 :: digest d
  | .dataLeaf (.roShoutPage d) => 2 :: digest d
  | .dataLeaf (.confluentJoin v) => [3, v.toNat]
  | .dataLeaf (.anchoredCells d) => 4 :: digest d
  | .dataLeaf (.fheRegion d) => 5 :: digest d
  | .subNode i e => [6, i, e.slotIdx, e.mintedGen]
  | .cellEndpoint vk i w m e => 7 :: i :: w :: authority vk m e []
  | .remoteMount i path vk m e => 8 :: i :: authority vk m e (path.map Fin.val)
  | .soonMount i g vk m e => 9 :: i :: g :: authority vk m e []
  | .mountStub b g i m e => 10 :: b :: g :: i :: policy m e []
where
  digest (d : Digest384) :=
    [d.w0.toNat, d.w1.toNat, d.w2.toNat, d.w3.toNat, d.w4.toNat, d.w5.toNat]
  policy (m : MembranePolicy) (e : DerivedCapEpoch) (tail : List Nat) :=
    m.allowedTagMask.toNat :: m.attenuateRights.toNat :: m.maxCallWcet ::
      m.readOnlySensory.toNat :: e.slotIdx :: e.mintedGen :: tail
  authority (vk : Hash256) (m : MembranePolicy) (e : DerivedCapEpoch) (tail : List Nat) :=
    vk.w0.toNat :: vk.w1.toNat :: vk.w2.toNat :: vk.w3.toNat :: policy m e tail

private theorem pathFrame_inj (p q : List Nib) :
    p.map Fin.val = q.map Fin.val ↔ p = q := by
  induction p generalizing q with
  | nil => cases q <;> simp
  | cons x xs ih => cases q <;> simp [ih, Fin.ext_iff]

private theorem boolFrame_inj (a b : Bool) : a.toNat = b.toNat ↔ a = b := by cases a <;> cases b <;> decide


private theorem digestFrame_inj (x y : Digest384) :
    CapTarget.frame.digest x = CapTarget.frame.digest y ↔ x = y := by
  cases x; cases y
  simp [CapTarget.frame.digest, UInt64.toNat_inj]

private theorem policyFrame_inj (a b : MembranePolicy) (e f : DerivedCapEpoch) (s t : List Nat) :
    CapTarget.frame.policy a e s = CapTarget.frame.policy b f t ↔
      a = b ∧ e = f ∧ s = t := by
  cases a; cases b; cases e; cases f
  simp [CapTarget.frame.policy, BitVec.toNat_inj, boolFrame_inj, and_assoc]

private theorem authorityFrame_inj (x y : Hash256) (a b : MembranePolicy)
    (e f : DerivedCapEpoch) (s t : List Nat) :
    CapTarget.frame.authority x a e s = CapTarget.frame.authority y b f t ↔
      x = y ∧ a = b ∧ e = f ∧ s = t := by
  cases x; cases y
  simp only [CapTarget.frame.authority, List.cons.injEq, policyFrame_inj, UInt64.toNat_inj,
    Aurora.Prelude.Hash256.mk.injEq, and_assoc]

set_option maxHeartbeats 800000 in
theorem CapTarget.frame_injective {a b : CapTarget} (h : a.frame = b.frame) : a = b := by
  cases a <;> cases b
  all_goals
    first | cases ‹DataLeafKind› | skip
  all_goals
    first | cases ‹DataLeafKind› | skip
  all_goals
    simp [CapTarget.frame,
      digestFrame_inj, policyFrame_inj, authorityFrame_inj, UInt64.toNat_inj, pathFrame_inj] at h
  case subNode.subNode i e j f => cases e; cases f; grind
  all_goals grind


/-- 16-ary fixed-guard capability node bound to an owning `SpaceBank`. -/
structure CapNode16 where
  guardPrefix : List Nib
  bankId      : Nat
  bankGen     : Nat := 0
  slots       : Fin 16 → CapTarget

/-- Outcome of bounded suffix-forwarding capability lookup (`resolveCap`). -/
inductive CapResolveResult where
  | endpoint      (interfaceVk : Hash256) (endpointId : Nat) (wcet : Nat)
                  (remainingSuffix : List Nib) (membrane : MembranePolicy) (epoch : DerivedCapEpoch)
  | remote        (portalId : Nat) (remotePrefix : List Nib) (interfaceVk : Hash256)
                  (remainingSuffix : List Nib) (membrane : MembranePolicy) (epoch : DerivedCapEpoch)
  | soonPipelined (slotIdx : Nat) (expectedGen : Nat) (interfaceVk : Hash256)
                  (remainingSuffix : List Nib) (membrane : MembranePolicy) (epoch : DerivedCapEpoch)
  | passiveData   (leaf : DataLeafKind) (remainingSuffix : List Nib) (membrane : MembranePolicy)
  | revokedBank   (bankId : Nat)
  | revokedEpoch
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
  generation    : Nat := 0
  parentGeneration : Nat := 0
  deriving DecidableEq, Repr, Inhabited

/-- Hierarchical `SpaceBankTable` enforcing bounded-depth ancestor liveness checks. -/
structure SpaceBankTable where
  maxDepth : Nat
  entries  : Nat → Option SpaceBankEntry
  epochs   : EpochArena := ⟨fun _ => none⟩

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
        | some parentId => isBankLiveAux entries fuel parentId &&
            (entries parentId).any (fun p => p.generation == e.parentGeneration)

/-- Full ancestor-chain liveness check for `bankId` in `tbl`. -/
@[expose] def isBankLive (tbl : SpaceBankTable) (bankId : Nat) : Bool :=
  isBankLiveAux tbl.entries (tbl.maxDepth + 1) bankId

/-- $O(1)$ `SpaceBank` revocation disabling a bank entry and bumping its generation
without mutating any host `CapNode16` or scanning descendants. -/
@[expose] def revokeBank (tbl : SpaceBankTable) (targetBank : Nat) : SpaceBankTable :=
  { tbl with
    entries := fun b =>
      if b == targetBank then
        match tbl.entries b with
        | none => none
        | some e => some { e with alive := false, generation := e.generation + 1 }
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
    let rootE : SpaceBankEntry := ⟨none, true, 4096, 64, 0, 0, 0⟩
    let childE : SpaceBankEntry := ⟨some 0, true, 1024, 16, 1, 0, 0⟩
    let entries : Nat → Option SpaceBankEntry := fun b =>
      if b == 0 then some rootE else if b == 1 then some childE else none
    IsBankAncestor entries 0 1 :=
  IsBankAncestor.step 0 0 1 ⟨some 0, true, 1024, 16, 1, 0, 0⟩ rfl rfl (IsBankAncestor.self 0)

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
          have ha := ih fuel'
          simp only [revokeBank] at ha
          rw [ha, Bool.false_and]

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

/-- Check the full bank ancestry and the generation captured by an owning node or mount. -/
@[expose] def isBankGenerationLive (banks : SpaceBankTable) (bankId expectedGen : Nat) : Bool :=
  isBankLive banks bankId && (banks.entries bankId).any (fun e => e.generation == expectedGen)

/-- Re-enable a previously revoked bank, retaining the generation bump from revocation. -/
@[expose] def reuseBank (banks : SpaceBankTable) (bankId : Nat) : SpaceBankTable :=
  { banks with entries := fun i =>
      if i = bankId then (banks.entries i).map (fun e => { e with alive := true })
      else banks.entries i }

theorem reuseBank_rejects_previous_generation (banks : SpaceBankTable)
    (id : Nat) (e : SpaceBankEntry) (h : banks.entries id = some e) :
    isBankGenerationLive (reuseBank (revokeBank banks id) id) id e.generation = false := by
  simp [isBankGenerationLive, reuseBank, revokeBank, h]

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
      if !(isBankGenerationLive banks node.bankId node.bankGen) then
        .revokedBank node.bankId
      else
        match stripGuardPrefix node.guardPrefix nibbles with
        | none => .guardMismatch
        | some [] => .notFound
        | some (idx :: rest) =>
          match node.slots idx with
          | .empty => .notFound
          | .dataLeaf leaf => .passiveData leaf rest accMembrane
          | .cellEndpoint vk epId wcet m epoch =>
            if isEpochCapLive banks.epochs epoch then
              .endpoint vk epId wcet rest (accMembrane.compose m) epoch
            else .revokedEpoch
          | .remoteMount portalId rPrefix vk m epoch =>
            if isEpochCapLive banks.epochs epoch then
              .remote portalId rPrefix vk rest (accMembrane.compose m) epoch
            else .revokedEpoch
          | .soonMount slotIdx expGen vk m epoch =>
            if isEpochCapLive banks.epochs epoch then
              .soonPipelined slotIdx expGen vk rest (accMembrane.compose m) epoch
            else .revokedEpoch
          | .subNode nextId epoch =>
            if isEpochCapLive banks.epochs epoch then
              resolveCapAux banks nodes accMembrane hops nextId rest
            else .revokedEpoch
          | .mountStub childBank childGen subrootIdx m epoch =>
            if !(isBankGenerationLive banks childBank childGen) then .revokedBank childBank
            else if isEpochCapLive banks.epochs epoch then
              resolveCapAux banks nodes (accMembrane.compose m) hops subrootIdx rest
            else .revokedEpoch

/-- Entry point for suffix-forwarding capability resolution starting from `initMembrane`. -/
@[expose] def resolveCap (banks : SpaceBankTable) (nodes : Nat → Option CapNode16)
    (initMembrane : MembranePolicy) (maxHops rootId : Nat) (nibbles : List Nib) : CapResolveResult :=
  resolveCapAux banks nodes initMembrane maxHops rootId nibbles

/-- Every invocable capability a resolution returns was live in the derivation
arena when it was read. A revoked epoch is therefore never the result. -/
theorem resolveCapAux_endpoint_live (banks : SpaceBankTable) (nodes : Nat → Option CapNode16) :
    ∀ (hops : Nat) (acc : MembranePolicy) (nodeId : Nat) (nibbles : List Nib)
      {vk : Hash256} {id w : Nat} {rest : List Nib} {m : MembranePolicy} {e : DerivedCapEpoch},
      resolveCapAux banks nodes acc hops nodeId nibbles = .endpoint vk id w rest m e →
        isEpochCapLive banks.epochs e = true := by
  intro hops
  induction hops with
  | zero =>
    intro acc nodeId nibbles vk id w rest m e h
    cases h
  | succ hops ih =>
    intro acc nodeId nibbles vk id w rest m e h
    unfold resolveCapAux at h
    repeat' (first
      | contradiction
      | (cases h; done)
      | (exact ih _ _ _ h)
      | (cases h; assumption)
      | split at h)

/-- **Zero-Authority `DataLeaf` Invariant (`resolveCap_dataLeaf_cannot_invoke`):**
Any `.dataLeaf` slot (across all 5 `DataLeafKind`s and any trailing suffix `rest`) resolves strictly
to `.passiveData` and can never produce an invocable `.endpoint`, `.remote`, or `.soonPipelined`. -/
theorem resolveCap_dataLeaf_cannot_invoke
    (banks : SpaceBankTable) (nodes : Nat → Option CapNode16)
    (initMem : MembranePolicy) (hops rootId : Nat)
    (idx : Nib) (rest : List Nib) (leaf : DataLeafKind) (node : CapNode16)
    (hRoot : nodes rootId = some node)
    (hAlive : isBankGenerationLive banks node.bankId node.bankGen = true)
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
    (hops rootId targetBank childBank childGen subRoot : Nat) (epoch : DerivedCapEpoch)
    (idx : Nib) (rest : List Nib) (node : CapNode16)
    (hAnc : IsBankAncestor banks.entries targetBank childBank)
    (hRoot : nodes rootId = some node)
    (hHostAlive : isBankGenerationLive (revokeBank banks targetBank) node.bankId node.bankGen = true)
    (hGuard : node.guardPrefix = [])
    (hMount : node.slots idx = .mountStub childBank childGen subRoot stubMem epoch) :
    resolveCap (revokeBank banks targetBank) nodes initMem (hops + 1) rootId (idx :: rest) =
      .revokedBank childBank := by
  have hChildDead : isBankLive (revokeBank banks targetBank) childBank = false :=
    revokeBank_kills_descendant banks targetBank childBank hAnc
  have hDead : isBankGenerationLive (revokeBank banks targetBank) childBank childGen = false := by
    simp only [isBankGenerationLive, hChildDead, Bool.false_and]
  simp [resolveCap, resolveCapAux, hRoot, hHostAlive, hGuard, stripGuardNibs, hMount, hDead]

/-- Direct corollary for immediate child-bank revocation (`childBank = targetBank`). -/
theorem revokeBank_o1_severs_mount
    (banks : SpaceBankTable) (nodes : Nat → Option CapNode16)
    (initMem stubMem : MembranePolicy)
    (hops rootId childBank childGen subRoot : Nat) (epoch : DerivedCapEpoch)
    (idx : Nib) (rest : List Nib) (node : CapNode16)
    (hRoot : nodes rootId = some node)
    (hHostAlive : isBankGenerationLive (revokeBank banks childBank) node.bankId node.bankGen = true)
    (hGuard : node.guardPrefix = [])
    (hMount : node.slots idx = .mountStub childBank childGen subRoot stubMem epoch) :
    resolveCap (revokeBank banks childBank) nodes initMem (hops + 1) rootId (idx :: rest) =
      .revokedBank childBank :=
  revokeBank_severs_descendant_subtree banks nodes initMem stubMem hops rootId childBank childBank
    childGen subRoot epoch idx rest node (IsBankAncestor.self childBank) hRoot hHostAlive hGuard hMount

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
    (hConsumerAlive : isBankGenerationLive (revokeBank banks producerBank) node.bankId node.bankGen = true)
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

/-- Unsigned base-128, least-significant group first. The high bit is a
continuation bit. Only values proved to fit are ever passed to the byte constructor. -/
@[expose] def capFieldBytes (n : Nat) : List UInt8 :=
  if h : n < 128 then [UInt8.ofFin ⟨n, Nat.lt_trans h (by decide)⟩]
  else UInt8.ofFin ⟨128 + n % 128, Nat.add_lt_add_left (Nat.mod_lt _ (by decide : 0 < 128)) 128⟩ ::
       capFieldBytes (n / 128)
termination_by n
decreasing_by
  exact Nat.div_lt_self (Nat.lt_of_lt_of_le (by decide : 0 < 128) (Nat.le_of_not_gt h)) (by decide)

private theorem capFieldBytes_cancel (a b : Nat) (xs ys : List UInt8)
    (h : capFieldBytes a ++ xs = capFieldBytes b ++ ys) : a = b ∧ xs = ys := by
  unfold capFieldBytes at h
  split at h <;> split at h <;>
    obtain ⟨he, ht⟩ := List.cons.inj h <;>
    have hm := congrArg UInt8.toNat he
  · exact ⟨hm, ht⟩
  · change a = 128 + b % 128 at hm
    omega
  · change 128 + a % 128 = b at hm
    omega
  · change 128 + a % 128 = 128 + b % 128 at hm
    have ⟨hd, hs⟩ := capFieldBytes_cancel (a / 128) (b / 128) xs ys ht
    exact ⟨by omega, hs⟩
termination_by a
decreasing_by omega

private theorem capFieldBytes_list_inj (as bs : List Nat)
    (h : as.flatMap capFieldBytes = bs.flatMap capFieldBytes) : as = bs := by
  induction as generalizing bs with
  | nil =>
    cases bs with
    | nil => rfl
    | cons b bs =>
      rw [List.flatMap_cons, capFieldBytes] at h
      split at h <;> cases h
  | cons a as ih =>
    cases bs with
    | nil =>
      rw [List.flatMap_cons, capFieldBytes] at h
      split at h <;> cases h
    | cons b bs =>
      obtain ⟨rfl, ht⟩ := capFieldBytes_cancel a b (as.flatMap capFieldBytes)
        (bs.flatMap capFieldBytes) h
      rw [ih bs ht]

/-- Effective policy followed by the exact tagged target, including all six
words of each page root and all limbs of unbounded identifiers. -/
@[expose] def capTerminalBytes (m : MembranePolicy) (t : CapTarget) : ByteArray :=
  let fields := m.allowedTagMask.toNat :: m.attenuateRights.toNat :: m.maxCallWcet ::
                m.readOnlySensory.toNat :: t.frame
  ⟨(fields.flatMap capFieldBytes).toArray⟩

theorem capTerminalBytes_injective {m n : MembranePolicy} {a b : CapTarget}
    (h : capTerminalBytes m a = capTerminalBytes n b) : m = n ∧ a = b := by
  have hList := congrArg (fun buf => buf.data.toList) h
  simp only [capTerminalBytes, List.toList_toArray] at hList
  have ht := capFieldBytes_list_inj _ _ hList
  cases m
  cases n
  simp only [List.cons.injEq, BitVec.toNat_inj, boolFrame_inj] at ht
  obtain ⟨rfl, rfl, rfl, rfl, ha⟩ := ht
  exact ⟨rfl, CapTarget.frame_injective ha⟩

@[expose] def CapTarget.isSensory : CapTarget → Bool
  | .dataLeaf (.roShoutPage _) => true
  | _ => false

/-- A route to a promise is an exclusive capability, distinct from direct
ownership of its pending slot. Only content-pinned sensory pages duplicate. -/
@[expose] def capTerminalView (m : MembranePolicy) (t : CapTarget) : UmemView :=
  let bytes := capTerminalBytes m t
  if t.isSensory then
    .roSensory bytes
  else .exclLeaf (.anchoredCell bytes)

theorem capTerminalView_injective {m n : MembranePolicy} {a b : CapTarget}
    (h : capTerminalView m a = capTerminalView n b) : m = n ∧ a = b := by
  unfold capTerminalView at h
  dsimp only at h
  split at h <;> split at h <;> simp only [reduceCtorEq, UmemView.roSensory.injEq,
    UmemView.exclLeaf.injEq, ExclKind.anchoredCell.injEq] at h
  all_goals first | contradiction | exact capTerminalBytes_injective h

/-- Semantic leaf observation paired with the entire unconsumed local suffix.
Remote prefixes and suffixes stay separate until forwarding. -/
@[expose] def CapResolveResult.terminalView : CapResolveResult → Option (UmemView × NibPath)
  | .passiveData leaf rest m => some (capTerminalView m (.dataLeaf leaf), rest)
  | .endpoint vk id w rest m e => some (capTerminalView m (.cellEndpoint vk id w m e), rest)
  | .remote id pre vk rest m e => some (capTerminalView m (.remoteMount id pre vk m e), rest)
  | .soonPipelined i g vk rest m e => some (capTerminalView m (.soonMount i g vk m e), rest)
  | .notFound | .revokedBank _ | .revokedEpoch | .guardMismatch | .hopLimitExceeded => none

theorem CapResolveResult.terminalView_some_injective (a b : CapResolveResult)
    (v : UmemView) (s : NibPath)
    (ha : a.terminalView = some (v, s)) (hb : b.terminalView = some (v, s)) : a = b := by
  cases a <;> cases b <;> simp only [terminalView, Option.some.injEq,
    Prod.mk.injEq, reduceCtorEq] at ha hb
  all_goals first | contradiction | skip
  all_goals
    obtain ⟨rfl, rfl⟩ := ha
    obtain ⟨h, rfl⟩ := hb
    obtain ⟨rfl, hh⟩ := capTerminalView_injective h
    cases hh <;> rfl

/-- Project only live targets. The tree is independent of the eventual query,
and policies are composed as the projection descends through mount stubs. -/
@[expose] def capNodeToUmemView (banks : SpaceBankTable) (nodes : Nat → Option CapNode16)
    (acc : MembranePolicy) : Nat → Nat → UmemView
  | 0, _ => .hole
  | hops + 1, id =>
    match nodes id with
    | none => .hole
    | some n =>
      if !(isBankGenerationLive banks n.bankId n.bankGen) then .hole else
      .capNode (nibsToGuardBits n.guardPrefix) n.guardPrefix.length n.bankId (fun i =>
        match n.slots i with
        | .empty => .hole
        | .dataLeaf leaf => capTerminalView acc (.dataLeaf leaf)
        | .cellEndpoint vk ep w m e =>
          if isEpochCapLive banks.epochs e then
            capTerminalView (acc.compose m) (.cellEndpoint vk ep w (acc.compose m) e)
          else .hole
        | .remoteMount p pre vk m e =>
          if isEpochCapLive banks.epochs e then
            capTerminalView (acc.compose m) (.remoteMount p pre vk (acc.compose m) e)
          else .hole
        | .soonMount s g vk m e =>
          if isEpochCapLive banks.epochs e then
            capTerminalView (acc.compose m) (.soonMount s g vk (acc.compose m) e)
          else .hole
        | .subNode child e =>
          if isEpochCapLive banks.epochs e then capNodeToUmemView banks nodes acc hops child
          else .hole
        | .mountStub bank gen child m e =>
          if !(isBankGenerationLive banks bank gen) then .hole
          else if isEpochCapLive banks.epochs e then
            capNodeToUmemView banks nodes (acc.compose m) hops child
          else .hole)

/-- Capability lookup needs a terminal. Stopping at an internal node grants
nothing even if the structural resolver returns that node. -/
@[expose] def guardedTerminalOnly : Option UmemView → Option UmemView
  | some (.roSensory d) => some (.roSensory d)
  | some (.exclLeaf k) => some (.exclLeaf k)
  | none | some .hole | some (.capNode ..) => none

/-- First terminal along a guarded path, with its unconsumed suffix. -/
@[expose] def resolveGuardedTerminal (path : NibPath) : UmemView → Option (UmemView × NibPath)
  | .hole => none
  | .roSensory d => some (.roSensory d, path)
  | .exclLeaf k => some (.exclLeaf k, path)
  | .capNode gb gl _ slots =>
    match stripGuardNibs (guardBitsToNibs gb gl) path with
    | some (i :: rest) => resolveGuardedTerminal rest (slots i)
    | none | some [] => none

private theorem resolveGuardedTerminal_exact (path : NibPath) (tree leaf : UmemView) (suf : NibPath) :
    resolveGuardedTerminal path tree = some (leaf, suf) ↔
    ∃ stem, path = stem ++ suf ∧ guardedTerminalOnly (resolveGuardedView stem tree) = some leaf := by
  induction tree generalizing path with
  | hole => simp [resolveGuardedTerminal, resolveGuardedView, guardedTerminalOnly]
  | roSensory d | exclLeaf d =>
    constructor
    · intro h
      cases h
      exact ⟨[], rfl, rfl⟩
    · rintro ⟨stem, rfl, hs⟩
      cases stem with
      | nil => cases hs; rfl
      | cons => cases hs
  | capNode gb gl bank slots ih =>
    constructor
    · intro h
      rw [resolveGuardedTerminal] at h
      cases hs : stripGuardNibs (guardBitsToNibs gb gl) path with
      | none => rw [hs] at h; cases h
      | some tail =>
        rw [hs] at h
        cases tail with
        | nil => cases h
        | cons i rest =>
          obtain ⟨stem, hstem, hleaf⟩ := (ih i rest).mp h
          refine ⟨guardBitsToNibs gb gl ++ i :: stem, ?_, ?_⟩
          · rw [stripGuardNibs_eq_some_imp _ _ _ hs, hstem, List.append_assoc, List.cons_append]
          · rw [resolveGuardedView, stripGuardNibs_append_self]
            exact hleaf
    · rintro ⟨stem, rfl, hs⟩
      rw [resolveGuardedView] at hs
      cases h : stripGuardNibs (guardBitsToNibs gb gl) stem with
      | none => rw [h] at hs; cases hs
      | some tail =>
        rw [h] at hs
        cases tail with
        | nil => cases hs
        | cons i rest =>
          rw [stripGuardNibs_eq_some_imp _ _ _ h, List.append_assoc, List.cons_append,
            resolveGuardedTerminal, stripGuardNibs_append_self]
          exact (ih i (rest ++ suf)).mpr ⟨rest, rfl, hs⟩

private theorem resolveGuardedTerminal_leaf (path : NibPath) (m : MembranePolicy) (t : CapTarget) :
    resolveGuardedTerminal path (capTerminalView m t) = some (capTerminalView m t, path) := by
  unfold capTerminalView
  dsimp only
  split <;> rfl

theorem resolveCap_terminal_exact (banks : SpaceBankTable) (nodes : Nat → Option CapNode16)
    (init : MembranePolicy) (hops id : Nat) (path : NibPath) :
    (resolveCap banks nodes init hops id path).terminalView =
    resolveGuardedTerminal path (capNodeToUmemView banks nodes init hops id) := by
  unfold resolveCap
  induction hops generalizing id path init with
  | zero => rfl
  | succ hops ih =>
    rw [resolveCapAux, capNodeToUmemView]
    cases hn : nodes id with
    | none => rfl
    | some n =>
      dsimp only
      split
      · rfl
      rw [resolveGuardedTerminal, guardBitsToNibs_nibsToGuardBits]
      unfold stripGuardPrefix
      cases hs : stripGuardNibs n.guardPrefix path with
      | none => rfl
      | some tail =>
        cases tail with
        | nil => rfl
        | cons i rest =>
          dsimp only
          cases ht : n.slots i <;> dsimp only
          all_goals
            repeat' split
            all_goals first | exact ih _ _ _ | exact (resolveGuardedTerminal_leaf _ _ _).symm | rfl

/-- Exact agreement at every terminal prefix, for arbitrary guards, missing
nodes, revoked paths, remote prefixes and non-empty forwarded suffixes. -/
theorem resolveCap_agrees_with_resolveGuardedView (banks : SpaceBankTable)
    (nodes : Nat → Option CapNode16) (init : MembranePolicy) (hops id : Nat)
    (path : NibPath) (leaf : UmemView) (suf : NibPath) :
    (resolveCap banks nodes init hops id path).terminalView = some (leaf, suf) ↔
    ∃ stem, path = stem ++ suf ∧
      guardedTerminalOnly (resolveGuardedView stem (capNodeToUmemView banks nodes init hops id)) =
        some leaf := by
  rw [resolveCap_terminal_exact, resolveGuardedTerminal_exact]

theorem resolveCap_miss_iff_no_guarded_leaf (banks : SpaceBankTable)
    (nodes : Nat → Option CapNode16) (init : MembranePolicy) (hops id : Nat) (path : NibPath) :
    (resolveCap banks nodes init hops id path).terminalView = none ↔
    ∀ stem suf, path = stem ++ suf →
      guardedTerminalOnly (resolveGuardedView stem (capNodeToUmemView banks nodes init hops id)) =
        none := by
  constructor
  · intro h stem suf he
    cases hl : guardedTerminalOnly (resolveGuardedView stem (capNodeToUmemView banks nodes init hops id)) with
    | none => rfl
    | some leaf =>
      have hm := (resolveCap_agrees_with_resolveGuardedView banks nodes init hops id path leaf suf).mpr
        ⟨stem, he, hl⟩
      rw [h] at hm
      cases hm
  · intro h
    cases hr : (resolveCap banks nodes init hops id path).terminalView with
    | none => rfl
    | some p =>
      obtain ⟨leaf, suf⟩ := p
      obtain ⟨stem, he, hl⟩ :=
        (resolveCap_agrees_with_resolveGuardedView banks nodes init hops id path leaf suf).mp hr
      rw [h stem suf he] at hl
      cases hl

/-- IDs, portal tags, page kinds and the high word of a page root all matter. -/
theorem capTerminalView_rejects_truncated_ids_and_pages (vk : Hash256)
    (m : MembranePolicy) (e : DerivedCapEpoch) :
    capTerminalView m (.cellEndpoint vk 0 1 m e) ≠ capTerminalView m (.cellEndpoint vk 256 1 m e) ∧
    capTerminalView m (.cellEndpoint vk 7 1 m e) ≠ capTerminalView m (.remoteMount 7 [] vk m e) ∧
    capTerminalView m (.dataLeaf (.rwTwistPage ⟨0,0,0,0,0,0⟩)) ≠
      capTerminalView m (.dataLeaf (.rwTwistPage ⟨0,0,0,0,0,1⟩)) ∧
    capTerminalView m (.dataLeaf (.anchoredCells ⟨0,0,0,0,0,0⟩)) ≠
      capTerminalView m (.dataLeaf (.fheRegion ⟨0,0,0,0,0,0⟩)) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;> have he := (capTerminalView_injective h).2 <;> cases he

namespace CapChecks

@[expose] def banks : SpaceBankTable :=
  { maxDepth := 1
    entries := fun i =>
      if i = 2 then some ⟨some 1, true, 1, 1, 1, 0, 0⟩
      else if i < 2 then some ⟨none, true, 1, 1, 0, 0, 0⟩ else none
    epochs := ⟨fun i =>
      if i = 0 then some ⟨0, none, 0⟩
      else if i = 1 then some ⟨1, some (0, 0), 0⟩ else none⟩ }

@[expose] def policy : MembranePolicy := ⟨1, 1, 5, false⟩
@[expose] def vk : Hash256 := ⟨1, 2, 3, 4⟩
@[expose] def nodes (id : Nat) : Option CapNode16 :=
  if id = 0 then
    some ⟨[], 0, 0, fun i =>
      if i = 1 then .mountStub 1 0 1 policy ⟨1, 0⟩
      else if i = 2 then .remoteMount 7 [3] vk policy ⟨1, 0⟩
      else .soonMount 9 2 vk policy ⟨1, 0⟩⟩
  else some ⟨[], 1, 0, fun _ => .cellEndpoint vk 256 1 policy ⟨1, 0⟩⟩

theorem resolveCap_empty_path_is_not_a_terminal :
    resolveCap banks nodes policy 2 0 [] = .notFound ∧
    guardedTerminalOnly (resolveGuardedView [] (capNodeToUmemView banks nodes policy 2 0)) = none :=
  ⟨rfl, rfl⟩

theorem resolveCap_remote_suffix_exact :
    resolveCap banks nodes policy 2 0 [2, 4, 5] =
      .remote 7 [3] vk [4, 5] (policy.compose policy) ⟨1, 0⟩ ∧
    resolveGuardedView [2] (capNodeToUmemView banks nodes policy 2 0) =
      some (capTerminalView (policy.compose policy)
        (.remoteMount 7 [3] vk (policy.compose policy) ⟨1, 0⟩)) :=
  ⟨rfl, rfl⟩

theorem resolveCap_stale_mount_and_descendant_rejected :
    let reused := reuseBank (revokeBank banks 1) 1
    resolveCap banks nodes policy 2 0 [1, 0] =
      .endpoint vk 256 1 [] ((policy.compose policy).compose policy) ⟨1, 0⟩ ∧
    isBankLive reused 1 = true ∧ isBankLive reused 2 = false ∧
    resolveCap reused nodes policy 2 0 [1, 0] = .revokedBank 1 ∧
    resolveGuardedView [1, 0] (capNodeToUmemView reused nodes policy 2 0) = none :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem resolveCap_revoked_parent_epoch_rejected :
    let revoked := { banks with epochs := revokeEpochSlot banks.epochs 0 }
    resolveCap revoked nodes policy 2 0 [1, 0] = .revokedEpoch ∧
    resolveGuardedView [1, 0] (capNodeToUmemView revoked nodes policy 2 0) = none :=
  ⟨rfl, rfl⟩

end CapChecks

end Aurora.OS
end
