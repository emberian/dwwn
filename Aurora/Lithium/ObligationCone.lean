module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.BunchedUmem
public import Aurora.Lithium.EvalLi

/-!
# `Aurora.Lithium.ObligationCone` — Stratified Transitive Obligation-Cone & Mixin-Framing Engine

Mechanizes the compositional 3-layer proof-graph, stratified acyclic specification telescopes
(`DisplayedSelf.Mixin.Telescope`), exact dead-support reading (`Obend.Slot`), and incremental
recorded-read obligation-cone invalidation engine (`0` `Lean.*` imports, `0 sorry`, `0 partial`,
`0 Classical.choice` in `Type`):

1. **Layer 1 (Stratified Acyclic Spec Telescope — `SpecDef`, `SpecEnv`, `WfSpecTele`, `NoDupSpecIds`)**:
   Named specification nodes (`id`, `name`, `contract : LiAssertion`, `bodyDigest : UInt64`,
   `parentDeps : List Nat`) forming a stratified acyclic dependency graph where every `SpecDef`
   may cite earlier parent specifications (`SyscallSpec → CapNodeInv → PteDisjointInv`).
2. **Layer 2 (Refinement Outlines with Typed Holes — `ObligationStatus`, `RefineOutline`, `ProofTelescope`)**:
   Each outline specifies `owns`, `requires`, `ensures`, `targetSpecIds`, and either an open typed
   hole `.openHole holeName expectedGoal` or a discharged certificate
   `.discharged budget residualFrame recordedCone` holding the full transitive support cone.
3. **Layer 3 (Transitive Recorded-Read `MonotoneRecordedProjection` VC Checker, Mixin Layers, & Dead-Support Attribution)**:
   - `buildOutlineReadTree` recursively traverses `targetSpecIds` AND every transitive ancestor in
     `SpecDef.parentDeps` inside a causal `Umem.ReadTree Nat (Option SpecDef) _`, automatically
     recording the full transitive dependency cone in `checkOutlineProj`;
   - `dischargeOutline_sound`: if `dischargeOutline` succeeds, then for **every** spatial
     `UmemView` `v` satisfying `LiSat v (o.owns.sep o.requires)`, `evalLi_sound` guarantees
     spatial entailment of `o.ensures` AND every direct and transitive ancestor contract in `env`;
   - `SpecMixinLayer`, `applySpecMixinLayer`, `composeSpecMixin`, and
     **`mixin_override_preserves_disjoint_cones`**: overriding/extending specs via a mixin layer
     preserves every `.discharged` outline whose transitive `recordedCone` is disjoint from
     `M.allModifiedIds` verbatim and 100% semantically valid in `applySpecMixinLayer env M`
     without re-running `evalLi` (via `Umem.recordedProjection_frame_invariance` + `evalLi_sound`);
   - `edited_dependency_always_reopened` & `readOutline_blocked_exact`: editing any direct or
     transitive ancestor in `recordedCone` unconditionally reopens the outline and names the
     exact non-empty dead-support set `recordedCone ∩ editedIds`.
-/

public section

namespace Aurora.Lithium.ObligationCone

open Aurora.Core.Umem
open Aurora.Lithium

/-! ## 1. Layer 1: Stratified Acyclic Spec Telescope (`SpecDef`, `SpecEnv`, `WfSpecTele`) -/

/-- Layer-1 specification node in a stratified acyclic proof dependency telescope. -/
structure SpecDef where
  id         : Nat
  name       : String
  contract   : LiAssertion
  bodyDigest : UInt64
  parentDeps : List Nat := []
  deriving DecidableEq, Repr

instance : Inhabited SpecDef :=
  ⟨{ id := 0, name := "", contract := .emp, bodyDigest := 0, parentDeps := [] }⟩

/-- Functional specification graph environment mapping `SpecNodeId` to `Option SpecDef`. -/
abbrev SpecEnv := Nat → Option SpecDef

namespace SpecEnv

@[expose] def empty : SpecEnv := fun _ => none

@[expose] def insert (env : SpecEnv) (d : SpecDef) : SpecEnv :=
  fun k => if k == d.id then some d else env k

@[expose] def ofList (defs : List SpecDef) : SpecEnv :=
  defs.foldl SpecEnv.insert SpecEnv.empty

end SpecEnv

/-- Computable check that all `SpecDef.id`s in a telescope are distinct. -/
@[expose] def noDupSpecIdsB : List SpecDef → Bool
  | [] => true
  | d :: rest => rest.all (fun r => d.id != r.id) && noDupSpecIdsB rest

/-- Computable stratified acyclicity check (`DisplayedSelf.WfTele`):
every `SpecDef` only cites `parentDeps` defined strictly earlier in `seenIds`. -/
@[expose] def wfSpecTeleB (seenIds : List Nat) : List SpecDef → Bool
  | [] => true
  | d :: rest =>
    !(seenIds.contains d.id) && d.parentDeps.all (fun dep => seenIds.contains dep) &&
    wfSpecTeleB (d.id :: seenIds) rest

/-- Distinct specification IDs across a telescope (counterpart of `DisplayedSelf.NoDupLabels`). -/
@[expose] def NoDupSpecIds (specs : List SpecDef) : Prop :=
  noDupSpecIdsB specs = true

/-- Stratified acyclic specification telescope well-formedness (`DisplayedSelf.WfTele`). -/
@[expose] def WfSpecTele (seenIds : List Nat) (specs : List SpecDef) : Prop :=
  wfSpecTeleB seenIds specs = true

/-- Incremental specification mixin layer (`DisplayedSelf.MixinLayer`):
overrides existing specification nodes and optionally appends new downstream spec extensions. -/
structure SpecMixinLayer where
  overrides  : List SpecDef
  extensions : List SpecDef := []
  deriving DecidableEq, Repr, Inhabited

namespace SpecMixinLayer

@[expose] def identity : SpecMixinLayer := { overrides := [], extensions := [] }

@[expose] def overrideIds (M : SpecMixinLayer) : List Nat :=
  M.overrides.map SpecDef.id

@[expose] def allModifiedIds (M : SpecMixinLayer) : List Nat :=
  M.overrides.map SpecDef.id ++ M.extensions.map SpecDef.id

end SpecMixinLayer

/-- Apply a `SpecMixinLayer` to `env`: inserts extensions and then overrides (later overrides
take precedence, matching `DisplayedSelf.applyMixin`). -/
@[expose] def applySpecMixinLayer (env : SpecEnv) (M : SpecMixinLayer) : SpecEnv :=
  (M.extensions ++ M.overrides).foldl SpecEnv.insert env

/-- Associative composition of two specification mixin layers (`first` then `second`). -/
@[expose] def composeSpecMixin (first second : SpecMixinLayer) : SpecMixinLayer where
  -- Flatten the actual write order. Even an extension shadowing an earlier
  -- override must take effect at exactly the same point as in two applications.
  overrides  := first.extensions ++ first.overrides ++ second.extensions ++ second.overrides
  extensions := []

theorem applySpecMixinLayer_identity (env : SpecEnv) :
    applySpecMixinLayer env SpecMixinLayer.identity = env :=
  rfl

theorem composeSpecMixin_assoc (M N L : SpecMixinLayer) :
    composeSpecMixin (composeSpecMixin M N) L = composeSpecMixin M (composeSpecMixin N L) := by
  simp [composeSpecMixin, List.append_assoc]

theorem applySpecMixinLayer_compose (env : SpecEnv) (M N : SpecMixinLayer) :
    applySpecMixinLayer env (composeSpecMixin M N) =
      applySpecMixinLayer (applySpecMixinLayer env M) N := by
  simp only [applySpecMixinLayer, composeSpecMixin, List.nil_append, List.foldl_append]

private theorem foldl_insert_eq_of_not_mem :
    (ds : List SpecDef) → (env : SpecEnv) → (k : Nat) →
    (∀ d, d ∈ ds → d.id ≠ k) →
    ds.foldl SpecEnv.insert env k = env k
  | [], _, _, _ => rfl
  | d :: rest, env, k, hNe => by
    dsimp only [List.foldl]
    have hRest := foldl_insert_eq_of_not_mem rest (SpecEnv.insert env d) k
      (fun r hr => hNe r (.tail _ hr))
    rw [hRest]
    unfold SpecEnv.insert
    have hkd : (k == d.id) = false := beq_eq_false_iff_ne.mpr (Ne.symm (hNe d (.head _)))
    simp [hkd]

/-- Applying `SpecMixinLayer` leaves every spec node outside `M.allModifiedIds` bit-identical. -/
theorem applySpecMixinLayer_agree_outside (env : SpecEnv) (M : SpecMixinLayer) (k : Nat)
    (hNotMod : k ∉ M.allModifiedIds) :
    env k = applySpecMixinLayer env M k := by
  symm
  apply foldl_insert_eq_of_not_mem (M.extensions ++ M.overrides) env k
  intro d hd hEq
  subst hEq
  apply hNotMod
  unfold SpecMixinLayer.allModifiedIds
  rw [List.mem_append]
  cases List.mem_append.mp hd with
  | inl hExt => exact Or.inr (List.mem_map_of_mem hExt)
  | inr hOv  => exact Or.inl (List.mem_map_of_mem hOv)

/-! ## 2. Layer 2: Refinement Outlines with Typed Holes (`ObligationStatus`, `RefineOutline`) -/

/-- Full 64-bit SplitMix64 mixer for structural `LiAssertion` specification digests. -/
@[expose] def mixDigest64 (x : UInt64) : UInt64 :=
  let z1 := (x ^^^ (x >>> 30)) * (0xbf58476d1ce4e5b9 : UInt64)
  let z2 := (z1 ^^^ (z1 >>> 27)) * (0x94d049bb133111eb : UInt64)
  z2 ^^^ (z2 >>> 31)

/-- Hash a nibble path structurally into 64 bits (length-framed). -/
@[expose] def hashNibPath (p : NibPath) : UInt64 :=
  p.foldl (fun acc nib => mixDigest64 (acc ^^^ (UInt64.ofNat nib.val + 0x9e3779b97f4a7c15)))
    (mixDigest64 (UInt64.ofNat p.length + 0x243f6a8885a308d3))

/-- Structural cryptographic-style 64-bit digest of a `LiAssertion` (incorporating every
constructor tag, nibble path, root word, slot index, generation, and child assertion). -/
@[expose] def hashLiAssertion : LiAssertion → UInt64
  | .emp => mixDigest64 0x1001
  | .pureEq a b => mixDigest64 (0x2002 ^^^ mixDigest64 a ^^^ (mixDigest64 b * 0x9e3779b97f4a7c15))
  | .ownsAnchor p r => mixDigest64 (0x3003 ^^^ hashNibPath p ^^^ (mixDigest64 r * 0x517cc1b727220a95))
  | .holdsSensory p r => mixDigest64 (0x4004 ^^^ hashNibPath p ^^^ (mixDigest64 r * 0x517cc1b727220a95))
  | .ownsSoonSlot p s g =>
    mixDigest64 (0x5005 ^^^ hashNibPath p ^^^
      (mixDigest64 (UInt64.ofNat s) * 0x9e3779b97f4a7c15) ^^^
      (mixDigest64 (UInt64.ofNat g) * 0x517cc1b727220a95))
  | .sep P Q =>
    mixDigest64 (0x6006 ^^^ hashLiAssertion P ^^^ (hashLiAssertion Q * 0x9e3779b97f4a7c15))
  | .wand P Q =>
    mixDigest64 (0x7007 ^^^ hashLiAssertion P ^^^ (hashLiAssertion Q * 0x9e3779b97f4a7c15))

/-- Compute the structural `bodyDigest` of a `SpecDef` from its `id`, `contract`, and `parentDeps`. -/
@[expose] def computeSpecBodyDigest (sid : Nat) (contract : LiAssertion) (parentDeps : List Nat) : UInt64 :=
  let depsHash := parentDeps.foldl
    (fun acc d => mixDigest64 (acc ^^^ UInt64.ofNat d)) (mixDigest64 (UInt64.ofNat parentDeps.length))
  mixDigest64 (UInt64.ofNat sid ^^^ hashLiAssertion contract ^^^ (depsHash * 0x9e3779b97f4a7c15))

/-- `hashLiAssertion` distinguishes distinct anchor roots, nibble paths, and assertion constructors. -/
theorem hashLiAssertion_distinguishes_contracts :
    hashLiAssertion (.ownsAnchor [⟨0, by decide⟩, ⟨1, by decide⟩] 0xABCD) ≠
      hashLiAssertion (.ownsAnchor [⟨0, by decide⟩, ⟨1, by decide⟩] 0xABCE) ∧
    hashLiAssertion (.ownsAnchor [⟨0, by decide⟩, ⟨1, by decide⟩] 0xABCD) ≠
      hashLiAssertion (.ownsAnchor [⟨0, by decide⟩, ⟨2, by decide⟩] 0xABCD) ∧
    hashLiAssertion (.ownsAnchor [⟨0, by decide⟩] 0xABCD) ≠
      hashLiAssertion (.holdsSensory [⟨0, by decide⟩] 0xABCD) := by
  decide

/-- Discharge state of a Layer-2 refinement obligation (`Obend.Slot` separation of stored vs usable):
- `.openHole`: not yet discharged;
- `.discharged`: usable certificate with budget, residual frame, and recorded transitive cone;
- `.blocked`: previously discharged certificate invalidated by edits, preserving `prevBudget`,
  `prevResidual`, `recordedCone`, AND exact non-empty `deadSupports = cone ∩ editedIds`. -/
inductive ObligationStatus where
  | openHole   (holeName : String) (expectedGoal : LiAssertion)
  | discharged (budget : Nat) (residualFrame : UmemView) (recordedCone : List Nat)
  | blocked    (prevBudget : Nat) (prevResidual : UmemView) (recordedCone : List Nat)
               (deadSupports : List Nat)

namespace ObligationStatus

@[expose] def isDischarged : ObligationStatus → Bool
  | .openHole _ _ => false
  | .discharged _ _ _ => true
  | .blocked _ _ _ _ => false

@[expose] def isOpenHole : ObligationStatus → Bool
  | .openHole _ _ => true
  | .discharged _ _ _ => false
  | .blocked _ _ _ _ => false

@[expose] def isBlocked : ObligationStatus → Bool
  | .openHole _ _ => false
  | .discharged _ _ _ => false
  | .blocked _ _ _ _ => true

@[expose] def needsReproof : ObligationStatus → Bool
  | .discharged _ _ _ => false
  | .openHole _ _ | .blocked _ _ _ _ => true

@[expose] def recordedCone : ObligationStatus → List Nat
  | .openHole _ _ => []
  | .discharged _ _ cone => cone
  | .blocked _ _ cone _ => cone

@[expose] def deadSupports : ObligationStatus → List Nat
  | .openHole _ _ => []
  | .discharged _ _ _ => []
  | .blocked _ _ _ dead => dead

end ObligationStatus

/-- Layer-2 refinement outline connecting local spatial preconditions (`owns * requires`) to
postcondition `ensures` and referenced Layer-1 `targetSpecIds`. -/
structure RefineOutline where
  nodeId        : Nat
  name          : String
  owns          : LiAssertion
  requires      : LiAssertion
  ensures       : LiAssertion
  targetSpecIds : List Nat
  status        : ObligationStatus

/-- Layer-2 proof telescope: ordered list of compositional refinement outlines. -/
abbrev ProofTelescope := List RefineOutline

/-- Live support-based reading of an outline against an edited set (`Obend.Slot.Reading`):
distinguishes open holes, usable discharged outlines, and blocked outlines naming exact dead supports. -/
inductive OutlineReading where
  | openHole (holeName : String)
  | usable   (recordedCone : List Nat)
  | blocked  (deadSupports : List Nat)
  deriving DecidableEq, Repr

/-- Read an outline's live status against `editedIds`, naming exact dead supports `cone ∩ editedIds`. -/
@[expose] def readOutlineAgainstEdit (editedIds : List Nat) (o : RefineOutline) : OutlineReading :=
  match o.status with
  | .openHole hn _ => .openHole hn
  | .discharged _ _ cone =>
    match cone.filter (fun k => editedIds.contains k) with
    | [] => .usable cone
    | dead => .blocked dead
  | .blocked _ _ cone prevDead =>
    .blocked (cone.filter fun k => prevDead.contains k || editedIds.contains k)

/-! ## 3. Canonical Symbolic Precondition Synthesis & Path-Subsumption Transfer for `evalLi` -/

/-- Build a minimal 16-ary `UmemView` placing `leaf` at nibble path `p` under fixed `(0, 0, 0)` guards. -/
@[expose] def mkPathView : NibPath → UmemView → UmemView
  | [], leaf => leaf
  | i :: rest, leaf =>
    .capNode 0 0 0 (fun j => if j == i then mkPathView rest leaf else .hole)

/-- Synthesize a canonical minimal symbolic heap `UmemView` from a precondition `LiAssertion`. -/
@[expose] def synthPreView : LiAssertion → Option UmemView
  | .emp => some .hole
  | .pureEq a b => if a == b then some .hole else none
  | .ownsAnchor path expectedRoot =>
    some (mkPathView path (.exclLeaf (.anchoredCell (u64ToBytes8 expectedRoot))))
  | .holdsSensory path expectedRoot =>
    some (mkPathView path (.roSensory (u64ToBytes8 expectedRoot)))
  | .ownsSoonSlot path slotIdx gen =>
    some (mkPathView path (.exclLeaf (.soonSlot slotIdx gen)))
  | .sep P Q =>
    match synthPreView P, synthPreView Q with
    | some v₁, some v₂ => viewOp v₁ v₂
    | _, _ => none
  | .wand _ _ => none

/-- Inclusion of logical leaves, even across different compressed guard layouts. -/
@[expose] def ViewSubsumes (vReal vSyn : UmemView) : Prop :=
  ∀ p, guardedReads p vSyn ≠ (none, none) → guardedReads p vReal = guardedReads p vSyn

theorem viewSubsumes_witness : ViewSubsumes sampleLithiumView .hole :=
  fun _ h => False.elim (h rfl)

private theorem guardedReads_merge :
    (p : NibPath) →
    (a b v : UmemView) → viewOp a b = some v →
    guardedReads p v = if guardedReads p a = (none, none) then guardedReads p b else guardedReads p a
  | _, .hole, _, _, h => by cases h; rfl
  | p, .roSensory d, b, v, h => by
    cases b with
    | hole => cases h; cases p <;> rfl
    | roSensory d' =>
      simp only [viewOp] at h
      split at h
      · cases h; cases p <;> rfl
      · cases h
    | exclLeaf | capNode => cases h
  | p, .exclLeaf _, b, _, h => by
    cases b with
    | hole => cases h; cases p <;> rfl
    | roSensory | exclLeaf | capNode => cases h
  | p, .capNode gb gl bank a, b, v, h => by
    cases b with
    | hole =>
      cases h
      split
      · assumption
      · rfl
    | roSensory | exclLeaf => cases h
    | capNode gb' gl' bank' b =>
      obtain ⟨rfl, rfl, rfl, s, hs, rfl⟩ :=
        (viewOp_capNode_eq_some_iff gb gl bank a gb' gl' bank' b v).mp h
      simp only [guardedReads_node]
      cases stripGuardNibs (guardBitsToNibs gb gl) p with
      | none => rfl
      | some r =>
        cases r with
        | nil => rfl
        | cons i rest => exact guardedReads_merge rest (a i) (b i) (s i) (hs i)

private theorem guardedReads_path (leaf : UmemView)
    (h : ∀ i t, guardedReads (i :: t) leaf = (none, none)) :
    (p q : NibPath) → guardedReads q (mkPathView p leaf) =
      if q = p then guardedReads [] leaf else (none, none)
  | [], [] => rfl
  | [], i :: t => h i t
  | _ :: _, [] => rfl
  | i :: p, j :: q => by
    simp only [mkPathView, guardedReads_node, guardBitsToNibs, stripGuardNibs,
      List.cons.injEq, beq_iff_eq]
    by_cases e : j = i
    · subst j
      simp only [↓reduceIte, true_and]
      exact guardedReads_path leaf h p q
    · simp only [e, false_and, ↓reduceIte]
      rfl

/-- Precise atoms make synthesis exact on logical leaves, in both directions. -/
theorem synthPreView_exact :
    (P : LiAssertion) → (vReal vSyn : UmemView) →
    LiSat vReal P → synthPreView P = some vSyn →
    ∀ q, guardedReads q vReal = guardedReads q vSyn
  | .emp, _, _, h, hs, _ => by
    change _ = UmemView.hole at h
    cases h; cases hs; rfl
  | .pureEq a b, _, _, h, hs, _ => by
    obtain ⟨rfl, rfl⟩ := h
    simp only [synthPreView, beq_self_eq_true, ↓reduceIte] at hs
    cases hs; rfl
  | .ownsAnchor p root, _, _, h, hs, q => by
    cases hs
    rw [guardedReads_path _ (by intros; rfl)]
    exact h q
  | .holdsSensory p root, _, _, h, hs, q => by
    cases hs
    rw [guardedReads_path _ (by intros; rfl)]
    exact h q
  | .ownsSoonSlot p slot gen, _, _, h, hs, q => by
    cases hs
    rw [guardedReads_path _ (by intros; rfl)]
    exact h q
  | .sep P Q, v, w, h, hs, q => by
    obtain ⟨a, b, hop, ha, hb⟩ := h
    unfold synthPreView at hs
    cases hP : synthPreView P with
    | none => rw [hP] at hs; cases hs
    | some x =>
      cases hQ : synthPreView Q with
      | none => rw [hP, hQ] at hs; cases hs
      | some y =>
        rw [hP, hQ] at hs
        rw [guardedReads_merge q a b v hop, guardedReads_merge q x y w hs,
          synthPreView_exact P a x ha hP q, synthPreView_exact Q b y hb hQ q]
  | .wand _ _, _, _, _, hs, _ => by cases hs

theorem synthPreView_subsumes (P : LiAssertion) (vReal vSyn : UmemView)
    (h : LiSat vReal P) (hs : synthPreView P = some vSyn) : ViewSubsumes vReal vSyn :=
  fun q _ => synthPreView_exact P vReal vSyn h hs q

private theorem viewSubsumes_complement (p : NibPath) {vReal vSyn : UmemView}
    (hSub : ViewSubsumes vReal vSyn) (h : guardedReads p vSyn ≠ (none, none)) :
    ViewSubsumes (guardedComplementView [p] vReal) (guardedComplementView [p] vSyn) := by
  have he := hSub p h
  have hr : guardedReads p vReal ≠ (none, none) := he.symm ▸ h
  intro q hq
  rw [(guardedReads_split vSyn p h q).2] at hq ⊢
  rw [(guardedReads_split vReal p hr q).2, he]
  split at hq <;> rename_i hqp
  · rw [if_pos hqp, if_pos hqp]
  · rw [if_neg hqp, if_neg hqp]
    exact hSub q hq

private theorem noExcl_of_subsumes {a b : UmemView}
    (h : ViewSubsumes a b) (ha : hasExcl a = false) : hasExcl b = false := by
  have hnone : ∀ p, guardedExclAt p b = none := by
    intro p
    cases hb : guardedExclAt p b with
    | none => rfl
    | some k =>
      have he := h p (by rw [guardedReads_excl hb]; intro e; cases e)
      have hx : guardedExclAt p a = some k := (congrArg Prod.fst he).trans hb
      rw [← (pcmCore_eq_self_iff_no_excl a).mpr ha, guardedExclAt_pcmCore] at hx
      cases hx
  clear h ha
  induction b with
  | hole | roSensory => rfl
  | exclLeaf => cases hnone []
  | capNode gb gl bank slots ih =>
    apply (hasExcl_capNode_eq_false_iff ..).mpr
    intro i
    apply ih i
    intro p
    have hp := hnone (guardBitsToNibs gb gl ++ i :: p)
    unfold guardedExclAt resolveGuardedView at hp
    rw [stripGuardNibs_append_self] at hp
    exact hp

private theorem optExclEq_refl : (x : Option ExclKind) → optExclEq x x = true
  | none => rfl
  | some (.anchoredCell d) => beq_self_eq_true d
  | some (.rwTwistPage w) => beq_self_eq_true w
  | some (.soonSlot s g) => by simp [optExclEq, exclKindEq]
  | some (.inFlightLease b g) => by simp [optExclEq, exclKindEq]
  | some (.reuseCredit w) => beq_self_eq_true w

/-- **Monotonicity of `evalLi` under `ViewSubsumes` (`evalLi_mono_subsumes`):**
Whenever `evalLi` succeeds on a canonical symbolic view `vSyn`, it also succeeds with the exact
same remaining budget on every real view `vReal` subsuming `vSyn`, preserving `ViewSubsumes` on
the leftover frame. -/
theorem evalLi_mono_subsumes :
    (goal : LiAssertion) → (budget : Nat) →
    (vReal vSyn leftSyn : UmemView) → (rem : Nat) →
    ViewSubsumes vReal vSyn →
    evalLi budget vSyn goal = some (leftSyn, rem) →
    ∃ leftReal : UmemView,
      evalLi budget vReal goal = some (leftReal, rem) ∧
      ViewSubsumes leftReal leftSyn
  | _, 0, _, _, _, _, _, h => by unfold evalLi at h; cases h
  | .emp, _ + 1, vReal, _, _, _, hSub, h => by
    dsimp only [evalLi] at h ⊢
    injection h with hp; injection hp with hf hr; subst hf; subst hr
    exact ⟨vReal, rfl, hSub⟩
  | .pureEq a b, _ + 1, vReal, _, _, _, hSub, h => by
    dsimp only [evalLi] at h ⊢
    cases hEq : (a == b) with
    | false => rw [hEq] at h; cases h
    | true =>
      simp only [hEq, ↓reduceIte] at h ⊢
      injection h with hp; injection hp with hf hr; subst hf; subst hr
      exact ⟨vReal, rfl, hSub⟩
  | .ownsAnchor path root, _ + 1, vReal, vSyn, _, _, hSub, h => by
    dsimp only [evalLi] at h ⊢
    cases hC : optExclEq (guardedExclAt path vSyn) (some (.anchoredCell (u64ToBytes8 root))) with
    | false => rw [hC] at h; cases h
    | true =>
      rw [hC] at h; simp only [↓reduceIte] at h
      injection h with hp; injection hp with hf hr; subst hf; subst hr
      have hExSyn : guardedExclAt path vSyn = some (.anchoredCell (u64ToBytes8 root)) :=
        eq_of_optExclEq hC
      have hx : guardedReads path vSyn ≠ (none, none) := by
        rw [guardedReads_excl hExSyn]; intro e; cases e
      have hExReal : guardedExclAt path vReal = some (.anchoredCell (u64ToBytes8 root)) :=
        (congrArg Prod.fst (hSub path hx)).trans hExSyn
      rw [hExReal, optExclEq_refl]
      exact ⟨guardedComplementView [path] vReal, rfl, viewSubsumes_complement path hSub hx⟩
  | .holdsSensory path root, _ + 1, vReal, vSyn, _, _, hSub, h => by
    dsimp only [evalLi] at h ⊢
    cases hC : (guardedSensoryAt path vSyn == some (u64ToBytes8 root)) with
    | false => rw [hC] at h; cases h
    | true =>
      rw [hC] at h; simp only [↓reduceIte] at h
      injection h with hp; injection hp with hf hr; subst hf; subst hr
      have hSSyn : guardedSensoryAt path vSyn = some (u64ToBytes8 root) := beq_iff_eq.mp hC
      have hx : guardedReads path vSyn ≠ (none, none) := by
        rw [guardedReads_sensory hSSyn]; intro e; cases e
      have hSReal : guardedSensoryAt path vReal = some (u64ToBytes8 root) := (congrArg Prod.snd (hSub path hx)).trans hSSyn
      rw [hSReal, beq_self_eq_true]
      exact ⟨guardedComplementView [path] vReal, rfl, viewSubsumes_complement path hSub hx⟩
  | .ownsSoonSlot path slot gen, _ + 1, vReal, vSyn, _, _, hSub, h => by
    dsimp only [evalLi] at h ⊢
    cases hC : optExclEq (guardedExclAt path vSyn) (some (.soonSlot slot gen)) with
    | false => rw [hC] at h; cases h
    | true =>
      rw [hC] at h; simp only [↓reduceIte] at h
      injection h with hp; injection hp with hf hr; subst hf; subst hr
      have hExSyn : guardedExclAt path vSyn = some (.soonSlot slot gen) := eq_of_optExclEq hC
      have hx : guardedReads path vSyn ≠ (none, none) := by
        rw [guardedReads_excl hExSyn]; intro e; cases e
      have hExReal : guardedExclAt path vReal = some (.soonSlot slot gen) := (congrArg Prod.fst (hSub path hx)).trans hExSyn
      rw [hExReal, optExclEq_refl]
      exact ⟨guardedComplementView [path] vReal, rfl, viewSubsumes_complement path hSub hx⟩
  | .sep P Q, b + 1, vReal, vSyn, leftSyn, rem, hSub, h => by
    dsimp only [evalLi] at h ⊢
    cases hP : evalLi b vSyn P with
    | none => rw [hP] at h; cases h
    | some pRes =>
      rcases pRes with ⟨midSyn, rem1⟩
      rw [hP] at h
      obtain ⟨midReal, hPReal, hSubMid⟩ :=
        evalLi_mono_subsumes P b vReal vSyn midSyn rem1 hSub hP
      obtain ⟨leftReal, hQReal, hSubLeft⟩ :=
        evalLi_mono_subsumes Q rem1 midReal midSyn leftSyn rem hSubMid h
      rw [hPReal]
      exact ⟨leftReal, hQReal, hSubLeft⟩
  | .wand P Q, b + 1, vReal, vSyn, leftSyn, rem, hSub, h => by
    unfold evalLi at h ⊢; dsimp only at h ⊢
    cases hEq : (P == Q) with
    | true =>
      simp only [hEq, ↓reduceIte] at h ⊢
      injection h with hp; injection hp with hf hr; subst hf; subst hr
      exact ⟨vReal, rfl, hSub⟩
    | false =>
      simp only [hEq, Bool.false_eq_true, ↓reduceIte] at h ⊢
      cases Q with
      | emp | pureEq _ _ | ownsAnchor _ _ | holdsSensory _ _ | ownsSoonSlot _ _ _ | wand _ _ =>
        cases h
      | sep q₁ q₂ =>
        dsimp only at h ⊢
        cases h1 : (q₁ == P) with
        | true =>
          simp only [h1, ↓reduceIte] at h ⊢
          exact evalLi_mono_subsumes q₂ b vReal vSyn leftSyn rem hSub h
        | false =>
          simp only [h1, Bool.false_eq_true, ↓reduceIte] at h ⊢
          cases h2 : (q₂ == P) with
          | false => simp only [h2, Bool.false_eq_true, ↓reduceIte] at h; cases h
          | true =>
            simp only [h2, ↓reduceIte] at h ⊢
            exact evalLi_mono_subsumes q₁ b vReal vSyn leftSyn rem hSub h

/-! ## 4. Layer 3: Transitive Recorded-Read `MonotoneRecordedProjection` VC Checker -/

/-- Default structural fuel for transitive `SpecDef.parentDeps` cone expansion. -/
@[expose] def defaultConeFuel : Nat := 32

/-- Recursively resolve the composite spatial target goal `ensures * targetContracts * ancestorContracts`
by traversing `SpecDef.parentDeps` transitively up to `fuel` hops in `SpecEnv`. -/
@[expose] def resolveTargetGoal (env : SpecEnv) :
    Nat → List Nat → LiAssertion → Option LiAssertion
  | _, [], acc => some acc
  | 0, _ :: _, _ => none
  | fuel + 1, sid :: rest, acc =>
    match env sid with
    | none => none
    | some sd => resolveTargetGoal env fuel (sd.parentDeps ++ rest) (.sep acc sd.contract)

/-- Causal transitive recorded-read `ReadTree`: queries every `sid ∈ targetSpecIds` AND every
transitive ancestor in `sd.parentDeps` against `SpecEnv` (automatically recording the full
transitive support cone in the `ReadTree` read log!), then runs `evalLi` on `synthPreView (owns * requires)`. -/
@[expose] def buildOutlineReadTree (budget : Nat) (o : RefineOutline) :
    Nat → List Nat → LiAssertion → ReadTree Nat (Option SpecDef) (Option (UmemView × Nat))
  | _, [], accGoal =>
    match synthPreView (o.owns.sep o.requires) with
    | none => .ret none
    | some vPre => .ret (evalLiNoExclDrop budget vPre accGoal)
  | 0, _ :: _, _ => .ret none
  | fuel + 1, sid :: rest, accGoal =>
    .read sid fun optDef =>
      match optDef with
      | none => .ret none
      | some sd =>
        buildOutlineReadTree budget o fuel (sd.parentDeps ++ rest) (.sep accGoal sd.contract)

/-- Detailed transitive recorded-read projection returning `(Option (residualFrame × remBudget), recordedCone)`. -/
@[expose] def checkOutlineResProj (budget : Nat) (o : RefineOutline) :
    MonotoneRecordedProjection Nat (Option SpecDef) (Option (UmemView × Nat)) :=
  ⟨buildOutlineReadTree budget o defaultConeFuel o.targetSpecIds o.ensures⟩

/-- Boolean transitive recorded-read projection `MonotoneRecordedProjection Nat (Option SpecDef) Bool`
recording the full transitive `SpecNodeId` dependency cone and verifying spatial entailment via `evalLi`. -/
@[expose] def checkOutlineProj (budget : Nat) (o : RefineOutline) :
    MonotoneRecordedProjection Nat (Option SpecDef) Bool :=
  ⟨ReadTree.bind (buildOutlineReadTree budget o defaultConeFuel o.targetSpecIds o.ensures)
    (fun res => .ret res.isSome)⟩

/-- Discharge a `RefineOutline` against `env` with WCET budget `budget`: transitions to
`.discharged budget leftover recordedCone` iff `evalLi` succeeds on the full transitive cone. -/
@[expose] def dischargeOutline (env : SpecEnv) (budget : Nat) (o : RefineOutline) : RefineOutline :=
  let (res, cone) := (checkOutlineResProj budget o).evalWithLog env
  match res with
  | some (leftover, _) => { o with status := .discharged budget leftover cone }
  | none =>
    -- A failed retry against a new environment cannot certify the old result.
    match o.status with
    | .discharged .. => { o with status := .openHole "recheck" o.ensures }
    | _ => o

/-- Fill a named typed hole `?holeName` in a single `RefineOutline`, discharging it via `evalLi`
and recording its full transitive `SpecNodeId` dependency cone. -/
@[expose] def fillTypedHole (env : SpecEnv) (budget : Nat) (holeName : String)
    (o : RefineOutline) : RefineOutline :=
  match o.status with
  | .openHole hn _ =>
    if hn == holeName then dischargeOutline env budget o else o
  | .discharged _ _ _ | .blocked _ _ _ _ => o

/-- Fast re-validation of a `.blocked` outline reusing its stored `prevBudget` (`Obend.Slot`
stored-candidate re-check against an updated `SpecEnv`). -/
@[expose] def revalidateBlockedOutline (env : SpecEnv) (o : RefineOutline) : RefineOutline :=
  match o.status with
  | .blocked prevBudget _ _ _ => dischargeOutline env prevBudget o
  | .openHole _ _ | .discharged _ _ _ => o

/-- Multi-candidate slot resolution (`Obend.Slot.resolve` counterpart):
selects the first candidate outline whose `checkOutlineProj` discharges cleanly in `env`, returning
the discharged outline with its recorded transitive cone. -/
@[expose] def resolveOutlineCandidates (env : SpecEnv) (budget : Nat) :
    List RefineOutline → Option RefineOutline
  | [] => none
  | c :: rest =>
    if (checkOutlineProj budget c).evalWithLog env |>.1 then
      some (dischargeOutline env budget c)
    else
      resolveOutlineCandidates env budget rest

/-- Fill a named typed hole `?holeName` across a `ProofTelescope`. -/
@[expose] def fillTypedHoleInTelescope (env : SpecEnv) (budget : Nat) (holeName : String)
    (tele : ProofTelescope) : ProofTelescope :=
  tele.map (fillTypedHole env budget holeName)

/-- Decide whether `recordedCone` is completely disjoint from `editedIds`. -/
@[expose] def coneDisjoint (recordedCone editedIds : List Nat) : Bool :=
  recordedCone.all (fun k => !(editedIds.contains k))

/-- Invalidate a single `RefineOutline` iff it is `.discharged` and its transitive `recordedCone`
intersects `editedIds`: transitions `.discharged b f cone` -> `.blocked b f cone dead` preserving
stored `(b, f, cone)` metadata and exact `deadSupports = cone ∩ editedIds` (`Obend.Slot`).
Untouched outlines stay `.discharged` verbatim. -/
@[expose] def reopenOutline (editedIds : List Nat) (o : RefineOutline) : RefineOutline :=
  match o.status with
  | .openHole _ _ => o
  | .blocked b f cone dead =>
    let deadNow := cone.filter fun k => dead.contains k || editedIds.contains k
    { o with status := .blocked b f cone deadNow }
  | .discharged b f cone =>
    match cone.filter (fun k => editedIds.contains k) with
    | [] => o
    | dead => { o with status := .blocked b f cone dead }

/-- **Incremental Obligation-Cone Invalidation (`reopenAffectedObligations`):**
Reopens every `.discharged` outline whose transitive `recordedCone` intersects `editedIds` to
`.blocked`, leaving every disjoint `.discharged` obligation completely untouched. -/
@[expose] def reopenAffectedObligations (editedIds : List Nat) (tele : ProofTelescope) :
    ProofTelescope :=
  tele.map (reopenOutline editedIds)

/-! ## 5. Transitive Semantic Entailment, Incremental Soundness, & Mixin Framing Theorems -/

/-- Transitive semantic spatial entailment of a `RefineOutline` in `SpecEnv`:
every direct and transitive ancestor in `targetSpecIds` resolves in `env` to produce `targetGoal`,
and for **every** spatial `UmemView` `v` satisfying `LiSat v (o.owns.sep o.requires)`, there exists
an owned sub-view `owned` disjointly composing with an exclusive-free frame back to `v` that satisfies
`LiSat owned targetGoal`. -/
@[expose] def OutlineEntailsIn (env : SpecEnv) (o : RefineOutline) : Prop :=
  ∃ targetGoal : LiAssertion,
    resolveTargetGoal env defaultConeFuel o.targetSpecIds o.ensures = some targetGoal ∧
    ∀ v : UmemView, LiSat v (o.owns.sep o.requires) →
      ∃ owned frame : UmemView, viewOp owned frame = some v ∧ LiSat owned targetGoal ∧ hasExcl frame = false

/-- Whole-telescope invariant: every `.discharged` outline in `tele` has a matching
`checkOutlineResProj` transitive recorded-read certificate AND satisfies `OutlineEntailsIn env o`. -/
@[expose] def TelescopeDischargedValid (env : SpecEnv) (tele : ProofTelescope) : Prop :=
  ∀ o, o ∈ tele → ∀ budget frame cone,
    o.status = .discharged budget frame cone →
    (∃ rem, (checkOutlineResProj budget o).evalWithLog env = (some (frame, rem), cone)) ∧
    OutlineEntailsIn env o

private theorem buildOutlineReadTree_status_indep (budget : Nat) (o : RefineOutline)
    (st' : ObligationStatus) :
    (fuel : Nat) → (ids : List Nat) → (acc : LiAssertion) →
    buildOutlineReadTree budget { o with status := st' } fuel ids acc =
      buildOutlineReadTree budget o fuel ids acc
  | fuel, [], _ => by cases fuel <;> rfl
  | 0, _ :: _, _ => rfl
  | fuel + 1, sid :: rest, acc => by
    dsimp only [buildOutlineReadTree]
    congr 1
    funext optDef
    cases optDef with
    | none => rfl
    | some sd => exact buildOutlineReadTree_status_indep budget o st' fuel (sd.parentDeps ++ rest) (.sep acc sd.contract)

private theorem checkOutlineResProj_status_indep (budget : Nat) (o : RefineOutline)
    (st' : ObligationStatus) :
    checkOutlineResProj budget { o with status := st' } = checkOutlineResProj budget o := by
  unfold checkOutlineResProj
  exact congrArg MonotoneRecordedProjection.mk
    (buildOutlineReadTree_status_indep budget o st' defaultConeFuel o.targetSpecIds o.ensures)

private theorem buildOutlineReadTree_some_spec (budget : Nat) (o : RefineOutline) (env : SpecEnv) :
    (fuel : Nat) → (ids : List Nat) → (acc : LiAssertion) →
    (leftover : UmemView) → (rem : Nat) → (cone : List Nat) →
    ReadTree.evalWithLog (buildOutlineReadTree budget o fuel ids acc) env = (some (leftover, rem), cone) →
    ∃ finalGoal vPre,
      resolveTargetGoal env fuel ids acc = some finalGoal ∧
      synthPreView (o.owns.sep o.requires) = some vPre ∧
      evalLiNoExclDrop budget vPre finalGoal = some (leftover, rem)
  | fuel, [], acc, leftover, rem, _, hEval => by
    cases fuel <;> (
      dsimp only [buildOutlineReadTree] at hEval
      cases hSyn : synthPreView (o.owns.sep o.requires) with
      | none => rw [hSyn] at hEval; cases hEval
      | some vPre =>
        rw [hSyn] at hEval
        dsimp only [ReadTree.evalWithLog] at hEval
        injection hEval with hRes _
        exact ⟨acc, vPre, rfl, rfl, hRes⟩)
  | 0, _ :: _, _, _, _, _, hEval => by
    dsimp only [buildOutlineReadTree, ReadTree.evalWithLog] at hEval
    cases hEval
  | fuel + 1, sid :: rest, acc, leftover, rem, _, hEval => by
    dsimp only [buildOutlineReadTree, ReadTree.evalWithLog] at hEval
    cases hDef : env sid with
    | none =>
      rw [hDef] at hEval
      dsimp only [ReadTree.evalWithLog] at hEval
      cases hEval
    | some sd =>
      rw [hDef] at hEval
      dsimp only at hEval
      cases hRec : ReadTree.evalWithLog
          (buildOutlineReadTree budget o fuel (sd.parentDeps ++ rest) (.sep acc sd.contract)) env with
      | mk r c =>
        rw [hRec] at hEval
        dsimp only at hEval
        injection hEval with hr _
        subst hr
        obtain ⟨finalGoal, vPre, hRes, hSyn, hLi⟩ :=
          buildOutlineReadTree_some_spec budget o env fuel (sd.parentDeps ++ rest)
            (.sep acc sd.contract) leftover rem c hRec
        refine ⟨finalGoal, vPre, ?_, hSyn, hLi⟩
        dsimp only [resolveTargetGoal]
        rw [hDef]
        exact hRes

private theorem evalLi_cert_implies_entails (env : SpecEnv) (budget : Nat) (o : RefineOutline)
    (frame : UmemView) (rem : Nat) (cone : List Nat)
    (hCert : (checkOutlineResProj budget o).evalWithLog env = (some (frame, rem), cone)) :
    OutlineEntailsIn env o := by
  obtain ⟨finalGoal, vPre, hGoal, hSyn, hLi⟩ :=
    buildOutlineReadTree_some_spec budget o env defaultConeFuel o.targetSpecIds o.ensures frame rem cone hCert
  refine ⟨finalGoal, hGoal, ?_⟩
  intro v hSatPre
  have he := synthPreView_exact (o.owns.sep o.requires) v vPre hSatPre hSyn
  obtain ⟨hr, hf⟩ := (evalLiNoExclDrop_iff ..).mp hLi
  obtain ⟨leftReal, hReal, _⟩ := evalLi_mono_subsumes finalGoal budget v vPre frame rem
    (fun q _ => he q) hr
  obtain ⟨leftSyn, hSyn', hReverse⟩ := evalLi_mono_subsumes finalGoal budget vPre v leftReal rem
    (fun q _ => (he q).symm) hReal
  rw [hr] at hSyn'
  obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj hSyn')
  obtain ⟨owned, hOp, hSatGoal⟩ := evalLi_sound finalGoal budget v leftReal rem hReal
  exact ⟨owned, leftReal, hOp, hSatGoal, noExcl_of_subsumes hReverse hf⟩

/-- Extract individual spatial satisfaction of `acc` and every direct (and recursively transitive)
`SpecDef.contract` from a composite `resolveTargetGoal` satisfaction proof. -/
theorem liSat_resolveTargetGoal_extract (env : SpecEnv) :
    (fuel : Nat) → (ids : List Nat) → (acc finalGoal : LiAssertion) → (owned : UmemView) →
    resolveTargetGoal env fuel ids acc = some finalGoal →
    LiSat owned finalGoal →
    (∃ ownedAcc frameAcc : UmemView, viewOp ownedAcc frameAcc = some owned ∧ LiSat ownedAcc acc) ∧
    (∀ sid, sid ∈ ids → ∃ sd ownedSd frameSd,
      env sid = some sd ∧ viewOp ownedSd frameSd = some owned ∧ LiSat ownedSd sd.contract)
  | fuel, [], acc, finalGoal, owned, hRes, hSat => by
    cases fuel <;> (
      dsimp only [resolveTargetGoal] at hRes
      injection hRes with hEq; subst hEq
      exact ⟨⟨owned, .hole, viewOp_hole_right owned, hSat⟩, fun _ hMem => by cases hMem⟩)
  | 0, _ :: _, _, _, _, hRes, _ => by cases hRes
  | fuel + 1, sid :: rest, acc, finalGoal, owned, hRes, hSat => by
    dsimp only [resolveTargetGoal] at hRes
    cases hDef : env sid with
    | none => rw [hDef] at hRes; cases hRes
    | some sd =>
      rw [hDef] at hRes
      obtain ⟨⟨ownedPair, framePair, hOpPair, hSatPair⟩, hRestTargets⟩ :=
        liSat_resolveTargetGoal_extract env fuel (sd.parentDeps ++ rest) (.sep acc sd.contract)
          finalGoal owned hRes hSat
      rcases hSatPair with ⟨vAcc, vSd, hOpAS, hSatAcc, hSatSd⟩
      constructor
      · have hAssoc := viewOp_assoc vAcc vSd framePair
        rw [hOpAS, Option.bind_some, hOpPair] at hAssoc
        cases hSF : viewOp vSd framePair with
        | none => rw [hSF, Option.bind_none] at hAssoc; cases hAssoc
        | some restFrame =>
          rw [hSF, Option.bind_some] at hAssoc
          exact ⟨vAcc, restFrame, hAssoc.symm, hSatAcc⟩
      · intro k hMem
        cases hMem with
        | head =>
          rw [viewOp_comm] at hOpAS
          have hAssoc := viewOp_assoc vSd vAcc framePair
          rw [hOpAS, Option.bind_some, hOpPair] at hAssoc
          cases hAF : viewOp vAcc framePair with
          | none => rw [hAF, Option.bind_none] at hAssoc; cases hAssoc
          | some restFrame =>
            rw [hAF, Option.bind_some] at hAssoc
            exact ⟨sd, vSd, restFrame, hDef, hAssoc.symm, hSatSd⟩
        | tail _ hInRest =>
          exact hRestTargets k (List.mem_append.mpr (Or.inr hInRest))

/-- **Transitive Discharge Soundness (`dischargeOutline_sound`):**
If `dischargeOutline env budget o` succeeds producing `.discharged budget frame cone`, then:
1. `(checkOutlineResProj budget o').evalWithLog env` witnesses `(some (frame, rem), cone)` with the
   exact transitive dependency cone `cone`;
2. `(checkOutlineProj budget o').evalWithLog env = (true, cone)`;
3. `OutlineEntailsIn env o'` holds for every spatial `UmemView` `v` satisfying `LiSat v (o.owns.sep o.requires)`. -/
theorem dischargeOutline_certified (env : SpecEnv) (budget : Nat) (o : RefineOutline)
    (frame : UmemView) (cone : List Nat)
    (hStat : (dischargeOutline env budget o).status = .discharged budget frame cone) :
    (∃ rem, (checkOutlineResProj budget (dischargeOutline env budget o)).evalWithLog env =
      (some (frame, rem), cone)) ∧
    (checkOutlineProj budget (dischargeOutline env budget o)).evalWithLog env = (true, cone) ∧
    OutlineEntailsIn env (dischargeOutline env budget o) := by
  unfold dischargeOutline at hStat ⊢
  cases hEval : (checkOutlineResProj budget o).evalWithLog env with
  | mk res recCone =>
    rw [hEval] at hStat
    cases res with
    | none =>
      cases hs : o.status <;> simp [hs] at hStat
    | some p =>
      rcases p with ⟨leftover, rem⟩
      dsimp only at hStat ⊢
      injection hStat with _ hFrame hCone
      subst hFrame; subst hCone
      have hEvalSame : (checkOutlineResProj budget { o with status := .discharged budget leftover recCone }).evalWithLog env =
          (some (leftover, rem), recCone) := by
        rw [checkOutlineResProj_status_indep]; exact hEval
      have hBoolProj : (checkOutlineProj budget { o with status := .discharged budget leftover recCone }).evalWithLog env =
          (true, recCone) := by
        dsimp only [checkOutlineProj, MonotoneRecordedProjection.evalWithLog]
        rw [ReadTree.evalWithLog_bind]
        change (let (a, log₁) := (checkOutlineResProj budget { o with status := .discharged budget leftover recCone }).evalWithLog env
                let (b, log₂) := ReadTree.evalWithLog (.ret a.isSome) env
                (b, log₁ ++ log₂)) = (true, recCone)
        rw [hEvalSame]
        simp only [ReadTree.evalWithLog, Option.isSome_some, List.append_nil]
      exact ⟨⟨rem, hEvalSame⟩, hBoolProj,
        evalLi_cert_implies_entails env budget _ leftover rem recCone hEvalSame⟩

/-- Retain the fresh-candidate interface for callers that already track freshness. -/
theorem dischargeOutline_sound (env : SpecEnv) (budget : Nat) (o : RefineOutline)
    (frame : UmemView) (cone : List Nat)
    (hStat : (dischargeOutline env budget o).status = .discharged budget frame cone)
    (_hWasNotDisch : o.status.isDischarged = false) :
    (∃ rem, (checkOutlineResProj budget (dischargeOutline env budget o)).evalWithLog env =
      (some (frame, rem), cone)) ∧
    (checkOutlineProj budget (dischargeOutline env budget o)).evalWithLog env = (true, cone) ∧
    OutlineEntailsIn env (dischargeOutline env budget o) :=
  dischargeOutline_certified env budget o frame cone hStat

/-- The actual budget of a successful attempt is the one stored in the certificate. -/
theorem dischargeOutline_valid (env : SpecEnv) (b : Nat) (raw : RefineOutline) :
    TelescopeDischargedValid env [dischargeOutline env b raw] := by
  intro o ho budget frame cone hs
  obtain rfl := List.mem_singleton.mp ho
  have hb : budget = b := by
    unfold dischargeOutline at hs
    cases he : (checkOutlineResProj b raw).evalWithLog env with
    | mk res log =>
      rw [he] at hs
      cases res with
      | none => cases hr : raw.status <;> simp [hr] at hs
      | some p => cases p; injection hs with h; exact h.symm
  subst budget
  have hc := dischargeOutline_certified env b raw frame cone hs
  exact ⟨hc.1, hc.2.2⟩

/-- Soundness of multi-candidate slot resolution (`resolveOutlineCandidates_sound`):
any candidate selected by `resolveOutlineCandidates` is `.discharged` and satisfies `OutlineEntailsIn`. -/
theorem resolveOutlineCandidates_sound (env : SpecEnv) (budget : Nat) :
    (cands : List RefineOutline) → (chosen : RefineOutline) →
    resolveOutlineCandidates env budget cands = some chosen →
    chosen.status.isDischarged = true ∧ OutlineEntailsIn env chosen
  | [], _, h => by cases h
  | c :: rest, chosen, h => by
    unfold resolveOutlineCandidates at h
    cases hOk : ((checkOutlineProj budget c).evalWithLog env).1 with
    | false =>
      rw [hOk] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
      exact resolveOutlineCandidates_sound env budget rest chosen h
    | true =>
      rw [hOk] at h; simp only [↓reduceIte, Option.some.injEq] at h
      subst h
      have hBind : (checkOutlineProj budget c).evalWithLog env =
          (((checkOutlineResProj budget c).evalWithLog env).1.isSome,
           ((checkOutlineResProj budget c).evalWithLog env).2) := by
        dsimp only [checkOutlineProj, checkOutlineResProj, MonotoneRecordedProjection.evalWithLog]
        rw [ReadTree.evalWithLog_bind]
        simp [ReadTree.evalWithLog]
      rw [hBind] at hOk
      dsimp only at hOk
      cases hEval : (checkOutlineResProj budget c).evalWithLog env with
      | mk res recCone =>
        rw [hEval] at hOk
        cases res with
        | none => cases hOk
        | some p =>
          rcases p with ⟨leftover, rem⟩
          unfold dischargeOutline
          rw [hEval]
          dsimp only
          have hEvalSame : (checkOutlineResProj budget { c with status := .discharged budget leftover recCone }).evalWithLog env =
              (some (leftover, rem), recCone) := by
            rw [checkOutlineResProj_status_indep]; exact hEval
          exact ⟨rfl, evalLi_cert_implies_entails env budget _ leftover rem recCone hEvalSame⟩

private theorem coneDisjoint_not_mem (cone editedIds : List Nat)
    (hDisj : coneDisjoint cone editedIds = true) :
    ∀ k, k ∈ cone → k ∉ editedIds := by
  intro k hk hEd
  have hAll := List.all_eq_true.mp hDisj k hk
  have hCont : editedIds.contains k = true := List.elem_eq_true_of_mem hEd
  rw [hCont] at hAll
  cases hAll

private theorem coneDisjoint_false_of_mem (cone editedIds : List Nat) (k : Nat)
    (hkCone : k ∈ cone) (hkEd : k ∈ editedIds) :
    coneDisjoint cone editedIds = false := by
  cases h : coneDisjoint cone editedIds with
  | false => rfl
  | true =>
    exact False.elim (coneDisjoint_not_mem cone editedIds h k hkCone hkEd)

/-- **Disjoint-Edit Transitive Obligation Preservation (`disjoint_edit_preserves_obligation_sound`):**
If `env₁` and `env₂` agree outside `editedIds`, and a discharged obligation `o` has transitive
recorded cone disjoint from `editedIds`, then by `Umem.recordedProjection_frame_invariance` its
recorded-read VC check produces the exact same `(some (frame, rem), cone)` in `env₂` and
`OutlineEntailsIn env₂ o` holds **without re-running `evalLi`**. -/
theorem disjoint_edit_preserves_obligation_sound
    (env₁ env₂ : SpecEnv) (editedIds : List Nat) (budget : Nat) (o : RefineOutline)
    (frame : UmemView) (rem : Nat) (cone : List Nat)
    (hAgree : ∀ k, k ∉ editedIds → env₁ k = env₂ k)
    (hCert₁ : (checkOutlineResProj budget o).evalWithLog env₁ = (some (frame, rem), cone))
    (hDisj : coneDisjoint cone editedIds = true) :
    (checkOutlineResProj budget o).evalWithLog env₂ = (some (frame, rem), cone) ∧
    (checkOutlineProj budget o).evalWithLog env₂ = (true, cone) ∧
    OutlineEntailsIn env₂ o := by
  have hFrame := recordedProjection_frame_invariance (checkOutlineResProj budget o) env₁ env₂
    (fun k hk => by
      rw [hCert₁] at hk
      exact hAgree k (coneDisjoint_not_mem cone editedIds hDisj k hk))
  have hCert₂ : (checkOutlineResProj budget o).evalWithLog env₂ = (some (frame, rem), cone) :=
    hFrame.symm.trans hCert₁
  have hBool₂ : (checkOutlineProj budget o).evalWithLog env₂ = (true, cone) := by
    dsimp only [checkOutlineProj, MonotoneRecordedProjection.evalWithLog]
    rw [ReadTree.evalWithLog_bind]
    change (let (a, log₁) := (checkOutlineResProj budget o).evalWithLog env₂
            let (b, log₂) := ReadTree.evalWithLog (.ret a.isSome) env₂
            (b, log₁ ++ log₂)) = (true, cone)
    rw [hCert₂]
    simp only [ReadTree.evalWithLog, Option.isSome_some, List.append_nil]
  exact ⟨hCert₂, hBool₂, evalLi_cert_implies_entails env₂ budget o frame rem cone hCert₂⟩

private theorem filter_contains_eq_nil_iff (cone editedIds : List Nat) :
    cone.filter (fun k => editedIds.contains k) = [] ↔ coneDisjoint cone editedIds = true := by
  unfold coneDisjoint
  rw [List.filter_eq_nil_iff, List.all_eq_true]
  constructor
  · intro h k hk
    cases hc : editedIds.contains k with
    | false => rfl
    | true => exact False.elim (h k hk hc)
  · intro h k hk hc
    have hNeg := h k hk
    rw [hc] at hNeg
    cases hNeg

/-- **Incremental Telescope Soundness (`reopenAffectedObligations_incremental_sound`):**
If `tele` is validly discharged in `env₁` and `env₁`, `env₂` agree outside `editedIds`, then:
1. Every obligation preserved as `.discharged` by `reopenAffectedObligations editedIds tele`
   remains 100% semantically valid in `env₂` without re-running `evalLi`;
2. Every `.discharged` outline whose transitive `recordedCone` is disjoint from `editedIds` is
   preserved verbatim in `reopenAffectedObligations editedIds tele`. -/
theorem reopenAffectedObligations_incremental_sound
    (env₁ env₂ : SpecEnv) (editedIds : List Nat) (tele : ProofTelescope)
    (hValid₁ : TelescopeDischargedValid env₁ tele)
    (hAgree : ∀ k, k ∉ editedIds → env₁ k = env₂ k) :
    TelescopeDischargedValid env₂ (reopenAffectedObligations editedIds tele) ∧
    (∀ o, o ∈ tele → ∀ budget frame cone,
      o.status = .discharged budget frame cone →
      coneDisjoint cone editedIds = true →
      o ∈ reopenAffectedObligations editedIds tele) := by
  constructor
  · intro o' hMem' budget frame cone hStat'
    unfold reopenAffectedObligations at hMem'
    obtain ⟨o, hMem, hEq⟩ := List.mem_map.mp hMem'
    subst hEq
    unfold reopenOutline at hStat' ⊢
    cases hSt : o.status with
    | openHole hn eg =>
      rw [hSt] at hStat'
      dsimp only at hStat'
      rw [hSt] at hStat'
      cases hStat'
    | blocked pb pf pc pd =>
      rw [hSt] at hStat'
      cases hStat'
    | discharged b f c =>
      rw [hSt] at hStat'
      dsimp only at hStat' ⊢
      cases hFilt : c.filter (fun k => editedIds.contains k) with
      | cons d ds =>
        rw [hFilt] at hStat'
        cases hStat'
      | nil =>
        rw [hFilt] at hStat'
        dsimp only at hStat' ⊢
        rw [hSt] at hStat'
        injection hStat' with hb hf hc
        subst hb; subst hf; subst hc
        have hDisj : coneDisjoint c editedIds = true :=
          (filter_contains_eq_nil_iff c editedIds).mp hFilt
        obtain ⟨⟨rem, hCert₁⟩, _⟩ := hValid₁ o hMem b f c hSt
        obtain ⟨hCert₂, _, hEnt₂⟩ :=
          disjoint_edit_preserves_obligation_sound env₁ env₂ editedIds b o f rem c hAgree hCert₁ hDisj
        exact ⟨⟨rem, hCert₂⟩, hEnt₂⟩
  · intro o hMem budget frame cone hStat hDisj
    unfold reopenAffectedObligations
    refine List.mem_map.mpr ⟨o, hMem, ?_⟩
    unfold reopenOutline
    rw [hStat]
    dsimp only
    rw [(filter_contains_eq_nil_iff cone editedIds).mpr hDisj]

/-- **Dependent Mixin Framing (`mixin_override_preserves_disjoint_cones` — counterpart of
`DisplayedSelf.Mixin.Telescope.dependent_mixin_frame`):**
Applying any `SpecMixinLayer` `M` to `env` preserves every `.discharged` outline whose transitive
`recordedCone` is disjoint from `M.allModifiedIds` verbatim and 100% semantically valid in
`applySpecMixinLayer env M` without re-running `evalLi`. -/
theorem mixin_override_preserves_disjoint_cones
    (env : SpecEnv) (M : SpecMixinLayer) (tele : ProofTelescope)
    (hValid : TelescopeDischargedValid env tele) :
    TelescopeDischargedValid (applySpecMixinLayer env M)
      (reopenAffectedObligations M.allModifiedIds tele) ∧
    (∀ o, o ∈ tele → ∀ budget frame cone,
      o.status = .discharged budget frame cone →
      coneDisjoint cone M.allModifiedIds = true →
      o ∈ reopenAffectedObligations M.allModifiedIds tele) :=
  reopenAffectedObligations_incremental_sound env (applySpecMixinLayer env M)
    M.allModifiedIds tele hValid (applySpecMixinLayer_agree_outside env M)

/-- **Candidate-Preserving Exact Invalidation (`reopenOutline_blocked_exact` — counterpart of
`Obend.Slot.read_blocked_exact`):**
Whenever a `.discharged` outline has a direct OR transitive recorded dependency `k ∈ cone` in
`editedIds`, `reopenOutline editedIds o` transitions to `.blocked budget frame cone dead` preserving
its stored `(budget, frame, cone)` metadata, with `dead ≠ []`, `k ∈ dead`, and
`∀ d, d ∈ dead ↔ d ∈ cone ∧ d ∈ editedIds`. -/
theorem reopenOutline_blocked_exact
    (editedIds : List Nat) (o : RefineOutline) (budget : Nat) (frame : UmemView)
    (cone : List Nat) (k : Nat)
    (hStat : o.status = .discharged budget frame cone)
    (hkCone : k ∈ cone) (hkEd : k ∈ editedIds) :
    ∃ dead : List Nat,
      (reopenOutline editedIds o).status = .blocked budget frame cone dead ∧
      dead ≠ [] ∧ k ∈ dead ∧
      (∀ d, d ∈ dead ↔ d ∈ cone ∧ d ∈ editedIds) := by
  unfold reopenOutline
  rw [hStat]
  dsimp only
  have hMemFilt : k ∈ cone.filter (fun x => editedIds.contains x) :=
    List.mem_filter.mpr ⟨hkCone, List.contains_iff_mem.mpr hkEd⟩
  cases hFilt : cone.filter (fun x => editedIds.contains x) with
  | nil => rw [hFilt] at hMemFilt; cases hMemFilt
  | cons d ds =>
    refine ⟨d :: ds, rfl, List.cons_ne_nil d ds, hFilt ▸ hMemFilt, ?_⟩
    intro x
    rw [← hFilt, List.mem_filter, List.contains_iff_mem]

/-- **Invalidation Completeness (`edited_dependency_always_reopened`):**
Whenever a `.discharged` outline has a direct OR transitive recorded dependency `k ∈ cone` that
appears in `editedIds`, `reopenOutline editedIds o` unconditionally blocks it (`isBlocked = true`,
`needsReproof = true`, `isDischarged = false`) while preserving its stored cone. -/
theorem edited_dependency_always_reopened
    (editedIds : List Nat) (o : RefineOutline) (budget : Nat) (frame : UmemView)
    (cone : List Nat) (k : Nat)
    (hStat : o.status = .discharged budget frame cone)
    (hkCone : k ∈ cone) (hkEd : k ∈ editedIds) :
    (reopenOutline editedIds o).status.isBlocked = true ∧
    (reopenOutline editedIds o).status.needsReproof = true ∧
    (reopenOutline editedIds o).status.isDischarged = false := by
  obtain ⟨dead, hBlk, _, _, _⟩ :=
    reopenOutline_blocked_exact editedIds o budget frame cone k hStat hkCone hkEd
  rw [hBlk]
  exact ⟨rfl, rfl, rfl⟩

/-- **Exact Dead-Support Attribution (`readOutline_blocked_exact` — counterpart of `Obend.Slot.read_blocked_exact`):**
When an outline reads as `.blocked dead` against `editedIds`, `dead` is non-empty and names EVERY
dependency `k ∈ cone ∩ editedIds` and nothing else. -/
theorem readOutline_blocked_exact
    (editedIds : List Nat) (o : RefineOutline) (budget : Nat) (frame : UmemView)
    (cone dead : List Nat)
    (hStat : o.status = .discharged budget frame cone)
    (hBlocked : readOutlineAgainstEdit editedIds o = .blocked dead) :
    dead ≠ [] ∧ ∀ k, k ∈ dead ↔ k ∈ cone ∧ k ∈ editedIds := by
  unfold readOutlineAgainstEdit at hBlocked
  rw [hStat] at hBlocked
  dsimp only at hBlocked
  cases hFilt : cone.filter (fun k => editedIds.contains k) with
  | nil => rw [hFilt] at hBlocked; cases hBlocked
  | cons d ds =>
    rw [hFilt] at hBlocked
    injection hBlocked with hEq
    subst hEq
    refine ⟨List.cons_ne_nil d ds, ?_⟩
    intro k
    rw [← hFilt, List.mem_filter, List.contains_iff_mem]

/-- Read a cached slot in priority order. The judge fixes the interface. Only
a stored discharge whose entire cone is live may be reused. No VC is evaluated. -/
@[expose] def resolveOutlineSlot (judge : RefineOutline → Bool) (editedIds : List Nat)
    (order : ProofTelescope) : Option RefineOutline :=
  order.find? fun o => judge o && o.status.isDischarged &&
    coneDisjoint o.status.recordedCone editedIds

theorem resolveOutlineSlot_sound (env₁ env₂ : SpecEnv) (judge : RefineOutline → Bool)
    (edits : List Nat) (order : ProofTelescope) (chosen : RefineOutline)
    (valid : TelescopeDischargedValid env₁ order)
    (agree : ∀ k, k ∉ edits → env₁ k = env₂ k)
    (selected : resolveOutlineSlot judge edits order = some chosen) :
    chosen ∈ order ∧ judge chosen = true ∧ chosen.status.isDischarged = true ∧
      coneDisjoint chosen.status.recordedCone edits = true ∧ OutlineEntailsIn env₂ chosen := by
  unfold resolveOutlineSlot at selected
  have hm := List.mem_of_find?_eq_some selected
  have hp := List.find?_some selected
  simp only [Bool.and_eq_true] at hp
  refine ⟨hm, hp.1.1, hp.1.2, hp.2, ?_⟩
  cases hs : chosen.status with
  | discharged b f c =>
    obtain ⟨⟨r, hc⟩, _⟩ := valid chosen hm b f c hs
    rw [hs] at hp
    exact (disjoint_edit_preserves_obligation_sound env₁ env₂ edits b chosen f r c
      agree hc hp.2).2.2
  | openHole | blocked => rw [hs] at hp; cases hp.1.2

/-- Subsequent edits add, and never forget, the outstanding supports. -/
theorem reopenOutline_blocked_again (o : RefineOutline) (b : Nat) (f : UmemView)
    (cone old edits : List Nat) (hs : o.status = .blocked b f cone old) (k : Nat) :
    k ∈ (reopenOutline edits o).status.deadSupports ↔
      k ∈ cone ∧ (k ∈ old ∨ k ∈ edits) := by
  simp [reopenOutline, hs, ObligationStatus.deadSupports]

/-! ## 6. Closed Non-Vacuous Witnesses (Satisfying `aurora-lint` Gate 4) -/

/-- Sample 3-level stratified acyclic telescope (`PteDisjointInv ← CapNodeInv ← SyscallSpec`)
plus an independent spec (`TelemetrySpec`). -/
@[expose] def sampleStratifiedSpecs : List SpecDef := [
  { id := 1, name := "PteDisjointInv",
    contract := .ownsAnchor [⟨0, by omega⟩, ⟨0, by omega⟩] 0x1111,
    bodyDigest := 0x101, parentDeps := [] },
  { id := 2, name := "CapNodeInv",
    contract := .holdsSensory [⟨0, by omega⟩, ⟨1, by omega⟩] 0x2222,
    bodyDigest := 0x202, parentDeps := [1] },
  { id := 3, name := "SyscallSpec",
    contract := .ownsSoonSlot [⟨0, by omega⟩, ⟨2, by omega⟩] 4 1,
    bodyDigest := 0x303, parentDeps := [2] },
  { id := 4, name := "TelemetrySpec",
    contract := .holdsSensory [⟨1, by omega⟩, ⟨0, by omega⟩] 0x4444,
    bodyDigest := 0x404, parentDeps := [] }
]

/-- Closed zero-hypothesis witness establishing `NoDupSpecIds` and `WfSpecTele`. -/
theorem sampleStratifiedSpecs_wf_witness :
    NoDupSpecIds sampleStratifiedSpecs ∧ WfSpecTele [] sampleStratifiedSpecs :=
  ⟨rfl, rfl⟩

@[expose] def sampleSpecEnv : SpecEnv :=
  SpecEnv.ofList sampleStratifiedSpecs

/-- An outline cannot hide an unconsumed slot in its inferred frame. -/
theorem autoLi_rejects_unused_slot :
    let bad : RefineOutline :=
      { nodeId := 0, name := "unused", owns := .ownsSoonSlot [3] 7 1, requires := .emp,
        ensures := .emp, targetSpecIds := [], status := .openHole "unused" .emp }
    (checkOutlineProj 8 bad).evalWithLog sampleSpecEnv = (false, []) := rfl

/-- Sample outline referencing ONLY `SyscallSpec` (`id = 3`); transitive `ReadTree` expansion
automatically records the full cone `[3, 2, 1]`. -/
@[expose] def sampleSyscallRaw : RefineOutline :=
  { nodeId        := 30
    name          := "SyscallStep"
    owns          := .sep (.ownsAnchor [⟨0, by omega⟩, ⟨0, by omega⟩] 0x1111)
                          (.holdsSensory [⟨0, by omega⟩, ⟨1, by omega⟩] 0x2222)
    requires      := .ownsSoonSlot [⟨0, by omega⟩, ⟨2, by omega⟩] 4 1
    ensures       := .emp
    targetSpecIds := [3]
    status        := .openHole "init" .emp }

@[expose] def sampleSyscallDischarged : RefineOutline :=
  dischargeOutline sampleSpecEnv 32 sampleSyscallRaw

/-- Closed zero-hypothesis witness establishing transitive cone recording `[3, 2, 1]`,
`OutlineEntailsIn`, and `TelescopeDischargedValid`. -/
theorem obligationCone_closed_witness :
    sampleSyscallDischarged.status.recordedCone = [3, 2, 1] ∧
    OutlineEntailsIn sampleSpecEnv sampleSyscallDischarged ∧
    TelescopeDischargedValid sampleSpecEnv [sampleSyscallDischarged] := by
  have hCone : sampleSyscallDischarged.status.recordedCone = [3, 2, 1] := rfl
  have hStat : ∃ f, sampleSyscallDischarged.status = .discharged 32 f [3, 2, 1] :=
    ⟨_, rfl⟩
  obtain ⟨f, hf⟩ := hStat
  have hSound := dischargeOutline_sound sampleSpecEnv 32 sampleSyscallRaw f [3, 2, 1] hf rfl
  refine ⟨hCone, hSound.2.2, ?_⟩
  intro o hMem budget frame cone hSt
  cases List.mem_singleton.mp hMem
  rw [hf] at hSt
  injection hSt with hb hfr hc
  subst hb; subst hfr; subst hc
  exact ⟨hSound.1, hSound.2.2⟩

end Aurora.Lithium.ObligationCone

end
