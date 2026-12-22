module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Std.Data.TreeSet.Lemmas
public import Std.Data.TreeMap.Lemmas
public import Aurora.Lithium.ProgRefine

/-!
# Stratified specification telescopes and their program obligations

A module is a prefix of named contracts, followed by a list of typed refinement
outlines. The same recorded traversal constructs the postcondition used by
automatic checking, semantic proof filling and incremental invalidation.
-/

public section

namespace Aurora.Lithium.ObligationCone

open Aurora.Core.Umem
open Aurora.Lithium

/-! ## 1. Layer 1: Stratified Acyclic Spec Telescope (`SpecDef`, `SpecEnv`, `WfSpecTele`) -/

-- Exact fallback comparison for digest ties must also reduce in clients.
@[expose] public section
/-- Layer-1 specification node in a stratified acyclic proof dependency telescope. -/
structure SpecDef where
  id         : Nat
  name       : String
  contract   : LiAssertion
  bodyDigest : UInt64
  parentDeps : List Nat := []
  deriving DecidableEq, Repr
end

instance : Inhabited SpecDef :=
  ⟨{ id := 0, name := "", contract := .emp, bodyDigest := 0, parentDeps := [] }⟩

/-- Functional specification graph environment mapping `SpecNodeId` to `Option SpecDef`. -/
abbrev SpecEnv := Nat → Option SpecDef

namespace SpecEnv

@[expose] def empty : SpecEnv := fun _ => none

@[expose] def insert (env : SpecEnv) (d : SpecDef) : SpecEnv :=
  fun k => if k == d.id then some d else env k

/-- Index sparse module IDs once so each recorded read has logarithmic
lookup cost. Retain the functional interface for externally supplied specs. -/
@[expose] def ofList (defs : List SpecDef) : SpecEnv :=
  let index := defs.foldl (fun (m : Std.TreeMap Nat SpecDef) d => m.insert d.id d) ∅
  fun k => index[k]?

/-- Insertion order and last-writer semantics exactly match successive
functional extensions, even on unvalidated input with duplicate IDs. -/
theorem ofList_eq_fold (defs : List SpecDef) :
    ofList defs = defs.foldl SpecEnv.insert SpecEnv.empty := by
  suffices h : ∀ m : Std.TreeMap Nat SpecDef,
      (fun k => (defs.foldl (fun t d => t.insert d.id d) m)[k]?) =
      defs.foldl SpecEnv.insert (fun k => m[k]?) from h ∅
  induction defs with
  | nil => intro m; rfl
  | cons d ds ih =>
    intro m
    rw [List.foldl_cons, List.foldl_cons, ih]
    apply congrArg (ds.foldl SpecEnv.insert)
    funext k
    simp only [Std.TreeMap.getElem?_insert, Std.LawfulEqOrd.compare_eq_iff_eq,
      SpecEnv.insert, beq_iff_eq, eq_comm (a := k)]

end SpecEnv

/-- One pass through a telescope. Both the previous-ID test and each dependency
lookup use a balanced set, including for sparse user-defined IDs. -/
@[expose] def checkSpecPrefix (checkDeps : Bool) (seen : Std.TreeSet Nat) : List SpecDef → Bool
  | [] => true
  | d :: rest =>
    if seen.contains d.id then false
    else if checkDeps && !d.parentDeps.all seen.contains then false
    else checkSpecPrefix checkDeps (seen.insert d.id) rest

@[expose] def noDupSpecIdsB (specs : List SpecDef) : Bool :=
  checkSpecPrefix false ∅ specs

@[expose] def wfSpecTeleB (seenIds : List Nat) (specs : List SpecDef) : Bool :=
  checkSpecPrefix true (Std.TreeSet.ofList seenIds) specs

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

-- Direct option elimination and decidable equality keep the executable diff axiom-free.
set_option backward.match.sparseCases false in
/-- Compare the digest first. On a tie check the remaining fields as well, so collisions
and stale metadata cannot hide edits. Insertion and removal always count as changes. -/
@[expose] def specChanged : Option SpecDef → Option SpecDef → Bool
  | none, none => false
  | some l, some r =>
    decide (l.bodyDigest ≠ r.bodyDigest) || decide ({ l with bodyDigest := r.bodyDigest } ≠ r)
  | _, _ => true

theorem specChanged_iff (l r : Option SpecDef) : specChanged l r = true ↔ l ≠ r := by
  match l, r with
  | some a, some b =>
    by_cases h : a.bodyDigest = b.bodyDigest
    · simp [specChanged, ← h]
    · have hn : a ≠ b := fun he => h (congrArg SpecDef.bodyDigest he)
      simp [specChanged, h, hn]
  | none, none | none, some _ | some _, none => simp [specChanged]

/-- Diff the nominated IDs in their input order. -/
@[expose] def changedSpecIdsByDigest (before after : SpecEnv) (ids : List Nat) : List Nat :=
  ids.foldr (fun sid diff => if specChanged (before sid) (after sid) then sid :: diff else diff) []

theorem mem_changedSpecIdsByDigest (before after : SpecEnv) (ids : List Nat) (k : Nat) :
    k ∈ changedSpecIdsByDigest before after ids ↔ k ∈ ids ∧ before k ≠ after k := by
  unfold changedSpecIdsByDigest
  induction ids with
  | nil => simp
  | cons sid rest ih =>
    rw [List.foldr_cons]
    by_cases h : k = sid
    · subst k
      split
      · rename_i hc
        simp [(specChanged_iff ..).mp hc]
      · rename_i hc
        have he := Decidable.not_not.mp (mt (specChanged_iff ..).mpr hc)
        simp [ih, he]
    · split <;> simp [ih, h]

/-- A mixin need only invalidate IDs whose final definitions actually changed. -/
theorem changedSpecIdsByDigest_agree (env : SpecEnv) (M : SpecMixinLayer) (k : Nat)
    (h : k ∉ changedSpecIdsByDigest env (applySpecMixinLayer env M) M.allModifiedIds) :
    env k = applySpecMixinLayer env M k := by
  by_cases hm : k ∈ M.allModifiedIds
  · by_cases heq : env k = applySpecMixinLayer env M k
    · exact heq
    · exact False.elim (h ((mem_changedSpecIdsByDigest ..).mpr ⟨hm, heq⟩))
  · exact applySpecMixinLayer_agree_outside env M k hm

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

/-- Encode all limbs of unbounded IDs. The common one-word case can
reduce directly, including in kernel checks of generated modules. -/
@[expose] def mixSpecNat (n : Nat) : UInt64 :=
  if n < 18446744073709551616 then mixDigest64 (UInt64.ofNat n)
  else (Aurora.Core.ABT.encodeNatLimbs n).foldl (fun acc w => mixDigest64 (acc ^^^ w)) 0x8001

/-- Structural 64-bit digest of a `LiAssertion` (incorporating every
constructor tag, nibble path, root word, slot index, generation, and child assertion). -/
@[expose] def hashLiAssertion : LiAssertion → UInt64
  | .emp => mixDigest64 0x1001
  | .pureEq a b => mixDigest64 (0x2002 ^^^ mixDigest64 a ^^^ (mixDigest64 b * 0x9e3779b97f4a7c15))
  | .ownsAnchor p r => mixDigest64 (0x3003 ^^^ hashNibPath p ^^^ (mixDigest64 r * 0x517cc1b727220a95))
  | .holdsSensory p r => mixDigest64 (0x4004 ^^^ hashNibPath p ^^^ (mixDigest64 r * 0x517cc1b727220a95))
  | .ownsSoonSlot p s g =>
    mixDigest64 (0x5005 ^^^ hashNibPath p ^^^
      (mixSpecNat s * 0x9e3779b97f4a7c15) ^^^
      (mixSpecNat g * 0x517cc1b727220a95))
  | .ownsBankAnchor bank p r =>
    mixDigest64 (0x8008 ^^^ hashNibPath p ^^^
      (mixSpecNat bank * 0x9e3779b97f4a7c15) ^^^ (mixDigest64 r * 0x517cc1b727220a95))
  | .ownsLease p bank gen =>
    mixDigest64 (0x9009 ^^^ hashNibPath p ^^^
      (mixSpecNat bank * 0x9e3779b97f4a7c15) ^^^ (mixSpecNat gen * 0x517cc1b727220a95))
  | .ownsParked p bank gen =>
    mixDigest64 (0xd00d ^^^ hashNibPath p ^^^
      (mixSpecNat bank * 0x9e3779b97f4a7c15) ^^^ (mixSpecNat gen * 0x517cc1b727220a95))
  | .ownsTwistPage p words =>
    mixDigest64 (0xa00a ^^^ hashNibPath p ^^^ (mixSpecNat words * 0x517cc1b727220a95))
  | .ownsReuseCredit p words =>
    mixDigest64 (0xb00b ^^^ hashNibPath p ^^^ (mixSpecNat words * 0x517cc1b727220a95))
  | .pureRel claim => mixDigest64 (0xc00c ^^^ claim.digest)
  | .sep P Q =>
    mixDigest64 (0x6006 ^^^ hashLiAssertion P ^^^ (hashLiAssertion Q * 0x9e3779b97f4a7c15))
  | .wand P Q =>
    mixDigest64 (0x7007 ^^^ hashLiAssertion P ^^^ (hashLiAssertion Q * 0x9e3779b97f4a7c15))

/-- Compute the structural `bodyDigest` of a `SpecDef` from its `id`, `contract`, and `parentDeps`. -/
@[expose] def computeSpecBodyDigest (sid : Nat) (contract : LiAssertion) (parentDeps : List Nat) : UInt64 :=
  let depsHash := parentDeps.foldl
    (fun acc d => mixDigest64 (acc ^^^ mixSpecNat d)) (mixSpecNat parentDeps.length)
  mixDigest64 (mixSpecNat sid ^^^ hashLiAssertion contract ^^^ (depsHash * 0x9e3779b97f4a7c15))

/-- `hashLiAssertion` distinguishes distinct anchor roots, nibble paths, and assertion constructors. -/
theorem hashLiAssertion_distinguishes_contracts :
    hashLiAssertion (.ownsAnchor [⟨0, by decide⟩, ⟨1, by decide⟩] 0xABCD) ≠
      hashLiAssertion (.ownsAnchor [⟨0, by decide⟩, ⟨1, by decide⟩] 0xABCE) ∧
    hashLiAssertion (.ownsAnchor [⟨0, by decide⟩, ⟨1, by decide⟩] 0xABCD) ≠
      hashLiAssertion (.ownsAnchor [⟨0, by decide⟩, ⟨2, by decide⟩] 0xABCD) ∧
    hashLiAssertion (.ownsAnchor [⟨0, by decide⟩] 0xABCD) ≠
      hashLiAssertion (.holdsSensory [⟨0, by decide⟩] 0xABCD) := by
  decide

theorem spec_body_digest_dependencies :
    computeSpecBodyDigest 3 .emp [1, 2] ≠ computeSpecBodyDigest 3 .emp [2, 1] ∧
    computeSpecBodyDigest 3 (.sep .emp .emp) [1] ≠
      computeSpecBodyDigest 3 (.wand .emp .emp) [1] ∧
    computeSpecBodyDigest 3 .emp [1] ≠ computeSpecBodyDigest 3 .emp [18446744073709551617] := by
  have limbs : Aurora.Core.ABT.encodeNatLimbs 18446744073709551617 = [2, 1, 1] := by
    unfold Aurora.Core.ABT.encodeNatLimbs
    rw [Aurora.Core.ABT.natLimbs,
        ite_eq_right (by decide : (18446744073709551617 : Nat) ≠ 0),
        show 18446744073709551617 / 18446744073709551616 = (1 : Nat) from rfl,
        Aurora.Core.ABT.natLimbs, ite_eq_right (by decide : (1 : Nat) ≠ 0),
        show 1 / 18446744073709551616 = (0 : Nat) from rfl,
        Aurora.Core.ABT.natLimbs, ite_eq_left rfl]
    rfl
  simp only [computeSpecBodyDigest, List.foldl, mixSpecNat, limbs]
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

/-- The budget and cone of a certificate. Unlike the status itself, which can
hold a heap view, this can be compared by evaluation. -/
@[expose] def certified? : ObligationStatus → Option (Nat × List Nat)
  | .discharged budget _ cone => some (budget, cone)
  | _ => none

theorem discharged_of_certified {s : ObligationStatus} {budget : Nat} {cone : List Nat}
    (h : s.certified? = some (budget, cone)) : ∃ frame, s = .discharged budget frame cone := by
  cases s with
  | discharged b f c => cases h; exact ⟨f, rfl⟩
  | openHole | blocked => cases h

/-- Open and blocked outlines both need proof work. Only a blocked outline
has a stored certificate that failed its support check. -/
theorem classify (s : ObligationStatus) :
    s.needsReproof = !s.isDischarged ∧
    s.isBlocked = (!s.isOpenHole && !s.isDischarged) := by
  cases s <;> exact ⟨rfl, rfl⟩

/-- A discharged outline cannot simultaneously be an open proof hole.
Blocked outlines retain their certificate and are distinguished from fresh holes. -/
theorem isOpenHole_iff (s : ObligationStatus) :
    s.isOpenHole = true ↔ ∃ name goal, s = .openHole name goal := by
  cases s <;> simp [isOpenHole]

end ObligationStatus

/-- Metadata identifying how a certificate was obtained. The digest is for display
and caching only. Validity of a semantic witness requires the actual proof. -/
inductive ProofSource where
  | autoLi
  | provedBySemanticWitness (holeName : String) (witnessDigest : UInt64)
  deriving DecidableEq, Repr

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
  program       : Option Aurora.Surface.Core.SurfTerm := none
  specCount     : Nat := 0
  proofSource   : ProofSource := .autoLi

/-- Layer-2 proof telescope: ordered list of compositional refinement outlines. -/
abbrev ProofTelescope := List RefineOutline

/-- Live support-based reading of an outline against an edited set (`Obend.Slot.Reading`):
distinguishes open holes, usable discharged outlines, and blocked outlines naming exact dead supports. -/
inductive OutlineReading where
  | openHole (holeName : String)
  | usable   (recordedCone : List Nat)
  | blocked  (deadSupports : List Nat)
  deriving DecidableEq, Repr

/-! ## 4. Layer 3: Transitive Recorded-Read `MonotoneRecordedProjection` VC Checker -/

/-- Default structural fuel for transitive `SpecDef.parentDeps` cone expansion. -/
@[expose] def defaultConeFuel : Nat := 32

/-- Supply enough distinct reads for the entire declared module even when
the local solver budget is small. Standalone obligations can increase the
read bound through the budget without enumerating a functional environment. -/
@[expose] def RefineOutline.coneFuel (o : RefineOutline) (budget : Nat) : Nat :=
  max defaultConeFuel (budget + o.specCount + 1)

/-- Push the immediate parents onto a DFS stack in declaration order.
Only the new edges are traversed, using two tail-recursive accumulator passes. -/
@[expose] def pushParents (parents rest : List Nat) : List Nat :=
  List.reverseAux parents.reverse rest

theorem mem_pushParents {k : Nat} {parents rest : List Nat} :
    k ∈ pushParents parents rest ↔ k ∈ parents ∨ k ∈ rest := by
  rw [pushParents, List.mem_reverseAux, List.mem_reverse]

/-- Depth-first target resolution shared by the semantic goal and the recorded checker.
Skip the whole visited prefix before testing fuel, so fuel bounds distinct reads even
when many paths lead to the same ancestor. A missing definition fails closed. -/
@[expose] def buildConeDfs (visited : Std.TreeSet Nat) (fuel : Nat)
    (ids : List Nat) (acc : LiAssertion) : ReadTree Nat (Option SpecDef) (Option LiAssertion) :=
  match ids.dropWhile visited.contains with
  | [] => .ret (some acc)
  | sid :: rest =>
    match fuel with
    | 0 => .ret none
    | n + 1 =>
      .read sid fun
        | none => .ret none
        | some sd => buildConeDfs (visited.insert sid) n
            (pushParents sd.parentDeps rest) (.sep acc sd.contract)

/-- Convert the initial seen list once. Each continuation captures the updated
set and pushes just the freshly read definition's parent edges. -/
@[expose] def buildOutlineReadTreeAux (visited : List Nat) (fuel : Nat)
    (ids : List Nat) (acc : LiAssertion) : ReadTree Nat (Option SpecDef) (Option LiAssertion) :=
  buildConeDfs (Std.TreeSet.ofList visited) fuel ids acc

/-- Interpret the same causal reads used in proof checking, including the same visited set. -/
@[expose] def resolveTargetGoalAux (env : SpecEnv) (visited : List Nat) (fuel : Nat)
    (ids : List Nat) (acc : LiAssertion) : Option LiAssertion :=
  ((buildOutlineReadTreeAux visited fuel ids acc).evalWithLog env).1

/-- Conjoin the accumulator with each reachable contract once in first-visit order. -/
@[expose] def resolveTargetGoal (env : SpecEnv) (fuel : Nat) (ids : List Nat)
    (acc : LiAssertion) : Option LiAssertion :=
  resolveTargetGoalAux env [] fuel ids acc

/-- Check the program against the resolved goal without further spec reads. -/
@[expose] def buildOutlineReadTree (budget : Nat) (o : RefineOutline)
    (fuel : Nat) (ids : List Nat) (acc : LiAssertion) :
    ReadTree Nat (Option SpecDef) (Option (UmemView × Nat)) :=
  (buildOutlineReadTreeAux [] fuel ids acc).bind fun goal =>
    .ret (goal.bind (checkProg budget o.program (o.owns.sep o.requires)))

/-- Detailed transitive recorded-read projection returning `(Option (residualFrame × remBudget), recordedCone)`. -/
@[expose] def checkOutlineResProj (budget : Nat) (o : RefineOutline) :
    MonotoneRecordedProjection Nat (Option SpecDef) (Option (UmemView × Nat)) :=
  ⟨buildOutlineReadTree budget o (o.coneFuel budget) o.targetSpecIds o.ensures⟩

/-- Boolean transitive recorded-read projection `MonotoneRecordedProjection Nat (Option SpecDef) Bool`
recording the full transitive `SpecNodeId` dependency cone and checking program refinement via `checkProg`. -/
@[expose] def checkOutlineProj (budget : Nat) (o : RefineOutline) :
    MonotoneRecordedProjection Nat (Option SpecDef) Bool :=
  ⟨ReadTree.bind (buildOutlineReadTree budget o (o.coneFuel budget) o.targetSpecIds o.ensures)
    (fun res => .ret res.isSome)⟩

/-- Agreement on precisely the recorded support preserves both the verdict and its support. -/
theorem checkOutlineProj_frame (budget : Nat) (o : RefineOutline) (env₁ env₂ : SpecEnv)
    (h : ∀ k, k ∈ ((checkOutlineProj budget o).evalWithLog env₁).2 → env₁ k = env₂ k) :
    (checkOutlineProj budget o).evalWithLog env₁ = (checkOutlineProj budget o).evalWithLog env₂ :=
  recordedProjection_frame_invariance _ _ _ h

/-- Discharge a `RefineOutline` against `env` with search budget `budget`: transitions to
`.discharged budget leftover recordedCone` iff `checkProg` succeeds on the full transitive cone. -/
@[expose] def dischargeOutline (env : SpecEnv) (budget : Nat) (o : RefineOutline) : RefineOutline :=
  let (res, cone) := (checkOutlineResProj budget o).evalWithLog env
  match res with
  | some (leftover, _) => { o with status := .discharged budget leftover cone, proofSource := .autoLi }
  | none =>
    -- A failed retry against a new environment cannot certify the old result.
    match o.status with
    | .discharged .. => { o with status := .openHole "recheck" o.ensures, proofSource := .autoLi }
    | _ => o

theorem dischargeOutline_program (env : SpecEnv) (budget : Nat) (o : RefineOutline) :
    (dischargeOutline env budget o).program = o.program := by
  unfold dischargeOutline
  cases (checkOutlineResProj budget o).evalWithLog env with
  | mk res cone => cases res <;> cases o.status <;> rfl

/-- Fill a named typed hole `?holeName` in a single `RefineOutline`, discharging it via `checkProg`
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
    let candidate := dischargeOutline env budget c
    if candidate.status.isDischarged then some candidate
    else resolveOutlineCandidates env budget rest

/-- Fill a named typed hole `?holeName` across a `ProofTelescope`. -/
@[expose] def fillTypedHoleInTelescope (env : SpecEnv) (budget : Nat) (holeName : String)
    (tele : ProofTelescope) : ProofTelescope :=
  tele.map (fillTypedHole env budget holeName)

/-- Decide whether the cone has no edited supports. -/
@[expose] def coneDisjoint (recordedCone editedIds : List Nat) : Bool :=
  let edits := Std.TreeSet.ofList editedIds
  recordedCone.all (fun k => !(edits.contains k))

/-- Preserve stored certificates and attribute exactly the dependencies
that changed. A blocked certificate accumulates failures across edits. -/
@[expose] def reopenBySet (edits : Std.TreeSet Nat) (o : RefineOutline) : RefineOutline :=
  match o.status with
  | .openHole _ _ => o
  | .blocked b f cone dead =>
    let prior := Std.TreeSet.ofList dead
    let deadNow := cone.filter fun k => prior.contains k || edits.contains k
    { o with status := .blocked b f cone deadNow }
  | .discharged b f cone =>
    match cone.filter (fun k => edits.contains k) with
    | [] => o
    | dead => { o with status := .blocked b f cone dead }

@[expose] def reopenOutline (editedIds : List Nat) (o : RefineOutline) : RefineOutline :=
  reopenBySet (Std.TreeSet.ofList editedIds) o

/-- Build the edit index once for all outlines in the telescope. -/
@[expose] def reopenAffectedObligations (editedIds : List Nat) (tele : ProofTelescope) :
    ProofTelescope :=
  let edits := Std.TreeSet.ofList editedIds
  tele.map (reopenBySet edits)

theorem reopenAffectedObligations_eq (edits : List Nat) (tele : ProofTelescope) :
    reopenAffectedObligations edits tele = tele.map (reopenOutline edits) := rfl

/-- Read through the same update used for invalidation. -/
@[expose] def readOutlineAgainstEdit (editedIds : List Nat) (o : RefineOutline) : OutlineReading :=
  match (reopenOutline editedIds o).status with
  | .openHole hn _ => .openHole hn
  | .discharged _ _ cone => .usable cone
  | .blocked _ _ _ dead => .blocked dead

/-! ## 5. Transitive Semantic Entailment, Incremental Soundness, & Mixin Framing Theorems -/

/-- Every reachable contract is conjoined once with the postcondition.
The certificate concerns the actual program and the whole precondition. For a
program the budget is also the meter it needs. -/
@[expose] def OutlineEntailsIn (env : SpecEnv) (o : RefineOutline) : Prop :=
  ∃ budget targetGoal,
    resolveTargetGoal env (o.coneFuel budget) o.targetSpecIds o.ensures = some targetGoal ∧
    ProgEntails budget o.program (o.owns.sep o.requires) targetGoal

/-- Semantic proofs use the same support log as the automatic checker, without
requiring that checker to discover the proof. -/
@[expose] def targetProjection (budget : Nat) (o : RefineOutline) :
    MonotoneRecordedProjection Nat (Option SpecDef) (Option LiAssertion) :=
  ⟨buildOutlineReadTreeAux [] (o.coneFuel budget) o.targetSpecIds o.ensures⟩

/-- Semantic proofs carry no computed residual. In both cases the recorded
support must be exactly the actual read log of the goal. -/
@[expose] def OutlineCertificate (env : SpecEnv) (o : RefineOutline) (budget : Nat)
    (frame : UmemView) (cone : List Nat) : Prop :=
  match o.proofSource with
  | .autoLi =>
    ∃ rem, (checkOutlineResProj budget o).evalWithLog env = (some (frame, rem), cone)
  | .provedBySemanticWitness _ _ =>
    frame = .hole ∧ ∃ goal, (targetProjection budget o).evalWithLog env = (some goal, cone) ∧
      ProgEntails budget o.program (o.owns.sep o.requires) goal

/-- Every discharged outline has a live certificate and is semantically valid. -/
@[expose] def TelescopeDischargedValid (env : SpecEnv) (tele : ProofTelescope) : Prop :=
  ∀ o, o ∈ tele → ∀ budget frame cone,
    o.status = .discharged budget frame cone →
    OutlineCertificate env o budget frame cone ∧ OutlineEntailsIn env o

abbrev ValidProofTelescope := TelescopeDischargedValid

theorem validProofTelescope_nil (env : SpecEnv) : ValidProofTelescope env [] := by
  intro o h
  cases h

theorem validProofTelescope_open (env : SpecEnv) (o : RefineOutline)
    (h : o.status.isOpenHole = true) : ValidProofTelescope env [o] := by
  intro x hx b f c hs
  obtain rfl := List.mem_singleton.mp hx
  rw [hs] at h
  cases h

theorem validProofTelescope_cons {env : SpecEnv} {o : RefineOutline} {os : ProofTelescope}
    (head : ValidProofTelescope env [o]) (tail : ValidProofTelescope env os) :
    ValidProofTelescope env (o :: os) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hm
  · exact head _ (.head _)
  · exact tail _ hm

/-- Evidence that solves the named typed hole. Goal resolution accounts for
all transitive dependencies. The Lean proof may use any valid reasoning. -/
structure SemanticOutlineProof (env : SpecEnv) (o : RefineOutline) where
  holeName : String
  witnessDigest : UInt64
  budget : Nat
  goal : LiAssertion
  isHole : o.status = .openHole holeName o.ensures
  resolves : resolveTargetGoal env (o.coneFuel budget) o.targetSpecIds o.ensures = some goal
  valid : ProgEntails budget o.program (o.owns.sep o.requires) goal

/-- Fill a hole by a kernel proof. The stored log is computed from the environment
and cannot be supplied by the author of the proof. -/
@[expose] def fillHoleWithProof (env : SpecEnv) (o : RefineOutline)
    (p : SemanticOutlineProof env o) : RefineOutline :=
  { o with
    status := .discharged p.budget .hole ((targetProjection p.budget o).evalWithLog env).2
    proofSource := .provedBySemanticWitness p.holeName p.witnessDigest }

theorem fillHoleWithProof_sound (env : SpecEnv) (o : RefineOutline) (p : SemanticOutlineProof env o) :
    OutlineEntailsIn env (fillHoleWithProof env o p) ∧
    ValidProofTelescope env [fillHoleWithProof env o p] := by
  have entails : OutlineEntailsIn env (fillHoleWithProof env o p) :=
    ⟨p.budget, p.goal, p.resolves, p.valid⟩
  refine ⟨entails, ?_⟩
  intro x hx b f c hs
  obtain rfl := List.mem_singleton.mp hx
  change ObligationStatus.discharged p.budget .hole
    ((targetProjection p.budget o).evalWithLog env).2 = .discharged b f c at hs
  cases hs
  have read : ((targetProjection p.budget o).evalWithLog env).1 = some p.goal := p.resolves
  exact ⟨⟨rfl, p.goal, Prod.ext read rfl, p.valid⟩, entails⟩

/-- A bounded position identifies one exact obligation even if two holes share
a name. Lean checks the user proof against the actual element at that position. -/
@[expose] def fillHoleWithProofInTelescope (env : SpecEnv) (tele : ProofTelescope)
    (i : Fin tele.length) (p : SemanticOutlineProof env (tele.get i)) : ProofTelescope :=
  tele.set i.val (fillHoleWithProof env (tele.get i) p)

theorem fillHoleWithProofInTelescope_sound (env : SpecEnv) (tele : ProofTelescope)
    (i : Fin tele.length) (p : SemanticOutlineProof env (tele.get i))
    (valid : ValidProofTelescope env tele) :
    let original := tele.get i
    let updated := fillHoleWithProofInTelescope env tele i p
    original.status = .openHole p.holeName original.ensures ∧
    fillHoleWithProof env original p ∈ updated ∧ ValidProofTelescope env updated := by
  refine ⟨p.isHole, List.mem_set i.isLt _, ?_⟩
  intro o h
  rcases List.mem_or_eq_of_mem_set h with old | rfl
  · exact valid o old
  · exact (fillHoleWithProof_sound env (tele.get i) p).2 _ (.head _)

end Aurora.Lithium.ObligationCone

end
