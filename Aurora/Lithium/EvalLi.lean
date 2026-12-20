module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.ModesAndGrades
public import Aurora.Core.BunchedUmem
public import Aurora.Core.ABTAndCAM
public import Aurora.Prelude.Basic
public import Aurora.Core.JudgeSpec

/-!
# `Aurora.Lithium.EvalLi` — `AuroraLithium`, Reflective `CertCut` Judges, `< 150 KB` `aurorac-micro`, & 12-Region `ZkAurora`

Mechanizes the zero-backtracking separation-logic elaborator, the four reflective `CertCut`
`JudgeSpec` instances, the `SpaceBank`-bounded `< 150 KiB` `aurorac-micro` checker, and the
12-region `ZkAurora` self-verifier activation book with **zero** `Lean.*` imports, **zero**
`sorry`, **zero** `partial`, and **zero** `Classical.choice` in `Type` definitions:

1. **`AuroraLithium` Deterministic Separation-Logic Elaborator (`LiAssertion`, `evalLi`, `evalLi_sound`)**:
   - Syntactic bunched assertions over 16-ary `Aurora.Core.Umem.NibPath` unique spatial keys
     (`emp`, `pureEq`, `ownsAnchor`, `holdsSensory`, `ownsSoonSlot`, `sep`, `wand`);
   - Single-pass deterministic `evalLi` subtracting unique `NibPath` atoms via `guardedRestrictView` /
     `guardedComplementView` with zero backtracking search and `RefinedProsa` WCET budget accounting;
   - Proves `evalLi_sound`, `evalLi_nonempty_witness`, `evalLi_anti_aliasing_refusal`, and
     `evalLi_sensory_reusable_witness`.

2. **Four Complete Reflective `CertCut` `JudgeSpec` Instances**:
   - `lratRupJudgeSpec` (`R_lrat_rup`): total RUP unit-propagation proof-chain checker (`0` hashes);
   - `farkasJudgeSpec` (`R_farkas`): non-negative integer linear infeasibility certificate checker;
   - `grobnerIdealJudgeSpec` (`R_grobner`): multivariate polynomial ideal-membership cofactor
     checker via exact canonical sparse polynomial normalization over `Int`;
   - `ccEqSatJudgeSpec` (`R_cc`): congruence-closure proof DAG checker over `GroundTerm` equations.

3. **`< 150 KB` `aurorac-micro` Unboxed Arena Kernel & 12-Region `ZkAurora` Self-Verifier Book**:
   - `AuroracMicroState` & `runAuroracMicro`: `SpaceBank`-watermarked zero-GC kernel enforcing
     `maxArenaWords * 8 ≤ 153600` (`150 KiB`) across `checkConvDag`, `checkDerivDag`, and all four
     `CertCut` judges (`auroracMicro_sound_and_within_150kb`);
   - `ZkAuroraRegionId` (`r0Entry .. r11LobBudget`), fuel-descending `PointerLink`s, `LobCost`
     conservation, and `zkAuroraBook_trace_sound` with full 12-region concrete witness.
-/

public section

namespace Aurora.Lithium

open Aurora.Core
open Aurora.Core.Umem
open Aurora.Core.ABT
open Aurora.Prelude (CommRingModel)
open Aurora.Core.Judge
open Aurora.Proof.PresSquares

/-! ## 1. `AuroraLithium` Zero-Backtracking Separation-Logic Elaborator (`LiAssertion`, `evalLi`) -/

/-- Canonical 8-byte little-endian digest encoding of a 64-bit anchor root word. -/
@[expose] def u64ToBytes8 (w : UInt64) : ByteArray :=
  let n := w.toNat
  ByteArray.mk #[
    UInt8.ofNat (n % 256),
    UInt8.ofNat ((n / 256) % 256),
    UInt8.ofNat ((n / 65536) % 256),
    UInt8.ofNat ((n / 16777216) % 256),
    UInt8.ofNat ((n / 4294967296) % 256),
    UInt8.ofNat ((n / 1099511627776) % 256),
    UInt8.ofNat ((n / 281474976710656) % 256),
    UInt8.ofNat ((n / 72057594037927936) % 256)
  ]

/-- Persistent leaf lookup uses the kernel's compressed radix addresses. -/
@[expose] def guardedSensoryAt (p : NibPath) (v : UmemView) : Option ByteArray :=
  match resolveGuardedView p v with
  | some (.roSensory d) => some d
  | _ => none

/-- The two observable leaf kinds at a logical address, independent of guard layout. -/
@[expose] def guardedReads (p : NibPath) (v : UmemView) : Option ExclKind × Option ByteArray :=
  (guardedExclAt p v, guardedSensoryAt p v)

theorem guardedReads_node (p : NibPath) (gb gl bank : Nat) (slots : Nib → UmemView) :
    guardedReads p (.capNode gb gl bank slots) =
      match stripGuardNibs (guardBitsToNibs gb gl) p with
      | some (i :: rest) => guardedReads rest (slots i)
      | _ => (none, none) := by
  unfold guardedReads guardedExclAt guardedSensoryAt resolveGuardedView
  cases stripGuardNibs (guardBitsToNibs gb gl) p with
  | none => rfl
  | some rem => cases rem <;> rfl

theorem guardedReads_excl {p : NibPath} {v : UmemView} {k : ExclKind}
    (h : guardedExclAt p v = some k) : guardedReads p v = (some k, none) := by
  unfold guardedReads guardedExclAt guardedSensoryAt
  cases hv : resolveGuardedView p v with
  | none => simp [guardedExclAt, guardedSensoryAt, hv] at h
  | some t => cases t <;> simp_all [guardedExclAt, guardedSensoryAt]

theorem guardedReads_sensory {p : NibPath} {v : UmemView} {d : ByteArray}
    (h : guardedSensoryAt p v = some d) : guardedReads p v = (none, some d) := by
  unfold guardedReads guardedExclAt guardedSensoryAt
  cases hv : resolveGuardedView p v with
  | none => simp [guardedExclAt, guardedSensoryAt, hv] at h
  | some t => cases t <;> simp_all [guardedExclAt, guardedSensoryAt]

/-- At a resolved leaf, a singleton split takes precisely that path. The frame
retains all other leaves and the selected leaf's persistent component. -/
theorem guardedReads_split (v : UmemView) (p : NibPath)
    (h : guardedReads p v ≠ (none, none)) (q : NibPath) :
    guardedReads q (guardedRestrictView [p] v) =
      (if q = p then guardedReads p v else (none, none)) ∧
    guardedReads q (guardedComplementView [p] v) =
      (if q = p then (none, (guardedReads p v).2) else guardedReads q v) := by
  induction v generalizing p q with
  | hole => exact False.elim (h rfl)
  | roSensory d | exclLeaf k =>
    cases p with
    | cons => exact False.elim (h rfl)
    | nil => cases q <;> exact ⟨rfl, rfl⟩
  | capNode gb gl bank slots ih =>
    rw [guardedReads_node] at h
    cases hp : stripGuardNibs (guardBitsToNibs gb gl) p with
    | none => rw [hp] at h; exact False.elim (h rfl)
    | some r =>
      rw [hp] at h
      cases r with
      | nil => exact False.elim (h rfl)
      | cons i rest =>
        have hs : stripSupportPrefix (guardBitsToNibs gb gl) [p] = [i :: rest] := by
          simp [stripSupportPrefix, hp]
        simp only [guardedRestrictView, guardedComplementView, hs, hasRootPath, List.any,
          List.isEmpty, Bool.false_or, Bool.false_eq_true, ↓reduceIte, guardedReads_node, hp]
        cases hq : stripGuardNibs (guardBitsToNibs gb gl) q with
        | none =>
          have hne : q ≠ p := fun e => by subst q; rw [hp] at hq; cases hq
          simp [hne]
        | some r' =>
          have heq : q = p ↔ r' = i :: rest := by
            rw [stripGuardNibs_eq_some_imp _ _ _ hq, stripGuardNibs_eq_some_imp _ _ _ hp,
              List.append_cancel_left_eq]
          cases r' with
          | nil => simp [heq]
          | cons j tail =>
            by_cases he : j = i
            · subst j
              simp only [heq, List.cons.injEq, true_and, stepSupport, List.filterMap_cons,
                ↓reduceIte, List.filterMap_nil]
              exact ih i rest h tail
            · have hstep : stepSupport j [i :: rest] = [] := by simp [stepSupport, Ne.symm he]
              simp only [heq, List.cons.injEq, he, false_and, ↓reduceIte, hstep]
              exact ⟨rfl, rfl⟩

/-- Syntactic bunched separation-logic assertions over unique 16-ary `NibPath` spatial keys. -/
inductive LiAssertion : Type where
  | emp
  | pureEq       (a b : UInt64)
  | ownsAnchor   (path : NibPath) (expectedRoot : UInt64)
  | holdsSensory (path : NibPath) (expectedRoot : UInt64)
  | ownsSoonSlot (path : NibPath) (slotIdx gen : Nat)
  | sep          (P Q : LiAssertion)
  | wand         (P Q : LiAssertion)
  deriving DecidableEq, Repr

/-- Semantic separation-logic satisfaction `LiSat view goal` closed under `viewOp` separating
conjunction and magic wand. -/
@[expose] def LiSat : UmemView → LiAssertion → Prop
  | v, .emp => v = .hole
  | v, .pureEq a b => v = .hole ∧ a = b
  | v, .ownsAnchor path expectedRoot =>
    ∀ q, guardedReads q v = if q = path then
      (some (.anchoredCell (u64ToBytes8 expectedRoot)), none) else (none, none)
  | v, .holdsSensory path expectedRoot =>
    ∀ q, guardedReads q v = if q = path then
      (none, some (u64ToBytes8 expectedRoot)) else (none, none)
  | v, .ownsSoonSlot path slotIdx gen =>
    ∀ q, guardedReads q v = if q = path then (some (.soonSlot slotIdx gen), none) else (none, none)
  | v, .sep P Q =>
    ∃ v₁ v₂ : UmemView, viewOp v₁ v₂ = some v ∧ LiSat v₁ P ∧ LiSat v₂ Q
  | v, .wand P Q =>
    ∀ vP vAll : UmemView, LiSat vP P → viewOp v vP = some vAll → LiSat vAll Q

/-- Constructive exposed equality on `ExclKind` (reduces cleanly across module boundaries). -/
@[expose] def exclKindEq : ExclKind → ExclKind → Bool
  | .anchoredCell d₁, .anchoredCell d₂ => d₁ == d₂
  | .rwTwistPage w₁, .rwTwistPage w₂ => w₁ == w₂
  | .soonSlot s₁ g₁, .soonSlot s₂ g₂ => s₁ == s₂ && g₁ == g₂
  | .inFlightLease b₁ g₁, .inFlightLease b₂ g₂ => b₁ == b₂ && g₁ == g₂
  | .reuseCredit w₁, .reuseCredit w₂ => w₁ == w₂
  | _, _ => false

private theorem eq_of_exclKindEq : {a b : ExclKind} → exclKindEq a b = true → a = b
  | .anchoredCell d₁, .anchoredCell d₂, h => congrArg ExclKind.anchoredCell (beq_iff_eq.mp h)
  | .rwTwistPage w₁, .rwTwistPage w₂, h => congrArg ExclKind.rwTwistPage (beq_iff_eq.mp h)
  | .soonSlot s₁ g₁, .soonSlot s₂ g₂, h => by
    simp only [exclKindEq, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1, h.2]
  | .inFlightLease b₁ g₁, .inFlightLease b₂ g₂, h => by
    simp only [exclKindEq, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1, h.2]
  | .reuseCredit w₁, .reuseCredit w₂, h => congrArg ExclKind.reuseCredit (beq_iff_eq.mp h)
  | .anchoredCell _, .rwTwistPage _, h => by cases h
  | .anchoredCell _, .soonSlot _ _, h => by cases h
  | .anchoredCell _, .inFlightLease _ _, h => by cases h
  | .anchoredCell _, .reuseCredit _, h => by cases h
  | .rwTwistPage _, .anchoredCell _, h => by cases h
  | .rwTwistPage _, .soonSlot _ _, h => by cases h
  | .rwTwistPage _, .inFlightLease _ _, h => by cases h
  | .rwTwistPage _, .reuseCredit _, h => by cases h
  | .soonSlot _ _, .anchoredCell _, h => by cases h
  | .soonSlot _ _, .rwTwistPage _, h => by cases h
  | .soonSlot _ _, .inFlightLease _ _, h => by cases h
  | .soonSlot _ _, .reuseCredit _, h => by cases h
  | .inFlightLease _ _, .anchoredCell _, h => by cases h
  | .inFlightLease _ _, .rwTwistPage _, h => by cases h
  | .inFlightLease _ _, .soonSlot _ _, h => by cases h
  | .inFlightLease _ _, .reuseCredit _, h => by cases h
  | .reuseCredit _, .anchoredCell _, h => by cases h
  | .reuseCredit _, .rwTwistPage _, h => by cases h
  | .reuseCredit _, .soonSlot _ _, h => by cases h
  | .reuseCredit _, .inFlightLease _ _, h => by cases h

/-- Constructive exposed equality on `Option ExclKind`. -/
@[expose] def optExclEq : Option ExclKind → Option ExclKind → Bool
  | none, none => true
  | some a, some b => exclKindEq a b
  | _, _ => false

theorem eq_of_optExclEq : {a b : Option ExclKind} → optExclEq a b = true → a = b
  | none, none, _ => rfl
  | some _, some _, h => congrArg some (eq_of_exclKindEq h)
  | none, some _, h => by cases h
  | some _, none, h => by cases h

/-- Deterministic zero-backtracking `AuroraLithium` separation-logic elaborator:
subtracts each unique `NibPath` spatial atom in a single deterministic pass using
`guardedRestrictView`/`guardedComplementView` while accounting for `RefinedProsa` WCET budget. -/
@[expose] def evalLi (budgetWcet : Nat) (pre : UmemView) (goal : LiAssertion) :
    Option (UmemView × Nat) :=
  match budgetWcet with
  | 0 => none
  | rem + 1 =>
    match goal with
    | .emp => some (pre, rem)
    | .pureEq a b => if a == b then some (pre, rem) else none
    | .ownsAnchor path expectedRoot =>
      if optExclEq (guardedExclAt path pre) (some (.anchoredCell (u64ToBytes8 expectedRoot))) then
        some (guardedComplementView [path] pre, rem)
      else
        none
    | .holdsSensory path expectedRoot =>
      if guardedSensoryAt path pre == some (u64ToBytes8 expectedRoot) then
        some (guardedComplementView [path] pre, rem)
      else
        none
    | .ownsSoonSlot path slotIdx gen =>
      if optExclEq (guardedExclAt path pre) (some (.soonSlot slotIdx gen)) then
        some (guardedComplementView [path] pre, rem)
      else
        none
    | .sep P Q =>
      match evalLi rem pre P with
      | none => none
      | some (midFrame, rem1) => evalLi rem1 midFrame Q
    | .wand P Q =>
      if P == Q then
        some (pre, rem)
      else
        match Q with
        | .sep q₁ q₂ =>
          if q₁ == P then
            evalLi rem pre q₂
          else if q₂ == P then
            evalLi rem pre q₁
          else
            none
        | .emp | .pureEq _ _ | .ownsAnchor _ _ | .holdsSensory _ _ | .ownsSoonSlot _ _ _ | .wand _ _ =>
          none

/-- **`AuroraLithium` Soundness (`evalLi_sound`):**
Whenever deterministic single-pass elaboration succeeds with `(leftoverFrame, remBudget)`, there
exists an owned sub-view `owned` disjointly composing with `leftoverFrame` back to `view`
(`viewOp owned leftoverFrame = some view`) that semantically satisfies `LiSat owned goal`. -/
theorem evalLi_sound :
    (goal : LiAssertion) → (budget : Nat) → (view leftoverFrame : UmemView) → (remBudget : Nat) →
    evalLi budget view goal = some (leftoverFrame, remBudget) →
    ∃ owned : UmemView, viewOp owned leftoverFrame = some view ∧ LiSat owned goal
  | _, 0, _, _, _, h => by unfold evalLi at h; cases h
  | .emp, _ + 1, view, _, _, h => by
    dsimp only [evalLi] at h
    injection h with hp; injection hp with hf _; subst hf
    exact ⟨.hole, viewOp_hole_left view, rfl⟩
  | .pureEq a b, _ + 1, view, _, _, h => by
    dsimp only [evalLi] at h
    cases hEq : (a == b) with
    | false => rw [hEq] at h; cases h
    | true =>
      rw [hEq] at h
      simp only [↓reduceIte] at h
      injection h with hp; injection hp with hf _; subst hf
      exact ⟨.hole, viewOp_hole_left view, ⟨rfl, beq_iff_eq.mp hEq⟩⟩
  | .ownsAnchor path expectedRoot, _ + 1, view, _, _, h => by
    dsimp only [evalLi] at h
    cases hChk : optExclEq (guardedExclAt path view) (some (.anchoredCell (u64ToBytes8 expectedRoot))) with
    | false => rw [hChk] at h; cases h
    | true =>
      rw [hChk] at h
      simp only [↓reduceIte] at h
      injection h with hp; injection hp with hf _; subst hf
      refine ⟨guardedRestrictView [path] view, guardedSplitView_support_valid [path] view, ?_⟩
      have hLeaf := guardedReads_excl (eq_of_optExclEq hChk)
      intro q
      rw [(guardedReads_split view path (by rw [hLeaf]; intro e; cases e) q).1, hLeaf]
  | .holdsSensory path expectedRoot, _ + 1, view, _, _, h => by
    dsimp only [evalLi] at h
    cases hChk : (guardedSensoryAt path view == some (u64ToBytes8 expectedRoot)) with
    | false => rw [hChk] at h; cases h
    | true =>
      rw [hChk] at h
      simp only [↓reduceIte] at h
      injection h with hp; injection hp with hf _; subst hf
      refine ⟨guardedRestrictView [path] view, guardedSplitView_support_valid [path] view, ?_⟩
      have hLeaf := guardedReads_sensory (beq_iff_eq.mp hChk)
      intro q
      rw [(guardedReads_split view path (by rw [hLeaf]; intro e; cases e) q).1, hLeaf]
  | .ownsSoonSlot path slotIdx gen, _ + 1, view, _, _, h => by
    dsimp only [evalLi] at h
    cases hChk : optExclEq (guardedExclAt path view) (some (.soonSlot slotIdx gen)) with
    | false => rw [hChk] at h; cases h
    | true =>
      rw [hChk] at h
      simp only [↓reduceIte] at h
      injection h with hp; injection hp with hf _; subst hf
      refine ⟨guardedRestrictView [path] view, guardedSplitView_support_valid [path] view, ?_⟩
      have hLeaf := guardedReads_excl (eq_of_optExclEq hChk)
      intro q
      rw [(guardedReads_split view path (by rw [hLeaf]; intro e; cases e) q).1, hLeaf]
  | .sep P Q, rem + 1, view, leftoverFrame, remBudget, h => by
    dsimp only [evalLi] at h
    cases hP : evalLi rem view P with
    | none => rw [hP] at h; cases h
    | some pRes =>
      rcases pRes with ⟨midFrame, rem1⟩
      rw [hP] at h
      obtain ⟨o₁, hOp₁, hSat₁⟩ := evalLi_sound P rem view midFrame rem1 hP
      obtain ⟨o₂, hOp₂, hSat₂⟩ := evalLi_sound Q rem1 midFrame leftoverFrame remBudget h
      have hAssoc := viewOp_assoc o₁ o₂ leftoverFrame
      rw [hOp₂, Option.bind_some, hOp₁] at hAssoc
      cases h12 : viewOp o₁ o₂ with
      | none => rw [h12, Option.bind_none] at hAssoc; cases hAssoc
      | some o12 =>
        rw [h12, Option.bind_some] at hAssoc
        exact ⟨o12, hAssoc, ⟨o₁, o₂, h12, hSat₁, hSat₂⟩⟩
  | .wand P Q, rem + 1, view, leftoverFrame, remBudget, h => by
    unfold evalLi at h
    dsimp only at h
    cases hEqPQ : (P == Q) with
    | true =>
      rw [hEqPQ] at h
      simp only [↓reduceIte] at h
      injection h with hp; injection hp with hf _; subst hf
      have hPQ : P = Q := beq_iff_eq.mp hEqPQ
      subst hPQ
      refine ⟨.hole, viewOp_hole_left view, ?_⟩
      intro vP vAll hSatP hOp
      injection hOp with hEq
      subst hEq
      exact hSatP
    | false =>
      rw [hEqPQ] at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      cases Q with
      | emp | pureEq _ _ | ownsAnchor _ _ | holdsSensory _ _ | ownsSoonSlot _ _ _ | wand _ _ =>
        cases h
      | sep q₁ q₂ =>
        dsimp only at h
        cases hQ1 : (q₁ == P) with
        | true =>
          rw [hQ1] at h
          simp only [↓reduceIte] at h
          have hEq1 : q₁ = P := beq_iff_eq.mp hQ1
          subst hEq1
          obtain ⟨oR, hOpR, hSatR⟩ := evalLi_sound q₂ rem view leftoverFrame remBudget h
          refine ⟨oR, hOpR, ?_⟩
          intro vP vAll hSatP hOpAll
          rw [viewOp_comm] at hOpAll
          exact ⟨vP, oR, hOpAll, hSatP, hSatR⟩
        | false =>
          rw [hQ1] at h
          simp only [Bool.false_eq_true, ↓reduceIte] at h
          cases hQ2 : (q₂ == P) with
          | false => rw [hQ2] at h; cases h
          | true =>
            rw [hQ2] at h
            simp only [↓reduceIte] at h
            have hEq2 : q₂ = P := beq_iff_eq.mp hQ2
            subst hEq2
            obtain ⟨oL, hOpL, hSatL⟩ := evalLi_sound q₁ rem view leftoverFrame remBudget h
            refine ⟨oL, hOpL, ?_⟩
            intro vP vAll hSatP hOpAll
            exact ⟨oL, vP, hOpAll, hSatL, hSatP⟩

/-- Discharge when the caller will discard the frame. Persistent reads may remain. -/
@[expose] def evalLiNoExclDrop (budget : Nat) (v : UmemView) (goal : LiAssertion) :
    Option (UmemView × Nat) :=
  (evalLi budget v goal).filter fun result => !hasExcl result.1

theorem evalLiNoExclDrop_iff (budget : Nat) (v : UmemView) (goal : LiAssertion)
    (leftover : UmemView) (rem : Nat) :
    evalLiNoExclDrop budget v goal = some (leftover, rem) ↔
      evalLi budget v goal = some (leftover, rem) ∧ hasExcl leftover = false := by
  simp [evalLiNoExclDrop, Option.filter_eq_some_iff]

theorem evalLiNoExclDrop_sound (budget : Nat) (v : UmemView) (goal : LiAssertion)
    (leftover : UmemView) (rem : Nat)
    (h : evalLiNoExclDrop budget v goal = some (leftover, rem)) :
    (∃ owned, viewOp owned leftover = some v ∧ LiSat owned goal) ∧ hasExcl leftover = false := by
  obtain ⟨hr, he⟩ := (evalLiNoExclDrop_iff ..).mp h
  exact ⟨evalLi_sound goal budget v leftover rem hr, he⟩

theorem unconsumed_soonSlot_rejected_by_noExclDrop (budget slot gen : Nat) :
    evalLiNoExclDrop budget (.exclLeaf (.soonSlot slot gen)) .emp = none ∧
    evalLiNoExclDrop budget (.exclLeaf (.inFlightLease slot gen)) .emp = none := by
  cases budget <;> exact ⟨rfl, rfl⟩

@[expose] def guardedLithiumView : UmemView :=
  .capNode 5 1 1 fun i =>
    if i.val = 0 then .exclLeaf (.anchoredCell (u64ToBytes8 42))
    else if i.val = 1 then .roSensory (u64ToBytes8 17)
    else .hole

theorem guardedLithium_witness :
    (evalLi 1 guardedLithiumView (.ownsAnchor [5, 0] 42)).isSome = true ∧
    evalLi 1 guardedLithiumView (.ownsAnchor [0] 42) = none ∧
    evalLi 1 guardedLithiumView (.holdsSensory [1] 17) = none ∧
    (evalLiNoExclDrop 3 guardedLithiumView
      (.sep (.ownsAnchor [5, 0] 42) (.holdsSensory [5, 1] 17))).isSome = true ∧
    evalLiNoExclDrop 1 guardedLithiumView (.holdsSensory [5, 1] 17) = none :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Concrete 16-ary `capNode` holding an exclusive `anchoredCell` at slot `0`, a persistent
`roSensory` mount at slot `1`, and a `soonSlot` at slot `2`. -/
@[expose] def sampleLithiumView : UmemView :=
  .capNode 0 0 1 fun i =>
    if i.val = 0 then .exclLeaf (.anchoredCell (u64ToBytes8 0xAA01))
    else if i.val = 1 then .roSensory (u64ToBytes8 0xBB02)
    else if i.val = 2 then .exclLeaf (.soonSlot 7 3)
    else .hole

/-- Concrete multi-atom `LiAssertion` exercising `.sep`, `.ownsAnchor`, `.holdsSensory`,
`.ownsSoonSlot`, `.pureEq`, and `.wand`. -/
@[expose] def sampleLithiumGoal : LiAssertion :=
  .sep (.ownsAnchor [⟨0, by omega⟩] 0xAA01)
    (.sep (.holdsSensory [⟨1, by omega⟩] 0xBB02)
      (.sep (.pureEq 42 42)
        (.wand (.emp) (.sep .emp (.ownsSoonSlot [⟨2, by omega⟩] 7 3)))))

/-- **Closed Non-Degenerate Execution Witness (`evalLi_nonempty_witness`):**
Demonstrates deterministic single-pass `evalLi` succeeding on `sampleLithiumView` against
`sampleLithiumGoal` and constructively witnesses `LiSat`. -/
theorem evalLi_nonempty_witness :
    (evalLi 16 sampleLithiumView sampleLithiumGoal).isSome = true ∧
    LiSat (guardedRestrictView [[0]] sampleLithiumView) (.ownsAnchor [0] 0xAA01) := by
  refine ⟨by decide, fun q => ?_⟩
  exact (guardedReads_split sampleLithiumView [0] (by intro e; cases e) q).1

/-- **Anti-Aliasing Refusal Witness (`evalLi_anti_aliasing_refusal`):**
Attempting to claim the same exclusive `ownsAnchor` twice in `.sep` deterministically fails (`none`). -/
theorem evalLi_anti_aliasing_refusal :
    evalLi 16 sampleLithiumView
      (.sep (.ownsAnchor [⟨0, by omega⟩] 0xAA01) (.ownsAnchor [⟨0, by omega⟩] 0xAA01)) = none := by
  have hNone : (evalLi 16 sampleLithiumView
      (.sep (.ownsAnchor [⟨0, by omega⟩] 0xAA01) (.ownsAnchor [⟨0, by omega⟩] 0xAA01))).isNone = true := by
    decide
  exact Option.isNone_iff_eq_none.mp hNone

/-- **Persistent Sensory Reuse Witness (`evalLi_sensory_reusable_witness`):**
Claiming a persistent `holdsSensory` mount twice in `.sep` succeeds deterministically because
`guardedComplementView` retains `.roSensory` leaves. -/
theorem evalLi_sensory_reusable_witness :
    (evalLi 16 sampleLithiumView
      (.sep (.holdsSensory [⟨1, by omega⟩] 0xBB02) (.holdsSensory [⟨1, by omega⟩] 0xBB02))).isSome = true := by
  decide

/-! ## 2. Reflective `CertCut` Judge (i): `lratRupJudgeSpec` (`R_lrat_rup`) -/

/-- Boolean CNF literal `(var, pos)`. -/
structure CnfLit where
  var : Nat
  pos : Bool
  deriving DecidableEq, Repr, Inhabited

@[expose] def CnfLit.neg (l : CnfLit) : CnfLit :=
  { var := l.var, pos := !l.pos }

abbrev CnfClause := List CnfLit
abbrev CnfFormula := List CnfClause

@[expose] def evalLit (assign : Nat → Bool) (l : CnfLit) : Bool :=
  if l.pos then assign l.var else !(assign l.var)

theorem evalLit_neg (assign : Nat → Bool) (l : CnfLit) :
    evalLit assign l.neg = !(evalLit assign l) := by
  unfold evalLit CnfLit.neg
  cases l.pos <;> cases assign l.var <;> rfl

@[expose] def evalClause (assign : Nat → Bool) (cl : CnfClause) : Bool :=
  cl.any (evalLit assign)

@[expose] def evalCnf (assign : Nat → Bool) (f : CnfFormula) : Bool :=
  f.all (evalClause assign)

structure LratClaim where
  claimId : Nat
  cnf     : CnfFormula
  deriving DecidableEq, Repr

structure LratStep where
  newClause : CnfClause
  hints     : List Nat
  deriving DecidableEq, Repr

structure LratCert where
  claimId : Nat
  steps   : List LratStep
  deriving DecidableEq, Repr

inductive LratErr where
  | claimIdMismatch
  | budgetExceeded
  | rupStepFailed
  | emptyClauseNotDerived
  deriving DecidableEq, Repr

/-- Filter a clause by dropping literals whose negation is already known true in `unitTrue`. -/
@[expose] def filterFalsified (unitTrue : List CnfLit) (cl : CnfClause) : CnfClause :=
  cl.filter (fun l => !(unitTrue.contains l.neg))

/-- Check a single RUP hint chain starting from assumed-true literals `unitTrue`. -/
@[expose] def checkRupHints (db : List CnfClause) : List CnfLit → List Nat → Bool
  | _, [] => false
  | unitTrue, idx :: rest =>
    match nthStep? db idx with
    | none => false
    | some cl =>
      match filterFalsified unitTrue cl with
      | [] => true
      | [u] => checkRupHints db (u :: unitTrue) rest
      | _ :: _ :: _ => false

/-- Check that `newClause` is RUP-implied by `db` using `hints`. -/
@[expose] def checkRupStep (db : List CnfClause) (newClause : CnfClause) (hints : List Nat) : Bool :=
  checkRupHints db (newClause.map CnfLit.neg) hints

/-- Run a sequence of RUP derivation steps, appending each verified clause to `db`. -/
@[expose] def runLratSteps : List CnfClause → List LratStep → Option (List CnfClause)
  | db, [] => some db
  | db, st :: rest =>
    if checkRupStep db st.newClause st.hints then
      runLratSteps (db ++ [st.newClause]) rest
    else
      none

/-- Total LRAT-RUP certificate verifier (`0` hashes, zero backtracking). -/
@[expose] def checkLrat (_ : ExecModel) (budget : Nat) (claim : LratClaim) (cert : LratCert) :
    JudgeVerdict LratErr :=
  if cert.claimId != claim.claimId then
    .refused .claimIdMismatch
  else if !(decide (cert.steps.length ≤ budget)) then
    .refused .budgetExceeded
  else
    match runLratSteps claim.cnf cert.steps with
    | none => .refused .rupStepFailed
    | some finalDb =>
      if finalDb.contains ([] : CnfClause) then .ok else .refused .emptyClauseNotDerived

private theorem mem_of_nthStep {α : Type} :
    (xs : List α) → (i : Nat) → {x : α} → nthStep? xs i = some x → x ∈ xs
  | [], _, _, h => by cases h
  | _ :: _, 0, _, h => by injection h with hx; subst hx; exact .head _
  | _ :: xs, i + 1, _, h => .tail _ (mem_of_nthStep xs i h)

private theorem mem_of_contains {α : Type} [BEq α] [LawfulBEq α] :
    (xs : List α) → (x : α) → xs.contains x = true → x ∈ xs
  | [], _, h => by cases h
  | y :: ys, x, h => by
    simp only [List.contains, List.elem] at h
    cases hEq : (x == y) with
    | true =>
      have hxy : x = y := beq_iff_eq.mp hEq
      subst hxy; exact .head _
    | false =>
      rw [hEq] at h
      exact .tail _ (mem_of_contains ys x h)

private theorem evalClause_filterFalsified (assign : Nat → Bool) (unitTrue : List CnfLit)
    (hUnits : ∀ l, l ∈ unitTrue → evalLit assign l = true) :
    (cl : CnfClause) → evalClause assign cl = true →
    evalClause assign (filterFalsified unitTrue cl) = true
  | [], h => by cases h
  | l :: ls, h => by
    simp only [evalClause, List.any_cons, Bool.or_eq_true] at h
    unfold filterFalsified
    simp only [List.filter_cons]
    cases hCont : unitTrue.contains l.neg with
    | true =>
      have hMem : l.neg ∈ unitTrue := mem_of_contains unitTrue l.neg hCont
      have hNegT : evalLit assign l.neg = true := hUnits l.neg hMem
      rw [evalLit_neg] at hNegT
      have hLF : evalLit assign l = false := by
        cases hV : evalLit assign l <;> simp [hV] at hNegT ⊢
      simp only [Bool.not_true]
      cases h with
      | inl hT => rw [hLF] at hT; cases hT
      | inr hTail => exact evalClause_filterFalsified assign unitTrue hUnits ls hTail
    | false =>
      simp only [Bool.not_false, ↓reduceIte, evalClause, List.any_cons, Bool.or_eq_true]
      cases h with
      | inl hT => exact Or.inl hT
      | inr hTail => exact Or.inr (evalClause_filterFalsified assign unitTrue hUnits ls hTail)

private theorem checkRupHints_sound (assign : Nat → Bool) (db : List CnfClause)
    (hDb : evalCnf assign db = true) :
    (hints : List Nat) → (unitTrue : List CnfLit) →
    (∀ l, l ∈ unitTrue → evalLit assign l = true) →
    checkRupHints db unitTrue hints = true → False
  | [], _, _, h => by cases h
  | idx :: rest, unitTrue, hUnits, h => by
    unfold checkRupHints at h
    cases hGet : nthStep? db idx with
    | none => rw [hGet] at h; cases h
    | some cl =>
      rw [hGet] at h
      dsimp only at h
      have hClMem : cl ∈ db := mem_of_nthStep db idx hGet
      have hClTrue : evalClause assign cl = true := List.all_eq_true.mp hDb cl hClMem
      have hFiltTrue : evalClause assign (filterFalsified unitTrue cl) = true :=
        evalClause_filterFalsified assign unitTrue hUnits cl hClTrue
      cases hRem : filterFalsified unitTrue cl with
      | nil =>
        rw [hRem] at hFiltTrue
        cases hFiltTrue
      | cons u tail =>
        rw [hRem] at h hFiltTrue
        cases tail with
        | nil =>
          simp only [evalClause, List.any_cons, List.any_nil, Bool.or_false] at hFiltTrue
          refine checkRupHints_sound assign db hDb rest (u :: unitTrue) ?_ h
          intro l hMem
          cases List.mem_cons.mp hMem with
          | inl hEq => subst hEq; exact hFiltTrue
          | inr hTl => exact hUnits l hTl
        | cons _ _ => cases h

private theorem checkRupStep_sound (assign : Nat → Bool) (db : List CnfClause)
    (newClause : CnfClause) (hints : List Nat)
    (hDb : evalCnf assign db = true)
    (hRup : checkRupStep db newClause hints = true) :
    evalClause assign newClause = true := by
  cases hCl : evalClause assign newClause with
  | true => rfl
  | false =>
    exfalso
    refine checkRupHints_sound assign db hDb hints (newClause.map CnfLit.neg) ?_ hRup
    intro l hMem
    obtain ⟨orig, hOrigMem, hNegEq⟩ := List.mem_map.mp hMem
    subst hNegEq
    rw [evalLit_neg]
    have hOrigF : evalLit assign orig = false := by
      cases hV : evalLit assign orig with
      | false => rfl
      | true =>
        have hAny : evalClause assign newClause = true :=
          List.any_eq_true.mpr ⟨orig, hOrigMem, hV⟩
        rw [hCl] at hAny
        cases hAny
    rw [hOrigF]; rfl

private theorem runLratSteps_sound (assign : Nat → Bool) :
    (steps : List LratStep) → (db finalDb : List CnfClause) →
    evalCnf assign db = true →
    runLratSteps db steps = some finalDb →
    evalCnf assign finalDb = true
  | [], db, finalDb, hDb, hRun => by
    injection hRun with hEq; subst hEq; exact hDb
  | st :: rest, db, finalDb, hDb, hRun => by
    unfold runLratSteps at hRun
    cases hRup : checkRupStep db st.newClause st.hints with
    | false => rw [hRup] at hRun; cases hRun
    | true =>
      rw [hRup] at hRun
      simp only [↓reduceIte] at hRun
      have hNew : evalClause assign st.newClause = true :=
        checkRupStep_sound assign db st.newClause st.hints hDb hRup
      have hDb' : evalCnf assign (db ++ [st.newClause]) = true := by
        simp only [evalCnf, List.all_append, List.all_cons, List.all_nil, Bool.and_true]
        unfold evalCnf at hDb
        rw [hDb, hNew]; rfl
      exact runLratSteps_sound assign rest (db ++ [st.newClause]) finalDb hDb' hRun

/-- **LRAT-RUP Soundness (`checkLrat_sound`):**
Every CNF formula certified by `checkLrat` is unsatisfiable under all truth assignments. -/
theorem checkLrat_sound (m : ExecModel) (b : Nat) (claim : LratClaim) (cert : LratCert)
    (hOk : checkLrat m b claim cert = .ok) :
    ∀ assign : Nat → Bool, evalCnf assign claim.cnf = false := by
  unfold checkLrat at hOk
  cases hId : (cert.claimId != claim.claimId) with
  | true => rw [hId] at hOk; cases hOk
  | false =>
    rw [hId] at hOk
    simp only [Bool.false_eq_true, ↓reduceIte] at hOk
    cases hBud : decide (cert.steps.length ≤ b) with
    | false => rw [hBud] at hOk; cases hOk
    | true =>
      rw [hBud] at hOk
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hOk
      cases hRun : runLratSteps claim.cnf cert.steps with
      | none => rw [hRun] at hOk; cases hOk
      | some finalDb =>
        rw [hRun] at hOk
        dsimp only at hOk
        cases hEmpty : finalDb.contains ([] : CnfClause) with
        | false => rw [hEmpty] at hOk; cases hOk
        | true =>
          intro assign
          cases hSat : evalCnf assign claim.cnf with
          | false => rfl
          | true =>
            have hFinSat : evalCnf assign finalDb = true :=
              runLratSteps_sound assign cert.steps claim.cnf finalDb hSat hRun
            have hEmptyMem : ([] : CnfClause) ∈ finalDb := mem_of_contains finalDb [] hEmpty
            have hEmptyTrue : evalClause assign [] = true :=
              List.all_eq_true.mp hFinSat [] hEmptyMem
            cases hEmptyTrue

/-- Sample UNSAT CNF `(x₀) ∧ (¬x₀)` certified by 1 RUP step deriving `[]`. -/
@[expose] def sampleLratClaim : LratClaim :=
  { claimId := 1, cnf := [[⟨0, true⟩], [⟨0, false⟩]] }

@[expose] def sampleLratCert : LratCert :=
  { claimId := 1, steps := [{ newClause := [], hints := [0, 1] }] }

/-- **Registered Reflective `JudgeSpec` (i): `lratRupJudgeSpec` (`R_lrat_rup`).** -/
@[expose] def lratRupJudgeSpec : JudgeSpec LratClaim LratCert LratErr where
  check := checkLrat
  Meaning := fun claim => ∀ assign : Nat → Bool, evalCnf assign claim.cnf = false
  sound := checkLrat_sound
  mono_budget := by
    intro m b₁ b₂ claim cert hLe hOk
    unfold checkLrat at hOk ⊢
    cases hId : (cert.claimId != claim.claimId) with
    | true => rw [hId] at hOk; cases hOk
    | false =>
      rw [hId] at hOk
      simp only [Bool.false_eq_true, ↓reduceIte] at hOk ⊢
      cases hB1 : decide (cert.steps.length ≤ b₁) with
      | false => rw [hB1] at hOk; cases hOk
      | true =>
        have hLenLe : cert.steps.length ≤ b₂ := Nat.le_trans (of_decide_eq_true hB1) hLe
        rw [hB1] at hOk
        simp only [hLenLe, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hOk ⊢
        exact hOk
  mono_trust := by
    intro _ _ _ _ _ _ hOk
    exact hOk
  bindsClaim := by
    refine ⟨sampleLratClaim, { claimId := 2, cnf := sampleLratClaim.cnf }, sampleLratCert,
      by decide, ⟨.kernelOnly, 1, by simp [checkLrat, sampleLratClaim, sampleLratCert, runLratSteps, checkRupStep, checkRupHints, nthStep?, filterFalsified, CnfLit.neg]⟩, ?_⟩
    intro m b hOk
    change JudgeVerdict.refused LratErr.claimIdMismatch = JudgeVerdict.ok at hOk
    cases hOk
  inhabited_good :=
    ⟨.kernelOnly, 1, sampleLratClaim, sampleLratCert,
     by simp [checkLrat, sampleLratClaim, sampleLratCert, runLratSteps, checkRupStep, checkRupHints, nthStep?, filterFalsified, CnfLit.neg]⟩
  planted_bad :=
    ⟨.kernelOnly, 1, { claimId := 1, cnf := [[⟨0, true⟩]] },
     { claimId := 1, steps := [] }, .emptyClauseNotDerived,
     by simp [checkLrat, runLratSteps]⟩

/-! ## 3. Reflective `CertCut` Judge (ii): `farkasJudgeSpec` (`R_farkas`) -/

/-- Integer linear inequality $\sum_j c_j x_j \ge \mathrm{rhs}$. -/
structure LinIneq where
  coeffs : List Int
  rhs    : Int
  deriving DecidableEq, Repr

structure FarkasClaim where
  claimId : Nat
  ineqs   : List LinIneq
  deriving DecidableEq, Repr

structure FarkasCert where
  claimId     : Nat
  multipliers : List Nat
  deriving DecidableEq, Repr

inductive FarkasErr where
  | claimIdMismatch
  | lengthMismatch
  | budgetExceeded
  | nonzeroCombination
  | nonPositiveRhs
  deriving DecidableEq, Repr

@[expose] def evalLinExpr (x : Nat → Int) : Nat → List Int → Int
  | _, [] => 0
  | i, c :: cs => c * x i + evalLinExpr x (i + 1) cs

@[expose] def satisfiesIneq (x : Nat → Int) (iq : LinIneq) : Prop :=
  evalLinExpr x 0 iq.coeffs ≥ iq.rhs

@[expose] def satisfiesAll (x : Nat → Int) (iqs : List LinIneq) : Prop :=
  ∀ iq, iq ∈ iqs → satisfiesIneq x iq

/-- Closed concrete witness for `satisfiesIneq` and `satisfiesAll`. -/
theorem satisfiesAll_concrete_witness :
    satisfiesAll (fun _ => (2 : Int)) [{ coeffs := [1], rhs := 1 }] ∧
    satisfiesIneq (fun _ => (2 : Int)) { coeffs := [1], rhs := 1 } := by
  have hOne : satisfiesIneq (fun _ => (2 : Int)) { coeffs := [1], rhs := 1 } := by
    simp [satisfiesIneq, evalLinExpr]
  refine ⟨fun iq hMem => ?_, hOne⟩
  cases List.mem_singleton.mp hMem
  exact hOne

@[expose] def zipAddInt : List Int → List Int → List Int
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: zipAddInt xs ys

@[expose] def combineCoeffs : List Nat → List LinIneq → List Int
  | [], _ => []
  | _, [] => []
  | lam :: lams, iq :: iqs =>
    zipAddInt (iq.coeffs.map (fun c => (lam : Int) * c)) (combineCoeffs lams iqs)

@[expose] def combineRhs : List Nat → List LinIneq → Int
  | [], _ => 0
  | _, [] => 0
  | lam :: lams, iq :: iqs => (lam : Int) * iq.rhs + combineRhs lams iqs

/-- Total Farkas linear-infeasibility certificate checker. -/
@[expose] def checkFarkas (_ : ExecModel) (budget : Nat) (claim : FarkasClaim) (cert : FarkasCert) :
    JudgeVerdict FarkasErr :=
  if cert.claimId != claim.claimId then
    .refused .claimIdMismatch
  else if cert.multipliers.length != claim.ineqs.length then
    .refused .lengthMismatch
  else if !(decide (cert.multipliers.length ≤ budget)) then
    .refused .budgetExceeded
  else
    let combC := combineCoeffs cert.multipliers claim.ineqs
    let combR := combineRhs cert.multipliers claim.ineqs
    if !(combC.all (· == 0)) then
      .refused .nonzeroCombination
    else if !(decide (combR > 0)) then
      .refused .nonPositiveRhs
    else
      .ok

private theorem evalLinExpr_zipAddInt (x : Nat → Int) :
    (xs ys : List Int) → (base : Nat) →
    evalLinExpr x base (zipAddInt xs ys) = evalLinExpr x base xs + evalLinExpr x base ys
  | [], ys, base => by simp [zipAddInt, evalLinExpr]
  | c :: cs, [], base => by simp [zipAddInt, evalLinExpr]
  | c₁ :: cs₁, c₂ :: cs₂, base => by
    simp only [zipAddInt, evalLinExpr, evalLinExpr_zipAddInt x cs₁ cs₂ (base + 1), Int.add_mul]
    omega

private theorem evalLinExpr_scale (x : Nat → Int) (k : Int) :
    (cs : List Int) → (base : Nat) →
    evalLinExpr x base (cs.map (fun c => k * c)) = k * evalLinExpr x base cs
  | [], _ => by simp [evalLinExpr]
  | c :: cs, base => by
    simp only [List.map, evalLinExpr, evalLinExpr_scale x k cs (base + 1),
      Int.mul_add, Int.mul_assoc]

private theorem evalLinExpr_all_zero (x : Nat → Int) :
    (cs : List Int) → (base : Nat) →
    cs.all (· == 0) = true → evalLinExpr x base cs = 0
  | [], _, _ => rfl
  | c :: cs, base, hAll => by
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at hAll
    rw [hAll.1]
    simp only [evalLinExpr, Int.zero_mul, Int.zero_add]
    exact evalLinExpr_all_zero x cs (base + 1) hAll.2

private theorem combine_ge (x : Nat → Int) :
    (lams : List Nat) → (iqs : List LinIneq) →
    satisfiesAll x iqs →
    evalLinExpr x 0 (combineCoeffs lams iqs) ≥ combineRhs lams iqs
  | [], _, _ => by simp [combineCoeffs, combineRhs, evalLinExpr]
  | _ :: _, [], _ => by simp [combineCoeffs, combineRhs, evalLinExpr]
  | lam :: lams, iq :: iqs, hSat => by
    simp only [combineCoeffs, combineRhs, evalLinExpr_zipAddInt, evalLinExpr_scale]
    have hHead : evalLinExpr x 0 iq.coeffs ≥ iq.rhs := hSat iq (.head _)
    have hTail : evalLinExpr x 0 (combineCoeffs lams iqs) ≥ combineRhs lams iqs :=
      combine_ge x lams iqs (fun q hq => hSat q (.tail _ hq))
    have hNonNeg : (0 : Int) ≤ (lam : Int) := Int.natCast_nonneg lam
    have hMul : (lam : Int) * iq.rhs ≤ (lam : Int) * evalLinExpr x 0 iq.coeffs :=
      Int.mul_le_mul_of_nonneg_left hHead hNonNeg
    omega

/-- **Farkas Infeasibility Soundness (`checkFarkas_sound`):**
If `checkFarkas` accepts `(claim, cert)`, no integer assignment `x : Nat → Int` can satisfy all
inequalities in `claim.ineqs`. -/
theorem checkFarkas_sound (m : ExecModel) (b : Nat) (claim : FarkasClaim) (cert : FarkasCert)
    (hOk : checkFarkas m b claim cert = .ok) :
    ¬ ∃ x : Nat → Int, satisfiesAll x claim.ineqs := by
  unfold checkFarkas at hOk
  cases hId : (cert.claimId != claim.claimId) with
  | true => rw [hId] at hOk; cases hOk
  | false =>
    rw [hId] at hOk
    simp only [Bool.false_eq_true, ↓reduceIte] at hOk
    cases hLen : (cert.multipliers.length != claim.ineqs.length) with
    | true => rw [hLen] at hOk; cases hOk
    | false =>
      rw [hLen] at hOk
      simp only [Bool.false_eq_true, ↓reduceIte] at hOk
      cases hBud : decide (cert.multipliers.length ≤ b) with
      | false => rw [hBud] at hOk; cases hOk
      | true =>
        rw [hBud] at hOk
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hOk
        cases hZero : (combineCoeffs cert.multipliers claim.ineqs).all (· == 0) with
        | false => rw [hZero] at hOk; cases hOk
        | true =>
          rw [hZero] at hOk
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hOk
          cases hPos : decide (combineRhs cert.multipliers claim.ineqs > 0) with
          | false => rw [hPos] at hOk; cases hOk
          | true =>
            intro ⟨x, hSat⟩
            have hGe := combine_ge x cert.multipliers claim.ineqs hSat
            have hEq0 := evalLinExpr_all_zero x (combineCoeffs cert.multipliers claim.ineqs) 0 hZero
            have hGt0 : combineRhs cert.multipliers claim.ineqs > 0 := of_decide_eq_true hPos
            omega

@[expose] def sampleFarkasClaim : FarkasClaim :=
  { claimId := 1
    ineqs   := [{ coeffs := [1], rhs := 1 }, { coeffs := [-1], rhs := 0 }] }

@[expose] def sampleFarkasCert : FarkasCert :=
  { claimId := 1, multipliers := [1, 1] }

/-- **Registered Reflective `JudgeSpec` (ii): `farkasJudgeSpec` (`R_farkas`).** -/
@[expose] def farkasJudgeSpec : JudgeSpec FarkasClaim FarkasCert FarkasErr where
  check := checkFarkas
  Meaning := fun claim => ¬ ∃ x : Nat → Int, satisfiesAll x claim.ineqs
  sound := checkFarkas_sound
  mono_budget := by
    intro m b₁ b₂ claim cert hLe hOk
    unfold checkFarkas at hOk ⊢
    cases hId : (cert.claimId != claim.claimId) with
    | true => rw [hId] at hOk; cases hOk
    | false =>
      rw [hId] at hOk
      simp only [Bool.false_eq_true, ↓reduceIte] at hOk ⊢
      cases hLen : (cert.multipliers.length != claim.ineqs.length) with
      | true => rw [hLen] at hOk; cases hOk
      | false =>
        rw [hLen] at hOk
        simp only [Bool.false_eq_true, ↓reduceIte] at hOk ⊢
        cases hB1 : decide (cert.multipliers.length ≤ b₁) with
        | false => rw [hB1] at hOk; cases hOk
        | true =>
          have hB2 : cert.multipliers.length ≤ b₂ := Nat.le_trans (of_decide_eq_true hB1) hLe
          rw [hB1] at hOk
          simp only [hB2, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hOk ⊢
          exact hOk
  mono_trust := by
    intro _ _ _ _ _ _ hOk
    exact hOk
  bindsClaim := by
    refine ⟨sampleFarkasClaim, { claimId := 2, ineqs := sampleFarkasClaim.ineqs }, sampleFarkasCert,
      by decide, ⟨.kernelOnly, 2, rfl⟩, ?_⟩
    intro m b hOk
    change JudgeVerdict.refused FarkasErr.claimIdMismatch = JudgeVerdict.ok at hOk
    cases hOk
  inhabited_good := ⟨.kernelOnly, 2, sampleFarkasClaim, sampleFarkasCert, rfl⟩
  planted_bad :=
    ⟨.kernelOnly, 2, { claimId := 1, ineqs := [{ coeffs := [1], rhs := 1 }] },
     { claimId := 1, multipliers := [1] }, .nonzeroCombination, rfl⟩

/-! ## 4. Reflective `CertCut` Judge (iii): `grobnerIdealJudgeSpec` (`R_grobner`) -/

/-- Multivariate monomial represented as a sorted list of variable indices (`[0, 0, 1]` = $x_0^2 x_1$). -/
abbrev Monom := List Nat

/-- Sparse multivariate polynomial over `Int` as a list of `(coeff, monom)` terms. -/
abbrev Poly := List (Int × Monom)

@[expose] def evalMonom (env : Nat → Int) : Monom → Int
  | [] => 1
  | v :: vs => env v * evalMonom env vs

@[expose] def insertSortedNat (x : Nat) : Monom → Monom
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insertSortedNat x ys

@[expose] def mergeSortedNat : Monom → Monom → Monom
  | [], ys => ys
  | x :: xs, ys => insertSortedNat x (mergeSortedNat xs ys)

private theorem evalMonom_insertSortedNat (env : Nat → Int) (x : Nat) :
    (m : Monom) → evalMonom env (insertSortedNat x m) = env x * evalMonom env m
  | [] => rfl
  | y :: ys => by
    unfold insertSortedNat
    by_cases h : x ≤ y
    · simp [h, evalMonom]
    · simp only [h, ↓reduceIte, evalMonom, evalMonom_insertSortedNat env x ys]
      rw [← Int.mul_assoc, Int.mul_comm (env y) (env x), Int.mul_assoc]

private theorem evalMonom_mergeSortedNat (env : Nat → Int) :
    (m₁ m₂ : Monom) → evalMonom env (mergeSortedNat m₁ m₂) = evalMonom env m₁ * evalMonom env m₂
  | [], m₂ => by simp [mergeSortedNat, evalMonom]
  | x :: xs, m₂ => by
    simp only [mergeSortedNat, evalMonom_insertSortedNat, evalMonom_mergeSortedNat env xs m₂,
      evalMonom, Int.mul_assoc]

@[expose] def sortMonom : Monom → Monom
  | [] => []
  | x :: xs => insertSortedNat x (sortMonom xs)

private theorem evalMonom_sortMonom (env : Nat → Int) :
    (m : Monom) → evalMonom env (sortMonom m) = evalMonom env m
  | [] => rfl
  | x :: xs => by
    simp only [sortMonom, evalMonom_insertSortedNat, evalMonom_sortMonom env xs, evalMonom]

@[expose] def monomLexLt : Monom → Monom → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | x :: xs, y :: ys => if x == y then monomLexLt xs ys else decide (x < y)

/-- Graded lexicographic strict order on sorted monomials. -/
@[expose] def monomLt (m₁ m₂ : Monom) : Bool :=
  if m₁.length == m₂.length then monomLexLt m₁ m₂ else decide (m₁.length < m₂.length)

@[expose] def polyEval (env : Nat → Int) : Poly → Int
  | [] => 0
  | (c, m) :: rest => c * evalMonom env m + polyEval env rest

private theorem polyEval_append (env : Nat → Int) :
    (p q : Poly) → polyEval env (p ++ q) = polyEval env p + polyEval env q
  | [], q => by simp [polyEval]
  | (c, m) :: rest, q => by
    simp only [List.cons_append, polyEval, polyEval_append env rest q, Int.add_assoc]

/-- Insert `(c, m)` into a `monomLt`-canonical polynomial, combining like monomials and cancelling zeros. -/
@[expose] def insertTerm (c : Int) (m : Monom) : Poly → Poly
  | [] => if c == 0 then [] else [(c, m)]
  | (c', m') :: rest =>
    if c == 0 then
      (c', m') :: rest
    else if m == m' then
      let s := c + c'
      if s == 0 then rest else (s, m') :: rest
    else if monomLt m m' then
      (c, m) :: (c', m') :: rest
    else
      (c', m') :: insertTerm c m rest

private theorem polyEval_insertTerm (env : Nat → Int) (c : Int) (m : Monom) :
    (p : Poly) → polyEval env (insertTerm c m p) = c * evalMonom env m + polyEval env p
  | [] => by
    unfold insertTerm
    cases h0 : (c == 0) with
    | true =>
      have hc : c = 0 := beq_iff_eq.mp h0
      subst hc; simp [polyEval]
    | false => simp [polyEval]
  | (c', m') :: rest => by
    unfold insertTerm
    cases h0 : (c == 0) with
    | true =>
      have hc : c = 0 := beq_iff_eq.mp h0
      subst hc; simp [polyEval]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases hEq : (m == m') with
      | true =>
        have hm : m = m' := beq_iff_eq.mp hEq
        subst hm
        simp only [↓reduceIte]
        cases hSum : (c + c' == 0) with
        | true =>
          have hs : c + c' = 0 := beq_iff_eq.mp hSum
          simp only [↓reduceIte, polyEval]
          have hDist : c * evalMonom env m + c' * evalMonom env m = (c + c') * evalMonom env m :=
            (Int.add_mul c c' (evalMonom env m)).symm
          rw [← Int.add_assoc, hDist, hs, Int.zero_mul, Int.zero_add]
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, polyEval, Int.add_mul, Int.add_assoc]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        cases hLt : monomLt m m' with
        | true =>
          simp only [↓reduceIte, polyEval]
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, polyEval, polyEval_insertTerm env c m rest]
          omega

/-- Exact canonical sparse polynomial normalizer (sorts every monomial, combines like terms, cancels zeros). -/
@[expose] def polyNorm : Poly → Poly
  | [] => []
  | (c, m) :: rest => insertTerm c (sortMonom m) (polyNorm rest)

theorem polyEval_polyNorm (env : Nat → Int) :
    (p : Poly) → polyEval env (polyNorm p) = polyEval env p
  | [] => rfl
  | (c, m) :: rest => by
    simp only [polyNorm, polyEval_insertTerm, evalMonom_sortMonom, polyEval_polyNorm env rest, polyEval]

@[expose] def polyNeg (p : Poly) : Poly :=
  p.map fun (c, m) => (-c, m)

private theorem polyEval_polyNeg (env : Nat → Int) :
    (p : Poly) → polyEval env (polyNeg p) = -polyEval env p
  | [] => rfl
  | (c, m) :: rest => by
    change polyEval env ((-c, m) :: polyNeg rest) = -(c * evalMonom env m + polyEval env rest)
    simp only [polyEval, polyEval_polyNeg env rest, Int.neg_mul, Int.neg_add]

@[expose] def polySub (p q : Poly) : Poly :=
  p ++ polyNeg q

@[expose] def polyMulTerm (c : Int) (m : Monom) (q : Poly) : Poly :=
  q.map fun (c', m') => (c * c', mergeSortedNat m m')

private theorem polyEval_polyMulTerm (env : Nat → Int) (c : Int) (m : Monom) :
    (q : Poly) → polyEval env (polyMulTerm c m q) = c * evalMonom env m * polyEval env q
  | [] => by simp [polyMulTerm, polyEval]
  | (c', m') :: rest => by
    change polyEval env ((c * c', mergeSortedNat m m') :: polyMulTerm c m rest) =
      c * evalMonom env m * (c' * evalMonom env m' + polyEval env rest)
    simp only [polyEval, evalMonom_mergeSortedNat, polyEval_polyMulTerm env c m rest, Int.mul_add]
    have hTerm : c * c' * (evalMonom env m * evalMonom env m') =
        c * evalMonom env m * (c' * evalMonom env m') := by
      rw [Int.mul_assoc c c', ← Int.mul_assoc c' (evalMonom env m),
          Int.mul_comm c' (evalMonom env m), Int.mul_assoc (evalMonom env m),
          ← Int.mul_assoc c (evalMonom env m)]
    rw [hTerm]

@[expose] def polyMul : Poly → Poly → Poly
  | [], _ => []
  | (c, m) :: rest, q => polyMulTerm c m q ++ polyMul rest q

theorem polyEval_polyMul (env : Nat → Int) :
    (p q : Poly) → polyEval env (polyMul p q) = polyEval env p * polyEval env q
  | [], q => by simp [polyMul, polyEval]
  | (c, m) :: rest, q => by
    simp only [polyMul, polyEval_append, polyEval_polyMulTerm, polyEval_polyMul env rest q,
      polyEval, Int.add_mul]

@[expose] def polyLinComb : List Poly → List Poly → Poly
  | [], _ => []
  | _, [] => []
  | q :: qs, g :: gs => polyMul q g ++ polyLinComb qs gs

private theorem polyEval_polyLinComb_zero (env : Nat → Int) :
    (qs gs : List Poly) →
    (∀ g, g ∈ gs → polyEval env g = 0) →
    polyEval env (polyLinComb qs gs) = 0
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | q :: qs, g :: gs, hZeros => by
    simp only [polyLinComb, polyEval_append, polyEval_polyMul,
      hZeros g (.head _), Int.mul_zero, Int.zero_add]
    exact polyEval_polyLinComb_zero env qs gs (fun x hx => hZeros x (.tail _ hx))

structure GrobnerClaim where
  claimId : Nat
  gens    : List Poly
  target  : Poly
  deriving DecidableEq, Repr

structure GrobnerCert where
  claimId   : Nat
  cofactors : List Poly
  deriving DecidableEq, Repr

inductive GrobnerErr where
  | claimIdMismatch
  | lengthMismatch
  | budgetExceeded
  | nonzeroRemainder
  deriving DecidableEq, Repr

/-- Total multivariate polynomial ideal-membership cofactor checker. -/
@[expose] def checkGrobner (_ : ExecModel) (budget : Nat) (claim : GrobnerClaim) (cert : GrobnerCert) :
    JudgeVerdict GrobnerErr :=
  if cert.claimId != claim.claimId then
    .refused .claimIdMismatch
  else if cert.cofactors.length != claim.gens.length then
    .refused .lengthMismatch
  else if !(decide (cert.cofactors.length ≤ budget)) then
    .refused .budgetExceeded
  else
    let rem := polyNorm (polySub claim.target (polyLinComb cert.cofactors claim.gens))
    if rem == [] then .ok else .refused .nonzeroRemainder

/-- **Gröbner Ideal-Membership Soundness (`checkGrobner_sound`):**
If `checkGrobner` accepts `(claim, cert)`, then `claim.target` vanishes at every common zero of
the ideal generators `claim.gens`. -/
theorem checkGrobner_sound (m : ExecModel) (b : Nat) (claim : GrobnerClaim) (cert : GrobnerCert)
    (hOk : checkGrobner m b claim cert = .ok) :
    ∀ env : Nat → Int, (∀ g, g ∈ claim.gens → polyEval env g = 0) → polyEval env claim.target = 0 := by
  unfold checkGrobner at hOk
  cases hId : (cert.claimId != claim.claimId) with
  | true => rw [hId] at hOk; cases hOk
  | false =>
    rw [hId] at hOk
    simp only [Bool.false_eq_true, ↓reduceIte] at hOk
    cases hLen : (cert.cofactors.length != claim.gens.length) with
    | true => rw [hLen] at hOk; cases hOk
    | false =>
      rw [hLen] at hOk
      simp only [Bool.false_eq_true, ↓reduceIte] at hOk
      cases hBud : decide (cert.cofactors.length ≤ b) with
      | false => rw [hBud] at hOk; cases hOk
      | true =>
        rw [hBud] at hOk
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hOk
        cases hRem : (polyNorm (polySub claim.target (polyLinComb cert.cofactors claim.gens)) == []) with
        | false => rw [hRem] at hOk; cases hOk
        | true =>
          intro env hGens
          have hNormNil : polyNorm (polySub claim.target (polyLinComb cert.cofactors claim.gens)) = [] :=
            beq_iff_eq.mp hRem
          have hEvalZero : polyEval env (polySub claim.target (polyLinComb cert.cofactors claim.gens)) = 0 := by
            rw [← polyEval_polyNorm env, hNormNil]; rfl
          simp only [polySub, polyEval_append, polyEval_polyNeg,
            polyEval_polyLinComb_zero env cert.cofactors claim.gens hGens,
            Int.neg_zero, Int.add_zero] at hEvalZero
          exact hEvalZero

/-- Multivariate ideal witness: $x_0^2 - 1 = (x_0 + x_1)(x_0 - x_1) + (x_1 + 1)(x_1 - 1) \in \langle x_0 - x_1, x_1 - 1 \rangle$. -/
@[expose] def sampleGrobnerClaim : GrobnerClaim :=
  { claimId := 1
    gens    := [[(1, [0]), (-1, [1])], [(1, [1]), (-1, [])]]
    target  := [(1, [0, 0]), (-1, [])] }

@[expose] def sampleGrobnerCert : GrobnerCert :=
  { claimId   := 1
    cofactors := [[(1, [0]), (1, [1])], [(1, [1]), (1, [])]] }

/-- **Registered Reflective `JudgeSpec` (iii): `grobnerIdealJudgeSpec` (`R_grobner`).** -/
@[expose] def grobnerIdealJudgeSpec : JudgeSpec GrobnerClaim GrobnerCert GrobnerErr where
  check := checkGrobner
  Meaning := fun claim =>
    ∀ env : Nat → Int, (∀ g, g ∈ claim.gens → polyEval env g = 0) → polyEval env claim.target = 0
  sound := checkGrobner_sound
  mono_budget := by
    intro m b₁ b₂ claim cert hLe hOk
    unfold checkGrobner at hOk ⊢
    cases hId : (cert.claimId != claim.claimId) with
    | true => rw [hId] at hOk; cases hOk
    | false =>
      rw [hId] at hOk
      simp only [Bool.false_eq_true, ↓reduceIte] at hOk ⊢
      cases hLen : (cert.cofactors.length != claim.gens.length) with
      | true => rw [hLen] at hOk; cases hOk
      | false =>
        rw [hLen] at hOk
        simp only [Bool.false_eq_true, ↓reduceIte] at hOk ⊢
        cases hB1 : decide (cert.cofactors.length ≤ b₁) with
        | false => rw [hB1] at hOk; cases hOk
        | true =>
          have hB2 : cert.cofactors.length ≤ b₂ := Nat.le_trans (of_decide_eq_true hB1) hLe
          rw [hB1] at hOk
          simp only [hB2, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hOk ⊢
          exact hOk
  mono_trust := by
    intro _ _ _ _ _ _ hOk
    exact hOk
  bindsClaim := by
    refine ⟨sampleGrobnerClaim,
      { claimId := 2, gens := sampleGrobnerClaim.gens, target := sampleGrobnerClaim.target },
      sampleGrobnerCert, by decide, ⟨.kernelOnly, 2, rfl⟩, ?_⟩
    intro m b hOk
    change JudgeVerdict.refused GrobnerErr.claimIdMismatch = JudgeVerdict.ok at hOk
    cases hOk
  inhabited_good := ⟨.kernelOnly, 2, sampleGrobnerClaim, sampleGrobnerCert, rfl⟩
  planted_bad :=
    ⟨.kernelOnly, 2,
     { claimId := 1, gens := sampleGrobnerClaim.gens, target := [(1, [0, 0]), (1, [])] },
     sampleGrobnerCert, .nonzeroRemainder, rfl⟩

/-! ## 5. Reflective `CertCut` Judge (iv): `ccEqSatJudgeSpec` (`R_cc`) -/

/-- First-order algebraic model for `Aurora.Core.Judge.GroundTerm`. -/
structure GroundModel where
  carrier : Type
  interp  : Nat → List carrier → carrier

mutual
  @[expose] def GroundModel.eval (M : GroundModel) : GroundTerm → M.carrier
    | .sym tag args => M.interp tag (M.evalList args)

  @[expose] def GroundModel.evalList (M : GroundModel) : List GroundTerm → List M.carrier
    | [] => []
    | t :: ts => M.eval t :: M.evalList ts
end

/-- Semantic satisfaction of a list of ground equational hypotheses in model `M`. -/
@[expose] def GroundModel.SatHyps (M : GroundModel) (eqs : List (GroundTerm × GroundTerm)) : Prop :=
  ∀ p, p ∈ eqs → M.eval p.1 = M.eval p.2

/-- Concrete model over `Nat` interpreting `sym tag args` as `tag + sum(args)`. -/
@[expose] def sampleNatGroundModel : GroundModel where
  carrier := Nat
  interp  := fun tag args => args.foldl (· + ·) tag

/-- Closed non-empty witness for `GroundModel.SatHyps`. -/
theorem groundModel_satHyps_witness :
    sampleNatGroundModel.SatHyps
      [(GroundTerm.sym 1 [GroundTerm.sym 2 []], GroundTerm.sym 2 [GroundTerm.sym 1 []])] := by
  intro p hMem
  cases List.mem_singleton.mp hMem
  rfl

structure CcClaim where
  claimId : Nat
  hyps    : List (GroundTerm × GroundTerm)
  lhs     : GroundTerm
  rhs     : GroundTerm
  deriving DecidableEq, Repr

/-- Proof-DAG node for congruence-closure / E-graph equality saturation (`R_cc`). -/
inductive CcStep where
  | hyp     (hypIdx : Nat)
  | refl    (t : GroundTerm)
  | symm    (subIdx : Nat)
  | trans   (leftIdx rightIdx : Nat)
  | congSym (tag : Nat) (argStepIdxs : List Nat)
  deriving DecidableEq, Repr

structure CcCert where
  claimId : Nat
  dag     : List CcStep
  rootIdx : Nat
  deriving DecidableEq, Repr

inductive CcErr where
  | claimIdMismatch
  | dagCheckFailed
  | conclusionMismatch
  deriving DecidableEq, Repr

@[expose] def checkCcArgs (checkOne : Nat → Option (GroundTerm × GroundTerm)) :
    List Nat → Option (List GroundTerm × List GroundTerm)
  | [] => some ([], [])
  | idx :: rest =>
    match checkOne idx, checkCcArgs checkOne rest with
    | some (a, b), some (as, bs) => some (a :: as, b :: bs)
    | _, _ => none

/-- Search-free congruence-closure proof DAG checker (structurally recursive on `fuel : Nat`). -/
@[expose] def checkCcDag (hyps : List (GroundTerm × GroundTerm)) (dag : List CcStep) :
    Nat → Nat → Option (GroundTerm × GroundTerm)
  | 0, _ => none
  | fuel + 1, idx =>
    match nthStep? dag idx with
    | none => none
    | some step =>
      match step with
      | .hyp hIdx => nthStep? hyps hIdx
      | .refl t => some (t, t)
      | .symm subIdx =>
        match checkCcDag hyps dag fuel subIdx with
        | some (a, b) => some (b, a)
        | none => none
      | .trans lIdx rIdx =>
        match checkCcDag hyps dag fuel lIdx, checkCcDag hyps dag fuel rIdx with
        | some (a, b₁), some (b₂, c) =>
          if groundTermEq b₁ b₂ then some (a, c) else none
        | _, _ => none
      | .congSym tag argIdxs =>
        match checkCcArgs (checkCcDag hyps dag fuel) argIdxs with
        | some (as, bs) => some (.sym tag as, .sym tag bs)
        | none => none

private theorem checkCcArgs_sound (M : GroundModel)
    (checkOne : Nat → Option (GroundTerm × GroundTerm))
    (ih : ∀ idx a b, checkOne idx = some (a, b) → M.eval a = M.eval b) :
    (idxs : List Nat) → {as bs : List GroundTerm} →
    checkCcArgs checkOne idxs = some (as, bs) →
    M.evalList as = M.evalList bs
  | [], _, _, h => by
    injection h with hp; injection hp with h1 h2; subst h1; subst h2; rfl
  | idx :: rest, _, _, h => by
    unfold checkCcArgs at h
    cases hH : checkOne idx with
    | none => rw [hH] at h; cases h
    | some pH =>
      rcases pH with ⟨a, b⟩
      rw [hH] at h
      cases hT : checkCcArgs checkOne rest with
      | none => rw [hT] at h; cases h
      | some pT =>
        rcases pT with ⟨as, bs⟩
        rw [hT] at h
        injection h with hp; injection hp with h1 h2; subst h1; subst h2
        simp only [GroundModel.evalList, ih idx a b hH, checkCcArgs_sound M checkOne ih rest hT]

/-- **Congruence-Closure DAG Soundness (`checkCcDag_sound`):**
Every equation derived by `checkCcDag` holds in every first-order `GroundModel` satisfying `hyps`. -/
theorem checkCcDag_sound (M : GroundModel) (hyps : List (GroundTerm × GroundTerm))
    (hHyps : M.SatHyps hyps) (dag : List CcStep) :
    (budget idx : Nat) → {a b : GroundTerm} →
    checkCcDag hyps dag budget idx = some (a, b) →
    M.eval a = M.eval b
  | 0, _, _, _, h => by cases h
  | fuel + 1, idx, a, b, h => by
    unfold checkCcDag at h
    cases hStep : nthStep? dag idx with
    | none => rw [hStep] at h; cases h
    | some step =>
      rw [hStep] at h
      cases step with
      | hyp hIdx =>
        dsimp only at h
        exact hHyps (a, b) (mem_of_nthStep hyps hIdx h)
      | refl t =>
        injection h with hp; injection hp with h1 h2; subst h1; subst h2; rfl
      | symm subIdx =>
        dsimp only at h
        cases hSub : checkCcDag hyps dag fuel subIdx with
        | none => rw [hSub] at h; cases h
        | some p =>
          rcases p with ⟨x, y⟩
          rw [hSub] at h
          injection h with hp; injection hp with h1 h2; subst h1; subst h2
          exact (checkCcDag_sound M hyps hHyps dag fuel subIdx hSub).symm
      | trans lIdx rIdx =>
        dsimp only at h
        cases hL : checkCcDag hyps dag fuel lIdx with
        | none => rw [hL] at h; cases h
        | some pL =>
          rcases pL with ⟨x, y₁⟩
          rw [hL] at h
          cases hR : checkCcDag hyps dag fuel rIdx with
          | none => rw [hR] at h; cases h
          | some pR =>
            rcases pR with ⟨y₂, z⟩
            rw [hR] at h
            dsimp only at h
            cases hEq : groundTermEq y₁ y₂ with
            | false => rw [hEq] at h; cases h
            | true =>
              rw [hEq] at h
              simp only [↓reduceIte] at h
              injection h with hp; injection hp with h1 h2; subst h1; subst h2
              have hy : y₁ = y₂ := eq_of_groundTermEq hEq
              subst hy
              exact (checkCcDag_sound M hyps hHyps dag fuel lIdx hL).trans
                    (checkCcDag_sound M hyps hHyps dag fuel rIdx hR)
      | congSym tag argIdxs =>
        dsimp only at h
        cases hA : checkCcArgs (checkCcDag hyps dag fuel) argIdxs with
        | none => rw [hA] at h; cases h
        | some pA =>
          rcases pA with ⟨as, bs⟩
          rw [hA] at h
          injection h with hp; injection hp with h1 h2; subst h1; subst h2
          simp only [GroundModel.eval]
          exact congrArg (M.interp tag)
            (checkCcArgs_sound M (checkCcDag hyps dag fuel)
              (fun i x y hi => checkCcDag_sound M hyps hHyps dag fuel i hi) argIdxs hA)

private theorem checkCcArgs_mono (f₁ f₂ : Nat → Option (GroundTerm × GroundTerm))
    (ih : ∀ idx p, f₁ idx = some p → f₂ idx = some p) :
    (idxs : List Nat) → {p : List GroundTerm × List GroundTerm} →
    checkCcArgs f₁ idxs = some p →
    checkCcArgs f₂ idxs = some p
  | [], _, h => h
  | idx :: rest, _, h => by
    unfold checkCcArgs at h ⊢
    cases hH : f₁ idx with
    | none => rw [hH] at h; cases h
    | some pH =>
      rw [hH] at h
      cases hT : checkCcArgs f₁ rest with
      | none => rw [hT] at h; cases h
      | some pT =>
        rw [hT] at h
        rw [ih idx pH hH, checkCcArgs_mono f₁ f₂ ih rest hT]
        exact h

theorem checkCcDag_mono_budget (hyps : List (GroundTerm × GroundTerm)) (dag : List CcStep) :
    (b₁ b₂ : Nat) → b₁ ≤ b₂ → (idx : Nat) → {p : GroundTerm × GroundTerm} →
    checkCcDag hyps dag b₁ idx = some p →
    checkCcDag hyps dag b₂ idx = some p
  | 0, _, _, _, _, h => by cases h
  | _ + 1, 0, hLe, _, _, _ => absurd hLe (Nat.not_succ_le_zero _)
  | f₁ + 1, f₂ + 1, hLe, idx, _, h => by
    have hSub : f₁ ≤ f₂ := Nat.le_of_succ_le_succ hLe
    unfold checkCcDag at h ⊢
    cases hStep : nthStep? dag idx with
    | none => rw [hStep] at h; cases h
    | some step =>
      rw [hStep] at h
      cases step with
      | hyp _ | refl _ => exact h
      | symm subIdx =>
        dsimp only at h ⊢
        cases hS : checkCcDag hyps dag f₁ subIdx with
        | none => rw [hS] at h; cases h
        | some q =>
          rw [hS] at h
          rw [checkCcDag_mono_budget hyps dag f₁ f₂ hSub subIdx hS]
          exact h
      | trans lIdx rIdx =>
        dsimp only at h ⊢
        cases hL : checkCcDag hyps dag f₁ lIdx with
        | none => rw [hL] at h; cases h
        | some qL =>
          rw [hL] at h
          cases hR : checkCcDag hyps dag f₁ rIdx with
          | none => rw [hR] at h; cases h
          | some qR =>
            rw [hR] at h
            rw [checkCcDag_mono_budget hyps dag f₁ f₂ hSub lIdx hL,
                checkCcDag_mono_budget hyps dag f₁ f₂ hSub rIdx hR]
            exact h
      | congSym tag argIdxs =>
        dsimp only at h ⊢
        cases hA : checkCcArgs (checkCcDag hyps dag f₁) argIdxs with
        | none => rw [hA] at h; cases h
        | some qA =>
          rw [hA] at h
          rw [checkCcArgs_mono (checkCcDag hyps dag f₁) (checkCcDag hyps dag f₂)
                (fun i q hi => checkCcDag_mono_budget hyps dag f₁ f₂ hSub i hi) argIdxs hA]
          exact h

@[expose] def checkCc (_ : ExecModel) (budget : Nat) (claim : CcClaim) (cert : CcCert) :
    JudgeVerdict CcErr :=
  if cert.claimId != claim.claimId then
    .refused .claimIdMismatch
  else
    match checkCcDag claim.hyps cert.dag budget cert.rootIdx with
    | none => .refused .dagCheckFailed
    | some (a, b) =>
      if groundTermEq a claim.lhs && groundTermEq b claim.rhs then .ok
      else .refused .conclusionMismatch

@[expose] def sampleCcClaim : CcClaim :=
  let a := GroundTerm.sym 1 []
  let b := GroundTerm.sym 2 []
  { claimId := 1, hyps := [(a, b)], lhs := .sym 10 [b], rhs := .sym 10 [a] }

@[expose] def sampleCcCert : CcCert :=
  { claimId := 1
    dag     := [.hyp 0, .symm 0, .congSym 10 [1]]
    rootIdx := 2 }

/-- **Registered Reflective `JudgeSpec` (iv): `ccEqSatJudgeSpec` (`R_cc`).** -/
@[expose] def ccEqSatJudgeSpec : JudgeSpec CcClaim CcCert CcErr where
  check := checkCc
  Meaning := fun claim => ∀ M : GroundModel, M.SatHyps claim.hyps → M.eval claim.lhs = M.eval claim.rhs
  sound := by
    intro _ b claim cert hOk M hSat
    unfold checkCc at hOk
    cases hId : (cert.claimId != claim.claimId) with
    | true => rw [hId] at hOk; cases hOk
    | false =>
      rw [hId] at hOk
      simp only [Bool.false_eq_true, ↓reduceIte] at hOk
      cases hChk : checkCcDag claim.hyps cert.dag b cert.rootIdx with
      | none => rw [hChk] at hOk; cases hOk
      | some p =>
        rcases p with ⟨a, c⟩
        rw [hChk] at hOk
        dsimp only at hOk
        cases hEq : (groundTermEq a claim.lhs && groundTermEq c claim.rhs) with
        | false => rw [hEq] at hOk; cases hOk
        | true =>
          simp only [Bool.and_eq_true] at hEq
          rw [← eq_of_groundTermEq hEq.1, ← eq_of_groundTermEq hEq.2]
          exact checkCcDag_sound M claim.hyps hSat cert.dag b cert.rootIdx hChk
  mono_budget := by
    intro _ b₁ b₂ claim cert hLe hOk
    unfold checkCc at hOk ⊢
    cases hId : (cert.claimId != claim.claimId) with
    | true => rw [hId] at hOk; cases hOk
    | false =>
      rw [hId] at hOk
      simp only [Bool.false_eq_true, ↓reduceIte] at hOk ⊢
      cases hChk : checkCcDag claim.hyps cert.dag b₁ cert.rootIdx with
      | none => rw [hChk] at hOk; cases hOk
      | some p =>
        rw [hChk] at hOk
        rw [checkCcDag_mono_budget claim.hyps cert.dag b₁ b₂ hLe cert.rootIdx hChk]
        exact hOk
  mono_trust := by
    intro _ _ _ _ _ _ hOk
    exact hOk
  bindsClaim := by
    refine ⟨sampleCcClaim,
      { claimId := 2, hyps := sampleCcClaim.hyps, lhs := sampleCcClaim.lhs, rhs := sampleCcClaim.rhs },
      sampleCcCert, by decide, ⟨.kernelOnly, 3, rfl⟩, ?_⟩
    intro m b hOk
    change JudgeVerdict.refused CcErr.claimIdMismatch = JudgeVerdict.ok at hOk
    cases hOk
  inhabited_good := ⟨.kernelOnly, 3, sampleCcClaim, sampleCcCert, rfl⟩
  planted_bad :=
    ⟨.kernelOnly, 3,
     { claimId := 1, hyps := [], lhs := .sym 1 [], rhs := .sym 2 [] },
     { claimId := 1, dag := [], rootIdx := 0 }, .dagCheckFailed, rfl⟩

/-! ## 6. `< 150 KB` `aurorac-micro` Unboxed Arena Kernel & 12-Region `ZkAurora` Self-Verifier Book -/

/-- Strict `150 KiB` (`153,600` bytes = `19,200` 64-bit words) `SpaceBank` arena ceiling for `aurorac-micro`. -/
@[expose] def AURORAC_MICRO_MAX_BYTES : Nat := 153600

/-- Unified reflective `CertCut` payload dispatched by `aurorac-micro` and `ZkAurora` regions `r6..r9`. -/
inductive CertCutPayload where
  | lrat    (claim : LratClaim) (cert : LratCert)
  | farkas  (claim : FarkasClaim) (cert : FarkasCert)
  | grobner (claim : GrobnerClaim) (cert : GrobnerCert)
  | cc      (claim : CcClaim) (cert : CcCert)
  deriving Repr

/-- Exact semantic meaning of a dispatched `CertCutPayload`. -/
@[expose] def CertCutMeaning : CertCutPayload → Prop
  | .lrat claim _    => lratRupJudgeSpec.Meaning claim
  | .farkas claim _  => farkasJudgeSpec.Meaning claim
  | .grobner claim _ => grobnerIdealJudgeSpec.Meaning claim
  | .cc claim _      => ccEqSatJudgeSpec.Meaning claim

/-- Exposed Boolean test for `JudgeVerdict.ok` (avoids cross-module `DecidableEq` opacity). -/
@[expose] def isJudgeOk {Err : Type} : JudgeVerdict Err → Bool
  | .ok => true
  | .refused _ => false

private theorem eq_ok_of_isJudgeOk {Err : Type} :
    {v : JudgeVerdict Err} → isJudgeOk v = true → v = .ok
  | .ok, _ => rfl
  | .refused _, h => by cases h

/-- Dispatch a `CertCutPayload` to its registered `JudgeSpec` checker. -/
@[expose] def checkCertCutPayload (m : ExecModel) (budget : Nat) : CertCutPayload → Bool
  | .lrat claim cert    => isJudgeOk (checkLrat m budget claim cert)
  | .farkas claim cert  => isJudgeOk (checkFarkas m budget claim cert)
  | .grobner claim cert => isJudgeOk (checkGrobner m budget claim cert)
  | .cc claim cert      => isJudgeOk (checkCc m budget claim cert)

theorem checkCertCutPayload_sound (m : ExecModel) (budget : Nat) (payload : CertCutPayload)
    (hOk : checkCertCutPayload m budget payload = true) :
    CertCutMeaning payload := by
  cases payload with
  | lrat claim cert =>
    exact lratRupJudgeSpec.sound m budget claim cert (eq_ok_of_isJudgeOk hOk)
  | farkas claim cert =>
    exact farkasJudgeSpec.sound m budget claim cert (eq_ok_of_isJudgeOk hOk)
  | grobner claim cert =>
    exact grobnerIdealJudgeSpec.sound m budget claim cert (eq_ok_of_isJudgeOk hOk)
  | cc claim cert =>
    exact ccEqSatJudgeSpec.sound m budget claim cert (eq_ok_of_isJudgeOk hOk)

/-- Word-footprint estimate for a `CertCutPayload` inside the unboxed `aurorac-micro` arena. -/
@[expose] def certCutWords : CertCutPayload → Nat
  | .lrat claim cert    => claim.cnf.length * 4 + cert.steps.length * 4 + 8
  | .farkas claim cert  => claim.ineqs.length * 4 + cert.multipliers.length * 2 + 8
  | .grobner claim cert => claim.gens.length * 8 + cert.cofactors.length * 8 + 16
  | .cc claim cert      => claim.hyps.length * 4 + cert.dag.length * 4 + 8

/-- Self-contained verification bundle checked by `aurorac-micro`:
a `CamArena`-backed `ConvDag`, a schematic `DerivDag`, and a reflective `CertCutPayload`. -/
structure AuroracMicroTask where
  convArena     : CamArena
  convDag       : List ConvStep
  convRoot      : Nat
  convLhs       : ABT
  convRhs       : ABT
  derivDag      : List DerivStep
  derivRoot     : Nat
  expectedConcl : GroundTerm
  certCut       : CertCutPayload

/-- Total unboxed 64-bit arena words required for `task` (`2` words per `CamArena` node + DAG headers). -/
@[expose] def AuroracMicroTask.requiredArenaWords (task : AuroracMicroTask) : Nat :=
  task.convArena.size * 2 + task.convDag.length * 4 + task.derivDag.length * 4 +
    certCutWords task.certCut

/-- `SpaceBank`-watermarked zero-GC state of the `< 150 KB` `aurorac-micro` kernel. -/
structure AuroracMicroState where
  execModel      : ExecModel
  fuelBudget     : Nat
  lobBudget      : Nat
  maxArenaWords  : Nat
  peakArenaWords : Nat
  status         : Nat
  deriving DecidableEq, Repr

/-- Execute `aurorac-micro` zero-GC checker enforcing the `< 150 KiB` `SpaceBank` watermark and
verifying `checkConvDag`, `checkDerivDag`, and `CertCut` dispatch (`R_lrat_rup`/`R_farkas`/`R_grobner`/`R_cc`). -/
@[expose] def runAuroracMicro (E : Aurora.Core.Judge.GlobalEnv) (U : UnfoldSet) (rules : List RuleSchema)
    (st : AuroracMicroState) (task : AuroracMicroTask) : Option AuroracMicroState :=
  let usedWords := task.requiredArenaWords
  let newPeak := Nat.max st.peakArenaWords usedWords
  if !(decide (st.maxArenaWords * 8 ≤ AURORAC_MICRO_MAX_BYTES ∧ newPeak ≤ st.maxArenaWords)) then
    none
  else
    let convOk :=
      match checkConvDag task.convArena E U task.convDag st.fuelBudget task.convRoot with
      | some (l, r) => abtEq l task.convLhs && abtEq r task.convRhs
      | none => false
    let derivOk :=
      match checkDerivDag rules st.execModel task.derivDag st.fuelBudget st.lobBudget task.derivRoot with
      | some g => groundTermEq g task.expectedConcl
      | none => false
    let certOk := checkCertCutPayload st.execModel st.fuelBudget task.certCut
    if convOk && derivOk && certOk then
      some { st with peakArenaWords := newPeak, status := 0 }
    else
      none

/-- **`aurorac-micro` Soundness & `< 150 KiB` Footprint Theorem (`auroracMicro_sound_and_within_150kb`):**
Whenever `runAuroracMicro` accepts `task` under semantically sound rules `SoundRules Sem rules st.execModel`:
1. Exit status is `0`;
2. Peak arena footprint is strictly within `150 KiB` (`stOut.peakArenaWords * 8 ≤ 153600`);
3. `ConvRel E U task.convLhs task.convRhs` holds;
4. `Sem task.expectedConcl` holds;
5. `CertCutMeaning task.certCut` holds. -/
theorem auroracMicro_sound_and_within_150kb (Sem : GroundTerm → Prop)
    (E : Aurora.Core.Judge.GlobalEnv) (U : UnfoldSet) (rules : List RuleSchema)
    (st stOut : AuroracMicroState) (task : AuroracMicroTask)
    (hRules : SoundRules Sem rules st.execModel)
    (hRun : runAuroracMicro E U rules st task = some stOut) :
    stOut.status = 0 ∧
    stOut.peakArenaWords * 8 ≤ AURORAC_MICRO_MAX_BYTES ∧
    ConvRel E U task.convLhs task.convRhs ∧
    Sem task.expectedConcl ∧
    CertCutMeaning task.certCut := by
  unfold runAuroracMicro at hRun
  dsimp only at hRun
  cases hCap : decide (st.maxArenaWords * 8 ≤ AURORAC_MICRO_MAX_BYTES ∧
      Nat.max st.peakArenaWords task.requiredArenaWords ≤ st.maxArenaWords) with
  | false => simp only [hCap, Bool.not_false, ↓reduceIte] at hRun; cases hRun
  | true =>
    simp only [hCap, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hRun
    obtain ⟨hMaxBytes, hPeakLe⟩ := of_decide_eq_true hCap
    cases hConv : checkConvDag task.convArena E U task.convDag st.fuelBudget task.convRoot with
    | none => simp only [hConv, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hRun; cases hRun
    | some pConv =>
      rcases pConv with ⟨cL, cR⟩
      simp only [hConv] at hRun
      cases hConvEq : (abtEq cL task.convLhs && abtEq cR task.convRhs) with
      | false => simp only [hConvEq, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hRun; cases hRun
      | true =>
        simp only [hConvEq, Bool.true_and] at hRun
        cases hDeriv : checkDerivDag rules st.execModel task.derivDag st.fuelBudget st.lobBudget task.derivRoot with
        | none => simp only [hDeriv, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hRun; cases hRun
        | some gOut =>
          simp only [hDeriv] at hRun
          cases hDerivEq : groundTermEq gOut task.expectedConcl with
          | false => simp only [hDerivEq, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hRun; cases hRun
          | true =>
            simp only [hDerivEq, Bool.true_and] at hRun
            cases hCert : checkCertCutPayload st.execModel st.fuelBudget task.certCut with
            | false => simp only [hCert, Bool.false_eq_true, ↓reduceIte] at hRun; cases hRun
            | true =>
              simp only [hCert, ↓reduceIte] at hRun
              injection hRun with hOut
              subst hOut
              simp only [Bool.and_eq_true] at hConvEq
              have hConvRel : ConvRel E U task.convLhs task.convRhs := by
                rw [← eq_of_abtEq hConvEq.1, ← eq_of_abtEq hConvEq.2]
                exact checkConvDag_sound task.convArena E U task.convDag st.fuelBudget task.convRoot hConv
              have hSemConcl : Sem task.expectedConcl := by
                rw [← eq_of_groundTermEq hDerivEq]
                exact checkDerivDag_sound Sem rules st.execModel hRules task.derivDag
                  st.fuelBudget st.lobBudget task.derivRoot hDeriv
              have hCertMean : CertCutMeaning task.certCut :=
                checkCertCutPayload_sound st.execModel st.fuelBudget task.certCut hCert
              have hBytes : Nat.max st.peakArenaWords task.requiredArenaWords * 8 ≤ AURORAC_MICRO_MAX_BYTES := by
                have hMul : Nat.max st.peakArenaWords task.requiredArenaWords * 8 ≤ st.maxArenaWords * 8 :=
                  Nat.mul_le_mul_right 8 hPeakLe
                exact Nat.le_trans hMul hMaxBytes
              exact ⟨rfl, hBytes, hConvRel, hSemConcl, hCertMean⟩

/-- All 12 canonical regions of the `ZkAurora` self-verifier activation book. -/
inductive ZkAuroraRegionId where
  | r0Entry
  | r1ArenaHeader
  | r2CamSummary
  | r3SubstBypass
  | r4ConvDag
  | r5DerivDag
  | r6LratRup
  | r7Farkas
  | r8Grobner
  | r9CcEqSat
  | r10SpaceBank
  | r11LobBudget
  deriving DecidableEq, Repr, Inhabited

/-- Canonical enumeration of all 12 `ZkAurora` regions. -/
@[expose] def allZkAuroraRegions : List ZkAuroraRegionId :=
  [ .r0Entry, .r1ArenaHeader, .r2CamSummary, .r3SubstBypass,
    .r4ConvDag, .r5DerivDag, .r6LratRup, .r7Farkas,
    .r8Grobner, .r9CcEqSat, .r10SpaceBank, .r11LobBudget ]

/-- Directed inter-region call record with strict fuel descent and `LobCost` accounting. -/
structure PointerLink where
  caller     : ZkAuroraRegionId
  callee     : ZkAuroraRegionId
  callerFuel : Nat
  calleeFuel : Nat
  lobSpent   : Nat
  arenaWords : Nat
  exitStatus : Nat
  deriving DecidableEq, Repr

/-- One region activation record in a `ZkAurora` multi-region book trace. -/
structure ZkAuroraActivation where
  region         : ZkAuroraRegionId
  entryFuel      : Nat
  lobIn          : Nat
  lobOut         : Nat
  arenaPeakWords : Nat
  status         : Nat
  deriving DecidableEq, Repr

/-- Multi-region `ZkAurora` activation trace binding all 12 regions, inter-region `PointerLink`s,
`LobCost` budget cap, `< 150 KiB` `SpaceBank` cap, and the checked `AuroracMicroTask`. -/
structure ZkAuroraTrace where
  activations   : List ZkAuroraActivation
  links         : List PointerLink
  entryStatus   : Nat
  entryFuel     : Nat
  totalLobCap   : Nat
  maxArenaWords : Nat
  microTask     : AuroracMicroTask

@[expose] def sumLobSpent : List PointerLink → Nat
  | [] => 0
  | l :: ls => l.lobSpent + sumLobSpent ls

@[expose] def linkValid (maxArenaWords : Nat) (l : PointerLink) : Bool :=
  decide (l.calleeFuel < l.callerFuel) &&
    (l.exitStatus == 0) &&
    decide (l.arenaWords ≤ maxArenaWords)

@[expose] def activationValid (maxArenaWords : Nat) (a : ZkAuroraActivation) : Bool :=
  (a.status == 0) &&
    decide (a.lobOut ≤ a.lobIn) &&
    decide (a.arenaPeakWords ≤ maxArenaWords)

@[expose] def hasRegionActivation (acts : List ZkAuroraActivation) (r : ZkAuroraRegionId) : Bool :=
  acts.any (fun a => a.region == r && a.status == 0)

/-- Total 12-region `ZkAurora` activation-book verifier checking:
- `r0Entry` status `0` and all 12 canonical regions `r0Entry .. r11LobBudget` activated cleanly;
- strict fuel descent (`calleeFuel < callerFuel`) and clean exit on every `PointerLink`;
- `LobCost` budget conservation (`sumLobSpent links ≤ totalLobCap`);
- `SpaceBank` `< 150 KiB` ceiling (`maxArenaWords * 8 ≤ 153600`);
- semantic verification of the `ConvDag` + `DerivDag` + `CertCut` bundle via `runAuroracMicro`. -/
@[expose] def checkZkAuroraTrace (E : Aurora.Core.Judge.GlobalEnv) (U : UnfoldSet) (rules : List RuleSchema)
    (execModel : ExecModel) (trace : ZkAuroraTrace) : Bool :=
  let initMicro : AuroracMicroState :=
    { execModel      := execModel
      fuelBudget     := trace.entryFuel
      lobBudget      := trace.totalLobCap
      maxArenaWords  := trace.maxArenaWords
      peakArenaWords := 0
      status         := 1 }
  (trace.entryStatus == 0) &&
  (allZkAuroraRegions.all (hasRegionActivation trace.activations)) &&
  (trace.activations.all (activationValid trace.maxArenaWords)) &&
  (trace.links.all (linkValid trace.maxArenaWords)) &&
  decide (sumLobSpent trace.links ≤ trace.totalLobCap) &&
  decide (trace.maxArenaWords * 8 ≤ AURORAC_MICRO_MAX_BYTES) &&
  (runAuroracMicro E U rules initMicro trace.microTask).isSome

/-- **12-Region `ZkAurora` Self-Verifier Book Soundness (`zkAuroraBook_trace_sound`):**
Any accepted 12-region `ZkAuroraTrace` with valid inter-region `PointerLink`s and `r0Entry`
status `0` guarantees:
1. `trace.entryStatus = 0` and all 12 canonical regions are cleanly activated;
2. Every `PointerLink` is strictly fuel-descending (`l.calleeFuel < l.callerFuel`) with `exitStatus = 0`;
3. `LobCost` is conserved (`sumLobSpent trace.links ≤ trace.totalLobCap`);
4. Arena memory stays within `< 150 KiB` (`trace.maxArenaWords * 8 ≤ 153600`);
5. The checked `ConvDag`, `DerivDag`, and `CertCut` bundle is semantically valid! -/
theorem zkAuroraBook_trace_sound (Sem : GroundTerm → Prop)
    (E : Aurora.Core.Judge.GlobalEnv) (U : UnfoldSet) (rules : List RuleSchema)
    (execModel : ExecModel) (trace : ZkAuroraTrace)
    (hRules : SoundRules Sem rules execModel)
    (hAcc : checkZkAuroraTrace E U rules execModel trace = true) :
    trace.entryStatus = 0 ∧
    (∀ r : ZkAuroraRegionId, r ∈ allZkAuroraRegions → hasRegionActivation trace.activations r = true) ∧
    (∀ l : PointerLink, l ∈ trace.links → l.calleeFuel < l.callerFuel ∧ l.exitStatus = 0) ∧
    sumLobSpent trace.links ≤ trace.totalLobCap ∧
    trace.maxArenaWords * 8 ≤ AURORAC_MICRO_MAX_BYTES ∧
    ConvRel E U trace.microTask.convLhs trace.microTask.convRhs ∧
    Sem trace.microTask.expectedConcl ∧
    CertCutMeaning trace.microTask.certCut := by
  unfold checkZkAuroraTrace at hAcc
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hAcc
  obtain ⟨⟨⟨⟨⟨⟨hEntry, hAllReg⟩, _⟩, hLinks⟩, hLob⟩, hMem⟩, hMicroSome⟩ := hAcc
  let initMicro : AuroracMicroState :=
    { execModel      := execModel
      fuelBudget     := trace.entryFuel
      lobBudget      := trace.totalLobCap
      maxArenaWords  := trace.maxArenaWords
      peakArenaWords := 0
      status         := 1 }
  cases hMicro : runAuroracMicro E U rules initMicro trace.microTask with
  | none => rw [hMicro] at hMicroSome; cases hMicroSome
  | some stOut =>
    obtain ⟨_, _, hConv, hSem, hCert⟩ :=
      auroracMicro_sound_and_within_150kb Sem E U rules initMicro stOut trace.microTask hRules hMicro
    refine ⟨hEntry, List.all_eq_true.mp hAllReg, ?_, hLob, hMem, hConv, hSem, hCert⟩
    intro l hMemL
    have hLv := List.all_eq_true.mp hLinks l hMemL
    unfold linkValid at hLv
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hLv
    exact ⟨hLv.1.1, hLv.1.2⟩

/-! ## 7. Closed Concrete Witnesses (`SoundRules`, `aurorac-micro`, & 12-Region `ZkAurora`) -/

/-- Sample semantic interpretation for `sampleVerifiedRules`. -/
@[expose] def sampleSoundSem : GroundTerm → Prop
  | .sym tag _ => tag = 1 ∨ tag = 10

/-- Clean concrete axiom + reflective step rule set satisfying `SoundRules` unconditionally. -/
@[expose] def sampleVerifiedRules : List RuleSchema :=
  [ { ruleId := 0, minTrust := .kernelOnly, lobStepCost := 0,
      premises := [], conclusion := .sym 1 [] },
    { ruleId := 1, minTrust := .kernelOnly, lobStepCost := 1,
      premises := [.sym 1 []], conclusion := .sym 10 [.sym 1 []] } ]

/-- Closed non-schematic witness establishing `SoundRules sampleSoundSem sampleVerifiedRules .kernelOnly`. -/
theorem soundRules_verified_witness :
    SoundRules sampleSoundSem sampleVerifiedRules .kernelOnly := by
  intro ruleIdx rule σ premTerms concl hRule _ _ hConcl _
  cases ruleIdx with
  | zero =>
    injection hRule with hEq; subst hEq
    simp only [instSchema, instSchemaList] at hConcl
    injection hConcl with hC; subst hC
    exact Or.inl rfl
  | succ n =>
    cases n with
    | zero =>
      injection hRule with hEq; subst hEq
      simp only [instSchema, instSchemaList] at hConcl
      injection hConcl with hC; subst hC
      exact Or.inr rfl
    | succ _ => cases hRule

@[expose] def sampleMicroTask : AuroracMicroTask where
  convArena     := singletonCamArena (.bvar 0)
  convDag       := [.prim64Bin .add 2 3]
  convRoot      := 0
  convLhs       := .node (.Prim64 (.bin .add))
                     (.cons 0 (.node (.Prim64 (.lit 2)) .nil)
                       (.cons 0 (.node (.Prim64 (.lit 3)) .nil) .nil))
  convRhs       := .node (.Prim64 (.lit 5)) .nil
  derivDag      := [ { ruleIdx := 0, bindings := [], premiseNodes := [] },
                     { ruleIdx := 1, bindings := [], premiseNodes := [0] } ]
  derivRoot     := 1
  expectedConcl := .sym 10 [.sym 1 []]
  certCut       := .grobner sampleGrobnerClaim sampleGrobnerCert

@[expose] def sampleMicroInitState : AuroracMicroState :=
  { execModel := .kernelOnly, fuelBudget := 4, lobBudget := 1,
    maxArenaWords := 256, peakArenaWords := 0, status := 1 }

/-- Helper lemma: `runAuroracMicro` accepts `sampleMicroTask` under `sampleVerifiedRules`. -/
private theorem runAuroracMicro_sample_isSome :
    (runAuroracMicro (fun _ => none) (fun _ => false) sampleVerifiedRules sampleMicroInitState sampleMicroTask).isSome = true := by
  have hConv :
      checkConvDag sampleMicroTask.convArena (fun _ => none) (fun _ => false)
        sampleMicroTask.convDag sampleMicroInitState.fuelBudget sampleMicroTask.convRoot =
      some (sampleMicroTask.convLhs, sampleMicroTask.convRhs) := rfl
  have hDeriv :
      checkDerivDag sampleVerifiedRules sampleMicroInitState.execModel
        sampleMicroTask.derivDag sampleMicroInitState.fuelBudget sampleMicroInitState.lobBudget
        sampleMicroTask.derivRoot =
      some sampleMicroTask.expectedConcl := rfl
  have hCert :
      checkCertCutPayload sampleMicroInitState.execModel sampleMicroInitState.fuelBudget
        sampleMicroTask.certCut = true := by
    simp [checkCertCutPayload, isJudgeOk, checkGrobner, sampleMicroInitState, sampleMicroTask,
      sampleGrobnerClaim, sampleGrobnerCert, polyNorm, polySub, polyNeg, polyLinComb, polyMul,
      polyMulTerm, insertTerm, sortMonom, insertSortedNat, mergeSortedNat, monomLt]
  unfold runAuroracMicro
  dsimp only
  rw [hConv, hDeriv, hCert]
  simp only [abtEq_refl, groundTermEq_refl, Bool.and_self]
  decide

/-- Closed witness demonstrating `runAuroracMicro` succeeding within `< 150 KiB` (`153,600` bytes). -/
theorem auroracMicro_concrete_witness :
    (runAuroracMicro (fun _ => none) (fun _ => false) sampleVerifiedRules sampleMicroInitState sampleMicroTask).isSome = true ∧
    sampleMicroInitState.maxArenaWords * 8 ≤ AURORAC_MICRO_MAX_BYTES :=
  ⟨runAuroracMicro_sample_isSome, by decide⟩

/-- Concrete 12-region `ZkAuroraTrace` activating every region `r0Entry .. r11LobBudget` with
strictly fuel-descending `PointerLink`s, conserved `LobCost`, and `< 150 KiB` arena footprint. -/
@[expose] def sampleZkAuroraTrace : ZkAuroraTrace where
  activations :=
    [ ⟨.r0Entry,       16, 1, 0, 128, 0⟩,
      ⟨.r1ArenaHeader, 15, 1, 1, 128, 0⟩,
      ⟨.r2CamSummary,  14, 1, 1, 128, 0⟩,
      ⟨.r3SubstBypass, 13, 1, 1, 128, 0⟩,
      ⟨.r4ConvDag,     12, 1, 1, 128, 0⟩,
      ⟨.r5DerivDag,    11, 1, 0, 128, 0⟩,
      ⟨.r6LratRup,     10, 0, 0, 128, 0⟩,
      ⟨.r7Farkas,       9, 0, 0, 128, 0⟩,
      ⟨.r8Grobner,      8, 0, 0, 128, 0⟩,
      ⟨.r9CcEqSat,      7, 0, 0, 128, 0⟩,
      ⟨.r10SpaceBank,   6, 0, 0, 128, 0⟩,
      ⟨.r11LobBudget,   5, 1, 0, 128, 0⟩ ]
  links :=
    [ ⟨.r0Entry,      .r1ArenaHeader, 16, 15, 0, 128, 0⟩,
      ⟨.r1ArenaHeader, .r4ConvDag,    15, 12, 0, 128, 0⟩,
      ⟨.r4ConvDag,    .r5DerivDag,    12, 11, 1, 128, 0⟩,
      ⟨.r5DerivDag,   .r8Grobner,     11,  8, 0, 128, 0⟩,
      ⟨.r8Grobner,    .r10SpaceBank,   8,  6, 0, 128, 0⟩,
      ⟨.r10SpaceBank, .r11LobBudget,   6,  5, 0, 128, 0⟩ ]
  entryStatus   := 0
  entryFuel     := 4
  totalLobCap   := 1
  maxArenaWords := 256
  microTask     := sampleMicroTask

/-- **Closed 12-Region `ZkAurora` Witness (`zkAuroraBook_concrete_witness`):**
Verifies `checkZkAuroraTrace = true` across all 12 canonical regions `r0Entry .. r11LobBudget`. -/
theorem zkAuroraBook_concrete_witness :
    checkZkAuroraTrace (fun _ => none) (fun _ => false) sampleVerifiedRules .kernelOnly sampleZkAuroraTrace = true := by
  unfold checkZkAuroraTrace
  dsimp only
  have hMicro :
      (runAuroracMicro (fun _ => none) (fun _ => false) sampleVerifiedRules
        { execModel := ExecModel.kernelOnly, fuelBudget := sampleZkAuroraTrace.entryFuel,
          lobBudget := sampleZkAuroraTrace.totalLobCap,
          maxArenaWords := sampleZkAuroraTrace.maxArenaWords,
          peakArenaWords := 0, status := 1 }
        sampleZkAuroraTrace.microTask).isSome = true :=
    runAuroracMicro_sample_isSome
  rw [hMicro]
  decide

end Aurora.Lithium

end
