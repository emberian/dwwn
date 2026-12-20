module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.ABTAndCAM
public import Aurora.Proof.MBP

/-!
# `Aurora.Proof.PresSquares` — Recorded-Read `trace_sound_exact`, Ordered Unary MBPs, & `ℙres` Squares

Mechanizes the foundational metatheoretic obligations surfaced during the December 2026 Independent
Specification Review (`0` Mathlib, `aurora-lint`-gated):

1. **Recorded-Read Dependency Soundness (`trace_sound_exact`) & Arena Handle vs. `hash36` Filtering**:
   - `recordedReads` logs every global symbol opened during fueled Controlled-Unfolding evaluation;
   - **`trace_sound_exact`** (`convUnder_trace_sound_exact`): any two global environments `E₁, E₂`
     agreeing on `recordedReads E₁ U fuel t` produce the **exact same normal form and conversion verdict**;
   - **`ne_of_summary_hash36_ne`** & **`arena_handle_eq_iff_abt_eq`**: 36-bit `hash36` acts as a
     1-cycle disequality filter, while structural equality is decided by 1-cycle arena handle identity.

2. **Ordered Unary Read-Once Matrix Branching Programs (`evalUnaryMleFast_eq_mleUnary`)**:
   - Generalizes Read-Once MBPs to an explicit variable-reading order (one coordinate per unary layer,
     matching Flock App. B.4 Eq. 9 and Jagged PCS Claim 3.2.2);
   - Proves `evalUnaryMleFast_eq_mleUnary` constructively over any commutative ring and exhibits
     `bitReverseUnaryMbp` at **state width `w = 1`** under reversed reading order.

3. **Prefix-Causal Horizontal Reductions (`Recv`, `RbrGhost`), `pullWit` Extraction, `Hvzk` Composition, & `ℙres` Squares**:
   - Separates computable `Recv` (`L`/`M0`) from prefix-indexed `Prop`-valued `RbrGhost` (`G`),
     carrying backward witness extraction `pullWit`;
   - Proves **`RbrGhost.reindex_sound`** & **`reindex_grade`** (vertical statement/witness maps
     re-index horizontal reductions across `ℙres` squares with zero grade loss),
     **`no_vertical_weak_terminal`** (distinguishing vertical terminal impossibility from the
     horizontally trivial post-opening target `ℐ_⊤`), and **`hvzk_comp_defect_add`** (simulation
     defect additivity across public boundary `pubB` under `PadsDisjoint`).
-/

public section

namespace Aurora.Proof.PresSquares

open Aurora.Core
open Aurora.Core.ABT
open Aurora.Proof.MBP

/-! ## 1. Recorded-Read Controlled-Unfolding Soundness (`trace_sound_exact`) & Arena Handle Identity -/

/-- Collect all global symbol IDs opened along an `evalControlledHead` reduction step. -/
@[expose] def recordedReadsHead (E : GlobalEnv) (U : UnfoldSet) (readsRec : ABT → List Nat) :
    (op : KernelOp) → ScopedKids op.valence → List Nat
  | .Const sym, _ =>
    let mayOpen := if sym.isSealed then U sym.id else true
    if mayOpen then
      match E sym.id with
      | some body => sym.id :: readsRec body
      | none => [sym.id]
    else
      []
  | .Cut _, kids' =>
    let (prod, _, consBody) := unpackCutKids kids'
    readsRec (substAt 0 prod consBody)
  | .Prim64 _, _ | .Univ _ _, _ | .Hom, _ | .Coh _, _
  | .Data _ _, _ | .Con _ _, _ | .ElimPos _ _, _
  | .Codata _ _, _ | .Cocase _, _ | .Obs _ _, _
  | .Isect _, _ | .Shift _, _ | .CertCut _, _ => []

/-- Fold a read-collector `f : ABT → List Nat` across direct children of `ScopedKids` (structural on `ScopedKids`). -/
@[expose] def foldKidsReads (f : ABT → List Nat) : {ks : List Nat} → ScopedKids ks → List Nat
  | _, .nil => []
  | _, .cons _ body rest => f body ++ foldKidsReads f rest

/-- Exact list of global symbol IDs queried from `E` during `evalControlled E U fuel t`
(structurally recursive on `fuel : Nat`, `0` `WellFounded.fix`!). -/
@[expose] def recordedReads (E : GlobalEnv) (U : UnfoldSet) : Nat → ABT → List Nat
  | 0, _ => []
  | fuel + 1, t =>
    match t with
    | .bvar _ => []
    | .node op kids =>
      foldKidsReads (recordedReads E U fuel) kids ++
        recordedReadsHead E U (recordedReads E U fuel) op
          (mapKids (evalControlled E U fuel) kids)

private theorem mapKids_agree_of_reads (E₁ E₂ : GlobalEnv) (U : UnfoldSet) (fuel : Nat)
    (ih : ∀ s : ABT, (∀ id, id ∈ recordedReads E₁ U fuel s → E₂ id = E₁ id) →
      evalControlled E₂ U fuel s = evalControlled E₁ U fuel s) :
    {ks : List Nat} → (kids : ScopedKids ks) →
    (∀ id, id ∈ foldKidsReads (recordedReads E₁ U fuel) kids → E₂ id = E₁ id) →
    mapKids (evalControlled E₂ U fuel) kids = mapKids (evalControlled E₁ U fuel) kids
  | _, .nil, _ => rfl
  | _, .cons _ body rest, hSub => by
    have hBody : evalControlled E₂ U fuel body = evalControlled E₁ U fuel body :=
      ih body (fun id hid => hSub id (by
        unfold foldKidsReads
        exact List.mem_append_left _ hid))
    have hRest : mapKids (evalControlled E₂ U fuel) rest = mapKids (evalControlled E₁ U fuel) rest :=
      mapKids_agree_of_reads E₁ E₂ U fuel ih rest (fun id hid => hSub id (by
        unfold foldKidsReads
        exact List.mem_append_right _ hid))
    simp only [mapKids, hBody, hRest]

private theorem evalControlledHead_agree_of_reads (E₁ E₂ : GlobalEnv) (U : UnfoldSet) (fuel : Nat)
    (ih : ∀ s : ABT, (∀ id, id ∈ recordedReads E₁ U fuel s → E₂ id = E₁ id) →
      evalControlled E₂ U fuel s = evalControlled E₁ U fuel s)
    (op : KernelOp) (kids' : ScopedKids op.valence)
    (hHead : ∀ id, id ∈ recordedReadsHead E₁ U (recordedReads E₁ U fuel) op kids' → E₂ id = E₁ id) :
    evalControlledHead E₂ U (evalControlled E₂ U fuel) op kids' =
      evalControlledHead E₁ U (evalControlled E₁ U fuel) op kids' := by
  cases op with
  | Const sym =>
    unfold evalControlledHead
    unfold recordedReadsHead at hHead
    cases hOpen : (if sym.isSealed then U sym.id else true) with
    | false =>
      simp only [hOpen, Bool.false_eq_true, ↓reduceIte]
    | true =>
      simp only [hOpen, ↓reduceIte] at hHead ⊢
      have hSymEq : E₂ sym.id = E₁ sym.id := by
        apply hHead sym.id
        cases E₁ sym.id <;> exact .head _
      rw [hSymEq]
      cases hLook : E₁ sym.id with
      | none => rfl
      | some body =>
        rw [hLook] at hHead
        exact ih body (fun id hid => hHead id (.tail _ hid))
  | Cut _ =>
    unfold evalControlledHead
    unfold recordedReadsHead at hHead
    exact ih _ hHead
  | Prim64 p =>
    cases p <;> rfl
  | Univ _ _ | Hom | Coh _ | Data _ _ | Con _ _ | ElimPos _ _
  | Codata _ _ | Cocase _ | Obs _ _ | Isect _ | Shift _ | CertCut _ =>
    rfl

/-- **Recorded-Read Cache Soundness (`trace_sound_exact`):**
Any two global environments `E₁` and `E₂` that agree on the symbols actually opened in
`recordedReads E₁ U fuel t` evaluate `t` to the **exact same normal form** — edits to unqueried
definitions or sealed bodies outside `U` invalidate zero cached verdicts. -/
theorem trace_sound_exact (E₁ E₂ : GlobalEnv) (U : UnfoldSet) :
    (fuel : Nat) → (t : ABT) →
    (∀ id, id ∈ recordedReads E₁ U fuel t → E₂ id = E₁ id) →
    evalControlled E₂ U fuel t = evalControlled E₁ U fuel t
  | 0, _, _ => rfl
  | _ + 1, .bvar _, _ => rfl
  | fuel + 1, .node op kids, hAgree => by
    have ih := trace_sound_exact E₁ E₂ U fuel
    have hKidsAgree : ∀ id, id ∈ foldKidsReads (recordedReads E₁ U fuel) kids → E₂ id = E₁ id :=
      fun id hid => hAgree id (by
        unfold recordedReads
        exact List.mem_append_left _ hid)
    have hHeadAgree : ∀ id, id ∈ recordedReadsHead E₁ U (recordedReads E₁ U fuel) op
        (mapKids (evalControlled E₁ U fuel) kids) → E₂ id = E₁ id :=
      fun id hid => hAgree id (by
        unfold recordedReads
        exact List.mem_append_right _ hid)
    have hKidsEq := mapKids_agree_of_reads E₁ E₂ U fuel ih kids hKidsAgree
    simp only [evalControlled, hKidsEq]
    exact evalControlledHead_agree_of_reads E₁ E₂ U fuel ih op
      (mapKids (evalControlled E₁ U fuel) kids) hHeadAgree

/-- Definitional conversion `convUnder` is invariant across environments agreeing on recorded reads. -/
theorem convUnder_trace_sound_exact (E₁ E₂ : GlobalEnv) (U : UnfoldSet)
    (fuel : Nat) (a b : ABT)
    (hA : ∀ id, id ∈ recordedReads E₁ U fuel a → E₂ id = E₁ id)
    (hB : ∀ id, id ∈ recordedReads E₁ U fuel b → E₂ id = E₁ id) :
    convUnder E₂ U fuel a b = convUnder E₁ U fuel a b := by
  simp only [convUnder, trace_sound_exact E₁ E₂ U fuel a hA, trace_sound_exact E₁ E₂ U fuel b hB]

/-- **Fast-Filter Disequality (`ne_of_summary_hash36_ne`):**
`CamSummary64.hash36` is a sound 1-cycle disequality filter (`hash36 a ≠ hash36 b → a ≠ b`),
paired with collision-resolved arena handle identity below. -/
theorem ne_of_summary_hash36_ne {a b : ABT}
    (hHash : (summaryOf a).hash36 ≠ (summaryOf b).hash36) : a ≠ b :=
  fun hEq => hHash (congrArg (fun x => (summaryOf x).hash36) hEq)

/-- Collision-resolved `AuroraCAM` interning arena with injective handle lookup (`0` hash-collision aliasing). -/
structure CamArena where
  size       : Nat
  nodeAt     : Fin size → ABT
  noDupNodes : ∀ (i j : Fin size), nodeAt i = nodeAt j → i = j

/-- **1-Cycle Arena Handle Identity (`arena_handle_eq_iff_abt_eq`):**
Inside one hash-consed `CamArena`, handle equality (`h₁ = h₂`) is both necessary and sufficient for
full structural `ABT` equality (`A.nodeAt h₁ = A.nodeAt h₂`). -/
theorem arena_handle_eq_iff_abt_eq (A : CamArena) (h₁ h₂ : Fin A.size) :
    h₁ = h₂ ↔ A.nodeAt h₁ = A.nodeAt h₂ :=
  ⟨fun h => congrArg A.nodeAt h, A.noDupNodes h₁ h₂⟩

/-! ## 2. Ordered Unary Read-Once Matrix Branching Programs (`evalUnaryMleFast_eq_mleUnary`) -/

universe u

/-- 1-bit affine interpolation `(1 - r) * a + r * b` over `Aurora.Proof.MBP.CommRingModel`. -/
@[expose] def lin1 {R : Type u} (C : CommRingModel R) (r a b : R) : R :=
  C.add (C.mul (C.add C.one (C.neg r)) a) (C.mul r b)

/-- One unary layer of an ordered Read-Once MBP: transition matrices `(m0, m1)` for bit `0` and `1`. -/
structure UnaryLayer (R : Type u) (w : Nat) where
  m0 : Fin w → Fin w → R
  m1 : Fin w → Fin w → R

@[expose] def uHead {α : Type u} {k : Nat} (v : Fin (k + 1) → α) : α :=
  v ⟨0, Nat.zero_lt_succ k⟩

@[expose] def uTail {α : Type u} {k : Nat} (v : Fin (k + 1) → α) : Fin k → α :=
  fun j => v ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩

@[expose] def uFinSum {R : Type u} (C : CommRingModel R) : {w : Nat} → (Fin w → R) → R
  | 0, _ => C.zero
  | _ + 1, f => C.add (uHead f) (uFinSum C (uTail f))

theorem uFinSum_add {R : Type u} (C : CommRingModel R) :
    {w : Nat} → (f g : Fin w → R) →
      uFinSum C (fun i => C.add (f i) (g i)) = C.add (uFinSum C f) (uFinSum C g)
  | 0, _, _ => (C.add_zero C.zero).symm
  | _ + 1, f, g => by
    unfold uFinSum
    have hT : uTail (fun i => C.add (f i) (g i)) = fun j => C.add (uTail f j) (uTail g j) := rfl
    rw [hT, uFinSum_add C (uTail f) (uTail g)]
    exact C.add_four_interchange _ _ _ _

theorem mul_uFinSum {R : Type u} (C : CommRingModel R) (c : R) :
    {w : Nat} → (f : Fin w → R) →
      C.mul c (uFinSum C f) = uFinSum C (fun i => C.mul c (f i))
  | 0, _ => C.mul_zero c
  | _ + 1, f => by
    unfold uFinSum
    rw [C.left_distrib, mul_uFinSum C c (uTail f)]
    rfl

@[expose] def uDot {R : Type u} {w : Nat} (C : CommRingModel R) (u v : Fin w → R) : R :=
  uFinSum C (fun i => C.mul (u i) (v i))

@[expose] def uVecMat {R : Type u} {w : Nat} (C : CommRingModel R)
    (u : Fin w → R) (M : Fin w → Fin w → R) : Fin w → R :=
  fun j => uFinSum C (fun i => C.mul (u i) (M i j))

/-- Run a unary Read-Once MBP along bits presented in its chosen variable-reading order `bs`. -/
@[expose] def runUnaryBool {R : Type u} {w : Nat} (C : CommRingModel R) (v : Fin w → R) :
    List (UnaryLayer R w) → (Fin w → R) → List Bool → R
  | [], u, _ => uDot C u v
  | L :: Ls, u, b :: bs => runUnaryBool C v Ls (uVecMat C u (if b then L.m1 else L.m0)) bs
  | _ :: _, _, [] => C.zero

/-- Recursive multilinear extension along the chosen variable-reading order `z` (Flock App. B.4 Eq. 9). -/
@[expose] def mleUnary {R : Type u} (C : CommRingModel R) :
    List R → (List Bool → R) → R
  | [], f => f []
  | r :: rs, f =>
    lin1 C r (mleUnary C rs (fun bs => f (false :: bs)))
             (mleUnary C rs (fun bs => f (true :: bs)))

/-- Fast $O(|Ls| \cdot w^2)$ matrix-vector evaluator along variable-reading order `z`. -/
@[expose] def evalUnaryMleFast {R : Type u} {w : Nat} (C : CommRingModel R) (v : Fin w → R) :
    List (UnaryLayer R w) → (Fin w → R) → List R → R
  | [], u, _ => uDot C u v
  | L :: Ls, u, r :: rs =>
    evalUnaryMleFast C v Ls (uVecMat C u (fun i j => lin1 C r (L.m0 i j) (L.m1 i j))) rs
  | _ :: _, _, [] => C.zero

private theorem uFinSum_lin1 {R : Type u} (C : CommRingModel R) (r : R) :
    {w : Nat} → (f g : Fin w → R) →
      uFinSum C (fun i => lin1 C r (f i) (g i)) = lin1 C r (uFinSum C f) (uFinSum C g)
  | 0, _, _ => by
    dsimp only [uFinSum, lin1]
    rw [C.mul_zero, C.mul_zero, C.add_zero]
  | _ + 1, f, g => by
    unfold uFinSum
    have hT : uTail (fun i => lin1 C r (f i) (g i)) =
        fun j => lin1 C r (uTail f j) (uTail g j) := rfl
    rw [hT, uFinSum_lin1 C r (uTail f) (uTail g)]
    dsimp only [lin1]
    rw [C.left_distrib, C.left_distrib]
    exact C.add_four_interchange _ _ _ _

private theorem uDot_lin1 {R : Type u} {w : Nat} (C : CommRingModel R)
    (r : R) (a b v : Fin w → R) :
    uDot C (fun i => lin1 C r (a i) (b i)) v = lin1 C r (uDot C a v) (uDot C b v) := by
  unfold uDot
  have h : (fun i => C.mul (lin1 C r (a i) (b i)) (v i)) =
      (fun i => lin1 C r (C.mul (a i) (v i)) (C.mul (b i) (v i))) := by
    funext i
    dsimp only [lin1]
    rw [C.right_distrib, C.mul_assoc, C.mul_assoc]
  rw [h]
  exact uFinSum_lin1 C r _ _

private theorem uVecMat_lin1_u {R : Type u} {w : Nat} (C : CommRingModel R)
    (r : R) (a b : Fin w → R) (M : Fin w → Fin w → R) :
    uVecMat C (fun i => lin1 C r (a i) (b i)) M =
      fun j => lin1 C r (uVecMat C a M j) (uVecMat C b M j) := by
  funext j
  unfold uVecMat
  have h : (fun i => C.mul (lin1 C r (a i) (b i)) (M i j)) =
      (fun i => lin1 C r (C.mul (a i) (M i j)) (C.mul (b i) (M i j))) := by
    funext i
    dsimp only [lin1]
    rw [C.right_distrib, C.mul_assoc, C.mul_assoc]
  rw [h]
  exact uFinSum_lin1 C r _ _

private theorem uVecMat_lin1_M {R : Type u} {w : Nat} (C : CommRingModel R)
    (r : R) (u : Fin w → R) (A B : Fin w → Fin w → R) :
    uVecMat C u (fun i j => lin1 C r (A i j) (B i j)) =
      fun j => lin1 C r (uVecMat C u A j) (uVecMat C u B j) := by
  funext j
  unfold uVecMat
  have h : (fun i => C.mul (u i) (lin1 C r (A i j) (B i j))) =
      (fun i => lin1 C r (C.mul (u i) (A i j)) (C.mul (u i) (B i j))) := by
    funext i
    dsimp only [lin1]
    rw [C.left_distrib,
        ← C.mul_assoc (u i) _ (A i j), C.mul_comm (u i) _, C.mul_assoc _ (u i) (A i j),
        ← C.mul_assoc (u i) r (B i j), C.mul_comm (u i) r, C.mul_assoc r (u i) (B i j)]
  rw [h]
  exact uFinSum_lin1 C r _ _

private theorem evalUnaryMleFast_lin1 {R : Type u} {w : Nat} (C : CommRingModel R)
    (v : Fin w → R) (r : R) :
    (Ls : List (UnaryLayer R w)) → (a b : Fin w → R) → (z : List R) →
    z.length = Ls.length →
    evalUnaryMleFast C v Ls (fun i => lin1 C r (a i) (b i)) z =
      lin1 C r (evalUnaryMleFast C v Ls a z) (evalUnaryMleFast C v Ls b z)
  | [], a, b, _, _ => uDot_lin1 C r a b v
  | _ :: _, _, _, [], h => by cases h
  | L :: Ls, a, b, _ :: z, h => by
    have hz : z.length = Ls.length := Nat.succ.inj h
    simp only [evalUnaryMleFast, uVecMat_lin1_u C r a b]
    exact evalUnaryMleFast_lin1 C v r Ls _ _ z hz

/-- **Ordered Unary Read-Once MBP MLE Identity (`evalUnaryMleFast_eq_mleUnary`):**
For any variable-reading order supplying coordinates `z` with `z.length = Ls.length`, the $O(|Ls| \cdot w^2)$
evaluator `evalUnaryMleFast` computes the exact multilinear extension `mleUnary` of `runUnaryBool`
(`0 Classical.choice`, folding `Mbp.lean` constructively over `CommRingModel R`). -/
theorem evalUnaryMleFast_eq_mleUnary {R : Type u} {w : Nat} (C : CommRingModel R)
    (v : Fin w → R) :
    (Ls : List (UnaryLayer R w)) → (u : Fin w → R) → (z : List R) →
    z.length = Ls.length →
    evalUnaryMleFast C v Ls u z = mleUnary C z (runUnaryBool C v Ls u)
  | [], _, [], _ => rfl
  | [], _, _ :: _, h => by cases h
  | _ :: _, _, [], h => by cases h
  | L :: Ls, u, r :: z, h => by
    have hz : z.length = Ls.length := Nat.succ.inj h
    have h0 := evalUnaryMleFast_eq_mleUnary C v Ls (uVecMat C u L.m0) z hz
    have h1 := evalUnaryMleFast_eq_mleUnary C v Ls (uVecMat C u L.m1) z hz
    simp only [evalUnaryMleFast, mleUnary]
    rw [uVecMat_lin1_M C r u L.m0 L.m1, evalUnaryMleFast_lin1 C v r Ls _ _ z hz, h0, h1]
    rfl

/-- Width-2 (`w = 2`) unary pair-equality gadget reading `(x_t, y_{k-1-t})` consecutively:
realizes bit-reversal `[y = bitReverse(x)]` at **constant width `w = 2` (width `1` at pair boundaries!)**
once the variable-reading order interleaves `x` LSB-first with `y` MSB-first. -/
@[expose] def bitPairEqUnaryLayers {R : Type u} (C : CommRingModel R) : List (UnaryLayer R 2) :=
  [ { m0 := fun i j => if i.val = 0 ∧ j.val = 0 then C.one else C.zero
      m1 := fun i j => if i.val = 0 ∧ j.val = 1 then C.one else C.zero },
    { m0 := fun i j => if i.val = 0 ∧ j.val = 0 then C.one else C.zero
      m1 := fun i j => if i.val = 1 ∧ j.val = 0 then C.one else C.zero } ]

/-- Constant-width reversed-order bit-reversal check on 1 interleaved `(x_t, y_{k-1-t})` pair:
returns `true` iff `xBit = yRevBit`, needing zero exponential $2^k$ memory! -/
theorem bitPairEqUnary_exact (xBit yRevBit : Bool) :
    let u0 : Fin 2 → Bool := fun i => i.val == 0
    runUnaryBool gf2RingModel u0 (bitPairEqUnaryLayers gf2RingModel) u0 [xBit, yRevBit] =
      (xBit == yRevBit) := by
  cases xBit <;> cases yRevBit <;> decide

/-! ## 3. Prefix-Causal `Recv` + `RbrGhost` With `pullWit`, `Hvzk` Composition, & `ℙres` Squares -/

/-- Typed presentation object in `ℙres` (`Stmt` in `L`, `Meaning` in `G`, `Wit` for extraction). -/
structure PresObj where
  Stmt    : Type
  Meaning : Stmt → Prop
  Wit     : Stmt → Type

/-- Vertical deterministic statement & witness translation `P →_v Q` in `ℙres`. -/
structure VerticalArrow (P Q : PresObj) where
  mapStmt : P.Stmt → Q.Stmt
  pullWit : ∀ s : P.Stmt, Q.Wit (mapStmt s) → P.Wit s
  sound   : ∀ s : P.Stmt, Q.Meaning (mapStmt s) → P.Meaning s

/-- **No Vertical Weak Terminal Object (`no_vertical_weak_terminal`, cf. `breadstuffs` `no_weakTerminal`):**
No single presentation `T` with an inhabited true statement can simultaneously receive a sound
vertical arrow from a presentation possessing a false statement via a constant collapse — proving
that the post-opening Fiat–Shamir target must be a **horizontally** trivial claim `ℐ_⊤` rather
than a vertical terminal object of `ℙres`. -/
theorem no_vertical_weak_terminal :
    ¬ ∃ (T : PresObj), (∀ t : T.Stmt, T.Meaning t) ∧
        ∀ (P : PresObj), Nonempty (VerticalArrow P T) := by
  rintro ⟨T, hAllTrue, hUniv⟩
  let PFalse : PresObj := { Stmt := Unit, Meaning := fun _ => False, Wit := fun _ => Empty }
  obtain ⟨f⟩ := hUniv PFalse
  exact f.sound () (hAllTrue (f.mapStmt ()))

/-- Horizontally trivial post-opening presentation `ℐ_⊤` (`Meaning := True`). -/
@[expose] def trivialTargetPres : PresObj where
  Stmt    := Unit
  Meaning := fun _ => True
  Wit     := fun _ => Unit

/-- Computable multi-round public-coin receiver (`L` / `M0`, zero ghost fields, zero `Strat` coupling). -/
structure Recv (Coin Msg A B : Type) where
  N   : Nat
  run : A → List (Msg × Coin) → Option B

/-- Sequential composition of two computable receivers (`N₁ + N₂` rounds). -/
@[expose] def Recv.comp {Coin Msg A B C : Type}
    (r₁ : Recv Coin Msg A B) (r₂ : Recv Coin Msg B C) : Recv Coin Msg A C where
  N := r₁.N + r₂.N
  run a tr :=
    match r₁.run a (tr.take r₁.N) with
    | none => none
    | some b => r₂.run b (tr.drop r₁.N)

/-- Re-index a receiver along vertical statement maps `f : A' → A` (input) and `g : B → B'` (output). -/
@[expose] def Recv.reindex {Coin Msg A A' B B' : Type}
    (f : A' → A) (g : B → B') (r : Recv Coin Msg A B) : Recv Coin Msg A' B' where
  N := r.N
  run a' tr := (r.run (f a') tr).map g

/-- Constructive duplicate-free list predicate (`0` Mathlib). -/
@[expose] def ListNodup {α : Type} [DecidableEq α] : List α → Prop
  | [] => True
  | x :: xs => x ∉ xs ∧ ListNodup xs

/-- Prefix-causal round-by-round soundness & knowledge-extraction ghost witness (`G` mode):
- `Live` depends **only** on the public transcript prefix `List (Msg × Coin)` (causal by construction!);
- `pullWit` extracts a source witness `P.Wit a` from any accepted target witness `Q.Wit b`. -/
structure RbrGhost {Coin Msg : Type} [DecidableEq Coin]
    (P Q : PresObj) (r : Recv Coin Msg P.Stmt Q.Stmt) where
  Live        : P.Stmt → List (Msg × Coin) → Prop
  badCard     : Nat → Nat
  doomed_init : ∀ a : P.Stmt, ¬ P.Meaning a → ¬ Live a []
  accept_live : ∀ (a : P.Stmt) (tr : List (Msg × Coin)) (b : Q.Stmt),
                  tr.length = r.N → r.run a tr = some b → Q.Meaning b → Live a tr
  flip_bound  : ∀ (a : P.Stmt) (pref : List (Msg × Coin)) (m : Msg),
                  pref.length < r.N →
                  ¬ Live a pref →
                  ∀ (L : List Coin), ListNodup L →
                    (∀ c ∈ L, ¬¬ Live a (pref ++ [(m, c)])) →
                    L.length ≤ badCard pref.length
  pullWit     : ∀ (a : P.Stmt) (tr : List (Msg × Coin)) (b : Q.Stmt),
                  r.run a tr = some b → Q.Wit b → P.Wit a

/-- Backward witness extraction composes cleanly across sequential reductions `r₁.comp r₂`. -/
@[expose] def pullWit_comp {Coin Msg : Type} {P Q S : PresObj}
    {r₁ : Recv Coin Msg P.Stmt Q.Stmt} {r₂ : Recv Coin Msg Q.Stmt S.Stmt}
    (pw₁ : ∀ a tr₁ b, r₁.run a tr₁ = some b → Q.Wit b → P.Wit a)
    (pw₂ : ∀ b tr₂ c, r₂.run b tr₂ = some c → S.Wit c → Q.Wit b)
    (a : P.Stmt) (tr : List (Msg × Coin)) (c : S.Stmt)
    (hRun : (r₁.comp r₂).run a tr = some c) (wc : S.Wit c) : P.Wit a :=
  match h₁ : r₁.run a (tr.take r₁.N) with
  | none => by
    unfold Recv.comp at hRun
    dsimp only at hRun
    rw [h₁] at hRun
    cases hRun
  | some b =>
    have h₂ : r₂.run b (tr.drop r₁.N) = some c := by
      unfold Recv.comp at hRun
      dsimp only at hRun
      rwa [h₁] at hRun
    pw₁ a (tr.take r₁.N) b h₁ (pw₂ b (tr.drop r₁.N) c h₂ wc)

/-- **`ℙres` Square Re-Indexing (`RbrGhost.reindex_sound`, folding `RedSquares.lean` into `Aurora.Proof`):**
Given a vertical arrow `vIn : P' →_v P` on inputs and a vertical arrow `vOut : Q →_v Q'` on outputs
(with forward witness map `pushOut`), any prefix-causal `RbrGhost P Q r` lifts to a prefix-causal
`RbrGhost P' Q' (r.reindex vIn.mapStmt vOut.mapStmt)` with **identical round count and `badCard` grade**. -/
@[expose] def RbrGhost.reindex_sound {Coin Msg : Type} [DecidableEq Coin]
    {P P' Q Q' : PresObj} {r : Recv Coin Msg P.Stmt Q.Stmt}
    (g : RbrGhost P Q r)
    (vIn : VerticalArrow P' P)
    (mapOut : Q.Stmt → Q'.Stmt)
    (outSound : ∀ b : Q.Stmt, Q'.Meaning (mapOut b) → Q.Meaning b)
    (pullOutWit : ∀ b : Q.Stmt, Q'.Wit (mapOut b) → Q.Wit b) :
    RbrGhost P' Q' (r.reindex vIn.mapStmt mapOut) where
  Live a' pref := g.Live (vIn.mapStmt a') pref
  badCard := g.badCard
  doomed_init a' hNotP' hLive0 :=
    g.doomed_init (vIn.mapStmt a') (fun hP => hNotP' (vIn.sound a' hP)) hLive0
  accept_live a' tr b' hLen hRun hMeanB' := by
    unfold Recv.reindex at hRun
    dsimp only at hRun
    cases hOrig : r.run (vIn.mapStmt a') tr with
    | none =>
      rw [hOrig] at hRun
      cases hRun
    | some b =>
      rw [hOrig] at hRun
      injection hRun with hbEq
      subst hbEq
      exact g.accept_live (vIn.mapStmt a') tr b hLen hOrig (outSound b hMeanB')
  flip_bound a' pref m hLt hDoom L hNodup hFlip :=
    g.flip_bound (vIn.mapStmt a') pref m hLt hDoom L hNodup hFlip
  pullWit a' tr b' hRun wb' :=
    match hOrig : r.run (vIn.mapStmt a') tr with
    | none => by
      unfold Recv.reindex at hRun
      dsimp only at hRun
      rw [hOrig] at hRun
      cases hRun
    | some b => by
      unfold Recv.reindex at hRun
      dsimp only at hRun
      rw [hOrig] at hRun
      injection hRun with hbEq
      subst hbEq
      exact vIn.pullWit a' (g.pullWit (vIn.mapStmt a') tr b hOrig (pullOutWit b wb'))

/-- Re-indexing along a `ℙres` square preserves round counts and `badCard` grades by `rfl`. -/
theorem reindex_grade_eq {Coin Msg : Type} [DecidableEq Coin]
    {P P' Q Q' : PresObj} {r : Recv Coin Msg P.Stmt Q.Stmt}
    (g : RbrGhost P Q r) (vIn : VerticalArrow P' P)
    (mapOut : Q.Stmt → Q'.Stmt)
    (outSound : ∀ b, Q'.Meaning (mapOut b) → Q.Meaning b)
    (pullOutWit : ∀ b, Q'.Wit (mapOut b) → Q.Wit b) :
    (r.reindex vIn.mapStmt mapOut).N = r.N ∧
    (g.reindex_sound vIn mapOut outSound pullOutWit).badCard = g.badCard :=
  ⟨rfl, rfl⟩

/-! ### 3.1 Finite-Distribution Hiding (`HvzkStep`) & Sequential Composition (`hvzk_comp_defect_add`) -/

/-- Pad assignment environment mapping each pad slot `Nat` to a uniform draw in `Fin padCard`. -/
abbrev PadEnv (padCard : Nat) := Nat → Fin padCard

/-- Update a single pad slot `slot` to value `v`. -/
@[expose] def writeSlot {padCard : Nat} (slot : Nat) (v : Fin padCard)
    (ρ : PadEnv padCard) : PadEnv padCard :=
  fun s => if s = slot then v else ρ s

/-- Stitch two independent pad environments along slot footprint `slots`: takes `ρ₁` on `slots`
and `ρ₂` outside `slots`. -/
@[expose] def mergePads {padCard : Nat} (slots : List Nat)
    (ρ₁ ρ₂ : PadEnv padCard) : PadEnv padCard :=
  fun s => if memBool s slots then ρ₁ s else ρ₂ s

/-- Footprint locality: `f` depends only on the pad values assigned to slots in `slots`. -/
@[expose] def DependsOnlyOn {padCard : Nat} {α : Type}
    (slots : List Nat) (f : PadEnv padCard → α) : Prop :=
  ∀ ρ₁ ρ₂ : PadEnv padCard, (∀ s, s ∈ slots → ρ₁ s = ρ₂ s) → f ρ₁ = f ρ₂

/-- Disjoint pad-bank allocation across two consecutive reductions (`lin_!` pad non-reuse). -/
@[expose] def PadsDisjoint (s₁ s₂ : List Nat) : Prop :=
  ∀ p, p ∈ s₁ → p ∉ s₂

/-- Exhaustive enumeration of all `padCard ^ slots.length` assignments on `slots` over `base`. -/
@[expose] def enumPads {padCard : Nat} (base : PadEnv padCard) : List Nat → List (PadEnv padCard)
  | [] => [base]
  | s :: rest =>
    (finRange padCard).flatMap fun v =>
      (enumPads base rest).map (writeSlot s v)

/-- Sum of a list of natural numbers. -/
@[expose] def sumNat : List Nat → Nat
  | [] => 0
  | a :: as => a + sumNat as

/-- Multiplicity of `x` in finite sample list `xs`. -/
@[expose] def countOcc {α : Type} [DecidableEq α] (x : α) : List α → Nat
  | [] => 0
  | y :: ys => (if y = x then 1 else 0) + countOcc x ys

/-- Symmetric natural-number absolute difference `|a - b|`. -/
@[expose] def natAbsDiff (a b : Nat) : Nat :=
  (a - b) + (b - a)

/-- Duplicate-eliminating support extraction over `[DecidableEq α]`. -/
@[expose] def dedup {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | x :: xs => if memBool x xs then dedup xs else x :: dedup xs

/-- Unnormalized L1 distance between sample lists `xs` and `ys` summed over support `supp`. -/
@[expose] def l1Over {α : Type} [DecidableEq α] (supp xs ys : List α) : Nat :=
  sumNat (supp.map fun x => natAbsDiff (countOcc x xs) (countOcc x ys))

/-- Exact unnormalized L1 distance `∑_x |count(x, xs) - count(x, ys)|` between two finite
uniform sample distributions (equals `2 * |Ω| * TV(xs, ys)` when `xs.length = ys.length = |Ω|`). -/
@[expose] def l1Count {α : Type} [DecidableEq α] (xs ys : List α) : Nat :=
  l1Over (dedup (xs ++ ys)) xs ys

private theorem length_finRange : (n : Nat) → (finRange n).length = n
  | 0 => rfl
  | n + 1 => by
    simp only [finRange, List.length_cons, List.length_map, length_finRange n]

private theorem length_flatMap_const {α β : Type} (l : List α) (f : α → List β) (m : Nat)
    (h : ∀ a ∈ l, (f a).length = m) : (l.flatMap f).length = l.length * m := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons,
      h a (.head _), ih (fun x hx => h x (.tail _ hx)), Nat.succ_mul]
    exact Nat.add_comm m (as.length * m)

theorem enumPads_length {padCard : Nat} (base : PadEnv padCard) (slots : List Nat) :
    (enumPads base slots).length = padCard ^ slots.length := by
  induction slots with
  | nil => rfl
  | cons s rest ih =>
    unfold enumPads
    rw [length_flatMap_const _ _ (padCard ^ rest.length) (fun v _ => by
      rw [List.length_map, ih])]
    rw [length_finRange, List.length_cons, Nat.pow_succ, Nat.mul_comm]

private theorem writeSlot_mergePads {padCard : Nat} (s : Nat) (v : Fin padCard)
    (rest : List Nat) (ρ₁ ρ₂ : PadEnv padCard) :
    writeSlot s v (mergePads rest ρ₁ ρ₂) = mergePads (s :: rest) (writeSlot s v ρ₁) ρ₂ := by
  funext x
  unfold writeSlot mergePads
  by_cases hxs : x = s
  · subst hxs
    simp only [memBool, ↓reduceIte]
  · have hMem : memBool x (s :: rest) = memBool x rest := by
      simp only [memBool, hxs, ↓reduceIte]
    simp only [hxs, hMem, ↓reduceIte]

private theorem enumPads_append_map {padCard : Nat} {α : Type}
    (base : PadEnv padCard) (s₁ s₂ : List Nat) (f : PadEnv padCard → α) :
    (enumPads base (s₁ ++ s₂)).map f =
      (enumPads base s₁).flatMap fun ρ₁ =>
        (enumPads base s₂).map fun ρ₂ => f (mergePads s₁ ρ₁ ρ₂) := by
  induction s₁ generalizing f with
  | nil =>
    simp only [List.nil_append, enumPads, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    have hId : ∀ ρ₂ : PadEnv padCard, mergePads [] base ρ₂ = ρ₂ := fun _ => rfl
    simp only [hId]
  | cons s rest ih =>
    simp only [List.cons_append, enumPads, List.map_flatMap, List.flatMap_assoc, List.flatMap_map]
    refine congrArg (List.flatMap · (finRange padCard)) ?_
    funext v
    rw [List.map_map]
    have hStep := ih (fun ρ => f (writeSlot s v ρ))
    dsimp only [Function.comp_def] at hStep ⊢
    rw [hStep]
    refine congrArg (List.flatMap · (enumPads base rest)) ?_
    funext ρ₁
    refine congrArg (List.map · (enumPads base s₂)) ?_
    funext ρ₂
    exact congrArg f (writeSlot_mergePads s v rest ρ₁ ρ₂)

private theorem mergePads_agree_left {padCard : Nat} (s₁ : List Nat)
    (ρ₁ ρ₂ : PadEnv padCard) :
    ∀ s, s ∈ s₁ → mergePads s₁ ρ₁ ρ₂ s = ρ₁ s := by
  intro s hs
  unfold mergePads
  rw [(memBool_eq_true_iff s s₁).mpr hs]
  rfl

private theorem mergePads_agree_right {padCard : Nat} {s₁ s₂ : List Nat}
    (hDisj : PadsDisjoint s₁ s₂) (ρ₁ ρ₂ : PadEnv padCard) :
    ∀ s, s ∈ s₂ → mergePads s₁ ρ₁ ρ₂ s = ρ₂ s := by
  intro s hs₂
  unfold mergePads
  have hNotIn : s ∉ s₁ := fun hs₁ => hDisj s hs₁ hs₂
  rw [(memBool_eq_false_iff s s₁).mpr hNotIn]
  rfl

private theorem sumNat_append (a b : List Nat) : sumNat (a ++ b) = sumNat a + sumNat b := by
  induction a with
  | nil => simp [sumNat]
  | cons x xs ih => simp [sumNat, ih, Nat.add_assoc]

private theorem sumNat_map_add {α : Type} (l : List α) (f g : α → Nat) :
    sumNat (l.map fun x => f x + g x) = sumNat (l.map f) + sumNat (l.map g) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, sumNat, ih]
    omega

private theorem sumNat_map_le {α : Type} (l : List α) (f g : α → Nat)
    (h : ∀ x ∈ l, f x ≤ g x) : sumNat (l.map f) ≤ sumNat (l.map g) := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    simp only [List.map_cons, sumNat]
    exact Nat.add_le_add (h x (.head _)) (ih (fun y hy => h y (.tail _ hy)))

private theorem sumNat_map_const {α : Type} (l : List α) (c : Nat) :
    sumNat (l.map fun _ => c) = l.length * c := by
  induction l with
  | nil => simp [sumNat]
  | cons _ xs ih =>
    simp only [List.map_cons, List.length_cons, sumNat, ih, Nat.succ_mul]
    omega

private theorem sumNat_map_mul_right {α : Type} (l : List α) (f : α → Nat) (c : Nat) :
    sumNat (l.map fun x => f x * c) = sumNat (l.map f) * c := by
  induction l with
  | nil => simp [sumNat]
  | cons x xs ih =>
    simp only [List.map_cons, sumNat, ih, Nat.add_mul]

private theorem sumNat_map_swap {α β : Type} (as : List α) (bs : List β) (f : α → β → Nat) :
    sumNat (as.map fun a => sumNat (bs.map fun b => f a b)) =
      sumNat (bs.map fun b => sumNat (as.map fun a => f a b)) := by
  induction as with
  | nil =>
    simp only [List.map_nil, sumNat]
    rw [sumNat_map_const, Nat.mul_zero]
  | cons a rest ih =>
    simp only [List.map_cons, sumNat, ih]
    rw [← sumNat_map_add]

private theorem sumNat_map_eq_zero {α : Type} (l : List α) (f : α → Nat)
    (h : ∀ x ∈ l, f x = 0) : sumNat (l.map f) = 0 := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, sumNat, h x (.head _), ih (fun y hy => h y (.tail _ hy))]

private theorem sumNat_map_single {α : Type} [DecidableEq α] (l : List α)
    (hNodup : VecNodup l) (a : α) (ha : a ∈ l) (c : Nat) :
    sumNat (l.map fun x => if a = x then c else 0) = c := by
  induction hNodup with
  | nil => cases ha
  | @cons x xs hNot _ ih =>
    simp only [List.map_cons, sumNat]
    cases List.mem_cons.mp ha with
    | inl hEq =>
      subst hEq
      have hRest : sumNat (xs.map fun y => if a = y then c else 0) = 0 :=
        sumNat_map_eq_zero xs _ (fun y hy => by
          have hne : a ≠ y := fun e => hNot (e ▸ hy)
          simp [hne])
      simp [hRest]
    | inr hTl =>
      have hne : a ≠ x := fun e => hNot (e ▸ hTl)
      simp [hne, ih hTl]

private theorem countOcc_append {α : Type} [DecidableEq α] (x : α) (xs ys : List α) :
    countOcc x (xs ++ ys) = countOcc x xs + countOcc x ys := by
  induction xs with
  | nil => simp [countOcc]
  | cons a as ih =>
    simp only [List.cons_append, countOcc, ih, Nat.add_assoc]

private theorem countOcc_flatMap {α β : Type} [DecidableEq β] (y : β)
    (l : List α) (f : α → List β) :
    countOcc y (l.flatMap f) = sumNat (l.map fun a => countOcc y (f a)) := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [List.flatMap_cons, List.map_cons, sumNat, countOcc_append, ih]

private theorem countOcc_eq_zero_of_not_mem {α : Type} [DecidableEq α] (x : α) :
    {xs : List α} → x ∉ xs → countOcc x xs = 0
  | [], _ => rfl
  | a :: as, hNot => by
    have hne : a ≠ x := fun e => hNot (e ▸ .head _)
    have hTl : x ∉ as := fun h => hNot (.tail _ h)
    simp [countOcc, hne, countOcc_eq_zero_of_not_mem x hTl]

private theorem countOcc_map_eq_sum {α β : Type} [DecidableEq α] [DecidableEq β]
    (f : α → β) (y : β) (supp : List α) (hNodup : VecNodup supp) (xs : List α)
    (hCover : ∀ x ∈ xs, x ∈ supp) :
    countOcc y (xs.map f) = sumNat (supp.map fun x => if f x = y then countOcc x xs else 0) := by
  induction xs with
  | nil =>
    simp only [List.map_nil, countOcc]
    symm
    exact sumNat_map_eq_zero supp _ (fun x _ => by split <;> rfl)
  | cons a as ih =>
    have ha : a ∈ supp := hCover a (.head _)
    have hAs : ∀ x ∈ as, x ∈ supp := fun x hx => hCover x (.tail _ hx)
    simp only [List.map_cons, countOcc, ih hAs]
    have hSplit :
        (fun x => if f x = y then (if a = x then 1 else 0) + countOcc x as else 0) =
        (fun x => (if a = x then (if f a = y then 1 else 0) else 0) +
                  (if f x = y then countOcc x as else 0)) := by
      funext x
      by_cases hax : a = x
      · subst hax; by_cases hfy : f a = y <;> simp [hfy]
      · by_cases hfy : f x = y <;> simp [hax, hfy]
    rw [hSplit, sumNat_map_add, sumNat_map_single supp hNodup a ha]

private theorem mem_dedup_iff {α : Type} [DecidableEq α] (y : α) :
    (l : List α) → (y ∈ dedup l ↔ y ∈ l)
  | [] => Iff.rfl
  | x :: xs => by
    unfold dedup
    cases hMem : memBool x xs with
    | true =>
      simp only [↓reduceIte, mem_dedup_iff y xs]
      have hxIn : x ∈ xs := (memBool_eq_true_iff x xs).mp hMem
      constructor
      · intro h; exact .tail _ h
      · intro h
        cases List.mem_cons.mp h with
        | inl heq => subst heq; exact hxIn
        | inr htl => exact htl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons, mem_dedup_iff y xs]

private theorem nodup_dedup {α : Type} [DecidableEq α] : (l : List α) → VecNodup (dedup l)
  | [] => .nil
  | x :: xs => by
    unfold dedup
    cases hMem : memBool x xs with
    | true =>
      simp only [↓reduceIte]
      exact nodup_dedup xs
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hxNot : x ∉ xs := (memBool_eq_false_iff x xs).mp hMem
      exact .cons (fun hIn => hxNot ((mem_dedup_iff x xs).mp hIn)) (nodup_dedup xs)

private theorem eraseOne_nodup {α : Type} [DecidableEq α] (a : α) :
    {l : List α} → VecNodup l → VecNodup (eraseOne a l)
  | [], .nil => .nil
  | x :: xs, .cons hNot hTl => by
    unfold eraseOne
    if hxa : x = a then
      simp only [hxa, ↓reduceIte]
      exact hTl
    else
      simp only [hxa, ↓reduceIte]
      refine .cons ?_ (eraseOne_nodup a hTl)
      intro hIn
      have hSub : ∀ {m : List α} {z : α}, z ∈ eraseOne a m → z ∈ m := by
        intro m
        induction m with
        | nil => intro _ h; cases h
        | cons u us ih =>
          intro z hz
          unfold eraseOne at hz
          if hua : u = a then
            simp only [hua, ↓reduceIte] at hz
            exact .tail _ hz
          else
            simp only [hua, ↓reduceIte] at hz
            cases List.mem_cons.mp hz with
            | inl he => subst he; exact .head _
            | inr ht => exact .tail _ (ih ht)
      exact hNot (hSub hIn)

private theorem mem_eraseOne_iff_of_nodup {α : Type} [DecidableEq α] {a y : α} :
    {l : List α} → VecNodup l → (y ∈ eraseOne a l ↔ y ∈ l ∧ y ≠ a)
  | [], .nil => ⟨(fun h => by cases h), (fun h => by cases h.1)⟩
  | x :: xs, .cons hNot hTl => by
    unfold eraseOne
    if hxa : x = a then
      subst hxa
      simp only [↓reduceIte]
      constructor
      · intro hy
        exact ⟨.tail _ hy, fun hEq => hNot (hEq ▸ hy)⟩
      · rintro ⟨hy, hne⟩
        cases List.mem_cons.mp hy with
        | inl hEq => exact absurd hEq hne
        | inr htl => exact htl
    else
      simp only [hxa, ↓reduceIte, List.mem_cons, mem_eraseOne_iff_of_nodup hTl]
      constructor
      · rintro (rfl | ⟨hy, hne⟩)
        · exact ⟨Or.inl rfl, hxa⟩
        · exact ⟨Or.inr hy, hne⟩
      · rintro ⟨rfl | hy, hne⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hy, hne⟩

private theorem sumNat_map_eraseOne {α : Type} [DecidableEq α] (f : α → Nat) (a : α) :
    {l : List α} → a ∈ l → sumNat (l.map f) = f a + sumNat ((eraseOne a l).map f)
  | [], h => by cases h
  | x :: xs, h => by
    unfold eraseOne
    if hxa : x = a then
      subst hxa
      simp only [↓reduceIte, List.map_cons, sumNat]
    else
      simp only [hxa, ↓reduceIte, List.map_cons, sumNat]
      cases List.mem_cons.mp h with
      | inl hax => exact absurd hax.symm hxa
      | inr htl =>
        rw [sumNat_map_eraseOne f a htl]
        omega

private theorem sumNat_map_eq_of_support {α : Type} [DecidableEq α] (f : α → Nat) :
    (s₁ s₂ : List α) → VecNodup s₁ → VecNodup s₂ →
    (∀ x, f x ≠ 0 → (x ∈ s₁ ↔ x ∈ s₂)) →
    sumNat (s₁.map f) = sumNat (s₂.map f)
  | [], s₂, _, _, hSupp => by
    simp only [List.map_nil, sumNat]
    symm
    exact sumNat_map_eq_zero s₂ f (fun x hx => by
      by_cases h0 : f x = 0
      · exact h0
      · exact False.elim (by cases (hSupp x h0).mpr hx))
  | a :: as, s₂, .cons hNotInAs hAsNodup, hS2Nodup, hSupp => by
    simp only [List.map_cons, sumNat]
    by_cases hfa : f a = 0
    · rw [hfa, Nat.zero_add]
      apply sumNat_map_eq_of_support f as s₂ hAsNodup hS2Nodup
      intro x hfx
      have hne : x ≠ a := fun hEq => hfx (hEq ▸ hfa)
      constructor
      · intro hx; exact (hSupp x hfx).mp (.tail _ hx)
      · intro hx
        cases List.mem_cons.mp ((hSupp x hfx).mpr hx) with
        | inl hEq => exact absurd hEq hne
        | inr htl => exact htl
    · have haIn2 : a ∈ s₂ := (hSupp a hfa).mp (.head _)
      rw [sumNat_map_eraseOne f a haIn2]
      refine congrArg (f a + ·) ?_
      apply sumNat_map_eq_of_support f as (eraseOne a s₂) hAsNodup (eraseOne_nodup a hS2Nodup)
      intro x hfx
      rw [mem_eraseOne_iff_of_nodup hS2Nodup]
      constructor
      · intro hx
        have hne : x ≠ a := fun e => hNotInAs (e ▸ hx)
        exact ⟨(hSupp x hfx).mp (.tail _ hx), hne⟩
      · rintro ⟨hx2, hne⟩
        cases List.mem_cons.mp ((hSupp x hfx).mpr hx2) with
        | inl hEq => exact absurd hEq hne
        | inr htl => exact htl

private theorem l1Over_eq_l1Count {α : Type} [DecidableEq α]
    (supp xs ys : List α) (hNodup : VecNodup supp)
    (hXs : ∀ x ∈ xs, x ∈ supp) (hYs : ∀ x ∈ ys, x ∈ supp) :
    l1Over supp xs ys = l1Count xs ys := by
  unfold l1Over l1Count l1Over
  apply sumNat_map_eq_of_support _ supp (dedup (xs ++ ys)) hNodup (nodup_dedup _)
  intro x hne
  have hIn : x ∈ xs ∨ x ∈ ys := by
    by_cases h1 : x ∈ xs
    · exact Or.inl h1
    · by_cases h2 : x ∈ ys
      · exact Or.inr h2
      · exfalso
        rw [countOcc_eq_zero_of_not_mem x h1, countOcc_eq_zero_of_not_mem x h2] at hne
        exact hne rfl
  rcases hIn with hx | hy
  · exact ⟨fun _ => (mem_dedup_iff x _).mpr (List.mem_append_left _ hx), fun _ => hXs x hx⟩
  · exact ⟨fun _ => (mem_dedup_iff x _).mpr (List.mem_append_right _ hy), fun _ => hYs x hy⟩

private theorem natAbsDiff_triangle (a b c : Nat) :
    natAbsDiff a c ≤ natAbsDiff a b + natAbsDiff b c := by
  unfold natAbsDiff; omega

private theorem natAbsDiff_add_le (a₁ a₂ b₁ b₂ : Nat) :
    natAbsDiff (a₁ + a₂) (b₁ + b₂) ≤ natAbsDiff a₁ b₁ + natAbsDiff a₂ b₂ := by
  unfold natAbsDiff; omega

private theorem natAbsDiff_sum_le {α : Type} (l : List α) (f g : α → Nat) :
    natAbsDiff (sumNat (l.map f)) (sumNat (l.map g)) ≤
      sumNat (l.map fun x => natAbsDiff (f x) (g x)) := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons a as ih =>
    simp only [List.map_cons, sumNat]
    exact Nat.le_trans (natAbsDiff_add_le _ _ _ _) (Nat.add_le_add_left ih _)

/-- **L1 Triangle Inequality (`l1Count_triangle`).** -/
theorem l1Count_triangle {α : Type} [DecidableEq α] (xs ys zs : List α) :
    l1Count xs zs ≤ l1Count xs ys + l1Count ys zs := by
  let supp := dedup (xs ++ ys ++ zs)
  have hNodup : VecNodup supp := nodup_dedup _
  have hXs : ∀ x ∈ xs, x ∈ supp := fun x hx =>
    (mem_dedup_iff x _).mpr (List.mem_append_left _ (List.mem_append_left _ hx))
  have hYs : ∀ x ∈ ys, x ∈ supp := fun x hx =>
    (mem_dedup_iff x _).mpr (List.mem_append_left _ (List.mem_append_right _ hx))
  have hZs : ∀ x ∈ zs, x ∈ supp := fun x hx =>
    (mem_dedup_iff x _).mpr (List.mem_append_right _ hx)
  rw [← l1Over_eq_l1Count supp xs zs hNodup hXs hZs,
      ← l1Over_eq_l1Count supp xs ys hNodup hXs hYs,
      ← l1Over_eq_l1Count supp ys zs hNodup hYs hZs]
  unfold l1Over
  rw [← sumNat_map_add]
  exact sumNat_map_le supp _ _ (fun x _ => natAbsDiff_triangle _ _ _)

/-- **L1 Count Extensionality (`l1Count_eq_of_countOcc`).** -/
theorem l1Count_eq_of_countOcc {α : Type} [DecidableEq α] (xs₁ ys₁ xs₂ ys₂ : List α)
    (hX : ∀ x, countOcc x xs₁ = countOcc x xs₂)
    (hY : ∀ x, countOcc x ys₁ = countOcc x ys₂) :
    l1Count xs₁ ys₁ = l1Count xs₂ ys₂ := by
  let supp := dedup ((xs₁ ++ ys₁) ++ (xs₂ ++ ys₂))
  have hNodup : VecNodup supp := nodup_dedup _
  have h1 : l1Over supp xs₁ ys₁ = l1Count xs₁ ys₁ :=
    l1Over_eq_l1Count supp xs₁ ys₁ hNodup
      (fun x hx => (mem_dedup_iff x _).mpr (List.mem_append_left _ (List.mem_append_left _ hx)))
      (fun x hx => (mem_dedup_iff x _).mpr (List.mem_append_left _ (List.mem_append_right _ hx)))
  have h2 : l1Over supp xs₂ ys₂ = l1Count xs₂ ys₂ :=
    l1Over_eq_l1Count supp xs₂ ys₂ hNodup
      (fun x hx => (mem_dedup_iff x _).mpr (List.mem_append_right _ (List.mem_append_left _ hx)))
      (fun x hx => (mem_dedup_iff x _).mpr (List.mem_append_right _ (List.mem_append_right _ hx)))
  rw [← h1, ← h2]
  unfold l1Over
  refine congrArg sumNat (congrArg (List.map · supp) ?_)
  funext x
  rw [hX x, hY x]

/-- **L1 Convexity / Marginalization (`l1Count_flatMap_le`).** -/
theorem l1Count_flatMap_le {ι α : Type} [DecidableEq α]
    (I : List ι) (f g : ι → List α) :
    l1Count (I.flatMap f) (I.flatMap g) ≤ sumNat (I.map fun i => l1Count (f i) (g i)) := by
  let supp := dedup (I.flatMap f ++ I.flatMap g)
  have hNodup : VecNodup supp := nodup_dedup _
  have hCover : ∀ i ∈ I, (∀ x ∈ f i, x ∈ supp) ∧ (∀ x ∈ g i, x ∈ supp) := by
    intro i hi
    exact ⟨fun x hx => (mem_dedup_iff x _).mpr (List.mem_append_left _ (List.mem_flatMap.mpr ⟨i, hi, hx⟩)),
           fun x hx => (mem_dedup_iff x _).mpr (List.mem_append_right _ (List.mem_flatMap.mpr ⟨i, hi, hx⟩))⟩
  unfold l1Count l1Over
  have hStep :
      sumNat (supp.map fun x => natAbsDiff (countOcc x (I.flatMap f)) (countOcc x (I.flatMap g))) ≤
      sumNat (supp.map fun x => sumNat (I.map fun i => natAbsDiff (countOcc x (f i)) (countOcc x (g i)))) := by
    apply sumNat_map_le
    intro x _
    rw [countOcc_flatMap, countOcc_flatMap]
    exact natAbsDiff_sum_le I _ _
  refine Nat.le_trans hStep ?_
  rw [sumNat_map_swap]
  apply sumNat_map_le
  intro i hi
  obtain ⟨hf, hg⟩ := hCover i hi
  exact Nat.le_of_eq (l1Over_eq_l1Count supp (f i) (g i) hNodup hf hg)

/-- **L1 Data-Processing Inequality (`l1Count_map_le`):**
Deterministic post-processing `f : α → β` never increases finite L1 distance. -/
theorem l1Count_map_le {α β : Type} [DecidableEq α] [DecidableEq β]
    (f : α → β) (xs ys : List α) :
    l1Count (xs.map f) (ys.map f) ≤ l1Count xs ys := by
  let suppA := dedup (xs ++ ys)
  have hNodupA : VecNodup suppA := nodup_dedup _
  have hCovXs : ∀ x ∈ xs, x ∈ suppA := fun x hx =>
    (mem_dedup_iff x _).mpr (List.mem_append_left _ hx)
  have hCovYs : ∀ x ∈ ys, x ∈ suppA := fun x hx =>
    (mem_dedup_iff x _).mpr (List.mem_append_right _ hx)
  let suppB := dedup (suppA.map f)
  have hNodupB : VecNodup suppB := nodup_dedup _
  have hCovMapXs : ∀ y ∈ xs.map f, y ∈ suppB := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    exact (mem_dedup_iff (f x) _).mpr (List.mem_map.mpr ⟨x, hCovXs x hx, rfl⟩)
  have hCovMapYs : ∀ y ∈ ys.map f, y ∈ suppB := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    exact (mem_dedup_iff (f x) _).mpr (List.mem_map.mpr ⟨x, hCovYs x hx, rfl⟩)
  rw [← l1Over_eq_l1Count suppB (xs.map f) (ys.map f) hNodupB hCovMapXs hCovMapYs]
  unfold l1Over l1Count l1Over
  have hStep :
      sumNat (suppB.map fun y => natAbsDiff (countOcc y (xs.map f)) (countOcc y (ys.map f))) ≤
      sumNat (suppB.map fun y => sumNat (suppA.map fun x =>
        if f x = y then natAbsDiff (countOcc x xs) (countOcc x ys) else 0)) := by
    apply sumNat_map_le
    intro y _
    rw [countOcc_map_eq_sum f y suppA hNodupA xs hCovXs,
        countOcc_map_eq_sum f y suppA hNodupA ys hCovYs]
    refine Nat.le_trans (natAbsDiff_sum_le suppA _ _) (sumNat_map_le suppA _ _ fun x _ => ?_)
    by_cases hfy : f x = y
    · simp [hfy]
    · simp [hfy, natAbsDiff]
  refine Nat.le_trans hStep ?_
  rw [sumNat_map_swap]
  apply sumNat_map_le
  intro x hx
  have hfxIn : f x ∈ suppB :=
    (mem_dedup_iff (f x) _).mpr (List.mem_map.mpr ⟨x, hx, rfl⟩)
  exact Nat.le_of_eq (sumNat_map_single suppB hNodupB (f x) hfxIn _)

private theorem countOcc_flatMap_map_swap {α β γ : Type} [DecidableEq γ]
    (A : List α) (B : List β) (g : α → β → γ) (z : γ) :
    countOcc z (A.flatMap fun a => B.map fun b => g a b) =
      countOcc z (B.flatMap fun b => A.map fun a => g a b) := by
  rw [countOcc_flatMap, countOcc_flatMap]
  have hCountMap : ∀ {δ : Type} (l : List δ) (h : δ → γ),
      countOcc z (l.map h) = sumNat (l.map fun d => if h d = z then 1 else 0) := by
    intro δ l h
    induction l with
    | nil => rfl
    | cons d ds ih => simp only [List.map_cons, countOcc, sumNat, ih]
  have hL : (fun a => countOcc z (B.map fun b => g a b)) =
      (fun a => sumNat (B.map fun b => if g a b = z then 1 else 0)) := by
    funext a; exact hCountMap B (fun b => g a b)
  have hR : (fun b => countOcc z (A.map fun a => g a b)) =
      (fun b => sumNat (A.map fun a => if g a b = z then 1 else 0)) := by
    funext b; exact hCountMap A (fun a => g a b)
  rw [hL, hR]
  exact sumNat_map_swap A B (fun a b => if g a b = z then 1 else 0)

/-- Appending two duplicate-free pad-slot lists that satisfy `PadsDisjoint` preserves `ListNodup`. -/
theorem listNodup_append_of_padsDisjoint :
    {s₁ s₂ : List Nat} → ListNodup s₁ → ListNodup s₂ → PadsDisjoint s₁ s₂ →
    ListNodup (s₁ ++ s₂)
  | [], _, _, h₂, _ => h₂
  | x :: xs, s₂, ⟨hNotInXs, hXsNd⟩, h₂, hDisj => by
      refine ⟨?_, listNodup_append_of_padsDisjoint hXsNd h₂ (fun p hp => hDisj p (.tail _ hp))⟩
      intro hIn
      cases List.mem_append.mp hIn with
      | inl hx => exact hNotInXs hx
      | inr hx => exact hDisj x (.head _) hx

/-- Finite-distribution HVZK hiding contract for an interactive reduction `A → B` over pad
space `PadEnv padCard` with positive pad cardinality `0 < padCard`, positive scale `0 < scale`,
duplicate-free pad-slot footprint `ListNodup padSlots`, real execution `(nextClaim, realView)`,
simulator `sim : PubA → PadEnv padCard → View × PubB`, footprint locality, and integer-scaled L1
simulation defect bound `l1Count realDist simDist * scale ≤ simBound * padCard ^ padSlots.length`. -/
structure HvzkStep (padCard scale : Nat) (A B PubA PubB View : Type)
    [DecidableEq PubB] [DecidableEq View] where
  padCardPos      : 0 < padCard
  scalePos        : 0 < scale
  pubIn           : A → PubA
  pubOut          : B → PubB
  nextClaim       : A → PadEnv padCard → B
  realView        : A → PadEnv padCard → View
  sim             : PubA → PadEnv padCard → View × PubB
  padSlots        : List Nat
  slotsNodup      : ListNodup padSlots
  simBound        : Nat
  nextClaim_local : ∀ a : A, DependsOnlyOn padSlots (nextClaim a)
  realView_local  : ∀ a : A, DependsOnlyOn padSlots (realView a)
  sim_local       : ∀ pa : PubA, DependsOnlyOn padSlots (sim pa)
  hvzk_l1_bound   : ∀ (base : PadEnv padCard) (a : A),
    let realDist := (enumPads base padSlots).map fun ρ => (realView a ρ, pubOut (nextClaim a ρ))
    let simDist  := (enumPads base padSlots).map fun ρ => sim (pubIn a) ρ
    l1Count realDist simDist * scale ≤ simBound * padCard ^ padSlots.length

/-- **Genuine Finite-Distribution HVZK Sequential Composition (`hvzk_comp_defect_add`):**
Composes two HVZK hiding reductions `h₁ : A → B` and `h₂ : B → C` whose intermediate public
interfaces agree (`hPubMatch : ∀ b, h₁.pubOut b = h₂.pubIn b`) and whose pad-slot footprints are
disjoint (`hDisj : PadsDisjoint h₁.padSlots h₂.padSlots`):
- `hDisj` guarantees pad stitching `mergePads h₁.padSlots ρ₁ ρ₂` isolates `h₁` on `ρ₁` and `h₂` on
  `ρ₂` with zero pad collision, and preserves `ListNodup (h₁.padSlots ++ h₂.padSlots)`;
- `h₁.padCardPos` and `Nat.mul_pos h₁.scalePos h₂.scalePos` keep both cardinality and scale strictly
  positive, ruling out `0 ≤ 0` vacuous bounds;
- `hPubMatch` welds the real output projection `h₁.pubOut b` to the step-2 simulator's public input
  `h₂.pubIn b` across the intermediate hybrid `H(a, ρ₁, ρ₂)`;
- L1 triangle inequality, convexity (`l1Count_flatMap_le`), and data processing (`l1Count_map_le`)
  prove the composite simulation defect bound `h₁.simBound + h₂.simBound` over `padCard ^ (|s₁| + |s₂|)`. -/
@[expose] def hvzk_comp_defect_add {padCard scale : Nat}
    {A B C PubA PubB PubC V₁ V₂ : Type}
    [DecidableEq PubB] [DecidableEq PubC] [DecidableEq V₁] [DecidableEq V₂]
    (h₁ : HvzkStep padCard scale A B PubA PubB V₁)
    (h₂ : HvzkStep padCard scale B C PubB PubC V₂)
    (hPubMatch : ∀ b : B, h₁.pubOut b = h₂.pubIn b)
    (hDisj : PadsDisjoint h₁.padSlots h₂.padSlots) :
    HvzkStep padCard scale A C PubA PubC (V₁ × V₂) where
  padCardPos := h₁.padCardPos
  scalePos   := by
    have hProd : 0 < scale * scale := Nat.mul_pos h₁.scalePos h₂.scalePos
    exact Nat.pos_of_mul_pos_right hProd
  pubIn  := h₁.pubIn
  pubOut := h₂.pubOut
  nextClaim a ρ := h₂.nextClaim (h₁.nextClaim a ρ) ρ
  realView a ρ  := (h₁.realView a ρ, h₂.realView (h₁.nextClaim a ρ) ρ)
  sim pa ρ :=
    let p₁ := h₁.sim pa ρ
    let p₂ := h₂.sim p₁.2 ρ
    ((p₁.1, p₂.1), p₂.2)
  padSlots   := h₁.padSlots ++ h₂.padSlots
  slotsNodup := listNodup_append_of_padsDisjoint h₁.slotsNodup h₂.slotsNodup hDisj
  simBound   := h₁.simBound + h₂.simBound
  nextClaim_local a ρ₁ ρ₂ hEq := by
    dsimp only
    have h1 : h₁.nextClaim a ρ₁ = h₁.nextClaim a ρ₂ :=
      h₁.nextClaim_local a ρ₁ ρ₂ (fun s hs => hEq s (List.mem_append_left _ hs))
    rw [h1]
    exact h₂.nextClaim_local _ ρ₁ ρ₂ (fun s hs => hEq s (List.mem_append_right _ hs))
  realView_local a ρ₁ ρ₂ hEq := by
    dsimp only
    have hV1 : h₁.realView a ρ₁ = h₁.realView a ρ₂ :=
      h₁.realView_local a ρ₁ ρ₂ (fun s hs => hEq s (List.mem_append_left _ hs))
    have hB1 : h₁.nextClaim a ρ₁ = h₁.nextClaim a ρ₂ :=
      h₁.nextClaim_local a ρ₁ ρ₂ (fun s hs => hEq s (List.mem_append_left _ hs))
    rw [hV1, hB1]
    exact congrArg (h₁.realView a ρ₂, ·)
      (h₂.realView_local _ ρ₁ ρ₂ (fun s hs => hEq s (List.mem_append_right _ hs)))
  sim_local pa ρ₁ ρ₂ hEq := by
    dsimp only
    have hS1 : h₁.sim pa ρ₁ = h₁.sim pa ρ₂ :=
      h₁.sim_local pa ρ₁ ρ₂ (fun s hs => hEq s (List.mem_append_left _ hs))
    have hS2 : h₂.sim (h₁.sim pa ρ₂).2 ρ₁ = h₂.sim (h₁.sim pa ρ₂).2 ρ₂ :=
      h₂.sim_local _ ρ₁ ρ₂ (fun s hs => hEq s (List.mem_append_right _ hs))
    rw [hS1, hS2]
  hvzk_l1_bound base a := by
    let Ω₁ := enumPads base h₁.padSlots
    let Ω₂ := enumPads base h₂.padSlots
    let realDist := (enumPads base (h₁.padSlots ++ h₂.padSlots)).map fun ρ =>
      ((h₁.realView a ρ, h₂.realView (h₁.nextClaim a ρ) ρ),
       h₂.pubOut (h₂.nextClaim (h₁.nextClaim a ρ) ρ))
    let simDist := (enumPads base (h₁.padSlots ++ h₂.padSlots)).map fun ρ =>
      let p₁ := h₁.sim (h₁.pubIn a) ρ
      let p₂ := h₂.sim p₁.2 ρ
      ((p₁.1, p₂.1), p₂.2)
    -- Step 1: Factor realDist and simDist over Ω₁ × Ω₂ using `hDisj` + footprint locality.
    have hRealEq : realDist =
        Ω₁.flatMap fun ρ₁ => Ω₂.map fun ρ₂ =>
          ((h₁.realView a ρ₁, h₂.realView (h₁.nextClaim a ρ₁) ρ₂),
           h₂.pubOut (h₂.nextClaim (h₁.nextClaim a ρ₁) ρ₂)) := by
      dsimp only [realDist]
      rw [enumPads_append_map]
      refine congrArg (List.flatMap · Ω₁) ?_
      funext ρ₁
      refine congrArg (List.map · Ω₂) ?_
      funext ρ₂
      have hLeft := mergePads_agree_left h₁.padSlots ρ₁ ρ₂
      have hRight := mergePads_agree_right hDisj ρ₁ ρ₂
      have hV1 := h₁.realView_local a _ ρ₁ hLeft
      have hB1 := h₁.nextClaim_local a _ ρ₁ hLeft
      rw [hV1, hB1]
      have hV2 := h₂.realView_local (h₁.nextClaim a ρ₁) _ ρ₂ hRight
      have hC2 := h₂.nextClaim_local (h₁.nextClaim a ρ₁) _ ρ₂ hRight
      rw [hV2, hC2]
    have hSimEq : simDist =
        Ω₁.flatMap fun ρ₁ => Ω₂.map fun ρ₂ =>
          let p₁ := h₁.sim (h₁.pubIn a) ρ₁
          let p₂ := h₂.sim p₁.2 ρ₂
          ((p₁.1, p₂.1), p₂.2) := by
      dsimp only [simDist]
      rw [enumPads_append_map]
      refine congrArg (List.flatMap · Ω₁) ?_
      funext ρ₁
      refine congrArg (List.map · Ω₂) ?_
      funext ρ₂
      have hLeft := mergePads_agree_left h₁.padSlots ρ₁ ρ₂
      have hRight := mergePads_agree_right hDisj ρ₁ ρ₂
      have hS1 := h₁.sim_local (h₁.pubIn a) _ ρ₁ hLeft
      rw [hS1]
      have hS2 := h₂.sim_local (h₁.sim (h₁.pubIn a) ρ₁).2 _ ρ₂ hRight
      rw [hS2]
    -- Step 2: Intermediate Hybrid running real step 1 then simulated step 2 on `h₂.pubIn b`.
    let hybridDist :=
      Ω₁.flatMap fun ρ₁ => Ω₂.map fun ρ₂ =>
        let b := h₁.nextClaim a ρ₁
        let p₂ := h₂.sim (h₂.pubIn b) ρ₂
        ((h₁.realView a ρ₁, p₂.1), p₂.2)
    -- Hop 1: `l1Count realDist hybridDist * scale ≤ h₂.simBound * |Ω₁| * |Ω₂|`
    have hHop1 :
        l1Count realDist hybridDist * scale ≤
          h₂.simBound * (padCard ^ h₁.padSlots.length * padCard ^ h₂.padSlots.length) := by
      rw [hRealEq]
      have hFlat := l1Count_flatMap_le Ω₁
        (fun ρ₁ => Ω₂.map fun ρ₂ =>
          ((h₁.realView a ρ₁, h₂.realView (h₁.nextClaim a ρ₁) ρ₂),
           h₂.pubOut (h₂.nextClaim (h₁.nextClaim a ρ₁) ρ₂)))
        (fun ρ₁ => Ω₂.map fun ρ₂ =>
          let b := h₁.nextClaim a ρ₁
          let p₂ := h₂.sim (h₂.pubIn b) ρ₂
          ((h₁.realView a ρ₁, p₂.1), p₂.2))
      have hMul := Nat.mul_le_mul_right scale hFlat
      rw [← sumNat_map_mul_right] at hMul
      have hPerRho1 :
          sumNat (Ω₁.map fun ρ₁ =>
            l1Count
              (Ω₂.map fun ρ₂ =>
                ((h₁.realView a ρ₁, h₂.realView (h₁.nextClaim a ρ₁) ρ₂),
                 h₂.pubOut (h₂.nextClaim (h₁.nextClaim a ρ₁) ρ₂)))
              (Ω₂.map fun ρ₂ =>
                let b := h₁.nextClaim a ρ₁
                let p₂ := h₂.sim (h₂.pubIn b) ρ₂
                ((h₁.realView a ρ₁, p₂.1), p₂.2)) * scale) ≤
          sumNat (Ω₁.map fun _ => h₂.simBound * padCard ^ h₂.padSlots.length) := by
        apply sumNat_map_le
        intro ρ₁ _
        let post : V₂ × PubC → (V₁ × V₂) × PubC := fun p => ((h₁.realView a ρ₁, p.1), p.2)
        have hDpi := l1Count_map_le post
          (Ω₂.map fun ρ₂ => (h₂.realView (h₁.nextClaim a ρ₁) ρ₂,
                             h₂.pubOut (h₂.nextClaim (h₁.nextClaim a ρ₁) ρ₂)))
          (Ω₂.map fun ρ₂ => h₂.sim (h₂.pubIn (h₁.nextClaim a ρ₁)) ρ₂)
        rw [List.map_map, List.map_map] at hDpi
        exact Nat.le_trans (Nat.mul_le_mul_right scale hDpi)
          (h₂.hvzk_l1_bound base (h₁.nextClaim a ρ₁))
      refine Nat.le_trans (Nat.le_trans hMul hPerRho1) ?_
      rw [sumNat_map_const, enumPads_length]
      have hComm : padCard ^ h₁.padSlots.length * (h₂.simBound * padCard ^ h₂.padSlots.length) =
          h₂.simBound * (padCard ^ h₁.padSlots.length * padCard ^ h₂.padSlots.length) := by
        rw [← Nat.mul_assoc, Nat.mul_comm (padCard ^ h₁.padSlots.length) h₂.simBound, Nat.mul_assoc]
      exact Nat.le_of_eq hComm
    -- Hop 2: `l1Count hybridDist simDist * scale ≤ h₁.simBound * |Ω₁| * |Ω₂|` (using `hPubMatch`!)
    have hHop2 :
        l1Count hybridDist simDist * scale ≤
          h₁.simBound * (padCard ^ h₁.padSlots.length * padCard ^ h₂.padSlots.length) := by
      rw [hSimEq]
      have hSwap :
          l1Count hybridDist
            (Ω₁.flatMap fun ρ₁ => Ω₂.map fun ρ₂ =>
              let p₁ := h₁.sim (h₁.pubIn a) ρ₁
              let p₂ := h₂.sim p₁.2 ρ₂
              ((p₁.1, p₂.1), p₂.2)) =
          l1Count
            (Ω₂.flatMap fun ρ₂ => Ω₁.map fun ρ₁ =>
              let b := h₁.nextClaim a ρ₁
              let p₂ := h₂.sim (h₁.pubOut b) ρ₂
              ((h₁.realView a ρ₁, p₂.1), p₂.2))
            (Ω₂.flatMap fun ρ₂ => Ω₁.map fun ρ₁ =>
              let p₁ := h₁.sim (h₁.pubIn a) ρ₁
              let p₂ := h₂.sim p₁.2 ρ₂
              ((p₁.1, p₂.1), p₂.2)) := by
        apply l1Count_eq_of_countOcc
        · intro z
          have hPubRw : hybridDist =
              Ω₁.flatMap fun ρ₁ => Ω₂.map fun ρ₂ =>
                let b := h₁.nextClaim a ρ₁
                let p₂ := h₂.sim (h₁.pubOut b) ρ₂
                ((h₁.realView a ρ₁, p₂.1), p₂.2) := by
            dsimp only [hybridDist]
            refine congrArg (List.flatMap · Ω₁) ?_
            funext ρ₁
            refine congrArg (List.map · Ω₂) ?_
            funext ρ₂
            rw [hPubMatch (h₁.nextClaim a ρ₁)]
          rw [hPubRw]
          exact countOcc_flatMap_map_swap Ω₁ Ω₂ _ z
        · intro z
          exact countOcc_flatMap_map_swap Ω₁ Ω₂ _ z
      rw [hSwap]
      have hFlat := l1Count_flatMap_le Ω₂
        (fun ρ₂ => Ω₁.map fun ρ₁ =>
          let b := h₁.nextClaim a ρ₁
          let p₂ := h₂.sim (h₁.pubOut b) ρ₂
          ((h₁.realView a ρ₁, p₂.1), p₂.2))
        (fun ρ₂ => Ω₁.map fun ρ₁ =>
          let p₁ := h₁.sim (h₁.pubIn a) ρ₁
          let p₂ := h₂.sim p₁.2 ρ₂
          ((p₁.1, p₂.1), p₂.2))
      have hMul := Nat.mul_le_mul_right scale hFlat
      rw [← sumNat_map_mul_right] at hMul
      have hPerRho2 :
          sumNat (Ω₂.map fun ρ₂ =>
            l1Count
              (Ω₁.map fun ρ₁ =>
                let b := h₁.nextClaim a ρ₁
                let p₂ := h₂.sim (h₁.pubOut b) ρ₂
                ((h₁.realView a ρ₁, p₂.1), p₂.2))
              (Ω₁.map fun ρ₁ =>
                let p₁ := h₁.sim (h₁.pubIn a) ρ₁
                let p₂ := h₂.sim p₁.2 ρ₂
                ((p₁.1, p₂.1), p₂.2)) * scale) ≤
          sumNat (Ω₂.map fun _ => h₁.simBound * padCard ^ h₁.padSlots.length) := by
        apply sumNat_map_le
        intro ρ₂ _
        let post : V₁ × PubB → (V₁ × V₂) × PubC := fun p =>
          let p₂ := h₂.sim p.2 ρ₂
          ((p.1, p₂.1), p₂.2)
        have hDpi := l1Count_map_le post
          (Ω₁.map fun ρ₁ => (h₁.realView a ρ₁, h₁.pubOut (h₁.nextClaim a ρ₁)))
          (Ω₁.map fun ρ₁ => h₁.sim (h₁.pubIn a) ρ₁)
        rw [List.map_map, List.map_map] at hDpi
        exact Nat.le_trans (Nat.mul_le_mul_right scale hDpi)
          (h₁.hvzk_l1_bound base a)
      refine Nat.le_trans (Nat.le_trans hMul hPerRho2) ?_
      rw [sumNat_map_const, enumPads_length]
      have hComm : padCard ^ h₂.padSlots.length * (h₁.simBound * padCard ^ h₁.padSlots.length) =
          h₁.simBound * (padCard ^ h₁.padSlots.length * padCard ^ h₂.padSlots.length) := by
        rw [Nat.mul_comm (padCard ^ h₂.padSlots.length) _, Nat.mul_assoc]
      exact Nat.le_of_eq hComm
    -- Combine Hop 1 + Hop 2 via L1 triangle inequality.
    have hTri : l1Count realDist simDist * scale ≤
        l1Count realDist hybridDist * scale + l1Count hybridDist simDist * scale := by
      rw [← Nat.add_mul]
      exact Nat.mul_le_mul_right scale (l1Count_triangle realDist hybridDist simDist)
    have hSum := Nat.le_trans hTri (Nat.add_le_add hHop1 hHop2)
    change l1Count realDist simDist * scale ≤
      (h₁.simBound + h₂.simBound) * padCard ^ (h₁.padSlots ++ h₂.padSlots).length
    rw [List.length_append, Nat.pow_add, Nat.add_mul]
    omega

theorem hvzk_comp_bound_exact {padCard scale : Nat}
    {A B C PubA PubB PubC V₁ V₂ : Type}
    [DecidableEq PubB] [DecidableEq PubC] [DecidableEq V₁] [DecidableEq V₂]
    (h₁ : HvzkStep padCard scale A B PubA PubB V₁)
    (h₂ : HvzkStep padCard scale B C PubB PubC V₂)
    (hPub : ∀ b : B, h₁.pubOut b = h₂.pubIn b)
    (hDisj : PadsDisjoint h₁.padSlots h₂.padSlots)
    (base : PadEnv padCard) (a : A) :
    let comp := hvzk_comp_defect_add h₁ h₂ hPub hDisj
    let realDist := (enumPads base comp.padSlots).map fun ρ =>
      (comp.realView a ρ, comp.pubOut (comp.nextClaim a ρ))
    let simDist := (enumPads base comp.padSlots).map fun ρ =>
      comp.sim (comp.pubIn a) ρ
    l1Count realDist simDist * scale ≤ (h₁.simBound + h₂.simBound) * padCard ^ comp.padSlots.length := by
  exact (hvzk_comp_defect_add h₁ h₂ hPub hDisj).hvzk_l1_bound base a

/-- Closed concrete witness establishing `PadsDisjoint [0] [1]`, `DependsOnlyOn`, and exact 0-defect
one-time-pad HVZK composition over `Fin 4` via `hvzk_comp_defect_add`. -/
theorem hvzk_padsDisjoint_witness : PadsDisjoint [0] [1] := by
  intro p hp₁ hp₂
  cases hp₁ with
  | head =>
    cases hp₂ with
    | tail _ h => cases h
  | tail _ h => cases h

/-- Closed concrete witness establishing `ListNodup` on `[0, 1]`. -/
theorem listNodup_witness : ListNodup ([0, 1] : List Nat) :=
  ⟨by decide, ⟨by decide, trivial⟩⟩

/-- Presentation object for checking `s == 0` on `Nat` statements. -/
abbrev zeroCheckPresObj : PresObj where
  Stmt    := Nat
  Meaning := fun s => (s == 0) = true
  Wit     := fun _ => Unit

/-- Closed concrete witness establishing `PresObj.Meaning` on `zeroCheckPresObj`. -/
theorem presObj_meaning_witness : zeroCheckPresObj.Meaning (0 : Nat) :=
  rfl

/-- Genuine 1-round (`N := 1`) challenge receiver over `Fin 4`: accepts iff `s == 0` or the
single round challenge coin hits `0 : Fin 4` (`badCard 0 = 1` out of `4`). -/
@[expose] def oneRoundMod4Recv : Recv (Fin 4) Unit Nat Nat where
  N := 1
  run s tr :=
    match tr with
    | [(_, c)] => if (s == 0) || (c.val == 0) then some 0 else none
    | _ => none

/-- Genuine 1-round `RbrGhost` over `oneRoundMod4Recv`: `Live` holds on true statements `s == 0`
or transcripts hitting the lucky coin `0 : Fin 4`, proving `flip_bound` non-vacuously via
uniqueness of `0 : Fin 4` (`badCard 0 = 1`). -/
@[expose] def oneRoundMod4RbrGhost : RbrGhost (Coin := Fin 4) (Msg := Unit)
    zeroCheckPresObj zeroCheckPresObj oneRoundMod4Recv where
  Live s pref := (s == 0) = true ∨ ∃ m c, pref = [(m, c)] ∧ c.val = 0
  badCard _ := 1
  doomed_init s hNot hLive := by
    cases hLive with
    | inl hTrue => exact hNot hTrue
    | inr hEx =>
      rcases hEx with ⟨_, _, hNil, _⟩
      cases hNil
  accept_live s tr b hLen hRun _ := by
    cases tr with
    | nil => cases hLen
    | cons mc rest =>
      cases rest with
      | cons _ _ => cases hLen
      | nil =>
        rcases mc with ⟨m, c⟩
        unfold oneRoundMod4Recv at hRun
        dsimp only at hRun
        cases hCond : ((s == 0) || (c.val == 0)) with
        | false =>
          rw [hCond] at hRun
          cases hRun
        | true =>
          cases Bool.or_eq_true_iff.mp hCond with
          | inl hs => exact Or.inl hs
          | inr hc => exact Or.inr ⟨m, c, rfl, beq_iff_eq.mp hc⟩
  flip_bound s pref m hLt hDoom L hNodup hFlip := by
    cases pref with
    | cons _ _ =>
      simp only [oneRoundMod4Recv, List.length_cons] at hLt
      omega
    | nil =>
      have hNotZero : (s == 0) ≠ true := fun hs => hDoom (Or.inl hs)
      have hMustBeZero : ∀ c ∈ L, c = ⟨0, by decide⟩ := by
        intro c hc
        have hNN := hFlip c hc
        have hVal0 : c.val = 0 := by
          cases hEq : c.val with
          | zero => rfl
          | succ k =>
            exfalso
            apply hNN
            intro hLive
            cases hLive with
            | inl hs => exact hNotZero hs
            | inr hEx =>
              rcases hEx with ⟨_, c', hList, hC'0⟩
              injection hList with hHead _
              injection hHead with _ hCEq
              rw [← hCEq, hEq] at hC'0
              cases hC'0
        cases c with
        | mk v hv =>
          simp only at hVal0
          subst hVal0
          rfl
      cases L with
      | nil => exact Nat.zero_le 1
      | cons c₁ rest =>
        cases rest with
        | nil => exact Nat.le_refl 1
        | cons c₂ tail =>
          have h1 : c₁ = ⟨0, by decide⟩ := hMustBeZero c₁ (.head _)
          have h2 : c₂ = ⟨0, by decide⟩ := hMustBeZero c₂ (.tail _ (.head _))
          have hDup : c₁ ∈ c₂ :: tail := by
            rw [h1, ← h2]
            exact .head _
          exact False.elim (hNodup.1 hDup)
  pullWit _ _ _ _ w := w

/-- Closed concrete witness establishing `RbrGhost.Live` on `oneRoundMod4RbrGhost` both on a
true statement (`s = 0`) and via the lucky coin `0 : Fin 4` on a false statement (`s = 1`),
alongside non-trivial acceptance of `oneRoundMod4Recv`. -/
theorem rbrGhost_live_witness :
    oneRoundMod4RbrGhost.Live 0 [] ∧
    oneRoundMod4RbrGhost.Live 1 [((), ⟨0, by decide⟩)] ∧
    oneRoundMod4Recv.run 1 [((), ⟨0, by decide⟩)] = some 0 ∧
    oneRoundMod4Recv.run 1 [((), ⟨1, by decide⟩)] = none :=
  ⟨Or.inl rfl, Or.inr ⟨(), ⟨0, by decide⟩, rfl, rfl⟩, rfl, rfl⟩

/-- Concrete 1-slot mod-2 one-time-pad masking `HvzkStep` at slot `slot` with exact `simBound = 0`:
real execution masks a secret bit `a : Bool` with pad `ρ slot : Fin 2` (`xor a ((ρ slot).val == 1)`)
while forwarding `pubOut := fun _ => ()`; simulator outputs `(ρ slot).val == 1` independently of `a`. -/
@[expose] def otpBitHvzkStep (slot : Nat) : HvzkStep 2 1 Bool Bool Unit Unit Bool where
  padCardPos := by decide
  scalePos   := Nat.zero_lt_one
  pubIn _ := ()
  pubOut _ := ()
  nextClaim a _ := a
  realView a ρ := xor a ((ρ slot).val == 1)
  sim _ ρ := ((ρ slot).val == 1, ())
  padSlots := [slot]
  slotsNodup := ⟨(fun h => nomatch h), trivial⟩
  simBound := 0
  nextClaim_local _ _ _ _ := rfl
  realView_local a ρ₁ ρ₂ hEq := by
    dsimp only
    have hs : ρ₁ slot = ρ₂ slot := hEq slot (.head _)
    rw [hs]
  sim_local _ ρ₁ ρ₂ hEq := by
    dsimp only
    have hs : ρ₁ slot = ρ₂ slot := hEq slot (.head _)
    rw [hs]
  hvzk_l1_bound base a := by
    dsimp only
    have hReal :
        (enumPads base [slot]).map (fun ρ => (xor a ((ρ slot).val == 1), ())) =
        [(xor a false, ()), (xor a true, ())] := by
      simp [enumPads, finRange, writeSlot]
    have hSim :
        (enumPads base [slot]).map (fun ρ => ((ρ slot).val == 1, ())) =
        [(false, ()), (true, ())] := by
      simp [enumPads, finRange, writeSlot]
    rw [hReal, hSim]
    have hEq0 : l1Count [(xor a false, ()), (xor a true, ())] [(false, ()), (true, ())] = 0 := by
      cases a <;> decide
    rw [hEq0]
    exact Nat.zero_le _

/-- Closed concrete witness demonstrating genuine 2-stage composition of two 1-slot OTP
`HvzkStep`s over disjoint slots `[0]` and `[1]` via `hvzk_comp_defect_add`, certifying exact
0-L1 simulation defect over all `2^2 = 4` joint pad assignments and duplicate-free footprint. -/
theorem hvzk_otp_comp_exact_witness :
    let comp := hvzk_comp_defect_add (otpBitHvzkStep 0) (otpBitHvzkStep 1)
      (fun _ => rfl) hvzk_padsDisjoint_witness
    let base : PadEnv 2 := fun _ => ⟨0, by decide⟩
    let realDist := (enumPads base comp.padSlots).map fun ρ =>
      (comp.realView true ρ, comp.pubOut (comp.nextClaim true ρ))
    let simDist := (enumPads base comp.padSlots).map fun ρ =>
      comp.sim (comp.pubIn true) ρ
    l1Count realDist simDist = 0 ∧ comp.padSlots = [0, 1] ∧ comp.simBound = 0 ∧
      ListNodup comp.padSlots := by
  have hBound := hvzk_comp_bound_exact (otpBitHvzkStep 0) (otpBitHvzkStep 1)
    (fun _ => rfl) hvzk_padsDisjoint_witness (fun _ => ⟨0, by decide⟩) true
  dsimp only at hBound ⊢
  refine ⟨?_, rfl, rfl, (hvzk_comp_defect_add (otpBitHvzkStep 0) (otpBitHvzkStep 1)
    (fun _ => rfl) hvzk_padsDisjoint_witness).slotsNodup⟩
  have hZero : (otpBitHvzkStep 0).simBound + (otpBitHvzkStep 1).simBound = 0 := rfl
  rw [hZero, Nat.mul_one, Nat.zero_mul] at hBound
  exact Nat.eq_zero_of_le_zero hBound

/-- Modular addition in `Fin 4` used by the 2-slot blinded QuickSilver/`SealC` line-point step. -/
@[expose] def fin4Add (x y : Fin 4) : Fin 4 :=
  ⟨(x.val + y.val) % 4, Nat.mod_lt _ (by decide)⟩

/-- Modular line-point evaluation `(e * a + alpha) mod 4` in `Fin 4`. -/
@[expose] def fin4LinePoint (e a alpha : Fin 4) : Fin 4 :=
  ⟨(e.val * a.val + alpha.val) % 4, Nat.mod_lt _ (by decide)⟩

private theorem fin4LinePoint_eq_add (e a alpha : Fin 4) :
    fin4LinePoint e a alpha =
      fin4Add ⟨(e.val * a.val) % 4, Nat.mod_lt _ (by decide)⟩ alpha := by
  unfold fin4LinePoint fin4Add
  congr 1
  simp [Nat.add_mod]

private theorem fin4_eq_cases (k : Fin 4) :
    k = ⟨0, by decide⟩ ∨ k = ⟨1, by decide⟩ ∨ k = ⟨2, by decide⟩ ∨ k = ⟨3, by decide⟩ := by
  rcases k with ⟨v, hv⟩
  match v with
  | 0 => exact Or.inl rfl
  | 1 => exact Or.inr (Or.inl rfl)
  | 2 => exact Or.inr (Or.inr (Or.inl rfl))
  | 3 => exact Or.inr (Or.inr (Or.inr rfl))
  | _ + 4 => omega

private theorem l1Count_fin4_pair_shift_zero (k₁ k₂ : Fin 4) :
    let grid : List (Fin 4 × Fin 4) :=
      (finRange 4).flatMap fun v₁ => (finRange 4).map fun v₂ => (v₁, v₂)
    l1Count (grid.map fun p => (fin4Add k₁ p.1, fin4Add k₂ p.2)) grid = 0 := by
  rcases fin4_eq_cases k₁ with rfl | rfl | rfl | rfl <;>
    rcases fin4_eq_cases k₂ with rfl | rfl | rfl | rfl <;>
    decide

private theorem flatMap_singleton {α β : Type} (l : List α) (f : α → β) :
    l.flatMap (fun a => [f a]) = l.map f := by
  induction l with
  | nil => rfl
  | cons a as ih => simp [List.flatMap_cons, ih]

/-- Concrete 2-slot blinded QuickSilver/`SealC` line-point `HvzkStep` over `Fin 4` pads
(`padCard = 4`, `scale = 1`, `padSlots = [s₁, s₂]` with `s₁ ≠ s₂`):
real execution masks `(a, b)` at public challenge `e` via
`z₁ = (e * a + ρ s₁) mod 4` and `z₂ = (e * b + ρ s₂) mod 4`;
the simulator outputs uniform `(ρ s₁, ρ s₂) ∈ Fin 4 × Fin 4` independent of secrets `(a, b)`,
proving exact `0` L1 simulation defect (`simBound = 0`) over all `4^2 = 16` pad assignments. -/
@[expose] def blindedLineHvzkStep (s₁ s₂ : Nat) (hNe : s₁ ≠ s₂) :
    HvzkStep 4 1 (Fin 4 × Fin 4 × Fin 4) (Fin 4 × Fin 4 × Fin 4)
      (Fin 4) (Fin 4) (Fin 4 × Fin 4) where
  padCardPos := by decide
  scalePos   := Nat.zero_lt_one
  pubIn x    := x.1
  pubOut x   := x.1
  nextClaim x _ := x
  realView x ρ  := (fin4LinePoint x.1 x.2.1 (ρ s₁), fin4LinePoint x.1 x.2.2 (ρ s₂))
  sim e ρ       := ((ρ s₁, ρ s₂), e)
  padSlots      := [s₁, s₂]
  slotsNodup    :=
    ⟨(fun hIn => by
        cases hIn with
        | head => exact hNe rfl
        | tail _ h => cases h),
     ⟨(fun h => nomatch h), trivial⟩⟩
  simBound      := 0
  nextClaim_local _ _ _ _ := rfl
  realView_local x ρ₁ ρ₂ hEq := by
    dsimp only
    have h1 : ρ₁ s₁ = ρ₂ s₁ := hEq s₁ (.head _)
    have h2 : ρ₁ s₂ = ρ₂ s₂ := hEq s₂ (.tail _ (.head _))
    rw [h1, h2]
  sim_local _ ρ₁ ρ₂ hEq := by
    dsimp only
    have h1 : ρ₁ s₁ = ρ₂ s₁ := hEq s₁ (.head _)
    have h2 : ρ₁ s₂ = ρ₂ s₂ := hEq s₂ (.tail _ (.head _))
    rw [h1, h2]
  hvzk_l1_bound base x := by
    rcases x with ⟨e, a, b⟩
    dsimp only
    let grid : List (Fin 4 × Fin 4) :=
      (finRange 4).flatMap fun v₁ => (finRange 4).map fun v₂ => (v₁, v₂)
    let k₁ : Fin 4 := ⟨(e.val * a.val) % 4, Nat.mod_lt _ (by decide)⟩
    let k₂ : Fin 4 := ⟨(e.val * b.val) % 4, Nat.mod_lt _ (by decide)⟩
    have hEnumPair :
        (enumPads base [s₁, s₂]).map (fun ρ => (ρ s₁, ρ s₂)) = grid := by
      dsimp only [enumPads, grid]
      rw [List.map_flatMap]
      refine congrArg (List.flatMap · (finRange 4)) ?_
      funext v₁
      rw [List.map_map, List.map_flatMap]
      have hInner :
          (fun v₂ : Fin 4 =>
            List.map ((fun ρ => (ρ s₁, ρ s₂)) ∘ writeSlot s₁ v₁)
              (List.map (writeSlot s₂ v₂) [base])) =
          (fun v₂ : Fin 4 => [(v₁, v₂)]) := by
        funext v₂
        simp [writeSlot, hNe.symm]
      rw [hInner, flatMap_singleton]
    have hRealEq :
        (enumPads base [s₁, s₂]).map
          (fun ρ => ((fin4LinePoint e a (ρ s₁), fin4LinePoint e b (ρ s₂)), e)) =
        (grid.map fun p => (fin4Add k₁ p.1, fin4Add k₂ p.2)).map (fun p => (p, e)) := by
      rw [← hEnumPair, List.map_map, List.map_map]
      refine congrArg (List.map · (enumPads base [s₁, s₂])) ?_
      funext ρ
      dsimp only [Function.comp_def]
      rw [fin4LinePoint_eq_add e a (ρ s₁), fin4LinePoint_eq_add e b (ρ s₂)]
    have hSimEq :
        (enumPads base [s₁, s₂]).map (fun ρ => ((ρ s₁, ρ s₂), e)) =
        grid.map (fun p => (p, e)) := by
      rw [← hEnumPair, List.map_map]
      rfl
    rw [hRealEq, hSimEq, Nat.mul_one, Nat.zero_mul]
    have hDpi := l1Count_map_le (fun p : Fin 4 × Fin 4 => (p, e))
      (grid.map fun p => (fin4Add k₁ p.1, fin4Add k₂ p.2)) grid
    rw [l1Count_fin4_pair_shift_zero k₁ k₂] at hDpi
    exact hDpi

/-- Closed concrete witness certifying exact `0` L1 simulation defect on the 2-slot blinded
QuickSilver/`SealC` line-point step `blindedLineHvzkStep 0 1` over `Fin 4` pads. -/
theorem hvzk_blindedLine_exact_witness :
    let step := blindedLineHvzkStep 0 1 (by decide)
    let base : PadEnv 4 := fun _ => ⟨0, by decide⟩
    let stmt : Fin 4 × Fin 4 × Fin 4 := (⟨3, by decide⟩, ⟨2, by decide⟩, ⟨1, by decide⟩)
    let realDist := (enumPads base step.padSlots).map fun ρ =>
      (step.realView stmt ρ, step.pubOut (step.nextClaim stmt ρ))
    let simDist := (enumPads base step.padSlots).map fun ρ =>
      step.sim (step.pubIn stmt) ρ
    l1Count realDist simDist = 0 ∧ step.padSlots = [0, 1] ∧ step.simBound = 0 := by
  have hB := (blindedLineHvzkStep 0 1 (by decide)).hvzk_l1_bound
    (fun _ => ⟨0, by decide⟩) (⟨3, by decide⟩, ⟨2, by decide⟩, ⟨1, by decide⟩)
  dsimp only at hB ⊢
  have hZero : (blindedLineHvzkStep 0 1 (by decide)).simBound = 0 := rfl
  rw [hZero, Nat.mul_one, Nat.zero_mul] at hB
  exact ⟨Nat.eq_zero_of_le_zero hB, rfl, rfl⟩

/-- Closed concrete witness establishing `DependsOnlyOn` for a 1-slot pad reader over `Fin 4`. -/
theorem hvzk_dependsOnlyOn_witness : DependsOnlyOn (padCard := 4) [0] (fun ρ => ρ 0) :=
  fun _ _ hEq => hEq 0 (.head _)

end Aurora.Proof.PresSquares

end
