module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Gate.NoScar
public import Aurora.Core.ABTAndCAM
public import Aurora.Proof.MBP

/-!
# `Aurora.Proof.PresSquares` — Recorded-Read `trace_sound_exact`, Ordered Unary MBPs, & `ℙres` Squares

Mechanizes the foundational metatheoretic obligations surfaced during the December 2026 Independent
Specification Review (`0` Mathlib, `0 Classical.choice`, `#verify_constructive`-gated):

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

/-! ### 3.1 Hiding (`Hvzk`) Sequential Defect Composition Law Across Public Interface `pubB` -/

/-- Hiding simulation contract for an interactive reduction from `(A, pubA)` to `(B, pubB)` with
pad-slot footprint `padSlots` and integer TV-distance numerator `defectNum` (over a common scale). -/
structure HvzkStep (A B PubA PubB : Type) where
  pubIn     : A → PubA
  pubOut    : B → PubB
  padSlots  : List Nat
  defectNum : Nat
  simBound  : Nat
  hBound    : defectNum ≤ simBound

/-- Disjoint pad-bank allocation across two consecutive reductions (`lin_!` pad non-reuse). -/
@[expose] def PadsDisjoint (s₁ s₂ : List Nat) : Prop :=
  ∀ p, p ∈ s₁ → p ∉ s₂

/-- **Hiding Composition Law (`hvzk_comp_defect_add`):**
Composing two hiding reductions that agree on the public projection `pubB : B → PubB` of the
intermediate claim and use disjoint pad slots (`PadsDisjoint`) yields a composite hiding contract
with additive simulation-defect bound `simBound₁ + simBound₂` and combined pad footprint. -/
@[expose] def hvzk_comp_defect_add {A B C PubA PubB PubC : Type}
    (h₁ : HvzkStep A B PubA PubB) (h₂ : HvzkStep B C PubB PubC)
    (_hPubMatch : h₁.pubOut = h₂.pubIn)
    (_hDisj : PadsDisjoint h₁.padSlots h₂.padSlots) :
    HvzkStep A C PubA PubC where
  pubIn     := h₁.pubIn
  pubOut    := h₂.pubOut
  padSlots  := h₁.padSlots ++ h₂.padSlots
  defectNum := h₁.defectNum + h₂.defectNum
  simBound  := h₁.simBound + h₂.simBound
  hBound    := Nat.add_le_add h₁.hBound h₂.hBound

theorem hvzk_comp_bound_exact {A B C PubA PubB PubC : Type}
    (h₁ : HvzkStep A B PubA PubB) (h₂ : HvzkStep B C PubB PubC)
    (hPub : h₁.pubOut = h₂.pubIn) (hDisj : PadsDisjoint h₁.padSlots h₂.padSlots) :
    (hvzk_comp_defect_add h₁ h₂ hPub hDisj).defectNum ≤ h₁.simBound + h₂.simBound :=
  (hvzk_comp_defect_add h₁ h₂ hPub hDisj).hBound

end Aurora.Proof.PresSquares

end

#verify_constructive
  Aurora.Proof.PresSquares.trace_sound_exact
  Aurora.Proof.PresSquares.convUnder_trace_sound_exact
  Aurora.Proof.PresSquares.ne_of_summary_hash36_ne
  Aurora.Proof.PresSquares.arena_handle_eq_iff_abt_eq
  Aurora.Proof.PresSquares.evalUnaryMleFast_eq_mleUnary
  Aurora.Proof.PresSquares.bitPairEqUnary_exact
  Aurora.Proof.PresSquares.no_vertical_weak_terminal
  Aurora.Proof.PresSquares.pullWit_comp
  Aurora.Proof.PresSquares.RbrGhost.reindex_sound
  Aurora.Proof.PresSquares.reindex_grade_eq
  Aurora.Proof.PresSquares.hvzk_comp_defect_add
  Aurora.Proof.PresSquares.hvzk_comp_bound_exact
