module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Prelude.SparseFold
public import Aurora.Meta.StageAffine

/-!
# Quadratic forms, output hubs and cut assignment

The first-order arithmetic layer supplies affine forms, concrete
coalescing and a degree validator. Higher-order staging and contextual
quotation use these through the public staging interface.
-/

public section

namespace Aurora.Meta.Stage

open Aurora.Core
open Aurora.Core.Umem
open Aurora.Core.Syntax
open Aurora.Proof.MBP

@[expose] def iterateN {α : Type} : Nat → (α → α) → α → α
  | 0, _, x => x
  | n + 1, f, x => f (iterateN n f x)

/-! ## Degree-two polynomials and output hubs -/

/-- Sparse quadratic monomial term $q \cdot x_i \cdot x_j$ in a degree-2 virtual polynomial. -/
structure QuadTerm (R : Type) where
  coeff : R
  idxL  : Nat
  idxR  : Nat
  deriving DecidableEq, Repr

/-- Degree-2 virtualized quadratic-plus-affine polynomial
$c_0 + \sum_{i < m} c_i x_i + \sum_k q_k x_{i_k} x_{j_k}$ over `CommRingModel R`,
committing $\downarrow^+$ cells *above* affine sums of products rather than per multiplication. -/
structure QuadAffForm (R : Type) (m : Nat) where
  affPart   : AffForm R m
  quadTerms : List (QuadTerm R)
  deriving DecidableEq, Repr

namespace QuadAffForm

@[expose] def evalQuad {R : Type} (C : CommRingModel R) (env : Nat → R) :
    List (QuadTerm R) → R
  | [] => C.zero
  | t :: rest => C.add (C.mul t.coeff (C.mul (env t.idxL) (env t.idxR))) (evalQuad C env rest)

@[expose] def eval {R : Type} (C : CommRingModel R) {m : Nat}
    (env : Nat → R) (q : QuadAffForm R m) : R :=
  C.add (AffForm.eval C env q.affPart) (evalQuad C env q.quadTerms)

@[expose] def degree {R : Type} {m : Nat} (q : QuadAffForm R m) : Nat :=
  if q.quadTerms.isEmpty then
    if q.affPart.coeffs.isEmpty then 0 else 1
  else
    2

theorem degree_le_two {R : Type} {m : Nat} (q : QuadAffForm R m) : q.degree ≤ 2 := by
  unfold degree
  cases q.quadTerms.isEmpty <;> cases q.affPart.coeffs.isEmpty <;> decide

@[expose] def ofAff {R : Type} {m : Nat} (a : AffForm R m) : QuadAffForm R m :=
  { affPart := a, quadTerms := [] }

@[expose] def add {R : Type} (C : CommRingModel R) {m : Nat}
    (a b : QuadAffForm R m) : QuadAffForm R m :=
  { affPart   := AffForm.add C a.affPart b.affPart
    quadTerms := a.quadTerms ++ b.quadTerms }

@[expose] def scale {R : Type} (C : CommRingModel R) {m : Nat}
    (k : R) (a : QuadAffForm R m) : QuadAffForm R m :=
  { affPart   := AffForm.scale C k a.affPart
    quadTerms := a.quadTerms.map fun t => { t with coeff := C.mul k t.coeff } }

@[expose] def crossQuadRow {R : Type} (C : CommRingModel R) (i : Nat) (ci : R) :
    Nat → List R → List (QuadTerm R)
  | _, [] => []
  | j, cj :: bs =>
    { coeff := C.mul ci cj, idxL := i, idxR := j } :: crossQuadRow C i ci (j + 1) bs

@[expose] def crossQuadTerms {R : Type} (C : CommRingModel R) :
    Nat → List R → List R → List (QuadTerm R)
  | _, [], _ => []
  | i, ci :: as, bs => crossQuadRow C i ci 0 bs ++ crossQuadTerms C (i + 1) as bs

/-- Multiply two virtual `AffForm`s into a single degree-2 `QuadAffForm` with **`0` committed cells**. -/
@[expose] def mulAff {R : Type} (C : CommRingModel R) {m : Nat}
    (a b : AffForm R m) : QuadAffForm R m :=
  let linOnlyA : AffForm R m := { constTerm := C.zero, coeffs := a.coeffs }
  { affPart   := AffForm.add C (AffForm.scale C a.constTerm b) (AffForm.scale C b.constTerm linOnlyA)
    quadTerms := crossQuadTerms C 0 a.coeffs b.coeffs }

theorem evalQuad_append {R : Type} (C : CommRingModel R) (env : Nat → R) :
    (xs ys : List (QuadTerm R)) →
    evalQuad C env (xs ++ ys) = C.add (evalQuad C env xs) (evalQuad C env ys)
  | [], ys => by simp [evalQuad, C.zero_add]
  | t :: rest, ys => by
    simp only [List.cons_append, evalQuad, evalQuad_append C env rest ys, C.add_assoc]

theorem eval_add {R : Type} (C : CommRingModel R) {m : Nat}
    (env : Nat → R) (a b : QuadAffForm R m) :
    eval C env (add C a b) = C.add (eval C env a) (eval C env b) := by
  simp only [eval, add, AffForm.eval_add, evalQuad_append]
  exact (C.add_four_interchange (AffForm.eval C env a.affPart) (AffForm.eval C env b.affPart)
    (evalQuad C env a.quadTerms) (evalQuad C env b.quadTerms)).symm

private theorem evalQuad_scale {R : Type} (C : CommRingModel R) (k : R) (env : Nat → R) :
    (xs : List (QuadTerm R)) →
    evalQuad C env (xs.map fun t => { t with coeff := C.mul k t.coeff }) =
      C.mul k (evalQuad C env xs)
  | [] => by simp [evalQuad, C.mul_zero]
  | t :: rest => by
    simp only [List.map, evalQuad, evalQuad_scale C k env rest, C.mul_assoc, C.left_distrib]

theorem eval_scale {R : Type} (C : CommRingModel R) {m : Nat}
    (k : R) (env : Nat → R) (a : QuadAffForm R m) :
    eval C env (scale C k a) = C.mul k (eval C env a) := by
  simp only [eval, scale, AffForm.eval_scale, evalQuad_scale, C.left_distrib]

private theorem evalQuad_crossQuadRow {R : Type} (C : CommRingModel R)
    (env : Nat → R) (i : Nat) (ci : R) :
    (bs : List R) → (j : Nat) →
    evalQuad C env (crossQuadRow C i ci j bs) =
      C.mul (C.mul ci (env i)) (AffForm.evalLinear C env j bs)
  | [], _ => by simp [crossQuadRow, evalQuad, AffForm.evalLinear, C.mul_zero]
  | cj :: bs, j => by
    simp only [crossQuadRow, evalQuad, AffForm.evalLinear,
      evalQuad_crossQuadRow C env i ci bs (j + 1), C.left_distrib]
    have hTerm : C.mul (C.mul ci cj) (C.mul (env i) (env j)) =
        C.mul (C.mul ci (env i)) (C.mul cj (env j)) :=
      C.mul_four_interchange ci cj (env i) (env j)
    rw [hTerm]

private theorem evalQuad_crossQuadTerms {R : Type} (C : CommRingModel R)
    (env : Nat → R) (bs : List R) :
    (as : List R) → (i : Nat) →
    evalQuad C env (crossQuadTerms C i as bs) =
      C.mul (AffForm.evalLinear C env i as) (AffForm.evalLinear C env 0 bs)
  | [], _ => by simp [crossQuadTerms, evalQuad, AffForm.evalLinear, C.zero_mul]
  | ci :: as, i => by
    simp only [crossQuadTerms, evalQuad_append, evalQuad_crossQuadRow,
      evalQuad_crossQuadTerms C env bs as (i + 1), AffForm.evalLinear, C.right_distrib]

/-- **Degree-2 Product Virtualization Soundness (`QuadAffForm.eval_mulAff`):**
Multiplying two virtual affine forms into `QuadAffForm` evaluates to their exact ring product
with **`0` committed cells** and degree $\le 2$. -/
theorem eval_mulAff {R : Type} (C : CommRingModel R) {m : Nat}
    (env : Nat → R) (a b : AffForm R m) :
    eval C env (mulAff C a b) = C.mul (AffForm.eval C env a) (AffForm.eval C env b) := by
  simp only [eval, mulAff, AffForm.eval_add, AffForm.eval_scale, evalQuad_crossQuadTerms]
  dsimp only [AffForm.eval]
  rw [C.zero_add, C.left_distrib, C.right_distrib, C.left_distrib, C.left_distrib,
      C.mul_comm b.constTerm, C.add_assoc, C.add_assoc]

@[expose] def castGrow {R : Type} {m₁ : Nat} (m₂ : Nat) (q : QuadAffForm R m₁) : QuadAffForm R m₂ :=
  { affPart := AffForm.castGrow m₂ q.affPart, quadTerms := q.quadTerms }

theorem eval_castGrow {R : Type} (C : CommRingModel R) {m₁ : Nat} (m₂ : Nat)
    (env : Nat → R) (q : QuadAffForm R m₁) :
    eval C env (castGrow m₂ q) = eval C env q := rfl

section Coalesce

variable {R : Type} [DecidableEq R] (C : CommRingModel R)

/-- Ordered insertion with cancellation. The input list is built by repeated
insertion, so an equal key can occur only once. -/
@[expose] def insertTerm (t : QuadTerm R) : List (QuadTerm R) → List (QuadTerm R)
  | [] => if t.coeff = C.zero then [] else [t]
  | x :: xs =>
    if t.coeff = C.zero then x :: xs
    else if t.idxL = x.idxL ∧ t.idxR = x.idxR then
      let c := C.add t.coeff x.coeff
      if c = C.zero then xs else { x with coeff := c } :: xs
    else if t.idxL < x.idxL ∨ (t.idxL = x.idxL ∧ t.idxR < x.idxR) then t :: x :: xs
    else x :: insertTerm t xs

@[expose] def collectTerms : List (QuadTerm R) → List (QuadTerm R)
  | [] => []
  | t :: ts =>
    let key := if t.idxL ≤ t.idxR then t else ⟨t.coeff,t.idxR,t.idxL⟩
    insertTerm C key (collectTerms ts)

section
attribute [local instance] lexOrd

/-- Orient each pair before sorting. Stable order keeps the exact sequence
of additions and cancellations at each coordinate. -/
@[expose] def collectTermsFast (ts : List (QuadTerm R)) : List (QuadTerm R) :=
  let rows := ts.map fun t => if t.idxL ≤ t.idxR then t else ⟨t.coeff,t.idxR,t.idxL⟩
  Aurora.Prelude.sparseFold (fun t => (t.idxL,t.idxR)) (insertTerm C) rows

@[csimp] theorem collectTerms_csimp : @collectTerms = @collectTermsFast := by
  funext R inst C ts
  let key := fun t : QuadTerm R => (t.idxL, t.idxR)
  let rows := ts.map fun t => if t.idxL ≤ t.idxR then t else ⟨t.coeff,t.idxR,t.idxL⟩
  have spec : collectTerms C ts = rows.foldr (insertTerm C) [] := by
    unfold rows
    induction ts with
    | nil => rfl
    | cons t ts ih => rw [collectTerms, List.map_cons, List.foldr_cons, ih]
  rw [spec]
  unfold collectTermsFast
  apply Aurora.Prelude.sparseFold_sort key (fun t => decide (t.coeff = C.zero))
    (fun a b => {b with coeff := C.add a.coeff b.coeff}) (insertTerm C) (by intros; rfl)
  · intro a
    simp only [insertTerm, decide_eq_true_eq]
  · intro a b bs
    have lt : compare (key a) (key b) = .lt ↔
        a.idxL < b.idxL ∨ a.idxL = b.idxL ∧ a.idxR < b.idxR := by
      change (compare a.idxL b.idxL).then (compare a.idxR b.idxR) = .lt ↔ _
      rw [Ordering.then_eq_lt, Nat.compare_eq_lt, Nat.compare_eq_eq, Nat.compare_eq_lt]
    simp only [insertTerm, decide_eq_true_eq, lt, Std.LawfulEqOrd.compare_eq_iff_eq]
    simp only [key, Prod.mk.injEq]

end

@[expose] def coalesce {m : Nat} (q : QuadAffForm R m) : QuadAffForm R m :=
  { q with quadTerms := collectTerms C q.quadTerms }

private theorem eval_insertTerm (env : Nat → R) (t : QuadTerm R) (ts : List (QuadTerm R)) :
    evalQuad C env (insertTerm C t ts) = evalQuad C env (t :: ts) := by
  induction ts with
  | nil =>
    rw [insertTerm]
    split
    · rename_i h
      simp only [evalQuad, h, C.zero_mul, C.zero_add]
    · rfl
  | cons x xs ih =>
    rw [insertTerm]
    split
    · rename_i h
      simp only [evalQuad, h, C.zero_mul, C.zero_add]
    split
    · rename_i e
      dsimp only
      rw [evalQuad, evalQuad, e.1, e.2, ← C.add_assoc, ← C.right_distrib]
      split
      · rename_i h
        rw [h, C.zero_mul, C.zero_add]
      · rfl
    split
    · rfl
    · simp only [evalQuad, ih]
      rw [← C.add_assoc, C.add_comm (C.mul x.coeff _), C.add_assoc]

theorem eval_collectTerms (env : Nat → R) (ts : List (QuadTerm R)) :
    evalQuad C env (collectTerms C ts) = evalQuad C env ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rw [collectTerms, eval_insertTerm, evalQuad, ih, evalQuad]
    split
    · rfl
    · dsimp only
      rw [C.mul_comm (env t.idxR) (env t.idxL)]

theorem eval_coalesce {m : Nat} (env : Nat → R) (q : QuadAffForm R m) :
    eval C env (coalesce C q) = eval C env q := by
  rw [eval, coalesce, eval, eval_collectTerms]

end Coalesce

/-- Off-diagonal terms combine across orientations, including cancellation.
The remaining diagonal and cross term are in lexicographic order. -/
theorem coalesce_witness :
    let q : QuadAffForm Int 3 := ⟨AffForm.const 3 0,
      [⟨2,2,1⟩, ⟨4,0,0⟩, ⟨-2,1,2⟩, ⟨3,2,0⟩, ⟨0,1,1⟩, ⟨5,0,2⟩]⟩
    (coalesce intRingModel q).quadTerms = [⟨4,0,0⟩,⟨8,0,2⟩] := by rfl

end QuadAffForm

/-- One degree-2 committed hub spill $z_{\text{slotIdx}} := \langle \text{body} \rangle$
(committing *above* an affine sum of bilinear products!). -/
structure QuadCellSpill (R : Type) where
  slotIdx : Nat
  tagWord : UInt64
  body    : QuadAffForm R slotIdx
  deriving DecidableEq, Repr

/-- The degree is computed from the actual emitted bodies. -/
structure QuadStagedSlab (R : Type) (n : Nat) where
  spills : List (QuadCellSpill R)
  deriving DecidableEq, Repr

@[expose] def QuadStagedSlab.maxDegree {R : Type} {n : Nat} (s : QuadStagedSlab R n) : Nat :=
  s.spills.foldl (fun d sp => Nat.max d sp.body.degree) 0

@[expose] def execQuadSpills {R : Type} (C : CommRingModel R) :
    (Nat → R) → List (QuadCellSpill R) → (Nat → R)
  | env, [] => env
  | env, sp :: rest =>
    let val := QuadAffForm.eval C env sp.body
    let env' : Nat → R := fun q => if q == sp.slotIdx then val else env q
    execQuadSpills C env' rest

/-- Aff_1 spills every pairwise product. The count is taken from the
spills emitted for the Cartesian product of the two three-limb inputs. -/
@[expose] def naiveExt3MulCommittedCells : Nat :=
  let inputs : List (Fin 6) := [0,1,2]
  let rhs : List (Fin 6) := [3,4,5]
  (inputs.flatMap fun i => rhs.flatMap fun j =>
    (stageAffProg GF2_64.ringModel (.mulCommit 0 (.atom i) (.atom j))).spills).length

/-- Poly_D places one commitment above each output sum. This placement,
available for schoolbook products too, accounts for the reduction from nine
cells to three. Coalescing also removes the cancelling diagonal products. -/
@[expose] def karatsubaExt3QuadStage : QuadStagedSlab GF2_64 6 :=
  let C := GF2_64.ringModel
  let a0 := AffForm.var C 6 0
  let a1 := AffForm.var C 6 1
  let a2 := AffForm.var C 6 2
  let b0 := AffForm.var C 6 3
  let b1 := AffForm.var C 6 4
  let b2 := AffForm.var C 6 5
  let p00 := QuadAffForm.mulAff C a0 b0
  let p11 := QuadAffForm.mulAff C a1 b1
  let p22 := QuadAffForm.mulAff C a2 b2
  let k01 := QuadAffForm.add C (QuadAffForm.add C (QuadAffForm.mulAff C (AffForm.add C a0 a1) (AffForm.add C b0 b1)) p00) p11
  let k02 := QuadAffForm.add C (QuadAffForm.add C (QuadAffForm.mulAff C (AffForm.add C a0 a2) (AffForm.add C b0 b2)) p00) p22
  let k12 := QuadAffForm.add C (QuadAffForm.add C (QuadAffForm.mulAff C (AffForm.add C a1 a2) (AffForm.add C b1 b2)) p11) p22
  let hub0 : QuadAffForm GF2_64 6 := QuadAffForm.add C p00 k12
  let hub1 : QuadAffForm GF2_64 7 := QuadAffForm.castGrow 7 (QuadAffForm.add C (QuadAffForm.add C k01 k12) p22)
  let hub2 : QuadAffForm GF2_64 8 := QuadAffForm.castGrow 8 (QuadAffForm.add C (QuadAffForm.add C k02 p11) p22)
  { spills :=
      [ { slotIdx := 6, tagWord := 0xE300, body := QuadAffForm.coalesce C hub0 },
        { slotIdx := 7, tagWord := 0xE301, body := QuadAffForm.coalesce C hub1 },
        { slotIdx := 8, tagWord := 0xE302, body := QuadAffForm.coalesce C hub2 } ] }

/-- The mixed term in a binary Karatsuba product after cancelling both diagonals. -/
theorem gf2_64_karatsuba_cross (u₀ u₁ v₀ v₁ : GF2_64) :
    GF2_64.add
      (GF2_64.add (GF2_64.mul (GF2_64.add u₀ u₁) (GF2_64.add v₀ v₁)) (GF2_64.mul u₀ v₀))
      (GF2_64.mul u₁ v₁) =
    GF2_64.add (GF2_64.mul u₀ v₁) (GF2_64.mul u₁ v₀) := by
  rw [GF2_64.right_distrib, GF2_64.left_distrib, GF2_64.left_distrib]
  have h1 :
      GF2_64.add
        (GF2_64.add (GF2_64.add (GF2_64.mul u₀ v₀) (GF2_64.mul u₀ v₁))
          (GF2_64.add (GF2_64.mul u₁ v₀) (GF2_64.mul u₁ v₁)))
        (GF2_64.mul u₀ v₀) =
      GF2_64.add (GF2_64.mul u₀ v₁) (GF2_64.add (GF2_64.mul u₁ v₀) (GF2_64.mul u₁ v₁)) := by
    rw [GF2_64.add_comm (GF2_64.mul u₀ v₀) (GF2_64.mul u₀ v₁),
        GF2_64.add_assoc (GF2_64.mul u₀ v₁),
        GF2_64.add_assoc (GF2_64.mul u₀ v₁),
        GF2_64.add_assoc (GF2_64.mul u₀ v₀),
        GF2_64.add_comm (GF2_64.add (GF2_64.mul u₁ v₀) (GF2_64.mul u₁ v₁)) (GF2_64.mul u₀ v₀),
        ← GF2_64.add_assoc (GF2_64.mul u₀ v₀) (GF2_64.mul u₀ v₀),
        GF2_64.char2_add_self, GF2_64.zero_add]
  rw [h1, GF2_64.add_assoc, GF2_64.add_assoc, GF2_64.char2_add_self, GF2_64.add_zero]

/-- Environment binding two `GF2_192` operands `(a, b)` into slots `0..5`. -/
@[expose] def ext3InputEnv (a b : GF2_192) : Nat → GF2_64
  | 0 => a.c0 | 1 => a.c1 | 2 => a.c2
  | 3 => b.c0 | 4 => b.c1 | 5 => b.c2
  | _ => GF2_64.zero

/-- Transparent equality for computing concrete normalization certificates.
The derived instance is opaque to definitional reduction across modules. -/
@[expose] def quadDecEq64 : DecidableEq GF2_64 := fun a b =>
  decidable_of_iff (a.val = b.val) (by cases a; cases b; simp)

set_option maxHeartbeats 650000 in
/-- **Karatsuba `GF(2^192)` 3-Cell Staging Soundness (`karatsubaExt3_three_cells_sound`):**
Executing `karatsubaExt3QuadStage` on any two `GF2_192` field elements `a, b` computes the exact
cubic binary-tower product `GF2_192.mul a b` in slots `6, 7, 8`, while committing strictly **`3`
cells** (`3.0×` fewer than `Aff_1` per-product spilling) at **`maxDegree = 2`**. -/
theorem karatsubaExt3_three_cells_sound (a b : GF2_192) :
    let finalEnv := execQuadSpills GF2_64.ringModel (ext3InputEnv a b) karatsubaExt3QuadStage.spills
    (⟨finalEnv 6, finalEnv 7, finalEnv 8⟩ : GF2_192) = GF2_192.mul a b ∧
    karatsubaExt3QuadStage.spills.length = 3 ∧
    3 * karatsubaExt3QuadStage.spills.length = naiveExt3MulCommittedCells ∧
    karatsubaExt3QuadStage.maxDegree = 2 ∧
    (∀ sp ∈ karatsubaExt3QuadStage.spills, sp.body.degree ≤ 2) := by
  have hDegAll : ∀ sp ∈ karatsubaExt3QuadStage.spills, sp.body.degree ≤ 2 :=
    fun sp _ => sp.body.degree_le_two
  have hd : karatsubaExt3QuadStage.maxDegree = 2 := by
    unfold karatsubaExt3QuadStage
    rw [Subsingleton.elim instDecidableEqGF2_64 quadDecEq64]
    simp only [QuadStagedSlab.maxDegree, List.foldl_cons,
      List.foldl_nil, QuadAffForm.degree, QuadAffForm.coalesce, QuadAffForm.castGrow,
      QuadAffForm.add, QuadAffForm.mulAff, AffForm.add, AffForm.var, AffForm.basisCoeffs,
      AffForm.zipAddCoeffs, QuadAffForm.crossQuadTerms, QuadAffForm.crossQuadRow,
      List.cons_append, List.nil_append, GF2_64.ringModel, GF2_64.add_zero,
      GF2_64.zero_mul, GF2_64.one_mul]
    decide +kernel
  refine ⟨?_, rfl, rfl, hd, hDegAll⟩
  simp only [karatsubaExt3QuadStage, execQuadSpills, QuadAffForm.eval_coalesce,
    QuadAffForm.eval_castGrow, QuadAffForm.eval_add, QuadAffForm.eval_mulAff,
    AffForm.eval_add, AffForm.eval_var,
    ext3InputEnv, GF2_64.ringModel, GF2_192.mul,
    beq_self_eq_true, ↓reduceIte]
  have h67 : ((6 : Nat) == 7) = false := by decide
  have h68 : ((6 : Nat) == 8) = false := by decide
  have h78 : ((7 : Nat) == 8) = false := by decide
  have h06 : ((0 : Nat) == 6) = false := by decide
  have h16 : ((1 : Nat) == 6) = false := by decide
  have h26 : ((2 : Nat) == 6) = false := by decide
  have h36 : ((3 : Nat) == 6) = false := by decide
  have h46 : ((4 : Nat) == 6) = false := by decide
  have h56 : ((5 : Nat) == 6) = false := by decide
  have h07 : ((0 : Nat) == 7) = false := by decide
  have h17 : ((1 : Nat) == 7) = false := by decide
  have h27 : ((2 : Nat) == 7) = false := by decide
  have h37 : ((3 : Nat) == 7) = false := by decide
  have h47 : ((4 : Nat) == 7) = false := by decide
  have h57 : ((5 : Nat) == 7) = false := by decide
  simp only [h67, h68, h78, h06, h16, h26, h36, h46, h56, h07, h17, h27, h37, h47, h57,
    Bool.false_eq_true, ↓reduceIte]
  rw [gf2_64_karatsuba_cross a.c1 a.c2 b.c1 b.c2,
      gf2_64_karatsuba_cross a.c0 a.c1 b.c0 b.c1,
      gf2_64_karatsuba_cross a.c0 a.c2 b.c0 b.c2]
  congr 1
  · rw [← GF2_64.add_assoc]
  · rw [← GF2_64.add_assoc (GF2_64.add (GF2_64.mul a.c0 b.c1) (GF2_64.mul a.c1 b.c0))]
  · rw [GF2_64.add_assoc (GF2_64.mul a.c0 b.c2),
        GF2_64.add_comm (GF2_64.mul a.c2 b.c0) (GF2_64.mul a.c1 b.c1),
        ← GF2_64.add_assoc (GF2_64.mul a.c0 b.c2)]

/-! ## Single-pass topological `CutAssignCert` ($O(|V| + |E|)$ Degree Validator) -/

/-- Algebraic gate operation in a topologically ordered DAG (`u < v` for every edge `u → v`). -/
inductive DagGateOp where
  | const
  | input
  | add (lhs rhs : Nat)
  | mul (lhs rhs : Nat)
  deriving DecidableEq, Repr

/-- Topologically ordered algebraic DAG (`0 .. nodes.length - 1`). -/
structure AlgDag where
  nodes : List DagGateOp
  deriving DecidableEq, Repr

/-- Cut-assignment certificate specifying committed $\downarrow^+$ hub vertices (`cutMask[v] = true`
resets outgoing wire degree to `1`) and maximum allowed wire degree `maxDeg`. -/
structure CutAssignCert where
  cutMask : List Bool
  maxDeg  : Nat
  deriving DecidableEq, Repr

/-- Number of committed $\downarrow^+$ cells selected by `cert`. -/
@[expose] def cutAssignCells (cert : CutAssignCert) : Nat :=
  cert.cutMask.countP id

/-- Raw wire degree of a gate `op` given predecessor outgoing degrees `degs` (checking `u < v`). -/
@[expose] def rawGateDegree (degs : Array Nat) (v : Nat) : DagGateOp → Option Nat
  | .const => some 0
  | .input => some 1
  | .add l r =>
    if l < v then
      if r < v then
        match degs[l]?, degs[r]? with
        | some dl, some dr => some (Nat.max dl dr)
        | _, _ => none
      else none
    else none
  | .mul l r =>
    if l < v then
      if r < v then
        match degs[l]?, degs[r]? with
        | some dl, some dr => some (dl + dr)
        | _, _ => none
      else none
    else none

/-- A cut charges both the defining expression and its new degree-one
wire, just as a Core `shiftCommit` does. In particular, committing a
constant is impossible when only degree zero is allowed. -/
@[expose] def cutGateDegree (isCut : Bool) (raw : Nat) : Nat :=
  if isCut then Nat.max 1 raw else raw

theorem cutGateDegree_bounds (isCut : Bool) (raw maxDeg : Nat) :
    cutGateDegree isCut raw ≤ maxDeg ↔
      raw ≤ maxDeg ∧ (if isCut then 1 else raw) ≤ maxDeg := by
  cases isCut
  · exact ⟨fun h => ⟨h, h⟩, fun h => h.1⟩
  · exact ⟨fun h => ⟨(Nat.max_le.mp h).2, (Nat.max_le.mp h).1⟩,
           fun h => Nat.max_le.mpr ⟨h.2, h.1⟩⟩

/-- One-pass $O(|V| + |E|)$ topological worker accumulating outgoing wire degrees into `degs : Array Nat`. -/
@[expose] def validateCutAssignLoop (maxDeg : Nat) :
    List (DagGateOp × Bool) → Array Nat → Option (Array Nat)
  | [], degs => some degs
  | (op, isCut) :: rest, degs =>
    match rawGateDegree degs degs.size op with
    | none => none
    | some rDeg =>
      if decide (cutGateDegree isCut rDeg ≤ maxDeg) then
        let outDeg := if isCut then 1 else rDeg
        validateCutAssignLoop maxDeg rest (degs.push outDeg)
      else
        none

/-- **1-Pass Topological `CutAssignCert` Validator (`validateCutAssign`):**
Checks in a single $O(|V| + |E|)$ forward pass that `dag` is topologically acyclic, every gate's
raw and outgoing degrees are at most `cert.maxDeg`, and each cut emits a degree-one wire. -/
@[expose] def validateCutAssign (dag : AlgDag) (cert : CutAssignCert) : Option (Array Nat) :=
  if dag.nodes.length == cert.cutMask.length then
    validateCutAssignLoop cert.maxDeg (dag.nodes.zip cert.cutMask) #[]
  else
    none

/-- Semantic per-vertex degree-bound invariant for `outDegs`. -/
@[expose] def NodeWireDegValid (maxDeg : Nat) (outDegs : Array Nat)
    (v : Nat) (op : DagGateOp) (isCut : Bool) : Prop :=
  ∃ rDeg : Nat,
    rawGateDegree outDegs v op = some rDeg ∧
    rDeg ≤ maxDeg ∧
    (if isCut then 1 else rDeg) ≤ maxDeg ∧
    outDegs[v]? = some (if isCut then 1 else rDeg)

/-- Whole-DAG wire-degree validity invariant established by `validateCutAssign_sound`. -/
@[expose] def DagWireDegreesValid (dag : AlgDag) (cert : CutAssignCert)
    (outDegs : Array Nat) : Prop :=
  outDegs.size = dag.nodes.length ∧
  cert.cutMask.length = dag.nodes.length ∧
  ∀ v : Nat, ∀ op : DagGateOp, ∀ isCut : Bool,
    (dag.nodes.zip cert.cutMask)[v]? = some (op, isCut) →
    NodeWireDegValid cert.maxDeg outDegs v op isCut

private theorem array_getElem?_push_lt {α : Type} (xs : Array α) (x : α) (i : Nat) (hi : i < xs.size) :
    (xs.push x)[i]? = xs[i]? := by
  have hi' : i < (xs.push x).size := by simp; omega
  rw [Array.getElem?_eq_getElem hi', Array.getElem?_eq_getElem hi, Array.getElem_push_lt hi]

private theorem rawGateDegree_ext (d₁ d₂ : Array Nat) (v : Nat) (op : DagGateOp)
    (hAgree : ∀ i < v, d₁[i]? = d₂[i]?) :
    rawGateDegree d₁ v op = rawGateDegree d₂ v op := by
  cases op with
  | const | input => rfl
  | add l r =>
    unfold rawGateDegree
    by_cases hl : l < v
    · by_cases hr : r < v
      · simp only [hl, hr, ↓reduceIte, hAgree l hl, hAgree r hr]
      · simp only [hl, hr, ↓reduceIte]
    · simp only [hl, ↓reduceIte]
  | mul l r =>
    unfold rawGateDegree
    by_cases hl : l < v
    · by_cases hr : r < v
      · simp only [hl, hr, ↓reduceIte, hAgree l hl, hAgree r hr]
      · simp only [hl, hr, ↓reduceIte]
    · simp only [hl, ↓reduceIte]

private theorem validateCutAssignLoop_sound (maxDeg : Nat) :
    (pairs : List (DagGateOp × Bool)) → (degs outDegs : Array Nat) →
    validateCutAssignLoop maxDeg pairs degs = some outDegs →
    outDegs.size = degs.size + pairs.length ∧
    (∀ i < degs.size, outDegs[i]? = degs[i]?) ∧
    (∀ k op isCut, pairs[k]? = some (op, isCut) →
      NodeWireDegValid maxDeg outDegs (degs.size + k) op isCut)
  | [], degs, outDegs, h => by
    injection h with hEq; subst hEq
    refine ⟨by simp, fun _ _ => rfl, fun k _ _ hk => by cases hk⟩
  | (op₀, isCut₀) :: rest, degs, outDegs, h => by
    unfold validateCutAssignLoop at h
    cases hRaw : rawGateDegree degs degs.size op₀ with
    | none => rw [hRaw] at h; cases h
    | some rDeg =>
      rw [hRaw] at h
      dsimp only at h
      cases hLe : decide (cutGateDegree isCut₀ rDeg ≤ maxDeg) with
      | false => rw [hLe] at h; cases h
      | true =>
        rw [hLe] at h
        simp only [↓reduceIte] at h
        let outDeg₀ := if isCut₀ then 1 else rDeg
        let degs' := degs.push outDeg₀
        obtain ⟨hSize, hPref, hRest⟩ := validateCutAssignLoop_sound maxDeg rest degs' outDegs h
        have hSize' : outDegs.size = degs.size + (rest.length + 1) := by
          simp only [degs', Array.size_push] at hSize; omega
        have hPrefOld : ∀ i < degs.size, outDegs[i]? = degs[i]? := by
          intro i hi
          have h1 := hPref i (by simp only [degs', Array.size_push]; omega)
          rw [h1]
          exact array_getElem?_push_lt degs outDeg₀ i hi
        refine ⟨hSize', hPrefOld, ?_⟩
        intro k op isCut hk
        cases k with
        | zero =>
          simp only [List.getElem?_cons_zero] at hk
          injection hk with hPair
          injection hPair with hOp hCut
          subst hOp; subst hCut
          obtain ⟨rawLe, outLe⟩ := (cutGateDegree_bounds isCut₀ rDeg maxDeg).mp
            (of_decide_eq_true hLe)
          refine ⟨rDeg, ?_, rawLe, outLe, ?_⟩
          · rw [Nat.add_zero, rawGateDegree_ext outDegs degs degs.size op₀ hPrefOld]
            exact hRaw
          · rw [Nat.add_zero]
            have hAt := hPref degs.size (by simp only [degs', Array.size_push]; omega)
            rw [hAt]
            have hPushEq : (degs.push outDeg₀)[degs.size]? = some outDeg₀ := by
              have hLt : degs.size < (degs.push outDeg₀).size := by simp
              rw [Array.getElem?_eq_getElem hLt, Array.getElem_push_eq]
            exact hPushEq
        | succ k' =>
          simp only [List.getElem?_cons_succ] at hk
          have hNode := hRest k' op isCut hk
          have hIdx : degs'.size + k' = degs.size + (k' + 1) := by
            simp only [degs', Array.size_push]; omega
          rwa [hIdx] at hNode

/-- **1-Pass `CutAssignCert` Soundness (`validateCutAssign_sound`):**
Every cut assignment accepted by the single-pass $O(|V| + |E|)$ validator `validateCutAssign`
establishes `DagWireDegreesValid dag cert outDegs` across all vertices. -/
theorem validateCutAssign_sound (dag : AlgDag) (cert : CutAssignCert) (outDegs : Array Nat)
    (hOk : validateCutAssign dag cert = some outDegs) :
    DagWireDegreesValid dag cert outDegs := by
  unfold validateCutAssign at hOk
  cases hLen : (dag.nodes.length == cert.cutMask.length) with
  | false => rw [hLen] at hOk; cases hOk
  | true =>
    rw [hLen] at hOk
    simp only [↓reduceIte] at hOk
    have hEqLen : dag.nodes.length = cert.cutMask.length := beq_iff_eq.mp hLen
    obtain ⟨hSize, _, hNodes⟩ :=
      validateCutAssignLoop_sound cert.maxDeg (dag.nodes.zip cert.cutMask) #[] outDegs hOk
    have hZipLen : (dag.nodes.zip cert.cutMask).length = dag.nodes.length := by
      rw [List.length_zip, hEqLen, Nat.min_self]
    refine ⟨by simpa [hZipLen] using hSize, hEqLen.symm, ?_⟩
    intro v op isCut hv
    have hN := hNodes v op isCut hv
    simpa using hN

/-- The bound applies to every returned slot, including a terminal cut
whose degree is never used as a predecessor. -/
theorem validateCutAssign_output_le {dag : AlgDag} {cert : CutAssignCert} {outDegs : Array Nat}
    (h : validateCutAssign dag cert = some outDegs) (v : Nat) (hv : v < outDegs.size) :
    outDegs[v] ≤ cert.maxDeg := by
  obtain ⟨size, mask, nodes⟩ := validateCutAssign_sound dag cert outDegs h
  have hv' : v < (dag.nodes.zip cert.cutMask).length := by
    rw [List.length_zip, mask, Nat.min_self, ← size]
    exact hv
  let entry := (dag.nodes.zip cert.cutMask)[v]
  obtain ⟨_, _, _, bound, slot⟩ := nodes v entry.1 entry.2 (List.getElem?_eq_getElem hv')
  rw [Array.getElem?_eq_getElem hv] at slot
  rw [Option.some.inj slot]
  exact bound

/-- The uncut constant fits budget zero. A cut needs budget one even
when no further gate reads the wire. -/
theorem validateCutAssign_constant_boundary :
    validateCutAssign ⟨[.const]⟩ ⟨[false], 0⟩ = some #[0] ∧
    validateCutAssign ⟨[.const]⟩ ⟨[true], 0⟩ = none ∧
    validateCutAssign ⟨[.const]⟩ ⟨[true], 1⟩ = some #[1] :=
  ⟨rfl, rfl, rfl⟩

/-- Concrete degree-4 chain DAG (`x₀, x₁, x₀*x₁, (x₀*x₁)*(x₀*x₁)`) requiring 1 hub cut to stay
within `maxDeg = 2`. -/
@[expose] def sampleDegree4Dag : AlgDag :=
  { nodes := [.input, .input, .mul 0 1, .mul 2 2] }

/-- Valid 1-cut certificate placing a $\downarrow^+$ cut on hub vertex `2` (resetting its degree
from `2` to `1` so vertex `3` stays at degree `2 ≤ 2`). -/
@[expose] def sampleValidCutCert : CutAssignCert :=
  { cutMask := [false, false, true, false], maxDeg := 2 }

/-- Invalid 0-cut certificate exceeding `maxDeg = 2` at vertex `3` (degree `4 > 2`). -/
@[expose] def sampleNoCutCert : CutAssignCert :=
  { cutMask := [false, false, false, false], maxDeg := 2 }

/-- Keep the degree budget fixed when comparing the two placements.
Only the hub cut accounts for the extra slot. -/
theorem sampleCutCosts :
    sampleNoCutCert.maxDeg = sampleValidCutCert.maxDeg ∧
    cutAssignCells sampleNoCutCert = 0 ∧
    cutAssignCells sampleValidCutCert = cutAssignCells sampleNoCutCert + 1 :=
  ⟨rfl, rfl, rfl⟩

/-- **Closed Non-Degenerate `CutAssignCert` Witness (`cutAssignCert_karatsuba_witness`):**
Proves that `validateCutAssign` refuses the 0-cut certificate on `sampleDegree4Dag`, accepts the
1-cut hub certificate (`cutAssignCells = 1`), and establishes `DagWireDegreesValid` and
`NodeWireDegValid` on concrete non-empty data. -/
theorem cutAssignCert_karatsuba_witness :
    validateCutAssign sampleDegree4Dag sampleNoCutCert = none ∧
    validateCutAssign sampleDegree4Dag sampleValidCutCert = some #[1, 1, 1, 2] ∧
    cutAssignCells sampleValidCutCert = 1 ∧
    DagWireDegreesValid sampleDegree4Dag sampleValidCutCert #[1, 1, 1, 2] ∧
    NodeWireDegValid 2 #[1, 1, 1, 2] 3 (.mul 2 2) false := by
  have hValid : validateCutAssign sampleDegree4Dag sampleValidCutCert = some #[1, 1, 1, 2] := rfl
  have hDag : DagWireDegreesValid sampleDegree4Dag sampleValidCutCert #[1, 1, 1, 2] :=
    validateCutAssign_sound sampleDegree4Dag sampleValidCutCert #[1, 1, 1, 2] hValid
  exact ⟨rfl, hValid, rfl, hDag, hDag.2.2 3 (.mul 2 2) false rfl⟩

end Aurora.Meta.Stage

end
