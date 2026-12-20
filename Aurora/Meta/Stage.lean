module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.ModesAndGrades
public import Aurora.Core.Syntax
public import Aurora.Proof.MBP

/-!
# `Aurora.Meta.Stage` — Mode-`M_s` Adjoint LNL NbE, `Aff_M(Cell)` Virtualizer, & `stageToCoreTerm_sound`

Mechanizes compile-time Mode-`M_s` (`M0`) staging into the multi-sorted `L ⇄ K` normal form
(`Aurora.Core.Syntax`) without runtime closures or redundant linear trace cells:

1. **Adjoint `K ⇄ M_s` Value Thunks (`ThunkK`) & Negative Co-Dependent Co-Telescopes (`CoTelescope`)**:
   - Embeds negative Mode-`K` demand pullbacks ($\alpha \mapsto W^\top \alpha$) into Mode-`M_s` values
     via $\uparrow^{M_s}_K$ (`ThunkK`), satisfying `forceK_thunkK` and `thunkK_forceK`;
   - Chains multi-round backwards linear demand pullbacks in `CoTelescope` with `0` committed cells.

2. **`Aff_M(Cell)` Compile-Time Linear-Combination Virtualizer (`AffForm`)**:
   - Represents affine forms $c_0 + \sum_{i < m} c_i \cdot x_i$ over any `CommRingModel R`;
   - Evaluates addition, negation, subtraction, and constant scaling **entirely in `M_s` at compile time**
     (`AffForm.eval_add`, `AffForm.eval_neg`, `AffForm.eval_scale`), emitting `0` gates and `0` committed
     cells for arbitrary linear networks.

3. **ANF Cell-Spilling Stager (`AffProg`, `stageAffProg`, `stageToCoreTerm`)**:
   - Spills a $\downarrow^+$ `shiftCommit` cell **only** at non-$M$-linear `mulCommit` boundaries;
   - Compiles `StagedSlab (Sig.Carrier r) n` directly into a real `Aurora.Core.Syntax.Term` of
     sequential `.shiftCommit` nodes ending in `.ret` (`stageSlabToCoreTerm`, `stageToCoreTerm`);
   - Proves **`stageAffProg_sound`** (`evalStagedSlab = evalAffProg`) and **`stageToCoreTerm_sound`**
     (the emitted `Aurora.Core.Syntax.Term` evaluates under `evalSem` to `evalAffProg` while
     `(costStaticCircuit term).committedCells = mulCount prog`).
-/

public section

namespace Aurora.Meta.Stage

open Aurora.Core
open Aurora.Core.Syntax
open Aurora.Proof.MBP

/-! ## 1. `K ⇄ M_s` Value Thunks ($\uparrow^{M_s}_K$) & Negative Co-Telescopes -/

/-- Mode-`M_s` value thunk $\uparrow^{M_s}_K(D \to O)$ suspending a negative Mode-`K` demand transformer. -/
structure ThunkK (Demand Obs : Type) where
  forceK : Demand → Obs

@[expose] def thunkK {Demand Obs : Type} (k : Demand → Obs) : ThunkK Demand Obs :=
  ⟨k⟩

theorem forceK_thunkK {Demand Obs : Type} (k : Demand → Obs) (d : Demand) :
    (thunkK k).forceK d = k d := rfl

theorem thunkK_forceK {Demand Obs : Type} (t : ThunkK Demand Obs) :
    thunkK t.forceK = t := rfl

/-- Multi-round negative co-dependent co-telescope: given a verifier output evaluation coterm
$\alpha \in R$, pulls $\alpha$ backwards across a sequence of linear layer operators $W_k^\top$
with zero intermediate trace commitments. -/
inductive CoTelescope (R : Type) : Type where
  | base : CoTelescope R
  | pullLayer (applyTranspose : R → R) (rest : CoTelescope R) : CoTelescope R

@[expose] def runCoTelescope {R : Type} : CoTelescope R → R → R
  | .base, α => α
  | .pullLayer wT rest, α => runCoTelescope rest (wT α)

theorem runCoTelescope_pullLayer_hom {R : Type} (C : CommRingModel R)
    (w : R) (rest : CoTelescope R)
    (hLin : ∀ x y : R, runCoTelescope rest (C.add x y) =
      C.add (runCoTelescope rest x) (runCoTelescope rest y))
    (α₁ α₂ : R) :
    runCoTelescope (.pullLayer (fun α => C.mul w α) rest) (C.add α₁ α₂) =
      C.add (runCoTelescope (.pullLayer (fun α => C.mul w α) rest) α₁)
            (runCoTelescope (.pullLayer (fun α => C.mul w α) rest) α₂) := by
  simp only [runCoTelescope, C.left_distrib]
  exact hLin (C.mul w α₁) (C.mul w α₂)

/-! ## 2. `Aff_M(Cell)` Virtual Affine Combinations (`AffForm R m`) -/

/-- Compile-time virtual affine combination $c_0 + \sum_{i < m} c_i \cdot x_i$ over `m` cell variables. -/
structure AffForm (R : Type) (m : Nat) where
  constTerm : R
  coeffs    : List R  -- length ≤ m; trailing missing entries treated as 0
  deriving DecidableEq, Repr

namespace AffForm

@[expose] def const {R : Type} (m : Nat) (c : R) : AffForm R m :=
  { constTerm := c, coeffs := [] }

@[expose] def basisCoeffs {R : Type} (C : CommRingModel R) : Nat → List R
  | 0 => [C.one]
  | idx + 1 => C.zero :: basisCoeffs C idx

@[expose] def var {R : Type} (C : CommRingModel R) (m : Nat) (idx : Nat) : AffForm R m :=
  { constTerm := C.zero, coeffs := basisCoeffs C idx }

@[expose] def zipAddCoeffs {R : Type} (C : CommRingModel R) : List R → List R → List R
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => C.add x y :: zipAddCoeffs C xs ys

@[expose] def add {R : Type} (C : CommRingModel R) {m : Nat}
    (a b : AffForm R m) : AffForm R m :=
  { constTerm := C.add a.constTerm b.constTerm
    coeffs    := zipAddCoeffs C a.coeffs b.coeffs }

@[expose] def neg {R : Type} (C : CommRingModel R) {m : Nat}
    (a : AffForm R m) : AffForm R m :=
  { constTerm := C.neg a.constTerm
    coeffs    := a.coeffs.map C.neg }

@[expose] def sub {R : Type} (C : CommRingModel R) {m : Nat}
    (a b : AffForm R m) : AffForm R m :=
  add C a (neg C b)

@[expose] def scale {R : Type} (C : CommRingModel R) {m : Nat}
    (k : R) (a : AffForm R m) : AffForm R m :=
  { constTerm := C.mul k a.constTerm
    coeffs    := a.coeffs.map (C.mul k) }

@[expose] def castGrow {R : Type} {m₁ : Nat} (m₂ : Nat) (a : AffForm R m₁) : AffForm R m₂ :=
  { constTerm := a.constTerm, coeffs := a.coeffs }

@[expose] def evalLinear {R : Type} (C : CommRingModel R) (env : Nat → R) :
    Nat → List R → R
  | _, [] => C.zero
  | i, c :: cs => C.add (C.mul c (env i)) (evalLinear C env (i + 1) cs)

@[expose] def eval {R : Type} (C : CommRingModel R) {m : Nat}
    (env : Nat → R) (a : AffForm R m) : R :=
  C.add a.constTerm (evalLinear C env 0 a.coeffs)

theorem eval_castGrow {R : Type} (C : CommRingModel R) {m₁ : Nat} (m₂ : Nat)
    (env : Nat → R) (a : AffForm R m₁) :
    eval C env (castGrow m₂ a) = eval C env a := rfl

theorem evalLinear_basisCoeffs {R : Type} (C : CommRingModel R) (env : Nat → R) :
    (idx base : Nat) → evalLinear C env base (basisCoeffs C idx) = env (base + idx)
  | 0, base => by
    simp only [basisCoeffs, evalLinear, C.one_mul, C.add_zero, Nat.add_zero]
  | idx + 1, base => by
    simp only [basisCoeffs, evalLinear, C.zero_mul, C.zero_add,
      evalLinear_basisCoeffs C env idx (base + 1)]
    exact congrArg env (Nat.add_right_comm base 1 idx)

theorem eval_const {R : Type} (C : CommRingModel R) (m : Nat) (env : Nat → R) (c : R) :
    eval C env (const m c) = c := by
  simp [eval, const, evalLinear, C.add_zero]

theorem eval_var {R : Type} (C : CommRingModel R) (m : Nat) (env : Nat → R) (idx : Nat) :
    eval C env (var C m idx) = env idx := by
  simp only [eval, var, C.zero_add, evalLinear_basisCoeffs, Nat.zero_add]

theorem evalLinear_zipAdd {R : Type} (C : CommRingModel R) (env : Nat → R) :
    (xs ys : List R) → (base : Nat) →
    evalLinear C env base (zipAddCoeffs C xs ys) =
      C.add (evalLinear C env base xs) (evalLinear C env base ys)
  | [], ys, base => by simp [zipAddCoeffs, evalLinear, C.zero_add]
  | x :: xs, [], base => by simp [zipAddCoeffs, evalLinear, C.add_zero]
  | x :: xs, y :: ys, base => by
    simp only [zipAddCoeffs, evalLinear, C.right_distrib,
      evalLinear_zipAdd C env xs ys (base + 1)]
    exact (C.add_four_interchange (C.mul x (env base)) (C.mul y (env base))
      (evalLinear C env (base + 1) xs) (evalLinear C env (base + 1) ys)).symm

theorem eval_add {R : Type} (C : CommRingModel R) {m : Nat}
    (env : Nat → R) (a b : AffForm R m) :
    eval C env (add C a b) = C.add (eval C env a) (eval C env b) := by
  simp only [eval, add, evalLinear_zipAdd]
  exact (C.add_four_interchange a.constTerm b.constTerm
    (evalLinear C env 0 a.coeffs) (evalLinear C env 0 b.coeffs)).symm

private theorem mul_neg_right {R : Type} (C : CommRingModel R) (a b : R) :
    C.mul (C.neg a) b = C.neg (C.mul a b) := by
  have h0 : C.add (C.mul (C.neg a) b) (C.mul a b) = C.zero := by
    rw [← C.right_distrib, C.add_left_neg, C.zero_mul]
  have h1 : C.add (C.add (C.mul (C.neg a) b) (C.mul a b)) (C.neg (C.mul a b)) =
      C.add C.zero (C.neg (C.mul a b)) := congrArg (fun z => C.add z (C.neg (C.mul a b))) h0
  rw [C.add_assoc, C.add_right_neg, C.add_zero, C.zero_add] at h1
  exact h1

private theorem neg_add_distrib {R : Type} (C : CommRingModel R) (a b : R) :
    C.add (C.neg a) (C.neg b) = C.neg (C.add a b) := by
  have h0 : C.add (C.add (C.neg a) (C.neg b)) (C.add a b) = C.zero := by
    rw [C.add_four_interchange (C.neg a) a (C.neg b) b, C.add_left_neg, C.add_left_neg, C.zero_add]
  have h1 := congrArg (fun z => C.add z (C.neg (C.add a b))) h0
  rw [C.add_assoc, C.add_right_neg, C.add_zero, C.zero_add] at h1
  exact h1

theorem evalLinear_neg {R : Type} (C : CommRingModel R) (env : Nat → R) :
    (xs : List R) → (base : Nat) →
    evalLinear C env base (xs.map C.neg) = C.neg (evalLinear C env base xs)
  | [], _ => by simp [evalLinear, C.neg_zero]
  | x :: xs, base => by
    simp only [List.map, evalLinear, mul_neg_right C, evalLinear_neg C env xs (base + 1),
      neg_add_distrib C]

theorem eval_neg {R : Type} (C : CommRingModel R) {m : Nat}
    (env : Nat → R) (a : AffForm R m) :
    eval C env (neg C a) = C.neg (eval C env a) := by
  simp only [eval, neg, evalLinear_neg C, neg_add_distrib C]

theorem eval_sub {R : Type} (C : CommRingModel R) {m : Nat}
    (env : Nat → R) (a b : AffForm R m) :
    eval C env (sub C a b) = C.add (eval C env a) (C.neg (eval C env b)) := by
  simp only [sub, eval_add, eval_neg]

theorem evalLinear_scale {R : Type} (C : CommRingModel R) (k : R) (env : Nat → R) :
    (xs : List R) → (base : Nat) →
    evalLinear C env base (xs.map (C.mul k)) = C.mul k (evalLinear C env base xs)
  | [], _ => by simp [evalLinear, C.mul_zero]
  | x :: xs, base => by
    simp only [List.map, evalLinear, C.mul_assoc, evalLinear_scale C k env xs (base + 1),
      C.left_distrib]

theorem eval_scale {R : Type} (C : CommRingModel R) {m : Nat}
    (k : R) (env : Nat → R) (a : AffForm R m) :
    eval C env (scale C k a) = C.mul k (eval C env a) := by
  simp only [eval, scale, evalLinear_scale C, C.left_distrib]

end AffForm

/-! ## 3. Mode-`M_s` Staged Algebraic Programs (`AffProg`), ANF Cell Spiller, & `stageAffProg_sound` -/

/-- Mode-`M_s` algebraic program over `n` initial cells: linear operations fuse into `AffForm`,
while `mulCommit` marks a bilinear product committed as a $\downarrow^+$ cell. -/
inductive AffProg (R : Type) (n : Nat) : Type where
  | atom      (idx : Fin n) : AffProg R n
  | lit       (c : R) : AffProg R n
  | add       (a b : AffProg R n) : AffProg R n
  | sub       (a b : AffProg R n) : AffProg R n
  | scale     (k : R) (a : AffProg R n) : AffProg R n
  | mulCommit (tagWord : UInt64) (a b : AffProg R n) : AffProg R n
  deriving DecidableEq, Repr

/-- Direct meta-level mathematical denotation of `AffProg` over initial cell values `env : Nat → R`. -/
@[expose] def evalAffProg {R : Type} (C : CommRingModel R) {n : Nat}
    (env : Nat → R) : AffProg R n → R
  | .atom idx        => env idx.val
  | .lit c           => c
  | .add a b         => C.add (evalAffProg C env a) (evalAffProg C env b)
  | .sub a b         => C.add (evalAffProg C env a) (C.neg (evalAffProg C env b))
  | .scale k a       => C.mul k (evalAffProg C env a)
  | .mulCommit _ a b => C.mul (evalAffProg C env a) (evalAffProg C env b)

/-- Count of non-linear `mulCommit` operations in an `AffProg`. -/
@[expose] def mulCount {R : Type} {n : Nat} : AffProg R n → Nat
  | .atom _ | .lit _ => 0
  | .add a b | .sub a b => mulCount a + mulCount b
  | .scale _ a => mulCount a
  | .mulCommit _ a b => mulCount a + mulCount b + 1

/-- One committed bilinear cell spill $z_{m} := \langle \mathrm{lhs} \rangle \cdot \langle \mathrm{rhs} \rangle$
at current environment width `slotIdx`. -/
structure CellSpill (R : Type) where
  slotIdx : Nat
  tagWord : UInt64
  lhs     : AffForm R slotIdx
  rhs     : AffForm R slotIdx
  deriving DecidableEq, Repr

/-- Staged ANF slab produced by `M_s` normalization: a list of bilinear cell spills followed by a
virtual output affine combination. -/
structure StagedSlab (R : Type) (n : Nat) where
  totalVars : Nat
  spills    : List (CellSpill R)
  outForm   : AffForm R totalVars
  deriving DecidableEq, Repr

/-- Execute a list of `CellSpill`s sequentially, extending `env` at each `sp.slotIdx`. -/
@[expose] def execSpills {R : Type} (C : CommRingModel R) :
    (Nat → R) → List (CellSpill R) → (Nat → R)
  | env, [] => env
  | env, sp :: rest =>
    let prodVal := C.mul (AffForm.eval C env sp.lhs) (AffForm.eval C env sp.rhs)
    let env' : Nat → R := fun q => if q == sp.slotIdx then prodVal else env q
    execSpills C env' rest

/-- Operational evaluation of a staged ANF slab. -/
@[expose] def evalStagedSlab {R : Type} (C : CommRingModel R) {n : Nat}
    (env : Nat → R) (slab : StagedSlab R n) : R :=
  let finalEnv := execSpills C env slab.spills
  AffForm.eval C finalEnv slab.outForm

/-- Well-scopedness predicate on a sequential spill list starting at cell index `cur`. -/
@[expose] def SpillsWellScoped {R : Type} : Nat → List (CellSpill R) → Prop
  | _, [] => True
  | cur, sp :: rest =>
    sp.slotIdx = cur ∧
    sp.lhs.coeffs.length ≤ cur ∧
    sp.rhs.coeffs.length ≤ cur ∧
    SpillsWellScoped (cur + 1) rest

theorem spillsWellScoped_append {R : Type} :
    (cur : Nat) → (s₁ s₂ : List (CellSpill R)) →
    SpillsWellScoped cur s₁ →
    SpillsWellScoped (cur + s₁.length) s₂ →
    SpillsWellScoped cur (s₁ ++ s₂)
  | cur, [], s₂, _, h₂ => by simpa using h₂
  | cur, sp :: rest, s₂, h₁, h₂ => by
    obtain ⟨hIdx, hL, hR, hRest⟩ := h₁
    refine ⟨hIdx, hL, hR, ?_⟩
    apply spillsWellScoped_append (cur + 1) rest s₂ hRest
    have hEq : cur + 1 + rest.length = cur + (sp :: rest).length := by simp; omega
    rwa [hEq]

/-- Well-scoped `M_s` ANF staging worker returning `(nextVars, spills, AffForm R nextVars)`. -/
@[expose] def stageGo {R : Type} (C : CommRingModel R) {n : Nat} :
    AffProg R n → (curVars : Nat) → Sigma (fun nextVars : Nat => List (CellSpill R) × AffForm R nextVars)
  | .atom idx, curVars =>
    ⟨curVars, ([], AffForm.var C curVars idx.val)⟩
  | .lit c, curVars =>
    ⟨curVars, ([], AffForm.const curVars c)⟩
  | .add a b, curVars =>
    let ⟨v₁, (sp₁, fa)⟩ := stageGo C a curVars
    let ⟨v₂, (sp₂, fb)⟩ := stageGo C b v₁
    ⟨v₂, (sp₁ ++ sp₂, AffForm.add C (AffForm.castGrow v₂ fa) fb)⟩
  | .sub a b, curVars =>
    let ⟨v₁, (sp₁, fa)⟩ := stageGo C a curVars
    let ⟨v₂, (sp₂, fb)⟩ := stageGo C b v₁
    ⟨v₂, (sp₁ ++ sp₂, AffForm.sub C (AffForm.castGrow v₂ fa) fb)⟩
  | .scale k a, curVars =>
    let ⟨v₁, (sp₁, fa)⟩ := stageGo C a curVars
    ⟨v₁, (sp₁, AffForm.scale C k fa)⟩
  | .mulCommit tag a b, curVars =>
    let ⟨v₁, (sp₁, fa)⟩ := stageGo C a curVars
    let ⟨v₂, (sp₂, fb)⟩ := stageGo C b v₁
    let spill : CellSpill R :=
      { slotIdx := v₂
        tagWord := tag
        lhs     := AffForm.castGrow v₂ fa
        rhs     := fb }
    ⟨v₂ + 1, (sp₁ ++ sp₂ ++ [spill], AffForm.var C (v₂ + 1) v₂)⟩

/-- Top-level Mode-`M_s` `Aff_M(Cell)` stager starting from `n` input cells `0..n-1`. -/
@[expose] def stageAffProg {R : Type} (C : CommRingModel R) {n : Nat}
    (prog : AffProg R n) : StagedSlab R n :=
  let ⟨totalVars, (spills, outForm)⟩ := stageGo C prog n
  { totalVars := totalVars, spills := spills, outForm := outForm }

theorem execSpills_append {R : Type} (C : CommRingModel R) (env : Nat → R) :
    (s₁ s₂ : List (CellSpill R)) →
    execSpills C env (s₁ ++ s₂) = execSpills C (execSpills C env s₁) s₂
  | [], _ => rfl
  | _ :: rest, s₂ => execSpills_append C _ rest s₂

private theorem evalLinear_agree_below {R : Type} (C : CommRingModel R)
    (env₁ env₂ : Nat → R) :
    (cs : List R) → (base bound : Nat) →
    base + cs.length ≤ bound →
    (∀ i < bound, env₁ i = env₂ i) →
    AffForm.evalLinear C env₁ base cs = AffForm.evalLinear C env₂ base cs
  | [], _, _, _, _ => rfl
  | c :: cs, base, bound, hLen, hAgree => by
    simp only [List.length] at hLen
    have hPos : 0 < cs.length + 1 := Nat.succ_pos _
    have hBaseLt : base < bound := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hPos) hLen
    have hRecLen : (base + 1) + cs.length ≤ bound := by
      rw [Nat.add_right_comm base 1 cs.length]
      exact hLen
    simp only [AffForm.evalLinear, hAgree base hBaseLt,
      evalLinear_agree_below C env₁ env₂ cs (base + 1) bound hRecLen hAgree]

private theorem eval_agree_below {R : Type} (C : CommRingModel R) {m : Nat}
    (env₁ env₂ : Nat → R) (a : AffForm R m) (bound : Nat)
    (hLen : a.coeffs.length ≤ bound)
    (hAgree : ∀ i < bound, env₁ i = env₂ i) :
    AffForm.eval C env₁ a = AffForm.eval C env₂ a := by
  unfold AffForm.eval
  have h0 : 0 + a.coeffs.length ≤ bound := by rw [Nat.zero_add]; exact hLen
  rw [evalLinear_agree_below C env₁ env₂ a.coeffs 0 bound h0 hAgree]

private theorem basisCoeffs_length {R : Type} (C : CommRingModel R) :
    (idx : Nat) → (AffForm.basisCoeffs C idx).length = idx + 1
  | 0 => rfl
  | idx + 1 => by simp [AffForm.basisCoeffs, basisCoeffs_length C idx]

private theorem zipAddCoeffs_length_le {R : Type} (C : CommRingModel R) :
    (xs ys : List R) → (bound : Nat) →
    xs.length ≤ bound → ys.length ≤ bound →
    (AffForm.zipAddCoeffs C xs ys).length ≤ bound
  | [], ys, _, _, hY => hY
  | xs, [], _, hX, _ => by cases xs <;> exact hX
  | _ :: _, _ :: _, 0, hX, _ => absurd hX (Nat.not_succ_le_zero _)
  | _ :: xs, _ :: ys, b + 1, hX, hY => by
    simp only [AffForm.zipAddCoeffs, List.length] at hX hY ⊢
    exact Nat.succ_le_succ
      (zipAddCoeffs_length_le C xs ys b (Nat.le_of_succ_le_succ hX) (Nat.le_of_succ_le_succ hY))

private theorem stageGo_spec {R : Type} (C : CommRingModel R) {n : Nat} :
    (prog : AffProg R n) → (curVars : Nat) → (hN : n ≤ curVars) →
    let res := stageGo C prog curVars
    res.1 = curVars + res.2.1.length ∧
    res.2.1.length = mulCount prog ∧
    res.2.2.coeffs.length ≤ res.1 ∧
    SpillsWellScoped curVars res.2.1 ∧
    (∀ env : Nat → R, ∀ i < curVars, execSpills C env res.2.1 i = env i) ∧
    (∀ env : Nat → R, AffForm.eval C (execSpills C env res.2.1) res.2.2 = evalAffProg C env prog)
  | .atom idx, curVars, hN => by
    refine ⟨(Nat.add_zero curVars).symm, rfl, ?_, trivial, (fun _ _ _ => rfl),
      (fun env => AffForm.eval_var C curVars env idx.val)⟩
    simp only [stageGo, AffForm.var, basisCoeffs_length]
    exact Nat.lt_of_lt_of_le idx.isLt hN
  | .lit c, curVars, _ =>
    ⟨(Nat.add_zero curVars).symm, rfl, Nat.zero_le _, trivial, (fun _ _ _ => rfl),
      (fun env => AffForm.eval_const C curVars env c)⟩
  | .add a b, curVars, hN => by
    obtain ⟨hV1, hMul1, hLen1, hWs1, hPres1, hEval1⟩ := stageGo_spec C a curVars hN
    rcases hA : stageGo C a curVars with ⟨v₁, sp₁, fa⟩
    rw [hA] at hV1 hMul1 hLen1 hWs1 hPres1 hEval1
    dsimp only at hV1 hMul1 hLen1 hWs1 hPres1 hEval1
    have hLe1 : curVars ≤ v₁ := by omega
    obtain ⟨hV2, hMul2, hLen2, hWs2, hPres2, hEval2⟩ := stageGo_spec C b v₁ (Nat.le_trans hN hLe1)
    rcases hB : stageGo C b v₁ with ⟨v₂, sp₂, fb⟩
    rw [hB] at hV2 hMul2 hLen2 hWs2 hPres2 hEval2
    dsimp only at hV2 hMul2 hLen2 hWs2 hPres2 hEval2
    have hLe2 : v₁ ≤ v₂ := by omega
    dsimp only [stageGo]
    rw [hA]; dsimp only; rw [hB]; dsimp only
    refine ⟨by simp [List.length_append]; omega, ?_, ?_, ?_, ?_, ?_⟩
    · simp [mulCount, hMul1, hMul2]
    · exact zipAddCoeffs_length_le C fa.coeffs fb.coeffs v₂ (Nat.le_trans hLen1 hLe2) hLen2
    · exact spillsWellScoped_append curVars sp₁ sp₂ hWs1 (hV1 ▸ hWs2)
    · intro env i hi
      rw [execSpills_append, hPres2 (execSpills C env sp₁) i (Nat.lt_of_lt_of_le hi hLe1), hPres1 env i hi]
    · intro env
      let env₁ := execSpills C env sp₁
      let env₂ := execSpills C env₁ sp₂
      rw [execSpills_append, AffForm.eval_add, AffForm.eval_castGrow]
      have hFaPres : AffForm.eval C env₂ fa = AffForm.eval C env₁ fa :=
        eval_agree_below C env₂ env₁ fa v₁ hLen1 (fun i hi => hPres2 env₁ i hi)
      rw [hFaPres, hEval1 env, hEval2 env₁]
      have hBPres : evalAffProg C env₁ b = evalAffProg C env b := by
        have hSub : ∀ p : AffProg R n, (∀ i < n, env₁ i = env i) → evalAffProg C env₁ p = evalAffProg C env p := by
          intro p hAg
          induction p with
          | atom idx => exact hAg idx.val idx.isLt
          | lit _ => rfl
          | add x y ihx ihy => simp [evalAffProg, ihx, ihy]
          | sub x y ihx ihy => simp [evalAffProg, ihx, ihy]
          | scale _ x ihx => simp [evalAffProg, ihx]
          | mulCommit _ x y ihx ihy => simp [evalAffProg, ihx, ihy]
        exact hSub b (fun i hi => hPres1 env i (Nat.lt_of_lt_of_le hi hN))
      rw [hBPres, evalAffProg]
  | .sub a b, curVars, hN => by
    obtain ⟨hV1, hMul1, hLen1, hWs1, hPres1, hEval1⟩ := stageGo_spec C a curVars hN
    rcases hA : stageGo C a curVars with ⟨v₁, sp₁, fa⟩
    rw [hA] at hV1 hMul1 hLen1 hWs1 hPres1 hEval1
    dsimp only at hV1 hMul1 hLen1 hWs1 hPres1 hEval1
    have hLe1 : curVars ≤ v₁ := by omega
    obtain ⟨hV2, hMul2, hLen2, hWs2, hPres2, hEval2⟩ := stageGo_spec C b v₁ (Nat.le_trans hN hLe1)
    rcases hB : stageGo C b v₁ with ⟨v₂, sp₂, fb⟩
    rw [hB] at hV2 hMul2 hLen2 hWs2 hPres2 hEval2
    dsimp only at hV2 hMul2 hLen2 hWs2 hPres2 hEval2
    have hLe2 : v₁ ≤ v₂ := by omega
    dsimp only [stageGo]
    rw [hA]; dsimp only; rw [hB]; dsimp only
    refine ⟨by simp [List.length_append]; omega, ?_, ?_, ?_, ?_, ?_⟩
    · simp [mulCount, hMul1, hMul2]
    · unfold AffForm.sub AffForm.add AffForm.neg AffForm.castGrow
      dsimp only
      refine zipAddCoeffs_length_le C fa.coeffs (fb.coeffs.map C.neg) v₂ (Nat.le_trans hLen1 hLe2) ?_
      rw [List.length_map]; exact hLen2
    · exact spillsWellScoped_append curVars sp₁ sp₂ hWs1 (hV1 ▸ hWs2)
    · intro env i hi
      rw [execSpills_append, hPres2 (execSpills C env sp₁) i (Nat.lt_of_lt_of_le hi hLe1), hPres1 env i hi]
    · intro env
      let env₁ := execSpills C env sp₁
      let env₂ := execSpills C env₁ sp₂
      rw [execSpills_append, AffForm.eval_sub, AffForm.eval_castGrow]
      have hFaPres : AffForm.eval C env₂ fa = AffForm.eval C env₁ fa :=
        eval_agree_below C env₂ env₁ fa v₁ hLen1 (fun i hi => hPres2 env₁ i hi)
      rw [hFaPres, hEval1 env, hEval2 env₁]
      have hBPres : evalAffProg C env₁ b = evalAffProg C env b := by
        have hSub : ∀ p : AffProg R n, (∀ i < n, env₁ i = env i) → evalAffProg C env₁ p = evalAffProg C env p := by
          intro p hAg
          induction p with
          | atom idx => exact hAg idx.val idx.isLt
          | lit _ => rfl
          | add x y ihx ihy => simp [evalAffProg, ihx, ihy]
          | sub x y ihx ihy => simp [evalAffProg, ihx, ihy]
          | scale _ x ihx => simp [evalAffProg, ihx]
          | mulCommit _ x y ihx ihy => simp [evalAffProg, ihx, ihy]
        exact hSub b (fun i hi => hPres1 env i (Nat.lt_of_lt_of_le hi hN))
      rw [hBPres, evalAffProg]
  | .scale k a, curVars, hN => by
    obtain ⟨hV1, hMul1, hLen1, hWs1, hPres1, hEval1⟩ := stageGo_spec C a curVars hN
    rcases hA : stageGo C a curVars with ⟨v₁, sp₁, fa⟩
    rw [hA] at hV1 hMul1 hLen1 hWs1 hPres1 hEval1
    dsimp only at hV1 hMul1 hLen1 hWs1 hPres1 hEval1
    dsimp only [stageGo]
    rw [hA]; dsimp only
    refine ⟨hV1, hMul1, ?_, hWs1, hPres1, ?_⟩
    · simp only [AffForm.scale, List.length_map]; exact hLen1
    · intro env
      rw [AffForm.eval_scale, hEval1 env, evalAffProg]
  | .mulCommit tag a b, curVars, hN => by
    obtain ⟨hV1, hMul1, hLen1, hWs1, hPres1, hEval1⟩ := stageGo_spec C a curVars hN
    rcases hA : stageGo C a curVars with ⟨v₁, sp₁, fa⟩
    rw [hA] at hV1 hMul1 hLen1 hWs1 hPres1 hEval1
    dsimp only at hV1 hMul1 hLen1 hWs1 hPres1 hEval1
    have hLe1 : curVars ≤ v₁ := by omega
    obtain ⟨hV2, hMul2, hLen2, hWs2, hPres2, hEval2⟩ := stageGo_spec C b v₁ (Nat.le_trans hN hLe1)
    rcases hB : stageGo C b v₁ with ⟨v₂, sp₂, fb⟩
    rw [hB] at hV2 hMul2 hLen2 hWs2 hPres2 hEval2
    dsimp only at hV2 hMul2 hLen2 hWs2 hPres2 hEval2
    have hLe2 : v₁ ≤ v₂ := by omega
    dsimp only [stageGo]
    rw [hA]; dsimp only; rw [hB]; dsimp only
    refine ⟨by simp [List.length_append]; omega, ?_, ?_, ?_, ?_, ?_⟩
    · simp [mulCount, hMul1, hMul2]; omega
    · simp [AffForm.var, basisCoeffs_length]
    · have hWs12 : SpillsWellScoped curVars (sp₁ ++ sp₂) :=
        spillsWellScoped_append curVars sp₁ sp₂ hWs1 (hV1 ▸ hWs2)
      apply spillsWellScoped_append curVars (sp₁ ++ sp₂) _ hWs12
      have hCurEq : curVars + (sp₁ ++ sp₂).length = v₂ := by simp [List.length_append]; omega
      rw [hCurEq]
      exact ⟨rfl, Nat.le_trans hLen1 hLe2, hLen2, trivial⟩
    · intro env i hi
      rw [execSpills_append, execSpills_append]
      simp only [execSpills]
      have hNe : (i == v₂) = false := by
        have hLtV2 : i < v₂ := Nat.lt_of_lt_of_le hi (Nat.le_trans hLe1 hLe2)
        exact beq_eq_false_iff_ne.mpr (Nat.ne_of_lt hLtV2)
      rw [hNe]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hPres2 (execSpills C env sp₁) i (Nat.lt_of_lt_of_le hi hLe1), hPres1 env i hi]
    · intro env
      let env₁ := execSpills C env sp₁
      let env₂ := execSpills C env₁ sp₂
      rw [execSpills_append, execSpills_append]
      simp only [execSpills, AffForm.eval_var, beq_self_eq_true, ↓reduceIte, AffForm.eval_castGrow]
      have hFaPres : AffForm.eval C env₂ fa = AffForm.eval C env₁ fa :=
        eval_agree_below C env₂ env₁ fa v₁ hLen1 (fun i hi => hPres2 env₁ i hi)
      have hBPres : evalAffProg C env₁ b = evalAffProg C env b := by
        have hSub : ∀ p : AffProg R n, (∀ i < n, env₁ i = env i) → evalAffProg C env₁ p = evalAffProg C env p := by
          intro p hAg
          induction p with
          | atom idx => exact hAg idx.val idx.isLt
          | lit _ => rfl
          | add x y ihx ihy => simp [evalAffProg, ihx, ihy]
          | sub x y ihx ihy => simp [evalAffProg, ihx, ihy]
          | scale _ x ihx => simp [evalAffProg, ihx]
          | mulCommit _ x y ihx ihy => simp [evalAffProg, ihx, ihy]
        exact hSub b (fun i hi => hPres1 env i (Nat.lt_of_lt_of_le hi hN))
      rw [hFaPres, hEval1 env, hEval2 env₁, hBPres, evalAffProg]

/-- **Master Mode-`M_s` Staging Soundness (`stageAffProg_sound`):**
Evaluating the `M_s`-normalized ANF slab over any cell environment equals the exact mathematical
denotation of `prog`, while committing **strictly `mulCount prog` cells** (`0` cells for arbitrary
linear/affine networks!). -/
theorem stageAffProg_sound {R : Type} (C : CommRingModel R) {n : Nat}
    (prog : AffProg R n) (env : Nat → R) :
    evalStagedSlab C env (stageAffProg C prog) = evalAffProg C env prog ∧
    (stageAffProg C prog).spills.length = mulCount prog := by
  obtain ⟨_, hMul, _, _, _, hEval⟩ := stageGo_spec C prog n (Nat.le_refl n)
  unfold stageAffProg evalStagedSlab
  rcases hGo : stageGo C prog n with ⟨tv, sp, out⟩
  rw [hGo] at hMul hEval
  exact ⟨hEval env, hMul⟩

/-! ## 4. Direct Compilation Into `Aurora.Core.Syntax.Term` (`stageToCoreTerm`, `stageToCoreTerm_sound`) -/

/-- Build an ambient `Φ` signature of `m` `.pub` cells in algebraic regime `r`. -/
@[expose] def mkAlgPhiCtx (Sig : AlgSig) (r : Sig.Regime) : Nat → List (Ty Sig × SecrecyLabel)
  | 0 => []
  | k + 1 => (.alg r, .pub) :: mkAlgPhiCtx Sig r k

/-- Populate `mkAlgPhiCtx Sig r m` from an index-addressed cell map `env : Nat → Sig.Carrier r`
starting at `base`. -/
@[expose] def buildAlgPhiEnv (Sig : AlgSig) (r : Sig.Regime) (env : Nat → Sig.Carrier r) :
    (m : Nat) → (base : Nat) → PhiEnv (mkAlgPhiCtx Sig r m)
  | 0, _ => .nil
  | k + 1, base => .cons (env base) (buildAlgPhiEnv Sig r env k (base + 1))

/-- Construct a `PhiVar` referencing offset `idx < m` inside `mkAlgPhiCtx Sig r m`, or `none` if out of range. -/
@[expose] def nthAlgPhiVar (Sig : AlgSig) (r : Sig.Regime) :
    (m : Nat) → (idx : Nat) → Option (PhiVar (mkAlgPhiCtx Sig r m) (.alg r) .pub)
  | 0, _ => none
  | _ + 1, 0 => some (.here rfl)
  | k + 1, idx + 1 => (nthAlgPhiVar Sig r k idx).map PhiVar.there

theorem lookupPhi_nthAlgPhiVar (Sig : AlgSig) (r : Sig.Regime) (env : Nat → Sig.Carrier r) :
    (m idx base : Nat) → (hLt : idx < m) →
    ∃ v : PhiVar (mkAlgPhiCtx Sig r m) (.alg r) .pub,
      nthAlgPhiVar Sig r m idx = some v ∧
      lookupPhi (buildAlgPhiEnv Sig r env m base) v = env (base + idx)
  | 0, _, _, hLt => absurd hLt (Nat.not_lt_zero _)
  | _ + 1, 0, base, _ =>
    ⟨.here rfl, rfl, (congrArg env (Nat.add_zero base)).symm⟩
  | k + 1, idx + 1, base, hLt => by
    obtain ⟨vSub, hSome, hVal⟩ :=
      lookupPhi_nthAlgPhiVar Sig r env k idx (base + 1) (Nat.lt_of_succ_lt_succ hLt)
    refine ⟨.there vSub, ?_, ?_⟩
    · simp only [nthAlgPhiVar, hSome]; rfl
    · change lookupPhi (buildAlgPhiEnv Sig r env k (base + 1)) vSub = env (base + (idx + 1))
      rw [hVal]
      exact congrArg env (Nat.add_right_comm base 1 idx)

/-- Reify `AffForm.coeffs` into a closed-`Δ` `Aurora.Core.Syntax.Expr` over `mkAlgPhiCtx Sig r m`. -/
@[expose] def reifyLinearToExpr (Sig : AlgSig) (r : Sig.Regime) (m : Nat) :
    Nat → List (Sig.Carrier r) → Expr Sig (mkAlgPhiCtx Sig r m) [] (.alg r) .pub
  | _, [] => .litAlg r (Sig.ring r).zero .nil
  | idx, c :: cs =>
    let tailE := reifyLinearToExpr Sig r m (idx + 1) cs
    match nthAlgPhiVar Sig r m idx with
    | none => tailE
    | some v =>
      .algBin .add .nil (.algScale c (.phiVar v .nil)) tailE

/-- Reify an `AffForm (Sig.Carrier r) m` directly into a closed-`Δ` `Aurora.Core.Syntax.Expr`. -/
@[expose] def reifyAffToExpr (Sig : AlgSig) (r : Sig.Regime) {m : Nat}
    (a : AffForm (Sig.Carrier r) m) : Expr Sig (mkAlgPhiCtx Sig r m) [] (.alg r) .pub :=
  .algBin .add .nil
    (.litAlg r a.constTerm .nil)
    (reifyLinearToExpr Sig r m 0 a.coeffs)

theorem reifyLinearToExpr_sound (Sig : AlgSig) (r : Sig.Regime) (m : Nat)
    (env : Nat → Sig.Carrier r) :
    (cs : List (Sig.Carrier r)) → (idx : Nat) →
    idx + cs.length ≤ m →
    evalExpr (buildAlgPhiEnv Sig r env m 0) .nil (reifyLinearToExpr Sig r m idx cs) =
      AffForm.evalLinear (Sig.ring r) env idx cs
  | [], _, _ => rfl
  | c :: cs, idx, hBnd => by
    simp only [List.length] at hBnd
    have hPos : 0 < cs.length + 1 := Nat.succ_pos _
    have hIdxLt : idx < m := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hPos) hBnd
    have hTailBnd : (idx + 1) + cs.length ≤ m := by
      rw [Nat.add_right_comm idx 1 cs.length]
      exact hBnd
    obtain ⟨v, hSome, hLook⟩ := lookupPhi_nthAlgPhiVar Sig r env m idx 0 hIdxLt
    rw [Nat.zero_add] at hLook
    simp only [reifyLinearToExpr, hSome, evalExpr, splitDeltaEnv, evalAlgBin, hLook,
      reifyLinearToExpr_sound Sig r m env cs (idx + 1) hTailBnd, AffForm.evalLinear]
    rfl

/-- **Reification Soundness (`reifyAffToExpr_sound`):**
Reifying any `M_s` virtual `AffForm` into `Aurora.Core.Syntax.Expr` evaluates identically to `AffForm.eval`
with **`0` committed cells**. -/
theorem reifyAffToExpr_sound (Sig : AlgSig) (r : Sig.Regime) {m : Nat}
    (a : AffForm (Sig.Carrier r) m) (hBnd : a.coeffs.length ≤ m)
    (env : Nat → Sig.Carrier r) :
    evalExpr (buildAlgPhiEnv Sig r env m 0) .nil (reifyAffToExpr Sig r a) =
      AffForm.eval (Sig.ring r) env a := by
  have h0 : 0 + a.coeffs.length ≤ m := by rw [Nat.zero_add]; exact hBnd
  simp only [reifyAffToExpr, evalExpr, splitDeltaEnv, evalAlgBin, AffForm.eval,
    reifyLinearToExpr_sound Sig r m env a.coeffs 0 h0]
  rfl

/-- Substructural `Δ` context holding `k` committed `.downPos (.alg r)` cells at grade `.omega`. -/
@[expose] def mkCellDeltaCtx (Sig : AlgSig) (r : Sig.Regime) : Nat → List (BindEntry Sig)
  | 0 => []
  | k + 1 => ⟨.downPos (.alg r), .omega, .pub⟩ :: mkCellDeltaCtx Sig r k

/-- Weakening witness for `mkCellDeltaCtx Sig r k` (every `.omega` committed cell is droppable). -/
@[expose] def omegaUnusedCtx (Sig : AlgSig) (r : Sig.Regime) :
    (k : Nat) → UnusedCtx (mkCellDeltaCtx Sig r k)
  | 0 => .nil
  | k + 1 => .cons rfl (omegaUnusedCtx Sig r k)

/-- Diagonal context split for `mkCellDeltaCtx Sig r k` (every `.omega` committed cell is shareable). -/
@[expose] def omegaSplitCtx (Sig : AlgSig) (r : Sig.Regime) :
    (k : Nat) → SplitCtx (mkCellDeltaCtx Sig r k) (mkCellDeltaCtx Sig r k) (mkCellDeltaCtx Sig r k)
  | 0 => .nil
  | k + 1 => .cons (by decide) (by decide) (omegaSplitCtx Sig r k)

/-- Typed de Bruijn variable into `mkCellDeltaCtx Sig r k` at offset `offset < k`. -/
@[expose] def nthCellDeltaVar (Sig : AlgSig) (r : Sig.Regime) :
    (k offset : Nat) → Option (DeltaVar (mkCellDeltaCtx Sig r k) (.downPos (.alg r)) .pub)
  | 0, _ => none
  | k + 1, 0 => some (.here rfl rfl (omegaUnusedCtx Sig r k))
  | k + 1, o + 1 => (nthCellDeltaVar Sig r k o).map (DeltaVar.there rfl)

/-- Populate `mkCellDeltaCtx Sig r k` with committed cells `env n .. env (n + k - 1)` in reverse
stack order (newest spill `n + k - 1` at de Bruijn index `0`). -/
@[expose] def buildCellDeltaEnv (Sig : AlgSig) (r : Sig.Regime) (env : Nat → Sig.Carrier r)
    (n pIn : Nat) : (k : Nat) → DeltaEnv (mkCellDeltaCtx Sig r k)
  | 0 => .nil
  | k + 1 =>
    .cons (mkEntryVal (ty := .downPos (.alg r)) (sec := .pub) .omega { val := env (n + k), phase := pIn })
      (buildCellDeltaEnv Sig r env n pIn k)

private theorem splitDeltaEnv_omegaSplitCtx (Sig : AlgSig) (r : Sig.Regime) :
    (k : Nat) → (δ : DeltaEnv (mkCellDeltaCtx Sig r k)) →
    splitDeltaEnv (omegaSplitCtx Sig r k) δ = (δ, δ)
  | 0, .nil => rfl
  | k + 1, .cons v rest => by
    have ih := splitDeltaEnv_omegaSplitCtx Sig r k rest
    change
      (let (v₁, v₂) := splitEntryVal (Sig := Sig) (ty := .downPos (.alg r))
         (g₁ := .omega) (g₂ := .omega) (g := .omega) (sec := .pub) (by decide) (by decide) v
       let (e₁, e₂) := splitDeltaEnv (omegaSplitCtx Sig r k) rest
       (DeltaEnv.cons v₁ e₁, DeltaEnv.cons v₂ e₂)) = (DeltaEnv.cons v rest, DeltaEnv.cons v rest)
    rw [ih]
    rfl

private theorem lookupDelta_nthCellDeltaVar (Sig : AlgSig) (r : Sig.Regime)
    (env : Nat → Sig.Carrier r) (n pIn : Nat) :
    (k offset : Nat) → (hLt : offset < k) →
    ∃ v : DeltaVar (mkCellDeltaCtx Sig r k) (.downPos (.alg r)) .pub,
      nthCellDeltaVar Sig r k offset = some v ∧
      (lookupDelta (buildCellDeltaEnv Sig r env n pIn k) v).val = env (n + (k - 1 - offset))
  | 0, _, hLt => absurd hLt (Nat.not_lt_zero _)
  | k + 1, 0, _ => by
    refine ⟨.here rfl rfl (omegaUnusedCtx Sig r k), rfl, ?_⟩
    have hK : k + 1 - 1 - 0 = k := by omega
    rw [hK]
    rfl
  | k + 1, o + 1, hLt => by
    obtain ⟨vSub, hSome, hVal⟩ :=
      lookupDelta_nthCellDeltaVar Sig r env n pIn k o (Nat.lt_of_succ_lt_succ hLt)
    refine ⟨.there rfl vSub, ?_, ?_⟩
    · simp only [nthCellDeltaVar, hSome]; rfl
    · change (lookupDelta (buildCellDeltaEnv Sig r env n pIn k) vSub).val =
        env (n + ((k + 1) - 1 - (o + 1)))
      rw [hVal]
      have hIdx : k - 1 - o = (k + 1) - 1 - (o + 1) := by omega
      rw [hIdx]

private theorem buildCellDeltaEnv_agree (Sig : AlgSig) (r : Sig.Regime)
    (env₁ env₂ : Nat → Sig.Carrier r) (n pIn : Nat) :
    (k : Nat) → (∀ i < n + k, env₁ i = env₂ i) →
    buildCellDeltaEnv Sig r env₁ n pIn k = buildCellDeltaEnv Sig r env₂ n pIn k
  | 0, _ => rfl
  | k + 1, hAg => by
    simp only [buildCellDeltaEnv]
    have hTop : env₁ (n + k) = env₂ (n + k) := hAg (n + k) (by omega)
    have hRec := buildCellDeltaEnv_agree Sig r env₁ env₂ n pIn k (fun i hi => hAg i (by omega))
    rw [hTop, hRec]

private theorem buildAlgPhiEnv_agree (Sig : AlgSig) (r : Sig.Regime)
    (env₁ env₂ : Nat → Sig.Carrier r) :
    (m base : Nat) → (∀ i, base ≤ i → i < base + m → env₁ i = env₂ i) →
    buildAlgPhiEnv Sig r env₁ m base = buildAlgPhiEnv Sig r env₂ m base
  | 0, _, _ => rfl
  | m + 1, base, hAg => by
    simp only [buildAlgPhiEnv]
    have hHd : env₁ base = env₂ base := hAg base (Nat.le_refl _) (by omega)
    have hTl := buildAlgPhiEnv_agree Sig r env₁ env₂ m (base + 1) (fun i h1 h2 => hAg i (by omega) (by omega))
    rw [hHd, hTl]

/-- Reify `AffForm.coeffs` into an `Aurora.Core.Syntax.Expr` referencing initial inputs `0..n-1`
in `Φ` and spilled committed cells `n..n+k-1` in `Δ`. -/
@[expose] def reifyLinearToCoreExpr (Sig : AlgSig) (r : Sig.Regime) (n k : Nat) :
    Nat → List (Sig.Carrier r) → Expr Sig (mkAlgPhiCtx Sig r n) (mkCellDeltaCtx Sig r k) (.alg r) .pub
  | _, [] => .litAlg r (Sig.ring r).zero (omegaUnusedCtx Sig r k)
  | idx, c :: cs =>
    let tailE := reifyLinearToCoreExpr Sig r n k (idx + 1) cs
    if idx < n then
      match nthAlgPhiVar Sig r n idx with
      | none => tailE
      | some v =>
        .algBin .add (omegaSplitCtx Sig r k)
          (.algScale c (.phiVar v (omegaUnusedCtx Sig r k))) tailE
    else
      match nthCellDeltaVar Sig r k ((n + k - 1) - idx) with
      | none => tailE
      | some v =>
        .algBin .add (omegaSplitCtx Sig r k)
          (.algScale c (.readCommitted (.deltaVar v))) tailE

/-- Reify an `AffForm (Sig.Carrier r) m` into an `Aurora.Core.Syntax.Expr` over
`(mkAlgPhiCtx Sig r n ; mkCellDeltaCtx Sig r k)`. -/
@[expose] def reifyAffToCoreExpr (Sig : AlgSig) (r : Sig.Regime) (n k : Nat) {m : Nat}
    (a : AffForm (Sig.Carrier r) m) :
    Expr Sig (mkAlgPhiCtx Sig r n) (mkCellDeltaCtx Sig r k) (.alg r) .pub :=
  .algBin .add (omegaSplitCtx Sig r k)
    (.litAlg r a.constTerm (omegaUnusedCtx Sig r k))
    (reifyLinearToCoreExpr Sig r n k 0 a.coeffs)

private theorem reifyLinearToCoreExpr_sound (Sig : AlgSig) (r : Sig.Regime) (n k pIn : Nat)
    (env : Nat → Sig.Carrier r) :
    (cs : List (Sig.Carrier r)) → (idx : Nat) →
    idx + cs.length ≤ n + k →
    evalExpr (buildAlgPhiEnv Sig r env n 0) (buildCellDeltaEnv Sig r env n pIn k)
      (reifyLinearToCoreExpr Sig r n k idx cs) =
      AffForm.evalLinear (Sig.ring r) env idx cs
  | [], _, _ => rfl
  | c :: cs, idx, hBnd => by
    simp only [List.length] at hBnd
    have hIdxLt : idx < n + k := by omega
    have hTailBnd : (idx + 1) + cs.length ≤ n + k := by omega
    have hIh := reifyLinearToCoreExpr_sound Sig r n k pIn env cs (idx + 1) hTailBnd
    unfold reifyLinearToCoreExpr
    by_cases hLtN : idx < n
    · simp only [hLtN, ↓reduceIte]
      obtain ⟨v, hSome, hLook⟩ := lookupPhi_nthAlgPhiVar Sig r env n idx 0 hLtN
      rw [Nat.zero_add] at hLook
      simp only [hSome, evalExpr, splitDeltaEnv_omegaSplitCtx, evalAlgBin, hLook, hIh, AffForm.evalLinear]
      rfl
    · simp only [hLtN, ↓reduceIte]
      have hOffLt : (n + k - 1) - idx < k := by omega
      obtain ⟨v, hSome, hLook⟩ :=
        lookupDelta_nthCellDeltaVar Sig r env n pIn k ((n + k - 1) - idx) hOffLt
      have hIdxEq : n + (k - 1 - ((n + k - 1) - idx)) = idx := by omega
      rw [hIdxEq] at hLook
      simp only [hSome, evalExpr, splitDeltaEnv_omegaSplitCtx, evalAlgBin, hLook, hIh, AffForm.evalLinear]
      rfl

private theorem reifyAffToCoreExpr_sound (Sig : AlgSig) (r : Sig.Regime) (n k pIn : Nat) {m : Nat}
    (a : AffForm (Sig.Carrier r) m) (hBnd : a.coeffs.length ≤ n + k)
    (env : Nat → Sig.Carrier r) :
    evalExpr (buildAlgPhiEnv Sig r env n 0) (buildCellDeltaEnv Sig r env n pIn k)
      (reifyAffToCoreExpr Sig r n k a) =
      AffForm.eval (Sig.ring r) env a := by
  have h0 : 0 + a.coeffs.length ≤ n + k := by omega
  simp only [reifyAffToCoreExpr, evalExpr, splitDeltaEnv_omegaSplitCtx, evalAlgBin, AffForm.eval,
    reifyLinearToCoreExpr_sound Sig r n k pIn env a.coeffs 0 h0]
  rfl

/-- Compile a sequence of `CellSpill`s plus final affine `outForm` into a real
`Aurora.Core.Syntax.Term` of sequential `.shiftCommit` nodes terminating in `.ret`. -/
@[expose] def compileSpillsToTerm (Sig : AlgSig) (r : Sig.Regime) (n pIn : Nat)
    (holder : CommitHolder) {mOut : Nat} (outForm : AffForm (Sig.Carrier r) mOut) :
    (curK : Nat) → List (CellSpill (Sig.Carrier r)) →
    Term Sig (mkAlgPhiCtx Sig r n) (mkCellDeltaCtx Sig r curK) pIn pIn (.alg r) .pub
  | curK, [] =>
    .ret (Nat.le_refl pIn) (reifyAffToCoreExpr Sig r n curK outForm)
  | curK, sp :: rest =>
    let lhsE := reifyAffToCoreExpr Sig r n curK sp.lhs
    let rhsE := reifyAffToCoreExpr Sig r n curK sp.rhs
    let mulE := Expr.algBin .mul (omegaSplitCtx Sig r curK) lhsE rhsE
    let body := compileSpillsToTerm Sig r n pIn holder outForm (curK + 1) rest
    .shiftCommit holder sp.tagWord .omega ⟨by decide, by decide⟩
      (omegaSplitCtx Sig r curK) mulE body

/-- Compile a `StagedSlab (Sig.Carrier r) n` directly into a closed-`Δ` `Aurora.Core.Syntax.Term`. -/
@[expose] def stageSlabToCoreTerm (Sig : AlgSig) (r : Sig.Regime) {n : Nat}
    (pIn : Nat) (holder : CommitHolder) (slab : StagedSlab (Sig.Carrier r) n) :
    Term Sig (mkAlgPhiCtx Sig r n) [] pIn pIn (.alg r) .pub :=
  compileSpillsToTerm Sig r n pIn holder slab.outForm 0 slab.spills

/-- End-to-end Mode-`M_s` compiler: normalizes `AffProg` via `stageAffProg` and emits a real
`Aurora.Core.Syntax.Term` of `mulCount prog` sequential `.shiftCommit` nodes ending in `.ret`. -/
@[expose] def stageToCoreTerm (Sig : AlgSig) (r : Sig.Regime) {n : Nat}
    (pIn : Nat) (holder : CommitHolder) (prog : AffProg (Sig.Carrier r) n) :
    Term Sig (mkAlgPhiCtx Sig r n) [] pIn pIn (.alg r) .pub :=
  stageSlabToCoreTerm Sig r pIn holder (stageAffProg (Sig.ring r) prog)

private theorem compileSpillsToTerm_committedCells (Sig : AlgSig) (r : Sig.Regime)
    (n pIn : Nat) (holder : CommitHolder) {mOut : Nat} (outForm : AffForm (Sig.Carrier r) mOut) :
    (curK : Nat) → (spills : List (CellSpill (Sig.Carrier r))) →
    (costStaticCircuit (compileSpillsToTerm Sig r n pIn holder outForm curK spills)).committedCells =
      spills.length
  | _, [] => rfl
  | curK, _ :: rest => by
    have ih := compileSpillsToTerm_committedCells Sig r n pIn holder outForm (curK + 1) rest
    change 1 + (costStaticCircuit (compileSpillsToTerm Sig r n pIn holder outForm (curK + 1) rest)).committedCells =
      rest.length + 1
    rw [ih, Nat.add_comm]

private theorem compileSpillsToTerm_evalSem (Sig : AlgSig) (r : Sig.Regime)
    (n pIn : Nat) (holder : CommitHolder) {mOut : Nat} (outForm : AffForm (Sig.Carrier r) mOut) :
    (spills : List (CellSpill (Sig.Carrier r))) → (curK : Nat) →
    SpillsWellScoped (n + curK) spills →
    outForm.coeffs.length ≤ n + curK + spills.length →
    (env : Nat → Sig.Carrier r) → (st : MachineState) →
    match (evalSem (buildAlgPhiEnv Sig r env n 0) (buildCellDeltaEnv Sig r env n pIn curK) st
      (compileSpillsToTerm Sig r n pIn holder outForm curK spills)).1 with
    | .ok v _ => v = AffForm.eval (Sig.ring r) (execSpills (Sig.ring r) env spills) outForm
    | .trapped _ _ => False
  | [], curK, _, hOutBnd, env, st => by
    simp only [compileSpillsToTerm, evalSem, execSpills]
    exact reifyAffToCoreExpr_sound Sig r n curK pIn outForm (by simpa using hOutBnd) env
  | sp :: rest, curK, hWs, hOutBnd, env, st => by
    obtain ⟨hIdx, hL, hR, hRestWs⟩ := hWs
    simp only [compileSpillsToTerm, evalSem, splitDeltaEnv_omegaSplitCtx, evalExpr, evalAlgBin, execSpills]
    rw [reifyAffToCoreExpr_sound Sig r n curK pIn sp.lhs hL env,
        reifyAffToCoreExpr_sound Sig r n curK pIn sp.rhs hR env]
    let prodVal := (Sig.ring r).mul (AffForm.eval (Sig.ring r) env sp.lhs)
      (AffForm.eval (Sig.ring r) env sp.rhs)
    let env' : Nat → Sig.Carrier r := fun q => if q == sp.slotIdx then prodVal else env q
    have hAgBelow : ∀ i < n + curK, env' i = env i := by
      intro i hi
      dsimp only [env']
      rw [hIdx]
      have hNe : (i == n + curK) = false := beq_eq_false_iff_ne.mpr (by omega)
      simp [hNe]
    have hTop : env' (n + curK) = prodVal := by
      dsimp only [env']
      rw [hIdx, beq_self_eq_true]
      rfl
    have hPhiEq : buildAlgPhiEnv Sig r env n 0 = buildAlgPhiEnv Sig r env' n 0 :=
      buildAlgPhiEnv_agree Sig r env env' n 0 (fun i _ h2 => (hAgBelow i (by omega)).symm)
    have hDeltaEq :
        DeltaEnv.cons
          (mkEntryVal (ty := .downPos (.alg r)) (sec := .pub) .omega { val := prodVal, phase := pIn })
          (buildCellDeltaEnv Sig r env n pIn curK) =
        buildCellDeltaEnv Sig r env' n pIn (curK + 1) := by
      simp only [buildCellDeltaEnv, hTop]
      rw [buildCellDeltaEnv_agree Sig r env env' n pIn curK (fun i hi => (hAgBelow i hi).symm)]
    rw [hPhiEq, hDeltaEq]
    have hWsNext : SpillsWellScoped (n + (curK + 1)) rest := by
      have hE : n + (curK + 1) = n + curK + 1 := by omega
      rwa [hE]
    have hOutNext : outForm.coeffs.length ≤ n + (curK + 1) + rest.length := by
      simp only [List.length] at hOutBnd; omega
    exact compileSpillsToTerm_evalSem Sig r n pIn holder outForm rest (curK + 1) hWsNext hOutNext env' _

/-- **End-to-End `stageToCoreTerm` Compilation Soundness (`stageToCoreTerm_sound`):**
Compiling any Mode-`M_s` `AffProg` via `stageToCoreTerm` emits a real `Aurora.Core.Syntax.Term` of
sequential `.shiftCommit` nodes ending in `.ret` such that:
1. `evalSem` never traps and evaluates to the exact mathematical value `evalAffProg (Sig.ring r) env prog`;
2. `(costStaticCircuit term).committedCells = mulCount prog` (`0` committed cells for arbitrary
   linear/affine networks!). -/
theorem stageToCoreTerm_sound (Sig : AlgSig) (r : Sig.Regime) {n : Nat}
    (pIn : Nat) (holder : CommitHolder) (prog : AffProg (Sig.Carrier r) n)
    (env : Nat → Sig.Carrier r) (st : MachineState) :
    let term := stageToCoreTerm Sig r pIn holder prog
    (match (evalSem (buildAlgPhiEnv Sig r env n 0) .nil st term).1 with
     | .ok v _ => v = evalAffProg (Sig.ring r) env prog
     | .trapped _ _ => False) ∧
    (costStaticCircuit term).committedCells = mulCount prog := by
  obtain ⟨hV, hMul, hOutLen, hWs, _, hEval⟩ := stageGo_spec (Sig.ring r) prog n (Nat.le_refl n)
  dsimp only [stageToCoreTerm, stageSlabToCoreTerm, stageAffProg]
  rcases hGo : stageGo (Sig.ring r) prog n with ⟨tv, sp, out⟩
  rw [hGo] at hV hMul hOutLen hWs hEval
  dsimp only at hV hMul hOutLen hWs hEval ⊢
  refine ⟨?_, ?_⟩
  · have hCore := compileSpillsToTerm_evalSem Sig r n pIn holder out sp 0
      (by simpa using hWs) (by omega) env st
    change match (evalSem (buildAlgPhiEnv Sig r env n 0) .nil st
        (compileSpillsToTerm Sig r n pIn holder out 0 sp)).1 with
      | .ok v _ => v = AffForm.eval (Sig.ring r) (execSpills (Sig.ring r) env sp) out
      | .trapped _ _ => False at hCore
    cases hRun : (evalSem (buildAlgPhiEnv Sig r env n 0) .nil st
        (compileSpillsToTerm Sig r n pIn holder out 0 sp)).1 with
    | trapped reason stTr =>
      rw [hRun] at hCore; exact hCore
    | ok v stOk =>
      rw [hRun] at hCore
      exact hCore.trans (hEval env)
  · have hCells := compileSpillsToTerm_committedCells Sig r n pIn holder out 0 sp
    exact hCells.trans hMul

end Aurora.Meta.Stage

end
