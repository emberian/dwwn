module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.ModesAndGrades
public import Aurora.Core.BunchedUmem
public import Aurora.Core.Syntax
public import Aurora.Proof.MBP

/-!
# `Aurora.Meta.Stage` — Higher-Order Mode-`M0` Wood/Kovács LNL NbE, `Aff_M(Cell)` Virtualizer,

Mechanizes compile-time Mode-`M0` (`M_s`) staging into the multi-sorted `L ⇄ K` normal form
(`Aurora.Core.Syntax`) without runtime closures or redundant linear trace cells:

1. **Syntactic First-Order `K^-` Demand Suspension (`SyntacticThunkK`, `SyntacticCoTele`)**:
   - Replaces opaque host-closure `ThunkK` shortcuts with inspectable first-order affine demand
     functionals $d_0 + \sum d_i \alpha_i$ (`forceSyntacticThunkK`, `pullSyntacticCoTele_comp`,
     `forceSyntacticThunkK_pull`) while preserving backwards-compatible `ThunkK`/`CoTelescope` helpers.

2. **`Aff_M(Cell)` Compile-Time Linear-Combination Virtualizer (`AffForm`) & ANF Cell-Spilling Stager**:
   - Represents affine forms $c_0 + \sum_{i < m} c_i \cdot x_i$ over any `CommRingModel R`, emitting
     `0` gates and `0` committed cells for arbitrary linear networks;
   - Compiles `StagedSlab (Sig.Carrier r) n` directly into a real `Aurora.Core.Syntax.Term` of
     sequential `.shiftCommit` nodes ending in `.ret` (`stageAffProg_sound`, `stageToCoreTerm_sound`,
     and closed non-empty witness `spillsWellScoped_nonempty_witness`).

3. **Higher-Order Mode-`M0` Wood/Kovács LNL NbE Stager (`MTy`, `MTerm`, `stageM0`, `stageM0_sound`)**:
   - Intrinsically typed higher-order staged meta-calculus with `.lam`/`.app`, `.pair`/`.fst`/`.snd`,
     `.iteBool`, static `.foldNat`, 2LTT `quote`/`splice` (`codeConst`, `codeVar`, `codeAdd`,
     `codeSub`, `codeScale`, `codeMulCommit`), and Wood's right-adjoint closure lock
     (`codeLiftClosureLocked`, statically enforcing `hasExcl = false` / $\Delta = \mathsf{emp}_\ast$);
   - Proves `stageM0_sound`, `stageM0_toCoreTerm_sound`, and `stageM0_closed_affine_fold_zero_spills`
     via a Kripke logical relation `RelM0` across all higher-order `MTy`s.

4. Contextual quotation, renaming and inspection live in ContextualFold
   and ContextualDeLaM and operate on Syntax.Term directly.
-/

public section

namespace Aurora.Meta.Stage

open Aurora.Core
open Aurora.Core.Umem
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

/-! ## 5. P0 Non-Empty `SpillsWellScoped` Witness & First-Order Syntactic `K^-` Demand Suspension -/

/-- Concrete non-empty `AffProg` containing a genuine `mulCommit` boundary over `Int` and 2 input cells. -/
@[expose] def sampleMulCommitProg : AffProg Int 2 :=
  .mulCommit 0x1337
    (.add (.atom ⟨0, by omega⟩) (.lit 2))
    (.sub (.atom ⟨1, by omega⟩) (.lit 1))

/-- **P0 Closed Non-Degenerate Witness (`spillsWellScoped_nonempty_witness`):**
Establishes `SpillsWellScoped 2` on the non-empty `List (CellSpill Int)` produced by staging
`sampleMulCommitProg` (containing a genuine `mulCommit` spill, never `[]`). -/
theorem spillsWellScoped_nonempty_witness :
    SpillsWellScoped 2 (stageAffProg intRingModel sampleMulCommitProg).spills ∧
    (stageAffProg intRingModel sampleMulCommitProg).spills.length = 1 ∧
    (stageAffProg intRingModel sampleMulCommitProg).spills ≠ [] := by
  refine ⟨?_, rfl, by decide⟩
  exact ⟨rfl, by decide, by decide, trivial⟩

/-- Inspectable first-order suspended `K^-` affine demand functional
$d_0 + \sum_{i} d_i \cdot \alpha_i$ (`0` opaque host Lean closures). -/
structure SyntacticThunkK (R : Type) where
  constDemand  : R
  linearCoeffs : List R
  deriving DecidableEq, Repr

/-- Force a first-order `SyntacticThunkK R` against a demand vector `α : Nat → R`. -/
@[expose] def forceSyntacticThunkK {R : Type} (C : CommRingModel R)
    (t : SyntacticThunkK R) (α : Nat → R) : R :=
  C.add t.constDemand (AffForm.evalLinear C α 0 t.linearCoeffs)

/-- Embed an inspectable `SyntacticThunkK R` into a backwards-compatible `ThunkK (Nat → R) R`. -/
@[expose] def SyntacticThunkK.toThunkK {R : Type} (C : CommRingModel R)
    (t : SyntacticThunkK R) : ThunkK (Nat → R) R :=
  thunkK (forceSyntacticThunkK C t)

/-- Scale the linear demand coefficients of a `SyntacticThunkK R` by a pullback layer weight `w`. -/
@[expose] def SyntacticThunkK.pullWeight {R : Type} (C : CommRingModel R)
    (w : R) (t : SyntacticThunkK R) : SyntacticThunkK R :=
  { constDemand  := t.constDemand
    linearCoeffs := t.linearCoeffs.map (C.mul w) }

/-- First-order inspectable negative co-telescope: a finite chain of linear layer pullback weights
(`0` host Lean closures, `0` committed cells). -/
inductive SyntacticCoTele (R : Type) : Type where
  | id : SyntacticCoTele R
  | pullLayer (weight : R) (rest : SyntacticCoTele R) : SyntacticCoTele R
  deriving DecidableEq, Repr

/-- Concatenate two first-order co-telescopes (`c₁` applied first, then `c₂`). -/
@[expose] def composeSyntacticCoTele {R : Type} :
    SyntacticCoTele R → SyntacticCoTele R → SyntacticCoTele R
  | .id, c₂ => c₂
  | .pullLayer w rest, c₂ => .pullLayer w (composeSyntacticCoTele rest c₂)

/-- Pull a first-order `SyntacticThunkK R` backwards through a `SyntacticCoTele R` purely
syntactically, fusing all linear layers into one inspectable `SyntacticThunkK R`. -/
@[expose] def pullSyntacticCoTele {R : Type} (C : CommRingModel R) :
    SyntacticCoTele R → SyntacticThunkK R → SyntacticThunkK R
  | .id, t => t
  | .pullLayer w rest, t => pullSyntacticCoTele C rest (t.pullWeight C w)

/-- Evaluate the scalar linear operator represented by a `SyntacticCoTele R` on a coterm `α`. -/
@[expose] def evalSyntacticCoTele {R : Type} (C : CommRingModel R) :
    SyntacticCoTele R → R → R
  | .id, α => α
  | .pullLayer w rest, α => evalSyntacticCoTele C rest (C.mul w α)

/-- **Co-Telescope Composition Law (`pullSyntacticCoTele_comp`):**
Pulling a first-order demand thunk through `composeSyntacticCoTele c₁ c₂` is syntactically
identical to pulling through `c₁` and then `c₂`. -/
theorem pullSyntacticCoTele_comp {R : Type} (C : CommRingModel R) :
    (c₁ c₂ : SyntacticCoTele R) → (t : SyntacticThunkK R) →
    pullSyntacticCoTele C (composeSyntacticCoTele c₁ c₂) t =
      pullSyntacticCoTele C c₂ (pullSyntacticCoTele C c₁ t)
  | .id, _, _ => rfl
  | .pullLayer w rest, c₂, t =>
    pullSyntacticCoTele_comp C rest c₂ (t.pullWeight C w)

private theorem evalLinear_pullWeight_aux {R : Type} (C : CommRingModel R)
    (w : R) (α : Nat → R) :
    (cs : List R) → (base : Nat) →
    AffForm.evalLinear C α base (cs.map (C.mul w)) =
      AffForm.evalLinear C (fun i => C.mul w (α i)) base cs
  | [], _ => rfl
  | c :: cs, base => by
    simp only [List.map, AffForm.evalLinear, evalLinear_pullWeight_aux C w α cs (base + 1)]
    rw [C.mul_comm w c, C.mul_assoc]

/-- Semantic soundness of `pullWeight`: pulling a `SyntacticThunkK` across scalar weight `w`
evaluates identically to scaling every input demand `α i` by `w`. -/
theorem forceSyntacticThunkK_pullWeight {R : Type} (C : CommRingModel R)
    (w : R) (t : SyntacticThunkK R) (α : Nat → R) :
    forceSyntacticThunkK C (t.pullWeight C w) α =
      forceSyntacticThunkK C t (fun i => C.mul w (α i)) := by
  simp only [forceSyntacticThunkK, SyntacticThunkK.pullWeight, evalLinear_pullWeight_aux]

private theorem evalSyntacticCoTele_mul {R : Type} (C : CommRingModel R) (w : R) :
    (ct : SyntacticCoTele R) → (x : R) →
    evalSyntacticCoTele C ct (C.mul w x) = C.mul w (evalSyntacticCoTele C ct x)
  | .id, _ => rfl
  | .pullLayer w₂ rest, x => by
    simp only [evalSyntacticCoTele]
    have hComm : C.mul w₂ (C.mul w x) = C.mul w (C.mul w₂ x) := by
      rw [← C.mul_assoc, C.mul_comm w₂ w, C.mul_assoc]
    rw [hComm]
    exact evalSyntacticCoTele_mul C w rest (C.mul w₂ x)

/-- **Semantic Soundness of Co-Telescope Pullback (`forceSyntacticThunkK_pull`):**
Forcing `pullSyntacticCoTele C ct t` on demand vector `α` equals forcing `t` on the pulled-back
demands `fun i => evalSyntacticCoTele C ct (α i)`. -/
theorem forceSyntacticThunkK_pull {R : Type} (C : CommRingModel R) :
    (ct : SyntacticCoTele R) → (t : SyntacticThunkK R) → (α : Nat → R) →
    forceSyntacticThunkK C (pullSyntacticCoTele C ct t) α =
      forceSyntacticThunkK C t (fun i => evalSyntacticCoTele C ct (α i))
  | .id, _, _ => rfl
  | .pullLayer w rest, t, α => by
    simp only [pullSyntacticCoTele, evalSyntacticCoTele]
    rw [forceSyntacticThunkK_pull C rest (t.pullWeight C w) α,
        forceSyntacticThunkK_pullWeight C w t]
    have hEq : (fun i => C.mul w (evalSyntacticCoTele C rest (α i))) =
        (fun i => evalSyntacticCoTele C rest (C.mul w (α i))) := by
      funext i
      exact (evalSyntacticCoTele_mul C w rest (α i)).symm
    rw [hEq]

/-! ## 6. Higher-Order Mode-`M0` Wood/Kovács LNL NbE Stager (`MTy`, `MTerm`, `stageM0`, `stageM0_sound`) -/

/-- Higher-order Mode-`M0` staged meta-types separating static meta values (`scalar`, `bool`, `prod`,
`arr`) from object-level 2LTT `code hasExcl` (where `hasExcl = false` enforces $\Delta = \mathsf{emp}_\ast$
for Wood's right-adjoint closure lock). -/
inductive MTy : Type where
  | scalar
  | bool
  | prod (a b : MTy)
  | arr (dom cod : MTy)
  | code (hasExcl : Bool)
  deriving DecidableEq, Repr, Inhabited

/-- Typed de Bruijn variable into a Mode-`M0` context `Γ : List MTy`. -/
inductive MVar : List MTy → MTy → Type where
  | here  {τ : MTy} {Γ : List MTy} : MVar (τ :: Γ) τ
  | there {hd τ : MTy} {Γ : List MTy} (v : MVar Γ τ) : MVar (hd :: Γ) τ
  deriving DecidableEq, Repr

/-- Intrinsically-typed higher-order Mode-`M0` staged meta-calculus with:
- higher-order meta functions (`lam`, `app`), pairs (`pair`, `fst`, `snd`), conditionals (`iteBool`),
  and static combinator loop unrolling (`foldNat`);
- 2LTT CwF `quote`/`splice` object builders (`codeConst`, `codeVar`, `codeAdd`, `codeSub`,
  `codeScale`, `codeMulCommit`);
- Wood's right-adjoint closure lock (`codeLiftClosureLocked`), statically enforcing `hasExcl = false`
  ($\Delta = \mathsf{emp}_\ast$) when lifting code generators across shared `M0` functions. -/
inductive MTerm (R : Type) : List MTy → MTy → Type where
  | var {Γ τ} (v : MVar Γ τ) : MTerm R Γ τ
  | litScalar {Γ} (c : R) : MTerm R Γ .scalar
  | addScalar {Γ} (a b : MTerm R Γ .scalar) : MTerm R Γ .scalar
  | mulScalar {Γ} (a b : MTerm R Γ .scalar) : MTerm R Γ .scalar
  | litBool {Γ} (b : Bool) : MTerm R Γ .bool
  | lam {Γ dom cod} (body : MTerm R (dom :: Γ) cod) : MTerm R Γ (.arr dom cod)
  | app {Γ dom cod} (fn : MTerm R Γ (.arr dom cod)) (arg : MTerm R Γ dom) : MTerm R Γ cod
  | pair {Γ a b} (fst : MTerm R Γ a) (snd : MTerm R Γ b) : MTerm R Γ (.prod a b)
  | fst {Γ a b} (p : MTerm R Γ (.prod a b)) : MTerm R Γ a
  | snd {Γ a b} (p : MTerm R Γ (.prod a b)) : MTerm R Γ b
  | iteBool {Γ τ} (cond : MTerm R Γ .bool) (tBr eBr : MTerm R Γ τ) : MTerm R Γ τ
  | foldNat {Γ τ} (n : Nat) (init : MTerm R Γ τ) (step : MTerm R Γ (.arr τ τ)) : MTerm R Γ τ
  | codeConst {Γ} (c : MTerm R Γ .scalar) : MTerm R Γ (.code false)
  | codeVar {Γ} (idx : Nat) : MTerm R Γ (.code true)
  | codeAdd {Γ e₁ e₂} (a : MTerm R Γ (.code e₁)) (b : MTerm R Γ (.code e₂)) :
      MTerm R Γ (.code (e₁ || e₂))
  | codeSub {Γ e₁ e₂} (a : MTerm R Γ (.code e₁)) (b : MTerm R Γ (.code e₂)) :
      MTerm R Γ (.code (e₁ || e₂))
  | codeScale {Γ e} (k : MTerm R Γ .scalar) (a : MTerm R Γ (.code e)) :
      MTerm R Γ (.code e)
  | codeMulCommit {Γ e₁ e₂} (tag : UInt64)
      (a : MTerm R Γ (.code e₁)) (b : MTerm R Γ (.code e₂)) :
      MTerm R Γ (.code (e₁ || e₂))
  /-- Lift a closed generator into an arbitrary ambient environment. It cannot
  close over a meta variable, even one hiding a linear read inside a function. -/
  | codeLiftClosureLocked {Γ dom} (f : MTerm R [] (.arr dom (.code false))) :
      MTerm R Γ (.arr dom (.code false))

/-- ANF let-insertion computation threading next cell variable counter `curVars` and emitting
bilinear spills plus a virtual `AffForm R nextVars`. -/
abbrev ANFComp (R : Type) : Type :=
  (curVars : Nat) → Sigma (fun nextVars : Nat => List (CellSpill R) × AffForm R nextVars)

@[expose] def anfConst {R : Type} (c : R) : ANFComp R :=
  fun curVars => ⟨curVars, ([], AffForm.const curVars c)⟩

@[expose] def anfVar {R : Type} (C : CommRingModel R) (idx : Nat) : ANFComp R :=
  fun curVars => ⟨curVars, ([], AffForm.var C curVars idx)⟩

@[expose] def anfAdd {R : Type} (C : CommRingModel R) (a b : ANFComp R) : ANFComp R :=
  fun curVars =>
    let ⟨v₁, (sp₁, fa)⟩ := a curVars
    let ⟨v₂, (sp₂, fb)⟩ := b v₁
    ⟨v₂, (sp₁ ++ sp₂, AffForm.add C (AffForm.castGrow v₂ fa) fb)⟩

@[expose] def anfSub {R : Type} (C : CommRingModel R) (a b : ANFComp R) : ANFComp R :=
  fun curVars =>
    let ⟨v₁, (sp₁, fa)⟩ := a curVars
    let ⟨v₂, (sp₂, fb)⟩ := b v₁
    ⟨v₂, (sp₁ ++ sp₂, AffForm.sub C (AffForm.castGrow v₂ fa) fb)⟩

@[expose] def anfScale {R : Type} (C : CommRingModel R) (k : R) (a : ANFComp R) : ANFComp R :=
  fun curVars =>
    let ⟨v₁, (sp₁, fa)⟩ := a curVars
    ⟨v₁, (sp₁, AffForm.scale C k fa)⟩

@[expose] def anfMulCommit {R : Type} (C : CommRingModel R) (tag : UInt64)
    (a b : ANFComp R) : ANFComp R :=
  fun curVars =>
    let ⟨v₁, (sp₁, fa)⟩ := a curVars
    let ⟨v₂, (sp₂, fb)⟩ := b v₁
    let spill : CellSpill R :=
      { slotIdx := v₂
        tagWord := tag
        lhs     := AffForm.castGrow v₂ fa
        rhs     := fb }
    ⟨v₂ + 1, (sp₁ ++ sp₂ ++ [spill], AffForm.var C (v₂ + 1) v₂)⟩

/-- NbE semantic staging domain for `MTy`: `.arr` evaluates as an actual higher-order meta
transformation, while `.code _` evaluates as a suspended ANF let-insertion computation `ANFComp R`. -/
@[expose] def SemM0 (R : Type) : MTy → Type
  | .scalar   => R
  | .bool     => Bool
  | .prod a b => SemM0 R a × SemM0 R b
  | .arr a b  => SemM0 R a → SemM0 R b
  | .code _   => ANFComp R

/-- Typed staging environment for `MTerm` evaluation. -/
inductive SemEnvM0 (R : Type) : List MTy → Type where
  | nil : SemEnvM0 R []
  | cons {τ : MTy} {Γ : List MTy} (v : SemM0 R τ) (rest : SemEnvM0 R Γ) :
      SemEnvM0 R (τ :: Γ)

@[expose] def lookupSemM0 {R : Type} {Γ : List MTy} {τ : MTy} :
    SemEnvM0 R Γ → MVar Γ τ → SemM0 R τ
  | .cons v _, .here => v
  | .cons _ rest, .there idx => lookupSemM0 rest idx

@[expose] def iterateN {α : Type} : Nat → (α → α) → α → α
  | 0, _, x => x
  | n + 1, f, x => f (iterateN n f x)

/-- Higher-order Mode-`M0` NbE evaluator normalizing all `.lam`/`.app`/`.pair`/`.iteBool`/`.foldNat`
redexes away completely at staging time. -/
@[expose] def evalM0 {R : Type} (C : CommRingModel R) {Γ : List MTy} {τ : MTy}
    (ρ : SemEnvM0 R Γ) : MTerm R Γ τ → SemM0 R τ
  | .var v => lookupSemM0 ρ v
  | .litScalar c => c
  | .addScalar a b => C.add (evalM0 C ρ a) (evalM0 C ρ b)
  | .mulScalar a b => C.mul (evalM0 C ρ a) (evalM0 C ρ b)
  | .litBool b => b
  | .lam body => fun x => evalM0 C (.cons x ρ) body
  | .app fn arg => (evalM0 C ρ fn) (evalM0 C ρ arg)
  | .pair a b => (evalM0 C ρ a, evalM0 C ρ b)
  | .fst p => (evalM0 C ρ p).1
  | .snd p => (evalM0 C ρ p).2
  | .iteBool cond tBr eBr =>
    match evalM0 C ρ cond with
    | true => evalM0 C ρ tBr
    | false => evalM0 C ρ eBr
  | .foldNat n init step => iterateN n (evalM0 C ρ step) (evalM0 C ρ init)
  | .codeConst c => anfConst (evalM0 C ρ c)
  | .codeVar idx => anfVar C idx
  | .codeAdd a b => anfAdd C (evalM0 C ρ a) (evalM0 C ρ b)
  | .codeSub a b => anfSub C (evalM0 C ρ a) (evalM0 C ρ b)
  | .codeScale k a => anfScale C (evalM0 C ρ k) (evalM0 C ρ a)
  | .codeMulCommit tag a b => anfMulCommit C tag (evalM0 C ρ a) (evalM0 C ρ b)
  | .codeLiftClosureLocked f => evalM0 C .nil f

/-- **Higher-Order Mode-`M0` Wood/Kovács LNL NbE Stager (`stageM0`):**
Normalizes any closed higher-order `t : MTerm R [] (.code false)` into a flat first-order
`StagedSlab R 0` with **zero runtime closures** and constant folding on closed affine expressions. -/
@[expose] def stageM0 {R : Type} (C : CommRingModel R)
    (t : MTerm R [] (.code false)) : StagedSlab R 0 :=
  let ⟨totalVars, (spills, outForm)⟩ := evalM0 C .nil t 0
  { totalVars := totalVars, spills := spills, outForm := outForm }

/-- Direct mathematical denotation domain for `MTy` (`code` denotes a cell-environment valuation). -/
@[expose] def DenM0 (R : Type) : MTy → Type
  | .scalar   => R
  | .bool     => Bool
  | .prod a b => DenM0 R a × DenM0 R b
  | .arr a b  => DenM0 R a → DenM0 R b
  | .code _   => (Nat → R) → R

inductive DenEnvM0 (R : Type) : List MTy → Type where
  | nil : DenEnvM0 R []
  | cons {τ : MTy} {Γ : List MTy} (v : DenM0 R τ) (rest : DenEnvM0 R Γ) :
      DenEnvM0 R (τ :: Γ)

@[expose] def lookupDenM0 {R : Type} {Γ : List MTy} {τ : MTy} :
    DenEnvM0 R Γ → MVar Γ τ → DenM0 R τ
  | .cons v _, .here => v
  | .cons _ rest, .there idx => lookupDenM0 rest idx

/-- Direct mathematical denotation of a higher-order `MTerm R Γ τ`. -/
@[expose] def denoteM0 {R : Type} (C : CommRingModel R) {Γ : List MTy} {τ : MTy}
    (ρ : DenEnvM0 R Γ) : MTerm R Γ τ → DenM0 R τ
  | .var v => lookupDenM0 ρ v
  | .litScalar c => c
  | .addScalar a b => C.add (denoteM0 C ρ a) (denoteM0 C ρ b)
  | .mulScalar a b => C.mul (denoteM0 C ρ a) (denoteM0 C ρ b)
  | .litBool b => b
  | .lam body => fun x => denoteM0 C (.cons x ρ) body
  | .app fn arg => (denoteM0 C ρ fn) (denoteM0 C ρ arg)
  | .pair a b => (denoteM0 C ρ a, denoteM0 C ρ b)
  | .fst p => (denoteM0 C ρ p).1
  | .snd p => (denoteM0 C ρ p).2
  | .iteBool cond tBr eBr =>
    match denoteM0 C ρ cond with
    | true => denoteM0 C ρ tBr
    | false => denoteM0 C ρ eBr
  | .foldNat n init step => iterateN n (denoteM0 C ρ step) (denoteM0 C ρ init)
  | .codeConst c => fun _ => denoteM0 C ρ c
  | .codeVar idx => fun env => env idx
  | .codeAdd a b => fun env => C.add (denoteM0 C ρ a env) (denoteM0 C ρ b env)
  | .codeSub a b => fun env => C.add (denoteM0 C ρ a env) (C.neg (denoteM0 C ρ b env))
  | .codeScale k a => fun env => C.mul (denoteM0 C ρ k) (denoteM0 C ρ a env)
  | .codeMulCommit _ a b => fun env => C.mul (denoteM0 C ρ a env) (denoteM0 C ρ b env)
  | .codeLiftClosureLocked f => denoteM0 C .nil f

/-- Closed mathematical value of a pure (`hasExcl = false`) closed `MTerm R [] (.code false)`. -/
@[expose] def denoteM0Closed {R : Type} (C : CommRingModel R)
    (t : MTerm R [] (.code false)) : R :=
  denoteM0 C .nil t (fun _ => C.zero)

/-- Kripke ANF adequacy invariant at support ceiling `bound`:
the denotation depends only on inputs `< bound`, and running `comp curVars` for any
`curVars ≥ bound` produces well-scoped spills preserving `< curVars` and evaluating to `den`. -/
@[expose] def ANFValidAt {R : Type} (C : CommRingModel R) (comp : ANFComp R)
    (den : (Nat → R) → R) (bound : Nat) : Prop :=
  (∀ env₁ env₂ : Nat → R, (∀ i < bound, env₁ i = env₂ i) → den env₁ = den env₂) ∧
  ∀ curVars : Nat, bound ≤ curVars →
    let res := comp curVars
    res.1 = curVars + res.2.1.length ∧
    res.2.2.coeffs.length ≤ res.1 ∧
    SpillsWellScoped curVars res.2.1 ∧
    (∀ env : Nat → R, ∀ i < curVars, execSpills C env res.2.1 i = env i) ∧
    (∀ env : Nat → R, AffForm.eval C (execSpills C env res.2.1) res.2.2 = den env)

/-- Closed non-degenerate witness for `ANFValidAt` (on a genuine `anfMulCommit` computation). -/
theorem anfValidAt_concrete_witness :
    ANFValidAt intRingModel
      (anfMulCommit intRingModel 0x42 (anfConst 3) (anfConst 5))
      (fun _ => 15) 0 := by
  refine ⟨fun _ _ _ => rfl, fun curVars _ => ?_⟩
  refine ⟨by simp [anfMulCommit, anfConst], ?_, ?_, ?_, ?_⟩
  · simp [anfMulCommit, anfConst, AffForm.var, basisCoeffs_length]
  · refine ⟨rfl, by simp [AffForm.const, AffForm.castGrow],
      by simp [AffForm.const], trivial⟩
  · intro env i hi
    simp only [anfMulCommit, anfConst, List.nil_append, execSpills]
    have hNe : (i == curVars) = false := beq_eq_false_iff_ne.mpr (Nat.ne_of_lt hi)
    simp [hNe]
  · intro env
    simp [anfMulCommit, anfConst, execSpills, AffForm.eval_var, AffForm.eval_castGrow,
      AffForm.eval_const, intRingModel]

/-- Kripke logical relation for `.code hasExcl`:
- `hasExcl = false` ($\Delta = \mathsf{emp}_\ast$) enforces `bound = 0`;
- `hasExcl = true` permits a finite exclusive-cell support bound `bound`. -/
@[expose] def RelCode {R : Type} (C : CommRingModel R) :
    (hasExcl : Bool) → ANFComp R → ((Nat → R) → R) → Prop
  | false, comp, den => ANFValidAt C comp den 0
  | true,  comp, den => ∃ bound : Nat, ANFValidAt C comp den bound

/-- Kripke logical relation `RelM0` across all higher-order `MTy`s (`scalar`, `bool`, `prod`,
`arr`, `code`). -/
@[expose] def RelM0 {R : Type} (C : CommRingModel R) :
    (τ : MTy) → SemM0 R τ → DenM0 R τ → Prop
  | .scalar,   s, d => s = d
  | .bool,     s, d => s = d
  | .prod a b, s, d => RelM0 C a s.1 d.1 ∧ RelM0 C b s.2 d.2
  | .arr a b,  f, g => ∀ x y, RelM0 C a x y → RelM0 C b (f x) (g y)
  | .code e,   s, d => RelCode C e s d

/-- Pointwise logical relation on higher-order environments. -/
@[expose] def RelEnvM0 {R : Type} (C : CommRingModel R) :
    {Γ : List MTy} → SemEnvM0 R Γ → DenEnvM0 R Γ → Prop
  | [], .nil, .nil => True
  | τ :: _, .cons s ss, .cons d ds => RelM0 C τ s d ∧ RelEnvM0 C ss ds

/-- Closed non-degenerate witness for `RelCode` (on `hasExcl = false` with an `anfMulCommit` spill). -/
theorem relCode_concrete_witness :
    RelCode intRingModel false
      (anfMulCommit intRingModel 0x42 (anfConst 3) (anfConst 5))
      (fun _ => 15) :=
  anfValidAt_concrete_witness

/-- Closed non-empty witness for `RelEnvM0` (on a 1-entry scalar environment). -/
theorem relEnvM0_concrete_witness :
    RelEnvM0 intRingModel
      (SemEnvM0.cons (τ := .scalar) (7 : Int) .nil)
      (DenEnvM0.cons (τ := .scalar) (7 : Int) .nil) :=
  ⟨rfl, trivial⟩

private theorem relEnvM0_lookup {R : Type} (C : CommRingModel R) :
    {Γ : List MTy} → {τ : MTy} →
    (ρs : SemEnvM0 R Γ) → (ρd : DenEnvM0 R Γ) →
    RelEnvM0 C ρs ρd → (v : MVar Γ τ) →
    RelM0 C τ (lookupSemM0 ρs v) (lookupDenM0 ρd v)
  | _ :: _, _, .cons _ _, .cons _ _, hRel, .here => hRel.1
  | _ :: _, _, .cons _ rs, .cons _ rd, hRel, .there v => relEnvM0_lookup C rs rd hRel.2 v

private theorem anfConst_valid {R : Type} (C : CommRingModel R) (c : R) :
    ANFValidAt C (anfConst c) (fun _ => c) 0 :=
  ⟨fun _ _ _ => rfl, fun curVars _ =>
    ⟨(Nat.add_zero curVars).symm, Nat.zero_le _, trivial,
      (fun _ _ _ => rfl), (fun env => AffForm.eval_const C curVars env c)⟩⟩

private theorem anfVar_valid {R : Type} (C : CommRingModel R) (idx : Nat) :
    ANFValidAt C (anfVar C idx) (fun env => env idx) (idx + 1) := by
  refine ⟨fun env₁ env₂ hAg => hAg idx (Nat.lt_succ_self idx), fun curVars hLe => ?_⟩
  refine ⟨(Nat.add_zero curVars).symm, ?_, trivial, (fun _ _ _ => rfl),
    (fun env => AffForm.eval_var C curVars env idx)⟩
  simp only [anfVar, AffForm.var, basisCoeffs_length]
  exact hLe

private theorem anfAdd_valid {R : Type} (C : CommRingModel R)
    {a b : ANFComp R} {da db : (Nat → R) → R} {b₁ b₂ : Nat}
    (ha : ANFValidAt C a da b₁) (hb : ANFValidAt C b db b₂) :
    ANFValidAt C (anfAdd C a b) (fun env => C.add (da env) (db env)) (Nat.max b₁ b₂) := by
  obtain ⟨hIndA, hRunA⟩ := ha
  obtain ⟨hIndB, hRunB⟩ := hb
  refine ⟨fun env₁ env₂ hAg => ?_, fun curVars hLe => ?_⟩
  · have hA := hIndA env₁ env₂ (fun i hi => hAg i (Nat.lt_of_lt_of_le hi (Nat.le_max_left b₁ b₂)))
    have hB := hIndB env₁ env₂ (fun i hi => hAg i (Nat.lt_of_lt_of_le hi (Nat.le_max_right b₁ b₂)))
    dsimp only
    rw [hA, hB]
  · have hLe1 : b₁ ≤ curVars := Nat.le_trans (Nat.le_max_left b₁ b₂) hLe
    obtain ⟨hV1, hLen1, hWs1, hPres1, hEval1⟩ := hRunA curVars hLe1
    rcases hA : a curVars with ⟨v₁, sp₁, fa⟩
    rw [hA] at hV1 hLen1 hWs1 hPres1 hEval1
    dsimp only at hV1 hLen1 hWs1 hPres1 hEval1
    have hCurLe1 : curVars ≤ v₁ := by omega
    have hLe2 : b₂ ≤ v₁ := Nat.le_trans (Nat.le_trans (Nat.le_max_right b₁ b₂) hLe) hCurLe1
    obtain ⟨hV2, hLen2, hWs2, hPres2, hEval2⟩ := hRunB v₁ hLe2
    rcases hB : b v₁ with ⟨v₂, sp₂, fb⟩
    rw [hB] at hV2 hLen2 hWs2 hPres2 hEval2
    dsimp only at hV2 hLen2 hWs2 hPres2 hEval2
    have h1Le2 : v₁ ≤ v₂ := by omega
    dsimp only [anfAdd]
    rw [hA]; dsimp only; rw [hB]; dsimp only
    refine ⟨by simp [List.length_append]; omega, ?_, ?_, ?_, ?_⟩
    · exact zipAddCoeffs_length_le C fa.coeffs fb.coeffs v₂ (Nat.le_trans hLen1 h1Le2) hLen2
    · exact spillsWellScoped_append curVars sp₁ sp₂ hWs1 (hV1 ▸ hWs2)
    · intro env i hi
      rw [execSpills_append, hPres2 (execSpills C env sp₁) i (Nat.lt_of_lt_of_le hi hCurLe1), hPres1 env i hi]
    · intro env
      let env₁ := execSpills C env sp₁
      let env₂ := execSpills C env₁ sp₂
      rw [execSpills_append, AffForm.eval_add, AffForm.eval_castGrow]
      have hFaPres : AffForm.eval C env₂ fa = AffForm.eval C env₁ fa :=
        eval_agree_below C env₂ env₁ fa v₁ hLen1 (fun i hi => hPres2 env₁ i hi)
      have hBPres : db env₁ = db env :=
        hIndB env₁ env (fun i hi => hPres1 env i (Nat.lt_of_lt_of_le hi (Nat.le_trans (Nat.le_max_right b₁ b₂) hLe)))
      rw [hFaPres, hEval1 env, hEval2 env₁, hBPres]

private theorem anfSub_valid {R : Type} (C : CommRingModel R)
    {a b : ANFComp R} {da db : (Nat → R) → R} {b₁ b₂ : Nat}
    (ha : ANFValidAt C a da b₁) (hb : ANFValidAt C b db b₂) :
    ANFValidAt C (anfSub C a b) (fun env => C.add (da env) (C.neg (db env))) (Nat.max b₁ b₂) := by
  obtain ⟨hIndA, hRunA⟩ := ha
  obtain ⟨hIndB, hRunB⟩ := hb
  refine ⟨fun env₁ env₂ hAg => ?_, fun curVars hLe => ?_⟩
  · have hA := hIndA env₁ env₂ (fun i hi => hAg i (Nat.lt_of_lt_of_le hi (Nat.le_max_left b₁ b₂)))
    have hB := hIndB env₁ env₂ (fun i hi => hAg i (Nat.lt_of_lt_of_le hi (Nat.le_max_right b₁ b₂)))
    dsimp only
    rw [hA, hB]
  · have hLe1 : b₁ ≤ curVars := Nat.le_trans (Nat.le_max_left b₁ b₂) hLe
    obtain ⟨hV1, hLen1, hWs1, hPres1, hEval1⟩ := hRunA curVars hLe1
    rcases hA : a curVars with ⟨v₁, sp₁, fa⟩
    rw [hA] at hV1 hLen1 hWs1 hPres1 hEval1
    dsimp only at hV1 hLen1 hWs1 hPres1 hEval1
    have hCurLe1 : curVars ≤ v₁ := by omega
    have hLe2 : b₂ ≤ v₁ := Nat.le_trans (Nat.le_trans (Nat.le_max_right b₁ b₂) hLe) hCurLe1
    obtain ⟨hV2, hLen2, hWs2, hPres2, hEval2⟩ := hRunB v₁ hLe2
    rcases hB : b v₁ with ⟨v₂, sp₂, fb⟩
    rw [hB] at hV2 hLen2 hWs2 hPres2 hEval2
    dsimp only at hV2 hLen2 hWs2 hPres2 hEval2
    have h1Le2 : v₁ ≤ v₂ := by omega
    dsimp only [anfSub]
    rw [hA]; dsimp only; rw [hB]; dsimp only
    refine ⟨by simp [List.length_append]; omega, ?_, ?_, ?_, ?_⟩
    · unfold AffForm.sub AffForm.add AffForm.neg AffForm.castGrow
      dsimp only
      refine zipAddCoeffs_length_le C fa.coeffs (fb.coeffs.map C.neg) v₂ (Nat.le_trans hLen1 h1Le2) ?_
      rw [List.length_map]; exact hLen2
    · exact spillsWellScoped_append curVars sp₁ sp₂ hWs1 (hV1 ▸ hWs2)
    · intro env i hi
      rw [execSpills_append, hPres2 (execSpills C env sp₁) i (Nat.lt_of_lt_of_le hi hCurLe1), hPres1 env i hi]
    · intro env
      let env₁ := execSpills C env sp₁
      let env₂ := execSpills C env₁ sp₂
      rw [execSpills_append, AffForm.eval_sub, AffForm.eval_castGrow]
      have hFaPres : AffForm.eval C env₂ fa = AffForm.eval C env₁ fa :=
        eval_agree_below C env₂ env₁ fa v₁ hLen1 (fun i hi => hPres2 env₁ i hi)
      have hBPres : db env₁ = db env :=
        hIndB env₁ env (fun i hi => hPres1 env i (Nat.lt_of_lt_of_le hi (Nat.le_trans (Nat.le_max_right b₁ b₂) hLe)))
      rw [hFaPres, hEval1 env, hEval2 env₁, hBPres]

private theorem anfScale_valid {R : Type} (C : CommRingModel R)
    (k : R) {a : ANFComp R} {da : (Nat → R) → R} {b : Nat}
    (ha : ANFValidAt C a da b) :
    ANFValidAt C (anfScale C k a) (fun env => C.mul k (da env)) b := by
  obtain ⟨hIndA, hRunA⟩ := ha
  refine ⟨fun env₁ env₂ hAg => congrArg (C.mul k) (hIndA env₁ env₂ hAg), fun curVars hLe => ?_⟩
  obtain ⟨hV1, hLen1, hWs1, hPres1, hEval1⟩ := hRunA curVars hLe
  rcases hA : a curVars with ⟨v₁, sp₁, fa⟩
  rw [hA] at hV1 hLen1 hWs1 hPres1 hEval1
  dsimp only at hV1 hLen1 hWs1 hPres1 hEval1
  dsimp only [anfScale]
  rw [hA]; dsimp only
  refine ⟨hV1, ?_, hWs1, hPres1, ?_⟩
  · simp only [AffForm.scale, List.length_map]; exact hLen1
  · intro env; rw [AffForm.eval_scale, hEval1 env]

private theorem anfMulCommit_valid {R : Type} (C : CommRingModel R) (tag : UInt64)
    {a b : ANFComp R} {da db : (Nat → R) → R} {b₁ b₂ : Nat}
    (ha : ANFValidAt C a da b₁) (hb : ANFValidAt C b db b₂) :
    ANFValidAt C (anfMulCommit C tag a b) (fun env => C.mul (da env) (db env)) (Nat.max b₁ b₂) := by
  obtain ⟨hIndA, hRunA⟩ := ha
  obtain ⟨hIndB, hRunB⟩ := hb
  refine ⟨fun env₁ env₂ hAg => ?_, fun curVars hLe => ?_⟩
  · have hA := hIndA env₁ env₂ (fun i hi => hAg i (Nat.lt_of_lt_of_le hi (Nat.le_max_left b₁ b₂)))
    have hB := hIndB env₁ env₂ (fun i hi => hAg i (Nat.lt_of_lt_of_le hi (Nat.le_max_right b₁ b₂)))
    dsimp only
    rw [hA, hB]
  · have hLe1 : b₁ ≤ curVars := Nat.le_trans (Nat.le_max_left b₁ b₂) hLe
    obtain ⟨hV1, hLen1, hWs1, hPres1, hEval1⟩ := hRunA curVars hLe1
    rcases hA : a curVars with ⟨v₁, sp₁, fa⟩
    rw [hA] at hV1 hLen1 hWs1 hPres1 hEval1
    dsimp only at hV1 hLen1 hWs1 hPres1 hEval1
    have hCurLe1 : curVars ≤ v₁ := by omega
    have hLe2 : b₂ ≤ v₁ := Nat.le_trans (Nat.le_trans (Nat.le_max_right b₁ b₂) hLe) hCurLe1
    obtain ⟨hV2, hLen2, hWs2, hPres2, hEval2⟩ := hRunB v₁ hLe2
    rcases hB : b v₁ with ⟨v₂, sp₂, fb⟩
    rw [hB] at hV2 hLen2 hWs2 hPres2 hEval2
    dsimp only at hV2 hLen2 hWs2 hPres2 hEval2
    have h1Le2 : v₁ ≤ v₂ := by omega
    dsimp only [anfMulCommit]
    rw [hA]; dsimp only; rw [hB]; dsimp only
    refine ⟨by simp [List.length_append]; omega, ?_, ?_, ?_, ?_⟩
    · simp [AffForm.var, basisCoeffs_length]
    · have hWs12 : SpillsWellScoped curVars (sp₁ ++ sp₂) :=
        spillsWellScoped_append curVars sp₁ sp₂ hWs1 (hV1 ▸ hWs2)
      apply spillsWellScoped_append curVars (sp₁ ++ sp₂) _ hWs12
      have hCurEq : curVars + (sp₁ ++ sp₂).length = v₂ := by simp [List.length_append]; omega
      rw [hCurEq]
      exact ⟨rfl, Nat.le_trans hLen1 h1Le2, hLen2, trivial⟩
    · intro env i hi
      rw [execSpills_append, execSpills_append]
      simp only [execSpills]
      have hNe : (i == v₂) = false :=
        beq_eq_false_iff_ne.mpr (Nat.ne_of_lt (Nat.lt_of_lt_of_le hi (Nat.le_trans hCurLe1 h1Le2)))
      rw [hNe]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hPres2 (execSpills C env sp₁) i (Nat.lt_of_lt_of_le hi hCurLe1), hPres1 env i hi]
    · intro env
      let env₁ := execSpills C env sp₁
      let env₂ := execSpills C env₁ sp₂
      rw [execSpills_append, execSpills_append]
      simp only [execSpills, AffForm.eval_var, beq_self_eq_true, ↓reduceIte, AffForm.eval_castGrow]
      have hFaPres : AffForm.eval C env₂ fa = AffForm.eval C env₁ fa :=
        eval_agree_below C env₂ env₁ fa v₁ hLen1 (fun i hi => hPres2 env₁ i hi)
      have hBPres : db env₁ = db env :=
        hIndB env₁ env (fun i hi => hPres1 env i (Nat.lt_of_lt_of_le hi (Nat.le_trans (Nat.le_max_right b₁ b₂) hLe)))
      rw [hFaPres, hEval1 env, hEval2 env₁, hBPres]

private theorem relCode_bin_combine {R : Type} (C : CommRingModel R)
    {e₁ e₂ : Bool} {a b : ANFComp R} {da db : (Nat → R) → R}
    {comb : ANFComp R} {dComb : (Nat → R) → R}
    (hStep : ∀ b₁ b₂, ANFValidAt C a da b₁ → ANFValidAt C b db b₂ →
      ANFValidAt C comb dComb (Nat.max b₁ b₂))
    (ha : RelCode C e₁ a da) (hb : RelCode C e₂ b db) :
    RelCode C (e₁ || e₂) comb dComb := by
  cases e₁ <;> cases e₂
  · exact hStep 0 0 ha hb
  · obtain ⟨b₂, hb₂⟩ := hb
    exact ⟨Nat.max 0 b₂, hStep 0 b₂ ha hb₂⟩
  · obtain ⟨b₁, hb₁⟩ := ha
    exact ⟨Nat.max b₁ 0, hStep b₁ 0 hb₁ hb⟩
  · obtain ⟨b₁, hb₁⟩ := ha
    obtain ⟨b₂, hb₂⟩ := hb
    exact ⟨Nat.max b₁ b₂, hStep b₁ b₂ hb₁ hb₂⟩

private theorem iterateN_rel {R : Type} (C : CommRingModel R) {τ : MTy} :
    (n : Nat) → {fs : SemM0 R τ → SemM0 R τ} → {fd : DenM0 R τ → DenM0 R τ} →
    (∀ x y, RelM0 C τ x y → RelM0 C τ (fs x) (fd y)) →
    {xs : SemM0 R τ} → {xd : DenM0 R τ} →
    RelM0 C τ xs xd →
    RelM0 C τ (iterateN n fs xs) (iterateN n fd xd)
  | 0, _, _, _, _, _, hInit => hInit
  | n + 1, _, _, hStep, _, _, hInit =>
    hStep _ _ (iterateN_rel C n hStep hInit)

/-- **Fundamental Theorem of the Higher-Order Mode-`M0` Logical Relation (`evalM0_rel`):**
Every well-typed higher-order `MTerm R Γ τ` relates its NbE staging result `evalM0` to its
mathematical denotation `denoteM0` across all `MTy`s (`arr`, `prod`, `code`). -/
theorem evalM0_rel {R : Type} (C : CommRingModel R) {Γ : List MTy} {τ : MTy}
    (t : MTerm R Γ τ) :
    ∀ (ρs : SemEnvM0 R Γ) (ρd : DenEnvM0 R Γ),
      RelEnvM0 C ρs ρd →
      RelM0 C τ (evalM0 C ρs t) (denoteM0 C ρd t) := by
  induction t with
  | var v =>
    intro ρs ρd hEnv
    exact relEnvM0_lookup C ρs ρd hEnv v
  | litScalar _ => intro _ _ _; rfl
  | addScalar _ _ iha ihb =>
    intro ρs ρd hEnv
    simp only [evalM0, denoteM0, RelM0]
    rw [iha ρs ρd hEnv, ihb ρs ρd hEnv]
  | mulScalar _ _ iha ihb =>
    intro ρs ρd hEnv
    simp only [evalM0, denoteM0, RelM0]
    rw [iha ρs ρd hEnv, ihb ρs ρd hEnv]
  | litBool _ => intro _ _ _; rfl
  | lam _ ih =>
    intro ρs ρd hEnv x y hxy
    exact ih (.cons x ρs) (.cons y ρd) ⟨hxy, hEnv⟩
  | app _ _ ihf iha =>
    intro ρs ρd hEnv
    exact ihf ρs ρd hEnv _ _ (iha ρs ρd hEnv)
  | pair _ _ iha ihb =>
    intro ρs ρd hEnv
    exact ⟨iha ρs ρd hEnv, ihb ρs ρd hEnv⟩
  | fst _ ih =>
    intro ρs ρd hEnv
    exact (ih ρs ρd hEnv).1
  | snd _ ih =>
    intro ρs ρd hEnv
    exact (ih ρs ρd hEnv).2
  | iteBool cond tBr eBr ihc iht ihe =>
    intro ρs ρd hEnv
    have hc : evalM0 C ρs cond = denoteM0 C ρd cond := ihc ρs ρd hEnv
    simp only [evalM0, denoteM0]
    rw [hc]
    cases denoteM0 C ρd cond with
    | true => exact iht ρs ρd hEnv
    | false => exact ihe ρs ρd hEnv
  | foldNat n _ _ ihi ihs =>
    intro ρs ρd hEnv
    exact iterateN_rel C n (ihs ρs ρd hEnv) (ihi ρs ρd hEnv)
  | codeConst c ih =>
    intro ρs ρd hEnv
    have hc : evalM0 C ρs c = denoteM0 C ρd c := ih ρs ρd hEnv
    simp only [evalM0, denoteM0, RelM0, RelCode, hc]
    exact anfConst_valid C _
  | codeVar idx =>
    intro _ _ _
    exact ⟨idx + 1, anfVar_valid C idx⟩
  | codeAdd _ _ iha ihb =>
    intro ρs ρd hEnv
    exact relCode_bin_combine C (fun _ _ => anfAdd_valid C) (iha ρs ρd hEnv) (ihb ρs ρd hEnv)
  | codeSub _ _ iha ihb =>
    intro ρs ρd hEnv
    exact relCode_bin_combine C (fun _ _ => anfSub_valid C) (iha ρs ρd hEnv) (ihb ρs ρd hEnv)
  | @codeScale _ e k a ihk iha =>
    intro ρs ρd hEnv
    have hk : evalM0 C ρs k = denoteM0 C ρd k := ihk ρs ρd hEnv
    have ha := iha ρs ρd hEnv
    simp only [evalM0, denoteM0, RelM0, hk]
    cases e with
    | false => exact anfScale_valid C _ ha
    | true =>
      obtain ⟨b, hb⟩ := ha
      exact ⟨b, anfScale_valid C _ hb⟩
  | codeMulCommit tag _ _ iha ihb =>
    intro ρs ρd hEnv
    exact relCode_bin_combine C (fun _ _ => anfMulCommit_valid C tag) (iha ρs ρd hEnv) (ihb ρs ρd hEnv)
  | codeLiftClosureLocked _ ih =>
    intro _ _ _
    exact ih .nil .nil trivial

/-- No ambient environment is captured. Even when the closure is used in
two unrelated contexts its ANF is identical and its support bound is zero.
The bound gives independence of every input cell by ANFValidAt. -/
theorem codeLiftClosureLocked_aligns_fip_closure_lock {R : Type} (C : CommRingModel R)
    {Γ Δ : List MTy} {dom : MTy} (ρ : SemEnvM0 R Γ) (δ : SemEnvM0 R Δ)
    (f : MTerm R [] (.arr dom (.code false))) (x : SemM0 R dom) (y : DenM0 R dom)
    (h : RelM0 C dom x y) :
    evalM0 C ρ (.codeLiftClosureLocked f) x = evalM0 C δ (.codeLiftClosureLocked f) x ∧
    ANFValidAt C (evalM0 C ρ (.codeLiftClosureLocked f) x) (denoteM0 C .nil f y) 0 :=
  ⟨rfl, evalM0_rel C f .nil .nil trivial x y h⟩

/-- Closed witness for `RelM0` on a higher-order function `arr (.code false) (.code false)`. -/
theorem relM0_higher_order_witness :
    RelM0 intRingModel (.arr (.code false) (.code false))
      (evalM0 intRingModel .nil (.lam (.codeAdd (.var .here) (.codeConst (.litScalar 1)))))
      (denoteM0 intRingModel .nil (.lam (.codeAdd (.var .here) (.codeConst (.litScalar 1))))) :=
  evalM0_rel intRingModel (.lam (.codeAdd (.var .here) (.codeConst (.litScalar 1)))) .nil .nil trivial

/-- **Higher-Order Mode-`M0` Staging Soundness (`stageM0_sound`):**
For every closed higher-order `t : MTerm R [] (.code false)`, `stageM0 C t` emits a well-scoped
first-order `StagedSlab R 0` with zero runtime closures that evaluates under `evalStagedSlab` to the
exact mathematical denotation `denoteM0Closed C t` (and `denoteM0 C .nil t env` for any `env`). -/
theorem stageM0_sound {R : Type} (C : CommRingModel R)
    (t : MTerm R [] (.code false)) (env : Nat → R) :
    let slab := stageM0 C t
    evalStagedSlab C env slab = denoteM0Closed C t ∧
    evalStagedSlab C env slab = denoteM0 C .nil t env ∧
    SpillsWellScoped 0 slab.spills ∧
    slab.outForm.coeffs.length ≤ slab.totalVars ∧
    slab.totalVars = slab.spills.length := by
  obtain ⟨hIndep, hRun⟩ := evalM0_rel C t .nil .nil trivial
  obtain ⟨hV, hLen, hWs, _, hEval⟩ := hRun 0 (Nat.le_refl 0)
  unfold stageM0 evalStagedSlab denoteM0Closed
  rcases hGo : evalM0 C .nil t 0 with ⟨tv, sp, out⟩
  rw [hGo] at hV hLen hWs hEval
  dsimp only at hV hLen hWs hEval ⊢
  have hEnvEq : denoteM0 C .nil t env = denoteM0 C .nil t (fun _ => C.zero) :=
    hIndep env (fun _ => C.zero) (fun _ hi => absurd hi (Nat.not_lt_zero _))
  refine ⟨(hEval env).trans hEnvEq, hEval env, hWs, hLen, by simpa using hV⟩

/-- **End-to-End Higher-Order `stageM0` → `Aurora.Core.Syntax.Term` Soundness (`stageM0_toCoreTerm_sound`):**
Lowering `stageM0 (Sig.ring r) t` through `stageSlabToCoreTerm` emits a closed-`Δ`
`Aurora.Core.Syntax.Term` that never traps under `evalSem`, returns `denoteM0Closed (Sig.ring r) t`,
and commits strictly `(stageM0 (Sig.ring r) t).spills.length` cells. -/
theorem stageM0_toCoreTerm_sound (Sig : AlgSig) (r : Sig.Regime)
    (pIn : Nat) (holder : CommitHolder)
    (t : MTerm (Sig.Carrier r) [] (.code false)) (st : MachineState) :
    let slab := stageM0 (Sig.ring r) t
    let term := stageSlabToCoreTerm Sig r pIn holder slab
    (match (evalSem .nil .nil st term).1 with
     | .ok v _ => v = denoteM0Closed (Sig.ring r) t
     | .trapped _ _ => False) ∧
    (costStaticCircuit term).committedCells = slab.spills.length := by
  have hS := stageM0_sound (Sig.ring r) t (fun _ => (Sig.ring r).zero)
  dsimp only at hS
  obtain ⟨hVal, _, hWs, hOutLen, hTv⟩ := hS
  have hOutBnd : (stageM0 (Sig.ring r) t).outForm.coeffs.length ≤
      0 + 0 + (stageM0 (Sig.ring r) t).spills.length := by omega
  have hCore := compileSpillsToTerm_evalSem Sig r 0 pIn holder
    (stageM0 (Sig.ring r) t).outForm (stageM0 (Sig.ring r) t).spills 0
    (by simpa using hWs) hOutBnd (fun _ => (Sig.ring r).zero) st
  have hCells := compileSpillsToTerm_committedCells Sig r 0 pIn holder
    (stageM0 (Sig.ring r) t).outForm 0 (stageM0 (Sig.ring r) t).spills
  dsimp only [stageSlabToCoreTerm]
  refine ⟨?_, hCells⟩
  cases hRun : (evalSem .nil .nil st (compileSpillsToTerm Sig r 0 pIn holder
      (stageM0 (Sig.ring r) t).outForm 0 (stageM0 (Sig.ring r) t).spills)).1 with
  | trapped reason stTr =>
    change match (evalSem .nil .nil st (compileSpillsToTerm Sig r 0 pIn holder
        (stageM0 (Sig.ring r) t).outForm 0 (stageM0 (Sig.ring r) t).spills)).1 with
      | .ok v _ => v = AffForm.eval (Sig.ring r)
          (execSpills (Sig.ring r) (fun _ => (Sig.ring r).zero) (stageM0 (Sig.ring r) t).spills)
          (stageM0 (Sig.ring r) t).outForm
      | .trapped _ _ => False at hCore
    rw [hRun] at hCore
    exact hCore
  | ok v stOk =>
    change match (evalSem .nil .nil st (compileSpillsToTerm Sig r 0 pIn holder
        (stageM0 (Sig.ring r) t).outForm 0 (stageM0 (Sig.ring r) t).spills)).1 with
      | .ok v _ => v = AffForm.eval (Sig.ring r)
          (execSpills (Sig.ring r) (fun _ => (Sig.ring r).zero) (stageM0 (Sig.ring r) t).spills)
          (stageM0 (Sig.ring r) t).outForm
      | .trapped _ _ => False at hCore
    rw [hRun] at hCore
    exact hCore.trans hVal

/-- Higher-order `foldNat` linear affine combinator in `MTerm R [] (.code false)`:
applies the closure-locked linear step `fun x => scale k x + c` `n` times to `codeConst base`. -/
@[expose] def higherOrderLinearFold {R : Type} (n : Nat) (k c base : R) :
    MTerm R [] (.code false) :=
  .foldNat n
    (.codeConst (.litScalar base))
    (.codeLiftClosureLocked
      (.lam (.codeAdd (.codeScale (.litScalar k) (.var .here)) (.codeConst (.litScalar c)))))

private theorem higherOrderLinearFold_zero_spills_aux {R : Type} (C : CommRingModel R)
    (k c base : R) :
    (n : Nat) →
    (iterateN n
      (fun x => anfAdd C (anfScale C k x) (anfConst c))
      (anfConst base) 0).2.1 = [] ∧
    (iterateN n
      (fun x => anfAdd C (anfScale C k x) (anfConst c))
      (anfConst base) 0).1 = 0
  | 0 => ⟨rfl, rfl⟩
  | n + 1 => by
    obtain ⟨hSp, hV⟩ := higherOrderLinearFold_zero_spills_aux C k c base n
    dsimp only [iterateN, anfAdd, anfScale, anfConst]
    rcases hPrev : iterateN n (fun x => anfAdd C (anfScale C k x) (anfConst c)) (anfConst base) 0 with
      ⟨v, sp, f⟩
    rw [hPrev] at hSp hV
    dsimp only at hSp hV
    subst hSp; subst hV
    exact ⟨rfl, rfl⟩

/-- A closed fold of affine maps on constants emits no spills. -/
theorem stageM0_closed_affine_fold_zero_spills {R : Type} (C : CommRingModel R)
    (n : Nat) (k c base : R) (env : Nat → R) :
    (stageM0 C (higherOrderLinearFold n k c base)).spills = [] ∧
    evalStagedSlab C env (stageM0 C (higherOrderLinearFold n k c base)) =
      denoteM0Closed C (higherOrderLinearFold n k c base) := by
  refine ⟨?_, (stageM0_sound C (higherOrderLinearFold n k c base) env).1⟩
  exact (higherOrderLinearFold_zero_spills_aux C k c base n).1

/-- Concrete higher-order `foldNat` squaring witness emitting `3` bilinear `mulCommit` cells
and evaluating $3^{2^2} = 81$ with zero runtime closures. -/
theorem stageM0_higher_order_mul_witness :
    let sqStep : MTerm Int [] (.arr (.code false) (.code false)) :=
      .codeLiftClosureLocked (.lam (.codeMulCommit 0x99 (.var .here) (.var .here)))
    let prog : MTerm Int [] (.code false) :=
      .foldNat 2 (.codeConst (.litScalar 3)) sqStep
    (stageM0 intRingModel prog).spills.length = 3 ∧
    evalStagedSlab intRingModel (fun _ => 0) (stageM0 intRingModel prog) = 81 :=
  ⟨rfl, rfl⟩

/-! ## 7. Degree-2 polynomials, output hubs and cut assignment -/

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
      rw [evalQuad C env (t :: x :: xs), evalQuad C env (x :: xs), e.1, e.2,
        ← C.add_assoc, ← C.right_distrib]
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
  let outputs : List (Fin 6) := [3,4,5]
  (inputs.flatMap fun i => outputs.flatMap fun j =>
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

private theorem gf2_64_karatsuba_cross (u₀ u₁ v₀ v₁ : GF2_64) :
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
  refine ⟨?_, rfl, rfl, rfl, hDegAll⟩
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

/-! ### 8c. 1-Pass Topological `CutAssignCert` ($O(|V| + |E|)$ Degree Validator) -/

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

/-- One-pass $O(|V| + |E|)$ topological worker accumulating outgoing wire degrees into `degs : Array Nat`. -/
@[expose] def validateCutAssignLoop (maxDeg : Nat) :
    List (DagGateOp × Bool) → Array Nat → Option (Array Nat)
  | [], degs => some degs
  | (op, isCut) :: rest, degs =>
    match rawGateDegree degs degs.size op with
    | none => none
    | some rDeg =>
      if decide (rDeg ≤ maxDeg) then
        let outDeg := if isCut then 1 else rDeg
        validateCutAssignLoop maxDeg rest (degs.push outDeg)
      else
        none

/-- **1-Pass Topological `CutAssignCert` Validator (`validateCutAssign`):**
Checks in a single $O(|V| + |E|)$ forward pass that `dag` is topologically acyclic, every gate's
uncommitted raw degree is $\le \text{cert.maxDeg}$, and every cut vertex resets outgoing degree to `1`. -/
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
      cases hLe : decide (rDeg ≤ maxDeg) with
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
          refine ⟨rDeg, ?_, of_decide_eq_true hLe, ?_⟩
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
