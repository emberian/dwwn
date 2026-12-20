module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Prelude.Basic
public import Aurora.Core.ModesAndGrades
public import Aurora.Core.Syntax
public import Aurora.Lift.MachineTable
public import Aurora.Link.SemanticType
public import Aurora.Rewrite.Cert
public import Aurora.Rewrite.Supercompile

/-!
# `Aurora.Rewrite.FutamuraLoop` — 2nd-Futamura `turchin` Residual Loop Tie-Back (`Interpreter + GuestProg → Residual θ-Loop + TableLoopCert`)

Ports `/Users/ember/dev/turchin`'s terminating process-tree driving, Kruskal `homeoEmbed` whistle,
Most Specific Generalization (`msgGeneralize`) rollback, and ancestor back-edge folding directly
onto `Aurora.Lift.MachineTable` (`rv64hCodeTable`) and `Aurora.Core.Syntax.Term.thetaLoop`
(`0` Mathlib, `0` `Lean.*` imports, `0 Classical.choice` in `Type`, `0` partial recursion):

1. **Symbolic `MachineTable` Driving, Kruskal `homeoEmbed` Whistle, & `msgGeneralize` Rollback**:
   - Reuses `Aurora.Rewrite.SymExpr UInt64`, `Aurora.Rewrite.Supercompile.TreeTerm`,
     `Aurora.Rewrite.Supercompile.homeoEmbed`, and `Aurora.Rewrite.Supercompile.msgGeneralizeAux`
     directly (`0` duplicate AST twins!);
   - Drives decoded `Rv64hOp` machine instructions (`aluAdd`, `aluXor`, `beq`) symbolically,
     statically pruning decided branches (including two's-complement backward jumps!) while splitting
     global dynamic `.beq` exit tests;
   - Proves `matchConfig_sound`, `whistleConfig_refl`, and `msgConfig_sound` (with `configRank`
     decrease on nontrivial MSG rollbacks, following `Turchin/Termination.lean`).

2. **Dispatch-Free `Aurora.Core.Syntax.Term.thetaLoop` Tie-Back (`futamura2CompileToTheta`)**:
   - Consumes the folded back-edge descriptor `FoldedResidualLoop` emitted by `turchinProcessTree`
     directly via `compileSymExprToCore` to construct a single `Aurora.Core.Syntax.Term.thetaLoop`
     over the generalized dynamic `(counter, acc)` state tuple;
   - Proves `isDispatchFreeCoreTerm = true` (**`0` `.readPc`**, **`0` instruction-fetch loads**,
     **`0` `.parCommit` PC jumps** inside the residual `thetaLoop` body!) and verifies live
     process-tree telemetry (`whistleHits = 1`, `rollbacks = 1`, `folds = 1`).

3. **Machine-Checked `TableLoopCert` & `∀ n` Inductive Equivalence
   (`futamura2_interp_loop_collapses_to_theta_sound`)**:
   - Synthesizes a complete `Aurora.Lift.TableLoopCert` (`cyclicCounterAccLoopCert`) for the
     4-instruction cyclic RV64-H guest loop (with an actual `.beq` exit branch at `PC = 0` and an
     actual two's-complement backward `.beq` branch at `PC = 12 → 0`);
   - Proves **`futamura2_interp_loop_collapses_to_theta_sound`**: for **every** `n : Nat`
     (`n < 2 ^ 64`), executing the cyclic guest loop for `1 + 4 * n` traced steps on
     `rv64hCodeTable` AND evaluating the `turchin`-emitted dispatch-free `Syntax.Term.thetaLoop`
     under `Aurora.Core.Syntax.evalSem` (`fuel := n + 1`) produce the **exact same** accumulated
     64-bit result `iterSpec (· + δ) n initAcc`!
-/

public section

namespace Aurora.Rewrite.Futamura

open Aurora.Prelude
open Aurora.Core
open Aurora.Core.Syntax
open Aurora.Lift
open Aurora.Link
open Aurora.Rewrite
open Aurora.Rewrite.Supercompile

/-! ## 1. Lawful `CommRingModel UInt64` & Multi-Instruction Cyclic Guest Loop in `MachineTable` -/

theorem u64_of_bv (a b : UInt64) (h : a.toBitVec = b.toBitVec) : a = b :=
  UInt64.eq_of_toBitVec_eq h

/-- Lawful `CommRingModel UInt64` ($\mathbb{Z}/2^{64}\mathbb{Z}$) enabling direct reuse of
`Aurora.Rewrite.SymExpr UInt64`, `symRun_subst`, and `msgGeneralize_sound` (`0` duplicate ASTs!). -/
@[expose] def u64RingModel : CommRingModel UInt64 where
  zero          := 0
  one           := 1
  add           := (· + ·)
  mul           := (· * ·)
  neg           := fun x => 0 - x
  add_assoc     := fun a b c => u64_of_bv _ _ (BitVec.add_assoc a.toBitVec b.toBitVec c.toBitVec)
  add_comm      := fun a b => u64_of_bv _ _ (BitVec.add_comm a.toBitVec b.toBitVec)
  zero_add      := fun a => u64_of_bv _ _ (BitVec.zero_add a.toBitVec)
  add_zero      := fun a => u64_of_bv _ _ (BitVec.add_zero a.toBitVec)
  add_left_neg  := fun a => by
    apply u64_of_bv
    apply BitVec.eq_of_toNat_eq
    change ((0#64 - a.toBitVec) + a.toBitVec).toNat = 0
    simp only [BitVec.toNat_add, BitVec.toNat_sub]
    have hLt : a.toBitVec.toNat < 2 ^ 64 := a.toBitVec.isLt
    omega
  mul_assoc     := fun a b c => u64_of_bv _ _ (BitVec.mul_assoc a.toBitVec b.toBitVec c.toBitVec)
  mul_comm      := fun a b => u64_of_bv _ _ (BitVec.mul_comm a.toBitVec b.toBitVec)
  one_mul       := fun a => u64_of_bv _ _ (BitVec.one_mul a.toBitVec)
  mul_one       := fun a => u64_of_bv _ _ (BitVec.mul_one a.toBitVec)
  zero_mul      := fun a => u64_of_bv _ _ (BitVec.zero_mul a.toBitVec)
  mul_zero      := fun a => u64_of_bv _ _ (BitVec.mul_zero a.toBitVec)
  left_distrib  := fun a b c => u64_of_bv _ _ (BitVec.mul_add a.toBitVec b.toBitVec c.toBitVec)
  right_distrib := fun a b c => u64_of_bv _ _ (BitVec.add_mul a.toBitVec b.toBitVec c.toBitVec)

/-- Two's-complement 64-bit backward branch displacement `-12 mod 2^64` (`PC = 12 → PC = 0`). -/
@[expose] def backBranchMinus12 : Nat := 18446744073709551604

theorem backBranchMinus12_wraps_to_zero :
    (UInt64.ofNat 12 + UInt64.ofNat backBranchMinus12).toNat = 0 := by
  decide

/-- **Cyclic 4-Instruction RV64-H Counter + Accumulator Guest Loop (`cyclicCounterAccGuestCode`):**
- `PC = 0`:  `beq .a0 .t1 16`  — if `counter (.a0) == limit (.t1)`, exit forward to `PC = 16`;
- `PC = 4`:  `aluAdd .a1 .a1 .t0` — `acc (.a1) := acc (.a1) + step (.t0)`;
- `PC = 8`:  `aluAdd .a0 .a0 .a2` — `counter (.a0) := counter (.a0) + 1 (.a2)`;
- `PC = 12`: `beq .a2 .a2 (-12)` — unconditional backward branch jumping from `PC = 12` to `PC = 0`! -/
@[expose] def cyclicCounterAccGuestCode : Nat → Option Rv64hOp
  | 0  => some (.beq .a0 .t1 16)
  | 4  => some (.aluAdd .a1 .a1 .t0)
  | 8  => some (.aluAdd .a0 .a0 .a2)
  | 12 => some (.beq .a2 .a2 backBranchMinus12)
  | _  => none

/-! ## 2. Symbolic Machine Configurations, Driving, Kruskal `homeoEmbed` Whistle, & `msgConfig` -/

/-- Symbolic RV64-H interpreter configuration at a static `pc` with `SymExpr UInt64` register bank. -/
structure SymMachConfig where
  pc  : Nat
  rA0 : SymExpr UInt64
  rA1 : SymExpr UInt64
  rA2 : SymExpr UInt64
  rT0 : SymExpr UInt64
  rT1 : SymExpr UInt64
  deriving DecidableEq, Repr

namespace SymMachConfig

@[expose] def getReg (c : SymMachConfig) : Rv64hReg → SymExpr UInt64
  | .a0 => c.rA0
  | .a1 => c.rA1
  | .a2 => c.rA2
  | .t0 => c.rT0
  | .t1 => c.rT1
  | _   => .const 0

@[expose] def setReg (c : SymMachConfig) (r : Rv64hReg) (e : SymExpr UInt64) : SymMachConfig :=
  match r with
  | .a0 => { c with rA0 := e }
  | .a1 => { c with rA1 := e }
  | .a2 => { c with rA2 := e }
  | .t0 => { c with rT0 := e }
  | .t1 => { c with rT1 := e }
  | _   => c

/-- Apply a symbolic substitution `σ : Nat → SymExpr UInt64` across all registers of `c`. -/
@[expose] def subst (σ : Nat → SymExpr UInt64) (c : SymMachConfig) : SymMachConfig where
  pc  := c.pc
  rA0 := substSymExpr σ c.rA0
  rA1 := substSymExpr σ c.rA1
  rA2 := substSymExpr σ c.rA2
  rT0 := substSymExpr σ c.rT0
  rT1 := substSymExpr σ c.rT1

end SymMachConfig

/-- Count non-variable AST nodes in a `SymExpr R` (porting `Turchin/Termination.lean`'s `nonVars`). -/
@[expose] def symNonVars {R : Type} : SymExpr R → Nat
  | .var _   => 0
  | .const _ => 1
  | .add a b => 1 + symNonVars a + symNonVars b
  | .mul a b => 1 + symNonVars a + symNonVars b

/-- Configuration complexity rank driving rollback termination (`Turchin/Termination.lean`). -/
@[expose] def configRank (c : SymMachConfig) : Nat :=
  symNonVars c.rA0 + symNonVars c.rA1 + symNonVars c.rA2 + symNonVars c.rT0 + symNonVars c.rT1

/-- Project a `SymExpr UInt64` into `Aurora.Rewrite.Supercompile.TreeTerm` for Kruskal's whistle. -/
@[expose] def symExprToTree : SymExpr UInt64 → TreeTerm
  | .var _   => .leaf 0
  | .const w => .unary 1 (.leaf w.toNat)
  | .add a b => .bin 2 (symExprToTree a) (symExprToTree b)
  | .mul a b => .bin 3 (symExprToTree a) (symExprToTree b)

/-- Project a `SymMachConfig` into `Aurora.Rewrite.Supercompile.TreeTerm`. -/
@[expose] def configToTree (c : SymMachConfig) : TreeTerm :=
  .bin (100 + c.pc)
    (.bin 10 (symExprToTree c.rA0) (symExprToTree c.rA1))
    (.bin 11 (symExprToTree c.rA2) (.bin 12 (symExprToTree c.rT0) (symExprToTree c.rT1)))

/-- **Kruskal Homeomorphic-Embedding Whistle (`whistleConfig`):**
Fires when `anc` and `cur` sit at the same static program counter and `anc` embeds
homeomorphically into `cur` via `Aurora.Rewrite.Supercompile.homeoEmbed`! -/
@[expose] def whistleConfig (anc cur : SymMachConfig) : Bool :=
  (anc.pc == cur.pc) && homeoEmbed (configToTree anc) (configToTree cur)

theorem whistleConfig_refl (c : SymMachConfig) : whistleConfig c c = true := by
  simp [whistleConfig, homeoEmbed_refl]

/-- Lookup a variable binding in a finite substitution table `List (Nat × SymExpr UInt64)`. -/
@[expose] def lookupSymSubst : List (Nat × SymExpr UInt64) → Nat → Option (SymExpr UInt64)
  | [], _ => none
  | (k, v) :: tl, q => if k == q then some v else lookupSymSubst tl q

@[expose] def readSymSubst (σ : List (Nat × SymExpr UInt64)) (q : Nat) : SymExpr UInt64 :=
  (lookupSymSubst σ q).getD (.var q)

/-- One-way pattern matching `matchSymExpr pat target σ` (`Turchin/Positive.lean`'s `matchTm`),
extending `σ` so `substSymExpr (readSymSubst σ') pat = target`. -/
@[expose] def matchSymExpr :
    SymExpr UInt64 → SymExpr UInt64 → List (Nat × SymExpr UInt64) →
      Option (List (Nat × SymExpr UInt64))
  | .var x, t, σ =>
    match lookupSymSubst σ x with
    | some u => if u == t then some σ else none
    | none   => some ((x, t) :: σ)
  | .const w₁, .const w₂, σ =>
    if w₁ == w₂ then some σ else none
  | .add a₁ b₁, .add a₂ b₂, σ =>
    match matchSymExpr a₁ a₂ σ with
    | some σ₁ => matchSymExpr b₁ b₂ σ₁
    | none    => none
  | .mul a₁ b₁, .mul a₂ b₂, σ =>
    match matchSymExpr a₁ a₂ σ with
    | some σ₁ => matchSymExpr b₁ b₂ σ₁
    | none    => none
  | _, _, _ => none

/-- Match a candidate descendant configuration `cur` as an instance of ancestor `anc` (`findFold`). -/
@[expose] def matchConfig (anc cur : SymMachConfig) : Option (List (Nat × SymExpr UInt64)) :=
  if anc.pc != cur.pc then
    none
  else
    match matchSymExpr anc.rA0 cur.rA0 [] with
    | none => none
    | some σ₁ =>
      match matchSymExpr anc.rA1 cur.rA1 σ₁ with
      | none => none
      | some σ₂ =>
        match matchSymExpr anc.rA2 cur.rA2 σ₂ with
        | none => none
        | some σ₃ =>
          match matchSymExpr anc.rT0 cur.rT0 σ₃ with
          | none => none
          | some σ₄ => matchSymExpr anc.rT1 cur.rT1 σ₄

private theorem lookupSymSubst_extends {σ σ' : List (Nat × SymExpr UInt64)}
    {pat target : SymExpr UInt64}
    (hM : matchSymExpr pat target σ = some σ') :
    ∀ k v, lookupSymSubst σ k = some v → lookupSymSubst σ' k = some v := by
  induction pat generalizing target σ σ' with
  | var x =>
    dsimp only [matchSymExpr] at hM
    cases hLk : lookupSymSubst σ x with
    | some u =>
      rw [hLk] at hM
      dsimp only at hM
      cases u == target with
      | false => cases hM
      | true =>
        simp only [↓reduceIte, Option.some.injEq] at hM
        subst hM
        exact fun _ _ h => h
    | none =>
      rw [hLk] at hM
      injection hM with hEq; subst hEq
      intro k v hKv
      have hNe : (x == k) = false := by
        cases hB : (x == k) with
        | false => rfl
        | true =>
          have hEqK := beq_iff_eq.mp hB
          subst hEqK; rw [hLk] at hKv; cases hKv
      dsimp only [lookupSymSubst]
      rw [hNe]
      exact hKv
  | const w₁ =>
    cases target <;> simp [matchSymExpr] at hM
    rcases hM with ⟨_, rfl⟩
    exact fun _ _ h => h
  | add a₁ b₁ iha ihb =>
    cases target <;> simp [matchSymExpr] at hM
    rename_i a₂ b₂
    cases hA : matchSymExpr a₁ a₂ σ with
    | none => rw [hA] at hM; cases hM
    | some σ₁ =>
      rw [hA] at hM
      intro k v hKv
      exact ihb hM k v (iha hA k v hKv)
  | mul a₁ b₁ iha ihb =>
    cases target <;> simp [matchSymExpr] at hM
    rename_i a₂ b₂
    cases hA : matchSymExpr a₁ a₂ σ with
    | none => rw [hA] at hM; cases hM
    | some σ₁ =>
      rw [hA] at hM
      intro k v hKv
      exact ihb hM k v (iha hA k v hKv)

private theorem substSymExpr_eq_of_agree_on_vars (ρ₁ ρ₂ : Nat → SymExpr UInt64) :
    (e : SymExpr UInt64) →
    (∀ x, lookupSymSubst [(x, ρ₁ x)] x = some (ρ₂ x) ∨ ρ₁ x = ρ₂ x) →
    substSymExpr ρ₁ e = substSymExpr ρ₂ e
  | .var x, h => by
    dsimp only [substSymExpr]
    rcases h x with h1 | h2
    · simp [lookupSymSubst] at h1; exact h1
    · exact h2
  | .const _, _ => rfl
  | .add a b, h => by
    simp only [substSymExpr, substSymExpr_eq_of_agree_on_vars ρ₁ ρ₂ a h,
      substSymExpr_eq_of_agree_on_vars ρ₁ ρ₂ b h]
  | .mul a b, h => by
    simp only [substSymExpr, substSymExpr_eq_of_agree_on_vars ρ₁ ρ₂ a h,
      substSymExpr_eq_of_agree_on_vars ρ₁ ρ₂ b h]

private theorem matchSymExpr_sound :
    (pat target : SymExpr UInt64) →
    (σ σ' : List (Nat × SymExpr UInt64)) →
    matchSymExpr pat target σ = some σ' →
    (∀ τ : List (Nat × SymExpr UInt64),
      (∀ k v, lookupSymSubst σ' k = some v → lookupSymSubst τ k = some v) →
      substSymExpr (readSymSubst τ) pat = target)
  | .var x, target, σ, σ', hM, τ, hExt => by
    dsimp only [matchSymExpr] at hM
    cases hLk : lookupSymSubst σ x with
    | some u =>
      rw [hLk] at hM
      dsimp only at hM
      cases hEq : (u == target) with
      | false => rw [hEq] at hM; cases hM
      | true =>
        rw [hEq] at hM
        simp only [↓reduceIte, Option.some.injEq] at hM
        subst hM
        have hu : u = target := eq_of_beq hEq
        subst hu
        have hτ := hExt x u hLk
        simp [substSymExpr, readSymSubst, hτ]
    | none =>
      rw [hLk] at hM
      injection hM with hEq; subst hEq
      have hHit : lookupSymSubst ((x, target) :: σ) x = some target := by simp [lookupSymSubst]
      have hτ := hExt x target hHit
      simp [substSymExpr, readSymSubst, hτ]
  | .const w₁, target, σ, σ', hM, _, _ => by
    cases target <;> simp [matchSymExpr] at hM
    rcases hM with ⟨hW, _⟩
    subst hW; rfl
  | .add a₁ b₁, target, σ, σ', hM, τ, hExt => by
    cases target <;> simp [matchSymExpr] at hM
    rename_i a₂ b₂
    cases hA : matchSymExpr a₁ a₂ σ with
    | none => rw [hA] at hM; cases hM
    | some σ₁ =>
      rw [hA] at hM
      have hExt1 : ∀ k v, lookupSymSubst σ₁ k = some v → lookupSymSubst τ k = some v :=
        fun k v h1 => hExt k v (lookupSymSubst_extends hM k v h1)
      simp only [substSymExpr,
        matchSymExpr_sound a₁ a₂ σ σ₁ hA τ hExt1,
        matchSymExpr_sound b₁ b₂ σ₁ σ' hM τ hExt]
  | .mul a₁ b₁, target, σ, σ', hM, τ, hExt => by
    cases target <;> simp [matchSymExpr] at hM
    rename_i a₂ b₂
    cases hA : matchSymExpr a₁ a₂ σ with
    | none => rw [hA] at hM; cases hM
    | some σ₁ =>
      rw [hA] at hM
      have hExt1 : ∀ k v, lookupSymSubst σ₁ k = some v → lookupSymSubst τ k = some v :=
        fun k v h1 => hExt k v (lookupSymSubst_extends hM k v h1)
      simp only [substSymExpr,
        matchSymExpr_sound a₁ a₂ σ σ₁ hA τ hExt1,
        matchSymExpr_sound b₁ b₂ σ₁ σ' hM τ hExt]

/-- **Soundness of Back-Edge Configuration Matching (`matchConfig_sound`):**
Whenever `matchConfig anc cur = some σ`, `anc.subst (readSymSubst σ) = cur`! -/
theorem matchConfig_sound (anc cur : SymMachConfig) (σ : List (Nat × SymExpr UInt64))
    (hMatch : matchConfig anc cur = some σ) :
    anc.subst (readSymSubst σ) = cur := by
  unfold matchConfig at hMatch
  cases hPc : (anc.pc != cur.pc) with
  | true => rw [hPc] at hMatch; cases hMatch
  | false =>
    rw [hPc] at hMatch
    dsimp only [Bool.false_eq_true, ↓reduceIte] at hMatch
    have hPcEq : anc.pc = cur.pc := by
      simp only [bne_eq_false_iff_eq] at hPc; exact hPc
    cases h1 : matchSymExpr anc.rA0 cur.rA0 [] with
    | none => rw [h1] at hMatch; cases hMatch
    | some σ₁ =>
      rw [h1] at hMatch
      cases h2 : matchSymExpr anc.rA1 cur.rA1 σ₁ with
      | none => rw [h2] at hMatch; cases hMatch
      | some σ₂ =>
        rw [h2] at hMatch
        cases h3 : matchSymExpr anc.rA2 cur.rA2 σ₂ with
        | none => rw [h3] at hMatch; cases hMatch
        | some σ₃ =>
          rw [h3] at hMatch
          cases h4 : matchSymExpr anc.rT0 cur.rT0 σ₃ with
          | none => rw [h4] at hMatch; cases hMatch
          | some σ₄ =>
            rw [h4] at hMatch
            have ext4 := lookupSymSubst_extends hMatch
            have ext3 := fun k v h => ext4 k v (lookupSymSubst_extends h4 k v h)
            have ext2 := fun k v h => ext3 k v (lookupSymSubst_extends h3 k v h)
            have ext1 := fun k v h => ext2 k v (lookupSymSubst_extends h2 k v h)
            cases cur
            dsimp only [SymMachConfig.subst] at hPcEq ⊢
            congr 1
            · exact matchSymExpr_sound anc.rA0 _ [] σ₁ h1 σ ext1
            · exact matchSymExpr_sound anc.rA1 _ σ₁ σ₂ h2 σ ext2
            · exact matchSymExpr_sound anc.rA2 _ σ₂ σ₃ h3 σ ext3
            · exact matchSymExpr_sound anc.rT0 _ σ₃ σ₄ h4 σ ext4
            · exact matchSymExpr_sound anc.rT1 _ σ₄ σ hMatch σ (fun _ _ h => h)

/-- Upper bound on fresh variable indices across all 5 registers of `c`. -/
@[expose] def configNextFreshVar (c : SymMachConfig) : Nat :=
  Nat.max (nextFreshVar c.rA0)
    (Nat.max (nextFreshVar c.rA1)
      (Nat.max (nextFreshVar c.rA2)
        (Nat.max (nextFreshVar c.rT0) (nextFreshVar c.rT1))))

/-- **Configuration-Level Most Specific Generalization (`msgConfig`):**
Applies `Aurora.Rewrite.Supercompile.msgGeneralizeAux` across all 5 registers of `(anc, cur)`
at a shared `pc`, returning `(genCfg, binds)` where static constants shared between `anc` and `cur`
stay specialized constants while growing registers generalize to fresh loop variables! -/
@[expose] def msgConfig (anc cur : SymMachConfig) :
    Option (SymMachConfig × List (Nat × SymExpr UInt64 × SymExpr UInt64)) :=
  if anc.pc != cur.pc then
    none
  else
    let nv0 := Nat.max (configNextFreshVar anc) (configNextFreshVar cur)
    let (gA0, b0, nv1) := msgGeneralizeAux nv0 anc.rA0 cur.rA0
    let (gA1, b1, nv2) := msgGeneralizeAux nv1 anc.rA1 cur.rA1
    let (gA2, b2, nv3) := msgGeneralizeAux nv2 anc.rA2 cur.rA2
    let (gT0, b3, nv4) := msgGeneralizeAux nv3 anc.rT0 cur.rT0
    let (gT1, b4, _)   := msgGeneralizeAux nv4 anc.rT1 cur.rT1
    let gen : SymMachConfig :=
      { pc := anc.pc, rA0 := gA0, rA1 := gA1, rA2 := gA2, rT0 := gT0, rT1 := gT1 }
    some (gen, b0 ++ b1 ++ b2 ++ b3 ++ b4)

/-- Verified check that `(gen, binds)` generalizes `(anc, cur)` with strict rank decrease. -/
@[expose] def isValidGeneralization (anc cur gen : SymMachConfig)
    (binds : List (Nat × SymExpr UInt64 × SymExpr UInt64)) : Bool :=
  (gen.subst (substLeftOfBinds binds) == anc) &&
  (gen.subst (substRightOfBinds binds) == cur) &&
  decide (configRank gen < configRank anc)

theorem isValidGeneralization_sound (anc cur gen : SymMachConfig)
    (binds : List (Nat × SymExpr UInt64 × SymExpr UInt64))
    (hOk : isValidGeneralization anc cur gen binds = true) :
    gen.subst (substLeftOfBinds binds) = anc ∧
    gen.subst (substRightOfBinds binds) = cur ∧
    configRank gen < configRank anc := by
  unfold isValidGeneralization at hOk
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hOk
  exact ⟨hOk.1.1, hOk.1.2, hOk.2⟩

/-! ### 2.1 Symbolic `MachineTable` Step Driver & Terminating `turchin` Process-Tree Builder -/

/-- Outcome of one symbolic driving step over `codeImg : Nat → Option Rv64hOp`. -/
inductive SymDriveStep where
  | halted    (finalCfg : SymMachConfig)
  | transient (nextCfg : SymMachConfig)
  | branchEq  (lhs rhs : SymExpr UInt64) (onEq onNe : SymMachConfig)
  | stuck
  deriving DecidableEq, Repr

/-- Symbolically drive one instruction of `codeImg` at `cfg.pc`:
- `.aluAdd`: transient register update + `pc + 4`;
- `.beq`: prunes statically decided branches (`lhs == rhs` or distinct constants) into `.transient`
  and splits dynamic comparisons into global `.branchEq`! -/
@[expose] def symDriveStep (codeImg : Nat → Option Rv64hOp) (cfg : SymMachConfig) : SymDriveStep :=
  match codeImg cfg.pc with
  | none => .halted cfg
  | some (.aluAdd rd rs1 rs2) =>
    let sumE : SymExpr UInt64 := .add (cfg.getReg rs1) (cfg.getReg rs2)
    let nextPc := (UInt64.ofNat cfg.pc + 4).toNat
    .transient { (cfg.setReg rd sumE) with pc := nextPc }
  | some (.beq rs1 rs2 off) =>
    let lhs := cfg.getReg rs1
    let rhs := cfg.getReg rs2
    let takenPc := (UInt64.ofNat cfg.pc + UInt64.ofNat off).toNat
    let fallPc  := (UInt64.ofNat cfg.pc + 4).toNat
    if lhs == rhs then
      .transient { cfg with pc := takenPc }
    else
      match lhs, rhs with
      | .const w₁, .const w₂ =>
        if w₁ == w₂ then .transient { cfg with pc := takenPc }
        else .transient { cfg with pc := fallPc }
      | _, _ =>
        .branchEq lhs rhs { cfg with pc := takenPc } { cfg with pc := fallPc }
  | some _ => .stuck

/-- Process-tree telemetry recording live visits, Kruskal whistle hits, MSG rollbacks, and folds. -/
structure TurchinStats where
  visits      : Nat := 0
  whistleHits : Nat := 0
  rollbacks   : Nat := 0
  folds       : Nat := 0
  deriving DecidableEq, Repr

/-- Residual loop descriptor produced when a global branch ancestor ties back via `findFold`. -/
structure FoldedResidualLoop where
  headerPc    : Nat
  exitPc      : Nat
  counterVar  : Nat
  accVar      : Nat
  initCounter : SymExpr UInt64
  initAcc     : SymExpr UInt64
  exitLimit   : SymExpr UInt64
  nextCounter : SymExpr UInt64
  nextAcc     : SymExpr UInt64
  exitResult  : SymExpr UInt64
  stats       : TurchinStats
  deriving DecidableEq, Repr

/-- Drive a straight-line transient chain up to `fuel` steps until reaching a `.halted` leaf or a
global `.branchEq` split point. -/
@[expose] def driveTransientChain (codeImg : Nat → Option Rv64hOp) :
    Nat → SymMachConfig → TurchinStats → SymDriveStep × SymMachConfig × TurchinStats
  | 0, cfg, st => (.stuck, cfg, st)
  | fuel + 1, cfg, st =>
    let st' := { st with visits := st.visits + 1 }
    match symDriveStep codeImg cfg with
    | .transient nextCfg => driveTransientChain codeImg fuel nextCfg st'
    | other              => (other, cfg, st')

/-- Extract the two generalized loop-variable IDs `(counterVar, accVar)` and their initial/step
expressions from a folded header `hdrCfg` (`rA0 = .var cv`, `rA1 = .var av`). -/
@[expose] def extractFoldedDescriptor (hdrCfg exitCfg : SymMachConfig)
    (exitRhs : SymExpr UInt64)
    (initSubst foldSubst : Nat → SymExpr UInt64)
    (stats : TurchinStats) : Option FoldedResidualLoop :=
  match hdrCfg.rA0, hdrCfg.rA1 with
  | .var cv, .var av =>
    if cv != av then
      some
        { headerPc    := hdrCfg.pc
          exitPc      := exitCfg.pc
          counterVar  := cv
          accVar      := av
          initCounter := initSubst cv
          initAcc     := initSubst av
          exitLimit   := exitRhs
          nextCounter := foldSubst cv
          nextAcc     := foldSubst av
          exitResult  := exitCfg.rA1
          stats       := stats }
    else
      none
  | _, _ => none

/-- **Terminating `turchin` Process-Tree Supercompiler (`turchinDriveHeader`):**
Drives from `hdrCfg` (`initSubst` recording rollback argument bindings from the original entry),
checking `matchConfig` (`findFold`) and `whistleConfig` (`homeoEmbed`) + `msgConfig` rollback
bounded by `rollbackFuel` (decreasing `configRank` strictly on every rollback!). -/
@[expose] def turchinDriveHeader (codeImg : Nat → Option Rv64hOp) (stepBudget : Nat) :
    Nat → SymMachConfig → (Nat → SymExpr UInt64) → TurchinStats → Option FoldedResidualLoop
  | 0, _, _, _ => none
  | rbFuel + 1, hdrCfg, initSubst, st0 =>
    let (hdrStep, hdrAt, st1) := driveTransientChain codeImg stepBudget hdrCfg st0
    match hdrStep with
    | .branchEq _ exitRhs onEq onNe =>
      let (eqStep, exitCfg, st2) := driveTransientChain codeImg stepBudget onEq st1
      match eqStep with
      | .halted _ =>
        let (neStep, backCfg, st3) := driveTransientChain codeImg stepBudget onNe st2
        match neStep with
        | .branchEq _ _ _ _ =>
          -- 1. Try `findFold` (`matchConfig hdrAt backCfg`):
          match matchConfig hdrAt backCfg with
          | some foldBinds =>
            let stFold := { st3 with folds := st3.folds + 1 }
            extractFoldedDescriptor hdrAt exitCfg exitRhs initSubst (readSymSubst foldBinds) stFold
          | none =>
            -- 2. Consult Kruskal's `homeoEmbed` whistle (`whistleConfig hdrAt backCfg`):
            if whistleConfig hdrAt backCfg then
              let stWhistle := { st3 with whistleHits := st3.whistleHits + 1 }
              match msgConfig hdrAt backCfg with
              | none => none
              | some (genCfg, msgBinds) =>
                if isValidGeneralization hdrAt backCfg genCfg msgBinds then
                  let stRb := { stWhistle with rollbacks := stWhistle.rollbacks + 1 }
                  let composedInit : Nat → SymExpr UInt64 :=
                    fun v => substSymExpr initSubst (substLeftOfBinds msgBinds v)
                  turchinDriveHeader codeImg stepBudget rbFuel genCfg composedInit stRb
                else
                  none
            else
              none
        | _ => none
      | _ => none
    | _ => none

/-- Entry configuration for specializing a guest loop at `PC = 0` with static `a0 = 0`, `a2 = 1`,
`t0 = δ`, and dynamic parameters `var 0 = initAcc` (`.a1`), `var 1 = limit` (`.t1`). -/
@[expose] def guestLoopEntryConfig (δ : UInt64) : SymMachConfig where
  pc  := 0
  rA0 := .const 0
  rA1 := .var 0
  rA2 := .const 1
  rT0 := .const δ
  rT1 := .var 1

/-- Run `turchin` process-tree supercompilation on `codeImg` from `guestLoopEntryConfig δ`. -/
@[expose] def turchinProcessTree (codeImg : Nat → Option Rv64hOp) (δ : UInt64) :
    Option FoldedResidualLoop :=
  turchinDriveHeader codeImg 16 4 (guestLoopEntryConfig δ) SymExpr.var {}

/-- **Live `turchin` Whistle + MSG Rollback + Fold Telemetry (`turchinProcessTree_cyclic_telemetry`):**
Verifies that on `cyclicCounterAccGuestCode`, `turchinProcessTree` genuinely fires Kruskal's
`homeoEmbed` whistle (`whistleHits = 1`), generalizes `(a0 = 0, a1 = var 0)` via `msgGeneralizeAux`
rollback (`rollbacks = 1`), and ties the re-driven back-edge via `matchConfig` (`folds = 1`)! -/
theorem turchinProcessTree_cyclic_telemetry (δ : UInt64) :
    ∃ res : FoldedResidualLoop,
      turchinProcessTree cyclicCounterAccGuestCode δ = some res ∧
      res.stats.whistleHits = 1 ∧
      res.stats.rollbacks = 1 ∧
      res.stats.folds = 1 ∧
      res.headerPc = 0 ∧
      res.exitPc = 16 ∧
      res.initCounter = .const 0 ∧
      res.initAcc = .var 0 ∧
      res.exitLimit = .var 1 ∧
      res.nextCounter = .add (.var res.counterVar) (.const 1) ∧
      res.nextAcc = .add (.var res.accVar) (.const δ) ∧
      res.exitResult = .var res.accVar := by
  refine ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## 3. Lowering `FoldedResidualLoop` Directly to Dispatch-Free `Aurora.Core.Syntax.Term.thetaLoop` -/

/-- Ambient persistent context `Φ = [initAcc : word 64, limit : word 64]` for the residual term. -/
abbrev FutamuraPhi : List (Ty stdAlgSig × SecrecyLabel) :=
  [(.word 64, .pub), (.word 64, .pub)]

/-- Loop-body `.omega` context `Δ = [counter : word 64, acc : word 64]`. -/
abbrev FutamuraLoopDelta : List (BindEntry stdAlgSig) :=
  [⟨.word 64, .omega, .pub⟩, ⟨.word 64, .omega, .pub⟩]

@[expose] def unusedLoopDelta : UnusedCtx FutamuraLoopDelta :=
  .cons rfl (.cons rfl .nil)

@[expose] def splitLoopDelta :
    SplitCtx FutamuraLoopDelta FutamuraLoopDelta FutamuraLoopDelta :=
  .cons (g₁ := .omega) (g₂ := .omega) (g := .omega) (by decide) (by decide)
    (.cons (g₁ := .omega) (g₂ := .omega) (g := .omega) (by decide) (by decide) .nil)

/-- Compile any `SymExpr UInt64` emitted by `turchinProcessTree` into a typed
`Aurora.Core.Syntax.Expr` over `(FutamuraPhi ; Δ)`:
- `var 0` $\mapsto$ `Φ[0]` (`initAcc`),
- `var 1` $\mapsto$ `Φ[1]` (`limit`),
- `var counterVar` $\mapsto$ `Δ[0]` (`counter`),
- `var accVar` $\mapsto$ `Δ[1]` (`acc`). -/
@[expose] def compileSymExprInLoop (counterVar accVar : Nat) :
    SymExpr UInt64 → Expr stdAlgSig FutamuraPhi FutamuraLoopDelta (.word 64) .pub
  | .const w => .litWord w.toBitVec unusedLoopDelta
  | .var idx =>
    if idx == 0 then
      .phiVar (.here rfl) unusedLoopDelta
    else if idx == 1 then
      .phiVar (.there (.here rfl)) unusedLoopDelta
    else if idx == counterVar then
      .deltaVar (.here (by decide) rfl (.cons rfl .nil))
    else if idx == accVar then
      .deltaVar (.there rfl (.here (by decide) rfl .nil))
    else
      .litWord 0#64 unusedLoopDelta
  | .add a b =>
    .bvBin .add splitLoopDelta
      (compileSymExprInLoop counterVar accVar a)
      (compileSymExprInLoop counterVar accVar b)
  | .mul a b =>
    .bvBin .mul splitLoopDelta
      (compileSymExprInLoop counterVar accVar a)
      (compileSymExprInLoop counterVar accVar b)

/-- Compile an entry initializer `SymExpr UInt64` (over `Δ = []`) into `Aurora.Core.Syntax.Expr`. -/
@[expose] def compileSymExprEntry :
    SymExpr UInt64 → Expr stdAlgSig FutamuraPhi [] (.word 64) .pub
  | .const w => .litWord w.toBitVec .nil
  | .var idx =>
    if idx == 0 then
      .phiVar (.here rfl) .nil
    else if idx == 1 then
      .phiVar (.there (.here rfl)) .nil
    else
      .litWord 0#64 .nil
  | .add a b => .bvBin .add .nil (compileSymExprEntry a) (compileSymExprEntry b)
  | .mul a b => .bvBin .mul .nil (compileSymExprEntry a) (compileSymExprEntry b)

/-- Lower a `FoldedResidualLoop` emitted by `turchinProcessTree` directly into a single
dispatch-free `Aurora.Core.Syntax.Term.thetaLoop`! -/
@[expose] def lowerResidualLoopToTheta (fuel : Nat) (res : FoldedResidualLoop) :
    Term stdAlgSig FutamuraPhi [] 0 0 (.word 64) .pub :=
  let stateTy : Ty stdAlgSig := .prod (.word 64) (.word 64)
  let initPair : Expr stdAlgSig FutamuraPhi [] stateTy .pub :=
    .pair .nil (compileSymExprEntry res.initCounter) (compileSymExprEntry res.initAcc)
  let cntExpr : Expr stdAlgSig FutamuraPhi FutamuraLoopDelta (.word 64) .pub :=
    .deltaVar (.here (by decide) rfl (.cons rfl .nil))
  let limExpr : Expr stdAlgSig FutamuraPhi FutamuraLoopDelta (.word 64) .pub :=
    compileSymExprInLoop res.counterVar res.accVar res.exitLimit
  let nextPair : Expr stdAlgSig FutamuraPhi FutamuraLoopDelta stateTy .pub :=
    .pair splitLoopDelta
      (compileSymExprInLoop res.counterVar res.accVar res.nextCounter)
      (compileSymExprInLoop res.counterVar res.accVar res.nextAcc)
  let exitVal : Expr stdAlgSig FutamuraPhi FutamuraLoopDelta (.word 64) .pub :=
    compileSymExprInLoop res.counterVar res.accVar res.exitResult
  let continueTerm : Term stdAlgSig FutamuraPhi FutamuraLoopDelta 0 0 (.sum stateTy (.word 64)) .pub :=
    .ret (Nat.le_refl 0) (.inl nextPair)
  let exitTerm : Term stdAlgSig FutamuraPhi FutamuraLoopDelta 0 0 (.sum stateTy (.word 64)) .pub :=
    .ret (Nat.le_refl 0) (.inr exitVal)
  -- Equality test `counter == limit` via `!(counter < limit) && !(limit < counter)`:
  let stepBody : Term stdAlgSig FutamuraPhi [⟨stateTy, .lin, .pub⟩] 0 (0 + 0)
      (.sum stateTy (.word 64)) .pub :=
    .letPair .omega .omega (by decide) (by decide)
      (.cons (g₁ := .lin) (g₂ := .zero) (g := .lin) (by decide) (by decide) .nil)
      (.deltaVar (.here (by decide) rfl .nil))
      (.gammaMux splitLoopDelta (.bvUlt splitLoopDelta cntExpr limExpr)
        continueTerm
        (.gammaMux splitLoopDelta (.bvUlt splitLoopDelta limExpr cntExpr)
          continueTerm
          exitTerm))
  let contBody : Term stdAlgSig FutamuraPhi [⟨.word 64, .lin, .pub⟩] (0 + fuel * 0) 0 (.word 64) .pub :=
    .ret (Nat.le_refl 0) (.deltaVar (.here (by decide) rfl .nil))
  .thetaLoop (phaseStride := 0) fuel .nil initPair stepBody contBody

/-- **2nd-Futamura Supercompiler Pipeline (`futamura2CompileToTheta`):**
Runs `turchinProcessTree codeImg δ` and lowers the folded process-tree back-edge directly into
an `Aurora.Core.Syntax.Term.thetaLoop`. -/
@[expose] def futamura2CompileToTheta (codeImg : Nat → Option Rv64hOp) (δ : UInt64) (fuel : Nat) :
    Option (Term stdAlgSig FutamuraPhi [] 0 0 (.word 64) .pub) :=
  (turchinProcessTree codeImg δ).map (lowerResidualLoopToTheta fuel)

/-- Syntactic check verifying a `Syntax.Term` is **100% dispatch-free** (`0` `.readPc`,
`0` `.parCommit` PC jumps, `0` `.memLoad` instruction fetches anywhere in the term or loop body!). -/
@[expose] def isDispatchFreeCoreTerm {Sig : AlgSig} {Φ : List (Ty Sig × SecrecyLabel)}
    {Δ : List (BindEntry Sig)} {pIn pOut : Nat} {ty : Ty Sig} {sec : SecrecyLabel} :
    Term Sig Φ Δ pIn pOut ty sec → Bool
  | .ret _ _                       => true
  | .letNeed _ _ _ _ body          => isDispatchFreeCoreTerm body
  | .letPhi _ rhs body             => isDispatchFreeCoreTerm rhs && isDispatchFreeCoreTerm body
  | .letPair _ _ _ _ _ _ body      => isDispatchFreeCoreTerm body
  | .shiftCommit _ _ _ _ _ _ body  => isDispatchFreeCoreTerm body
  | .squeezeChallenge _ _ _ body   => isDispatchFreeCoreTerm body
  | .readReg _ _ _ body            => isDispatchFreeCoreTerm body
  | .readPc _ _ _                  => false
  | .memLoad _ _ _ _ _ _ _         => false
  | .memStore _ _ _ _ _ _ body     => isDispatchFreeCoreTerm body
  | .specCapCheck _ _ _ _ body     => isDispatchFreeCoreTerm body
  | .parCommit _ _ _ _ _ _         => false
  | .gammaMux _ _ t e              => isDispatchFreeCoreTerm t && isDispatchFreeCoreTerm e
  | .thetaLoop _ _ _ step cont     => isDispatchFreeCoreTerm step && isDispatchFreeCoreTerm cont
  | .bridgeCut _ _ _ _ _ _ _ _ b   => isDispatchFreeCoreTerm b
  | .parkCut _ _ _ _ _ _ _ _       => true
  | .fillCut _ _ _ _ _ _ _ _ b     => isDispatchFreeCoreTerm b

/-- Check whether the root of a `Syntax.Term` is `.thetaLoop`. -/
@[expose] def isRootThetaLoop {Sig : AlgSig} {Φ : List (Ty Sig × SecrecyLabel)}
    {Δ : List (BindEntry Sig)} {pIn pOut : Nat} {ty : Ty Sig} {sec : SecrecyLabel} :
    Term Sig Φ Δ pIn pOut ty sec → Bool
  | .thetaLoop _ _ _ _ _ => true
  | _                    => false

theorem futamura2CompileToTheta_isDispatchFree (δ : UInt64) (fuel : Nat) :
    ∃ thetaTerm,
      futamura2CompileToTheta cyclicCounterAccGuestCode δ fuel = some thetaTerm ∧
      isRootThetaLoop thetaTerm = true ∧
      isDispatchFreeCoreTerm thetaTerm = true :=
  ⟨_, rfl, rfl, rfl⟩

/-! ## 4. Machine-Checked `TableLoopCert` & `∀ n` `evalSem` Equivalence (`futamura2_interp_loop_collapses_to_theta_sound`) -/

/-- Specification step `acc ↦ acc + δ` for the counter-bounded accumulation loop. -/
@[expose] def counterAccSpecStep (δ : UInt64) (acc : UInt64) : UInt64 :=
  acc + δ

private theorem iterSpec_counterAcc_shift (δ : UInt64) :
    (rem : Nat) → (acc : UInt64) →
    iterSpec (counterAccSpecStep δ) rem (acc + δ) =
      iterSpec (counterAccSpecStep δ) (rem + 1) acc
  | 0, _ => rfl
  | rem + 1, acc => congrArg (· + δ) (iterSpec_counterAcc_shift δ rem acc)

/-- Full traced execution of `cyclicCounterAccGuestCode` on `rv64hCodeTable` for `n` loop trips
(`1 + 4 * n` architectural steps: `n` 4-instruction trips + `1` exit-branch step to `PC = 16`). -/
@[expose] def cyclicGuestFullExec (n : Nat) (v : rv64hSig.Val) :
    Option (rv64hSig.Val × List (IsaStepObs Nat)) :=
  runTracedSteps (rv64hCodeTable cyclicCounterAccGuestCode) (1 + 4 * n) v

/-- Single 4-instruction loop-body cut (`PC = 0 → 4 → 8 → 12 → 0`) on `rv64hCodeTable`. -/
@[expose] def cyclicGuestBodyCut (v : rv64hSig.Val) :
    Option (rv64hSig.Val × List (IsaStepObs Nat)) :=
  runTracedSteps (rv64hCodeTable cyclicCounterAccGuestCode) 4 v

/-- Constant-time public `IsaStepObs` trace emitted by each 4-instruction trip `[0, 4, 8, 12]`. -/
@[expose] def cyclicGuestBodyObs : List (IsaStepObs Nat) :=
  [ { pc := 0,  memAccesses := [], isDoitSafe := true, specCapSafe := true, committedCells := 0 },
    { pc := 4,  memAccesses := [], isDoitSafe := true, specCapSafe := true, committedCells := 0 },
    { pc := 8,  memAccesses := [], isDoitSafe := true, specCapSafe := true, committedCells := 0 },
    { pc := 12, memAccesses := [], isDoitSafe := true, specCapSafe := true, committedCells := 0 } ]

/-- Public `IsaStepObs` trace emitted by the final `PC = 0 → 16` exit test. -/
@[expose] def cyclicGuestExitObs : List (IsaStepObs Nat) :=
  [ { pc := 0, memAccesses := [], isDoitSafe := true, specCapSafe := true, committedCells := 0 } ]

private theorem runTableCuts_eq_runTracedSteps_4x :
    (k : Nat) → (v vEnd : rv64hSig.Val) → (tr : List (IsaStepObs Nat)) →
    runTableCuts cyclicGuestBodyCut k v = some (vEnd, tr) →
    runTracedSteps (rv64hCodeTable cyclicCounterAccGuestCode) (4 * k) v = some (vEnd, tr)
  | 0, v, vEnd, tr, h => by
    injection h with hP
    rcases Prod.mk.inj hP with ⟨rfl, rfl⟩
    rfl
  | k + 1, v, vEnd, tr, h => by
    unfold runTableCuts at h
    cases h1 : cyclicGuestBodyCut v with
    | none => rw [h1] at h; cases h
    | some p1 =>
      rcases p1 with ⟨v1, tr1⟩
      rw [h1] at h
      dsimp only at h
      cases hRest : runTableCuts cyclicGuestBodyCut k v1 with
      | none => rw [hRest] at h; cases h
      | some p2 =>
        rcases p2 with ⟨v2, tr2⟩
        rw [hRest] at h
        injection h with hP
        rcases Prod.mk.inj hP with ⟨rfl, rfl⟩
        have ih := runTableCuts_eq_runTracedSteps_4x k v1 v2 tr2 hRest
        have hApp := runTracedSteps_append (rv64hCodeTable cyclicCounterAccGuestCode)
          4 (4 * k) v v1 v2 tr1 tr2 h1 ih
        have hArith : 4 + 4 * k = 4 * (k + 1) := by omega
        rwa [hArith] at hApp

/-- **Synthesized `Aurora.Lift.TableLoopCert` (`cyclicCounterAccLoopCert`):**
Certifies the cyclic 4-instruction RV64-H guest loop across **all** `n = 0` and `n > 0`
(`n < 2 ^ 64`), proving exact functional postcondition `(pc = 16, a0 = n, a1 = iterSpec (· + δ) n m₀)`
and clean constant-time `IsaStepObs` traces! -/
@[expose] def cyclicCounterAccLoopCert (δ : UInt64) :
    TableLoopCert rv64hSig.Val UInt64 Nat
      cyclicGuestFullExec
      cyclicGuestBodyCut
      (counterAccSpecStep δ)
      (fun bound vF specAcc =>
        vF.pc = 16 ∧ vF.regs .a0 = UInt64.ofNat bound ∧ vF.regs .a1 = specAcc) where
  zeroSched  := cyclicGuestExitObs
  entrySched := []
  bodySched  := fun _ => cyclicGuestBodyObs
  exitSched  := cyclicGuestExitObs
  zeroClean  := rfl
  entryClean := rfl
  bodyClean  := fun _ => rfl
  exitClean  := rfl
  LoopRel    := fun bound i v specAcc =>
    bound < 2 ^ 64 ∧
    i ≤ bound ∧
    v.pc = 0 ∧
    v.regs .a0 = UInt64.ofNat i ∧
    v.regs .a1 = specAcc ∧
    v.regs .a2 = 1 ∧
    v.regs .t0 = δ ∧
    v.regs .t1 = UInt64.ofNat bound ∧
    1 + 4 * (bound - i) ≤ v.meter
  zero_cut := by
    intro v₀ m₀ hRel
    rcases hRel with ⟨_, _, hPc, hA0, hA1, _, _, hT1, hMeter⟩
    have hM1 : decide (1 ≤ v₀.meter) = true := decide_eq_true (by omega)
    have hEq0 : decide ((v₀.regs .a0).toNat = (v₀.regs .t1).toNat) = true := by
      rw [hA0, hT1]; rfl
    let vF : rv64hSig.Val := { v₀ with pc := 16, meter := v₀.meter - 1 }
    have hStep : (rv64hCodeMachine cyclicCounterAccGuestCode).step v₀ = .next vF := by
      change (rv64hRefStep { val := v₀, code := cyclicCounterAccGuestCode }).mapState Rv64hState.val = .next vF
      unfold rv64hRefStep
      dsimp only
      rw [hPc]
      dsimp only [cyclicCounterAccGuestCode]
      rw [hM1, hEq0]
      rfl
    refine ⟨vF, ?_, rfl, hA0, hA1⟩
    unfold cyclicGuestFullExec
    simp only [Nat.mul_zero, Nat.add_zero]
    unfold runTracedSteps
    have hF : (rv64hCodeMachine cyclicCounterAccGuestCode).fetch v₀ = some (.beq .a0 .t1 16) := by
      change cyclicCounterAccGuestCode v₀.pc = _; rw [hPc]; rfl
    rw [hF, hStep]
    dsimp only [rv64hCodeTable, id]
    unfold evalStepRegion rv64hSem evalStepRegionAux
    change (some (vF, [(_ : IsaStepObs Nat)])) = _
    dsimp only [evalPred, evalTerm, rv64hSig]
    rw [hEq0]
    simp only [↓reduceIte, evalStepRegionAux, evalCommitStores, Nat.zero_add, hM1, hPc]
    rfl
  pos_entry := by
    intro k v₀ m₀ hRel
    refine ⟨v₀, hRel, ?_⟩
    intro vLoopEnd trLoop hCuts hRelEnd
    rcases hRelEnd with ⟨_, _, hPcE, hA0E, hA1E, _, _, hT1E, hMeterE⟩
    have hTraced4 := runTableCuts_eq_runTracedSteps_4x (k + 1) v₀ vLoopEnd trLoop hCuts
    have hM1 : decide (1 ≤ vLoopEnd.meter) = true := decide_eq_true (by omega)
    have hEqEnd : decide ((vLoopEnd.regs .a0).toNat = (vLoopEnd.regs .t1).toNat) = true := by
      rw [hA0E, hT1E]; exact decide_eq_true rfl
    let vF : rv64hSig.Val := { vLoopEnd with pc := 16, meter := vLoopEnd.meter - 1 }
    have hExitStep :
        runTracedSteps (rv64hCodeTable cyclicCounterAccGuestCode) 1 vLoopEnd =
          some (vF, cyclicGuestExitObs) := by
      have hStep : (rv64hCodeMachine cyclicCounterAccGuestCode).step vLoopEnd = .next vF := by
        change (rv64hRefStep { val := vLoopEnd, code := cyclicCounterAccGuestCode }).mapState Rv64hState.val = .next vF
        unfold rv64hRefStep; dsimp only; rw [hPcE]; dsimp only [cyclicCounterAccGuestCode]
        rw [hM1, hEqEnd]; rfl
      unfold runTracedSteps
      have hF : (rv64hCodeMachine cyclicCounterAccGuestCode).fetch vLoopEnd = some (.beq .a0 .t1 16) := by
        change cyclicCounterAccGuestCode vLoopEnd.pc = _; rw [hPcE]; rfl
      rw [hF, hStep]
      dsimp only [rv64hCodeTable, id]
      unfold evalStepRegion rv64hSem evalStepRegionAux
      dsimp only [evalPred, evalTerm, rv64hSig]
      rw [hEqEnd]
      simp only [↓reduceIte, evalStepRegionAux, evalCommitStores, Nat.zero_add, hM1, hPcE]
      rfl
    have hCombined := runTracedSteps_append (rv64hCodeTable cyclicCounterAccGuestCode)
      (4 * (k + 1)) 1 v₀ vLoopEnd vF trLoop cyclicGuestExitObs hTraced4 hExitStep
    refine ⟨vF, ?_, rfl, hA0E, hA1E⟩
    unfold cyclicGuestFullExec
    rw [List.nil_append, Nat.add_comm 1 (4 * (k + 1))]
    exact hCombined
  pos_body := by
    intro bound i v specAcc hLt hRel
    rcases hRel with ⟨hBnd64, _, hPc, hA0, hA1, hA2, hT0, hT1, hMeter⟩
    have hiLt64 : i < 2 ^ 64 := Nat.lt_trans hLt hBnd64
    have hNe : decide ((v.regs .a0).toNat = (v.regs .t1).toNat) = false := by
      rw [hA0, hT1]
      change decide ((BitVec.ofNat 64 i).toNat = (BitVec.ofNat 64 bound).toNat) = false
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hiLt64, Nat.mod_eq_of_lt hBnd64]
      exact decide_eq_false (Nat.ne_of_lt hLt)
    have hM0 : decide (1 ≤ v.meter) = true := decide_eq_true (by omega)
    have hM1 : decide (1 ≤ v.meter - 1) = true := decide_eq_true (by omega)
    have hM2 : decide (1 ≤ v.meter - 1 - 1) = true := decide_eq_true (by omega)
    have hM3 : decide (1 ≤ v.meter - 1 - 1 - 1) = true := decide_eq_true (by omega)
    let v1 : rv64hSig.Val := { v with pc := 4, meter := v.meter - 1 }
    let v2 : rv64hSig.Val :=
      { v1 with
        pc := 8
        regs := updateRegs rv64hSig v1.regs [(.a1, v1.regs .a1 + v1.regs .t0)]
        meter := v1.meter - 1 }
    let v3 : rv64hSig.Val :=
      { v2 with
        pc := 12
        regs := updateRegs rv64hSig v2.regs [(.a0, v2.regs .a0 + v2.regs .a2)]
        meter := v2.meter - 1 }
    let v4 : rv64hSig.Val := { v3 with pc := 0, meter := v3.meter - 1 }
    have hS0 : (rv64hCodeMachine cyclicCounterAccGuestCode).step v = .next v1 := by
      change (rv64hRefStep { val := v, code := cyclicCounterAccGuestCode }).mapState Rv64hState.val = .next v1
      unfold rv64hRefStep; dsimp only; rw [hPc]; dsimp only [cyclicCounterAccGuestCode]
      rw [hM0, hNe]; rfl
    have hS1 : (rv64hCodeMachine cyclicCounterAccGuestCode).step v1 = .next v2 := by
      change (rv64hRefStep { val := v1, code := cyclicCounterAccGuestCode }).mapState Rv64hState.val = .next v2
      unfold rv64hRefStep; dsimp only [v1, cyclicCounterAccGuestCode]; rw [hM1]; rfl
    have hS2 : (rv64hCodeMachine cyclicCounterAccGuestCode).step v2 = .next v3 := by
      change (rv64hRefStep { val := v2, code := cyclicCounterAccGuestCode }).mapState Rv64hState.val = .next v3
      unfold rv64hRefStep; dsimp only [v2, cyclicCounterAccGuestCode]; rw [hM2]; rfl
    have hEqA2 : decide ((v3.regs .a2).toNat = (v3.regs .a2).toNat) = true := decide_eq_true rfl
    have hS3 : (rv64hCodeMachine cyclicCounterAccGuestCode).step v3 = .next v4 := by
      change (rv64hRefStep { val := v3, code := cyclicCounterAccGuestCode }).mapState Rv64hState.val = .next v4
      unfold rv64hRefStep; dsimp only [v3, cyclicCounterAccGuestCode]
      rw [hM3, hEqA2]
      simp only [↓reduceIte, IsaStepOutcome.mapState, backBranchMinus12_wraps_to_zero]
      rfl
    have hA0_v4 : v4.regs .a0 = UInt64.ofNat (i + 1) := by
      dsimp only [v4, v3, v2, v1, updateRegs, rv64hSig]
      simp only [decide_true, show decide (Rv64hReg.a0 = .a1) = false by rfl,
        show decide (Rv64hReg.a2 = .a1) = false by rfl, Bool.false_eq_true, ↓reduceIte]
      rw [hA0, hA2]
      apply u64_of_bv
      apply BitVec.eq_of_toNat_eq
      change (BitVec.ofNat 64 i + 1#64).toNat = (BitVec.ofNat 64 (i + 1)).toNat
      have hi1Lt64 : i + 1 < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hLt) hBnd64
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hiLt64,
        Nat.mod_eq_of_lt hi1Lt64, show (1 : Nat) % 2 ^ 64 = 1 by decide, Nat.mod_eq_of_lt hi1Lt64]
    have hA1_v4 : v4.regs .a1 = specAcc + δ := by
      dsimp only [v4, v3, v2, v1, updateRegs, rv64hSig]
      simp only [show decide (Rv64hReg.a1 = .a0) = false by rfl, decide_true,
        Bool.false_eq_true, ↓reduceIte]
      rw [hA1, hT0]
    refine ⟨v4, ?_, hBnd64, Nat.succ_le_of_lt hLt, rfl, hA0_v4, hA1_v4, ?_, ?_, ?_, ?_⟩
    · unfold cyclicGuestBodyCut
      unfold runTracedSteps
      have hF0 : (rv64hCodeMachine cyclicCounterAccGuestCode).fetch v = some (.beq .a0 .t1 16) := by
        change cyclicCounterAccGuestCode v.pc = _; rw [hPc]; rfl
      have hF1 : (rv64hCodeMachine cyclicCounterAccGuestCode).fetch v1 = some (.aluAdd .a1 .a1 .t0) := rfl
      have hF2 : (rv64hCodeMachine cyclicCounterAccGuestCode).fetch v2 = some (.aluAdd .a0 .a0 .a2) := rfl
      have hF3 : (rv64hCodeMachine cyclicCounterAccGuestCode).fetch v3 =
          some (.beq .a2 .a2 backBranchMinus12) := rfl
      rw [hF0, hS0]; dsimp only
      unfold runTracedSteps; rw [hF1, hS1]; dsimp only
      unfold runTracedSteps; rw [hF2, hS2]; dsimp only
      unfold runTracedSteps; rw [hF3, hS3]; dsimp only
      unfold runTracedSteps
      dsimp only [rv64hCodeTable, id]
      have hObs0 : (evalStepRegion (rv64hSem (.beq .a0 .t1 16)) v).2 =
          { pc := 0, memAccesses := [], isDoitSafe := true, specCapSafe := true, committedCells := 0 } := by
        unfold evalStepRegion rv64hSem evalStepRegionAux
        dsimp only [evalPred, evalTerm, rv64hSig]
        rw [hNe]
        simp only [Bool.false_eq_true, ↓reduceIte, evalStepRegionAux, evalCommitStores,
          Nat.zero_add, hM0, hPc]
        rfl
      have hObs1 : (evalStepRegion (rv64hSem (.aluAdd .a1 .a1 .t0)) v1).2 =
          { pc := 4, memAccesses := [], isDoitSafe := true, specCapSafe := true, committedCells := 0 } := by
        unfold evalStepRegion rv64hSem evalStepRegionAux
        simp only [evalCommitStores, Nat.zero_add, hM1]
        rfl
      have hObs2 : (evalStepRegion (rv64hSem (.aluAdd .a0 .a0 .a2)) v2).2 =
          { pc := 8, memAccesses := [], isDoitSafe := true, specCapSafe := true, committedCells := 0 } := by
        unfold evalStepRegion rv64hSem evalStepRegionAux
        simp only [evalCommitStores, Nat.zero_add, hM2]
        rfl
      have hObs3 : (evalStepRegion (rv64hSem (.beq .a2 .a2 backBranchMinus12)) v3).2 =
          { pc := 12, memAccesses := [], isDoitSafe := true, specCapSafe := true, committedCells := 0 } := by
        unfold evalStepRegion rv64hSem evalStepRegionAux
        dsimp only [evalPred, evalTerm, rv64hSig]
        rw [hEqA2]
        simp only [↓reduceIte, evalStepRegionAux, evalCommitStores, Nat.zero_add, hM3]
        rfl
      rw [hObs0, hObs1, hObs2, hObs3]
      rfl
    · dsimp only [v4, v3, v2, v1, updateRegs, rv64hSig]
      exact hA2
    · dsimp only [v4, v3, v2, v1, updateRegs, rv64hSig]
      exact hT0
    · dsimp only [v4, v3, v2, v1, updateRegs, rv64hSig]
      exact hT1
    · dsimp only [v4, v3, v2, v1]; omega

private theorem runThetaLoop_futamura_ind (δ : UInt64) (n : Nat) (hLt64 : n < 2 ^ 64)
    (initAcc : UInt64) (st : MachineState) :
    let φ : PhiEnv FutamuraPhi :=
      .cons (ty := .word 64) (sec := .pub) initAcc.toBitVec
        (.cons (ty := .word 64) (sec := .pub) (BitVec.ofNat 64 n) .nil)
    let stateTy : Ty stdAlgSig := .prod (.word 64) (.word 64)
    let resOpt := turchinProcessTree cyclicCounterAccGuestCode δ
    ∀ (res : FoldedResidualLoop),
      resOpt = some res →
      ∀ (rem i : Nat) (acc : UInt64),
        i + rem = n →
        let stepTerm : Term stdAlgSig FutamuraPhi [⟨stateTy, .lin, .pub⟩] 0 0
            (.sum stateTy (.word 64)) .pub :=
          let cntExpr := Expr.deltaVar (Sig := stdAlgSig) (Φ := FutamuraPhi) (Δ := FutamuraLoopDelta)
            (.here (by decide) rfl (.cons rfl .nil))
          let limExpr := compileSymExprInLoop res.counterVar res.accVar res.exitLimit
          let nextPair := Expr.pair splitLoopDelta
            (compileSymExprInLoop res.counterVar res.accVar res.nextCounter)
            (compileSymExprInLoop res.counterVar res.accVar res.nextAcc)
          let exitVal := compileSymExprInLoop res.counterVar res.accVar res.exitResult
          .letPair .omega .omega (by decide) (by decide)
            (.cons (g₁ := .lin) (g₂ := .zero) (g := .lin) (by decide) (by decide) .nil)
            (.deltaVar (.here (by decide) rfl .nil))
            (.gammaMux splitLoopDelta (.bvUlt splitLoopDelta cntExpr limExpr)
              (.ret (Nat.le_refl 0) (.inl nextPair))
              (.gammaMux splitLoopDelta (.bvUlt splitLoopDelta limExpr cntExpr)
                (.ret (Nat.le_refl 0) (.inl nextPair))
                (.ret (Nat.le_refl 0) (.inr exitVal))))
        (runThetaLoop
          (fun p curSt =>
            evalSem φ (.cons (mkEntryVal (Sig := stdAlgSig) (ty := stateTy) (sec := .pub) .lin p) .nil)
              curSt stepTerm)
          (fun doneVal sDone => (.ok doneVal sDone, StepObs.empty))
          (rem + 1) (BitVec.ofNat 64 i, acc.toBitVec) st).1 =
        .ok (iterSpec (counterAccSpecStep δ) rem acc).toBitVec st := by
  intro φ stateTy resOpt res hRes rem
  have hShape :
      res.counterVar = 2 ∧ res.accVar = 3 ∧
      res.exitLimit = .var 1 ∧
      res.nextCounter = .add (.var 2) (.const 1) ∧
      res.nextAcc = .add (.var 3) (.const δ) ∧
      res.exitResult = .var 3 := by
    have hEq : turchinProcessTree cyclicCounterAccGuestCode δ = resOpt := rfl
    rw [← hEq] at hRes
    injection hRes with hR
    subst hR
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  rcases hShape with ⟨hCv, hAv, hLim, hNxtC, hNxtA, hExR⟩
  induction rem with
  | zero =>
    intro i acc hSum
    rw [Nat.add_zero] at hSum
    subst hSum
    dsimp only [runThetaLoop]
    rw [hCv, hAv, hLim, hNxtC, hNxtA, hExR]
    have hUltFalse : BitVec.ult (BitVec.ofNat 64 i) (BitVec.ofNat 64 i) = false := by
      simp [BitVec.ult]
    simp [evalSem, splitDeltaEnv, splitEntryVal, evalExpr, lookupDelta, lookupPhi,
      compileSymExprInLoop, φ, hUltFalse, iterSpec]
  | succ r' ih =>
    intro i acc hSum
    have hiLtN : i < n := by omega
    have hiLt64 : i < 2 ^ 64 := Nat.lt_trans hiLtN hLt64
    have hi1Lt64 : i + 1 < 2 ^ 64 := by omega
    have hUltTrue : BitVec.ult (BitVec.ofNat 64 i) (BitVec.ofNat 64 n) = true := by
      simp [BitVec.ult, Nat.mod_eq_of_lt hiLt64, Nat.mod_eq_of_lt hLt64, hiLtN]
    have hAddCnt : BitVec.add (BitVec.ofNat 64 i) (1 : UInt64).toBitVec = BitVec.ofNat 64 (i + 1) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hiLt64,
        Nat.mod_eq_of_lt hi1Lt64, show (1 : UInt64).toBitVec.toNat = 1 by rfl]
      exact Nat.mod_eq_of_lt hi1Lt64
    have hAddAcc : BitVec.add acc.toBitVec δ.toBitVec = (acc + δ).toBitVec := rfl
    dsimp only [runThetaLoop]
    rw [hCv, hAv, hLim, hNxtC, hNxtA, hExR]
    have hStepEval :
        (evalSem φ
          (.cons (mkEntryVal (Sig := stdAlgSig) (ty := stateTy) (sec := .pub) .lin
            (BitVec.ofNat 64 i, acc.toBitVec)) .nil)
          st
          (let cntExpr := Expr.deltaVar (Sig := stdAlgSig) (Φ := FutamuraPhi) (Δ := FutamuraLoopDelta)
            (.here (by decide) rfl (.cons rfl .nil))
           let limExpr := compileSymExprInLoop 2 3 (.var 1)
           let nextPair := Expr.pair splitLoopDelta
             (compileSymExprInLoop 2 3 (.add (.var 2) (.const 1)))
             (compileSymExprInLoop 2 3 (.add (.var 3) (.const δ)))
           let exitVal := compileSymExprInLoop 2 3 (.var 3)
           Term.letPair .omega .omega (by decide) (by decide)
             (.cons (g₁ := .lin) (g₂ := .zero) (g := .lin) (by decide) (by decide) .nil)
             (.deltaVar (.here (by decide) rfl .nil))
             (.gammaMux splitLoopDelta (.bvUlt splitLoopDelta cntExpr limExpr)
               (.ret (Nat.le_refl 0) (.inl nextPair))
               (.gammaMux splitLoopDelta (.bvUlt splitLoopDelta limExpr cntExpr)
                 (.ret (Nat.le_refl 0) (.inl nextPair))
                 (.ret (Nat.le_refl 0) (.inr exitVal)))))).1 =
        .ok (.inl (BitVec.ofNat 64 (i + 1), (acc + δ).toBitVec)) st := by
      simp [evalSem, splitDeltaEnv, splitEntryVal, evalExpr, lookupDelta, lookupPhi,
        compileSymExprInLoop, evalBvBin, φ, hUltTrue, hAddCnt, hAddAcc]
    cases hFullStep :
        evalSem φ
          (.cons (mkEntryVal (Sig := stdAlgSig) (ty := stateTy) (sec := .pub) .lin
            (BitVec.ofNat 64 i, acc.toBitVec)) .nil)
          st
          (let cntExpr := Expr.deltaVar (Sig := stdAlgSig) (Φ := FutamuraPhi) (Δ := FutamuraLoopDelta)
            (.here (by decide) rfl (.cons rfl .nil))
           let limExpr := compileSymExprInLoop 2 3 (.var 1)
           let nextPair := Expr.pair splitLoopDelta
             (compileSymExprInLoop 2 3 (.add (.var 2) (.const 1)))
             (compileSymExprInLoop 2 3 (.add (.var 3) (.const δ)))
           let exitVal := compileSymExprInLoop 2 3 (.var 3)
           Term.letPair .omega .omega (by decide) (by decide)
             (.cons (g₁ := .lin) (g₂ := .zero) (g := .lin) (by decide) (by decide) .nil)
             (.deltaVar (.here (by decide) rfl .nil))
             (.gammaMux splitLoopDelta (.bvUlt splitLoopDelta cntExpr limExpr)
               (.ret (Nat.le_refl 0) (.inl nextPair))
               (.gammaMux splitLoopDelta (.bvUlt splitLoopDelta limExpr cntExpr)
                 (.ret (Nat.le_refl 0) (.inl nextPair))
                 (.ret (Nat.le_refl 0) (.inr exitVal))))) with
    | mk out1 obs1 =>
      rw [hFullStep] at hStepEval
      dsimp only at hStepEval
      rw [hStepEval]
      dsimp only
      have ihNext := ih (i + 1) (acc + δ) (by omega)
      rw [iterSpec_counterAcc_shift δ r' acc] at ihNext
      cases hRec :
          runThetaLoop
            (fun p curSt =>
              evalSem φ (.cons (mkEntryVal (Sig := stdAlgSig) (ty := stateTy) (sec := .pub) .lin p) .nil)
                curSt
                (let cntExpr := Expr.deltaVar (Sig := stdAlgSig) (Φ := FutamuraPhi) (Δ := FutamuraLoopDelta)
                  (.here (by decide) rfl (.cons rfl .nil))
                 let limExpr := compileSymExprInLoop 2 3 (.var 1)
                 let nextPair := Expr.pair splitLoopDelta
                   (compileSymExprInLoop 2 3 (.add (.var 2) (.const 1)))
                   (compileSymExprInLoop 2 3 (.add (.var 3) (.const δ)))
                 let exitVal := compileSymExprInLoop 2 3 (.var 3)
                 Term.letPair .omega .omega (by decide) (by decide)
                   (.cons (g₁ := .lin) (g₂ := .zero) (g := .lin) (by decide) (by decide) .nil)
                   (.deltaVar (.here (by decide) rfl .nil))
                   (.gammaMux splitLoopDelta (.bvUlt splitLoopDelta cntExpr limExpr)
                     (.ret (Nat.le_refl 0) (.inl nextPair))
                     (.gammaMux splitLoopDelta (.bvUlt splitLoopDelta limExpr cntExpr)
                       (.ret (Nat.le_refl 0) (.inl nextPair))
                       (.ret (Nat.le_refl 0) (.inr exitVal))))))
            (fun doneVal sDone => (.ok doneVal sDone, StepObs.empty))
            (r' + 1) (BitVec.ofNat 64 (i + 1), (acc + δ).toBitVec) st with
      | mk recOut recObs =>
        rw [hRec] at ihNext
        exact ihNext

/-- **Master 2nd-Futamura Loop-to-`θ` Theorem (`futamura2_interp_loop_collapses_to_theta_sound`):**
For **every** increment `δ : UInt64`, initial accumulator `initAcc : UInt64`, trip count `n : Nat`
(`n < 2 ^ 64`), and machine valuation `v₀ : rv64hSig.Val` initialized at `PC = 0` with
`(a0 = 0, a1 = initAcc, a2 = 1, t0 = δ, t1 = n)` and `1 + 4 * n ≤ v₀.meter`:
1. `futamura2CompileToTheta cyclicCounterAccGuestCode δ (n + 1)` terminates via Kruskal's
   `homeoEmbed` whistle + `msgGeneralizeAux` rollback + `matchConfig` folding and emits a single
   **dispatch-free `Aurora.Core.Syntax.Term.thetaLoop`** (`isDispatchFreeCoreTerm = true`,
   `0` PC fetch/decode inside the residual loop body!);
2. Executing the cyclic guest loop on the `rv64hCodeTable` interpreter for `1 + 4 * n` steps
   halts cleanly at `PC = 16` (certified by `cyclicCounterAccLoopCert δ` &
   `Aurora.Lift.table_sydtv_refines_all_n`) with `vF.regs .a1 = iterSpec (· + δ) n initAcc`
   and `AllObsClean tr = true`; AND
3. Evaluating the supercompiled `Syntax.Term.thetaLoop` under `Aurora.Core.Syntax.evalSem`
   returns `.ok (vF.regs .a1).toBitVec st` — agreeing **identically for all `n : Nat`**! -/
theorem futamura2_interp_loop_collapses_to_theta_sound
    (δ initAcc : UInt64) (n : Nat) (hLt64 : n < 2 ^ 64)
    (v₀ : rv64hSig.Val) (st : MachineState)
    (hPc : v₀.pc = 0)
    (hA0 : v₀.regs .a0 = 0)
    (hA1 : v₀.regs .a1 = initAcc)
    (hA2 : v₀.regs .a2 = 1)
    (hT0 : v₀.regs .t0 = δ)
    (hT1 : v₀.regs .t1 = UInt64.ofNat n)
    (hMeter : 1 + 4 * n ≤ v₀.meter) :
    let φ : PhiEnv FutamuraPhi :=
      .cons (ty := .word 64) (sec := .pub) initAcc.toBitVec
        (.cons (ty := .word 64) (sec := .pub) (BitVec.ofNat 64 n) .nil)
    ∃ (thetaTerm : Term stdAlgSig FutamuraPhi [] 0 0 (.word 64) .pub)
      (vF : rv64hSig.Val) (tr : List (IsaStepObs Nat)),
      futamura2CompileToTheta cyclicCounterAccGuestCode δ (n + 1) = some thetaTerm ∧
      isRootThetaLoop thetaTerm = true ∧
      isDispatchFreeCoreTerm thetaTerm = true ∧
      runTracedSteps (rv64hCodeTable cyclicCounterAccGuestCode) (1 + 4 * n) v₀ = some (vF, tr) ∧
      AllObsClean tr = true ∧
      vF.pc = 16 ∧
      vF.regs .a0 = UInt64.ofNat n ∧
      vF.regs .a1 = iterSpec (counterAccSpecStep δ) n initAcc ∧
      (evalSem φ .nil st thetaTerm).1 = .ok (vF.regs .a1).toBitVec st := by
  intro φ
  obtain ⟨thetaTerm, hComp, hRoot, hFree⟩ := futamura2CompileToTheta_isDispatchFree δ (n + 1)
  have hInitRel : (cyclicCounterAccLoopCert δ).LoopRel n 0 v₀ initAcc := by
    refine ⟨hLt64, Nat.zero_le n, hPc, hA0, hA1, hA2, hT0, hT1, ?_⟩
    simpa only [Nat.sub_zero] using hMeter
  obtain ⟨vF, hRun, ⟨hPcF, hA0F, hA1F⟩, hClean⟩ :=
    table_sydtv_refines_all_n (cyclicCounterAccLoopCert δ) n v₀ initAcc hInitRel
  refine ⟨thetaTerm, vF, _, hComp, hRoot, hFree, hRun, hClean, hPcF, hA0F, hA1F, ?_⟩
  rw [hA1F]
  unfold futamura2CompileToTheta at hComp
  cases hRes : turchinProcessTree cyclicCounterAccGuestCode δ with
  | none => rw [hRes] at hComp; cases hComp
  | some res =>
    rw [hRes] at hComp
    dsimp only [Option.map] at hComp
    injection hComp with hTEq
    subst hTEq
    have hResShape : res.initCounter = .const 0 ∧ res.initAcc = .var 0 := by
      have hT : turchinProcessTree cyclicCounterAccGuestCode δ = some res := hRes
      injection hT with hE; subst hE; exact ⟨rfl, rfl⟩
    have hInd := runThetaLoop_futamura_ind δ n hLt64 initAcc st res hRes n 0 initAcc
      (Nat.zero_add n)
    dsimp only [lowerResidualLoopToTheta, evalSem, splitDeltaEnv, evalExpr]
    rw [hResShape.1, hResShape.2]
    dsimp only [compileSymExprEntry, evalExpr, lookupPhi, φ]
    have hZeroBv : (0 : UInt64).toBitVec = BitVec.ofNat 64 0 := rfl
    rw [hZeroBv]
    have hContEq :
        (fun (doneVal : BitVec 64) (sDone : MachineState) =>
          evalSem φ
            (.cons (mkEntryVal (Sig := stdAlgSig) (ty := .word 64) (sec := .pub) .lin doneVal) .nil)
            sDone
            (.ret (Nat.le_refl 0) (.deltaVar (.here (by decide) rfl .nil)))) =
        (fun (doneVal : BitVec 64) (sDone : MachineState) => (.ok doneVal sDone, StepObs.empty)) := by
      funext doneVal sDone
      rfl
    rw [hContEq]
    exact hInd

/-! ## 5. Closed 0-Binder Gate-4 Witnesses (`aurora-lint` Gate 4) -/

@[expose] def sampleCyclicInitVal : rv64hSig.Val where
  pc    := 0
  regs  := fun
    | .a0 => 0
    | .a1 => 10
    | .a2 => 1
    | .t0 => 7
    | .t1 => 4
    | _   => 0
  mem   := { phys := fun _ => 0 }
  meter := 32

/-- Closed 0-binder witness exercising `cyclicCounterAccLoopCert.LoopRel`, `whistleConfig`,
`turchinProcessTree`, and `futamura2CompileToTheta`. -/
theorem futamuraLoop_predicates_witnessed :
    TableLoopCert.LoopRel (cyclicCounterAccLoopCert 7) 4 0 sampleCyclicInitVal 10 ∧
    whistleConfig (guestLoopEntryConfig 7) (guestLoopEntryConfig 7) = true ∧
    (futamura2CompileToTheta cyclicCounterAccGuestCode 7 5).isSome = true :=
  ⟨⟨by decide, by decide, rfl, rfl, rfl, rfl, rfl, rfl, by decide⟩,
   whistleConfig_refl (guestLoopEntryConfig 7),
   rfl⟩

end Aurora.Rewrite.Futamura

end