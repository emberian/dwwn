module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Meta.KripkeNbe

/-!
# Sharing through a higher-order generator

A generator is consumed once by let-insertion. The bound atom, passed
through a meta-level function, can be read repeatedly. The arithmetic
below runs in arbitrary mixed object contexts and at either secrecy.
-/

public section
namespace Aurora.Meta.HigherOrderNbe

open Aurora.Core Aurora.Core.Syntax Aurora.Meta.Stage Aurora.Meta.ContextualDeLaM

set_option autoImplicit false
set_option backward.match.sparseCases false

variable {Sig : AlgSig} {Φ : IntCtx Sig} {r : Sig.Regime} {s : SecrecyLabel}

namespace PolyGen

variable {a : Ty Sig} {k n m : Nat}

/-- A generator has fixed scalar width `n` if it adds `n` to every
fixed-width continuation, across all renamings and future hub levels. -/
@[expose] def FixedWidth (g : PolyGen Φ k r s a) (n : Nat) : Prop :=
  ∀ {Ψ l u} (ρ : PhiRen Φ Ψ) (h : k ≤ l) (p : Nat) (holder : CommitHolder)
    (f : ∀ {j}, l ≤ j → PolyForm Ψ j r s a → Term Sig Ψ (mkCellDeltaCtxSec Sig r s j) p p u s)
    (b : Nat), (∀ {j} (e : l ≤ j) q, (f e q).committedScalarElems = b) →
      (g.run ρ h p holder f).committedScalarElems = n + b

/-- Let-insertion consumes the producer exactly once and adds one scalar
regardless of how often the body reads its bound wire. -/
theorem FixedWidth.letHub (tag : UInt64) {g : PolyGen Φ k r s (.alg r)}
    (body : ∀ {Ψ l}, PhiRen Φ Ψ → k ≤ l → Fin l → PolyGen Ψ l r s a)
    (hg : FixedWidth g n)
    (hb : ∀ {Ψ l} (ρ : PhiRen Φ Ψ) (h : k ≤ l) i, FixedWidth (body ρ h i) m) :
    FixedWidth (PolyGen.letHub tag g body) (n + 1 + m) := by
  intro Ψ l u ρ h p holder f b hf
  rw [Nat.add_assoc n 1 m, Nat.add_assoc n (1+m) b, Nat.add_assoc 1 m b]
  apply hg
  intro j e q
  apply congrArg (Nat.add 1)
  apply hb
  intro i h' x
  exact hf _ x

theorem FixedWidth.stage {g : PolyGen Φ 0 r s a} (hg : FixedWidth g n)
    (p : Nat) (holder : CommitHolder) :
    (PolyGen.stage p holder g).committedScalarElems = n :=
  hg (.refl Φ) (Nat.le_refl 0) p holder
    (u := a) (fun {_} _ q => .ret (Nat.le_refl p) (q.expr (Nat.le_refl _))) 0
    (fun {_} _ _ => rfl)

end PolyGen

/-- The argument to the meta-level doubling function is a wire. -/
@[expose] def doubleHubHoM (tag : UInt64) (v : PhiVar Φ (.alg r) s) :
    HoMTerm Sig Φ [] (.polyGen r s (.alg r)) :=
  .codeLetHub tag (.codePhiVar v)
    (.app (.lam (dom := .hubAtom r s)
      (.codeBin .add 0 0 (.codeHub (.var .here)) (.codeHub (.var .here))))
      (.var .here))

/-- One commitment, one scalar and one absorption. A hidden input or remote
holder also spends exactly one nonce. This fixes the entire resulting state
and observation, including the transcript contents and word count. -/
theorem lam_bound_hubAtom_single_commit_and_transcript
    (p : Nat) (holder : CommitHolder) (tag : UInt64)
    (v : PhiVar Φ (.alg r) s) (φ : PhiEnv Φ) (st : MachineState) :
    let t := stageHoM p holder (doubleHubHoM tag v)
    let x := lookupPhi φ v
    let words := Sig.encodeWords r x
    let clear := s == .pub && holder == .localProver
    let absorbed := if clear then tag :: UInt64.ofNat (p + st.phaseOffset) :: words
      else st.blindCommit tag (p + st.phaseOffset) holder words (st.padTape st.blindNonce)
    let post := if clear then { st with transcript := st.transcript ++ absorbed }
      else { st with transcript := st.transcript ++ absorbed, blindNonce := st.blindNonce + 1 }
    t.committedScalarElems = 1 ∧ (costStaticCircuit t).committedCells = 1 ∧
      evalSem φ .nil st t = (.ok ((Sig.ring r).add x x) post,
        { StepObs.empty with transcriptCount := absorbed.length }) :=
  ⟨rfl, rfl, rfl⟩

/-- The reference recurrence is independent of staging. -/
@[expose] def iterSquare {R : Type} (C : CommRingModel R) (n : Nat) (x : R) : R :=
  iterateN n (fun y => C.mul y y) x

private theorem mul_iterate_add {R : Type} (C : CommRingModel R) (x : R) (a b : Nat) :
    iterateN (a + b) (C.mul x) C.one =
      C.mul (iterateN a (C.mul x) C.one) (iterateN b (C.mul x) C.one) := by
  induction a with
  | zero => rw [Nat.zero_add, iterateN, C.one_mul]
  | succ a ih => rw [Nat.succ_add, iterateN, ih, iterateN, C.mul_assoc]

/-- Repeated squaring has the same value as multiplying by the original
input exactly `2^n` times, starting from one. -/
theorem iterSquare_eq_pow {R : Type} (C : CommRingModel R) (n : Nat) (x : R) :
    iterSquare C n x = iterateN (2 ^ n) (C.mul x) C.one := by
  induction n with
  | zero => exact (C.mul_one x).symm
  | succ n ih =>
    rw [Nat.pow_succ, Nat.mul_two, mul_iterate_add, ← ih]
    rfl

/-- Each iteration binds the preceding product and reuses the wire as both
operands. There is no duplication of the preceding generator. -/
@[expose] def squareStep (r : Sig.Regime) (s : SecrecyLabel) :
    HoMTerm Sig Φ [] (.mArr (.polyGen r s (.alg r)) (.polyGen r s (.alg r))) :=
  .lam (.codeLetHub 0x99 (.var .here)
    (.codeBin .mul 0 0 (.codeHub (.var .here)) (.codeHub (.var .here))))

/-- Leave the final product virtual. For one squaring no hub is required. -/
@[expose] def iterSquareHoM (v : PhiVar Φ (.alg r) s) :
    Nat → HoMTerm Sig Φ [] (.polyGen r s (.alg r))
  | 0 => .codePhiVar v
  | n + 1 => .foldNat n (.codeBin .mul 0 0 (.codePhiVar v) (.codePhiVar v)) (squareStep r s)

theorem iterSquareHoM_denote (v : PhiVar Φ (.alg r) s) (n : Nat) (φ : PhiEnv Φ) :
    (denoteHoM φ .nil (iterSquareHoM v n)).value = iterSquare (Sig.ring r) n (lookupPhi φ v) := by
  cases n with
  | zero => rfl
  | succ n =>
    induction n with
    | zero => rfl
    | succ n ih => exact congrArg (fun x => (Sig.ring r).mul x x) ih

/-- The first multiplication is virtual. Every subsequent iteration
shares exactly one intermediate product. -/
theorem iterSquareHoM_width (v : PhiVar Φ (.alg r) s) (n : Nat) :
    PolyGen.FixedWidth (evalHoM .nil (iterSquareHoM v n)) (n - 1) := by
  cases n with
  | zero =>
    intro Ψ l u ρ h p holder f b hf
    rw [Nat.zero_sub, Nat.zero_add]
    apply hf
  | succ n =>
    induction n with
    | zero =>
      intro Ψ l u ρ h p holder f b hf
      change _ = 0 + b
      rw [Nat.zero_add b]
      apply hf
    | succ n ih =>
      refine PolyGen.FixedWidth.letHub 0x99
        (fun {_ _} _ _ i => PolyGen.bin .mul 0 0 (.hub i) (.hub i))
        ih (m := 0) ?_
      intro Ψ l ρ h i Χ k u σ e p holder f b hf
      rw [Nat.zero_add]
      apply hf

/-- The input is obtained through unrelated slots, with mixed secrecy. -/
theorem mixed_hidden_squaring_width :
    let Φ : IntCtx stdAlgSig := [(.cap,.pub), (.word 64,.hid), (.alg .gf2_64,.hid)]
    let x : PhiVar Φ (.alg .gf2_64) .hid := .there (.there (.here rfl))
    PolyGen.FixedWidth (evalHoM .nil (iterSquareHoM x 32)) 31 :=
  iterSquareHoM_width _ 32

/-- Exact scalar width in the core syntax, degree bound and live evaluation
for arbitrary inputs, including hidden slots interleaved with other sorts. -/
theorem iterated_squaring_linear_commits (v : PhiVar Φ (.alg r) s) (n p : Nat)
    (holder : CommitHolder) (φ : PhiEnv Φ) (st : MachineState) :
    let t := stageHoM p holder (iterSquareHoM v n)
    t.committedScalarElems = n - 1 ∧ (costStaticCircuit t).maxDegree ≤ 2 ∧
      ∃ post, (evalSem φ .nil st t).1 =
        .ok (iterSquare (Sig.ring r) n (lookupPhi φ v)) post := by
  obtain ⟨he, hd⟩ := stageHoM_evalSem_sound p holder (iterSquareHoM v n) φ st
  refine ⟨?_, hd, ?_⟩
  · exact PolyGen.FixedWidth.stage (g := evalHoM .nil (iterSquareHoM v n))
      (n := n - 1) (iterSquareHoM_width v n) p holder
  · cases h : (evalSem φ .nil st (stageHoM p holder (iterSquareHoM v n))).1 with
    | trapped reason stopped => rw [h] at he; exact False.elim he
    | ok x post =>
      rw [h] at he
      exact ⟨post, congrArg (fun y => Prelude.StepOutcome.ok y post)
        (Eq.trans he (iterSquareHoM_denote v n φ))⟩

end Aurora.Meta.HigherOrderNbe
end
