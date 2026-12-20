module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.ScalarWidth
public import Aurora.Proof.BridgeCut
public import Aurora.Proof.Soundcalc

/-!
# Materializing a linear layer or pulling back its observation

The two programs share an open context. Only the matrix is static.
The producer commits rows in order and consumes each committed cell once.
The coterm moves the observation across the matrix before pairing it with the input.
-/

public section
namespace Aurora.Meta.PolarizedMetatheory
open Aurora.Core Aurora.Core.Syntax Aurora.Proof
open Aurora.Proof.MBP Aurora.Proof.Soundcalc
set_option backward.match.sparseCases false

variable {R : Type} {m n k : Nat}

/-- Domain first, codomain second. BridgeCut indexes its matrices by rows first. -/
abbrev LinMap (R : Type) (m n : Nat) := BridgeCut.LinOp R n m
abbrev dotVec (C : CommRingModel R) (u v : Fin k → R) := BridgeCut.innerVec C u v
abbrev applyLin (C : CommRingModel R) (W : LinMap R m n) (x : Fin m → R) :=
  BridgeCut.applyLin C W x
@[expose] def transposeLin (W : LinMap R m n) : LinMap R n m := fun j i => W i j

theorem dotVec_applyLin_eq_transpose (C : CommRingModel R) (W : LinMap R m n)
    (α : Fin n → R) (x : Fin m → R) :
    dotVec C α (applyLin C W x) = dotVec C (applyLin C (transposeLin W) α) x :=
  BridgeCut.inner_applyLin_eq_pullCoterm C W α x

variable {S : AlgSig} {r : S.Regime} {Φ : List (Ty S × SecrecyLabel)}

abbrev LinInputs (Φ : List (Ty S × SecrecyLabel)) (r : S.Regime) (k : Nat) :=
  Fin k → PhiVar Φ (.alg r) .pub
abbrev LinExpr (Φ : List (Ty S × SecrecyLabel)) (r : S.Regime) :=
  Expr S Φ [] (.alg r) .pub

@[expose] def readLin (φ : PhiEnv Φ) (x : LinInputs Φ r k) : Fin k → S.Carrier r :=
  fun i => lookupPhi φ (x i)

@[expose] def sumLin : {k : Nat} → (Fin k → LinExpr Φ r) → LinExpr Φ r
  | 0, _ => .litAlg r (S.ring r).zero .nil
  | _+1, f => .algBin .add .nil (headFin f) (sumLin (tailFin f))
termination_by structural k _ => k

theorem sumLin_eval (φ : PhiEnv Φ) (f : Fin k → LinExpr Φ r) :
    evalExpr φ .nil (sumLin f) = finSum (S.ring r) (fun i => evalExpr φ .nil (f i)) := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg ((S.ring r).add (evalExpr φ .nil (headFin f))) (ih (tailFin f))

theorem sumLin_degree (f : Fin k → LinExpr Φ r) (d : List Nat) (b : Nat)
    (h : ∀ i, exprDegreeEnv d [] (f i) ≤ b) : exprDegreeEnv d [] (sumLin f) ≤ b := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih => exact Nat.max_le.mpr ⟨h 0, ih (tailFin f) (fun i => h i.succ)⟩

@[expose] def linRow (w : Fin m → S.Carrier r) (x : LinInputs Φ r m) : LinExpr Φ r :=
  sumLin fun j => .algScale (w j) (.phiVar (x j) .nil)

@[expose] def readCellLin (Φ : List (Ty S × SecrecyLabel)) (r : S.Regime) (p : Nat) :
    Term S Φ [⟨.downPos (.alg r),.linExact,.pub⟩] p p (.alg r) .pub :=
  .ret (Nat.le_refl _) (.readCommitted (.deltaVar (.here (by decide) rfl .nil)))

@[expose] def commitLin (p : Nat) (tag : UInt64) (e : LinExpr Φ r) :
    Term S Φ [] p p (.alg r) .pub :=
  .shiftCommit .localProver tag .linExact (by decide) .nil e (readCellLin Φ r p)

@[expose] def forwardCommitLinTerm (p : Nat) {n : Nat} {Φ : List (Ty S × SecrecyLabel)}
    (W : LinMap (S.Carrier r) m n) (α : LinInputs Φ r n) (x : LinInputs Φ r m) :
    Term S Φ [] p p (.alg r) .pub :=
  match n with
  | 0 => .ret (Nat.le_refl _) (.litAlg r (S.ring r).zero .nil)
  | n+1 =>
    .letPhi .nil (commitLin p (UInt64.ofNat n) (linRow (headFin W) x))
      (.letPhi .nil (forwardCommitLinTerm p (tailFin W)
        (fun i => .there (α i.succ)) (fun j => .there (x j)))
        (.ret (Nat.le_refl _) (.algBin .add .nil
          (.algBin .mul .nil (.phiVar (.there (.there (α 0))) .nil)
            (.phiVar (.there (.here rfl)) .nil)) (.phiVar (.here rfl) .nil))))
termination_by structural n

theorem forwardCommitLinTerm_committedScalarElems (p : Nat) (W : LinMap (S.Carrier r) m n)
    (α : LinInputs Φ r n) (x : LinInputs Φ r m) :
    (forwardCommitLinTerm p W α x).committedScalarElems = n := by
  induction n generalizing Φ with
  | zero => rfl
  | succ n ih =>
    change 1 + ((forwardCommitLinTerm p (Φ := (.alg r,.pub)::Φ) (tailFin W)
      (fun i => .there (α i.succ)) (fun j => .there (x j))).committedScalarElems + 0) = _
    rw [ih, Nat.one_add]

/-- Transcript words for the row commitments, including tag and phase. -/
@[expose] def rowLog (r : S.Regime) (phase : Nat) : {n : Nat} → (Fin n → S.Carrier r) → List UInt64
  | 0, _ => []
  | n+1, y => (UInt64.ofNat n :: UInt64.ofNat phase :: S.encodeWords r (headFin y)) ++
      rowLog r phase (tailFin y)
termination_by structural n _ => n

theorem forwardCommitLinTerm_evalSem (p : Nat) (W : LinMap (S.Carrier r) m n)
    (α : LinInputs Φ r n) (x : LinInputs Φ r m) (φ : PhiEnv Φ) (st : MachineState) :
    let y := applyLin (S.ring r) W (readLin φ x)
    (evalSem φ .nil st (forwardCommitLinTerm p W α x)).1 =
      .ok (dotVec (S.ring r) (readLin φ α) y)
        { st with transcript := st.transcript ++ rowLog r (p + st.phaseOffset) y } := by
  induction n generalizing Φ st with
  | zero => intro y; rw [rowLog, List.append_nil]; rfl
  | succ n ih =>
    intro y
    let z := headFin y
    let words := UInt64.ofNat n :: UInt64.ofNat (p + st.phaseOffset) :: S.encodeWords r z
    let ψ := PhiEnv.cons (ty := .alg r) (sec := .pub) z φ
    have step := ih (tailFin W) (fun i => .there (α i.succ)) (fun j => .there (x j))
      ψ {st with transcript := st.transcript ++ words}
    have hy : evalExpr φ .nil (linRow (headFin W) x) = z := sumLin_eval _ _
    rw [forwardCommitLinTerm]
    simp only [commitLin, readCellLin, evalSem, splitDeltaEnv, evalExpr, hy, beq_self_eq_true,
      Bool.and_self, ↓reduceIte]
    erw [step]
    rw [rowLog, List.append_assoc]
    rfl

@[expose] def pullLinExpr (W : LinMap (S.Carrier r) m n) (α : LinInputs Φ r n)
    (x : LinInputs Φ r m) : LinExpr Φ r :=
  sumLin fun j => .algBin .mul .nil
    (sumLin fun i => .forceVirt (.virtPullbackLin (transposeLin W j i)
      (.virtLift 1 (.phiVar (α i) .nil)))) (.phiVar (x j) .nil)

@[expose] def backwardPullbackLinTerm (p : Nat) (W : LinMap (S.Carrier r) m n)
    (α : LinInputs Φ r n) (x : LinInputs Φ r m) : Term S Φ [] p p (.alg r) .pub :=
  .ret (Nat.le_refl _) (pullLinExpr W α x)

theorem backwardPullbackLinTerm_evalSem (p : Nat) (W : LinMap (S.Carrier r) m n)
    (α : LinInputs Φ r n) (x : LinInputs Φ r m) (φ : PhiEnv Φ) (st : MachineState) :
    evalSem φ .nil st (backwardPullbackLinTerm p W α x) =
      (.ok (dotVec (S.ring r) (applyLin (S.ring r) (transposeLin W) (readLin φ α))
        (readLin φ x)) st, StepObs.empty) := by
  change (Aurora.Prelude.StepOutcome.ok (evalExpr φ .nil (pullLinExpr W α x)) st, StepObs.empty) = _
  unfold pullLinExpr
  rw [sumLin_eval]
  simp only [evalExpr, evalAlgBin, splitDeltaEnv, sumLin_eval]
  rfl

theorem backwardPullbackLinTerm_evalSem_eq_forward (p : Nat) (W : LinMap (S.Carrier r) m n)
    (α : LinInputs Φ r n) (x : LinInputs Φ r m) (φ : PhiEnv Φ) (st : MachineState) :
    ∃ v post, (evalSem φ .nil st (forwardCommitLinTerm p W α x)).1 = .ok v post ∧
      evalSem φ .nil st (backwardPullbackLinTerm p W α x) = (.ok v st, StepObs.empty) := by
  rw [forwardCommitLinTerm_evalSem, backwardPullbackLinTerm_evalSem]
  erw [dotVec_applyLin_eq_transpose]
  exact ⟨_, _, rfl, rfl⟩

private theorem input_degree {a : Ty S} {s : SecrecyLabel} (v : PhiVar Φ a s) (k : Nat) :
    phiVarDeg (List.replicate k 1) v = 1 := by
  induction v generalizing k with
  | here => cases k <;> rfl
  | there _ ih => cases k with
    | zero => rfl
    | succ k => exact ih k

theorem backwardPullbackLinTerm_zero_commits (p : Nat) (W : LinMap (S.Carrier r) m n)
    (α : LinInputs Φ r n) (x : LinInputs Φ r m) :
    let t := backwardPullbackLinTerm p W α x
    t.committedScalarElems = 0 ∧ (costStaticCircuit t).maxDegree ≤ 2 := by
  refine ⟨rfl, sumLin_degree _ _ _ ?_⟩
  intro j
  apply Nat.add_le_add (sumLin_degree _ _ 1 ?_) (Nat.le_of_eq (input_degree (x j) _))
  intro i
  exact Nat.max_le.mpr ⟨Nat.le_refl 1, Nat.le_of_eq (input_degree (α i) _)⟩

/-- Every pair of concrete vectors is realizable, even with disjoint input
blocks. The terms only see indices into the concatenated context. -/
@[expose] def linVars (r : S.Regime) : (k : Nat) → LinInputs (List.replicate k (.alg r,.pub)) r k
  | 0 => Fin.elim0
  | k+1 => Fin.cases (.here rfl) (fun i => .there (linVars r k i))
termination_by structural k => k

@[expose] def linEnv (r : S.Regime) :
    {k : Nat} → (Fin k → S.Carrier r) → PhiEnv (List.replicate k (.alg r,.pub))
  | 0, _ => .nil
  | _+1, v => .cons (headFin v) (linEnv r (tailFin v))
termination_by structural k _ => k

theorem linVars_read (r : S.Regime) (v : Fin k → S.Carrier r) (i : Fin k) :
    lookupPhi (linEnv r v) (linVars r k i) = v i := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih => cases i using Fin.cases with
    | zero => rfl
    | succ j => exact ih (tailFin v) j

theorem linPrograms_on_vectors (p : Nat) (W : LinMap (S.Carrier r) m n)
    (α : Fin n → S.Carrier r) (x : Fin m → S.Carrier r) (st : MachineState) :
    let vs := linVars r (n+m)
    let a := fun i => vs (Fin.castAdd m i)
    let u := fun j => vs (Fin.natAdd n j)
    let φ := linEnv r (Fin.addCases (motive := fun _ => S.Carrier r) α x)
    let value := dotVec (S.ring r) α (applyLin (S.ring r) W x)
    ∃ post, (evalSem φ .nil st (forwardCommitLinTerm p W a u)).1 = .ok value post ∧
      evalSem φ .nil st (backwardPullbackLinTerm p W a u) = (.ok value st, StepObs.empty) := by
  intro vs a u φ value
  have ha : readLin φ a = α := by funext i; exact (linVars_read _ _ _).trans (Fin.addCases_left i)
  have hx : readLin φ u = x := by funext i; exact (linVars_read _ _ _).trans (Fin.addCases_right i)
  rw [forwardCommitLinTerm_evalSem, backwardPullbackLinTerm_evalSem, ha, hx]
  unfold value
  erw [dotVec_applyLin_eq_transpose]
  exact ⟨_, rfl, rfl⟩

/-- The uncapped Schwartz–Zippel budget for a round of the indicated
syntactic degree. This accounts for a bound, without assuming tightness. -/
@[expose] def roundCharge (q : Nat) (hq : 0 < q) (c : CircuitMetrics) : ExactRat :=
  .mk c.maxDegree q hq

/-- Both cuts reduce to the same value observation. The commitment resets
the degree at the *next* round. The enclosing circuit still pays for the
product. For a constant product the degree rises on commitment, so only
a positive total degree admits the stated nonnegative difference. -/
theorem cut_slide_commit_vs_pullback_rbr (p : Nat) (tag : UInt64)
    (a b : Expr S Φ [] (.upNeg r) .pub) (φ : PhiEnv Φ) (st : MachineState)
    (degrees : List Nat) (fieldCard : Nat) (hq : 0 < fieldCard) :
    let d₁ := exprDegreeEnv degrees [] a
    let d₂ := exprDegreeEnv degrees [] b
    let product := Expr.forceVirt (.virtMul .nil a b)
    let down := commitLin p tag product
    let up := Term.ret (Nat.le_refl p) product
    let next := costStaticCircuitEnv degrees [1] (readCellLin Φ r p)
    let virtual := costStaticCircuitEnv degrees [] up
    let charge := roundCharge fieldCard hq
    down.committedScalarElems = 1 ∧ up.committedScalarElems = 0 ∧
    (costStaticCircuitEnv degrees [] down).maxDegree = Nat.max 1 (d₁ + d₂) ∧
    next.maxDegree = 1 ∧ virtual.maxDegree = d₁ + d₂ ∧
    charge next = ExactRat.mk 1 fieldCard hq ∧
    charge virtual = ExactRat.mk (d₁ + d₂) fieldCard hq ∧
    (1 ≤ d₁ + d₂ →
      ((charge next).add (.mk (d₁ + d₂ - 1) fieldCard hq)).eq (charge virtual)) ∧
    let value := (S.ring r).mul (evalExpr φ .nil a).val (evalExpr φ .nil b).val
    let words := tag :: UInt64.ofNat (p + st.phaseOffset) :: S.encodeWords r value
    (evalSem φ .nil st down).1 = .ok value { st with transcript := st.transcript ++ words } ∧
    evalSem φ .nil st up = (.ok value st, StepObs.empty) := by
  intro d₁ d₂ product down up next virtual charge
  refine ⟨rfl, rfl, Nat.max_eq_left (Nat.le_max_left 1 (d₁ + d₂)), rfl, rfl, rfl, rfl, ?_, ?_⟩
  · intro h
    change (1 * fieldCard + (d₁ + d₂ - 1) * fieldCard) * fieldCard =
      (d₁ + d₂) * (fieldCard * fieldCard)
    rw [← Nat.add_mul, Nat.add_sub_of_le h, Nat.mul_assoc]
  · exact ⟨rfl, rfl⟩

end Aurora.Meta.PolarizedMetatheory
end
