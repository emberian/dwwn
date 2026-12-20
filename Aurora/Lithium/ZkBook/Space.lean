module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Lithium.Judges

/-! # The 150 KiB checker and deep arena accounting -/

public section

namespace Aurora.Lithium

open Aurora.Core
open Aurora.Core.ABT
open Aurora.Core.Judge
open Aurora.Proof.PresSquares

/-- Strict `150 KiB` (`153,600` bytes = `19,200` 64-bit words) `SpaceBank` arena ceiling for `aurorac-micro`. -/
@[expose] def AURORAC_MICRO_MAX_BYTES : Nat := 153600

/-! The arena stores counted, flat vectors. Each natural occupies a limb count
and at least one 64-bit limb. Signed coefficients use a signed count. The
resident input is immutable. Scratch reservations are reused between phases.
This model concerns the packed checker, not the host runtime's object headers. -/

@[expose] def natWords (n : Nat) : Nat :=
  if n < 18446744073709551616 then 2 else 2 + n.log2 / 64

@[expose] def intWords (z : Int) : Nat := natWords z.natAbs

@[expose] def sumWords {α : Type} (size : α → Nat) (xs : List α) : Nat :=
  xs.foldl (fun n x => n + size x) 0

theorem sumWords_cons {α : Type} (size : α → Nat) (x : α) (xs : List α) :
    sumWords size (x :: xs) = size x + sumWords size xs := by
  have he : ∀ a b, xs.foldl (fun n t => n + size t) (a + b) =
      a + xs.foldl (fun n t => n + size t) b := by
    induction xs with
    | nil => intros; rfl
    | cons y ys ih =>
      intro a b
      simp only [List.foldl_cons, Nat.add_assoc, ih]
  simpa only [sumWords, List.foldl_cons, Nat.zero_add, Nat.add_zero] using he (size x) 0

@[expose] def vectorWords {α : Type} (size : α → Nat) (xs : List α) : Nat :=
  1 + sumWords size xs

@[expose] def clauseWords (c : CnfClause) : Nat :=
  vectorWords (fun l => natWords l.var + 1) c

@[expose] def lratDeepWords (c : LratClaim) (p : LratCert) : Nat :=
  natWords c.claimId + natWords p.claimId + vectorWords clauseWords c.cnf +
    vectorWords (fun s => clauseWords s.newClause + vectorWords natWords s.hints) p.steps

@[expose] def farkasDeepWords (c : FarkasClaim) (p : FarkasCert) : Nat :=
  natWords c.claimId + natWords p.claimId +
    vectorWords (fun r => vectorWords intWords r.coeffs + intWords r.rhs) c.ineqs +
    vectorWords natWords p.multipliers

@[expose] def polyWords (p : Poly) : Nat :=
  vectorWords (fun t => intWords t.1 + vectorWords natWords t.2) p

@[expose] def grobnerDeepWords (c : GrobnerClaim) (p : GrobnerCert) : Nat :=
  natWords c.claimId + natWords p.claimId + polyWords c.target +
    vectorWords polyWords c.gens + vectorWords polyWords p.cofactors

mutual
  @[expose] def groundWords : GroundTerm → Nat
    | .sym tag args => natWords tag + groundArgsWords args
  @[expose] def groundArgsWords : List GroundTerm → Nat
    | [] => 1
    | t :: ts => groundWords t + groundArgsWords ts
end

@[expose] def ccStepWords : CcStep → Nat
  | .hyp j | .symm j => 1 + natWords j
  | .refl t => 1 + groundWords t
  | .trans l r => 1 + natWords l + natWords r
  | .congSym tag js => 1 + natWords tag + vectorWords natWords js

@[expose] def ccDeepWords (c : CcClaim) (p : CcCert) : Nat :=
  natWords c.claimId + natWords p.claimId + natWords p.rootIdx +
    vectorWords (fun h => groundWords h.1 + groundWords h.2) c.hyps +
    groundWords c.lhs + groundWords c.rhs + vectorWords ccStepWords p.dag

/-- One dispatch tag followed by the complete mathematical claim and proof. -/
@[expose] def certCutWords : CertCutPayload → Nat
  | .lrat c p => 1 + lratDeepWords c p
  | .farkas c p => 1 + farkasDeepWords c p
  | .grobner c p => 1 + grobnerDeepWords c p
  | .cc c p => 1 + ccDeepWords c p

theorem deepWords_ge_payload_elements (id : Nat) (cl : CnfClause) (cs : CnfFormula)
    (p : LratCert) :
    cl.length ≤ certCutWords (.lrat ⟨id, cl :: cs⟩ p) := by
  have h : cl.length ≤ clauseWords cl := by
    induction cl with
    | nil => exact Nat.zero_le _
    | cons l ls ih =>
      simp only [clauseWords, vectorWords, sumWords_cons, List.length_cons] at ih ⊢
      omega
  simp only [certCutWords, lratDeepWords, vectorWords, sumWords_cons]
  omega

theorem certCutWords_strict_literal (id : Nat) (l : CnfLit) (cl : CnfClause)
    (cs : CnfFormula) (p : LratCert) :
    certCutWords (.lrat ⟨id, cl :: cs⟩ p) < certCutWords (.lrat ⟨id, (l :: cl) :: cs⟩ p) := by
  simp only [certCutWords, lratDeepWords, vectorWords, sumWords_cons, clauseWords]
  omega

/-- Upper bound for the complete cofactor expansion before cancellation.
Each pair of terms contributes both exponent vectors and at most the sum
of the two coefficient widths. No product is built to compute the bound. -/
@[expose] def productWords : List Poly → List Poly → Nat
  | q :: qs, g :: gs =>
    polyWords q * g.length + polyWords g * q.length + productWords qs gs
  | _, _ => 0

@[expose] def maxWords {α : Type} (size : α → Nat) (xs : List α) : Nat :=
  xs.foldl (fun n x => max n (size x)) 0

/-- Scratch for the clause handle array and one propagation. A packed unit
tree node uses variable and sign handles, two child offsets and a subtree size.
Reserve another pair per unit for the initial signed literals. -/
@[expose] def lratScratchWords (c : LratClaim) (p : LratCert) : Nat :=
  let db := c.cnf.length + p.steps.length
  let longest := max (maxWords List.length c.cnf) (maxWords (fun s => s.newClause.length) p.steps)
  let units := maxWords (fun s => s.newClause.length + s.hints.length) p.steps
  2 * (db + 1) + 2 * longest + 7 * units + 8

/-- Two accumulators and a scaled row, including the RHS. Multiplication
adds operand widths, summation needs at most the row count's extra limbs. -/
@[expose] def farkasScratchWords (c : FarkasClaim) (p : FarkasCert) : Nat :=
  let width := 1 + maxWords (fun r => r.coeffs.length) c.ineqs
  let entry := maxWords (fun r => max (intWords r.rhs) (maxWords intWords r.coeffs)) c.ineqs
  let limbs := entry + maxWords natWords p.multipliers + natWords c.ineqs.length
  3 * width * limbs + 2 * c.ineqs.length + 8

/-- Source expansion, negated sum, remainder, and a merge buffer. Sorting
and combining terms cannot increase total exponent or coefficient storage. -/
@[expose] def grobnerScratchWords (c : GrobnerClaim) (p : GrobnerCert) : Nat :=
  let expanded := productWords p.cofactors c.gens
  2 * expanded + 2 * (polyWords c.target + expanded) + 8

/-- The same scan that gates replay reserves six words per visit (frame
and pair of handles), with tags and ground input terms borrowed by offset.
Stop sizing once the traversal alone exhausts the entire arena. -/
@[expose] def ccScratchWords (c : CcClaim) (p : CcCert) : Nat :=
  match (ccWork c.hyps p.dag p.rootIdx).run 19200 with
  | none => 19201
  | some left => 8 + 6 * (19200 - left)

@[expose] def certScratchWords : CertCutPayload → Nat
  | .lrat c p => lratScratchWords c p
  | .farkas c p => farkasScratchWords c p
  | .grobner c p => grobnerScratchWords c p
  | .cc c p => ccScratchWords c p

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

@[expose] def opWords (op : KernelOp) : Nat :=
  vectorWords natWords (AuroraOp.kernelFields op)

mutual
  @[expose] def abtWords : ABT → Nat
    | .bvar i => 1 + natWords i
    | .node op kids => 1 + opWords op + kidWords kids
  @[expose] def kidWords : {ks : List Nat} → ScopedKids ks → Nat
    | _, .nil => 1
    | _, .cons k body rest => natWords k + abtWords body + kidWords rest
end

@[expose] def arenaNodeWords : {n : Nat} → (Fin n → ABT) → Nat
  | 0, _ => 1
  | n+1, f => abtWords (f ⟨0, Nat.zero_lt_succ n⟩) +
      arenaNodeWords (fun i : Fin n => f ⟨i.val+1, Nat.succ_lt_succ i.isLt⟩)

@[expose] def convStepWords : ConvStep → Nat
  | .refl h | .symm h => 1 + natWords h
  | .trans l r => 1 + natWords l + natWords r
  | .congKids op js => 1 + opWords op + vectorWords natWords js
  | .betaCut _ p t b => 2 + natWords p + natWords t + natWords b
  | .deltaUnfold s => 3 + natWords s.id
  | .prim64Bin .. => 4

@[expose] def derivStepWords (s : DerivStep) : Nat :=
  natWords s.ruleIdx + vectorWords (fun b => natWords b.1 + groundWords b.2) s.bindings +
    vectorWords natWords s.premiseNodes

/-- Immutable task image, including both expected conversion endpoints,
every stored binding and premise index, and the complete CertCut. -/
@[expose] def AuroracMicroTask.residentWords (t : AuroracMicroTask) : Nat :=
  arenaNodeWords t.convArena.nodeAt + vectorWords convStepWords t.convDag +
  natWords t.convRoot + abtWords t.convLhs + abtWords t.convRhs +
  vectorWords derivStepWords t.derivDag + natWords t.derivRoot + groundWords t.expectedConcl +
  certCutWords t.certCut

/-- Each replay frame has a local reservation and a list of child calls.
Propagate reservations through the DAG with a vector of step handles and two rolling tables. Repeated calls
are charged separately. Missing or cyclic references at the root overflow.
No acyclic path can require more rounds than there are entries. -/
@[expose] def dagScratch {α : Type} (frame : α → Nat × List Nat) (steps : List α) (root : Nat) : Nat :=
  let next := fun (prev : Array Nat) (s : α) =>
    let f := frame s
    min 19201 (f.1 + sumWords (fun j => prev[j]?.getD 19201) f.2)
  let entries := steps.toArray
  let table := steps.foldl (fun prev _ => entries.map (next prev)) #[]
  max (3 * (steps.length + 1)) (table[root]?.getD 19201)

/-- Conversion frames borrow arena handles. Reserve both child spines,
the expanded substitution (one shifted copy per possible variable), and
the actual external body for each delta step. -/
@[expose] def convFrame (A : CamArena) (E : Aurora.Core.Judge.GlobalEnv) :
    ConvStep → Nat × List Nat
  | .refl _ => (4, [])
  | .symm i => (4, [i])
  | .trans i j => (6, [i,j])
  | .congKids op js =>
    let arity := match op with
      | .Coh n | .Con _ n | .Data _ n | .Codata _ n => n
      | .Obs _ n => 1 + n
      | _ => op.valence.length
    (6 + 2 * (opWords op + 3 * arity), js)
  | .betaCut _ p _ b =>
    let size := fun h => ((arenaGet? A h).map abtWords).getD 0
    (16 + 2 * (size p + 1) * (size b + 1), [])
  | .deltaUnfold s => (6 + opWords (.Const s) + ((E s.id).map (fun t => abtWords t.1)).getD 0, [])
  | .prim64Bin .. => (48, [])

mutual
  @[expose] def instWords (σ : List (Nat × GroundTerm)) : SchemaTerm → Nat
    | .mvar i => ((lookupBinding σ i).map groundWords).getD 0
    | .sym tag args => natWords tag + instArgsWords σ args
  @[expose] def instArgsWords (σ : List (Nat × GroundTerm)) : List SchemaTerm → Nat
    | [] => 1
    | t :: ts => instWords σ t + instArgsWords σ ts
end

@[expose] def derivFrame (rules : List RuleSchema) (s : DerivStep) : Nat × List Nat :=
  let inst := match nthStep? rules s.ruleIdx with
    | none => 0
    | some r => instArgsWords s.bindings r.premises + instWords s.bindings r.conclusion
  (6 + inst + s.premiseNodes.length, s.premiseNodes)

/-- The task and the scratch peak of the three sequential phases are
simultaneously resident. Rule and global tables are read through borrowed
handles, their instantiated terms and unfolded bodies are charged above. -/
@[expose] def AuroracMicroTask.requiredArenaWords (t : AuroracMicroTask)
    (E : Aurora.Core.Judge.GlobalEnv) (rules : List RuleSchema) : Nat :=
  t.residentWords + max (certScratchWords t.certCut)
    (max (dagScratch (convFrame t.convArena E) t.convDag t.convRoot)
         (dagScratch (derivFrame rules) t.derivDag t.derivRoot))

theorem arena_covers_cert (t : AuroracMicroTask) (E : Aurora.Core.Judge.GlobalEnv)
    (rules : List RuleSchema) :
    certCutWords t.certCut + certScratchWords t.certCut ≤ t.requiredArenaWords E rules :=
  Nat.add_le_add (Nat.le_add_left _ _) (Nat.le_max_left _ _)

/-- `SpaceBank`-watermarked zero-GC state of the `≤ 150 KiB` `aurorac-micro` kernel. -/
structure AuroracMicroState where
  execModel      : ExecModel
  fuelBudget     : Nat
  lobBudget      : Nat
  maxArenaWords  : Nat
  peakArenaWords : Nat
  status         : Nat
  deriving DecidableEq, Repr

/-- Execute `aurorac-micro` zero-GC checker enforcing the `≤ 150 KiB` `SpaceBank` watermark and
verifying `checkConvDag`, `checkDerivDag`, and `CertCut` dispatch (`R_lrat_rup`/`R_farkas`/`R_grobner`/`R_cc`). -/
@[expose] def runAuroracMicro (E : Aurora.Core.Judge.GlobalEnv) (U : UnfoldSet) (rules : List RuleSchema)
    (st : AuroracMicroState) (task : AuroracMicroTask) : Option AuroracMicroState :=
  if 19200 < task.residentWords then none else
  let usedWords := task.requiredArenaWords E rules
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

/-- **`aurorac-micro` Soundness & `≤ 150 KiB` Footprint Theorem (`auroracMicro_sound_and_within_150kb`):**
Whenever `runAuroracMicro` accepts `task` under semantically sound rules `SoundRules Sem rules st.execModel`:
1. Exit status is `0`;
2. Peak arena footprint is at most `150 KiB` (`stOut.peakArenaWords * 8 ≤ 153600`);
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
    task.requiredArenaWords E rules ≤ stOut.peakArenaWords ∧
    task.requiredArenaWords E rules ≤ 19200 ∧
    certCutWords task.certCut + certScratchWords task.certCut ≤ 19200 ∧
    ConvRel E U task.convLhs task.convRhs ∧
    Sem task.expectedConcl ∧
    CertCutMeaning task.certCut := by
  unfold runAuroracMicro at hRun
  split at hRun
  · cases hRun
  dsimp only at hRun
  cases hCap : decide (st.maxArenaWords * 8 ≤ AURORAC_MICRO_MAX_BYTES ∧
      Nat.max st.peakArenaWords (task.requiredArenaWords E rules) ≤ st.maxArenaWords) with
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
              have hBytes : Nat.max st.peakArenaWords (task.requiredArenaWords E rules) * 8 ≤ AURORAC_MICRO_MAX_BYTES := by
                have hMul : Nat.max st.peakArenaWords (task.requiredArenaWords E rules) * 8 ≤ st.maxArenaWords * 8 :=
                  Nat.mul_le_mul_right 8 hPeakLe
                exact Nat.le_trans hMul hMaxBytes
              have hUsed : task.requiredArenaWords E rules ≤
                  Nat.max st.peakArenaWords (task.requiredArenaWords E rules) := Nat.le_max_right ..
              have hWords : task.requiredArenaWords E rules ≤ 19200 := by
                exact Nat.le_trans (Nat.le_trans hUsed hPeakLe) (by
                  unfold AURORAC_MICRO_MAX_BYTES at hMaxBytes
                  omega)
              exact ⟨rfl, hBytes, hUsed, hWords, Nat.le_trans (arena_covers_cert task E rules) hWords,
                hConvRel, hSemConcl, hCertMean⟩

/-- The cap rules out a single oversized clause even if its RUP proof
is tiny. This bound is independent of any rule-soundness assumption. -/
theorem oversized_clause_rejected (E : Aurora.Core.Judge.GlobalEnv) (U : UnfoldSet)
    (rules : List RuleSchema) (st : AuroracMicroState) (task : AuroracMicroTask)
    (id : Nat) (cl : CnfClause) (cs : CnfFormula) (p : LratCert)
    (hc : task.certCut = .lrat ⟨id, cl :: cs⟩ p) (hsize : 19200 < cl.length) :
    runAuroracMicro E U rules st task = none := by
  have hcl := deepWords_ge_payload_elements id cl cs p
  rw [← hc] at hcl
  have hcover := arena_covers_cert task E rules
  have hfail : ¬ (st.maxArenaWords * 8 ≤ AURORAC_MICRO_MAX_BYTES ∧
      Nat.max st.peakArenaWords (task.requiredArenaWords E rules) ≤ st.maxArenaWords) := by
    rintro ⟨ha, hb⟩
    have hu : task.requiredArenaWords E rules ≤ st.maxArenaWords :=
      Nat.le_trans (Nat.le_max_right ..) hb
    unfold AURORAC_MICRO_MAX_BYTES at ha
    omega
  simp only [runAuroracMicro, hfail, decide_false, Bool.not_false, ↓reduceIte, ite_self]

end Aurora.Lithium
