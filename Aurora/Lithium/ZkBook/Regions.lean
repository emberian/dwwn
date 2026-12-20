module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Lithium.ZkBook.Constraints
public import Aurora.Lithium.ZkBook.Rooted

/-! # Generating the operands of the verifier regions

The serialized inputs are generated from the public goal and decoded proof.
The parser, variable-size replay, and structural predicates run in Lean.
Their outputs feed the circuit directly. No caller supplies replay results.
The circuit binds replay endpoints and checks integer obligations including
lengths, costs, and the selected theory's claim and conclusion. -/

public section

namespace Aurora.Lithium.ZkCircuit

open Aurora.Core Aurora.Core.ABT Aurora.Core.Judge Aurora.MicroKernel.AuroracMicro

@[expose] def headerRows (g : RootedGoal) (p : RootedZkAuroraBundle)
    (b : AurmBundle) : List Row :=
  [requireRow (decide (p.payload = g.payload)), requireRow (decide (b.envEntries = g.env)),
   requireRow (decide (b.maxTrust = g.trust)), eqRow b.targetConvLhsH g.lhs,
   eqRow b.targetConvRhsH g.rhs, ⟨g.convRoot, 1, b.convSteps.size⟩]

theorem header_iff (g : RootedGoal) (p : RootedZkAuroraBundle) (b : AurmBundle) :
    Valid (headerRows g p b) ↔ rootedHeader g p b = true := by
  simp only [headerRows, valid_cons, valid_nil, and_true, requireRow_valid, eqRow_valid,
    rootedHeader, decide_eq_true_eq]
  exact and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => eq_comm

@[expose] def camRows (g : RootedGoal) (b : AurmBundle) : List Row :=
  [eqRow g.arena.summaries.size b.camNodes.size, eqRow g.arena.digests.size b.camNodes.size,
    requireRow (decide (b.camNodes = g.arena.nodes)), requireRow g.arena.checkHomoiconicArenaValid]

theorem cam_iff (g : RootedGoal) (b : AurmBundle) :
    Valid (camRows g b) ↔ rootedCam g b = true := by
  simp only [camRows, valid_cons, valid_nil, and_true, requireRow_valid, eqRow_valid,
    rootedCam, Bool.and_eq_true, decide_eq_true_eq, HomoiconicArena.checkHomoiconicArenaValid_iff]
  refine ⟨fun h => h.2.2, fun h => ⟨?_, ?_, h⟩⟩
  · rw [h.1, h.2.sumSize]
  · rw [h.1, h.2.digSize]

@[expose] def substRows (b : AurmBundle) : List Row :=
  if !b.hasPoly then [requireRow (!b.hasPoly)] else
  let trusted := resolveWordAliases b.camNodes b.envEntries (b.envEntries.size + 1) #[]
  b.convSteps.toList.map fun step => requireRow (reflectionStepOk b trusted step)

theorem subst_iff (b : AurmBundle) : Valid (substRows b) ↔ b.reflectionContextOk = true := by
  unfold substRows AurmBundle.reflectionContextOk
  split
  · next h => simp [h]
  · simp only [Valid, List.all_eq_true, List.mem_map, forall_exists_index, and_imp]
    constructor
    · intro hs e he
      exact (requireRow_valid _).mp (hs _ e he rfl)
    · intro hs row e he hr
      subst row
      exact (requireRow_valid _).mpr (hs e he)

/-- A missing instruction or malformed lookup has a nonzero residual. -/
@[expose] def rejectRows : List Row := [eqRow 0 1]

@[simp] theorem reject_invalid : ¬ Valid rejectRows := by simp [rejectRows]

@[expose] def handleRows (expected : Nat) : Option Nat → List Row
  | none => rejectRows
  | some h => [eqRow h expected]

@[simp] theorem handleRows_iff (expected : Nat) (out : Option Nat) :
    Valid (handleRows expected out) ↔ out = some expected := by
  cases out <;> simp [handleRows]

@[expose] def premiseRows : Option (List Nat) → List Row
  | some [i, j] => [eqRow i 0, eqRow j 1]
  | _ => rejectRows

@[simp] theorem premiseRows_iff (out : Option (List Nat)) :
    Valid (premiseRows out) ↔ out = some [0, 1] := by
  unfold premiseRows
  split
  · simp
  · simp; grind

@[expose] def citationRows (b : AurmBundle) : List Row :=
  [leRow 3 b.derivSteps.size] ++
  handleRows 0 (b.derivSteps[0]?.map DerivTapeEntry.ruleIdx) ++
  handleRows 1 (b.derivSteps[1]?.map DerivTapeEntry.ruleIdx) ++
  premiseRows (b.derivSteps.back?.map fun e => e.premIndices.take 2) ++
  handleRows b.targetConclH (b.derivSteps.back?.map DerivTapeEntry.conclHandle)

theorem citationRows_iff (b : AurmBundle) : Valid (citationRows b) ↔ RootedCitations b := by
  simp [citationRows, RootedCitations]

open Aurora.Proof.PresSquares

/-- Emit the shared middle handle constraint without testing the equality
in the host. The normalization row similarly compares both 64-bit results.
For structural reduction rules the operand producer is the kernel step. -/
@[expose] def emitConvStep (A : CamArena) (E : Aurora.Core.Judge.GlobalEnv) (U : UnfoldSet)
    (bank : ConvHeaderBank A) (vs : Array (Nat × Nat)) (k : Nat × Nat → List Row) :
    ConvTapeStep → List Row
  | .trans i j =>
    match vs[i]?, vs[j]? with
    | some (l, m), some (n, r) => eqRow m n :: k (l,r)
    | _, _ => rejectRows
  | .normEval l r fuel =>
    match arenaGet? A l, arenaGet? A r with
    | some x, some y =>
      match evalPrim64 fuel x, evalPrim64 fuel y with
      | some a, some b => eqRow a.toNat b.toNat :: k (l,r)
      | _, _ => rejectRows
    | _, _ => rejectRows
  | step =>
    match checkConvTapeStep A E U vs step (some bank) with
    | none => rejectRows
    | some pair => k pair

theorem emitConvStep_iff (A : CamArena) (E : Aurora.Core.Judge.GlobalEnv) (U : UnfoldSet)
    (bank : ConvHeaderBank A) (vs : Array (Nat × Nat)) (k : Nat × Nat → List Row)
    (step : ConvTapeStep) :
    Valid (emitConvStep A E U bank vs k step) ↔
      match checkConvTapeStep A E U vs step (some bank) with
      | none => False
      | some p => Valid (k p) := by
  cases step <;> simp only [emitConvStep]
  case trans i j =>
    rw [checkConvTapeStep]
    cases vs[i]? <;> cases vs[j]? <;> simp
    split <;> simp_all
  case normEval l r fuel =>
    rw [checkConvTapeStep]
    cases arenaGet? A l <;> cases arenaGet? A r <;> simp
    rename_i a b
    cases evalPrim64 fuel a <;> cases evalPrim64 fuel b <;> simp [UInt64.toNat_inj]
    split <;> simp_all
  all_goals split <;> simp_all

@[expose] def emitConv (A : CamArena) (E : Aurora.Core.Judge.GlobalEnv) (U : UnfoldSet)
    (bank : ConvHeaderBank A) (tape : Array ConvTapeStep) (l r : Nat) :
    Nat → Array (Nat × Nat) → List Row
  | 0, vs => match vs.back? with
    | none => rejectRows
    | some (x,y) => [eqRow x l, eqRow y r]
  | n+1, vs =>
    match tape[tape.size - (n+1)]? with
    | none => rejectRows
    | some step => emitConvStep A E U bank vs
        (fun pair => emitConv A E U bank tape l r n (vs.push pair)) step

theorem emitConv_iff (A : CamArena) (E : Aurora.Core.Judge.GlobalEnv) (U : UnfoldSet)
    (bank : ConvHeaderBank A) (tape : Array ConvTapeStep) (l r n : Nat)
    (vs : Array (Nat × Nat)) :
    Valid (emitConv A E U bank tape l r n vs) ↔
      (runConvTapeCached A E U bank tape n vs).bind Array.back? = some (l,r) := by
  induction n generalizing vs with
  | zero =>
    simp only [emitConv, runConvTapeCached]
    cases h : vs.back? with
    | none => simp_all
    | some pair => cases pair; simp_all
  | succ n ih =>
    simp only [emitConv, runConvTapeCached]
    cases tape[tape.size - (n+1)]? with
    | none => simp
    | some step =>
      simp only [emitConvStep_iff]
      cases checkConvTapeStep A E U vs step (some bank) <;> simp [ih]

@[expose] def convRows (g : RootedGoal) (b : AurmBundle) : List Row :=
  match toCamArena? b.camNodes with
  | none => rejectRows
  | some a =>
    match mapOptionList (lowerStep b.camNodes a) b.convSteps.toList with
    | none => rejectRows
    | some ts =>
      emitConv a (b.envAt a) b.toUnfoldSet (convHeaders a) ts.toArray g.lhs g.rhs ts.toArray.size #[]

theorem conv_iff (g : RootedGoal) (b : AurmBundle) :
    Valid (convRows g b) ↔ rootedConv g b = true := by
  unfold convRows rootedConv checkAurmConvTape
  cases toCamArena? b.camNodes with
  | none => simp
  | some a =>
    simp only [Option.bind_some, beq_iff_eq, AurmBundle.replay]
    cases mapOptionList (lowerStep b.camNodes a) b.convSteps.toList with
    | none => simp
    | some ts =>
      simp only [bind, Option.bind, emitConv_iff, checkConvTape, runConvTapeLoop]
      cases runConvTapeCached a (b.envAt a) b.toUnfoldSet (convHeaders a) ts.toArray ts.toArray.size #[] <;> rfl

/-- Each application contributes a debit equation and independent trust,
premise and conclusion obligations. The next row consumes the remainder. -/
@[expose] def emitDeriv (G : GroundArena) (rules : List RuleSchema) (m : ExecModel)
    (tape : Array DerivTapeEntry) (target : Nat) : Nat → Nat → Array Nat → List Row
  | 0, _, vs => handleRows target vs.back?
  | n+1, fuel, vs =>
    match tape[tape.size - (n+1)]? with
    | none => rejectRows
    | some e =>
      match nthStep? rules e.ruleIdx with
      | none => rejectRows
      | some rule =>
        requireRow (rule.minTrust.le m) :: leRow rule.lobStepCost fuel ::
        requireRow (checkArenaDerivPrems G e.bindings vs rule.premises e.premIndices) ::
        requireRow (matchSchemaHandle G e.bindings rule.conclusion e.conclHandle) ::
        emitDeriv G rules m tape target n (fuel - rule.lobStepCost) (vs.push e.conclHandle)

theorem emitDeriv_iff (G : GroundArena) (rules : List RuleSchema) (m : ExecModel)
    (tape : Array DerivTapeEntry) (target n fuel : Nat) (vs : Array Nat) :
    Valid (emitDeriv G rules m tape target n fuel vs) ↔
      (runArenaDerivLoop G rules m tape n fuel vs).bind Array.back? = some target := by
  induction n generalizing fuel vs with
  | zero => exact handleRows_iff _ _
  | succ n ih =>
    simp only [emitDeriv, runArenaDerivLoop]
    cases tape[tape.size - (n+1)]? with
    | none => simp
    | some e =>
      simp only [checkArenaDerivStep]
      cases nthStep? rules e.ruleIdx with
      | none => simp
      | some rule =>
        simp only [valid_cons, requireRow_valid, leRow_valid, ih, Bool.and_eq_true, decide_eq_true_eq]
        split <;> (try split) <;> (try simp) <;> grind

@[expose] def derivRows (g : RootedGoal) (b : AurmBundle) : List Row :=
  [requireRow (ruleTableEq b.rules g.registry), requireRow (groundArenaWellFormed b.groundArena)] ++
  citationRows b ++
  emitDeriv b.groundArena g.registry g.trust b.derivSteps b.targetConclH
    b.derivSteps.size b.lobBudget #[] ++
  [requireRow (decide (groundArenaDecode b.groundArena b.targetConclH = some g.conclusion))]

theorem deriv_iff (g : RootedGoal) (b : AurmBundle) :
    Valid (derivRows g b) ↔ rootedDeriv g b = true := by
  simp only [derivRows, valid_append, valid_cons, requireRow_valid, valid_nil, and_true,
    citationRows_iff, emitDeriv_iff, rootedDeriv, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq, checkArenaDerivTape]
  cases groundArenaWellFormed b.groundArena <;>
    cases runArenaDerivLoop b.groundArena g.registry g.trust b.derivSteps b.derivSteps.size
      b.lobBudget #[] <;> simp [and_assoc]

@[expose] def lratRows (budget : Nat) (c : LratClaim) (p : LratCert) : List Row :=
  [eqRow p.claimId c.claimId, requireRow ((lratWork c p).fits budget),
    requireRow (match runLratSteps c.cnf p.steps with
      | none => false
      | some db => db.contains ([] : CnfClause))]

theorem lrat_iff (m : ExecModel) (budget : Nat) (c : LratClaim) (p : LratCert) :
    Valid (lratRows budget c p) ↔ isJudgeOk (checkLrat m budget c p) = true := by
  unfold lratRows checkLrat
  cases runLratSteps c.cnf p.steps <;> simp [bne_iff_ne] <;>
    (repeat' split) <;> simp_all [isJudgeOk]

@[expose] def farkasRows (budget : Nat) (c : FarkasClaim) (p : FarkasCert) : List Row :=
  [eqRow p.claimId c.claimId, eqRow p.multipliers.length c.ineqs.length,
   leRow (farkasWork c.ineqs p.multipliers) budget,
   requireRow ((combineCoeffs p.multipliers c.ineqs).all (fun a => decide (a = 0))),
   leRow 1 (combineRhs p.multipliers c.ineqs).toNat]

theorem farkas_iff (m : ExecModel) (budget : Nat) (c : FarkasClaim) (p : FarkasCert) :
    Valid (farkasRows budget c p) ↔ isJudgeOk (checkFarkas m budget c p) = true := by
  have pos : 1 ≤ (combineRhs p.multipliers c.ineqs).toNat ↔
      combineRhs p.multipliers c.ineqs > 0 := by omega
  simp only [farkasRows, valid_cons, valid_nil, and_true, eqRow_valid, leRow_valid,
    requireRow_valid, pos, checkFarkas, bne_iff_ne]
  (repeat' split) <;> simp_all [isJudgeOk, not_and] <;> grind

@[expose] def grobnerRows (budget : Nat) (c : GrobnerClaim) (p : GrobnerCert) : List Row :=
  [eqRow p.claimId c.claimId, eqRow p.cofactors.length c.gens.length,
   leRow (grobnerCheckWork c p) budget,
   eqRow (polyNorm (polySub c.target (polyLinComb p.cofactors c.gens))).length 0]

theorem grobner_iff (m : ExecModel) (budget : Nat) (c : GrobnerClaim) (p : GrobnerCert) :
    Valid (grobnerRows budget c p) ↔ isJudgeOk (checkGrobner m budget c p) = true := by
  simp only [grobnerRows, valid_cons, valid_nil, and_true, eqRow_valid, leRow_valid,
    checkGrobner, bne_iff_ne, List.length_eq_zero_iff,
    List.isEmpty_iff]
  (repeat' split) <;> simp_all [isJudgeOk, not_and] <;> grind

@[expose] def ccRows (budget : Nat) (c : CcClaim) (p : CcCert) : List Row :=
  eqRow p.claimId c.claimId ::
    match checkCcDag c.hyps p.dag budget p.rootIdx with
    | none => [eqRow 0 1]
    | some (l, r) => [requireRow (groundTermEq l c.lhs), requireRow (groundTermEq r c.rhs)]

theorem cc_iff (m : ExecModel) (budget : Nat) (c : CcClaim) (p : CcCert) :
    Valid (ccRows budget c p) ↔ isJudgeOk (checkCc m budget c p) = true := by
  unfold ccRows checkCc
  cases checkCcDag c.hyps p.dag budget p.rootIdx <;> simp [bne_iff_ne] <;>
    (repeat' split) <;> simp_all [isJudgeOk, not_and]

@[expose] def spaceRows (p : RootedZkAuroraBundle) (b : AurmBundle) : List Row :=
  [leRow (rootedBytes p b) b.maxArenaBytes, leRow b.maxArenaBytes AURORAC_MICRO_MAX_BYTES]

@[expose] def lobRows (g : RootedGoal) (b : AurmBundle) : List Row :=
  [eqRow (rootedSpend b) b.lobBudget, leRow b.lobBudget g.lobCap]

theorem space_iff (p : RootedZkAuroraBundle) (b : AurmBundle) :
    Valid (spaceRows p b) ↔ rootedSpace p b = true := by simp [spaceRows, rootedSpace]

theorem lob_iff (g : RootedGoal) (b : AurmBundle) :
    Valid (lobRows g b) ↔ rootedLob g b = true := by simp [lobRows, rootedLob]

end Aurora.Lithium.ZkCircuit
end
