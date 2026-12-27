module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.JudgeSpec.Accounting

/-! # Execution authority for a succession of cap judges

A successor checks a proposed write against the old and new caps and
runs its registered judge on the very claim that describes the write.
Replay costs are measured in steps. Trust labels record which executors'
positive answers must be reliable.
-/

public section

namespace Aurora.Core.Judge

/-- An execution receives the verifier, its budget and the submitted input.
It can report a different verdict from the verifier it was asked to run. -/
structure Runner (Input : Type) where
  runs : ExecModel → Nat → (Input → Bool) → Input → Bool

variable {Input : Type}

@[expose] def Runner.Holds (X : Runner Input) (m : ExecModel) : Prop :=
  ∀ b verify input, X.runs m b verify input = true → verify input = true

@[expose] def LobCost (X : Runner Input) (labels : List ExecModel) : Prop :=
  ∀ m ∈ labels, X.Holds m

@[expose] def Runner.faithful : Runner Input := ⟨fun _ _ verify input => verify input⟩

theorem lobCost_union (X : Runner Input) (a b : List ExecModel) :
    LobCost X (a ++ b) ↔ LobCost X a ∧ LobCost X b := by
  simp only [LobCost, List.mem_append]
  exact ⟨fun h => ⟨fun m hm => h m (.inl hm), fun m hm => h m (.inr hm)⟩,
    fun h m hm => hm.elim (h.1 m) (h.2 m)⟩

/-- `decodeWrite` reads the previous and proposed cell values from a claim.
The host registers a cost function for the certificate language. -/
structure CapJudgeGate (Claim Cert Err : Type) where
  cap : Nat
  judge : JudgeSpec Claim Cert Err
  executor : ExecModel
  basis : List ExecModel
  decodeWrite : Claim → Option (Nat × Nat)
  charge? : Cert → Option Nat

namespace CapJudgeGate

variable {Claim Cert Err : Type}

/-- A succession declares the executor and exactly the newly relied-on labels. -/
@[expose] def succeeds (g next : CapJudgeGate Claim Cert Err)
    (labels : List ExecModel) : Bool :=
  decide (next.executor ∈ next.basis) &&
  next.basis.all (fun m => decide (m ∈ g.basis ∨ m ∈ labels)) &&
  labels.all (fun m => decide (m ∈ next.basis ∧ m ∉ g.basis))

/-- No rollback, cap increase, retargeting or unchecked certificate.
The registered charge and the judge's own limits must both fit. -/
@[expose] def admitsWrite (g next : CapJudgeGate Claim Cert Err)
    (state value b : Nat) (claim : Claim) (cert : Cert) : Bool :=
  decide (state ≤ value ∧ value ≤ next.cap ∧ next.cap ≤ g.cap) &&
  decide (next.decodeWrite claim = some (state, value)) &&
  (match next.charge? cert with
   | some cost => decide (cost ≤ b)
   | none => false) &&
  (match next.judge.check next.executor b claim cert with
   | .ok => true
   | .refused _ => false)

@[expose] def runWrite (g next : CapJudgeGate Claim Cert Err) (X : Runner Cert)
    (state value b : Nat) (claim : Claim) (cert : Cert) : Bool :=
  X.runs next.executor b (g.admitsWrite next state value b claim) cert

/-- A reliable execution gives an actual acceptance at the submitted budget,
the meaning of that claim, and both floors for the precise write it names. -/
theorem succession_sound {X : Runner Cert} {g next : CapJudgeGate Claim Cert Err}
    {labels : List ExecModel} {state value b : Nat} {claim : Claim} {cert : Cert}
    (initial : LobCost X g.basis) (paid : LobCost X labels)
    (ok : g.succeeds next labels = true)
    (ran : g.runWrite next X state value b claim cert = true) :
    LobCost X next.basis ∧ state ≤ value ∧ state ≤ next.cap ∧ value ≤ next.cap ∧
    next.cap ≤ g.cap ∧ value ≤ g.cap ∧ next.decodeWrite claim = some (state, value) ∧
    (∃ cost, next.charge? cert = some cost ∧ cost ≤ b) ∧
    next.judge.check next.executor b claim cert = .ok ∧ next.judge.Meaning claim := by
  simp only [succeeds, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ok
  obtain ⟨⟨executor, covered⟩, _⟩ := ok
  have inherited : LobCost X next.basis := fun m hm =>
    (covered m hm).elim (initial m) (paid m)
  have pass := inherited next.executor executor b (g.admitsWrite next state value b claim) cert ran
  simp only [admitsWrite, Bool.and_eq_true, decide_eq_true_eq] at pass
  obtain ⟨⟨⟨⟨mono, bound, cap⟩, target⟩, charge⟩, verdict⟩ := pass
  refine ⟨inherited, mono, Nat.le_trans mono bound, bound, cap, Nat.le_trans bound cap,
    target, ?_, ?_⟩
  · split at charge
    · rename_i cost hc
      exact ⟨cost, hc, of_decide_eq_true charge⟩
    · cases charge
  · split at verdict
    · rename_i accepted
      exact ⟨accepted, next.judge.sound _ _ _ _ accepted⟩
    · cases verdict

/-- Count one step per instruction and the exact sum of the registered
`lobStepCost` weights. A malformed scan or an underfunded tape has no price. -/
@[expose] def arenaCharge? (rules : List RuleSchema) (c : ArenaDerivCert) : Option Nat := do
  let costs ← ReplayCosts.scan rules c.tape.toList .start
  guard (costs.tapeWork ≤ c.lobBudget)
  return c.tape.size + costs.tapeWork

theorem arenaCharge_spec {rules : List RuleSchema} {c : ArenaDerivCert} {cost : Nat}
    (ok : arenaCharge? rules c = some cost) :
    ∃ s, ReplayCosts.scan rules c.tape.toList .start = some s ∧
      s.tapeWork ≤ c.lobBudget ∧ cost = c.tape.size + s.tapeWork := by
  simp only [arenaCharge?, bind, Option.bind_eq_some_iff, guard, pure, Option.some.injEq] at ok
  obtain ⟨s, scan, _, bound, eq⟩ := ok
  split at bound
  · exact ⟨s, scan, by assumption, eq.symm⟩
  · cases bound

/-- The cell contains an arena handle. Replacing it requires a conversion
from the proposed handle back to the installed handle. -/
@[expose] def genesis : CapJudgeGate GroundTerm ArenaDerivCert DerivJudgeErr where
  cap := 6
  judge := diamondConvJudgeSpec
  executor := .kernelOnly
  basis := [.kernelOnly]
  decodeWrite
    | .sym tag [.sym new [], .sym old []] => if tag == convEqTag then some (old, new) else none
    | _ => none
  charge? := arenaCharge? diamondRules

@[expose] def compiled : CapJudgeGate GroundTerm ArenaDerivCert DerivJudgeErr :=
  { genesis with cap := 5, executor := .compiledExtractor, basis := [.kernelOnly, .compiledExtractor] }

/-- `genesis.decodeWrite` accepts strictly `convEqTag`-tagged pairs of atom handles. -/
theorem genesis_decodeWrite_iff (claim : GroundTerm) (old new : Nat) :
    genesis.decodeWrite claim = some (old, new) ↔ claim = convEq new old := by
  cases claim with
  | sym tag args =>
    cases args with
    | nil => simp [genesis, convEq]
    | cons a rest =>
      cases a with
      | sym n na =>
        cases na with
        | cons _ _ => simp [genesis, convEq]
        | nil =>
          cases rest with
          | nil => simp [genesis, convEq]
          | cons b rest' =>
            cases b with
            | sym o oa =>
              cases oa with
              | cons _ _ => simp [genesis, convEq]
              | nil =>
                cases rest' with
                | cons _ _ => simp [genesis, convEq]
                | nil =>
                  simp only [genesis, convEq, beq_iff_eq]
                  by_cases h : tag = convEqTag
                  · subst h
                    simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq,
                      GroundTerm.sym.injEq, List.cons.injEq, and_true, true_and]
                    exact ⟨fun ⟨ho, hn⟩ => ⟨hn, ho⟩, fun ⟨hn, ho⟩ => ⟨ho, hn⟩⟩
                  · simp [h]

theorem genesis_decodeWrite_wrong_tag (tag old new : Nat) (ne : tag ≠ convEqTag) :
    genesis.decodeWrite (.sym tag [.sym new [], .sym old []]) = none := by
  simp only [genesis, beq_iff_eq, ne, ↓reduceIte]

theorem genesis_admitsWrite_wrong_tag (tag state value b : Nat) (c : ArenaDerivCert)
    (ne : tag ≠ convEqTag) :
    genesis.admitsWrite compiled state value b (.sym tag [.sym value [], .sym state []]) c = false := by
  unfold admitsWrite
  have hdec : compiled.decodeWrite (.sym tag [.sym value [], .sym state []]) = none :=
    genesis_decodeWrite_wrong_tag tag state value ne
  rw [hdec]
  simp

/-- Every accepted replacement fits its row and Löb budgets. -/
theorem compiled_write_sound {X : Runner ArenaDerivCert} {state value b : Nat}
    {claim : GroundTerm} {c : ArenaDerivCert}
    (initial : LobCost X genesis.basis) (paid : LobCost X [.compiledExtractor])
    (ran : genesis.runWrite compiled X state value b claim c = true) :
    state ≤ value ∧ value ≤ genesis.cap ∧ compiled.judge.Meaning claim ∧
    ∃ s, ReplayCosts.scan diamondRules c.tape.toList .start = some s ∧
      s.tapeWork ≤ c.lobBudget ∧ c.tape.size + s.tapeWork ≤ b := by
  obtain ⟨_, mono, _, _, _, cap, _, ⟨cost, charged, bound⟩, _, meaning⟩ :=
    succession_sound (g := genesis) (next := compiled) initial paid rfl ran
  obtain ⟨s, scan, lob, eq⟩ := arenaCharge_spec (rules := diamondRules) (c := c) charged
  exact ⟨mono, cap, meaning, s, scan, lob, eq ▸ bound⟩

theorem compiled_write_witness :
    LobCost (Runner.faithful : Runner ArenaDerivCert) genesis.basis ∧
    LobCost (Runner.faithful : Runner ArenaDerivCert) [.compiledExtractor] ∧
    genesis.succeeds compiled [.compiledExtractor] = true ∧
    genesis.runWrite compiled .faithful 2 4 3 (convEq 4 2) diamondReverseCert = true ∧
    compiled.charge? diamondReverseCert = some 3 ∧ compiled.judge.Meaning (convEq 4 2) := by
  have initial : LobCost (Runner.faithful : Runner ArenaDerivCert) genesis.basis :=
    fun _ _ _ _ _ h => h
  have paid : LobCost (Runner.faithful : Runner ArenaDerivCert) [.compiledExtractor] :=
    fun _ _ _ _ _ h => h
  have charge : compiled.charge? diamondReverseCert = some 3 := by
    change arenaCharge? diamondRules _ = _
    rw [diamondRules_eq]; rfl
  have ran : genesis.runWrite compiled .faithful 2 4 3 (convEq 4 2) diamondReverseCert = true := by
    change genesis.admitsWrite compiled 2 4 3 (convEq 4 2) diamondReverseCert = true
    unfold admitsWrite
    rw [charge]
    have ok := diamondConvJudgeSpec.mono_trust .leanKernel .compiledExtractor 3 _ _
      (by decide) diamondConvJudgeSpec_witness.1
    change compiled.judge.check compiled.executor _ _ _ = _ at ok
    rw [ok]; rfl
  exact ⟨initial, paid, rfl, ran, charge, (compiled_write_sound initial paid ran).2.2.1⟩

@[expose] def lyingCompiledRunner : Runner ArenaDerivCert :=
  ⟨fun m _ verify input => match m with
    | .compiledExtractor => true
    | _ => verify input⟩

/-- Naming a dishonest executor does not establish its reliability.
The compiled executor reports success above the inherited cap at every budget. -/
theorem lying_runner_escalates_genesis_cap_without_lobCost :
    LobCost lyingCompiledRunner genesis.basis ∧
    genesis.succeeds compiled [.compiledExtractor] = true ∧
    (∀ b, genesis.admitsWrite compiled 2 200 b (convEq 200 2) diamondReverseCert = false ∧
      genesis.runWrite compiled lyingCompiledRunner 2 200 b (convEq 200 2) diamondReverseCert = true) ∧
    genesis.cap < 200 ∧ ¬ LobCost lyingCompiledRunner [.compiledExtractor] := by
  refine ⟨?_, rfl, fun _ => ⟨rfl, rfl⟩, by decide, ?_⟩
  · intro m hm
    change m ∈ [ExecModel.kernelOnly] at hm
    rw [List.mem_singleton] at hm
    subst m
    exact fun _ _ _ h => h
  · intro paid
    have bad := paid .compiledExtractor List.mem_cons_self 3
      (genesis.admitsWrite compiled 2 200 3 (convEq 200 2)) diamondReverseCert rfl
    exact Bool.false_ne_true bad

@[expose] def successionChecks : Bool :=
  let run := fun n => genesis.admitsWrite compiled 2 4 n (convEq 4 2)
  genesis.succeeds compiled [.compiledExtractor] &&
  !(genesis.succeeds compiled []) && !(genesis.succeeds compiled [.kernelOnly, .compiledExtractor]) &&
  run 3 diamondReverseCert && !run 2 diamondReverseCert &&
  !run 3 {diamondReverseCert with lobBudget := 0} &&
  !run 3 {diamondReverseCert with tape := diamondReverseCert.tape.pop} &&
  !(genesis.admitsWrite compiled 2 3 3 (convEq 4 2) diamondReverseCert) &&
  !(genesis.admitsWrite compiled 4 2 3 (convEq 2 4) diamondReverseCert) &&
  (genesis.decodeWrite (.sym (convEqTag + 1) [.sym 4 [], .sym 2 []])).isNone &&
  !(genesis.admitsWrite compiled 2 4 3 (.sym (convEqTag + 1) [.sym 4 [], .sym 2 []]) diamondReverseCert) &&
  !(genesis.admitsWrite {compiled with cap := 7} 2 4 3 (convEq 4 2) diamondReverseCert) &&
  !(genesis.admitsWrite {compiled with cap := 3} 2 4 3 (convEq 4 2) diamondReverseCert) &&
  genesis.runWrite compiled lyingCompiledRunner 2 200 3 (convEq 200 2) diamondReverseCert &&
  !(genesis.admitsWrite compiled 2 200 3 (convEq 200 2) diamondReverseCert)

end CapJudgeGate
end Aurora.Core.Judge
end
