module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.JudgeSpec.Contract

public section

namespace Aurora.Core.Judge

open Aurora.Core
open Aurora.Core.ABT
open Aurora.Proof.PresSquares

/-! ## 3. Finite First-Order Schematic `RuleSchema`, Semantic `SoundRules`, & `LobCost` Sharpness -/

/-- First-order schematic formula/judgment pattern with explicit metavariables `.mvar v`
(`0` host `Prop` closures, compilable directly to `L` / `ZkAurora`). -/
inductive SchemaTerm : Type where
  | mvar (v : Nat) : SchemaTerm
  | sym  (tag : Nat) (args : List SchemaTerm) : SchemaTerm
  deriving Inhabited

/-- Ground judgment term (`0` metavariables). -/
inductive GroundTerm : Type where
  | sym (tag : Nat) (args : List GroundTerm) : GroundTerm
  deriving Inhabited

mutual
  /-- Total structurally recursive `Std.Format` renderer for `SchemaTerm` (`structural recursion`). -/
  @[expose] def schemaTermToFormat : SchemaTerm → Std.Format
    | .mvar v => Std.Format.text s!"?{v}"
    | .sym tag args =>
      Std.Format.text s!"sym({tag}, [" ++ schemaTermListToFormat args ++ Std.Format.text "])"

  @[expose] def schemaTermListToFormat : List SchemaTerm → Std.Format
    | [] => Std.Format.nil
    | [s] => schemaTermToFormat s
    | s :: ss => schemaTermToFormat s ++ Std.Format.text ", " ++ schemaTermListToFormat ss
end

instance : Repr SchemaTerm where
  reprPrec s _ := schemaTermToFormat s

mutual
  /-- Total structurally recursive `Std.Format` renderer for `GroundTerm` (`structural recursion`). -/
  @[expose] def groundTermToFormat : GroundTerm → Std.Format
    | .sym tag args =>
      Std.Format.text s!"gsym({tag}, [" ++ groundTermListToFormat args ++ Std.Format.text "])"

  @[expose] def groundTermListToFormat : List GroundTerm → Std.Format
    | [] => Std.Format.nil
    | [g] => groundTermToFormat g
    | g :: gs => groundTermToFormat g ++ Std.Format.text ", " ++ groundTermListToFormat gs
end

instance : Repr GroundTerm where
  reprPrec g _ := groundTermToFormat g

mutual
  @[expose] def groundTermEq : GroundTerm → GroundTerm → Bool
    | .sym t₁ as₁, .sym t₂ as₂ => (t₁ == t₂) && groundTermListEq as₁ as₂

  @[expose] def groundTermListEq : List GroundTerm → List GroundTerm → Bool
    | [], [] => true
    | a :: as, b :: bs => groundTermEq a b && groundTermListEq as bs
    | _, _ => false
end

mutual
  theorem groundTermEq_refl : (g : GroundTerm) → groundTermEq g g = true
    | .sym t as => by
      simp [groundTermEq, groundTermListEq_refl as]

  theorem groundTermListEq_refl : (gs : List GroundTerm) → groundTermListEq gs gs = true
    | [] => rfl
    | g :: gs => by
      simp [groundTermListEq, groundTermEq_refl g, groundTermListEq_refl gs]
end

mutual
  theorem eq_of_groundTermEq : {a b : GroundTerm} → groundTermEq a b = true → a = b
    | .sym t₁ as₁, .sym t₂ as₂, h => by
      simp only [groundTermEq, Bool.and_eq_true] at h
      rw [Nat.eq_of_beq_eq_true h.1, eq_of_groundTermListEq h.2]

  theorem eq_of_groundTermListEq :
      {as bs : List GroundTerm} → groundTermListEq as bs = true → as = bs
    | [], [], _ => rfl
    | _ :: _, [], h => by cases h
    | [], _ :: _, h => by cases h
    | a :: as, b :: bs, h => by
      simp only [groundTermListEq, Bool.and_eq_true] at h
      rw [eq_of_groundTermEq h.1, eq_of_groundTermListEq h.2]
end

instance : BEq GroundTerm := ⟨groundTermEq⟩

instance : DecidableEq GroundTerm := fun a b =>
  if h : groundTermEq a b = true then
    isTrue (eq_of_groundTermEq h)
  else
    isFalse (fun hab => h (hab ▸ groundTermEq_refl a))

@[expose] def lookupBinding : List (Nat × GroundTerm) → Nat → Option GroundTerm
  | [], _ => none
  | (k, v) :: rest, q => if k == q then some v else lookupBinding rest q

mutual
  /-- Instantiate all schematic metavariables in a `SchemaTerm` from an explicit finite table `σ`. -/
  @[expose] def instSchema (σ : List (Nat × GroundTerm)) : SchemaTerm → Option GroundTerm
    | .mvar v => lookupBinding σ v
    | .sym tag args =>
      match instSchemaList σ args with
      | some gArgs => some (.sym tag gArgs)
      | none => none

  @[expose] def instSchemaList (σ : List (Nat × GroundTerm)) : List SchemaTerm → Option (List GroundTerm)
    | [] => some []
    | s :: ss =>
      match instSchema σ s, instSchemaList σ ss with
      | some g, some gs => some (g :: gs)
      | _, _ => none
end

/-- Finite schematic inference rule entry:
- `minTrust`: minimum trust tier permitted to discharge this rule;
- `lobStepCost`: reflective Löb step cost (`≥ 1` for reflective `□P → P` rules, `0` for object rules);
- `premises` / `conclusion`: schematic `SchemaTerm` patterns. -/
structure RuleSchema where
  ruleId      : Nat
  minTrust    : ExecModel
  lobStepCost : Nat
  premises    : List SchemaTerm
  conclusion  : SchemaTerm
  deriving Repr

/-- One step in a finite replayable derivation DAG (`DerivDag`). -/
structure DerivStep where
  ruleIdx      : Nat
  bindings     : List (Nat × GroundTerm)
  premiseNodes : List Nat
  deriving Repr

/-- Semantic soundness hypothesis for a schematic rule set `rules` up to trust ceiling `maxTrust`:
every rule admitted within `maxTrust` preserves ground semantic truth `Sem : GroundTerm → Prop`
under every well-scoped metavariable instantiation `σ`. -/
@[expose] def SoundRules (Sem : GroundTerm → Prop)
    (rules : List RuleSchema) (maxTrust : ExecModel) : Prop :=
  ∀ (ruleIdx : Nat) (rule : RuleSchema) (σ : List (Nat × GroundTerm))
    (premTerms : List GroundTerm) (concl : GroundTerm),
    nthStep? rules ruleIdx = some rule →
    rule.minTrust.le maxTrust = true →
    instSchemaList σ rule.premises = some premTerms →
    instSchema σ rule.conclusion = some concl →
    (∀ g, g ∈ premTerms → Sem g) →
    Sem concl

/-- Structurally recursive premise-node checker for `checkDerivDag`. -/
@[expose] def checkDerivPremises (checkOne : Nat → Option GroundTerm) :
    List Nat → Option (List GroundTerm)
  | [] => some []
  | nIdx :: rest =>
    match checkOne nIdx, checkDerivPremises checkOne rest with
    | some g, some gs => some (g :: gs)
    | _, _ => none

/-- Pure finite first-order DAG derivation checker (structurally recursive on `fuel : Nat`,
`0` host closures). -/
@[expose] def checkDerivDag (rules : List RuleSchema) (maxTrust : ExecModel)
    (dag : List DerivStep) : Nat → Nat → Nat → Option GroundTerm
  | 0, _, _ => none
  | fuel + 1, lobBudget, nodeIdx =>
    match nthStep? dag nodeIdx with
    | none => none
    | some st =>
      match nthStep? rules st.ruleIdx with
      | none => none
      | some rule =>
        if rule.minTrust.le maxTrust && decide (rule.lobStepCost ≤ lobBudget) then
          let lobRem := lobBudget - rule.lobStepCost
          match instSchemaList st.bindings rule.premises,
                instSchema st.bindings rule.conclusion,
                checkDerivPremises (checkDerivDag rules maxTrust dag fuel lobRem) st.premiseNodes with
          | some expectedPrems, some concl, some actualPrems =>
            if groundTermListEq actualPrems expectedPrems then
              some concl
            else
              none
          | _, _, _ => none
        else
          none

/-! ## Shared derivations

A node can be reached with different amounts of fuel and Löb budget. Each
completed entry records its exact requirements. Both are maxima over the
premises, with one level and the local rule cost added at the parent. -/

namespace DerivMemo

private structure Entry (α : Type) where
  value : α
  height : Nat
  horizon : Nat

private abbrev Cache := Array (Option (Entry GroundTerm))
private abbrev ReadNode := Nat → Cache → Option (Cache × Entry GroundTerm)

private def premises (read : ReadNode) :
    List Nat → Cache → Option (Cache × Entry (List GroundTerm))
  | [], c => some (c, ⟨[], 0, 0⟩)
  | i :: is, c =>
    match read i c with
    | none => none
    | some (c₁, x) =>
      match premises read is c₁ with
      | none => none
      | some (c₂, xs) => some (c₂, ⟨x.value :: xs.value,
          max x.height xs.height, max x.horizon xs.horizon⟩)

/-- Only inspect rows reachable from the root. In particular a forward
reference is allowed, and a cycle exhausts fuel before any of its rows
can be cached. Failure abandons the entire read at the first bad premise. -/
private def visit (rules : Array RuleSchema) (m : ExecModel) (dag : Array DerivStep) :
    Nat → Nat → ReadNode
  | 0, _, _, _ => none
  | f + 1, b, i, c =>
    match c[i]?.join with
    | some x => if x.height ≤ f + 1 ∧ x.horizon ≤ b then some (c, x) else none
    | none =>
      match dag[i]? with
      | none => none
      | some st =>
        match rules[st.ruleIdx]? with
        | none => none
        | some rule =>
          if rule.minTrust.le m && decide (rule.lobStepCost ≤ b) then
            match instSchemaList st.bindings rule.premises, instSchema st.bindings rule.conclusion with
            | some expected, some concl =>
              match premises (visit rules m dag f (b - rule.lobStepCost)) st.premiseNodes c with
              | none => none
              | some (c', p) =>
                if groundTermListEq p.value expected then
                  let x : Entry GroundTerm := ⟨concl, p.height + 1, rule.lobStepCost + p.horizon⟩
                  some (c'.setIfInBounds i (some x), x)
                else none
            | _, _ => none
          else none

/-- A completed row describes the list specification at *every* budget. -/
private def Exact (spec : Nat → Nat → Nat → Option GroundTerm) (i : Nat)
    (x : Entry GroundTerm) : Prop :=
  ∀ f b, spec f b i = if x.height ≤ f ∧ x.horizon ≤ b then some x.value else none

/-- A failed read is conclusive at the requested budgets. A successful
read also supplies a reusable answer for arbitrary future requests. -/
private def Correct {α : Type} (spec : Nat → Nat → Nat → Option GroundTerm)
    (query : Nat → Nat → Option α) (f b : Nat) : Option (Cache × Entry α) → Prop
  | none => query f b = none
  | some (c, x) => DagMemo.Valid (Exact spec) c ∧
      (∀ d l, query d l = if x.height ≤ d ∧ x.horizon ≤ l then some x.value else none) ∧
      x.height ≤ f ∧ x.horizon ≤ b

private theorem premises_correct (spec : Nat → Nat → Nat → Option GroundTerm)
    (f b : Nat) (read : ReadNode)
    (child : ∀ i c, DagMemo.Valid (Exact spec) c →
      Correct spec (fun d l => spec d l i) f b (read i c))
    (nodes : List Nat) (c : Cache) (ok : DagMemo.Valid (Exact spec) c) :
    Correct spec (fun d l => checkDerivPremises (spec d l) nodes) f b
      (premises read nodes c) := by
  induction nodes generalizing c with
  | nil =>
    refine ⟨ok, ?_, Nat.zero_le _, Nat.zero_le _⟩
    intro d l
    simp [checkDerivPremises]
  | cons i is ih =>
    have head := child i c ok
    rw [premises]
    cases hx : read i c with
    | none =>
      rw [hx] at head
      change spec f b i = none at head
      change checkDerivPremises (spec f b) (i :: is) = none
      simp only [checkDerivPremises, head]
    | some pair =>
      obtain ⟨c₁, x⟩ := pair
      rw [hx] at head
      obtain ⟨ok₁, ex, hf, hb⟩ := head
      have tail := ih c₁ ok₁
      dsimp only
      cases hxs : premises read is c₁ with
      | none =>
        rw [hxs] at tail
        change checkDerivPremises (spec f b) is = none at tail
        change checkDerivPremises (spec f b) (i :: is) = none
        simp only [checkDerivPremises, ex f b, ite_eq_left (And.intro hf hb), tail]
      | some pair =>
        obtain ⟨c₂, xs⟩ := pair
        rw [hxs] at tail
        obtain ⟨ok₂, exs, hfs, hbs⟩ := tail
        refine ⟨ok₂, ?_, Nat.max_le.mpr ⟨hf, hfs⟩, Nat.max_le.mpr ⟨hb, hbs⟩⟩
        intro d l
        have bounds : (max x.height xs.height ≤ d ∧ max x.horizon xs.horizon ≤ l) ↔
            (x.height ≤ d ∧ x.horizon ≤ l) ∧ (xs.height ≤ d ∧ xs.horizon ≤ l) := by omega
        by_cases a : x.height ≤ d ∧ x.horizon ≤ l <;>
          by_cases t : xs.height ≤ d ∧ xs.horizon ≤ l <;>
          simp only [checkDerivPremises, ex d l, exs d l, bounds, a, t, true_and, false_and, ↓reduceIte]

variable (rules : List RuleSchema) (m : ExecModel) (dag : List DerivStep)

private theorem row_exact {i : Nat} {st : DerivStep} {rule : RuleSchema}
    {expected : List GroundTerm} {concl : GroundTerm} (p : Entry (List GroundTerm))
    (step : nthStep? dag i = some st) (ruleAt : nthStep? rules st.ruleIdx = some rule)
    (trust : rule.minTrust.le m = true)
    (pre : instSchemaList st.bindings rule.premises = some expected)
    (post : instSchema st.bindings rule.conclusion = some concl)
    (ps : ∀ d l, checkDerivPremises (checkDerivDag rules m dag d l) st.premiseNodes =
      if p.height ≤ d ∧ p.horizon ≤ l then some p.value else none)
    (agree : groundTermListEq p.value expected = true) :
    Exact (checkDerivDag rules m dag) i ⟨concl, p.height + 1, rule.lobStepCost + p.horizon⟩ := by
  intro d l
  cases d with
  | zero => simp [checkDerivDag]
  | succ d =>
    by_cases pay : rule.lobStepCost ≤ l
    · have bounds : (p.height + 1 ≤ d + 1 ∧ rule.lobStepCost + p.horizon ≤ l) ↔
          p.height ≤ d ∧ p.horizon ≤ l - rule.lobStepCost := by omega
      have guard : (rule.minTrust.le m && decide (rule.lobStepCost ≤ l)) = true := by
        simp only [trust, pay, decide_true, Bool.and_self]
      simp only [checkDerivDag, step, ruleAt, guard, ↓reduceIte, pre, post, ps, bounds]
      by_cases h : p.height ≤ d ∧ p.horizon ≤ l - rule.lobStepCost
      · simp only [h, true_and, agree, ↓reduceIte]
      · simp only [h, ↓reduceIte]
    · have tooMuch : ¬ rule.lobStepCost + p.horizon ≤ l := by omega
      simp [checkDerivDag, step, ruleAt, pay, tooMuch]

private theorem visit_correct (f b i : Nat) (c : Cache)
    (ok : DagMemo.Valid (Exact (checkDerivDag rules m dag)) c) :
    Correct (checkDerivDag rules m dag) (fun d l => checkDerivDag rules m dag d l i)
      f b (visit rules.toArray m dag.toArray f b i c) := by
  induction f generalizing b i c with
  | zero => rfl
  | succ f ih =>
    rw [visit]
    cases hit : c[i]?.join with
    | some x =>
      have ex := ok i x (Option.join_eq_some_iff.mp hit)
      by_cases enough : x.height ≤ f + 1 ∧ x.horizon ≤ b
      · simp only [ite_eq_left enough]
        exact ⟨ok, ex, enough⟩
      · simp only [enough, ↓reduceIte, Correct, ex (f + 1) b]
    | none =>
      simp only [getElem?_toArray_eq_nthStep?]
      cases step : nthStep? dag i with
      | none => simp only [Correct, checkDerivDag, step]
      | some st =>
        dsimp only
        cases ruleAt : nthStep? rules st.ruleIdx with
        | none => simp only [Correct, checkDerivDag, step, ruleAt]
        | some rule =>
          dsimp only
          cases guard : (rule.minTrust.le m && decide (rule.lobStepCost ≤ b)) with
          | false => simp only [Correct, checkDerivDag, step, ruleAt, guard, Bool.false_eq_true, ↓reduceIte]
          | true =>
            simp only [↓reduceIte]
            cases pre : instSchemaList st.bindings rule.premises with
            | none => simp only [Correct, checkDerivDag, step, ruleAt, guard, ↓reduceIte, pre]
            | some expected =>
              cases post : instSchema st.bindings rule.conclusion with
              | none => simp only [Correct, checkDerivDag, step, ruleAt, guard, ↓reduceIte, pre, post]
              | some concl =>
                dsimp only
                have ps := premises_correct (checkDerivDag rules m dag) f (b - rule.lobStepCost)
                  (visit rules.toArray m dag.toArray f (b - rule.lobStepCost))
                  (ih (b - rule.lobStepCost)) st.premiseNodes c ok
                cases got : premises (visit rules.toArray m dag.toArray f (b - rule.lobStepCost))
                    st.premiseNodes c with
                | none =>
                  simp only [got, Correct] at ps
                  simp only [Correct, checkDerivDag, step, ruleAt, guard, ↓reduceIte, pre, post, ps]
                | some pair =>
                  obtain ⟨c', p⟩ := pair
                  rw [got] at ps
                  obtain ⟨ok', hp, hf, hl⟩ := ps
                  dsimp only
                  cases agree : groundTermListEq p.value expected with
                  | false =>
                    have actual := hp f (b - rule.lobStepCost)
                    rw [ite_eq_left (And.intro hf hl)] at actual
                    simp only [Correct, checkDerivDag, step, ruleAt, guard, ↓reduceIte, pre, post,
                      actual, agree, Bool.false_eq_true]
                  | true =>
                    obtain ⟨trust, cost⟩ := Bool.and_eq_true_iff.mp guard
                    have pay := of_decide_eq_true cost
                    have ex := row_exact rules m dag p step ruleAt trust pre post hp agree
                    refine ⟨ok'.write ex, ex, Nat.succ_le_succ hf, ?_⟩
                    change rule.lobStepCost + p.horizon ≤ b
                    omega

end DerivMemo

/-- Array-indexed replay with one cache per root, shared by all premise reads. -/
def checkDerivDagMemo (rules : List RuleSchema) (m : ExecModel) (dag : List DerivStep)
    (fuel lobBudget nodeIdx : Nat) : Option GroundTerm :=
  if fuel = 0 then none else
    let steps := dag.toArray
    (DerivMemo.visit rules.toArray m steps fuel lobBudget nodeIdx
      (Array.replicate steps.size none)).map (fun r => r.2.value)

@[csimp] theorem checkDerivDag_csimp : checkDerivDag = checkDerivDagMemo := by
  funext rules m dag f b i
  by_cases zero : f = 0
  · subst f
    rfl
  simp only [checkDerivDagMemo, zero, ↓reduceIte]
  have good := DerivMemo.visit_correct rules m dag f b i _ (DagMemo.Valid.empty _ dag.toArray.size)
  cases hit : DerivMemo.visit rules.toArray m dag.toArray f b i (Array.replicate dag.toArray.size none) with
  | none =>
    rw [hit] at good
    exact good
  | some pair =>
    obtain ⟨c, x⟩ := pair
    rw [hit] at good
    obtain ⟨_, ex, hf, hb⟩ := good
    exact (ex f b).trans (ite_eq_left ⟨hf, hb⟩)

private theorem checkDerivPremises_sound (Sem : GroundTerm → Prop)
    (checkOne : Nat → Option GroundTerm)
    (ih : ∀ idx g, checkOne idx = some g → Sem g) :
    (nodes : List Nat) → {gs : List GroundTerm} →
    checkDerivPremises checkOne nodes = some gs →
    ∀ g, g ∈ gs → Sem g
  | [], _, h, _, hMem => by
    injection h with hNil; subst hNil; cases hMem
  | nIdx :: rest, _, h, q, hMem => by
    unfold checkDerivPremises at h
    cases hHead : checkOne nIdx with
    | none => rw [hHead] at h; cases h
    | some gHead =>
      rw [hHead] at h
      cases hTail : checkDerivPremises checkOne rest with
      | none => rw [hTail] at h; cases h
      | some gsTail =>
        rw [hTail] at h
        injection h with hCons; subst hCons
        cases List.mem_cons.mp hMem with
        | inl hEq =>
          subst hEq
          exact ih nIdx q hHead
        | inr hTl =>
          exact checkDerivPremises_sound Sem checkOne ih rest hTail q hTl

/-- **Semantic `DerivDag` Soundness (`checkDerivDag_sound`):**
Under any ground semantic interpretation `Sem : GroundTerm → Prop` validated by `SoundRules Sem rules maxTrust`,
every derivation DAG accepted by `checkDerivDag` establishes genuine **semantic truth** `Sem concl`
(not merely syntactic derivability in `rules`). -/
theorem checkDerivDag_sound (Sem : GroundTerm → Prop)
    (rules : List RuleSchema) (maxTrust : ExecModel)
    (hRules : SoundRules Sem rules maxTrust)
    (dag : List DerivStep) :
    (fuel lobBudget nodeIdx : Nat) → {concl : GroundTerm} →
    checkDerivDag rules maxTrust dag fuel lobBudget nodeIdx = some concl →
    Sem concl
  | 0, _, _, _, h => by cases h
  | fuel + 1, lobBudget, nodeIdx, _, h => by
    unfold checkDerivDag at h
    cases hStep : nthStep? dag nodeIdx with
    | none => rw [hStep] at h; cases h
    | some st =>
      rw [hStep] at h
      dsimp only at h
      cases hRule : nthStep? rules st.ruleIdx with
      | none => rw [hRule] at h; cases h
      | some rule =>
        rw [hRule] at h
        dsimp only at h
        cases hGuard : (rule.minTrust.le maxTrust && decide (rule.lobStepCost ≤ lobBudget)) with
        | false => rw [hGuard] at h; cases h
        | true =>
          rw [hGuard] at h
          simp only [↓reduceIte] at h
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hGuard
          obtain ⟨hTr, _⟩ := hGuard
          cases hExp : instSchemaList st.bindings rule.premises with
          | none => rw [hExp] at h; cases h
          | some expectedPrems =>
            rw [hExp] at h
            cases hCon : instSchema st.bindings rule.conclusion with
            | none => rw [hCon] at h; cases h
            | some cOut =>
              rw [hCon] at h
              cases hAct : checkDerivPremises (checkDerivDag rules maxTrust dag fuel (lobBudget - rule.lobStepCost)) st.premiseNodes with
              | none => rw [hAct] at h; cases h
              | some actualPrems =>
                rw [hAct] at h
                dsimp only at h
                cases hMatch : groundTermListEq actualPrems expectedPrems with
                | false => rw [hMatch] at h; cases h
                | true =>
                  rw [hMatch] at h
                  simp only [↓reduceIte] at h
                  injection h with hc; subst hc
                  have hEqPrems : actualPrems = expectedPrems := eq_of_groundTermListEq hMatch
                  subst hEqPrems
                  exact hRules st.ruleIdx rule st.bindings actualPrems cOut hRule hTr hExp hCon
                    (checkDerivPremises_sound Sem
                      (checkDerivDag rules maxTrust dag fuel (lobBudget - rule.lobStepCost))
                      (fun idx g hG => checkDerivDag_sound Sem rules maxTrust hRules dag fuel (lobBudget - rule.lobStepCost) idx hG)
                      st.premiseNodes hAct)

/-- **Sharpness Witness (`lob_cost_necessary`):**
Consider a schematic reflective Löb elimination rule `□(?0) ⊢ ?0` (`lobStepCost := 1`) alongside an
axiom schema `⊢ □(A)` (`lobStepCost := 0`):
- At `lobBudget = 0`, `checkDerivDag` **refuses** the reflective step (`none`);
- At `lobBudget = 1`, `checkDerivDag` **accepts** the 1-step guarded reflection (`some A`). -/
theorem lob_cost_necessary :
    let boxTag := 10
    let atomA  := GroundTerm.sym 1 []
    let axBoxA : RuleSchema :=
      { ruleId := 0, minTrust := .kernelOnly, lobStepCost := 0,
        premises := [], conclusion := .sym boxTag [.sym 1 []] }
    let lobElim : RuleSchema :=
      { ruleId := 1, minTrust := .kernelOnly, lobStepCost := 1,
        premises := [.sym boxTag [.mvar 0]], conclusion := .mvar 0 }
    let rules := [axBoxA, lobElim]
    let dag : List DerivStep :=
      [ { ruleIdx := 0, bindings := [], premiseNodes := [] },
        { ruleIdx := 1, bindings := [(0, atomA)], premiseNodes := [0] } ]
    checkDerivDag rules .kernelOnly dag 3 0 1 = none ∧
    checkDerivDag rules .kernelOnly dag 3 1 1 = some atomA :=
  ⟨rfl, rfl⟩

/-! ## 4. Monotonicity, `.leanKernel` Rule Admission, Non-Degenerate `SoundRules` Witness, & `derivDagJudgeSpec` -/

private theorem checkDerivPremises_mono (f₁ f₂ : Nat → Option GroundTerm)
    (ih : ∀ idx g, f₁ idx = some g → f₂ idx = some g) :
    (nodes : List Nat) → {gs : List GroundTerm} →
    checkDerivPremises f₁ nodes = some gs →
    checkDerivPremises f₂ nodes = some gs
  | [], _, h => h
  | nIdx :: rest, _, h => by
    unfold checkDerivPremises at h ⊢
    cases hH : f₁ nIdx with
    | none => rw [hH] at h; cases h
    | some g =>
      rw [hH] at h
      cases hT : checkDerivPremises f₁ rest with
      | none => rw [hT] at h; cases h
      | some gs =>
        rw [hT] at h
        rw [ih nIdx g hH, checkDerivPremises_mono f₁ f₂ ih rest hT]
        exact h

/-- Budget & trust monotonicity for `checkDerivDag`: raising fuel, Löb budget, or trust ceiling
never invalidates an accepted derivation DAG. -/
theorem checkDerivDag_mono (rules : List RuleSchema) (dag : List DerivStep) :
    (m₁ m₂ : ExecModel) → (hM : m₁.le m₂ = true) →
    (f₁ f₂ : Nat) → (hF : f₁ ≤ f₂) →
    (l₁ l₂ : Nat) → (hL : l₁ ≤ l₂) →
    (idx : Nat) → {concl : GroundTerm} →
    checkDerivDag rules m₁ dag f₁ l₁ idx = some concl →
    checkDerivDag rules m₂ dag f₂ l₂ idx = some concl
  | _, _, _, 0, _, _, _, _, _, _, _, h => by cases h
  | _, _, _, _ + 1, 0, hF, _, _, _, _, _, _ => absurd hF (Nat.not_succ_le_zero _)
  | m₁, m₂, hM, f₁ + 1, f₂ + 1, hF, l₁, l₂, hL, idx, _, h => by
    have hSubF : f₁ ≤ f₂ := Nat.le_of_succ_le_succ hF
    unfold checkDerivDag at h ⊢
    cases hStep : nthStep? dag idx with
    | none => rw [hStep] at h; cases h
    | some st =>
      rw [hStep] at h
      dsimp only at h ⊢
      cases hRule : nthStep? rules st.ruleIdx with
      | none => rw [hRule] at h; cases h
      | some rule =>
        rw [hRule] at h
        dsimp only at h ⊢
        cases hGuard : (rule.minTrust.le m₁ && decide (rule.lobStepCost ≤ l₁)) with
        | false => rw [hGuard] at h; cases h
        | true =>
          rw [hGuard] at h
          simp only [↓reduceIte] at h
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hGuard
          obtain ⟨hTr1, hLob1⟩ := hGuard
          have hTr2 : rule.minTrust.le m₂ = true := ExecModel.le_trans hTr1 hM
          have hLob2 : rule.lobStepCost ≤ l₂ := Nat.le_trans hLob1 hL
          have hGuard2 : (rule.minTrust.le m₂ && decide (rule.lobStepCost ≤ l₂)) = true := by
            simp [hTr2, hLob2]
          simp only [hGuard2, ↓reduceIte]
          cases hExp : instSchemaList st.bindings rule.premises with
          | none => rw [hExp] at h; cases h
          | some expectedPrems =>
            rw [hExp] at h
            cases hCon : instSchema st.bindings rule.conclusion with
            | none => rw [hCon] at h; cases h
            | some cOut =>
              rw [hCon] at h
              cases hAct : checkDerivPremises
                  (checkDerivDag rules m₁ dag f₁ (l₁ - rule.lobStepCost)) st.premiseNodes with
              | none => rw [hAct] at h; cases h
              | some actualPrems =>
                rw [hAct] at h
                have hSubL : l₁ - rule.lobStepCost ≤ l₂ - rule.lobStepCost :=
                  Nat.sub_le_sub_right hL rule.lobStepCost
                rw [checkDerivPremises_mono
                  (checkDerivDag rules m₁ dag f₁ (l₁ - rule.lobStepCost))
                  (checkDerivDag rules m₂ dag f₂ (l₂ - rule.lobStepCost))
                  (fun i g hi => checkDerivDag_mono rules dag m₁ m₂ hM f₁ f₂ hSubF
                    (l₁ - rule.lobStepCost) (l₂ - rule.lobStepCost) hSubL i hi)
                  st.premiseNodes hAct]
                exact h

/-- Register a proved host Lean schematic theorem into a `RuleSchema` tagged with
`ExecModel.leanKernel` (`lobStepCost := 0`). -/
@[expose] def admitLeanKernelTheorem (Sem : GroundTerm → Prop)
    (ruleId : Nat) (premises : List SchemaTerm) (conclusion : SchemaTerm)
    (_hHostTheorem :
      ∀ (σ : List (Nat × GroundTerm)) (premTerms : List GroundTerm) (concl : GroundTerm),
        instSchemaList σ premises = some premTerms →
        instSchema σ conclusion = some concl →
        (∀ g, g ∈ premTerms → Sem g) →
        Sem concl) : RuleSchema where
  ruleId      := ruleId
  minTrust    := .leanKernel
  lobStepCost := 0
  premises    := premises
  conclusion  := conclusion

/-- **`.leanKernel` Admission Soundness (`admitLeanKernelTheorem_soundRules`):**
Consing an admitted host Lean theorem onto a sound rule table preserves `SoundRules Sem` at any
trust ceiling `maxTrust` (inactive at `.kernelOnly`, active at `.leanKernel` and above via
`trustLe .leanKernel maxTrust`). -/
theorem admitLeanKernelTheorem_soundRules (Sem : GroundTerm → Prop)
    (rules : List RuleSchema) (maxTrust : ExecModel)
    (hRules : SoundRules Sem rules maxTrust)
    (ruleId : Nat) (premises : List SchemaTerm) (conclusion : SchemaTerm)
    (hHostTheorem :
      ∀ (σ : List (Nat × GroundTerm)) (premTerms : List GroundTerm) (concl : GroundTerm),
        instSchemaList σ premises = some premTerms →
        instSchema σ conclusion = some concl →
        (∀ g, g ∈ premTerms → Sem g) →
        Sem concl) :
    SoundRules Sem (admitLeanKernelTheorem Sem ruleId premises conclusion hHostTheorem :: rules)
      maxTrust := by
  intro rIdx rule σ premTerms concl hLookup hTr hPrems hConcl hSemPrems
  cases rIdx with
  | zero =>
    unfold nthStep? at hLookup
    injection hLookup with hEq
    subst hEq
    exact hHostTheorem σ premTerms concl hPrems hConcl hSemPrems
  | succ k =>
    exact hRules k rule σ premTerms concl hLookup hTr hPrems hConcl hSemPrems

/-- **`.leanKernel` Admission Trust Monotonicity (`admitLeanKernelTheorem_mono_trust`):**
Any derivation DAG verified using an admitted `.leanKernel` rule under `m₁` (with
`trustLe .leanKernel m₁ = true`) remains valid under every higher trust ceiling `m₂` with
`trustLe m₁ m₂ = true`. -/
theorem admitLeanKernelTheorem_mono_trust
    (rules : List RuleSchema) (dag : List DerivStep)
    (m₁ m₂ : ExecModel) (hLean : trustLe .leanKernel m₁ = true) (hLe : trustLe m₁ m₂ = true)
    (fuel lobBudget nodeIdx : Nat) {concl : GroundTerm}
    (hOk : checkDerivDag rules m₁ dag fuel lobBudget nodeIdx = some concl) :
    trustLe .leanKernel m₂ = true ∧
    checkDerivDag rules m₂ dag fuel lobBudget nodeIdx = some concl :=
  ⟨trustLe_leanKernel_mono hLean hLe,
   checkDerivDag_mono rules dag m₁ m₂ hLe fuel fuel (Nat.le_refl _) lobBudget lobBudget (Nat.le_refl _) nodeIdx hOk⟩

/-! ### Non-Degenerate Concrete `SoundRules` Witness (`eqGroundSem`, Transitivity Schema) & `derivDagJudgeSpec` -/

/-- Tag of the binary congruence judgment `eq(a, b)` in our concrete `SoundRules` witness. -/
@[expose] def eqJudgTag : Nat := 100

/-- Concrete ground value class (`tag % 4`) for a `GroundTerm`: distinct ground atoms (`1`, `5`, `9`)
share value class `1`, while atom `2` has distinct value class `2`. -/
@[expose] def groundTermClass : GroundTerm → Nat
  | .sym tag _ => tag % 4

/-- Non-trivial ground semantics `eqGroundSem : GroundTerm → Prop`:
holds on `eq(a, b)` iff `groundTermClass a = groundTermClass b`, and is `False` on unequal pairs
or malformed terms (NEVER `fun _ => True`). -/
@[expose] def eqGroundSem : GroundTerm → Prop
  | .sym tag [a, b] => tag = eqJudgTag ∧ groundTermClass a = groundTermClass b
  | _ => False

/-- Decidable refuter for `eqGroundSem`: returns `true` iff `g` is provably false in `eqGroundSem`. -/
@[expose] def refuteEqGroundSem : GroundTerm → Bool
  | .sym tag [a, b] => !(tag == eqJudgTag && groundTermClass a == groundTermClass b)
  | _ => true

theorem refuteEqGroundSem_sound (g : GroundTerm) (hRef : refuteEqGroundSem g = true) :
    ¬ eqGroundSem g := by
  cases g with
  | sym tag args =>
    cases args with
    | nil => intro h; cases h
    | cons a rest =>
      cases rest with
      | nil => intro h; cases h
      | cons b tail =>
        cases tail with
        | nil =>
          intro hSem
          rcases hSem with ⟨hTag, hCls⟩
          unfold refuteEqGroundSem at hRef
          simp [hTag, hCls] at hRef
        | cons _ _ => intro h; cases h

/-- Non-triviality witness: `eqGroundSem` separates equal-class pairs from unequal-class pairs. -/
theorem eqGroundSem_nontrivial :
    eqGroundSem (.sym eqJudgTag [.sym 1 [], .sym 5 []]) ∧
    ¬ eqGroundSem (.sym eqJudgTag [.sym 1 [], .sym 2 []]) :=
  ⟨⟨rfl, rfl⟩, fun h => by rcases h with ⟨_, hEq⟩; cases hEq⟩

/-- Schematic transitivity rule `[eq(?0, ?1), eq(?1, ?2)] ⊢ eq(?0, ?2)` plus two distinct ground
equivalence axioms `⊢ eq(1, 5)` and `⊢ eq(5, 9)` (witnessing non-trivial transitivity on three
distinct ground terms `1 ≠ 5 ≠ 9`). -/
@[expose] def eqAx15Rule : RuleSchema :=
  { ruleId := 0, minTrust := .kernelOnly, lobStepCost := 0,
    premises := [], conclusion := .sym eqJudgTag [.sym 1 [], .sym 5 []] }

@[expose] def eqAx59Rule : RuleSchema :=
  { ruleId := 1, minTrust := .kernelOnly, lobStepCost := 0,
    premises := [], conclusion := .sym eqJudgTag [.sym 5 [], .sym 9 []] }

@[expose] def eqTransRule : RuleSchema :=
  { ruleId := 2, minTrust := .kernelOnly, lobStepCost := 0,
    premises := [.sym eqJudgTag [.mvar 0, .mvar 1], .sym eqJudgTag [.mvar 1, .mvar 2]],
    conclusion := .sym eqJudgTag [.mvar 0, .mvar 2] }

@[expose] def eqRuleSet : List RuleSchema :=
  [eqAx15Rule, eqAx59Rule, eqTransRule]

/-- **Non-Degenerate Closed Witness for `SoundRules` (`eqRuleSet_soundRules_witness`):**
Proves `SoundRules eqGroundSem eqRuleSet maxTrust` for every `maxTrust : ExecModel` over the
non-trivial semantics `eqGroundSem` and schematic transitivity rule `[eq(X, Y), eq(Y, Z)] ⊢ eq(X, Z)`. -/
theorem eqRuleSet_soundRules_all (maxTrust : ExecModel) :
    SoundRules eqGroundSem eqRuleSet maxTrust := by
  intro ruleIdx rule σ premTerms concl hLookup _ hPrems hConcl hSemPrems
  cases ruleIdx with
  | zero =>
    unfold nthStep? eqRuleSet at hLookup
    injection hLookup with hEq; subst hEq
    simp only [eqAx15Rule, instSchema, instSchemaList] at hConcl
    injection hConcl with hC; subst hC
    exact ⟨rfl, rfl⟩
  | succ k =>
    cases k with
    | zero =>
      unfold nthStep? eqRuleSet at hLookup
      injection hLookup with hEq; subst hEq
      simp only [eqAx59Rule, instSchema, instSchemaList] at hConcl
      injection hConcl with hC; subst hC
      exact ⟨rfl, rfl⟩
    | succ k' =>
      cases k' with
      | zero =>
        unfold nthStep? eqRuleSet at hLookup
        injection hLookup with hEq; subst hEq
        simp only [eqTransRule, instSchema, instSchemaList] at hPrems hConcl
        cases h0 : lookupBinding σ 0 with
        | none => simp [h0] at hPrems
        | some g0 =>
          simp only [h0] at hPrems hConcl
          cases h1 : lookupBinding σ 1 with
          | none => simp [h1] at hPrems
          | some g1 =>
            simp only [h1] at hPrems
            cases h2 : lookupBinding σ 2 with
            | none => simp [h2] at hPrems
            | some g2 =>
              simp only [h2] at hPrems hConcl
              injection hPrems with hP; subst hP
              injection hConcl with hC; subst hC
              have h01 := hSemPrems (.sym eqJudgTag [g0, g1]) (.head _)
              have h12 := hSemPrems (.sym eqJudgTag [g1, g2]) (.tail _ (.head _))
              exact ⟨rfl, h01.2.trans h12.2⟩
      | succ _ =>
        unfold nthStep? eqRuleSet at hLookup
        cases hLookup

/-- Closed zero-argument `SoundRules` witness theorem for Gate 4. -/
theorem eqRuleSet_soundRules_witness : SoundRules eqGroundSem eqRuleSet .kernelOnly :=
  eqRuleSet_soundRules_all .kernelOnly

/-- Concrete 3-step derivation DAG applying `eqTransRule` to `eq(1, 5)` and `eq(5, 9)` to derive
`eq(1, 9)`. -/
@[expose] def eqTransSampleDag : List DerivStep :=
  [ { ruleIdx := 0, bindings := [], premiseNodes := [] },
    { ruleIdx := 1, bindings := [], premiseNodes := [] },
    { ruleIdx := 2,
      bindings := [(0, .sym 1 []), (1, .sym 5 []), (2, .sym 9 [])],
      premiseNodes := [0, 1] } ]

/-- **Closed End-to-End `checkDerivDag` + `SoundRules` Witness (`eqDerivDag_check_and_sound`):**
Runs `checkDerivDag` to `some eq(1, 9)` and deduces genuine semantic truth `eqGroundSem eq(1, 9)`
via `checkDerivDag_sound` and `eqRuleSet_soundRules_witness`. -/
theorem eqDerivDag_check_and_sound :
    checkDerivDag eqRuleSet .kernelOnly eqTransSampleDag 3 0 2 =
      some (.sym eqJudgTag [.sym 1 [], .sym 9 []]) ∧
    eqGroundSem (.sym eqJudgTag [.sym 1 [], .sym 9 []]) := by
  have hChk :
      checkDerivDag eqRuleSet .kernelOnly eqTransSampleDag 3 0 2 =
        some (.sym eqJudgTag [.sym 1 [], .sym 9 []]) := rfl
  exact ⟨hChk, checkDerivDag_sound eqGroundSem eqRuleSet .kernelOnly
    eqRuleSet_soundRules_witness eqTransSampleDag 3 0 2 hChk⟩

/-- Diagnostic refusal clauses for `derivDagJudgeSpec`. -/
inductive DerivJudgeErr where
  | claimRefuted
  | derivationFailed
  | conclusionMismatch
  deriving DecidableEq, Repr

/-- Certificate payload for `derivDagJudgeSpec`: `(dag, lobBudget, rootNodeIdx)`. -/
structure DerivDagCert where
  dag       : List DerivStep
  lobBudget : Nat
  rootIdx   : Nat
  deriving Repr

/-- Checker backing `derivDagJudgeSpec`:
1. If `refuteEqGroundSem claim = true`, immediately refuses with `.refused .claimRefuted`
   (a sound refutation clause proving `¬ eqGroundSem claim`);
2. Otherwise runs `checkDerivDag eqRuleSet m cert.dag budget (Nat.min budget cert.lobBudget) cert.rootIdx`
   and verifies the derived conclusion matches `claim`. -/
@[expose] def runDerivDagJudge (m : ExecModel) (budget : Nat)
    (claim : GroundTerm) (cert : DerivDagCert) : JudgeVerdict DerivJudgeErr :=
  if refuteEqGroundSem claim then
    .refused .claimRefuted
  else
    match checkDerivDag eqRuleSet m cert.dag budget (Nat.min budget cert.lobBudget) cert.rootIdx with
    | none => .refused .derivationFailed
    | some derived =>
      if groundTermEq derived claim then .ok else .refused .conclusionMismatch

/-- **Complete `JudgeSpec` for `checkDerivDag` (`derivDagJudgeSpec`):**
Wraps `checkDerivDag` over `eqRuleSet` and `eqGroundSem` with non-trivial refutation clause
(`refutes .claimRefuted = true`), `sound`, `mono_budget`, `mono_trust`, `bindsClaim`,
`inhabited_good` (our 3-step transitivity DAG), and `planted_bad` hitting `.refused .claimRefuted`. -/
@[expose] def derivDagJudgeSpec : JudgeSpec GroundTerm DerivDagCert DerivJudgeErr where
  check   := runDerivDagJudge
  Meaning := eqGroundSem
  refutes := fun
    | .claimRefuted => true
    | .derivationFailed | .conclusionMismatch => false
  refuted := by
    intro m b claim cert err hRef hRefFlag
    cases err with
    | claimRefuted =>
      unfold runDerivDagJudge at hRef
      cases hChkRef : refuteEqGroundSem claim with
      | true => exact refuteEqGroundSem_sound claim hChkRef
      | false =>
        rw [hChkRef] at hRef
        simp only [Bool.false_eq_true, ↓reduceIte] at hRef
        cases hDag : checkDerivDag eqRuleSet m cert.dag b (Nat.min b cert.lobBudget) cert.rootIdx with
        | none => rw [hDag] at hRef; cases hRef
        | some derived =>
          rw [hDag] at hRef
          dsimp only at hRef
          cases hEq : groundTermEq derived claim <;> simp [hEq] at hRef
    | derivationFailed => cases hRefFlag
    | conclusionMismatch => cases hRefFlag
  sound := by
    intro m b claim cert hOk
    unfold runDerivDagJudge at hOk
    cases hChkRef : refuteEqGroundSem claim with
    | true => rw [hChkRef] at hOk; cases hOk
    | false =>
      rw [hChkRef] at hOk
      simp only [Bool.false_eq_true, ↓reduceIte] at hOk
      cases hDag : checkDerivDag eqRuleSet m cert.dag b (Nat.min b cert.lobBudget) cert.rootIdx with
      | none => rw [hDag] at hOk; cases hOk
      | some derived =>
        rw [hDag] at hOk
        dsimp only at hOk
        cases hEq : groundTermEq derived claim with
        | false => rw [hEq] at hOk; cases hOk
        | true =>
          have hSame : derived = claim := eq_of_groundTermEq hEq
          subst hSame
          exact checkDerivDag_sound eqGroundSem eqRuleSet m (eqRuleSet_soundRules_all m)
            cert.dag b (Nat.min b cert.lobBudget) cert.rootIdx hDag
  mono_budget := by
    intro m b₁ b₂ claim cert hLe hOk
    unfold runDerivDagJudge at hOk ⊢
    cases hChkRef : refuteEqGroundSem claim with
    | true => simp [hChkRef] at hOk
    | false =>
      simp only [hChkRef, Bool.false_eq_true, ↓reduceIte] at hOk ⊢
      cases hDag : checkDerivDag eqRuleSet m cert.dag b₁ (Nat.min b₁ cert.lobBudget) cert.rootIdx with
      | none => rw [hDag] at hOk; cases hOk
      | some derived =>
        rw [hDag] at hOk
        have hMinLe : Nat.min b₁ cert.lobBudget ≤ Nat.min b₂ cert.lobBudget := by
          simp only [Nat.min_def]; split <;> split <;> omega
        rw [checkDerivDag_mono eqRuleSet cert.dag m m (ExecModel.le_refl m)
          b₁ b₂ hLe (Nat.min b₁ cert.lobBudget) (Nat.min b₂ cert.lobBudget) hMinLe cert.rootIdx hDag]
        exact hOk
  mono_trust := by
    intro m₁ m₂ b claim cert hM hOk
    unfold runDerivDagJudge at hOk ⊢
    cases hChkRef : refuteEqGroundSem claim with
    | true => simp [hChkRef] at hOk
    | false =>
      simp only [hChkRef, Bool.false_eq_true, ↓reduceIte] at hOk ⊢
      cases hDag : checkDerivDag eqRuleSet m₁ cert.dag b (Nat.min b cert.lobBudget) cert.rootIdx with
      | none => rw [hDag] at hOk; cases hOk
      | some derived =>
        rw [hDag] at hOk
        rw [checkDerivDag_mono eqRuleSet cert.dag m₁ m₂ hM
          b b (Nat.le_refl b) (Nat.min b cert.lobBudget) (Nat.min b cert.lobBudget) (Nat.le_refl _)
          cert.rootIdx hDag]
        exact hOk
  bindsClaim := by
    let cGood : GroundTerm := .sym eqJudgTag [.sym 1 [], .sym 9 []]
    let cBad  : GroundTerm := .sym eqJudgTag [.sym 1 [], .sym 2 []]
    let cert  : DerivDagCert := { dag := eqTransSampleDag, lobBudget := 0, rootIdx := 2 }
    refine ⟨cGood, cBad, cert, ?_, ?_, ?_⟩
    · intro hEq
      have hR : refuteEqGroundSem cGood = refuteEqGroundSem cBad := congrArg refuteEqGroundSem hEq
      cases hR
    · exact ⟨.kernelOnly, 3, rfl⟩
    · intro m b hOk
      have hRef : runDerivDagJudge m b cBad cert = .refused .claimRefuted := rfl
      rw [hRef] at hOk
      cases hOk
  inhabited_good :=
    ⟨.kernelOnly, 3, .sym eqJudgTag [.sym 1 [], .sym 9 []],
     { dag := eqTransSampleDag, lobBudget := 0, rootIdx := 2 }, rfl⟩
  planted_bad :=
    ⟨.kernelOnly, 3, .sym eqJudgTag [.sym 1 [], .sym 2 []],
     { dag := eqTransSampleDag, lobBudget := 0, rootIdx := 2 }, .claimRefuted, rfl⟩

/-- Concrete witness that `derivDagJudgeSpec` has a live sound refutation clause
(`refutes .claimRefuted = true`) refuting `eq(1, 2)`. -/
theorem derivDagJudgeSpec_refutes_unequal_witness :
    derivDagJudgeSpec.refutes .claimRefuted = true ∧
    ¬ derivDagJudgeSpec.Meaning (.sym eqJudgTag [.sym 1 [], .sym 2 []]) :=
  ⟨rfl, derivDagJudgeSpec.refuted .kernelOnly 3
    (.sym eqJudgTag [.sym 1 [], .sym 2 []])
    { dag := eqTransSampleDag, lobBudget := 0, rootIdx := 2 }
    .claimRefuted rfl rfl⟩

/-- Concrete witness of `JudgeTranslation` preserving planted refusal on `derivDagJudgeSpec`. -/
theorem derivDagJudge_id_translation_preserves_bad :
    ∃ m b c cert err,
      derivDagJudgeSpec.check m b
        ((JudgeTranslation.id derivDagJudgeSpec).mapObj c)
        ((JudgeTranslation.id derivDagJudgeSpec).mapCert cert) =
      .refused ((JudgeTranslation.id derivDagJudgeSpec).mapClause err) :=
  (JudgeTranslation.id derivDagJudgeSpec).preserves_planted_bad

end Aurora.Core.Judge

end
