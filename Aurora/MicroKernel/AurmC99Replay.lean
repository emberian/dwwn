module

public import Aurora.MicroKernel.AuroracMicro

/-!
# Fixed-width AURM replay

A buffer is represented by its initialized prefix. Its uninitialized tail is
unobservable because every lookup checks the prefix length. Conversion slots
are pairs of 16-bit handles. The derivation phase reuses scratch and stores
one 16-bit handle per entry and a 32-bit remaining budget.

This is a model of the two tape loops. Instruction semantics are shared with
the object kernel. In particular this does not establish the correctness of
a compiler or of the C implementation of individual instructions.
-/

public section

namespace Aurora.MicroKernel.AuroracMicro.C99

open Aurora.Core Aurora.Core.ABT Aurora.Core.Judge Aurora.Proof.PresSquares

abbrev Pair16 := UInt16 × UInt16

@[expose] def widenPair (p : Pair16) : Nat × Nat := (p.1.toNat, p.2.toNat)

/-- Symmetry and transitivity read previously initialized 16-bit slots
directly. Only congruence and the sweep need a view of multiple earlier pairs. -/
@[expose] def conversionStep (a : CamArena) (env : Judge.GlobalEnv) (allow : UnfoldSet)
    (bank : ConvHeaderBank a) (out : Array Pair16) (step : ConvTapeStep) :
    Option (Nat × Nat) :=
  match step with
  | .symm i => (out[i]?).map fun p => (p.2.toNat, p.1.toNat)
  | .trans i j =>
    match out[i]?, out[j]? with
    | some x, some y =>
      if x.2.toNat == y.1.toNat then some (x.1.toNat, y.2.toNat) else none
    | _, _ => none
  | .sweepCong .. | .congKids .. => checkConvTapeStep a env allow (out.map widenPair) step (some bank)
  | _ => checkConvTapeStep a env allow #[] step (some bank)

theorem conversionStep_eq (a : CamArena) (env : Judge.GlobalEnv) (allow : UnfoldSet)
    (bank : ConvHeaderBank a) (out : Array Pair16) (step : ConvTapeStep) :
    conversionStep a env allow bank out step =
      checkConvTapeStep a env allow (out.map widenPair) step (some bank) := by
  cases step
  case symm i =>
    simp only [conversionStep, checkConvTapeStep, Array.getElem?_map]
    cases out[i]? <;> rfl
  case trans i j =>
    simp only [conversionStep, checkConvTapeStep, Array.getElem?_map]
    cases out[i]? <;> cases out[j]? <;> rfl
  all_goals rfl

@[expose] def runConversions (a : CamArena) (env : Judge.GlobalEnv) (allow : UnfoldSet)
    (bank : ConvHeaderBank a) (tape : Array ConvTapeStep) :
    Nat → Array Pair16 → Option (Array Pair16)
  | 0, out => some out
  | remaining + 1, out => do
    let step ← tape[tape.size - (remaining + 1)]?
    let pair ← conversionStep a env allow bank out step
    runConversions a env allow bank tape remaining
      (out.push (UInt16.ofNat pair.1, UInt16.ofNat pair.2))

private def ValidPair (a : CamArena) (env : Judge.GlobalEnv) (allow : UnfoldSet)
    (p : Nat × Nat) : Prop :=
  ∃ l r, arenaGet? a p.1 = some l ∧ arenaGet? a p.2 = some r ∧ ConvRel env allow l r

private theorem seed_pair : ValidPair diamondConvArena (fun _ => none)
    (fun _ => false) (0, 0) :=
  ⟨diamondConvArena.nodeAt ⟨0, by decide⟩, _, rfl, rfl, .refl _⟩

private theorem fitsHandle {a : CamArena} {i : Nat} {t : ABT}
    (size : a.size ≤ MAX_CAM_NODES) (ok : arenaGet? a i = some t) :
    (UInt16.ofNat i).toNat = i := by
  unfold arenaGet? at ok
  split at ok
  · rename_i h
    exact UInt16.toNat_ofNat_of_lt' (Nat.lt_trans (Nat.lt_of_lt_of_le h size) (by decide))
  · cases ok

private theorem extend {α : Type} {P : α → Prop} {xs : Array α} {x : α}
    (prior : ∀ (i : Nat) y, xs[i]? = some y → P y) (valid : P x) :
    ∀ (i : Nat) y, (xs.push x)[i]? = some y → P y := by
  intro i y h
  rw [Array.getElem?_push] at h
  split at h
  · cases Option.some.inj h
    exact valid
  · exact prior i y h

private theorem conversions_eq (a : CamArena) (env : Judge.GlobalEnv) (allow : UnfoldSet)
    (bank : ConvHeaderBank a) (tape : Array ConvTapeStep) (size : a.size ≤ MAX_CAM_NODES)
    (remaining : Nat) (out : Array Pair16)
    (valid : ∀ (i : Nat) p, (out.map widenPair)[i]? = some p → ValidPair a env allow p) :
    (runConversions a env allow bank tape remaining out).map (·.map widenPair) =
      runConvTapeCached a env allow bank tape remaining (out.map widenPair) := by
  induction remaining generalizing out with
  | zero => rfl
  | succ n ih =>
    rw [runConversions, runConvTapeCached]
    dsimp only
    cases tape[tape.size - (n + 1)]? with
    | none => rfl
    | some step =>
      simp only [Option.bind_eq_bind, Option.bind_some]
      rw [conversionStep_eq]
      cases hp : checkConvTapeStep a env allow (out.map widenPair) step (some bank) with
      | none => rfl
      | some pair =>
        have sound : ValidPair a env allow pair :=
          checkConvTapeStep_sound a env allow _ valid step (some bank) hp
        have push : ((out.push (UInt16.ofNat pair.1, UInt16.ofNat pair.2)).map widenPair) =
            (out.map widenPair).push pair := by
          obtain ⟨_, _, hl, hr, _⟩ := sound
          rw [Array.map_push]
          simp only [widenPair, fitsHandle size hl, fitsHandle size hr]
        have agree := ih (out.push (UInt16.ofNat pair.1, UInt16.ofNat pair.2))
          (by rw [push]; exact extend valid sound)
        rw [push] at agree
        exact agree

@[expose] def conversions (b : AurmBundle) : Option (Nat × Nat) := do
  let a ← toCamArena? b.camNodes
  let steps ← mapOptionList (lowerStep b.camNodes a) b.convSteps.toList
  let out ← runConversions a (b.envAt a) b.toUnfoldSet (convHeaders a)
    steps.toArray steps.toArray.size #[]
  (out.map widenPair).back?

private theorem camSize {nodes : Array AurmCamNode} {a : CamArena}
    (ha : toCamArena? nodes = some a) : a.size = nodes.size := by
  unfold toCamArena? at ha
  cases hl : lowerTerms nodes with
  | none => rw [hl] at ha; cases ha
  | some ts =>
    rw [hl] at ha
    dsimp only at ha
    split at ha
    · cases ha
    · rename_i hs
      split at ha
      · cases ha; exact Decidable.of_not_not hs
      · cases ha

theorem conversions_correct (b : AurmBundle) (size : b.camNodes.size ≤ MAX_CAM_NODES) :
    conversions b = checkAurmConvTape b := by
  unfold conversions checkAurmConvTape
  cases ha : toCamArena? b.camNodes with
  | none => rfl
  | some a =>
    simp only [Option.bind_eq_bind, Option.bind_some, AurmBundle.replay]
    cases mapOptionList (lowerStep b.camNodes a) b.convSteps.toList with
    | none => rfl
    | some steps =>
      have small : a.size ≤ MAX_CAM_NODES := by rw [camSize ha]; exact size
      have agree := conversions_eq a (b.envAt a) b.toUnfoldSet (convHeaders a)
        steps.toArray small steps.toArray.size #[] (by intro i p h; rw [Array.map_empty] at h; cases h)
      simp only [Option.bind_some, checkConvTape, runConvTapeLoop]
      rw [Array.map_empty] at agree
      rw [← agree]
      cases runConversions a (b.envAt a) b.toUnfoldSet (convHeaders a)
        steps.toArray steps.toArray.size #[] <;> rfl

/-- Traverse premise handles in lockstep with their schema patterns.
An absent slot includes all self and forward references. -/
@[expose] def premises (g : GroundArena) (σ : HandleSubst) (out : Array UInt16) :
    List SchemaTerm → List Nat → Bool
  | [], [] => true
  | pat :: pats, i :: is =>
    match out[i]? with
    | none => false
    | some h => matchSchemaHandle g σ pat h.toNat && premises g σ out pats is
  | _, _ => false

theorem premises_eq (g : GroundArena) (σ : HandleSubst) (out : Array UInt16)
    (pats : List SchemaTerm) (slots : List Nat) :
    premises g σ out pats slots = checkArenaDerivPrems g σ (out.map UInt16.toNat) pats slots := by
  induction pats generalizing slots with
  | nil => cases slots <;> rfl
  | cons pat pats ih =>
    cases slots with
    | nil => rfl
    | cons i is =>
      simp only [premises, checkArenaDerivPrems, Array.getElem?_map, ih]
      cases out[i]? <;> rfl

/-- The subtraction is guarded in the widened type before the register update.
This prevents a cost larger than the remaining budget from wrapping. -/
@[expose] def derivStep (g : GroundArena) (rules : List RuleSchema) (trust : ExecModel)
    (out : Array UInt16) (budget : UInt32) (entry : DerivTapeEntry) :
    Option (UInt16 × UInt32) := do
  let rule ← nthStep? rules entry.ruleIdx
  guard (rule.minTrust.le trust && decide (rule.lobStepCost ≤ budget.toNat))
  guard (premises g entry.bindings out
    rule.premises entry.premIndices &&
    matchSchemaHandle g entry.bindings rule.conclusion entry.conclHandle)
  return (UInt16.ofNat entry.conclHandle, budget - UInt32.ofNat rule.lobStepCost)

private theorem matched {g : GroundArena} {s : SchemaTerm} {h : Nat} {σ : HandleSubst}
    (ok : matchSchemaHandle g σ s h = true) : h < g.nodes.size := by
  cases s with
  | mvar v =>
    rw [matchSchemaHandle] at ok
    split at ok
    · exact of_decide_eq_true (Bool.and_eq_true_iff.mp ok).2
    · cases ok
  | sym tag args =>
    rw [matchSchemaHandle] at ok
    cases he : g.nodes[h]? with
    | none => rw [he] at ok; cases ok
    | some nd => exact (Array.getElem?_eq_some_iff.mp he).choose

@[expose] def widenResult (p : UInt16 × UInt32) : Nat × Nat := (p.1.toNat, p.2.toNat)

theorem derivStep_correct (g : GroundArena) (rules : List RuleSchema) (trust : ExecModel)
    (out : Array UInt16) (budget : UInt32) (entry : DerivTapeEntry)
    (size : g.nodes.size ≤ MAX_GNODES) :
    (derivStep g rules trust out budget entry).map widenResult =
      checkArenaDerivStep g rules trust (out.map UInt16.toNat) budget.toNat entry := by
  unfold derivStep checkArenaDerivStep
  simp only [premises_eq]
  cases nthStep? rules entry.ruleIdx with
  | none => rfl
  | some rule =>
    by_cases allowed : (rule.minTrust.le trust && decide (rule.lobStepCost ≤ budget.toNat)) = true
    · by_cases ok : (checkArenaDerivPrems g entry.bindings (out.map UInt16.toNat)
          rule.premises entry.premIndices &&
          matchSchemaHandle g entry.bindings rule.conclusion entry.conclHandle) = true
      · have hc := matched (Bool.and_eq_true_iff.mp ok).2
        have fit : (UInt16.ofNat entry.conclHandle).toNat = entry.conclHandle :=
          UInt16.toNat_ofNat_of_lt' (Nat.lt_trans (Nat.lt_of_lt_of_le hc size) (by decide))
        have le : rule.lobStepCost ≤ budget.toNat := of_decide_eq_true (Bool.and_eq_true_iff.mp allowed).2
        have cost := UInt32.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt le budget.toNat_lt_size)
        have safe : UInt32.ofNat rule.lobStepCost ≤ budget :=
          UInt32.le_iff_toNat_le.mpr (by rw [cost]; exact le)
        simp only [Option.bind_eq_bind, Option.bind_some, guard, allowed, ok,
          ↓reduceIte, Option.pure_def, Option.map_some, widenResult, fit,
          UInt32.toNat_sub_of_le _ _ safe, cost]
      · simp only [guard, allowed, ok, ↓reduceIte, Option.bind_eq_bind, Option.bind_some, Option.pure_def]; rfl
    · simp only [guard, allowed, Option.bind_eq_bind, Option.bind_some]; rfl

@[expose] def runDerivations (g : GroundArena) (rules : List RuleSchema) (trust : ExecModel)
    (tape : Array DerivTapeEntry) : Nat → UInt32 → Array UInt16 → Option (Array UInt16)
  | 0, _, out => some out
  | remaining + 1, budget, out => do
    let entry ← tape[tape.size - (remaining + 1)]?
    let (h, next) ← derivStep g rules trust out budget entry
    runDerivations g rules trust tape remaining next (out.push h)

theorem derivations_eq (g : GroundArena) (rules : List RuleSchema) (trust : ExecModel)
    (tape : Array DerivTapeEntry) (size : g.nodes.size ≤ MAX_GNODES)
    (remaining : Nat) (budget : UInt32) (out : Array UInt16) :
    (runDerivations g rules trust tape remaining budget out).map (·.map UInt16.toNat) =
      runArenaDerivLoop g rules trust tape remaining budget.toNat (out.map UInt16.toNat) := by
  induction remaining generalizing budget out with
  | zero => rfl
  | succ n ih =>
    rw [runDerivations, runArenaDerivLoop]
    dsimp only
    cases tape[tape.size - (n + 1)]? with
    | none => rfl
    | some entry =>
      simp only [Option.bind_eq_bind, Option.bind_some]
      rw [← derivStep_correct g rules trust out budget entry size]
      cases derivStep g rules trust out budget entry with
      | none => rfl
      | some p =>
        obtain ⟨h, next⟩ := p
        have agree := ih next (out.push h)
        rw [Array.map_push] at agree
        exact agree

@[expose] def derivations (b : AurmBundle) (rules : List RuleSchema) : Option Nat := do
  guard (groundArenaWellFormed b.groundArena)
  let out ← runDerivations b.groundArena rules b.maxTrust b.derivSteps b.derivSteps.size
    (UInt32.ofNat b.lobBudget) #[]
  (out.map UInt16.toNat).back?

theorem derivations_correct (b : AurmBundle) (rules : List RuleSchema)
    (size : b.groundArena.nodes.size ≤ MAX_GNODES) (fits : b.lobBudget < UInt32.size) :
    derivations b rules =
      checkArenaDerivTape b.groundArena rules b.maxTrust b.lobBudget b.derivSteps := by
  unfold derivations checkArenaDerivTape
  cases groundArenaWellFormed b.groundArena with
  | false => rfl
  | true =>
    have agree := derivations_eq b.groundArena rules b.maxTrust b.derivSteps size
      b.derivSteps.size (UInt32.ofNat b.lobBudget) #[]
    rw [UInt32.toNat_ofNat_of_lt' fits, Array.map_empty] at agree
    rw [← agree]
    cases runDerivations b.groundArena rules b.maxTrust b.derivSteps b.derivSteps.size
      (UInt32.ofNat b.lobBudget) #[] <;> rfl

end Aurora.MicroKernel.AuroracMicro.C99
end
