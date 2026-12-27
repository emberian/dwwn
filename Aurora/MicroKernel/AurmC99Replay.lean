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

/-- One earlier 16-bit pair per child, in order, naming the two child handles
without copying or widening the preceding tape array. -/
@[expose] def kidsAt16 (out : Array Pair16) :
    List (Nat × Nat) → List (Nat × Nat) → List Nat → Bool
  | [], [], [] => true
  | (_, x) :: as, (_, y) :: bs, i :: is =>
    ((out[i]?).map widenPair == some (x, y)) && kidsAt16 out as bs is
  | _, _, _ => false

theorem kidsAt16_eq (out : Array Pair16) :
    ∀ (as bs : List (Nat × Nat)) (is : List Nat),
      kidsAt16 out as bs is = checkKidsAt (out.map widenPair) as bs is
  | [], [], [] => rfl
  | (_, _) :: as, (_, _) :: bs, i :: is => by
    simp only [kidsAt16, checkKidsAt, Array.getElem?_map, kidsAt16_eq out as bs is]
  | [], [], _ :: _ => rfl
  | [], _ :: _, _ => rfl
  | _ :: _, [], _ => rfl
  | _ :: _, _ :: _, [] => rfl

@[expose] def congKids16 (nodes : Array AurmCamNode) (out : Array Pair16)
    (l r : Nat) (idxs : List Nat) : Bool :=
  match nodes[l]?, nodes[r]? with
  | some (.opNode o ks w h), some b =>
    sameHead (.opNode o ks w h) b && kidsAt16 out ks (camKids b) idxs
  | _, _ => false

theorem congKids16_eq (nodes : Array AurmCamNode) (out : Array Pair16)
    (l r : Nat) (idxs : List Nat) :
    congKids16 nodes out l r idxs = checkCongKids nodes (out.map widenPair) l r idxs := by
  unfold congKids16 checkCongKids
  cases nodes[l]? with
  | none => rfl
  | some a =>
    cases a with
    | bvar _ _ => rfl
    | opNode o ks w h =>
      cases nodes[r]? with
      | none => rfl
      | some b => simp only [kidsAt16_eq]

/-- Seed the sweep union-find forest directly from the 16-bit pair table. -/
@[expose] def seedUf16 (n : Nat) (out : Array Pair16) : Array Nat :=
  out.foldl (fun uf p => ufUnion uf n p.1.toNat p.2.toNat) (ufInit n)

theorem seedUf16_eq (n : Nat) (out : Array Pair16) :
    seedUf16 n out = seedUf n (out.map widenPair) := by
  unfold seedUf16 seedUf
  rw [← Array.foldl_toList, ← Array.foldl_toList, Array.toList_map, List.foldl_map]
  rfl

@[expose] def sweep16 (nodes : Array AurmCamNode) (out : Array Pair16)
    (work x y : Nat) : Bool :=
  match congruent nodes nodes.size (work + 1) x y
      ⟨seedUf16 nodes.size out, .replicate nodes.size none, work, 0, false, 1⟩ with
  | (true, _) => true
  | (false, s1) =>
    match congruent nodes nodes.size (work + 1) x y
        (sweepLoop nodes nodes.size (work + 1) nodes.size { s1 with probes := s1.probes + 1 }) with
    | (ok, s3) => ok && !s3.spent

theorem sweep16_eq (nodes : Array AurmCamNode) (out : Array Pair16)
    (work x y : Nat) :
    sweep16 nodes out work x y = (sweepRun nodes (out.map widenPair) work x y).1 := by
  unfold sweep16 sweepRun
  rw [seedUf16_eq]
  cases congruent nodes nodes.size (work + 1) x y
      ⟨seedUf nodes.size (out.map widenPair), .replicate nodes.size none, work, 0, false, 1⟩ with
  | mk ok1 s1 =>
    cases ok1 with
    | true => rfl
    | false => dsimp only

/-- Every instruction reads previously initialized 16-bit slots directly by
index, widening only the entries actually read. -/
@[expose] def conversionStep (b : AurmBundle) (T : ReplayTables)
    (out : Array Pair16) (step : AurmConvStep) : Option (Nat × Nat) :=
  match step with
  | .refl h => if decide (h < b.camNodes.size) then some (h, h) else none
  | .symm i => (out[i]?).map fun p => (p.2.toNat, p.1.toNat)
  | .trans i j =>
    match out[i]?, out[j]? with
    | some x, some y =>
      if x.2.toNat == y.1.toNat then some (x.1.toNat, y.2.toNat) else none
    | _, _ => none
  | .prim64Bin op l r => if checkPrim64Bin b.camNodes op l r then some (l, r) else none
  | .deltaUnfold l r => if checkDelta b.camNodes b.envEntries l r then some (l, r) else none
  | .betaCut l r =>
    (betaRun b.camNodes T.bound T.least T.values T.hidden T.trusted T.work l r).1.map
      fun _ => (l, r)
  | .sweepCong l r => if sweep16 b.camNodes out T.work l r then some (l, r) else none
  | .normEval l r fuel => if checkNormEval T.evals l r fuel then some (l, r) else none
  | .congKids l r idxs => if congKids16 b.camNodes out l r idxs then some (l, r) else none
  | .normPolyEq l r => if checkHandlePoly b.camNodes l r then some (l, r) else none

theorem conversionStep_eq (b : AurmBundle) (T : ReplayTables)
    (out : Array Pair16) (step : AurmConvStep) :
    conversionStep b T out step = (b.convStep T (out.map widenPair) step).1 := by
  cases step
  case symm i =>
    simp only [conversionStep, AurmBundle.convStep, Array.getElem?_map]
    cases out[i]? <;> rfl
  case trans i j =>
    simp only [conversionStep, AurmBundle.convStep, Array.getElem?_map]
    cases out[i]? <;> cases out[j]? <;> rfl
  case sweepCong l r =>
    simp only [conversionStep, AurmBundle.convStep, sweep16_eq]
  case congKids l r idxs =>
    simp only [conversionStep, AurmBundle.convStep, unpaid, congKids16_eq]
  all_goals rfl

@[expose] def runConversions (b : AurmBundle) (T : ReplayTables) :
    Nat → Array Pair16 → Option (Array Pair16)
  | 0, out => some out
  | remaining + 1, out =>
    match b.convSteps[b.convSteps.size - (remaining + 1)]? with
    | none => none
    | some step =>
      match conversionStep b T out step with
      | none => none
      | some pair =>
        runConversions b T remaining (out.push (UInt16.ofNat pair.1, UInt16.ofNat pair.2))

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

private theorem conversions_eq (b : AurmBundle) {a : CamArena}
    (ha : toCamArena? b.camNodes = some a) (size : a.size ≤ MAX_CAM_NODES)
    (remaining : Nat) (out : Array Pair16) (c : ReplayCost)
    (valid : ∀ (i : Nat) p, (out.map widenPair)[i]? = some p → ValidPair b a p) :
    (runConversions b b.tables remaining out).map (·.map widenPair) =
      (b.runConv b.tables remaining (out.map widenPair) c).1 := by
  induction remaining generalizing out c with
  | zero => rfl
  | succ n ih =>
    rw [runConversions, AurmBundle.runConv]
    cases b.convSteps[b.convSteps.size - (n + 1)]? with
    | none => rfl
    | some step =>
      simp only
      rw [conversionStep_eq]
      cases hp : b.convStep b.tables (out.map widenPair) step with
      | mk verdict d =>
        cases verdict with
        | none => rfl
        | some pair =>
          simp only
          have sound : ValidPair b a pair := convStep_sound b ha _ valid step (by rw [hp])
          have push : ((out.push (UInt16.ofNat pair.1, UInt16.ofNat pair.2)).map widenPair) =
              (out.map widenPair).push pair := by
            obtain ⟨_, _, hl, hr, _⟩ := sound
            rw [Array.map_push]
            simp only [widenPair, fitsHandle size hl, fitsHandle size hr]
          have agree := ih (out.push (UInt16.ofNat pair.1, UInt16.ofNat pair.2)) (c.add d)
            (by rw [push]; exact extend valid sound)
          rw [push] at agree
          exact agree

private theorem back?_map {α β : Type} (f : α → β) (xs : Array α) :
    (xs.map f).back? = xs.back?.map f := by
  simp only [Array.back?, Array.size_map, Array.getElem?_map]

@[expose] def conversions (b : AurmBundle) : Option (Nat × Nat) :=
  if isCamArenaNodes b.camNodes then
    (runConversions b b.tables b.convSteps.size #[]).bind fun out =>
      out.back?.map widenPair
  else none

theorem conversions_correct (b : AurmBundle) (size : b.camNodes.size ≤ MAX_CAM_NODES) :
    conversions b = checkAurmConvTape b := by
  rw [checkAurmConvTape_eq_bind]
  unfold conversions
  rw [isCamArenaNodes_eq_isSome]
  cases ha : toCamArena? b.camNodes with
  | none => rfl
  | some a =>
    simp only [Option.isSome_some, ↓reduceIte, Option.bind_some, AurmBundle.replay,
      AurmBundle.replayRun]
    obtain ⟨_, _, sz, _⟩ := toCamArena?_readback ha
    have small : a.size ≤ MAX_CAM_NODES := by rw [sz]; exact size
    have agree := conversions_eq b ha small b.convSteps.size #[] ⟨0, 0⟩
      (by intro i p h; rw [Array.map_empty] at h; simp at h)
    rw [Array.map_empty] at agree
    rw [← agree]
    cases runConversions b b.tables b.convSteps.size #[] with
    | none => rfl
    | some out => simp only [Option.map_some, Option.bind_some, back?_map]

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
    | some _ =>
      obtain ⟨hlt, _⟩ := Array.getElem?_eq_some_iff.mp he
      exact hlt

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
  out.back?.map UInt16.toNat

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
      (UInt32.ofNat b.lobBudget) #[] with
    | none => rfl
    | some out =>
      simp only [guard, ↓reduceIte, Bind.bind, Option.bind_some, Option.map_some, back?_map]
      rfl

end Aurora.MicroKernel.AuroracMicro.C99
end
