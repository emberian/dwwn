module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.Syntax

/-!
# Focalization, normalization and sharing in System D

Reduction, substitution and the stoup judgments are those of the executable
core. The reduction relation below counts β-steps only, excluding η-expansion.
-/

public section

set_option backward.match.sparseCases false

namespace Aurora.Meta.PolarizedMetatheory

open Aurora.Core Aurora.Core.ABT Aurora.Core.Umem Aurora.Core.Syntax

/-! ## 1. Focused cuts and sharing

The stepper, stoup predicates and simultaneous substitutions all come from
Syntax. A unit cut in the producer is the observable work event in the
following traces. No event is charged for copying a value or a suspension.
-/

@[expose] def unitWork : CmdD → Nat
  | .cut .unitVal .unitPos .pos (.lamUnit _) => 1
  | _ => 0

@[expose] def runCuts : Nat → CmdD → CmdD × Nat
  | 0, c => (c, 0)
  | n+1, c =>
    match stepCmdD c with
    | none => (c, 0)
    | some d =>
      let (out, work) := runCuts n d
      (out, unitWork c + work)
termination_by structural n _ => n

theorem runCuts_preserves_typing {Γ Δ : List SysDTy} (n : Nat) {c : CmdD}
    (h : SysDCmdTyped Γ Δ c) : SysDCmdTyped Γ Δ (runCuts n c).1 := by
  induction n generalizing c with
  | zero => exact h
  | succ n ih =>
    rw [runCuts]
    cases hs : stepCmdD c with
    | none => exact h
    | some d => exact ih (stepCmdD_preserves_typing h hs)

theorem cbv_unused_abort_sharp (abort result : Nat) (hne : abort ≠ result) :
    let cmd := CmdD.cut (.mu (.done abort)) .unitPos .pos (.muTilde (.done result))
    SysDCmdTyped [] [] cmd ∧ stepCmdD cmd = some (.done abort) ∧
    stepCmdD cmd ≠ some (.done result) := by
  exact ⟨.cut .unitPos (.actR .done) (.actL .done), rfl,
    fun h => hne (CmdD.done.inj (Option.some.inj h))⟩

theorem cbn_unused_abort_sharp (abort result : Nat) (hne : abort ≠ result) :
    let cmd := CmdD.cut (.mu (.done abort)) .botNeg .neg (.muTilde (.done result))
    SysDCmdTyped [] [] cmd ∧ stepCmdD cmd = some (.done result) ∧
    stepCmdD cmd ≠ some (.done abort) := by
  exact ⟨.cut .botNeg (.actR .done) (.actL .done), rfl,
    fun h => hne (CmdD.done.inj (Option.some.inj h)).symm⟩

/-- Principal shift cuts discharge exactly the bound input or output. -/
theorem shift_cuts (s : SysDPolarity) (A : SysDTy) (v : ProdD) (e : ConsD) (c : CmdD) :
    stepCmdD (.cut (.downVal v) (.downShift s A) .pos (.lamDown c)) =
      some (substVarCmdD 0 v c) ∧
    stepCmdD (.cut (.lamUp c) (.upShift s A) .neg (.upObs e)) =
      some (substCovarCmdD 0 e c) ∧
    stepCmdD (.cut (.liftVal v) (.liftPos s A) s (.lamLiftPos c)) =
      some (substVarCmdD 0 v c) ∧
    stepCmdD (.cut (.lamLift c) (.liftNeg s A) s (.liftObs e)) =
      some (substCovarCmdD 0 e c) :=
  ⟨rfl,rfl,rfl,rfl⟩

@[expose] def costlyUnit (s : SysDPolarity) : ProdD :=
  .mu (.cut .unitVal .unitPos .pos
    (.lamUnit (.cut (.liftVal .unitVal) (.liftPos s .unitPos) s (.covar 0))))

/-- The second read crosses the binder introduced by the first lift. -/
@[expose] def unitClient (s : SysDPolarity) (twice : Bool) (tag : Nat) : CmdD :=
  let A := SysDTy.liftPos s .unitPos
  let body := if twice then
    CmdD.cut (.var 0) A s (.lamLiftPos (.cut (.var 1) A s (.lamLiftPos (.done tag))))
    else .done tag
  .cut (costlyUnit s) A s (.muTilde body)

theorem unitClient_typed (s : SysDPolarity) (twice : Bool) (tag : Nat) :
    SysDCmdTyped [] [] (unitClient s twice tag) := by
  refine .cut (.liftPos .unitPos)
    (.actR (.cut .unitPos .unitR (.unitL
      (.cut (.liftPos .unitPos) (.liftPosR .unitR) (.covarL rfl))))) (.actL ?_)
  cases twice with
  | false => exact .done
  | true =>
    exact .cut (.liftPos .unitPos) (.varR rfl)
      (.liftPosL (.cut (.liftPos .unitPos) (.varR rfl) (.liftPosL .done)))

theorem sysDCmdTyped_witness : SysDCmdTyped [] [] (unitClient .need true 7) :=
  unitClient_typed .need true 7

theorem unitClient_traces (tag : Nat) :
    runCuts 7 (unitClient .need true tag) = (.done tag, 1) ∧
    runCuts 7 (unitClient .neg true tag) = (.done tag, 2) ∧
    runCuts 7 (unitClient .pos true tag) = (.done tag, 1) ∧
    runCuts 7 (unitClient .need false tag) = (.done tag, 0) ∧
    runCuts 7 (unitClient .neg false tag) = (.done tag, 0) ∧
    runCuts 7 (unitClient .pos false tag) = (.done tag, 1) :=
  by
    refine ⟨?_,rfl,rfl,rfl,rfl,rfl⟩
    let A := SysDTy.liftPos .need .unitPos
    let body := CmdD.cut (.var 0) A .need
      (.lamLiftPos (.cut (.var 1) A .need (.lamLiftPos (.done tag))))
    let shared := ProdD.liftVal .unitVal
    let mid := CmdD.cut shared A .need (.muTilde body)
    have demand : heapDemandD (.input 0) body = true := by
      simp [body, heapDemandD, DTarget.atVar]
    have force : stepCmdD (unitClient .need true tag) =
        some (.cut .unitVal .unitPos .pos (.lamUnit mid)) := by
      change stepCmdD (.cut (.mu _) A .need (.muTilde body)) = _
      rw [stepCmdD]
      · simp only [demand, ↓reduceIte]; rfl
      · intro n hn; unfold body at hn; cases hn
    have bind : stepCmdD mid = some (substVarCmdD 0 shared body) := by
      simp [mid, shared, stepCmdD, demand, isVariableD]
    have tailWork : runCuts 5 mid = (.done tag,0) := by
      rw [runCuts, bind]
      rfl
    rw [runCuts, force]
    change ((runCuts 5 mid).1, 0 + (1 + (runCuts 5 mid).2)) = _
    rw [tailWork]
    rfl

/-- Cache one arena handle across a sequence of requests. Both a failed
lookup and a successful one are cached. The counter records cache misses. -/
@[expose] def forceSlot (A : HomoiconicArena) (st : MachineState) (h : CamHandle) :
    Option (Option (BitVec 64)) → List CamHandle → List (Option (BitVec 64)) × Nat
  | _, [] => ([],0)
  | cache, i :: rest =>
    if i = h then
      match cache with
      | none =>
        let x := evalHomoiconicArena st A h
        let r := forceSlot A st h (some x) rest
        (x :: r.1, r.2 + 1)
      | some x =>
        let r := forceSlot A st h (some x) rest
        (x :: r.1, r.2)
    else forceSlot A st h cache rest
termination_by structural _ reads => reads

/-- One advice bit suffices to predict the exact miss count. Cached
answers agree with reevaluating the slot at each demand. -/
theorem cbneed_evaluates_rhs_at_most_once (A : HomoiconicArena) (st : MachineState)
    (h : CamHandle) (reads : List CamHandle) :
    let r := forceSlot A st h none reads
    r.2 ≤ 1 ∧ r.2 = (if h ∈ reads then 1 else 0) ∧
    r.1 = (reads.filter (· == h)).map (evalHomoiconicArena st A) := by
  have hot : ∀ xs : List CamHandle,
      forceSlot A st h (some (evalHomoiconicArena st A h)) xs =
        ((xs.filter (· == h)).map (evalHomoiconicArena st A), 0) := by
    intro xs
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      by_cases hx : x = h
      · subst x; simp [forceSlot, ih]
      · simp [forceSlot, hx, ih, beq_iff_eq]
  induction reads with
  | nil => exact ⟨Nat.zero_le _, by simp [forceSlot], rfl⟩
  | cons x xs ih =>
    by_cases hx : x = h
    · subst x; simp [forceSlot, hot]
    · simpa [forceSlot, hx, Ne.symm hx, beq_iff_eq] using ih

/-- Read the two operands of a real binary arena node. A repeated edge
becomes one shared binder and two linear reads. -/
@[expose] def shareWord (op : BinPrim64) (x : Expr stdAlgSig [] [] (.word 64) .pub) :
    ArenaWordTerm :=
  .letNeed .omega ⟨by decide, by rfl⟩ .nil x
    (.ret (Nat.le_refl 0)
      (.bvBin (binPrim64ToBvBinOp op)
        (.cons (g₁ := .lin) (g₂ := .lin) (by decide) (by decide) .nil)
        (.deltaVar (.here (by decide) rfl .nil))
        (.deltaVar (.here (by decide) rfl .nil))))

theorem shared_arena_cut (op : BinPrim64) (w : UInt64) (st : MachineState) :
    let A : HomoiconicArena :=
      { nodes := #[.opNode (.kernel (.Prim64 (.lit w))) [] 1 false,
                   .opNode (.kernel (.Prim64 (.bin op))) [(0,0),(0,0)] 1 false]
        summaries := #[], digests := #[] }
    let h := CamHandle.ofNat 0
    let t := shareWord op (.litWord w.toBitVec .nil)
    let v := evalBvBin (binPrim64ToBvBinOp op) w.toBitVec w.toBitVec
    forceSlot A st h none [h,h] = ([some w.toBitVec, some w.toBitVec], 1) ∧
    forceSlot A st h none [] = ([],0) ∧
    evalHomoiconicArena st A (CamHandle.ofNat 1) = some v ∧
    (evalSem .nil .nil st t).1 = .ok v st ∧ (costStaticCircuit t).committedCells = 0 := by
  intro A h t v
  refine ⟨?_,rfl,?_,rfl,rfl⟩
  · simp only [forceSlot, ↓reduceIte]
    rfl
  · rfl

/-- Each finite prefix of reduction is certified in core's βη judgment.
The command may still contain a cut when fuel runs out. -/
theorem runCuts_beta (n : Nat) (c : CmdD) : SysDBetaEta c (runCuts n c).1 := by
  induction n generalizing c with
  | zero => exact .refl
  | succ n ih =>
    rw [runCuts]
    cases hs : stepCmdD c with
    | none => exact .refl
    | some d =>
      refine .beta (by rw [hs]; rfl) ?_
      rw [Option.get_of_eq_some _ hs]
      exact ih d

/-- Once a normal form is reached, more fuel cannot change the
observation or charge more work. -/
theorem runCuts_stable (n m : Nat) (c : CmdD) (h : stepCmdD (runCuts n c).1 = none) :
    runCuts (n + m) c = runCuts n c := by
  induction n generalizing c with
  | zero =>
    change stepCmdD c = none at h
    rw [Nat.zero_add]
    cases m with
    | zero => rfl
    | succ m => simp only [runCuts, h]
  | succ n ih =>
    rw [Nat.succ_add, runCuts, runCuts]
    rw [runCuts] at h
    cases hs : stepCmdD c with
    | none => rfl
    | some d =>
      rw [hs] at h
      simp only [ih d h]


/-- Let' and Skip for one binding. Skip fails on a demanded read.
The count is the number of RHS evaluations, excluding client work. -/
@[expose] def withAdvice (A : HomoiconicArena) (st : MachineState)
    (h : CamHandle) (reads : List CamHandle) (advice : Bool) :
    Option (List (Option (BitVec 64)) × Nat) :=
  if advice then
    let value := evalHomoiconicArena st A h
    some ((reads.filter (· == h)).map (fun _ => value), 1)
  else if h ∈ reads then none else some ([],0)

theorem clairvoyant_minimal (A : HomoiconicArena) (st : MachineState)
    (h : CamHandle) (reads : List CamHandle) :
    let r := forceSlot A st h none reads
    withAdvice A st h reads (decide (h ∈ reads)) = some r ∧
    ∀ bit values cost, withAdvice A st h reads bit = some (values,cost) →
      r.1 = values ∧ r.2 ≤ cost := by
  intro r
  obtain ⟨hb,hc,hv⟩ := cbneed_evaluates_rhs_at_most_once A st h reads
  have hmap : (reads.filter (· == h)).map (evalHomoiconicArena st A) =
      (reads.filter (· == h)).map (fun _ => evalHomoiconicArena st A h) := by
    apply List.map_congr_left
    intro i hi
    exact congrArg _ (beq_iff_eq.mp (List.mem_filter.mp hi).2)
  have hot : withAdvice A st h reads true = some (r.1,1) := by
    change some _ = _
    rw [← hmap, ← hv]
  have cold (hn : h ∉ reads) : r = ([],0) := by
    have hf : reads.filter (· == h) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro i hi
      have hn' : i ≠ h := fun hi' => hn (hi' ▸ hi)
      simp [beq_iff_eq, hn']
    exact Prod.ext (by rw [hv,hf]; rfl) (by rw [hc,ite_eq_right hn])
  constructor
  · by_cases hn : h ∈ reads
    · simp only [decide_eq_true hn, hot]
      exact congrArg some (Prod.ext rfl (hc.trans (ite_eq_left hn)).symm)
    · simp [withAdvice,hn,cold hn]
  · intro bit values cost he
    cases bit with
    | true => rw [hot] at he; cases he; exact ⟨rfl,hb⟩
    | false =>
      by_cases hn : h ∈ reads
      · simp [withAdvice,hn] at he
      · simp [withAdvice,hn] at he
        rw [cold hn, ← he.1, ← he.2]
        exact ⟨rfl,Nat.le_refl _⟩

/-! ## From typed stoups to canonical observations -/

/-- Finite reduction under the executable strategy, including heap steps. -/
inductive StepsD : CmdD → CmdD → Prop where
  | refl {c} : StepsD c c
  | step {c d e} : stepCmdD c = some d → StepsD d e → StepsD c e

theorem StepsD.single {c d} (h : stepCmdD c = some d) : StepsD c d :=
  .step h .refl

theorem StepsD.trans {c d e} (h : StepsD c d) (k : StepsD d e) : StepsD c e := by
  induction h with
  | refl => exact k
  | step hs _ ih => exact .step hs (ih k)

theorem StepsD.typed {Γ Δ c d} (steps : StepsD c d) (h : SysDCmdTyped Γ Δ c) :
    SysDCmdTyped Γ Δ d := by
  induction steps with
  | refl => exact h
  | step hs _ ih => exact ih (stepCmdD_preserves_typing h hs)

theorem StepsD.beta {c d} (steps : StepsD c d) : SysDBetaEta c d := by
  induction steps with
  | refl => exact .refl
  | step hs _ ih =>
    refine .beta (by rw [hs]; rfl) ?_
    rw [Option.get_of_eq_some _ hs]
    exact ih

/-- The focused rules are admissible precisely at the two stoup tests.
The two tests can both fail at a suspended call-by-need cut. -/
inductive IsFocalizedD : CmdD → Prop where
  | done {n} : IsFocalizedD (.done n)
  | cut {Γ Δ v A s e} : SysDTyKinded A s →
      SysDProdTyped Γ Δ false v A → SysDConsTyped Γ Δ false e A →
      (isStoupValue s v = true ↔ SysDProdTyped Γ Δ true v A) →
      (isStoupCovalue s e = true ↔ SysDConsTyped Γ Δ true e A) →
      IsFocalizedD (.cut v A s e)

theorem sysD_focalization {Γ Δ c} (h : SysDCmdTyped Γ Δ c) : IsFocalizedD c := by
  cases h with
  | done => exact .done
  | cut hk hv he =>
    exact .cut hk hv he ⟨hv.blurR hk, fun p => p.stoup hk⟩ ⟨he.blurL hk, fun p => p.stoup hk⟩

/-- Forgetting the stoup tests recovers the original typing judgment
in some context, so a focalized command cannot include an ill-kinded cut. -/
theorem focalized_iff_typable (c : CmdD) :
    IsFocalizedD c ↔ ∃ Γ Δ, SysDCmdTyped Γ Δ c := by
  constructor
  · intro h
    cases h with
    | done => exact ⟨[], [], .done⟩
    | cut kind prod cons _ _ => exact ⟨_, _, .cut kind prod cons⟩
  · rintro ⟨_, _, h⟩
    exact sysD_focalization h

theorem IsFocalizedD.step {c d : CmdD} (h : IsFocalizedD c)
    (hs : stepCmdD c = some d) : IsFocalizedD d := by
  obtain ⟨_, _, typed⟩ := (focalized_iff_typable c).mp h
  exact sysD_focalization (stepCmdD_preserves_typing typed hs)

/-- A closed cut-free command is a terminal observation. Open commands may
also stop at a free name, as witnessed by `SysDNeedAt`. -/
@[expose] def CutFreeD (c : CmdD) : Prop := ∃ n, c = .done n

theorem cutFreeD_iff {c} (h : SysDCmdTyped [] [] c) : CutFreeD c ↔ stepCmdD c = none := by
  constructor
  · rintro ⟨_, rfl⟩; rfl
  · intro stop
    rcases sysDCmd_progress_closed h with ⟨_, hs⟩ | done
    · rw [stop] at hs; cases hs
    · exact done

/-- Local peaks close in zero further steps, preserving the identical
contexts, stoup characterization and result. -/
theorem sysD_local_confluence {Γ Δ c d e} (h : SysDCmdTyped Γ Δ c)
    (hd : stepCmdD c = some d) (he : stepCmdD c = some e) :
    d = e ∧ SysDCmdTyped Γ Δ d ∧ IsFocalizedD d :=
  let ht := stepCmdD_preserves_typing h hd
  ⟨stepCmdD_deterministic hd he, ht, sysD_focalization ht⟩

/-- Arbitrary finite branches are comparable, even without termination. -/
theorem StepsD.comparable {c d e} (hd : StepsD c d) (he : StepsD c e) :
    StepsD d e ∨ StepsD e d := by
  induction hd with
  | refl => exact .inl he
  | step hs ht ih =>
    cases he with
    | refl => exact .inr (.step hs ht)
    | step hs' ht' =>
      cases stepCmdD_deterministic hs hs'
      exact ih ht'

theorem sysD_confluence {Γ Δ c d e} (h : SysDCmdTyped Γ Δ c)
    (hd : StepsD c d) (he : StepsD c e) :
    ∃ f, StepsD d f ∧ StepsD e f ∧ SysDCmdTyped Γ Δ f ∧ IsFocalizedD f := by
  cases hd.comparable he with
  | inl k => exact ⟨e, k, .refl, he.typed h, sysD_focalization (he.typed h)⟩
  | inr k => exact ⟨d, .refl, k, hd.typed h, sysD_focalization (hd.typed h)⟩

theorem StepsD.of_cutFree {c d} (steps : StepsD c d) (h : CutFreeD c) : c = d := by
  obtain ⟨_, rfl⟩ := h
  cases steps with
  | refl => rfl
  | step hs => cases hs

theorem StepsD.unique {c d e} (hd : StepsD c d) (he : StepsD c e)
    (nd : CutFreeD d) (ne : CutFreeD e) : d = e :=
  (hd.comparable he).elim (fun k => k.of_cutFree nd) (fun k => (k.of_cutFree ne).symm)

/-- The Lafont overlap has two ordinary orientations. The lazy disciplines
can instead suspend the binder while reducing its body. On a terminal
body the unused suspension is collected. -/
theorem lafont_critical_pair (A : SysDTy) (c d : CmdD) :
    stepCmdD (.cut (.mu c) A .pos (.muTilde d)) =
      some (substCovarCmdD 0 (.muTilde d) c) ∧
    stepCmdD (.cut (.mu c) A .neg (.muTilde d)) =
      some (substVarCmdD 0 (.mu c) d) ∧
    stepCmdD (.cut (.mu c) A .need (.muTilde d)) =
      (if heapDemandD (.input 0) d then some (substCovarCmdD 0 (.muTilde d) c)
       else match d with
         | .done n => some (.done n)
         | .cut .. => (stepCmdD d).map fun d' => .cut (.mu c) A .need (.muTilde d')) ∧
    stepCmdD (.cut (.mu c) A .coneed (.muTilde d)) =
      (if heapDemandD (.output 0) c then some (substVarCmdD 0 (.mu c) d)
       else match c with
         | .done n => some (.done n)
         | .cut .. => (stepCmdD c).map fun c' => .cut (.mu c') A .coneed (.muTilde d)) :=
  ⟨rfl, rfl, by cases d <;> rfl, by cases c <;> rfl⟩

/-- On a demand, βµ plugs the suspended consumer into the producer.
There is no βµ̃ that could copy the unevaluated producer across reads. -/
theorem need_focus {Γ Δ c d A}
    (h : SysDCmdTyped Γ Δ (.cut (.mu c) A .need (.muTilde d)))
    (demand : heapDemandD (.input 0) d = true) :
    SysDConsTyped Γ Δ true (.muTilde d) A ∧
    ¬ SysDProdTyped Γ Δ true (.mu c) A ∧
    stepCmdD (.cut (.mu c) A .need (.muTilde d)) =
      some (substCovarCmdD 0 (.muTilde d) c) := by
  obtain ⟨hk, _, he⟩ := h.invert
  refine ⟨he.blurL hk demand, fun hv => ?_, ?_⟩
  · cases hv.stoup hk
  · rw [(lafont_critical_pair A c d).2.2.1, ite_eq_left demand]

theorem runCuts_steps (n : Nat) (c : CmdD) : StepsD c (runCuts n c).1 := by
  induction n generalizing c with
  | zero => exact .refl
  | succ n ih =>
    rw [runCuts]
    cases hs : stepCmdD c with
    | none => exact .refl
    | some d => exact .step hs (ih d)

theorem StepsD.realize {c d} (h : StepsD c d) : ∃ n, (runCuts n c).1 = d := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | step hs _ ih =>
    obtain ⟨n, e⟩ := ih
    refine ⟨n+1, ?_⟩
    rw [runCuts, hs]
    exact e
/-- Any number of observable unit eliminations preceding a return. -/
@[expose] def workD : Nat → CmdD → CmdD
  | 0, c => c
  | n+1, c => .cut .unitVal .unitPos .pos (.lamUnit (workD n c))
termination_by structural n _ => n

theorem workD_typed {Γ Δ c} (h : SysDCmdTyped Γ Δ c) (n : Nat) :
    SysDCmdTyped Γ Δ (workD n c) := by
  induction n with
  | zero => exact h
  | succ _ ih => exact .cut .unitPos .unitR (.unitL ih)

theorem workD_sub (n : Nat) (σ : DSub) (c : CmdD) :
    substCmdD σ (workD n c) = workD n (substCmdD σ c) := by
  induction n with
  | zero => rfl
  | succ _ ih =>
    exact congrArg (fun d => CmdD.cut .unitVal .unitPos .pos (.lamUnit d)) ih


/-! ## A syntactic bound for non-looping control

Shift values and co-values contain no command. Consequently contracting
a principal cut can duplicate data of arbitrary size without duplicating
control. Each constructor of `ShiftSpineD` adds one frame, except for the
suspended μ/μ̃ overlap, which reserves two plus the cost of the suspended
work. The index bounds the number of control steps independently of the
size of the substituted tree. No constructor appeals to reduction,
accessibility, a fuel test, or a normal-form witness. -/

inductive ShiftValueD : ProdD → Prop where
  | var {i} : ShiftValueD (.var i)
  | unit : ShiftValueD .unitVal
  | down {v} : ShiftValueD v → ShiftValueD (.downVal v)
  | lift {v} : ShiftValueD v → ShiftValueD (.liftVal v)

inductive ShiftCovalueD : ConsD → Prop where
  | covar {i} : ShiftCovalueD (.covar i)
  | bot : ShiftCovalueD .botObs
  | up {e} : ShiftCovalueD e → ShiftCovalueD (.upObs e)
  | lift {e} : ShiftCovalueD e → ShiftCovalueD (.liftObs e)

/-- Each input/output binder may have any number of occurrences, including
under further shifts and binders. Activation against data is allowed in
all four disciplines. A delayed return to the bound covariable permits
both forcing and the heap-compatibility step of call by need. -/
inductive ShiftSpineD : CmdD → Nat → Prop where
  | done {i n} : ShiftSpineD (.done i) n
  | unit {v c n} : ShiftValueD v → ShiftSpineD c n →
      ShiftSpineD (.cut v .unitPos .pos (.lamUnit c)) (n+1)
  | bot {e c n} : ShiftCovalueD e → ShiftSpineD c n →
      ShiftSpineD (.cut (.lamBot c) .botNeg .neg e) (n+1)
  | down {v A s c n} : ShiftValueD v → ShiftSpineD c n →
      ShiftSpineD (.cut v (.downShift s A) .pos (.lamDown c)) (n+1)
  | up {e A s c n} : ShiftCovalueD e → ShiftSpineD c n →
      ShiftSpineD (.cut (.lamUp c) (.upShift s A) .neg e) (n+1)
  | liftPos {v A s c n} : ShiftValueD v → ShiftSpineD c n →
      ShiftSpineD (.cut v (.liftPos s A) s (.lamLiftPos c)) (n+1)
  | liftNeg {e A s c n} : ShiftCovalueD e → ShiftSpineD c n →
      ShiftSpineD (.cut (.lamLift c) (.liftNeg s A) s e) (n+1)
  | mu {e A s c n} : ShiftCovalueD e → ShiftSpineD c n →
      ShiftSpineD (.cut (.mu c) A s e) (n+1)
  | bind {v A s c n} : ShiftValueD v → ShiftSpineD c n →
      ShiftSpineD (.cut v A s (.muTilde c)) (n+1)
  | suspend {v A c n} (work : Nat) : ShiftValueD v → ShiftSpineD c n →
      ShiftSpineD (.cut (.mu (workD work (.cut v A .need (.covar 0)))) A .need (.muTilde c)) (work+(n+2))

private theorem ShiftValueD.ren {v} (h : ShiftValueD v) (r q : Nat → Nat) :
    ShiftValueD (renProdD r q v) := by
  induction h with
  | var => exact .var
  | unit => exact .unit
  | down _ ih => exact .down ih
  | lift _ ih => exact .lift ih

private theorem ShiftCovalueD.ren {e} (h : ShiftCovalueD e) (r q : Nat → Nat) :
    ShiftCovalueD (renConsD r q e) := by
  induction h with
  | covar => exact .covar
  | bot => exact .bot
  | up _ ih => exact .up ih
  | lift _ ih => exact .lift ih

private def PassiveSubD (σ : DSub) : Prop :=
  (∀ i, ShiftValueD (σ.var i)) ∧ ∀ i, ShiftCovalueD (σ.covar i)

private theorem PassiveSubD.underVar {σ} (h : PassiveSubD σ) : PassiveSubD σ.left :=
  ⟨fun | 0 => .var | i+1 => (h.1 i).ren Nat.succ id, fun i => (h.2 i).ren Nat.succ id⟩

private theorem PassiveSubD.underCovar {σ} (h : PassiveSubD σ) : PassiveSubD σ.right :=
  ⟨fun i => (h.1 i).ren id Nat.succ, fun | 0 => .covar | i+1 => (h.2 i).ren id Nat.succ⟩

private theorem ShiftValueD.sub {v σ} (h : ShiftValueD v) (k : PassiveSubD σ) :
    ShiftValueD (substProdD σ v) := by
  induction h with
  | var => exact k.1 _
  | unit => exact .unit
  | down _ ih => exact .down ih
  | lift _ ih => exact .lift ih

private theorem ShiftCovalueD.sub {e σ} (h : ShiftCovalueD e) (k : PassiveSubD σ) :
    ShiftCovalueD (substConsD σ e) := by
  induction h with
  | covar => exact k.2 _
  | bot => exact .bot
  | up _ ih => exact .up ih
  | lift _ ih => exact .lift ih

private theorem ShiftSpineD.sub {c n σ} (h : ShiftSpineD c n) (k : PassiveSubD σ) :
    ShiftSpineD (substCmdD σ c) n := by
  induction h generalizing σ with
  | done => exact .done
  | unit hv _ ih => exact .unit (hv.sub k) (ih k)
  | bot he _ ih => exact .bot (he.sub k) (ih k)
  | down hv _ ih => exact .down (hv.sub k) (ih k.underVar)
  | up he _ ih => exact .up (he.sub k) (ih k.underCovar)
  | liftPos hv _ ih => exact .liftPos (hv.sub k) (ih k.underVar)
  | liftNeg he _ ih => exact .liftNeg (he.sub k) (ih k.underCovar)
  | mu he _ ih => exact .mu (he.sub k) (ih k.underCovar)
  | bind hv _ ih => exact .bind (hv.sub k) (ih k.underVar)
  | suspend work hv _ ih =>
    rw [substCmdD, substProdD, workD_sub]
    exact .suspend work (hv.sub k.underCovar) (ih k.underVar)

theorem ShiftSpineD.substVar {c n v} (h : ShiftSpineD c n) (k : ShiftValueD v) :
    ShiftSpineD (substVarCmdD 0 v c) n :=
  h.sub (σ := .singleVar 0 v) ⟨fun | 0 => k | _+1 => .var, fun _ => .covar⟩

theorem ShiftSpineD.substCovar {c n e} (h : ShiftSpineD c n) (k : ShiftCovalueD e) :
    ShiftSpineD (substCovarCmdD 0 e c) n :=
  h.sub (σ := .singleCovar 0 e) ⟨fun _ => .var, fun | 0 => k | _+1 => .covar⟩

private theorem ShiftValueD.ignoreCovar {v} (h : ShiftValueD v) (e : ConsD) :
    substProdD (.singleCovar 0 e) v = v := by
  induction h with
  | var | unit => rfl
  | down _ ih => exact congrArg ProdD.downVal ih
  | lift _ ih => exact congrArg ProdD.liftVal ih

private theorem ShiftCovalueD.activate {e c A s} (he : ShiftCovalueD e) :
    stepCmdD (.cut (.mu c) A s e) =
      (if s = .coneed then
        if heapDemandD (.output 0) c then
          if isCovariableD e then none else some (substCovarCmdD 0 e c)
        else match c with
          | .done n => some (.done n)
          | .cut .. => (stepCmdD c).map fun c' => .cut (.mu c') A s e
      else some (substCovarCmdD 0 e c)) := by
  cases he <;> cases c <;> rfl

private theorem ShiftValueD.activate {v c A s} (hv : ShiftValueD v) :
    stepCmdD (.cut v A s (.muTilde c)) =
      (if s = .need then
        if heapDemandD (.input 0) c then
          if isVariableD v then none else some (substVarCmdD 0 v c)
        else match c with
          | .done n => some (.done n)
          | .cut .. => (stepCmdD c).map fun c' => .cut v A s (.muTilde c')
      else some (substVarCmdD 0 v c)) := by
  cases hv <;> cases c <;> rfl

theorem ShiftSpineD.work {c n} (count : Nat) (h : ShiftSpineD c n) :
    ShiftSpineD (workD count c) (count+n) := by
  induction count with
  | zero => rw [Nat.zero_add]; exact h
  | succ count ih =>
    rw [Nat.succ_add]
    exact .unit .unit ih

/-- Substitution may grow the tree, but even a step below a delayed
binding consumes a frame of the spine. -/
theorem ShiftSpineD.descend {c n d} (h : ShiftSpineD c n) (hs : stepCmdD c = some d) :
    ∃ m, n = m+1 ∧ ShiftSpineD d m := by
  induction h generalizing d with
  | done => cases hs
  | unit hv hc _ =>
    refine ⟨_, rfl, ?_⟩
    cases hv <;> cases hs
    exact hc
  | bot he hc _ =>
    refine ⟨_, rfl, ?_⟩
    cases he <;> cases hs
    exact hc
  | down hv hc _ | liftPos hv hc _ =>
    refine ⟨_, rfl, ?_⟩
    cases hv <;> cases hs
    exact hc.substVar (by assumption)
  | up he hc _ | liftNeg he hc _ =>
    refine ⟨_, rfl, ?_⟩
    cases he <;> cases hs
    exact hc.substCovar (by assumption)
  | mu he hc ih =>
    refine ⟨_, rfl, ?_⟩
    rw [he.activate] at hs
    split at hs
    · split at hs
      · split at hs <;> cases hs
        exact hc.substCovar he
      · split at hs
        · cases hs; exact .done
        · obtain ⟨_, hstep, rfl⟩ := Option.map_eq_some_iff.mp hs
          obtain ⟨_, rfl, h'⟩ := ih hstep
          exact .mu he h'
    · cases hs; exact hc.substCovar he
  | bind hv hc ih =>
    refine ⟨_, rfl, ?_⟩
    rw [hv.activate] at hs
    split at hs
    · split at hs
      · split at hs <;> cases hs
        exact hc.substVar hv
      · split at hs
        · cases hs; exact .done
        · obtain ⟨_, hstep, rfl⟩ := Option.map_eq_some_iff.mp hs
          obtain ⟨_, rfl, h'⟩ := ih hstep
          exact .bind hv h'
    · cases hs; exact hc.substVar hv
  | suspend work hv hc ih =>
    refine ⟨_, rfl, ?_⟩
    rw [(lafont_critical_pair _ _ _).2.2.1] at hs
    split at hs
    · cases hs
      unfold substCovarCmdD
      rw [workD_sub, substCmdD, hv.ignoreCovar]
      exact ShiftSpineD.work work (.bind hv hc)
    · split at hs
      · cases hs; exact .done
      · obtain ⟨_, hstep, rfl⟩ := Option.map_eq_some_iff.mp hs
        obtain ⟨_, rfl, h'⟩ := ih hstep
        exact .suspend work hv h'

/-- Reduction of a typed, closed, non-looping shift spine produces the
unique terminal normal form in at most its control depth many steps. -/
theorem sysD_cut_elimination {c n} (ht : SysDCmdTyped [] [] c) (bound : ShiftSpineD c n) :
    StepsD c (runCuts n c).1 ∧ CutFreeD (runCuts n c).1 ∧
    SysDCmdTyped [] [] (runCuts n c).1 ∧ IsFocalizedD (runCuts n c).1 ∧
    ∀ d, StepsD c d → CutFreeD d → d = (runCuts n c).1 := by
  have result : StepsD c (runCuts n c).1 ∧ CutFreeD (runCuts n c).1 := by
    induction n generalizing c with
    | zero =>
      refine ⟨.refl, (cutFreeD_iff ht).mpr ?_⟩
      cases hs : stepCmdD c with
      | none => rfl
      | some d => obtain ⟨_, h, _⟩ := bound.descend hs; cases h
    | succ n ih =>
      rw [runCuts]
      cases hs : stepCmdD c with
      | none => exact ⟨.refl, (cutFreeD_iff ht).mpr hs⟩
      | some d =>
        obtain ⟨m, eq, hd⟩ := bound.descend hs
        cases Nat.succ.inj eq
        obtain ⟨steps, nf⟩ := ih (stepCmdD_preserves_typing ht hs) hd
        exact ⟨.step hs steps, nf⟩
  have typed := result.1.typed ht
  exact ⟨result.1, result.2, typed, sysD_focalization typed,
    fun _ hs nf => hs.unique result.1 nf result.2⟩

/-! ## Demand under arbitrary continuations

Track an individual delayed binder through heap steps. This distinguishes
entry to its producer from work in the client, including later calls to
a returned function. No occurrence bound is imposed on either name. -/

/-- Every prefix is either still waiting, discarded without entering the
producer, or a prefix after a single transfer to the producer with the
entire demanding continuation. Until then only the client can change. -/
theorem need_prefix (A : SysDTy) (c d : CmdD) (n : Nat) :
    let out := (runCuts n (.cut (.mu c) A .need (.muTilde d))).1
    ∃ b, StepsD d b ∧
      (out = .cut (.mu c) A .need (.muTilde b) ∨
       (CutFreeD b ∧ out = b) ∨
       (heapDemandD (.input 0) b = true ∧ StepsD (substCovarCmdD 0 (.muTilde b) c) out)) := by
  induction n generalizing d with
  | zero => exact ⟨d, .refl, .inl rfl⟩
  | succ n ih =>
    dsimp only
    rw [runCuts, (lafont_critical_pair _ _ _).2.2.1]
    cases demand : heapDemandD (.input 0) d with
    | true =>
      rw [ite_eq_left rfl]
      refine ⟨d, .refl, .inr (.inr ⟨demand, ?_⟩)⟩
      exact runCuts_steps n _
    | false =>
      rw [ite_eq_right (show false ≠ true by decide)]
      cases d with
      | done i =>
        refine ⟨.done i, .refl, .inr (.inl ⟨⟨i, rfl⟩, ?_⟩)⟩
        cases n <;> rfl
      | cut v B s e =>
        dsimp only
        cases hs : stepCmdD (.cut v B s e) with
        | none => exact ⟨_, .refl, .inl rfl⟩
        | some d' =>
          obtain ⟨b, steps, h⟩ := ih d'
          exact ⟨b, .step hs steps, h⟩

private theorem workD_run (n fuel : Nat) (c : CmdD) :
    runCuts (n + fuel) (workD n c) = ((runCuts fuel c).1, n + (runCuts fuel c).2) := by
  induction n with
  | zero => simp only [Nat.zero_add, workD]
  | succ n ih =>
    rw [Nat.succ_add]
    change ((runCuts (n + fuel) (workD n c)).1, 1 + (runCuts (n + fuel) (workD n c)).2) = _
    rw [ih]
    simp only [Nat.succ_add, Nat.zero_add]

/-- The producer incurs precisely its own work once. The unreduced client
may use its newly installed value arbitrarily many times. Its further cost
is exactly that of running the value-substituted client alone. -/
theorem need_shared_once (A : SysDTy) (d : CmdD) (work fuel : Nat) (v : ProdD)
    (hv : ShiftValueD v) (value : isVariableD v = false)
    (demand : heapDemandD (.input 0) d = true) :
    runCuts (work + (fuel + 1) + 1)
      (.cut (.mu (workD work (.cut v A .need (.covar 0)))) A .need (.muTilde d)) =
      let residual := runCuts fuel (substVarCmdD 0 v d)
      (residual.1, work + residual.2) := by
  let mid := CmdD.cut v A .need (.muTilde d)
  have enter : stepCmdD (.cut (.mu (workD work (.cut v A .need (.covar 0))))
      A .need (.muTilde d)) = some (workD work mid) := by
    rw [(lafont_critical_pair _ _ _).2.2.1, ite_eq_left demand]
    unfold substCovarCmdD
    rw [workD_sub, substCmdD, hv.ignoreCovar]
    rfl
  have bind : stepCmdD mid = some (substVarCmdD 0 v d) := by
    unfold mid
    rw [hv.activate, ite_eq_left rfl, ite_eq_left demand, value]
    rfl
  rw [runCuts, enter]
  change ((runCuts (work + (fuel + 1)) (workD work mid)).1,
    0 + (runCuts (work + (fuel + 1)) (workD work mid)).2) = _
  rw [workD_run, runCuts, bind]
  cases hv <;> simp only [Nat.zero_add, mid, unitWork]

private theorem runCuts_mu_step {c A d b} (n : Nat)
    (h : stepCmdD (.cut (.mu c) A .need (.muTilde d)) = some b) :
    runCuts (n+1) (.cut (.mu c) A .need (.muTilde d)) = runCuts n b := by
  rw [runCuts, h]
  change ((runCuts n b).1, 0 + (runCuts n b).2) = _
  rw [Nat.zero_add]

/-- Mark entry to the producer by prefixing it with `w` observable work
events. A demanded binder runs the whole marker exactly once, including
when the remaining run ends in a nonterminal observation. -/
theorem need_mu_demanded (A : SysDTy) (c d : CmdD) (w n : Nat)
    (demand : heapDemandD (.input 0) d = true) :
    let plain := runCuts (n+1) (.cut (.mu c) A .need (.muTilde d))
    runCuts (n+1+w) (.cut (.mu (workD w c)) A .need (.muTilde d)) =
      (plain.1, plain.2 + w) := by
  dsimp only
  have step (x : CmdD) : stepCmdD (.cut (.mu x) A .need (.muTilde d)) =
      some (substCovarCmdD 0 (.muTilde d) x) := by
    rw [(lafont_critical_pair _ _ _).2.2.1, ite_eq_left demand]
  rw [Nat.add_comm (n+1) w, ← Nat.add_assoc,
    runCuts_mu_step _ (step (workD w c)), runCuts_mu_step _ (step c)]
  unfold substCovarCmdD
  rw [workD_sub, workD_run, Nat.add_comm w]

/-- Every terminating execution replays with the same observation,
charging either zero extra work or one whole marker. The producer and
the continuation may use either bound name arbitrarily often. -/
theorem need_mu_at_most_once (A : SysDTy) (c d : CmdD) (w n : Nat)
    (stop : CutFreeD (runCuts n (.cut (.mu c) A .need (.muTilde d))).1) :
    let plain := runCuts n (.cut (.mu c) A .need (.muTilde d))
    ∃ pad, (pad = 0 ∨ pad = w) ∧
      runCuts (n+pad) (.cut (.mu (workD w c)) A .need (.muTilde d)) =
        (plain.1, plain.2 + pad) := by
  induction n generalizing d with
  | zero => obtain ⟨_, h⟩ := stop; cases h
  | succ n ih =>
    dsimp only
    cases demand : heapDemandD (.input 0) d with
    | true =>
      exact ⟨w, .inr rfl, need_mu_demanded A c d w n demand⟩
    | false =>
      cases d with
      | done i =>
        refine ⟨0, .inl rfl, ?_⟩
        cases n <;> rfl
      | cut v B s e =>
        have delay (x : CmdD) :
            stepCmdD (.cut (.mu x) A .need (.muTilde (.cut v B s e))) =
              (stepCmdD (.cut v B s e)).map fun b => .cut (.mu x) A .need (.muTilde b) := by
          rw [(lafont_critical_pair _ _ _).2.2.1, demand]
          rfl
        cases hs : stepCmdD (.cut v B s e) with
        | none =>
          rw [runCuts, delay, hs] at stop
          obtain ⟨_, h⟩ := stop
          cases h
        | some b =>
          have step (x : CmdD) :
              stepCmdD (.cut (.mu x) A .need (.muTilde (.cut v B s e))) =
                some (.cut (.mu x) A .need (.muTilde b)) := by
            rw [delay, hs]; rfl
          rw [runCuts_mu_step _ (step c)] at stop
          obtain ⟨pad, hp, trace⟩ := ih b stop
          refine ⟨pad, hp, ?_⟩
          rw [Nat.succ_add, runCuts_mu_step _ (step (workD w c)), runCuts_mu_step _ (step c)]
          exact trace

/-! ## Arbitrary use counts

Every observation introduces another variable. The following consumer
therefore reads the same binding at increasing de Bruijn indices. -/

@[expose] def readLiftsD (k : CmdD) : Nat → Nat → CmdD
  | 0, _ => k
  | n+1, i => .cut (.var i) (.liftPos .need .unitPos) .need
      (.lamLiftPos (readLiftsD k n (i+1)))
termination_by structural n _ => n

theorem readLiftsD_typed {Γ Δ : List SysDTy} {i : Nat} (k : CmdD) (n : Nat)
    (typed : ∀ Γ Δ, SysDCmdTyped Γ Δ k)
    (lookup : Γ[i]? = some (SysDTy.liftPos .need .unitPos)) :
    SysDCmdTyped Γ Δ (readLiftsD k n i) := by
  induction n generalizing Γ i with
  | zero => exact typed _ _
  | succ n ih =>
    exact .cut (.liftPos .unitPos) (.varR lookup)
      (.liftPosL (ih (Γ := .unitPos :: Γ) (i := i+1) lookup))

theorem readLiftsD_spine (k : CmdD) (n i : Nat) {m : Nat} (h : ShiftSpineD k m) :
    ShiftSpineD (readLiftsD k n i) (m+n) := by
  induction n generalizing i with
  | zero => exact h
  | succ n ih => exact .liftPos .var (ih _)

@[expose] def installedD (k : CmdD) : Nat → CmdD
  | 0 => k
  | n+1 => .cut (.liftVal .unitVal) (.liftPos .need .unitPos) .need
      (.lamLiftPos (installedD k n))
termination_by structural n => n

theorem readLiftsD_install (k : CmdD) (n : Nat) (closed : ∀ σ, substCmdD σ k = k)
    {i : Nat} {σ : DSub}
    (lookup : σ.var i = .liftVal .unitVal) :
    substCmdD σ (readLiftsD k n i) = installedD k n := by
  induction n generalizing i σ with
  | zero => exact closed σ
  | succ n ih =>
    have next : σ.left.var (i+1) = .liftVal .unitVal :=
      congrArg (renProdD Nat.succ id) lookup
    rw [readLiftsD, substCmdD, substProdD, lookup, substConsD, ih next]
    rfl

theorem installedD_sub (k : CmdD) (n : Nat) (closed : ∀ σ, substCmdD σ k = k) (σ : DSub) :
    substCmdD σ (installedD k n) = installedD k n := by
  induction n generalizing σ with
  | zero => exact closed σ
  | succ n ih =>
    rw [installedD, substCmdD, substConsD, ih]
    rfl

theorem installedD_run (k : CmdD) (n fuel : Nat) (closed : ∀ σ, substCmdD σ k = k) :
    runCuts (fuel+n) (installedD k n) = runCuts fuel k := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let c := substVarCmdD 0 .unitVal (installedD k n)
    change ((runCuts (fuel+n) c).1, 0 + (runCuts (fuel+n) c).2) = _
    unfold c substVarCmdD
    rw [installedD_sub _ _ closed, ih, Nat.zero_add]

@[expose] def sharedClientD (work reads tag : Nat) : CmdD :=
  let A := SysDTy.liftPos .need .unitPos
  .cut (.mu (workD work (.cut (.liftVal .unitVal) A .need (.covar 0))))
    A .need (.muTilde (readLiftsD (.done tag) reads 0))

theorem sharedClientD_typed (work reads tag : Nat) :
    SysDCmdTyped [] [] (sharedClientD work reads tag) :=
  .cut (.liftPos .unitPos)
    (.actR (workD_typed (.cut (.liftPos .unitPos) (.liftPosR .unitR) (.covarL rfl)) work))
    (.actL (readLiftsD_typed (.done tag) reads (fun _ _ => .done) rfl))

theorem sharedClientD_spine (work reads tag : Nat) :
    ShiftSpineD (sharedClientD work reads tag) (work + (reads+2)) :=
  .suspend work (.lift .unit) (by
    simpa only [Nat.zero_add] using readLiftsD_spine (.done tag) reads 0 (m := 0) .done)

/-- Count actual work events on the entire reduction. Arbitrarily many
client reads incur exactly one execution of a nonempty RHS, and zero
reads incur no execution, independent of its size. -/
theorem sharedClientD_normalizes (work reads tag : Nat) :
    let c := sharedClientD work reads tag
    StepsD c (.done tag) ∧
    runCuts (work + (reads+2)) c = (.done tag, if reads = 0 then 0 else work) ∧
    ∀ d, StepsD c d → CutFreeD d → d = .done tag := by
  intro c
  have trace : runCuts (work + (reads+2)) c =
      (.done tag, if reads = 0 then 0 else work) := by
    cases reads with
    | zero =>
      rw [runCuts]
      cases work <;> rfl
    | succ n =>
      refine Eq.trans (need_shared_once (.liftPos .need .unitPos)
        (readLiftsD (.done tag) (n+1) 0) work (n+1) _ (.lift .unit) rfl
        (by simp only [readLiftsD, heapDemandD, DTarget.atVar, decide_true])) ?_
      dsimp only
      have lookup : (DSub.singleVar 0 (.liftVal .unitVal)).var 0 = .liftVal .unitVal := rfl
      unfold substVarCmdD
      have run : runCuts (n+1) (installedD (.done tag) (n+1)) = (.done tag, 0) := by
        have h := installedD_run (.done tag) (n+1) 0 (fun _ => rfl)
        rw [Nat.zero_add] at h
        exact h
      rw [readLiftsD_install _ _ (fun _ => rfl) lookup, run]
      rfl
  have h := sysD_cut_elimination (sharedClientD_typed work reads tag)
    (sharedClientD_spine work reads tag)
  unfold c at trace
  rw [trace] at h
  exact ⟨h.1, trace, h.2.2.2.2⟩

/-- A closed demand through three lifts, exercising both the typing and
the spine bound alongside the evaluator. -/
theorem sharedClientD_witness :
    ShiftValueD (.liftVal .unitVal) ∧ ShiftCovalueD (.liftObs .botObs) ∧
    ShiftSpineD (sharedClientD 2 3 8) 7 ∧ IsFocalizedD (sharedClientD 2 3 8) ∧
    StepsD (sharedClientD 2 3 8) (.done 8) ∧ CutFreeD (.done 8) ∧
    runCuts 7 (sharedClientD 2 3 8) = (.done 8, 2) :=
  ⟨.lift .unit, .lift .bot, sharedClientD_spine 2 3 8,
    sysD_focalization (sharedClientD_typed 2 3 8), (sharedClientD_normalizes 2 3 8).1,
    ⟨8, rfl⟩, (sharedClientD_normalizes 2 3 8).2.1⟩

private theorem passiveSubD_witness : PassiveSubD (.singleVar 0 .unitVal) :=
  ⟨fun | 0 => .unit | _+1 => .var, fun _ => .covar⟩

end Aurora.Meta.PolarizedMetatheory

end
