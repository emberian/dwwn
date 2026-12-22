module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/
public import Aurora.Core.MeterBound

/-! # Hidden commitments under fresh pads

`Term.isIfcSafe` refuses every commitment to a hidden value, because two runs
on the same pad tape publish different masked words. This module supplies the
coupling argument for that case.

A blinded `shiftCommit` under the default blinder publishes, at pad nonce `n`,
the tag, the phase, the holder, the payload length, and the payload words
xor-ed with the pad stream `padTape n`. `Term.isPadSafe` admits hidden
commitments of types whose encoded length does not depend on the value, and is
otherwise the public discipline of `isIfcSafe` on the constructors it accepts,
loops with either stride included.

`evalSem_pad_coupling`: take an admitted term, two environments that agree on
public entries, and a starting state with the default blinder. Then there are
per-nonce xor offsets `d` such that for every second tape that equals the first
shifted by `d` on the nonces the first run consumes, the second run (hidden
inputs of the second environment, second tape) returns exactly the first run's
result with the tape field replaced: the same value or trap, the same
observations, and a final state equal in every field but `padTape`, so the
same transcript, registers, memory, meter and nonce.

Each offset is applied by `xorPads`, which is an involution on pad streams.
The offset at a nonce is the xor of the two payloads committed there, so it
depends on the earlier pads through the challenges squeezed before it. The
packaging of the per-nonce involutions into one bijection on whole tapes is
not proved here.

The payload length is public: it is a transcript word. Unprovisioned nonces
(`padTape n = none`) publish no payload in either run.
-/

public section
namespace Aurora.Core.Syntax
open Aurora.Prelude Aurora.Core

variable {S : AlgSig} {Φ : List (Ty S × SecrecyLabel)}
  {D : List (BindEntry S)} {p q : Nat} {a : Ty S} {s : SecrecyLabel}

/-! ## Pad arithmetic -/

/-- Shift a pad stream by word-wise xor with `d`. -/
@[expose] def xorPads (d pads : BlindPads) : BlindPads := fun j => pads j ^^^ d j

/-- Word-wise xor of two payloads, zero beyond their length. -/
@[expose] def padOffset (xs ys : List UInt64) : BlindPads :=
  fun i => xs[i]?.getD 0 ^^^ ys[i]?.getD 0

private theorem xor_cancel (x d : UInt64) : (x ^^^ d) ^^^ d = x := by
  apply UInt64.eq_of_toBitVec_eq
  simp only [UInt64.toBitVec_xor]
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp only [BitVec.getLsbD_xor]
  cases x.toBitVec.getLsbD i <;> cases d.toBitVec.getLsbD i <;> rfl

theorem xorPads_involutive (d pads : BlindPads) : xorPads d (xorPads d pads) = pads :=
  funext fun _ => xor_cancel _ _

private theorem xor_shift_word (x y pad : UInt64) : x ^^^ pad = y ^^^ (pad ^^^ (x ^^^ y)) := by
  apply UInt64.eq_of_toBitVec_eq
  simp only [UInt64.toBitVec_xor]
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp only [BitVec.getLsbD_xor]
  cases x.toBitVec.getLsbD i <;> cases y.toBitVec.getLsbD i <;>
    cases pad.toBitVec.getLsbD i <;> rfl

private theorem maskWords_offset (xs ys : List UInt64) (h : xs.length = ys.length)
    (pads : BlindPads) :
    maskWords pads xs = maskWords (xorPads (padOffset xs ys) pads) ys := by
  induction xs generalizing ys pads with
  | nil => cases ys <;> first | rfl | cases h
  | cons x xs ih =>
    cases ys with
    | nil => cases h
    | cons y ys =>
      rw [maskWords, maskWords]
      exact congr (congrArg List.cons (xor_shift_word x y (pads 0)))
        (ih ys (Nat.succ.inj h) (fun i => pads (i + 1)))

/-- One commitment: shifting the pad stream by the xor of two payloads of
equal length turns the published words of one into those of the other. -/
theorem defaultBlindCommit_offset (tag : UInt64) (phase : Nat) (holder : CommitHolder)
    (xs ys : List UInt64) (h : xs.length = ys.length) (pads : Option BlindPads) :
    defaultBlindCommit tag phase holder ys (pads.map (xorPads (padOffset xs ys))) =
      defaultBlindCommit tag phase holder xs pads := by
  cases pads with
  | none => rfl
  | some stream => simp only [defaultBlindCommit, Option.map_some, h, maskWords_offset xs ys h]

/-! ## Tapes and outcomes -/

/-- Replace the pad tape of a state. -/
@[expose] def retape (T : Nat → Option BlindPads) (st : MachineState) : MachineState :=
  { st with padTape := T }

/-- Replace the pad tape in the final state of an outcome. -/
@[expose] def retapeOut {α : Type} (T : Nat → Option BlindPads) :
    StepOutcome α × StepObs → StepOutcome α × StepObs
  | (.ok v st, o) => (.ok v (retape T st), o)
  | (.trapped r st, o) => (.trapped r (retape T st), o)

theorem retapeOut_pre {α : Type} (T : Nat → Option BlindPads) (pre pre' : StepObs)
    (r r' : StepOutcome α × StepObs) (hp : pre' = pre) (h : r' = retapeOut T r) :
    (r'.1, pre'.append r'.2) = retapeOut T (r.1, pre.append r.2) := by
  subst hp
  subst h
  obtain ⟨o, obs⟩ := r
  cases o <;> rfl

/-- On nonces `lo ≤ n < hi` the second tape is the first shifted by `d n`. -/
@[expose] def TapeShift (T₁ T₂ : Nat → Option BlindPads) (d : Nat → BlindPads) (lo hi : Nat) :
    Prop :=
  ∀ n, lo ≤ n → n < hi → T₂ n = (T₁ n).map (xorPads (d n))

theorem TapeShift.left {T₁ T₂ : Nat → Option BlindPads} {d₁ d₂ : Nat → BlindPads}
    {lo mid hi : Nat} (h : TapeShift T₁ T₂ (fun m => if m < mid then d₁ m else d₂ m) lo hi)
    (hmid : mid ≤ hi) : TapeShift T₁ T₂ d₁ lo mid := by
  intro n hlo hn
  have := h n hlo (Nat.lt_of_lt_of_le hn hmid)
  simpa only [hn, ↓reduceIte] using this

theorem TapeShift.right {T₁ T₂ : Nat → Option BlindPads} {d₁ d₂ : Nat → BlindPads}
    {lo mid hi : Nat} (h : TapeShift T₁ T₂ (fun m => if m < mid then d₁ m else d₂ m) lo hi)
    (hlo : lo ≤ mid) : TapeShift T₁ T₂ d₂ mid hi := by
  intro n hn hhi
  have := h n (Nat.le_trans hlo hn) hhi
  simpa only [Nat.not_lt_of_ge hn, ↓reduceIte] using this

theorem TapeShift.congr_tape {T₁ T₁' T₂ : Nat → Option BlindPads} {d : Nat → BlindPads}
    {lo hi : Nat} (h : T₁' = T₁) (ht : TapeShift T₁ T₂ d lo hi) : TapeShift T₁' T₂ d lo hi := by
  subst h
  exact ht

/-! ## What a run leaves alone -/

/-- The tape and the blinder are unchanged and the nonce has not decreased. -/
@[expose] def StRel (st st' : MachineState) : Prop :=
  st'.padTape = st.padTape ∧ st'.blindCommit = st.blindCommit ∧ st.blindNonce ≤ st'.blindNonce

theorem StRel.refl (st : MachineState) : StRel st st := ⟨rfl, rfl, Nat.le_refl _⟩

theorem StRel.trans {st₁ st₂ st₃ : MachineState} (h₁ : StRel st₁ st₂) (h₂ : StRel st₂ st₃) :
    StRel st₁ st₃ :=
  ⟨h₂.1.trans h₁.1, h₂.2.1.trans h₁.2.1, Nat.le_trans h₁.2.2 h₂.2.2⟩

theorem runThetaLoop_frame {A B C : Type}
    (stepFn : A → MachineState → StepOutcome (Sum A B) × StepObs)
    (contFn : B → MachineState → StepOutcome C × StepObs)
    (hs : ∀ x st, StRel st (outcomeState (stepFn x st).1))
    (hk : ∀ y st, StRel st (outcomeState (contFn y st).1)) :
    ∀ (fuel : Nat) (x : A) (st : MachineState),
      StRel st (outcomeState (runThetaLoop stepFn contFn fuel x st).1) := by
  intro fuel
  induction fuel with
  | zero => intro x st; exact StRel.refl st
  | succ n ih =>
    intro x st
    have hstep := hs x st
    rw [runThetaLoop]
    cases hr : stepFn x st with
    | mk o obs =>
      rw [hr] at hstep
      cases o with
      | trapped reason sTr => exact hstep
      | ok v sNext =>
        cases v with
        | inl next => exact hstep.trans (ih next sNext)
        | inr done => exact hstep.trans (hk done sNext)

theorem runThetaPhases_frame {A B C : Type}
    (stepFn : A → MachineState → StepOutcome (Sum A B) × StepObs)
    (contFn : B → MachineState → StepOutcome C × StepObs) (stride base : Nat)
    (hs : ∀ x st, StRel st (outcomeState (stepFn x st).1))
    (hk : ∀ y st, StRel st (outcomeState (contFn y st).1)) :
    ∀ (fuel i : Nat) (x : A) (st : MachineState),
      StRel st (outcomeState (runThetaPhases stepFn contFn stride base fuel i x st).1) := by
  intro fuel
  induction fuel with
  | zero => intro i x st; exact ⟨rfl, rfl, Nat.le_refl _⟩
  | succ n ih =>
    intro i x st
    have hstep : StRel st
        (outcomeState (stepFn x { st with phaseOffset := base + i * stride }).1) :=
      hs x { st with phaseOffset := base + i * stride }
    rw [runThetaPhases]
    cases hr : stepFn x { st with phaseOffset := base + i * stride } with
    | mk o obs =>
      rw [hr] at hstep
      cases o with
      | trapped reason sTr => exact hstep
      | ok v sNext =>
        cases v with
        | inl next => exact hstep.trans (ih (i + 1) next sNext)
        | inr done =>
          have hc : StRel sNext
              (outcomeState (contFn done { sNext with phaseOffset := base }).1) :=
            hk done { sNext with phaseOffset := base }
          exact hstep.trans hc

set_option backward.match.sparseCases false in
/-- No term writes the pad tape or the blinder, and the nonce only grows. -/
theorem evalSem_frame (t : Term S Φ D p q a s) :
    ∀ (φ : PhiEnv Φ) (δ : DeltaEnv D) (st : MachineState),
      StRel st (outcomeState (evalSem φ δ st t).1) := by
  induction t with
  | ret _ x => intro φ δ st; exact StRel.refl st
  | parkCut _ _ _ _ _ _ _ x => intro φ δ st; exact StRel.refl st
  | letNeed _ _ _ _ _ ih | letPair _ _ _ _ _ _ _ ih | readReg _ _ _ _ ih | readPc _ _ _ ih =>
    intro φ δ st
    simp only [evalSem]
    exact ih φ _ st
  | bridgeCut _ _ _ _ _ _ _ _ _ ih =>
    intro φ δ st
    simp only [evalSem]
    exact ih φ _ st
  | letPhi sp x k ix ik =>
    intro φ δ st
    have h1 := ix φ (splitDeltaEnv sp δ).1 st
    simp only [evalSem]
    cases hr : evalSem φ (splitDeltaEnv sp δ).1 st x with
    | mk o obs =>
      rw [hr] at h1
      cases o with
      | trapped reason sTr => exact h1
      | ok v mid => exact h1.trans (ik _ _ mid)
  | @shiftCommit _ _ _ _ _ _ _ _ secA _ holder tag g _ sp x _ ih =>
    intro φ δ st
    simp only [evalSem]
    cases hc : (secA == SecrecyLabel.pub && holder == CommitHolder.localProver) with
    | true =>
      simp only [↓reduceIte]
      exact StRel.trans ⟨rfl, rfl, Nat.le_refl _⟩ (ih φ _ _)
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine StRel.trans ?_ (ih φ _ _)
      exact ⟨rfl, rfl, Nat.le_succ _⟩
  | squeezeChallenge _ _ _ _ ih =>
    intro φ δ st
    simp only [evalSem]
    exact StRel.trans ⟨rfl, rfl, Nat.le_refl _⟩ (ih _ δ _)
  | memLoad _ _ _ _ sp x _ ih =>
    intro φ δ st
    simp only [evalSem]
    split
    · exact StRel.refl st
    · exact StRel.trans ⟨rfl, rfl, Nat.le_refl _⟩ (ih φ _ _)
  | memStore _ _ _ _ _ _ _ ih =>
    intro φ δ st
    simp only [evalSem]
    split
    · exact StRel.refl st
    · exact StRel.trans ⟨rfl, rfl, Nat.le_refl _⟩ (ih φ _ _)
  | specCapCheck _ _ _ _ _ ih =>
    intro φ δ st
    simp only [evalSem]
    split
    · exact ih φ _ st
    · exact StRel.refl st
  | fillCut _ _ _ _ _ _ _ _ _ ih =>
    intro φ δ st
    simp only [evalSem]
    split
    · exact ih φ _ st
    · exact StRel.refl st
  | parCommit _ _ w pc _ _ ih =>
    intro φ δ st
    cases pc with
    | none =>
      simp only [evalSem]
      split
      · exact StRel.refl st
      · exact StRel.trans ⟨rfl, rfl, Nat.le_refl _⟩ (ih φ _ _)
    | some e =>
      simp only [evalSem]
      split
      · exact StRel.refl st
      · exact StRel.trans ⟨rfl, rfl, Nat.le_refl _⟩ (ih φ _ _)
  | gammaMux sp c _ _ iy ino =>
    intro φ δ st
    simp only [evalSem]
    split
    · exact iy φ _ st
    · exact ino φ _ st
  | caseSum _ _ _ _ sp x _ _ il ir =>
    intro φ δ st
    simp only [evalSem]
    split
    · exact il φ _ st
    · exact ir φ _ st
  | @thetaLoop _ _ _ _ _ _ _ _ _ _ stride fuel sp x _ _ ist ik =>
    intro φ δ st
    simp only [evalSem]
    cases stride with
    | zero =>
      exact runThetaLoop_frame _ _ (fun acc cur => ist φ _ cur) (fun v cur => ik φ _ cur)
        fuel _ st
    | succ n =>
      exact runThetaPhases_frame _ _ (n + 1) st.phaseOffset (fun acc cur => ist φ _ cur)
        (fun v cur => ik φ _ cur) fuel 0 _ st

/-! ## The admission check -/

theorem retapeOut_ok {α : Type} (T : Nat → Option BlindPads) (v : α) (st : MachineState)
    (o : StepObs) : retapeOut T (.ok v st, o) = (.ok v (retape T st), o) := rfl

theorem retapeOut_trapped {α : Type} (T : Nat → Option BlindPads) (r : TrapReason)
    (st : MachineState) (o : StepObs) :
    retapeOut (α := α) T (.trapped r st, o) = (.trapped r (retape T st), o) := rfl

/-- As `retapeOut_pre`, when the second run reaches its continuation in a
state that is only propositionally the retaped one. -/
theorem retapeOut_pre_state {α : Type} (T : Nat → Option BlindPads) (pre pre' : StepObs)
    (st st' : MachineState) (g : MachineState → StepOutcome α × StepObs)
    (r : StepOutcome α × StepObs) (hs : st' = st) (hp : pre' = pre)
    (h : g st = retapeOut T r) :
    ((g st').1, pre'.append (g st').2) = retapeOut T (r.1, pre.append r.2) := by
  subst hs
  exact retapeOut_pre T pre pre' r (g st') hp h

/-- Two state-indexed computations are coupled when, from any state with the
default blinder, shifting the consumed part of the tape makes the second
reproduce the first up to the tape field. -/
@[expose] def Coupled {α : Type} (f₁ f₂ : MachineState → StepOutcome α × StepObs) : Prop :=
  ∀ st : MachineState, st.blindCommit = defaultBlindCommit →
    ∃ d : Nat → BlindPads, ∀ T₂ : Nat → Option BlindPads,
      TapeShift st.padTape T₂ d st.blindNonce (outcomeState (f₁ st).1).blindNonce →
        f₂ (retape T₂ st) = retapeOut T₂ (f₁ st)

/-- Coupled steps and continuations give a coupled unstrided loop. The
offsets of successive iterations are joined at the nonce each one starts at. -/
theorem runThetaLoop_couple {A B C : Type}
    (s₁ s₂ : A → MachineState → StepOutcome (Sum A B) × StepObs)
    (c₁ c₂ : B → MachineState → StepOutcome C × StepObs)
    (hs : ∀ x, Coupled (s₁ x) (s₂ x))
    (hsf : ∀ x st, StRel st (outcomeState (s₁ x st).1))
    (hc : ∀ y, Coupled (c₁ y) (c₂ y))
    (hcf : ∀ y st, StRel st (outcomeState (c₁ y st).1)) :
    ∀ (fuel : Nat) (x : A), Coupled (runThetaLoop s₁ c₁ fuel x) (runThetaLoop s₂ c₂ fuel x) := by
  intro fuel
  induction fuel with
  | zero => intro x st _; exact ⟨fun _ _ => 0, fun T₂ _ => rfl⟩
  | succ n ih =>
    intro x st hb
    obtain ⟨d₁, h₁⟩ := hs x st hb
    have f₁ := hsf x st
    cases hr : s₁ x st with
    | mk o obs =>
      rw [hr] at h₁ f₁
      cases o with
      | trapped reason sTr =>
        refine ⟨d₁, fun T₂ hT => ?_⟩
        have hT' := hT
        rw [runThetaLoop, hr] at hT'
        have e₁ := h₁ T₂ hT'
        rw [runThetaLoop, runThetaLoop, hr, e₁]
        rfl
      | ok v sNext =>
        have hb' : sNext.blindCommit = defaultBlindCommit := f₁.2.1.trans hb
        have hpt : sNext.padTape = st.padTape := f₁.1
        have hle : st.blindNonce ≤ sNext.blindNonce := f₁.2.2
        cases v with
        | inl next =>
          obtain ⟨d₂, h₂⟩ := ih next sNext hb'
          have f₂ := runThetaLoop_frame s₁ c₁ hsf hcf n next sNext
          refine ⟨fun m => if m < sNext.blindNonce then d₁ m else d₂ m, fun T₂ hT => ?_⟩
          have hT' : TapeShift st.padTape T₂
              (fun m => if m < sNext.blindNonce then d₁ m else d₂ m) st.blindNonce
              (outcomeState (runThetaLoop s₁ c₁ n next sNext).1).blindNonce := by
            have h := hT
            rw [runThetaLoop, hr] at h
            exact h
          have e₁ := h₁ T₂ (hT'.left f₂.2.2)
          have e₂ := h₂ T₂ (by rw [hpt]; exact hT'.right hle)
          rw [runThetaLoop, runThetaLoop, hr, e₁]
          exact retapeOut_pre T₂ _ _ _ _ rfl e₂
        | inr done =>
          obtain ⟨d₂, h₂⟩ := hc done sNext hb'
          have f₂ := hcf done sNext
          refine ⟨fun m => if m < sNext.blindNonce then d₁ m else d₂ m, fun T₂ hT => ?_⟩
          have hT' : TapeShift st.padTape T₂
              (fun m => if m < sNext.blindNonce then d₁ m else d₂ m) st.blindNonce
              (outcomeState (c₁ done sNext).1).blindNonce := by
            have h := hT
            rw [runThetaLoop, hr] at h
            exact h
          have e₁ := h₁ T₂ (hT'.left f₂.2.2)
          have e₂ := h₂ T₂ (by rw [hpt]; exact hT'.right hle)
          rw [runThetaLoop, runThetaLoop, hr, e₁]
          exact retapeOut_pre T₂ _ _ _ _ rfl e₂

/-- The strided driver. Rebasing the phase offset commutes with replacing
the tape. -/
theorem runThetaPhases_couple {A B C : Type}
    (s₁ s₂ : A → MachineState → StepOutcome (Sum A B) × StepObs)
    (c₁ c₂ : B → MachineState → StepOutcome C × StepObs) (stride base : Nat)
    (hs : ∀ x, Coupled (s₁ x) (s₂ x))
    (hsf : ∀ x st, StRel st (outcomeState (s₁ x st).1))
    (hc : ∀ y, Coupled (c₁ y) (c₂ y))
    (hcf : ∀ y st, StRel st (outcomeState (c₁ y st).1)) :
    ∀ (fuel i : Nat) (x : A),
      Coupled (runThetaPhases s₁ c₁ stride base fuel i x)
        (runThetaPhases s₂ c₂ stride base fuel i x) := by
  intro fuel
  induction fuel with
  | zero => intro i x st _; exact ⟨fun _ _ => 0, fun T₂ _ => rfl⟩
  | succ n ih =>
    intro i x st hb
    obtain ⟨d₁, h₁⟩ := hs x { st with phaseOffset := base + i * stride } hb
    have f₁ : StRel st (outcomeState (s₁ x { st with phaseOffset := base + i * stride }).1) :=
      hsf x { st with phaseOffset := base + i * stride }
    cases hr : s₁ x { st with phaseOffset := base + i * stride } with
    | mk o obs =>
      rw [hr] at h₁ f₁
      cases o with
      | trapped reason sTr =>
        refine ⟨d₁, fun T₂ hT => ?_⟩
        have hT' := hT
        rw [runThetaPhases, hr] at hT'
        have e₁ : s₂ x { retape T₂ st with phaseOffset := base + i * stride } =
            retapeOut T₂ (.trapped reason sTr, obs) := h₁ T₂ hT'
        rw [runThetaPhases, runThetaPhases, hr, e₁]
        rfl
      | ok v sNext =>
        have hb' : sNext.blindCommit = defaultBlindCommit := f₁.2.1.trans hb
        have hpt : sNext.padTape = st.padTape := f₁.1
        have hle : st.blindNonce ≤ sNext.blindNonce := f₁.2.2
        cases v with
        | inl next =>
          obtain ⟨d₂, h₂⟩ := ih (i + 1) next sNext hb'
          have f₂ := runThetaPhases_frame s₁ c₁ stride base hsf hcf n (i + 1) next sNext
          refine ⟨fun m => if m < sNext.blindNonce then d₁ m else d₂ m, fun T₂ hT => ?_⟩
          have hT' : TapeShift st.padTape T₂
              (fun m => if m < sNext.blindNonce then d₁ m else d₂ m) st.blindNonce
              (outcomeState (runThetaPhases s₁ c₁ stride base n (i + 1) next sNext).1).blindNonce := by
            have h := hT
            rw [runThetaPhases, hr] at h
            exact h
          have e₁ : s₂ x { retape T₂ st with phaseOffset := base + i * stride } =
              retapeOut T₂ (.ok (.inl next) sNext, obs) := h₁ T₂ (hT'.left f₂.2.2)
          have e₂ := h₂ T₂ (by rw [hpt]; exact hT'.right hle)
          rw [runThetaPhases, runThetaPhases, hr, e₁]
          exact retapeOut_pre T₂ _ _ _ _ rfl e₂
        | inr done =>
          obtain ⟨d₂, h₂⟩ := hc done { sNext with phaseOffset := base } hb'
          have f₂ : StRel sNext (outcomeState (c₁ done { sNext with phaseOffset := base }).1) :=
            hcf done { sNext with phaseOffset := base }
          refine ⟨fun m => if m < sNext.blindNonce then d₁ m else d₂ m, fun T₂ hT => ?_⟩
          have hT' : TapeShift st.padTape T₂
              (fun m => if m < sNext.blindNonce then d₁ m else d₂ m) st.blindNonce
              (outcomeState (c₁ done { sNext with phaseOffset := base }).1).blindNonce := by
            have h := hT
            rw [runThetaPhases, hr] at h
            exact h
          have e₁ : s₂ x { retape T₂ st with phaseOffset := base + i * stride } =
              retapeOut T₂ (.ok (.inr done) sNext, obs) := h₁ T₂ (hT'.left f₂.2.2)
          have e₂ : c₂ done { retape T₂ sNext with phaseOffset := base } =
              retapeOut T₂ (c₁ done { sNext with phaseOffset := base }) :=
            h₂ T₂ (TapeShift.congr_tape hpt (hT'.right hle))
          rw [runThetaPhases, runThetaPhases, hr, e₁]
          exact retapeOut_pre T₂ _ _ _ _ rfl e₂

/-- Admission for the coupling theorem. `wOk` says which types may be
committed while hidden; the theorem asks that their encoded length be
independent of the value. Choices must be public. The memory,
register-write, capability and cut-filling constructors are refused. -/
@[expose] def Term.isPadSafe (wOk : Ty S → Bool) {Φ : List (Ty S × SecrecyLabel)}
    {D : List (BindEntry S)} {p q : Nat} {a : Ty S} {s : SecrecyLabel} :
    Term S Φ D p q a s → Bool
  | .ret .. | .parkCut .. => true
  | .letNeed _ _ _ _ k | .letPair _ _ _ _ _ _ k | .readReg _ _ _ k | .readPc _ _ k
  | .squeezeChallenge _ _ _ k | .bridgeCut _ _ _ _ _ _ _ _ k => k.isPadSafe wOk
  | .letPhi _ x k => x.isPadSafe wOk && k.isPadSafe wOk
  | .gammaMux (secCond := l) _ _ x y | .caseSum (secP := l) _ _ _ _ _ _ x y =>
      l == .pub && x.isPadSafe wOk && y.isPadSafe wOk
  | .shiftCommit (a := t) (secA := l) _ _ _ _ _ _ k => (l == .pub || wOk t) && k.isPadSafe wOk
  | .thetaLoop _ _ _ step k => step.isPadSafe wOk && k.isPadSafe wOk
  | .memLoad .. | .memStore .. | .specCapCheck .. | .parCommit .. | .fillCut .. => false

set_option backward.match.sparseCases false in
private theorem padCoupling_aux (wOk : Ty S → Bool)
    (hw : ∀ t : Ty S, wOk t = true → ∀ x y : t.denote,
      (t.encodeWords x).length = (t.encodeWords y).length)
    (e : Term S Φ D p q a s) (pub : s = .pub) (he : e.isPadSafe wOk = true) :
    ∀ (φ ψ : PhiEnv Φ), PhiPubEq φ ψ → ∀ (δ ε : DeltaEnv D), DeltaPubEq δ ε →
      ∀ (st : MachineState), st.blindCommit = defaultBlindCommit →
        ∃ d : Nat → BlindPads, ∀ T₂ : Nat → Option BlindPads,
          TapeShift st.padTape T₂ d st.blindNonce
              (outcomeState (evalSem φ δ st e).1).blindNonce →
            evalSem ψ ε (retape T₂ st) e = retapeOut T₂ (evalSem φ δ st e) := by
  induction e with
  | ret _ x | parkCut _ _ _ _ _ _ _ x =>
    intro φ ψ hp δ ε hd st hb
    subst pub
    refine ⟨fun _ _ => 0, fun T₂ _ => ?_⟩
    simp only [evalSem, secrecy_noninterference_expr x φ ψ hp δ ε hd]
    rfl
  | @letNeed _ _ _ _ _ _ _ _ label _ g _ sp x _ ih =>
    intro φ ψ hp δ ε hd st hb
    obtain ⟨hl, hr⟩ := splitDeltaEnv_pub_eq sp δ ε hd
    have hpub : DeltaPubEq
        (DeltaEnv.cons (mkEntryVal (sec := label) g (evalExpr φ (splitDeltaEnv sp δ).1 x))
          (splitDeltaEnv sp δ).2)
        (DeltaEnv.cons (mkEntryVal (sec := label) g (evalExpr ψ (splitDeltaEnv sp ε).1 x))
          (splitDeltaEnv sp ε).2) := by
      cases label
      all_goals first
        | exact hr
        | exact ⟨congrArg (mkEntryVal g) (secrecy_noninterference_expr x φ ψ hp _ _ hl), hr⟩
    obtain ⟨d, hdd⟩ := ih pub he φ ψ hp _ _ hpub st hb
    exact ⟨d, fun T₂ hT => hdd T₂ hT⟩
  | @letPair _ _ _ _ _ _ _ _ _ label _ g f _ _ sp x _ ih =>
    intro φ ψ hp δ ε hd st hb
    obtain ⟨hl, hr⟩ := splitDeltaEnv_pub_eq sp δ ε hd
    have hpub : DeltaPubEq
        (DeltaEnv.cons (mkEntryVal (sec := label) g (evalExpr φ (splitDeltaEnv sp δ).1 x).1)
          (DeltaEnv.cons (mkEntryVal (sec := label) f (evalExpr φ (splitDeltaEnv sp δ).1 x).2)
            (splitDeltaEnv sp δ).2))
        (DeltaEnv.cons (mkEntryVal (sec := label) g (evalExpr ψ (splitDeltaEnv sp ε).1 x).1)
          (DeltaEnv.cons (mkEntryVal (sec := label) f (evalExpr ψ (splitDeltaEnv sp ε).1 x).2)
            (splitDeltaEnv sp ε).2)) := by
      cases label
      all_goals first
        | exact hr
        | (rw [secrecy_noninterference_expr x φ ψ hp _ _ hl]; exact ⟨rfl, rfl, hr⟩)
    obtain ⟨d, hdd⟩ := ih pub he φ ψ hp _ _ hpub st hb
    exact ⟨d, fun T₂ hT => hdd T₂ hT⟩
  | readReg regId g _ _ ih =>
    intro φ ψ hp δ ε hd st hb
    have hpub : DeltaPubEq
        (DeltaEnv.cons (mkEntryVal (ty := .word 64) (sec := .pub) g (st.regs regId)) δ)
        (DeltaEnv.cons (mkEntryVal (ty := .word 64) (sec := .pub) g (st.regs regId)) ε) :=
      ⟨rfl, hd⟩
    obtain ⟨d, hdd⟩ := ih pub he φ ψ hp _ _ hpub st hb
    exact ⟨d, fun T₂ hT => hdd T₂ hT⟩
  | readPc g _ _ ih =>
    intro φ ψ hp δ ε hd st hb
    have hpub : DeltaPubEq
        (DeltaEnv.cons (mkEntryVal (ty := .addr) (sec := .pub) g st.pc) δ)
        (DeltaEnv.cons (mkEntryVal (ty := .addr) (sec := .pub) g st.pc) ε) :=
      ⟨rfl, hd⟩
    obtain ⟨d, hdd⟩ := ih pub he φ ψ hp _ _ hpub st hb
    exact ⟨d, fun T₂ hT => hdd T₂ hT⟩
  | @bridgeCut _ _ _ _ _ _ _ _ label _ r₁ r₂ g₁ g₂ _ _ sp x _ ih =>
    intro φ ψ hp δ ε hd st hb
    obtain ⟨hl, hr⟩ := splitDeltaEnv_pub_eq sp δ ε hd
    have hpub : DeltaPubEq
        (DeltaEnv.cons (mkEntryVal (ty := .alg r₁) (sec := label) g₁
            (embedBitVec S r₁ (evalExpr φ (splitDeltaEnv sp δ).1 x)))
          (DeltaEnv.cons (mkEntryVal (ty := .alg r₂) (sec := label) g₂
            (embedBitVec S r₂ (evalExpr φ (splitDeltaEnv sp δ).1 x))) (splitDeltaEnv sp δ).2))
        (DeltaEnv.cons (mkEntryVal (ty := .alg r₁) (sec := label) g₁
            (embedBitVec S r₁ (evalExpr ψ (splitDeltaEnv sp ε).1 x)))
          (DeltaEnv.cons (mkEntryVal (ty := .alg r₂) (sec := label) g₂
            (embedBitVec S r₂ (evalExpr ψ (splitDeltaEnv sp ε).1 x))) (splitDeltaEnv sp ε).2)) := by
      cases label
      all_goals first
        | exact hr
        | (rw [secrecy_noninterference_expr x φ ψ hp _ _ hl]; exact ⟨rfl, rfl, hr⟩)
    obtain ⟨d, hdd⟩ := ih pub he φ ψ hp _ _ hpub st hb
    exact ⟨d, fun T₂ hT => hdd T₂ hT⟩
  | squeezeChallenge r _ _ _ ih =>
    intro φ ψ hp δ ε hd st hb
    obtain ⟨d, hdd⟩ := ih pub he
      (PhiEnv.cons (ty := .alg r) (sec := .pub) (S.decodeChallengeWords r
        (squeezeWords st.sponge st.transcript st.squeezeCursor (S.challengeWords r))) φ)
      (PhiEnv.cons (ty := .alg r) (sec := .pub) (S.decodeChallengeWords r
        (squeezeWords st.sponge st.transcript st.squeezeCursor (S.challengeWords r))) ψ)
      ⟨rfl, hp⟩ δ ε hd
      { st with
        transcript := st.transcript ++ (squeezeDomainMarker st.squeezeCursor ::
          squeezeWords st.sponge st.transcript st.squeezeCursor (S.challengeWords r))
        squeezeCursor := st.squeezeCursor + S.challengeWords r } hb
    refine ⟨d, fun T₂ hT => ?_⟩
    exact retapeOut_pre T₂ _ _ _ _ rfl (hdd T₂ hT)
  | letPhi sp x k ix ik =>
    intro φ ψ hp δ ε hd st hb
    obtain ⟨hl, hr⟩ := splitDeltaEnv_pub_eq sp δ ε hd
    obtain ⟨hx, hk⟩ := Bool.and_eq_true _ _ |>.mp he
    obtain ⟨d₁, h₁⟩ := ix rfl hx φ ψ hp _ _ hl st hb
    have f₁ := evalSem_frame x φ (splitDeltaEnv sp δ).1 st
    cases hr₁ : evalSem φ (splitDeltaEnv sp δ).1 st x with
    | mk o obs =>
      rw [hr₁] at h₁ f₁
      cases o with
      | trapped reason sTr =>
        refine ⟨d₁, fun T₂ hT => ?_⟩
        have hT' := hT
        simp only [evalSem, hr₁] at hT'
        have e₁ := h₁ T₂ hT'
        simp only [evalSem, hr₁, e₁, retapeOut_trapped]
      | ok v mid =>
        obtain ⟨d₂, h₂⟩ := ik pub hk (PhiEnv.cons v φ) (PhiEnv.cons v ψ) ⟨rfl, hp⟩ _ _ hr mid
          (f₁.2.1.trans hb)
        have f₂ := evalSem_frame k (PhiEnv.cons v φ) (splitDeltaEnv sp δ).2 mid
        refine ⟨fun m => if m < mid.blindNonce then d₁ m else d₂ m, fun T₂ hT => ?_⟩
        have hT' : TapeShift st.padTape T₂ (fun m => if m < mid.blindNonce then d₁ m else d₂ m)
            st.blindNonce
            (outcomeState (evalSem (PhiEnv.cons v φ) (splitDeltaEnv sp δ).2 mid k).1).blindNonce := by
          simpa only [evalSem, hr₁] using hT
        have e₁ := h₁ T₂ (hT'.left f₂.2.2)
        have hpt : mid.padTape = st.padTape := f₁.1
        have e₂ := h₂ T₂ (by rw [hpt]; exact hT'.right f₁.2.2)
        simp only [evalSem, hr₁, e₁, retapeOut_ok]
        exact retapeOut_pre T₂ _ _ _ _ rfl e₂
  | @shiftCommit _ _ _ _ pIn _ t _ secA _ holder tag g _ sp x body ih =>
    intro φ ψ hp δ ε hd st hb
    obtain ⟨hl, hr⟩ := splitDeltaEnv_pub_eq sp δ ε hd
    obtain ⟨hty, hk⟩ := Bool.and_eq_true _ _ |>.mp he
    have hlen : (t.encodeWords (evalExpr φ (splitDeltaEnv sp δ).1 x)).length =
        (t.encodeWords (evalExpr ψ (splitDeltaEnv sp ε).1 x)).length := by
      cases secA with
      | pub => rw [secrecy_noninterference_expr x φ ψ hp _ _ hl]
      | hid => exact hw t (by simpa using hty) _ _
    have hpub : DeltaPubEq
        (DeltaEnv.cons (mkEntryVal (ty := .downPos t) (sec := secA) g
          ({ val := evalExpr φ (splitDeltaEnv sp δ).1 x, phase := pIn + st.phaseOffset } :
            CommittedCell t.denote)) (splitDeltaEnv sp δ).2)
        (DeltaEnv.cons (mkEntryVal (ty := .downPos t) (sec := secA) g
          ({ val := evalExpr ψ (splitDeltaEnv sp ε).1 x, phase := pIn + st.phaseOffset } :
            CommittedCell t.denote)) (splitDeltaEnv sp ε).2) := by
      cases secA
      all_goals first
        | exact hr
        | (rw [secrecy_noninterference_expr x φ ψ hp _ _ hl]; exact ⟨rfl, hr⟩)
    cases hc : (secA == SecrecyLabel.pub && holder == CommitHolder.localProver) with
    | true =>
      have hsec : secA = .pub := by
        cases secA
        · rfl
        · cases hc
      subst hsec
      have hv := secrecy_noninterference_expr x φ ψ hp _ _ hl
      obtain ⟨d, hdd⟩ := ih pub hk φ ψ hp _ _ hpub
        { st with transcript := st.transcript ++
            (tag :: UInt64.ofNat (pIn + st.phaseOffset) ::
              t.encodeWords (evalExpr φ (splitDeltaEnv sp δ).1 x)) } hb
      refine ⟨d, fun T₂ hT => ?_⟩
      have hT' := hT
      simp only [evalSem, hc, ↓reduceIte] at hT'
      have habs : (tag :: UInt64.ofNat (pIn + st.phaseOffset) ::
            t.encodeWords (evalExpr ψ (splitDeltaEnv sp ε).1 x)) =
          (tag :: UInt64.ofNat (pIn + st.phaseOffset) ::
            t.encodeWords (evalExpr φ (splitDeltaEnv sp δ).1 x)) := by rw [hv]
      simp only [evalSem, hc, ↓reduceIte]
      exact retapeOut_pre_state T₂ _ _ _ _
        (fun s' => evalSem ψ _ s' body) _
        (congrArg (fun l : List UInt64 =>
          ({ retape T₂ st with transcript := st.transcript ++ l } : MachineState)) habs)
        (congrArg (fun l : List UInt64 =>
          ({ Aurora.Prelude.StepObs.empty with transcriptCount := l.length } : StepObs)) habs)
        (hdd T₂ hT')
    | false =>
      obtain ⟨d₀, hdd⟩ := ih pub hk φ ψ hp _ _ hpub
        { st with
          transcript := st.transcript ++
            st.blindCommit tag (pIn + st.phaseOffset) holder
              (t.encodeWords (evalExpr φ (splitDeltaEnv sp δ).1 x)) (st.padTape st.blindNonce)
          blindNonce := st.blindNonce + 1 } hb
      have f₂ := evalSem_frame body φ
        (DeltaEnv.cons (mkEntryVal (ty := .downPos t) (sec := secA) g
          ({ val := evalExpr φ (splitDeltaEnv sp δ).1 x, phase := pIn + st.phaseOffset } :
            CommittedCell t.denote)) (splitDeltaEnv sp δ).2)
        { st with
          transcript := st.transcript ++
            st.blindCommit tag (pIn + st.phaseOffset) holder
              (t.encodeWords (evalExpr φ (splitDeltaEnv sp δ).1 x)) (st.padTape st.blindNonce)
          blindNonce := st.blindNonce + 1 }
      refine ⟨fun m => if m < st.blindNonce + 1 then
          padOffset (t.encodeWords (evalExpr φ (splitDeltaEnv sp δ).1 x))
            (t.encodeWords (evalExpr ψ (splitDeltaEnv sp ε).1 x))
        else d₀ m, fun T₂ hT => ?_⟩
      have hT' := hT
      simp only [evalSem, hc, Bool.false_eq_true, ↓reduceIte] at hT'
      have here := (TapeShift.left hT' f₂.2.2) st.blindNonce (Nat.le_refl _) (Nat.lt_succ_self _)
      have habs : st.blindCommit tag (pIn + st.phaseOffset) holder
            (t.encodeWords (evalExpr ψ (splitDeltaEnv sp ε).1 x)) (T₂ st.blindNonce) =
          st.blindCommit tag (pIn + st.phaseOffset) holder
            (t.encodeWords (evalExpr φ (splitDeltaEnv sp δ).1 x)) (st.padTape st.blindNonce) := by
        rw [hb, here]
        exact defaultBlindCommit_offset tag _ holder _ _ hlen (st.padTape st.blindNonce)
      simp only [evalSem, hc, Bool.false_eq_true, ↓reduceIte]
      exact retapeOut_pre_state T₂ _ _ _ _
        (fun s' => evalSem ψ _ s' body) _
        (congrArg (fun l : List UInt64 =>
          ({ retape T₂ st with
              transcript := st.transcript ++ l, blindNonce := st.blindNonce + 1 } :
            MachineState)) habs)
        (congrArg (fun l : List UInt64 =>
          ({ Aurora.Prelude.StepObs.empty with transcriptCount := l.length } : StepObs)) habs)
        (hdd T₂ (TapeShift.right hT' (Nat.le_succ _)))
  | gammaMux sp c _ _ iy ino =>
    intro φ ψ hp δ ε hd st hb
    obtain ⟨hl, hr⟩ := splitDeltaEnv_pub_eq sp δ ε hd
    simp only [Term.isPadSafe, Bool.and_eq_true, beq_iff_eq] at he
    obtain ⟨⟨hsec, hy⟩, hn⟩ := he
    subst hsec
    have hcv := secrecy_noninterference_expr c φ ψ hp _ _ hl
    by_cases hcond : @Eq Bool (evalExpr φ (splitDeltaEnv sp δ).1 c) true
    · have hcond' : @Eq Bool (evalExpr ψ (splitDeltaEnv sp ε).1 c) true := hcv ▸ hcond
      obtain ⟨d, hdd⟩ := iy pub hy φ ψ hp _ _ hr st hb
      refine ⟨d, fun T₂ hT => ?_⟩
      have hT' := hT
      simp only [evalSem, hcond, ↓reduceIte] at hT'
      simp only [evalSem, hcond, hcond', ↓reduceIte]
      exact retapeOut_pre T₂ _ _ _ _ rfl (hdd T₂ hT')
    · have hcond' : ¬ @Eq Bool (evalExpr ψ (splitDeltaEnv sp ε).1 c) true := hcv ▸ hcond
      obtain ⟨d, hdd⟩ := ino pub hn φ ψ hp _ _ hr st hb
      refine ⟨d, fun T₂ hT => ?_⟩
      have hT' := hT
      simp only [evalSem, hcond] at hT'
      simp only [evalSem, hcond, hcond']
      exact retapeOut_pre T₂ _ _ _ _ rfl (hdd T₂ hT')
  | caseSum g₁ g₂ _ _ sp x _ _ il ir =>
    intro φ ψ hp δ ε hd st hb
    obtain ⟨hl, hr⟩ := splitDeltaEnv_pub_eq sp δ ε hd
    simp only [Term.isPadSafe, Bool.and_eq_true, beq_iff_eq] at he
    obtain ⟨⟨hsec, hy⟩, hn⟩ := he
    subst hsec
    have hsv := secrecy_noninterference_expr x φ ψ hp _ _ hl
    cases hsc : evalExpr φ (splitDeltaEnv sp δ).1 x with
    | inl v =>
      have hsc' := hsv ▸ hsc
      obtain ⟨d, hdd⟩ := il pub hy φ ψ hp
        (DeltaEnv.cons (mkEntryVal (sec := .pub) g₁ v) (splitDeltaEnv sp δ).2)
        (DeltaEnv.cons (mkEntryVal (sec := .pub) g₁ v) (splitDeltaEnv sp ε).2) ⟨rfl, hr⟩ st hb
      refine ⟨d, fun T₂ hT => ?_⟩
      have hT' := hT
      simp only [evalSem, hsc] at hT'
      simp only [evalSem, hsc, hsc']
      exact retapeOut_pre T₂ _ _ _ _ rfl (hdd T₂ hT')
    | inr v =>
      have hsc' := hsv ▸ hsc
      obtain ⟨d, hdd⟩ := ir pub hn φ ψ hp
        (DeltaEnv.cons (mkEntryVal (sec := .pub) g₂ v) (splitDeltaEnv sp δ).2)
        (DeltaEnv.cons (mkEntryVal (sec := .pub) g₂ v) (splitDeltaEnv sp ε).2) ⟨rfl, hr⟩ st hb
      refine ⟨d, fun T₂ hT => ?_⟩
      have hT' := hT
      simp only [evalSem, hsc] at hT'
      simp only [evalSem, hsc, hsc']
      exact retapeOut_pre T₂ _ _ _ _ rfl (hdd T₂ hT')
  | @thetaLoop _ _ _ _ _ _ _ _ _ _ stride fuel sp x step cont ist ik =>
    intro φ ψ hp δ ε hd st hb
    subst pub
    obtain ⟨hl, hr⟩ := splitDeltaEnv_pub_eq sp δ ε hd
    obtain ⟨hs, hk⟩ := Bool.and_eq_true _ _ |>.mp he
    have hi := secrecy_noninterference_expr x φ ψ hp _ _ hl
    have stepC : ∀ acc, Coupled
        (fun cur => evalSem φ (DeltaEnv.cons (mkEntryVal (sec := .pub) .lin acc) .nil) cur step)
        (fun cur => evalSem ψ (DeltaEnv.cons (mkEntryVal (sec := .pub) .lin acc) .nil) cur step) :=
      fun acc cur hb' => ist rfl hs φ ψ hp
        (DeltaEnv.cons (mkEntryVal (sec := .pub) .lin acc) .nil)
        (DeltaEnv.cons (mkEntryVal (sec := .pub) .lin acc) .nil) ⟨rfl, trivial⟩ cur hb'
    have contC : ∀ v, Coupled
        (fun cur => evalSem φ
          (DeltaEnv.cons (mkEntryVal (sec := .pub) .lin v) (splitDeltaEnv sp δ).2) cur cont)
        (fun cur => evalSem ψ
          (DeltaEnv.cons (mkEntryVal (sec := .pub) .lin v) (splitDeltaEnv sp ε).2) cur cont) :=
      fun v cur hb' => ik rfl hk φ ψ hp
        (DeltaEnv.cons (mkEntryVal (sec := .pub) .lin v) (splitDeltaEnv sp δ).2)
        (DeltaEnv.cons (mkEntryVal (sec := .pub) .lin v) (splitDeltaEnv sp ε).2) ⟨rfl, hr⟩ cur hb'
    cases stride with
    | zero =>
      obtain ⟨d, hdd⟩ := runThetaLoop_couple _ _ _ _ stepC
        (fun acc cur => evalSem_frame step φ _ cur) contC
        (fun v cur => evalSem_frame cont φ _ cur) fuel
        (evalExpr φ (splitDeltaEnv sp δ).1 x) st hb
      refine ⟨d, fun T₂ hT => ?_⟩
      have e := hdd T₂ hT
      simp only [evalSem]
      rw [← hi]
      exact e
    | succ n =>
      obtain ⟨d, hdd⟩ := runThetaPhases_couple _ _ _ _ (n + 1) st.phaseOffset stepC
        (fun acc cur => evalSem_frame step φ _ cur) contC
        (fun v cur => evalSem_frame cont φ _ cur) fuel 0
        (evalExpr φ (splitDeltaEnv sp δ).1 x) st hb
      refine ⟨d, fun T₂ hT => ?_⟩
      have e := hdd T₂ hT
      simp only [evalSem]
      rw [← hi]
      exact e
  | memLoad _ _ _ _ _ _ _ _ => cases he
  | memStore _ _ _ _ _ _ _ _ => cases he
  | specCapCheck _ _ _ _ _ _ => cases he
  | parCommit _ _ _ _ _ _ _ => cases he
  | fillCut _ _ _ _ _ _ _ _ _ _ => cases he

/-- **Pad coupling.** For an admitted public-result term, two environments
that agree on public entries and a state with the default blinder, there are
per-nonce xor offsets such that every tape equal to the first one shifted by
those offsets on the consumed nonces makes the second run reproduce the first
run's result, observations and final state, up to the tape field itself. -/
theorem evalSem_pad_coupling (wOk : Ty S → Bool)
    (hw : ∀ t : Ty S, wOk t = true → ∀ x y : t.denote,
      (t.encodeWords x).length = (t.encodeWords y).length)
    (e : Term S Φ D p q a .pub) (he : e.isPadSafe wOk = true)
    (φ ψ : PhiEnv Φ) (hp : PhiPubEq φ ψ) (δ ε : DeltaEnv D) (hd : DeltaPubEq δ ε)
    (st : MachineState) (hb : st.blindCommit = defaultBlindCommit) :
    ∃ d : Nat → BlindPads, ∀ T₂ : Nat → Option BlindPads,
      TapeShift st.padTape T₂ d st.blindNonce (outcomeState (evalSem φ δ st e).1).blindNonce →
        evalSem ψ ε (retape T₂ st) e = retapeOut T₂ (evalSem φ δ st e) :=
  padCoupling_aux wOk hw e rfl he φ ψ hp δ ε hd st hb

/-- The coupled tape exists: shift every nonce of the first tape by its offset.
Each shift is an involution on pad streams (`xorPads_involutive`). -/
theorem evalSem_pad_coupling_tape (wOk : Ty S → Bool)
    (hw : ∀ t : Ty S, wOk t = true → ∀ x y : t.denote,
      (t.encodeWords x).length = (t.encodeWords y).length)
    (e : Term S Φ D p q a .pub) (he : e.isPadSafe wOk = true)
    (φ ψ : PhiEnv Φ) (hp : PhiPubEq φ ψ) (δ ε : DeltaEnv D) (hd : DeltaPubEq δ ε)
    (st : MachineState) (hb : st.blindCommit = defaultBlindCommit) :
    ∃ d : Nat → BlindPads,
      evalSem ψ ε (retape (fun n => (st.padTape n).map (xorPads (d n))) st) e =
        retapeOut (fun n => (st.padTape n).map (xorPads (d n))) (evalSem φ δ st e) := by
  obtain ⟨d, h⟩ := evalSem_pad_coupling wOk hw e he φ ψ hp δ ε hd st hb
  exact ⟨d, h _ (fun _ _ _ => rfl)⟩

/-! ## A structural width test -/

theorem natToFixedWords_length : ∀ (k n : Nat), (natToFixedWords k n).length = k
  | 0, _ => rfl
  | k + 1, n => congrArg Nat.succ (natToFixedWords_length k (n / 18446744073709551616))

/-- Types built from the unit, Booleans, words, addresses and capabilities by
products, committed cells and shared-need wrappers. Their encoding has a
length fixed by the type. Sums, algebraic carriers and parked cuts are left
to a caller-supplied test. -/
@[expose] def Ty.fixedWidth : Ty S → Bool
  | .unit | .bool | .word _ | .addr | .cap => true
  | .prod x y => x.fixedWidth && y.fixedWidth
  | .downPos x | .sharedNeed x => x.fixedWidth
  | _ => false

theorem Ty.fixedWidth_length : (t : Ty S) → t.fixedWidth = true → ∀ x y : t.denote,
    (t.encodeWords x).length = (t.encodeWords y).length
  | .unit, _, _, _ => rfl
  | .bool, _, x, y => by cases x <;> cases y <;> rfl
  | .word w, _, x, y => by
    simp only [Ty.encodeWords]
    split
    · rfl
    · rw [natToFixedWords_length, natToFixedWords_length]
  | .addr, _, _, _ => rfl
  | .cap, _, _, _ => rfl
  | .prod t u, h, (x₁, x₂), (y₁, y₂) => by
    obtain ⟨ht, hu⟩ := Bool.and_eq_true _ _ |>.mp h
    simp only [Ty.encodeWords, List.length_cons, List.length_append,
      Ty.fixedWidth_length t ht x₁ y₁, Ty.fixedWidth_length u hu x₂ y₂]
  | .downPos t, h, x, y => by
    simp only [Ty.encodeWords, List.length_cons, Ty.fixedWidth_length t h x.val y.val]
  | .sharedNeed t, h, x, y => Ty.fixedWidth_length t h x y
  | .alg _, h, _, _ => by cases h
  | .sum _ _, h, _, _ => by cases h
  | .upNeg _, h, _, _ => by cases h
  | .coCut _ _, h, _, _ => by cases h

/-- The coupling theorem with the structural width test. -/
theorem evalSem_pad_coupling_fixedWidth (e : Term S Φ D p q a .pub)
    (he : e.isPadSafe Ty.fixedWidth = true)
    (φ ψ : PhiEnv Φ) (hp : PhiPubEq φ ψ) (δ ε : DeltaEnv D) (hd : DeltaPubEq δ ε)
    (st : MachineState) (hb : st.blindCommit = defaultBlindCommit) :
    ∃ d : Nat → BlindPads,
      evalSem ψ ε (retape (fun n => (st.padTape n).map (xorPads (d n))) st) e =
        retapeOut (fun n => (st.padTape n).map (xorPads (d n))) (evalSem φ δ st e) :=
  evalSem_pad_coupling_tape Ty.fixedWidth Ty.fixedWidth_length e he φ ψ hp δ ε hd st hb

end Aurora.Core.Syntax

end
