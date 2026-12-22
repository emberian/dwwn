module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/
public import Aurora.Core.MeterBound

/-! # Hidden commitments under fresh pads

`Term.isIfcSafe` refuses every commitment to a hidden value, because two runs
on the same pad tape publish different masked words. This module treats that
case: the pad tape is the randomness, and two runs on publicly equal inputs
are related by a bijection on tapes.

A blinded `shiftCommit` under the default blinder publishes, at pad nonce `n`,
the tag, the phase, the holder, a mode word, and when `padTape n` is present
the payload length and the payload words xor-ed with that stream.

* `Term.isPadSafe hidOk` is `Term.isIfcSafe` with one more case: a hidden
  payload may be committed when `hidOk` accepts its type. With `hidOk`
  constantly false it is `isIfcSafe` (`Term.isPadSafe_none`).
* `Term.padLog` records, for a pair of runs, the two payloads committed at
  each nonce. `Term.padMap` shifts the stream at every nonce by the pair
  recorded there (`shiftBlindPads`); `Term.padUnmap` is its inverse.
* `evalSem_pad_bijection`: for an admitted term, publicly equal environments
  and the default blinder, `padMap` and `padUnmap` are mutually inverse, and
  for every tape `T` the second run on `padMap T` returns the first run's
  result on `T` with the tape field replaced: the same value or trap, the same
  observations, and a final state equal in every field but `padTape`.
* `Term.padLog_prefix`: the pair at nonce `n` depends on the tape only through
  its entries below `n`. This is why the family of shifts is a bijection, and
  it is what makes the map preserve a product distribution on tapes whose
  factors are invariant under xor shifts.
* `evalSem_pad_events`: every predicate on the public output holds on `T` for
  the first run exactly when it holds on `padMap T` for the second.

The hypothesis on `hidOk` is that the encoded length of an accepted type does
not depend on the value. The length is a transcript word, and
`defaultBlindCommit_length` shows that payloads of different lengths are told
apart under every pair of streams. A nonce without a stream publishes no
payload in either run, and whether a nonce has one is visible in both.
-/

public section
namespace Aurora.Core.Syntax
open Aurora.Prelude Aurora.Core

variable {S : AlgSig} {Φ : List (Ty S × SecrecyLabel)}
  {D : List (BindEntry S)} {p q : Nat} {a : Ty S} {s : SecrecyLabel}

/-! ## Pads and tapes -/

/-- A pad tape: one optional pad stream per commitment nonce. -/
abbrev PadTape := Nat → Option BlindPads

/-- The payloads the first and the second run commit at one nonce. -/
abbrev PadPair := List UInt64 × List UInt64

private theorem xor_shift_word' (x y pad : UInt64) : x ^^^ pad = y ^^^ (pad ^^^ (x ^^^ y)) := by
  apply UInt64.eq_of_toBitVec_eq
  simp only [UInt64.toBitVec_xor]
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp only [BitVec.getLsbD_xor]
  cases x.toBitVec.getLsbD i <;> cases y.toBitVec.getLsbD i <;>
    cases pad.toBitVec.getLsbD i <;> rfl

private theorem maskWords_shift' (xs ys : List UInt64) (h : xs.length = ys.length)
    (pads : BlindPads) :
    maskWords pads xs = maskWords (shiftBlindPads xs ys pads) ys := by
  induction xs generalizing ys pads with
  | nil => cases ys <;> first | rfl | cases h
  | cons x xs ih =>
    cases ys with
    | nil => cases h
    | cons y ys =>
      rw [maskWords, maskWords]
      exact congr (congrArg List.cons (xor_shift_word' x y (pads 0)))
        (ih ys (Nat.succ.inj h) (fun i => pads (i + 1)))

theorem defaultBlindCommit_shift (tag : UInt64) (phase : Nat) (holder : CommitHolder)
    (xs ys : List UInt64) (h : xs.length = ys.length) (pads : Option BlindPads) :
    defaultBlindCommit tag phase holder ys (pads.map (shiftBlindPads xs ys)) =
      defaultBlindCommit tag phase holder xs pads := by
  cases pads with
  | none => rfl
  | some stream => simp only [defaultBlindCommit, Option.map_some, h, maskWords_shift' xs ys h]

theorem shiftBlindPads_same (xs : List UInt64) (pads : BlindPads) :
    shiftBlindPads xs xs pads = pads := by
  funext i
  simp only [shiftBlindPads, UInt64.xor_self, UInt64.xor_zero]

/-- The shift changes no pad word at or beyond both payload lengths. -/
theorem shiftBlindPads_beyond (xs ys : List UInt64) (pads : BlindPads) (i : Nat)
    (hx : xs.length ≤ i) (hy : ys.length ≤ i) : shiftBlindPads xs ys pads i = pads i := by
  simp only [shiftBlindPads, List.getElem?_eq_none hx, List.getElem?_eq_none hy,
    Option.getD_none, UInt64.xor_self, UInt64.xor_zero]

theorem maskWords_length (pads : BlindPads) (xs : List UInt64) :
    (maskWords pads xs).length = xs.length := by
  induction xs generalizing pads with
  | nil => rfl
  | cons x xs ih => rw [maskWords, List.length_cons, List.length_cons, ih]

/-- A provisioned commitment has five framing words and one word per payload
word, so payloads of different lengths are told apart under every pair of
streams. -/
theorem defaultBlindCommit_length (tag : UInt64) (phase : Nat) (holder : CommitHolder)
    (xs : List UInt64) (pads : BlindPads) :
    (defaultBlindCommit tag phase holder xs (some pads)).length = xs.length + 5 := by
  simp only [defaultBlindCommit, List.length_cons, maskWords_length]

/-- Shift the stream at every nonce by the payload pair recorded there. -/
@[expose] def shiftTape (d : Nat → PadPair) (T : PadTape) : PadTape :=
  fun n => (T n).map (shiftBlindPads (d n).1 (d n).2)

/-! ## A triangular family of shifts is a bijection

`d T n` is the payload pair at nonce `n` when the first run uses tape `T`.
When it depends on `T` only below `n`, the map `T ↦ shiftTape (d T) T` is
inverted nonce by nonce. -/

/-- The first `k` nonces of the preimage of `T`; from `k` on it is still `T`. -/
@[expose] def unshiftPrefix (d : PadTape → Nat → PadPair) (T : PadTape) : Nat → PadTape
  | 0 => T
  | k + 1 => fun m =>
    if m = k then
      (T k).map (shiftBlindPads (d (unshiftPrefix d T k) k).1 (d (unshiftPrefix d T k) k).2)
    else unshiftPrefix d T k m

/-- The preimage of `T` under `T ↦ shiftTape (d T) T`. -/
@[expose] def unshiftTape (d : PadTape → Nat → PadPair) (T : PadTape) : PadTape :=
  fun n => unshiftPrefix d T (n + 1) n

theorem unshiftPrefix_lt (d : PadTape → Nat → PadPair) (T : PadTape) :
    ∀ (k m : Nat), m < k → unshiftPrefix d T k m = unshiftTape d T m
  | 0, m, h => absurd h (Nat.not_lt_zero m)
  | k + 1, m, h => by
    by_cases hm : m = k
    · subst hm; rfl
    · show (if m = k then _ else unshiftPrefix d T k m) = unshiftTape d T m
      rw [if_neg hm]
      exact unshiftPrefix_lt d T k m (by omega)

theorem unshiftTape_apply (d : PadTape → Nat → PadPair)
    (hd : ∀ (T T' : PadTape) (n : Nat), (∀ m, m < n → T' m = T m) → d T' n = d T n)
    (T : PadTape) (n : Nat) :
    unshiftTape d T n =
      (T n).map (shiftBlindPads (d (unshiftTape d T) n).1 (d (unshiftTape d T) n).2) := by
  have e : d (unshiftTape d T) n = d (unshiftPrefix d T n) n :=
    hd (unshiftPrefix d T n) (unshiftTape d T) n
      (fun m hm => (unshiftPrefix_lt d T n m hm).symm)
  rw [e]
  show (if n = n then _ else _) = _
  rw [if_pos rfl]

theorem shiftTape_unshiftTape (d : PadTape → Nat → PadPair)
    (hd : ∀ (T T' : PadTape) (n : Nat), (∀ m, m < n → T' m = T m) → d T' n = d T n)
    (T : PadTape) : shiftTape (d (unshiftTape d T)) (unshiftTape d T) = T := by
  funext n
  show (unshiftTape d T n).map _ = T n
  rw [unshiftTape_apply d hd T n]
  cases T n with
  | none => rfl
  | some pads => exact congrArg some (shiftBlindPads_involutive _ _ pads)

theorem unshiftTape_shiftTape (d : PadTape → Nat → PadPair)
    (hd : ∀ (T T' : PadTape) (n : Nat), (∀ m, m < n → T' m = T m) → d T' n = d T n)
    (T : PadTape) : unshiftTape d (shiftTape (d T) T) = T := by
  have key : ∀ (n m : Nat), m < n → unshiftTape d (shiftTape (d T) T) m = T m := by
    intro n
    induction n with
    | zero => intro m hm; exact absurd hm (Nat.not_lt_zero m)
    | succ k ih =>
      intro m hm
      by_cases hmk : m = k
      · subst hmk
        rw [unshiftTape_apply d hd]
        have e : d (unshiftTape d (shiftTape (d T) T)) m = d T m := hd T _ m ih
        rw [e]
        show ((T m).map _).map _ = T m
        cases T m with
        | none => rfl
        | some pads => exact congrArg some (shiftBlindPads_involutive _ _ pads)
      · exact ih m (by omega)
  funext n
  exact key (n + 1) n (Nat.lt_succ_self n)

/-! ## Tapes and outcomes -/

/-- Replace the pad tape of a state. -/
@[expose] def retape (T : PadTape) (st : MachineState) : MachineState :=
  { st with padTape := T }

/-- Replace the pad tape in the final state of an outcome. -/
@[expose] def retapeOut {α : Type} (T : PadTape) :
    StepOutcome α × StepObs → StepOutcome α × StepObs
  | (.ok v st, o) => (.ok v (retape T st), o)
  | (.trapped r st, o) => (.trapped r (retape T st), o)

theorem retapeOut_pre {α : Type} (T : PadTape) (pre pre' : StepObs)
    (r r' : StepOutcome α × StepObs) (hp : pre' = pre) (h : r' = retapeOut T r) :
    (r'.1, pre'.append r'.2) = retapeOut T (r.1, pre.append r.2) := by
  subst hp
  subst h
  obtain ⟨o, obs⟩ := r
  cases o <;> rfl

theorem retapeOut_ok {α : Type} (T : PadTape) (v : α) (st : MachineState)
    (o : StepObs) : retapeOut T (.ok v st, o) = (.ok v (retape T st), o) := rfl

theorem retapeOut_trapped {α : Type} (T : PadTape) (r : TrapReason)
    (st : MachineState) (o : StepObs) :
    retapeOut (α := α) T (.trapped r st, o) = (.trapped r (retape T st), o) := rfl

/-- As `retapeOut_pre`, when the second run reaches its continuation in a
state that is only propositionally the retaped one. -/
theorem retapeOut_pre_state {α : Type} (T : PadTape) (pre pre' : StepObs)
    (st st' : MachineState) (g : MachineState → StepOutcome α × StepObs)
    (r : StepOutcome α × StepObs) (hs : st' = st) (hp : pre' = pre)
    (h : g st = retapeOut T r) :
    ((g st').1, pre'.append (g st').2) = retapeOut T (r.1, pre.append r.2) := by
  subst hs
  exact retapeOut_pre T pre pre' r (g st') hp h

theorem retapeOut_retapeOut {α : Type} (T T' : PadTape) (r : StepOutcome α × StepObs) :
    retapeOut T' (retapeOut T r) = retapeOut T' r := by
  obtain ⟨o, obs⟩ := r
  cases o <;> rfl

theorem outcomeState_retapeOut {α : Type} (T : PadTape) (r : StepOutcome α × StepObs) :
    outcomeState (retapeOut T r).1 = retape T (outcomeState r.1) := by
  obtain ⟨o, obs⟩ := r
  cases o <;> rfl

/-- Join two logs at a nonce. -/
@[expose] def joinLog (mid : Nat) (l₁ l₂ : Nat → PadPair) : Nat → PadPair :=
  fun m => if m < mid then l₁ m else l₂ m

theorem joinLog_lt {mid n : Nat} (h : n < mid) (l₁ l₂ : Nat → PadPair) :
    joinLog mid l₁ l₂ n = l₁ n := if_pos h

theorem joinLog_ge {mid n : Nat} (h : ¬ n < mid) (l₁ l₂ : Nat → PadPair) :
    joinLog mid l₁ l₂ n = l₂ n := if_neg h

theorem joinLog_diag {mid n : Nat} {l₁ l₂ : Nat → PadPair} (h₁ : (l₁ n).1 = (l₁ n).2)
    (h₂ : (l₂ n).1 = (l₂ n).2) : (joinLog mid l₁ l₂ n).1 = (joinLog mid l₁ l₂ n).2 := by
  by_cases h : n < mid
  · rw [joinLog_lt h]; exact h₁
  · rw [joinLog_ge h]; exact h₂

/-- On nonces `lo ≤ n < hi` the second tape is the first shifted by the pair
recorded at `n`. -/
@[expose] def TapeShift (T₁ T₂ : PadTape) (d : Nat → PadPair) (lo hi : Nat) : Prop :=
  ∀ n, lo ≤ n → n < hi → T₂ n = (T₁ n).map (shiftBlindPads (d n).1 (d n).2)

theorem TapeShift.left {T₁ T₂ : PadTape} {d₁ d₂ : Nat → PadPair} {lo mid hi : Nat}
    (h : TapeShift T₁ T₂ (joinLog mid d₁ d₂) lo hi) (hmid : mid ≤ hi) :
    TapeShift T₁ T₂ d₁ lo mid := by
  intro n hlo hn
  have := h n hlo (Nat.lt_of_lt_of_le hn hmid)
  rw [joinLog_lt hn] at this
  exact this

theorem TapeShift.right {T₁ T₂ : PadTape} {d₁ d₂ : Nat → PadPair} {lo mid hi : Nat}
    (h : TapeShift T₁ T₂ (joinLog mid d₁ d₂) lo hi) (hlo : lo ≤ mid) :
    TapeShift T₁ T₂ d₂ mid hi := by
  intro n hn hhi
  have := h n (Nat.le_trans hlo hn) hhi
  rw [joinLog_ge (Nat.not_lt_of_ge hn)] at this
  exact this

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

/-! ## Sequencing

Three places in `evalSem` run one computation and continue from its final
state: `letPhi` and the two loop drivers. `seqRun` is their common shape and
`seqLog` the log of such a composite. -/

/-- A state-indexed computation. -/
abbrev StRun (α : Type) := MachineState → StepOutcome α × StepObs

/-- The payload pairs of a state-indexed pair of computations. -/
abbrev StLog := MachineState → Nat → PadPair

/-- Every run leaves the tape and the blinder alone and does not decrease the nonce. -/
@[expose] def Framed {α : Type} (f : StRun α) : Prop :=
  ∀ st, StRel st (outcomeState (f st).1)

/-- From a state with the default blinder, any second tape that is the first
one shifted by the log on the consumed nonces makes the second computation
reproduce the first up to the tape field. -/
@[expose] def Transports {α : Type} (f₁ f₂ : StRun α) (l : StLog) : Prop :=
  ∀ st : MachineState, st.blindCommit = defaultBlindCommit → ∀ T₂ : PadTape,
    TapeShift st.padTape T₂ (l st) st.blindNonce (outcomeState (f₁ st).1).blindNonce →
      f₂ (retape T₂ st) = retapeOut T₂ (f₁ st)

/-- A run reads the tape only at the nonces it consumes. -/
@[expose] def TapeLocal {α : Type} (f : StRun α) : Prop :=
  ∀ st : MachineState, st.blindCommit = defaultBlindCommit → ∀ T : PadTape,
    (∀ n, st.blindNonce ≤ n → n < (outcomeState (f st).1).blindNonce → T n = st.padTape n) →
      f (retape T st) = retapeOut T (f st)

/-- The pair at nonce `n` depends on the tape only below `n`. -/
@[expose] def PrefixLog (l : StLog) : Prop :=
  ∀ st : MachineState, st.blindCommit = defaultBlindCommit → ∀ (T : PadTape) (n : Nat),
    (∀ m, m < n → T m = st.padTape m) → l (retape T st) n = l st n

/-- Both runs commit the same payload at every nonce. -/
@[expose] def DiagLog (l : StLog) : Prop := ∀ st n, (l st n).1 = (l st n).2

theorem Transports.tapeLocal {α : Type} {f : StRun α} {l : StLog} (h : Transports f f l)
    (hd : DiagLog l) : TapeLocal f := by
  intro st hb T hT
  apply h st hb T
  intro n hlo hhi
  rw [hT n hlo hhi, hd st n]
  cases st.padTape n with
  | none => rfl
  | some pads => exact congrArg some (shiftBlindPads_same _ pads).symm

theorem endNonce_retapeOut {α : Type} (T : PadTape) (r : StepOutcome α × StepObs) :
    (outcomeState (retapeOut T r).1).blindNonce = (outcomeState r.1).blindNonce := by
  rw [outcomeState_retapeOut]; rfl

/-- Run `f`, then continue with `g` on its value and final state. `fin`
adjusts the state of a trap in `f`. -/
@[expose] def seqRun {α β : Type} (fin : MachineState → MachineState) (f : StRun α)
    (g : α → StRun β) (st : MachineState) : StepOutcome β × StepObs :=
  match f st with
  | (.trapped r t, obs) => (.trapped r (fin t), obs)
  | (.ok v mid, obs) => ((g v mid).1, obs.append (g v mid).2)

/-- The log of `seqRun`: the log of `f`, then that of the continuation from
the nonce `f` ends at. -/
@[expose] def seqLog {α : Type} (f : StRun α) (l₁ : StLog) (l₂ : α → StLog)
    (st : MachineState) : Nat → PadPair :=
  match (f st).1 with
  | .trapped _ _ => l₁ st
  | .ok v mid => joinLog mid.blindNonce (l₁ st) (l₂ v mid)

theorem seqRun_trapped {α β : Type} {fin : MachineState → MachineState} {f : StRun α}
    {g : α → StRun β} {st t : MachineState} {r : TrapReason} {obs : StepObs}
    (h : f st = (.trapped r t, obs)) : seqRun fin f g st = (.trapped r (fin t), obs) := by
  simp only [seqRun, h]

theorem seqRun_ok {α β : Type} {fin : MachineState → MachineState} {f : StRun α}
    {g : α → StRun β} {st mid : MachineState} {v : α} {obs : StepObs}
    (h : f st = (.ok v mid, obs)) :
    seqRun fin f g st = ((g v mid).1, obs.append (g v mid).2) := by
  simp only [seqRun, h]

theorem seqLog_trapped {α : Type} {f : StRun α} {l₁ : StLog} {l₂ : α → StLog}
    {st t : MachineState} {r : TrapReason} {obs : StepObs}
    (h : f st = (.trapped r t, obs)) : seqLog f l₁ l₂ st = l₁ st := by
  simp only [seqLog, h]

theorem seqLog_ok {α : Type} {f : StRun α} {l₁ : StLog} {l₂ : α → StLog}
    {st mid : MachineState} {v : α} {obs : StepObs}
    (h : f st = (.ok v mid, obs)) :
    seqLog f l₁ l₂ st = joinLog mid.blindNonce (l₁ st) (l₂ v mid) := by
  simp only [seqLog, h]

theorem seqRun_transports {α β : Type} (fin : MachineState → MachineState)
    (hfin : ∀ T t, fin (retape T t) = retape T (fin t))
    (hfn : ∀ t, (fin t).blindNonce = t.blindNonce)
    {f₁ f₂ : StRun α} {g₁ g₂ : α → StRun β} {l₁ : StLog} {l₂ : α → StLog}
    (hf : Transports f₁ f₂ l₁) (ff : Framed f₁)
    (hg : ∀ v, Transports (g₁ v) (g₂ v) (l₂ v)) (fg : ∀ v, Framed (g₁ v)) :
    Transports (seqRun fin f₁ g₁) (seqRun fin f₂ g₂) (seqLog f₁ l₁ l₂) := by
  intro st hb T₂ hT
  cases hr : f₁ st with
  | mk o obs =>
    cases o with
    | trapped reason t =>
      rw [seqRun_trapped hr, seqLog_trapped hr] at hT
      have hT' : TapeShift st.padTape T₂ (l₁ st) st.blindNonce
          (outcomeState (f₁ st).1).blindNonce := by
        intro n hlo hhi
        rw [hr] at hhi
        refine hT n hlo ?_
        show n < (fin t).blindNonce
        rw [hfn t]
        exact hhi
      have e₁ : f₂ (retape T₂ st) = (.trapped reason (retape T₂ t), obs) := by
        have := hf st hb T₂ hT'
        rw [hr] at this
        exact this
      rw [seqRun_trapped hr, seqRun_trapped e₁, hfin]
      rfl
    | ok v mid =>
      have fr : StRel st mid := by
        have := ff st
        rw [hr] at this
        exact this
      rw [seqRun_ok hr, seqLog_ok hr] at hT
      have hT' : TapeShift st.padTape T₂ (joinLog mid.blindNonce (l₁ st) (l₂ v mid))
          st.blindNonce (outcomeState (g₁ v mid).1).blindNonce := hT
      have fg' : StRel mid (outcomeState (g₁ v mid).1) := fg v mid
      have e₁ : f₂ (retape T₂ st) = (.ok v (retape T₂ mid), obs) := by
        have := hf st hb T₂ (by rw [hr]; exact hT'.left fg'.2.2)
        rw [hr] at this
        exact this
      have e₂ : g₂ v (retape T₂ mid) = retapeOut T₂ (g₁ v mid) :=
        hg v mid (fr.2.1.trans hb) T₂ (by rw [fr.1]; exact hT'.right fr.2.2)
      rw [seqRun_ok hr, seqRun_ok e₁]
      exact retapeOut_pre T₂ obs obs (g₁ v mid) (g₂ v (retape T₂ mid)) rfl e₂

theorem seqLog_diag {α : Type} {f : StRun α} {l₁ : StLog} {l₂ : α → StLog}
    (h₁ : DiagLog l₁) (h₂ : ∀ v, DiagLog (l₂ v)) : DiagLog (seqLog f l₁ l₂) := by
  intro st n
  cases hr : f st with
  | mk o obs =>
    cases o with
    | trapped r t => rw [seqLog_trapped hr]; exact h₁ st n
    | ok v mid => rw [seqLog_ok hr]; exact joinLog_diag (h₁ st n) (h₂ v mid n)

theorem retape_self (T : PadTape) (st : MachineState) : retape st.padTape (retape T st) = st :=
  rfl

theorem seqLog_prefix {α : Type} {f : StRun α} {l₁ : StLog} {l₂ : α → StLog}
    (hloc : TapeLocal f) (ff : Framed f) (h₁ : PrefixLog l₁) (h₂ : ∀ v, PrefixLog (l₂ v)) :
    PrefixLog (seqLog f l₁ l₂) := by
  intro st hb T n hT
  cases hr : f st with
  | mk o obs =>
    cases hr' : f (retape T st) with
    | mk o' obs' =>
      by_cases hle : (outcomeState o).blindNonce ≤ n
      · have e : f (retape T st) = retapeOut T (o, obs) := by
          have := hloc st hb T (fun m _ hm =>
            hT m (Nat.lt_of_lt_of_le (by rw [hr] at hm; exact hm) hle))
          rw [hr] at this
          exact this
        cases o with
        | trapped r t =>
          have e' : f (retape T st) = (.trapped r (retape T t), obs) := e
          rw [seqLog_trapped hr, seqLog_trapped e']
          exact h₁ st hb T n hT
        | ok v mid =>
          have fr : StRel st mid := by
            have := ff st
            rw [hr] at this
            exact this
          have e' : f (retape T st) = (.ok v (retape T mid), obs) := e
          rw [seqLog_ok hr, seqLog_ok e']
          show (if n < mid.blindNonce then l₁ (retape T st) n else l₂ v (retape T mid) n) =
            (if n < mid.blindNonce then l₁ st n else l₂ v mid n)
          rw [h₁ st hb T n hT,
            h₂ v mid (fr.2.1.trans hb) T n (fun m hm => (hT m hm).trans (congrFun fr.1 m).symm)]
      · have hlt : n < (outcomeState o).blindNonce := Nat.lt_of_not_le hle
        have hlt' : n < (outcomeState o').blindNonce := by
          apply Nat.lt_of_not_le
          intro hle'
          have e : f (retape st.padTape (retape T st)) =
              retapeOut st.padTape (f (retape T st)) :=
            hloc (retape T st) hb st.padTape (fun m _ hm =>
              (hT m (Nat.lt_of_lt_of_le (by rw [hr'] at hm; exact hm) hle')).symm)
          rw [retape_self, hr, hr'] at e
          have hN : (outcomeState (o, obs).1).blindNonce =
              (outcomeState (retapeOut st.padTape (o', obs')).1).blindNonce :=
            congrArg (fun r => (outcomeState r.1).blindNonce) e
          rw [endNonce_retapeOut] at hN
          have hN' : (outcomeState o).blindNonce = (outcomeState o').blindNonce := hN
          omega
        have a₁ : seqLog f l₁ l₂ st n = l₁ st n := by
          cases o with
          | trapped r t => rw [seqLog_trapped hr]
          | ok v mid => rw [seqLog_ok hr]; exact joinLog_lt hlt _ _
        have a₂ : seqLog f l₁ l₂ (retape T st) n = l₁ (retape T st) n := by
          cases o' with
          | trapped r t => rw [seqLog_trapped hr']
          | ok v mid => rw [seqLog_ok hr']; exact joinLog_lt hlt' _ _
        rw [a₁, a₂]
        exact h₁ st hb T n hT

/-! ## Loops -/

theorem runThetaLoop_succ {A B C : Type} (s : A → StRun (Sum A B)) (c : B → StRun C)
    (k : Nat) (x : A) (st : MachineState) :
    runThetaLoop s c (k + 1) x st =
      seqRun id (s x) (Sum.elim (runThetaLoop s c k) c) st := by
  rw [runThetaLoop]
  unfold seqRun
  generalize s x st = r
  obtain ⟨o, obs⟩ := r
  cases o with
  | trapped r t => rfl
  | ok v mid => cases v <;> rfl

theorem runThetaPhases_succ {A B C : Type} (s : A → StRun (Sum A B)) (c : B → StRun C)
    (stride base k i : Nat) (x : A) (st : MachineState) :
    runThetaPhases s c stride base (k + 1) i x st =
      seqRun (fun t => { t with phaseOffset := base }) (s x)
        (Sum.elim (runThetaPhases s c stride base k (i + 1))
          (fun y t => c y { t with phaseOffset := base }))
        { st with phaseOffset := base + i * stride } := by
  rw [runThetaPhases]
  unfold seqRun
  generalize s x { st with phaseOffset := base + i * stride } = r
  obtain ⟨o, obs⟩ := r
  cases o with
  | trapped r t => rfl
  | ok v mid => cases v <;> rfl

/-- The log of the unstrided loop driver. -/
@[expose] def loopLog {A B : Type} (stepFn : A → StRun (Sum A B)) (stepLog : A → StLog)
    (contLog : B → StLog) : Nat → A → StLog
  | 0, _ => fun _ _ => ([], [])
  | k + 1, acc =>
    seqLog (stepFn acc) (stepLog acc) (Sum.elim (loopLog stepFn stepLog contLog k) contLog)

/-- The log of the strided loop driver. -/
@[expose] def phasesLog {A B : Type} (stepFn : A → StRun (Sum A B)) (stepLog : A → StLog)
    (contLog : B → StLog) (stride base : Nat) : Nat → Nat → A → StLog
  | 0, _, _ => fun _ _ => ([], [])
  | k + 1, i, acc => fun st =>
    seqLog (stepFn acc) (stepLog acc)
      (Sum.elim (phasesLog stepFn stepLog contLog stride base k (i + 1))
        (fun y t => contLog y { t with phaseOffset := base }))
      { st with phaseOffset := base + i * stride }

/-- The log of `runStridedThetaLoop`. -/
@[expose] def stridedLog {A B : Type} (stride : Nat) (stepFn : A → StRun (Sum A B))
    (stepLog : A → StLog) (contLog : B → StLog) (fuel : Nat) (acc : A) (st : MachineState) :
    Nat → PadPair :=
  match stride with
  | 0 => loopLog stepFn stepLog contLog fuel acc st
  | n + 1 => phasesLog stepFn stepLog contLog (n + 1) st.phaseOffset fuel 0 acc st

theorem runThetaLoop_transports {A B C : Type} {s₁ s₂ : A → StRun (Sum A B)}
    {c₁ c₂ : B → StRun C} {sl : A → StLog} {cl : B → StLog}
    (hs : ∀ x, Transports (s₁ x) (s₂ x) (sl x)) (hsf : ∀ x, Framed (s₁ x))
    (hc : ∀ y, Transports (c₁ y) (c₂ y) (cl y)) (hcf : ∀ y, Framed (c₁ y)) :
    ∀ (fuel : Nat) (x : A),
      Transports (runThetaLoop s₁ c₁ fuel x) (runThetaLoop s₂ c₂ fuel x)
        (loopLog s₁ sl cl fuel x) := by
  intro fuel
  induction fuel with
  | zero => intro x st _ T₂ _; rfl
  | succ k ih =>
    intro x st hb T₂ hT
    have h := seqRun_transports id (fun _ _ => rfl) (fun _ => rfl) (hs x) (hsf x)
      (g₁ := Sum.elim (runThetaLoop s₁ c₁ k) c₁) (g₂ := Sum.elim (runThetaLoop s₂ c₂ k) c₂)
      (l₂ := Sum.elim (loopLog s₁ sl cl k) cl)
      (fun v => by
        cases v with
        | inl x' => exact ih x'
        | inr y => exact hc y)
      (fun v => by
        cases v with
        | inl x' => exact runThetaLoop_frame s₁ c₁ hsf hcf k x'
        | inr y => exact hcf y)
    rw [runThetaLoop_succ] at hT
    rw [runThetaLoop_succ, runThetaLoop_succ]
    exact h st hb T₂ hT

theorem runThetaPhases_transports {A B C : Type} {s₁ s₂ : A → StRun (Sum A B)}
    {c₁ c₂ : B → StRun C} {sl : A → StLog} {cl : B → StLog} (stride base : Nat)
    (hs : ∀ x, Transports (s₁ x) (s₂ x) (sl x)) (hsf : ∀ x, Framed (s₁ x))
    (hc : ∀ y, Transports (c₁ y) (c₂ y) (cl y)) (hcf : ∀ y, Framed (c₁ y)) :
    ∀ (fuel i : Nat) (x : A),
      Transports (runThetaPhases s₁ c₁ stride base fuel i x)
        (runThetaPhases s₂ c₂ stride base fuel i x)
        (phasesLog s₁ sl cl stride base fuel i x) := by
  intro fuel
  induction fuel with
  | zero => intro i x st _ T₂ _; rfl
  | succ k ih =>
    intro i x st hb T₂ hT
    have h := seqRun_transports (fun t => { t with phaseOffset := base })
      (fun _ _ => rfl) (fun _ => rfl) (hs x) (hsf x)
      (g₁ := Sum.elim (runThetaPhases s₁ c₁ stride base k (i + 1))
        (fun y t => c₁ y { t with phaseOffset := base }))
      (g₂ := Sum.elim (runThetaPhases s₂ c₂ stride base k (i + 1))
        (fun y t => c₂ y { t with phaseOffset := base }))
      (l₂ := Sum.elim (phasesLog s₁ sl cl stride base k (i + 1))
        (fun y t => cl y { t with phaseOffset := base }))
      (fun v => by
        cases v with
        | inl x' => exact ih (i + 1) x'
        | inr y => exact fun t hb' T hT' => hc y { t with phaseOffset := base } hb' T hT')
      (fun v => by
        cases v with
        | inl x' => exact runThetaPhases_frame s₁ c₁ stride base hsf hcf k (i + 1) x'
        | inr y => exact fun t => hcf y { t with phaseOffset := base })
    rw [runThetaPhases_succ] at hT
    rw [runThetaPhases_succ, runThetaPhases_succ]
    exact h { st with phaseOffset := base + i * stride } hb T₂ hT

theorem loopLog_diag {A B : Type} {s : A → StRun (Sum A B)} {sl : A → StLog} {cl : B → StLog}
    (hs : ∀ x, DiagLog (sl x)) (hc : ∀ y, DiagLog (cl y)) :
    ∀ (fuel : Nat) (x : A), DiagLog (loopLog s sl cl fuel x) := by
  intro fuel
  induction fuel with
  | zero => intro x st n; rfl
  | succ k ih =>
    intro x
    exact seqLog_diag (hs x) (fun v => by
      cases v with
      | inl x' => exact ih x'
      | inr y => exact hc y)

theorem phasesLog_diag {A B : Type} {s : A → StRun (Sum A B)} {sl : A → StLog} {cl : B → StLog}
    (stride base : Nat) (hs : ∀ x, DiagLog (sl x)) (hc : ∀ y, DiagLog (cl y)) :
    ∀ (fuel i : Nat) (x : A), DiagLog (phasesLog s sl cl stride base fuel i x) := by
  intro fuel
  induction fuel with
  | zero => intro i x st n; rfl
  | succ k ih =>
    intro i x st n
    exact seqLog_diag (hs x) (fun v => by
      cases v with
      | inl x' => exact ih (i + 1) x'
      | inr y => exact fun t m => hc y { t with phaseOffset := base } m)
      { st with phaseOffset := base + i * stride } n

theorem loopLog_prefix {A B : Type} {s : A → StRun (Sum A B)} {sl : A → StLog} {cl : B → StLog}
    (hloc : ∀ x, TapeLocal (s x)) (hsf : ∀ x, Framed (s x))
    (hs : ∀ x, PrefixLog (sl x)) (hc : ∀ y, PrefixLog (cl y)) :
    ∀ (fuel : Nat) (x : A), PrefixLog (loopLog s sl cl fuel x) := by
  intro fuel
  induction fuel with
  | zero => intro x st _ T n _; rfl
  | succ k ih =>
    intro x
    exact seqLog_prefix (hloc x) (hsf x) (hs x) (fun v => by
      cases v with
      | inl x' => exact ih x'
      | inr y => exact hc y)

theorem phasesLog_prefix {A B : Type} {s : A → StRun (Sum A B)} {sl : A → StLog}
    {cl : B → StLog} (stride base : Nat)
    (hloc : ∀ x, TapeLocal (s x)) (hsf : ∀ x, Framed (s x))
    (hs : ∀ x, PrefixLog (sl x)) (hc : ∀ y, PrefixLog (cl y)) :
    ∀ (fuel i : Nat) (x : A), PrefixLog (phasesLog s sl cl stride base fuel i x) := by
  intro fuel
  induction fuel with
  | zero => intro i x st _ T n _; rfl
  | succ k ih =>
    intro i x st hb T n hT
    exact seqLog_prefix (hloc x) (hsf x) (hs x) (fun v => by
      cases v with
      | inl x' => exact ih (i + 1) x'
      | inr y => exact fun t hb' T' n' hT' => hc y { t with phaseOffset := base } hb' T' n' hT')
      { st with phaseOffset := base + i * stride } hb T n hT

/-! ## The admission check -/

/-- `Term.isIfcSafe` with one more case: a commitment to a hidden value is
admitted when `hidOk` accepts the payload type. Every other constructor is
checked exactly as `isIfcSafe` checks it. -/
@[expose] def Term.isPadSafe (hidOk : Ty S → Bool) {Φ : List (Ty S × SecrecyLabel)}
    {D : List (BindEntry S)} {p q : Nat} {a : Ty S} {s : SecrecyLabel} :
    Term S Φ D p q a s → Bool
  | .ret .. | .parkCut .. => true
  | .letNeed _ _ _ _ k | .letPair _ _ _ _ _ _ k | .readReg _ _ _ k | .readPc _ _ k
  | .memLoad _ _ _ _ _ _ k | .specCapCheck _ _ _ _ k | .squeezeChallenge _ _ _ k
  | .bridgeCut _ _ _ _ _ _ _ _ k => k.isPadSafe hidOk
  | .letPhi _ x k => x.isPadSafe hidOk && k.isPadSafe hidOk
  | .gammaMux (secCond := l) _ _ x y | .caseSum (secP := l) _ _ _ _ _ _ x y =>
      l.le s && (l == .pub || (x.justReturns && y.justReturns)) &&
        x.isPadSafe hidOk && y.isPadSafe hidOk
  | .thetaLoop _ _ _ step k => s.le .pub && step.isPadSafe hidOk && k.isPadSafe hidOk
  | .parCommit _ _ w _ _ k => w.isIfcSafe && k.isPadSafe hidOk
  | .memStore _ _ _ _ _ val k => val.isPublic && k.isPadSafe hidOk
  | .fillCut _ _ _ _ _ _ _ _ k => s.le .pub && k.isPadSafe hidOk
  | .shiftCommit (a := t) _ _ _ _ _ x k => (x.isPublic || hidOk t) && k.isPadSafe hidOk

/-- With no hidden payload type accepted, the check is `isIfcSafe`. -/
theorem Term.isPadSafe_none (e : Term S Φ D p q a s) :
    e.isPadSafe (fun _ => false) = e.isIfcSafe := by
  induction e <;> simp_all [Term.isPadSafe, Term.isIfcSafe]

/-- Accepting more hidden payload types accepts more terms. -/
theorem Term.isPadSafe_mono {h₁ h₂ : Ty S → Bool} (hle : ∀ t, h₁ t = true → h₂ t = true)
    (e : Term S Φ D p q a s) : e.isPadSafe h₁ = true → e.isPadSafe h₂ = true := by
  induction e with
  | shiftCommit _ _ _ _ _ x _ ih =>
    simp only [Term.isPadSafe, Bool.and_eq_true, Bool.or_eq_true]
    exact fun h => ⟨h.1.imp id (hle _), ih h.2⟩
  | _ => simp_all [Term.isPadSafe]

/-- Everything `isIfcSafe` accepts is accepted, whatever `hidOk` is. -/
theorem Term.isPadSafe_of_isIfcSafe (hidOk : Ty S → Bool) (e : Term S Φ D p q a s)
    (h : e.isIfcSafe = true) : e.isPadSafe hidOk = true :=
  e.isPadSafe_mono (h₁ := fun _ => false) (fun _ hf => nomatch hf)
    (by rw [e.isPadSafe_none]; exact h)

/-! ## The payload log -/

/-- The payloads two runs commit at each pad nonce: the first run with `φ`,
`δ` from the state `st`, the second with `ψ`, `ε` from the same state on a
tape coupled to the first. The control flow followed is the first run's.
A nonce at which nothing is committed carries the empty pair. -/
@[expose] def Term.padLog {Φ : List (Ty S × SecrecyLabel)} {D : List (BindEntry S)}
    {p q : Nat} {a : Ty S} {s : SecrecyLabel}
    (φ ψ : PhiEnv Φ) (δ ε : DeltaEnv D) (st : MachineState) :
    Term S Φ D p q a s → Nat → PadPair
  | .ret .. | .parkCut .. => fun _ => ([], [])
  | .letNeed (a := t) (secA := l) g _ sp x k =>
    k.padLog φ ψ
      (.cons (mkEntryVal (ty := t) (sec := l) g (evalExpr φ (splitDeltaEnv sp δ).1 x))
        (splitDeltaEnv sp δ).2)
      (.cons (mkEntryVal (ty := t) (sec := l) g (evalExpr ψ (splitDeltaEnv sp ε).1 x))
        (splitDeltaEnv sp ε).2) st
  | .letPhi (a := t) sp x k =>
    seqLog (fun cur => evalSem φ (splitDeltaEnv sp δ).1 cur x)
      (fun cur => x.padLog φ ψ (splitDeltaEnv sp δ).1 (splitDeltaEnv sp ε).1 cur)
      (fun v mid => k.padLog (PhiEnv.cons (ty := t) (sec := .pub) v φ)
        (PhiEnv.cons (ty := t) (sec := .pub) v ψ) (splitDeltaEnv sp δ).2 (splitDeltaEnv sp ε).2 mid)
      st
  | .letPair (a₁ := t₁) (a₂ := t₂) (secP := l) g₁ g₂ _ _ sp x k =>
    k.padLog φ ψ
      (.cons (mkEntryVal (ty := t₁) (sec := l) g₁ (evalExpr φ (splitDeltaEnv sp δ).1 x).1)
        (.cons (mkEntryVal (ty := t₂) (sec := l) g₂ (evalExpr φ (splitDeltaEnv sp δ).1 x).2)
          (splitDeltaEnv sp δ).2))
      (.cons (mkEntryVal (ty := t₁) (sec := l) g₁ (evalExpr ψ (splitDeltaEnv sp ε).1 x).1)
        (.cons (mkEntryVal (ty := t₂) (sec := l) g₂ (evalExpr ψ (splitDeltaEnv sp ε).1 x).2)
          (splitDeltaEnv sp ε).2)) st
  | .shiftCommit (a := t) (secA := l) holder tag g _ sp x k =>
    if l == .pub && holder == .localProver then
      k.padLog φ ψ
        (.cons (mkEntryVal (ty := .downPos t) (sec := l) g
          ({ val := evalExpr φ (splitDeltaEnv sp δ).1 x, phase := p + st.phaseOffset } :
            CommittedCell t.denote)) (splitDeltaEnv sp δ).2)
        (.cons (mkEntryVal (ty := .downPos t) (sec := l) g
          ({ val := evalExpr ψ (splitDeltaEnv sp ε).1 x, phase := p + st.phaseOffset } :
            CommittedCell t.denote)) (splitDeltaEnv sp ε).2)
        { st with transcript := st.transcript ++
            (tag :: UInt64.ofNat (p + st.phaseOffset) ::
              t.encodeWords (evalExpr φ (splitDeltaEnv sp δ).1 x)) }
    else
      joinLog (st.blindNonce + 1)
        (fun _ => (t.encodeWords (evalExpr φ (splitDeltaEnv sp δ).1 x),
          t.encodeWords (evalExpr ψ (splitDeltaEnv sp ε).1 x)))
        (k.padLog φ ψ
          (.cons (mkEntryVal (ty := .downPos t) (sec := l) g
            ({ val := evalExpr φ (splitDeltaEnv sp δ).1 x, phase := p + st.phaseOffset } :
              CommittedCell t.denote)) (splitDeltaEnv sp δ).2)
          (.cons (mkEntryVal (ty := .downPos t) (sec := l) g
            ({ val := evalExpr ψ (splitDeltaEnv sp ε).1 x, phase := p + st.phaseOffset } :
              CommittedCell t.denote)) (splitDeltaEnv sp ε).2)
          { st with
            transcript := st.transcript ++
              st.blindCommit tag (p + st.phaseOffset) holder
                (t.encodeWords (evalExpr φ (splitDeltaEnv sp δ).1 x)) (st.padTape st.blindNonce)
            blindNonce := st.blindNonce + 1 })
  | .squeezeChallenge r _ _ k =>
    k.padLog
      (PhiEnv.cons (ty := .alg r) (sec := .pub) (S.decodeChallengeWords r
        (squeezeWords st.sponge st.transcript st.squeezeCursor (S.challengeWords r))) φ)
      (PhiEnv.cons (ty := .alg r) (sec := .pub) (S.decodeChallengeWords r
        (squeezeWords st.sponge st.transcript st.squeezeCursor (S.challengeWords r))) ψ)
      δ ε
      { st with
        transcript := st.transcript ++ (squeezeDomainMarker st.squeezeCursor ::
          squeezeWords st.sponge st.transcript st.squeezeCursor (S.challengeWords r))
        squeezeCursor := st.squeezeCursor + S.challengeWords r }
  | .readReg regId g _ k =>
    k.padLog φ ψ
      (.cons (mkEntryVal (ty := .word 64) (sec := .pub) g (st.regs regId)) δ)
      (.cons (mkEntryVal (ty := .word 64) (sec := .pub) g (st.regs regId)) ε) st
  | .readPc g _ k =>
    k.padLog φ ψ
      (.cons (mkEntryVal (ty := .addr) (sec := .pub) g st.pc) δ)
      (.cons (mkEntryVal (ty := .addr) (sec := .pub) g st.pc) ε) st
  | .memLoad space width g _ sp x k =>
    if st.meter == 0 then fun _ => ([], [])
    else
      k.padLog φ ψ
        (.cons (mkEntryVal (ty := .word 64) (sec := .pub) g
          (width.maskWord64 (st.mem space (evalExpr φ (splitDeltaEnv sp δ).1 x))))
          (splitDeltaEnv sp δ).2)
        (.cons (mkEntryVal (ty := .word 64) (sec := .pub) g
          (width.maskWord64 (st.mem space (evalExpr ψ (splitDeltaEnv sp ε).1 x))))
          (splitDeltaEnv sp ε).2)
        { st with meter := st.meter - 1 }
  | .memStore space width av sp x y k =>
    if st.meter == 0 then fun _ => ([], [])
    else
      k.padLog φ ψ (splitDeltaEnv sp δ).2 (splitDeltaEnv sp ε).2
        { st with
          mem := fun spc adr =>
            if spc == space && decide (adr.toNat =
                BitVec.toNat (evalExpr φ (splitDeltaEnv av (splitDeltaEnv sp δ).1).1 x)) then
              width.maskWord64 (evalExpr φ (splitDeltaEnv av (splitDeltaEnv sp δ).1).2 y)
            else st.mem spc adr
          meter := st.meter - 1 }
  | .specCapCheck bank rights sp x k =>
    if CapVal.bankId (evalExpr φ (splitDeltaEnv sp δ).1 x) == bank &&
        decide (u8And (CapVal.rightsBits (evalExpr φ (splitDeltaEnv sp δ).1 x)) rights =
          rights) then
      k.padLog φ ψ (splitDeltaEnv sp δ).2 (splitDeltaEnv sp ε).2 st
    else fun _ => ([], [])
  | .parCommit rp sp w none _ k =>
    if !(listNodupNat (regWriteIds w)) then fun _ => ([], [])
    else
      k.padLog φ ψ (splitDeltaEnv sp δ).2 (splitDeltaEnv sp ε).2
        { st with
          regs := applyRegUpdates st.regs
            (evalRegWriteBatch φ (splitDeltaEnv rp (splitDeltaEnv sp δ).1).1 w)
          pc := st.pc }
  | .parCommit rp sp w (some e) _ k =>
    if !(listNodupNat (regWriteIds w)) then fun _ => ([], [])
    else
      k.padLog φ ψ (splitDeltaEnv sp δ).2 (splitDeltaEnv sp ε).2
        { st with
          regs := applyRegUpdates st.regs
            (evalRegWriteBatch φ (splitDeltaEnv rp (splitDeltaEnv sp δ).1).1 w)
          pc := evalExpr φ (splitDeltaEnv rp (splitDeltaEnv sp δ).1).2 e }
  | .caseSum (a₁ := t₁) (a₂ := t₂) (secP := l) g₁ g₂ _ _ sp x left right =>
    match (evalExpr φ (splitDeltaEnv sp δ).1 x : Sum t₁.denote t₂.denote),
      (evalExpr ψ (splitDeltaEnv sp ε).1 x : Sum t₁.denote t₂.denote) with
    | .inl v, .inl w =>
      left.padLog φ ψ (.cons (mkEntryVal (ty := t₁) (sec := l) g₁ v) (splitDeltaEnv sp δ).2)
        (.cons (mkEntryVal (ty := t₁) (sec := l) g₁ w) (splitDeltaEnv sp ε).2) st
    | .inr v, .inr w =>
      right.padLog φ ψ (.cons (mkEntryVal (ty := t₂) (sec := l) g₂ v) (splitDeltaEnv sp δ).2)
        (.cons (mkEntryVal (ty := t₂) (sec := l) g₂ w) (splitDeltaEnv sp ε).2) st
    | _, _ => fun _ => ([], [])
  | .gammaMux sp c x y =>
    if @Eq Bool (evalExpr φ (splitDeltaEnv sp δ).1 c) true then
      x.padLog φ ψ (splitDeltaEnv sp δ).2 (splitDeltaEnv sp ε).2 st
    else y.padLog φ ψ (splitDeltaEnv sp δ).2 (splitDeltaEnv sp ε).2 st
  | .thetaLoop (a := t) (b := u) (sec := l) (phaseStride := stride) fuel sp x step cont =>
    stridedLog stride
      (fun acc cur => evalSem φ (.cons (mkEntryVal (ty := t) (sec := l) .lin acc) .nil) cur step)
      (fun acc cur => step.padLog φ ψ (.cons (mkEntryVal (ty := t) (sec := l) .lin acc) .nil)
        (.cons (mkEntryVal (ty := t) (sec := l) .lin acc) .nil) cur)
      (fun v cur => cont.padLog φ ψ
        (.cons (mkEntryVal (ty := u) (sec := l) .lin v) (splitDeltaEnv sp δ).2)
        (.cons (mkEntryVal (ty := u) (sec := l) .lin v) (splitDeltaEnv sp ε).2) cur)
      fuel (evalExpr φ (splitDeltaEnv sp δ).1 x) st
  | .bridgeCut (secB := l) r₁ r₂ g₁ g₂ _ _ sp x k =>
    k.padLog φ ψ
      (.cons (mkEntryVal (ty := .alg r₁) (sec := l) g₁
          (embedBitVec S r₁ (evalExpr φ (splitDeltaEnv sp δ).1 x)))
        (.cons (mkEntryVal (ty := .alg r₂) (sec := l) g₂
          (embedBitVec S r₂ (evalExpr φ (splitDeltaEnv sp δ).1 x))) (splitDeltaEnv sp δ).2))
      (.cons (mkEntryVal (ty := .alg r₁) (sec := l) g₁
          (embedBitVec S r₁ (evalExpr ψ (splitDeltaEnv sp ε).1 x)))
        (.cons (mkEntryVal (ty := .alg r₂) (sec := l) g₂
          (embedBitVec S r₂ (evalExpr ψ (splitDeltaEnv sp ε).1 x))) (splitDeltaEnv sp ε).2)) st
  | .fillCut (posA := tA) (negB := tB) g₁ g₂ _ _ sp sp' x y k =>
    if PendingCutVal.satisfiesDemand (posA := tA) (negB := tB)
        (evalExpr φ (splitDeltaEnv sp δ).1 x)
        (evalExpr φ (splitDeltaEnv sp' (splitDeltaEnv sp δ).2).1 y) then
      k.padLog φ ψ
        (.cons (mkEntryVal (ty := tA) (sec := s) g₁
          (PendingCutVal.payload (evalExpr φ (splitDeltaEnv sp δ).1 x)))
          (.cons (mkEntryVal (ty := tB) (sec := s) g₂
            (evalExpr φ (splitDeltaEnv sp' (splitDeltaEnv sp δ).2).1 y))
            (splitDeltaEnv sp' (splitDeltaEnv sp δ).2).2))
        (.cons (mkEntryVal (ty := tA) (sec := s) g₁
          (PendingCutVal.payload (evalExpr ψ (splitDeltaEnv sp ε).1 x)))
          (.cons (mkEntryVal (ty := tB) (sec := s) g₂
            (evalExpr ψ (splitDeltaEnv sp' (splitDeltaEnv sp ε).2).1 y))
            (splitDeltaEnv sp' (splitDeltaEnv sp ε).2).2)) st
    else fun _ => ([], [])

end Aurora.Core.Syntax

end
