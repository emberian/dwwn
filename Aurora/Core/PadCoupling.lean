module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/
public import Aurora.Core.MeterBound
public import Aurora.Proof.PresSquares.Adaptive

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
* With `defaultBlindCommit`, `Term.padLog_prefix` says the pair at nonce `n`
  depends on the tape only through its entries below `n`. This makes the shifts
  a bijection and preserves a product distribution on tapes whose
  factors are invariant under xor shifts.
* `evalSem_pad_events`: every predicate on the public output holds on `T` for
  the first run exactly when it holds on `padMap T` for the second.
* `Term.padMap_boxEq`: when every accepted hidden payload type encodes to at
  most `W` words, `padMap` and `padUnmap` keep each stream present or absent as
  it was and change only the first `W` words of the `Term.padNonceBound` nonces
  from the start of the run (`Term.padLog_bounded`, `evalSem_nonce_le`).
* `evalSem_pad_uniform`: over all tapes that agree with a fixed tape outside
  that box (`padBox`), every Boolean test of the tape-erased outcome accepts
  the same number of tapes in the two runs. `evalSem_pad_view_count` is the
  same count over any duplicate-free list of tapes that `padMap` and
  `padUnmap` map into itself.

The results are for terms of public result type. A choice on a hidden
condition and a loop with a hidden accumulator are refused, as in
`isIfcSafe`: the number of commitments could then depend on the hidden value.
Each per-nonce shift is an involution. The map on whole tapes is a bijection
with inverse `padUnmap` and need not be an involution, because the shift at a
nonce is read from the tape below it.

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
      rw [ite_eq_right hm]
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
  rw [ite_eq_left rfl]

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
    joinLog mid l₁ l₂ n = l₁ n := ite_eq_left h

theorem joinLog_ge {mid n : Nat} (h : ¬ n < mid) (l₁ l₂ : Nat → PadPair) :
    joinLog mid l₁ l₂ n = l₂ n := ite_eq_right h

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

/-- With `defaultBlindCommit`, a run reads only the streams at the nonces it consumes. -/
@[expose] def TapeLocal {α : Type} (f : StRun α) : Prop :=
  ∀ st : MachineState, st.blindCommit = defaultBlindCommit → ∀ T : PadTape,
    (∀ n, st.blindNonce ≤ n → n < (outcomeState (f st).1).blindNonce → T n = st.padTape n) →
      f (retape T st) = retapeOut T (f st)

/-- With `defaultBlindCommit`, the pair at nonce `n` depends on the tape only below `n`. -/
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
    let b : Bool := evalExpr φ (splitDeltaEnv sp δ).1 c
    if b then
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

/-! ## Fixed-width payload types -/

theorem natToFixedWords_length : (k n : Nat) → (natToFixedWords k n).length = k
  | 0, _ => rfl
  | k + 1, _ => congrArg Nat.succ (natToFixedWords_length k _)

/-- Structural predicate selecting types in `Ty S` whose `encodeWords` length is
independent of the runtime value across every algebraic signature `S`. -/
@[expose] def Ty.fixedWidth {S : AlgSig} : Ty S → Bool
  | .unit | .bool | .word _ | .addr | .cap => true
  | .prod a b => a.fixedWidth && b.fixedWidth
  | .downPos a | .sharedNeed a => a.fixedWidth
  | .alg _ | .sum _ _ | .upNeg _ | .coCut _ _ => false

/-- The number of words in the encoding of a fixed-width type. -/
@[expose] def Ty.padWords {S : AlgSig} : Ty S → Nat
  | .unit | .bool | .addr => 1
  | .cap => 5
  | .word w => if w == 0 then 1 else (w + 63) / 64
  | .alg r => (S.encodeWords r (S.ring r).zero).length
  | .upNeg r => (S.encodeWords r (S.ring r).zero).length + 1
  | .prod a b => a.padWords + b.padWords + 1
  | .downPos a => a.padWords + 1
  | .sharedNeed a => a.padWords
  | .sum _ _ | .coCut _ _ => 0

theorem Ty.fixedWidth_words {S : AlgSig} (t : Ty S) (ht : t.fixedWidth = true)
    (x : t.denote) : (t.encodeWords x).length = t.padWords := by
  induction t with
  | unit => cases x; rfl
  | bool => cases x <;> rfl
  | word w =>
    show (if w == 0 then [0] else natToFixedWords ((w + 63) / 64) x.toNat).length =
      (if w == 0 then 1 else (w + 63) / 64)
    by_cases h : (w == 0) = true
    · rw [ite_eq_left h, ite_eq_left h]; rfl
    · rw [ite_eq_right h, ite_eq_right h, natToFixedWords_length]
  | addr | cap => rfl
  | prod a b iha ihb =>
    obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp ht
    rcases x with ⟨x₁, x₂⟩
    simp only [Ty.encodeWords, Ty.padWords, List.length_cons, List.length_append,
      iha ha x₁, ihb hb x₂]
  | downPos a iha =>
    rcases x with ⟨vx, px⟩
    simp only [Ty.encodeWords, Ty.padWords, List.length_cons, iha ht vx]
  | sharedNeed a iha => exact iha ht x
  | alg _ | sum _ _ | upNeg _ | coCut _ _ => nomatch ht

theorem Ty.fixedWidth_length {S : AlgSig} (t : Ty S) (ht : t.fixedWidth = true)
    (x y : t.denote) : (t.encodeWords x).length = (t.encodeWords y).length :=
  (t.fixedWidth_words ht x).trans (t.fixedWidth_words ht y).symm

/-- Fixed-width regimes of `stdAlgSig` (every standard finite field and cyclotomic ring;
excludes unbounded `Int`). -/
@[expose] def StdRegime.fixedWidth : StdRegime → Bool
  | .gf2 | .gf2_64 | .gf2_192 | .fp61 | .cycloModQ => true
  | .intRing => false

theorem StdRegime.fixedWidth_length (r : StdRegime) (hr : r.fixedWidth = true)
    (x y : stdAlgSig.Carrier r) :
    (stdAlgSig.encodeWords r x).length = (stdAlgSig.encodeWords r y).length := by
  cases r with
  | gf2 => cases x <;> cases y <;> rfl
  | gf2_64 | gf2_192 | fp61 | cycloModQ => rfl
  | intRing => nomatch hr

/-- Extended fixed-width type check on `stdAlgSig`, additionally admitting hidden commitments
to finite-field elements (`.alg r`) and virtual wires (`.upNeg r`) for `r.fixedWidth`. -/
@[expose] def Ty.stdFixedWidth : Ty stdAlgSig → Bool
  | .unit | .bool | .word _ | .addr | .cap => true
  | .alg r | .upNeg r => r.fixedWidth
  | .prod a b => a.stdFixedWidth && b.stdFixedWidth
  | .downPos a | .sharedNeed a => a.stdFixedWidth
  | .sum _ _ | .coCut _ _ => false

theorem Ty.stdFixedWidth_words (t : Ty stdAlgSig) (ht : t.stdFixedWidth = true)
    (x : t.denote) : (t.encodeWords x).length = t.padWords := by
  induction t with
  | unit => cases x; rfl
  | bool => cases x <;> rfl
  | word w =>
    show (if w == 0 then [0] else natToFixedWords ((w + 63) / 64) x.toNat).length =
      (if w == 0 then 1 else (w + 63) / 64)
    by_cases h : (w == 0) = true
    · rw [ite_eq_left h, ite_eq_left h]; rfl
    · rw [ite_eq_right h, ite_eq_right h, natToFixedWords_length]
  | addr | cap => rfl
  | alg r => exact StdRegime.fixedWidth_length r ht x _
  | upNeg r =>
    rcases x with ⟨vx, dx⟩
    exact congrArg (· + 1) (StdRegime.fixedWidth_length r ht vx _)
  | prod a b iha ihb =>
    obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp ht
    rcases x with ⟨x₁, x₂⟩
    simp only [Ty.encodeWords, Ty.padWords, List.length_cons, List.length_append,
      iha ha x₁, ihb hb x₂]
  | downPos a iha =>
    rcases x with ⟨vx, px⟩
    simp only [Ty.encodeWords, Ty.padWords, List.length_cons, iha ht vx]
  | sharedNeed a iha => exact iha ht x
  | sum _ _ | coCut _ _ => nomatch ht

theorem Ty.stdFixedWidth_length (t : Ty stdAlgSig) (ht : t.stdFixedWidth = true)
    (x y : t.denote) : (t.encodeWords x).length = (t.encodeWords y).length :=
  (t.stdFixedWidth_words ht x).trans (t.stdFixedWidth_words ht y).symm

/-- `Ty.stdFixedWidth` restricted to types of at most `W` words. -/
@[expose] def Ty.stdFixedWidthLe (W : Nat) (t : Ty stdAlgSig) : Bool :=
  t.stdFixedWidth && decide (t.padWords ≤ W)

theorem Ty.stdFixedWidthLe_length (W : Nat) (t : Ty stdAlgSig) (ht : t.stdFixedWidthLe W = true)
    (x y : t.denote) : (t.encodeWords x).length = (t.encodeWords y).length :=
  t.stdFixedWidth_length (Bool.and_eq_true_iff.mp ht).1 x y

theorem Ty.stdFixedWidthLe_le (W : Nat) (t : Ty stdAlgSig) (ht : t.stdFixedWidthLe W = true)
    (x : t.denote) : (t.encodeWords x).length ≤ W := by
  rw [t.stdFixedWidth_words (Bool.and_eq_true_iff.mp ht).1 x]
  exact of_decide_eq_true (Bool.and_eq_true_iff.mp ht).2

/-! ## Diagonal, locality, prefix causality, and transport of `Term.padLog` -/

private theorem evalSem_letPhi_eq {Φ : List (Ty S × SecrecyLabel)}
    {Δ₁ Δ₂ Δ : List (BindEntry S)} {pIn pMid pOut : Nat}
    {u v : Ty S} {sec : SecrecyLabel}
    (sp : SplitCtx Δ₁ Δ₂ Δ) (rhs : Term S Φ Δ₁ pIn pMid u .pub)
    (body : Term S ((u, .pub) :: Φ) Δ₂ pMid pOut v sec)
    (φ : PhiEnv Φ) (δ : DeltaEnv Δ) (st : MachineState) :
    evalSem φ δ st (.letPhi sp rhs body) =
      seqRun id (fun cur => evalSem φ (splitDeltaEnv sp δ).1 cur rhs)
        (fun w mid => evalSem (PhiEnv.cons (ty := u) (sec := .pub) w φ)
          (splitDeltaEnv sp δ).2 mid body) st := by
  simp only [evalSem, seqRun]
  cases evalSem φ (splitDeltaEnv sp δ).1 st rhs with
  | mk o obs => cases o <;> rfl

private theorem padSafe_le_pub {l : SecrecyLabel} (h : l.le .pub = true) : l = .pub := by
  cases l with
  | pub => rfl
  | hid => cases h

set_option backward.match.sparseCases false in
/-- When both runs use the same environments, `Term.padLog` records identical payload pairs
at every nonce. -/
theorem Term.padLog_diag (e : Term S Φ D p q a s) :
    ∀ (φ : PhiEnv Φ) (δ : DeltaEnv D), DiagLog (fun cur => e.padLog φ φ δ δ cur) := by
  induction e with
  | ret _ _ | parkCut _ _ _ _ _ _ _ _ =>
    intro φ δ st n; rfl
  | letNeed _ _ _ _ _ ih | letPair _ _ _ _ _ _ _ ih
  | readReg _ _ _ _ ih | readPc _ _ _ ih | bridgeCut _ _ _ _ _ _ _ _ _ ih =>
    intro φ δ st n
    simp only [Term.padLog]
    exact ih φ _ st n
  | letPhi sp _ _ ix ik =>
    intro φ δ
    exact seqLog_diag (ix φ (splitDeltaEnv sp δ).1)
      (fun v => ik (.cons v φ) (splitDeltaEnv sp δ).2)
  | @shiftCommit _ _ _ _ _ _ _ _ secA _ holder tag g _ sp x _ ih =>
    intro φ δ st n
    simp only [Term.padLog]
    cases hc : (secA == SecrecyLabel.pub && holder == CommitHolder.localProver) with
    | true =>
      simp only [↓reduceIte]
      exact ih φ _ _ n
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact joinLog_diag rfl (ih φ _ _ n)
  | squeezeChallenge _ _ _ _ ih =>
    intro φ δ st n
    simp only [Term.padLog]
    exact ih _ δ _ n
  | memLoad _ _ _ _ _ _ _ ih | memStore _ _ _ _ _ _ _ ih
  | specCapCheck _ _ _ _ _ ih | fillCut _ _ _ _ _ _ _ _ _ ih =>
    intro φ δ st n
    simp only [Term.padLog]
    split
    · first | rfl | exact ih φ _ _ n
    · first | rfl | exact ih φ _ _ n
  | parCommit _ _ _ pc _ _ ih =>
    intro φ δ st n
    cases pc with
    | none =>
      simp only [Term.padLog]
      split
      · rfl
      · exact ih φ _ _ n
    | some _ =>
      simp only [Term.padLog]
      split
      · rfl
      · exact ih φ _ _ n
  | caseSum _ _ _ _ sp x _ _ il ir =>
    intro φ δ st n
    simp only [Term.padLog]
    cases evalExpr φ (splitDeltaEnv sp δ).1 x with
    | inl v => exact il φ _ st n
    | inr v => exact ir φ _ st n
  | gammaMux _ _ _ _ iy ino =>
    intro φ δ st n
    simp only [Term.padLog]
    split
    · exact iy φ _ st n
    · exact ino φ _ st n
  | @thetaLoop _ _ _ _ _ _ aTy bTy _ sec stride fuel sp x _ _ ist ik =>
    intro φ δ st n
    simp only [Term.padLog, stridedLog]
    cases stride with
    | zero =>
      exact loopLog_diag
        (fun acc => ist φ (.cons (mkEntryVal (ty := aTy) (sec := sec) .lin acc) .nil))
        (fun v => ik φ (.cons (mkEntryVal (ty := bTy) (sec := sec) .lin v) (splitDeltaEnv sp δ).2))
        fuel (evalExpr φ (splitDeltaEnv sp δ).1 x) st n
    | succ m =>
      exact phasesLog_diag (m + 1) st.phaseOffset
        (fun acc => ist φ (.cons (mkEntryVal (ty := aTy) (sec := sec) .lin acc) .nil))
        (fun v => ik φ (.cons (mkEntryVal (ty := bTy) (sec := sec) .lin v) (splitDeltaEnv sp δ).2))
        fuel 0 (evalExpr φ (splitDeltaEnv sp δ).1 x) st n

set_option backward.match.sparseCases false in
/-- Self-transport along `e.padLog φ φ δ δ`: holds unconditionally for every term `e` and
supplies `evalSem_tapeLocal`. -/
theorem evalSem_self_transports (e : Term S Φ D p q a s) :
    ∀ (φ : PhiEnv Φ) (δ : DeltaEnv D),
      Transports (fun cur => evalSem φ δ cur e) (fun cur => evalSem φ δ cur e)
        (fun cur => e.padLog φ φ δ δ cur) := by
  induction e with
  | ret _ _ | parkCut _ _ _ _ _ _ _ _ =>
    intro φ δ st _ T₂ _; rfl
  | letNeed _ _ _ _ _ ih | letPair _ _ _ _ _ _ _ ih
  | readReg _ _ _ _ ih | readPc _ _ _ ih | bridgeCut _ _ _ _ _ _ _ _ _ ih =>
    intro φ δ st hb T₂ hT
    simp only [evalSem, Term.padLog] at hT ⊢
    exact ih φ _ st hb T₂ hT
  | letPhi sp x k ix ik =>
    intro φ δ st hb T₂ hT
    have hSeq := seqRun_transports id (fun _ _ => rfl) (fun _ => rfl)
      (ix φ (splitDeltaEnv sp δ).1)
      (fun cur => evalSem_frame x φ (splitDeltaEnv sp δ).1 cur)
      (fun v => ik (.cons v φ) (splitDeltaEnv sp δ).2)
      (fun v cur => evalSem_frame k (.cons v φ) (splitDeltaEnv sp δ).2 cur)
    dsimp only at hT ⊢
    rw [evalSem_letPhi_eq] at hT
    rw [evalSem_letPhi_eq, evalSem_letPhi_eq]
    exact hSeq st hb T₂ hT
  | @shiftCommit _ _ _ _ pIn _ aTy _ secA _ holder tag g _ sp x k ih =>
    intro φ δ st hb T₂ hT
    dsimp only at hT ⊢
    simp only [evalSem, Term.padLog] at hT ⊢
    cases hc : (secA == SecrecyLabel.pub && holder == CommitHolder.localProver) with
    | true =>
      simp only [hc, ↓reduceIte] at hT ⊢
      let cell : CommittedCell aTy.denote :=
        { val := evalExpr φ (splitDeltaEnv sp δ).1 x, phase := pIn + st.phaseOffset }
      let δ' := DeltaEnv.cons (mkEntryVal (ty := .downPos aTy) (sec := secA) g cell)
        (splitDeltaEnv sp δ).2
      let absorbed := tag :: UInt64.ofNat (pIn + st.phaseOffset) :: aTy.encodeWords cell.val
      let st' : MachineState := { st with transcript := st.transcript ++ absorbed }
      have hRec := ih φ δ' st' hb T₂ hT
      exact retapeOut_pre T₂ { StepObs.empty with transcriptCount := absorbed.length }
        { StepObs.empty with transcriptCount := absorbed.length }
        (evalSem φ δ' st' k) (evalSem φ δ' (retape T₂ st') k) rfl hRec
    | false =>
      simp only [hc, Bool.false_eq_true, ↓reduceIte] at hT ⊢
      let w := aTy.encodeWords (evalExpr φ (splitDeltaEnv sp δ).1 x)
      let cell : CommittedCell aTy.denote :=
        { val := evalExpr φ (splitDeltaEnv sp δ).1 x, phase := pIn + st.phaseOffset }
      let δ' := DeltaEnv.cons (mkEntryVal (ty := .downPos aTy) (sec := secA) g cell)
        (splitDeltaEnv sp δ).2
      let absorbed₁ := st.blindCommit tag (pIn + st.phaseOffset) holder w (st.padTape st.blindNonce)
      let st₁ : MachineState :=
        { st with transcript := st.transcript ++ absorbed₁, blindNonce := st.blindNonce + 1 }
      have hFr : StRel st₁ (outcomeState (evalSem φ δ' st₁ k).1) := evalSem_frame k φ δ' st₁
      have hLeft := hT.left hFr.2.2
      have hPad : T₂ st.blindNonce = (st.padTape st.blindNonce).map (shiftBlindPads w w) :=
        hLeft st.blindNonce (Nat.le_refl _) (Nat.lt_succ_self _)
      have hAbs : st.blindCommit tag (pIn + st.phaseOffset) holder w
          (T₂ st.blindNonce) = absorbed₁ := by
        dsimp only [absorbed₁]
        rw [hb, hPad]
        exact defaultBlindCommit_shift tag (pIn + st.phaseOffset) holder w w rfl
          (st.padTape st.blindNonce)
      have hRight : TapeShift st₁.padTape T₂ (k.padLog φ φ δ' δ' st₁) st₁.blindNonce
          (outcomeState (evalSem φ δ' st₁ k).1).blindNonce :=
        hT.right (Nat.le_succ st.blindNonce)
      have hRec := ih φ δ' st₁ hb T₂ hRight
      exact retapeOut_pre_state T₂
        { StepObs.empty with transcriptCount := absorbed₁.length }
        { StepObs.empty with
            transcriptCount := ((retape T₂ st).blindCommit tag (pIn + st.phaseOffset) holder w
              (T₂ st.blindNonce)).length }
        (retape T₂ st₁)
        { retape T₂ st with
            transcript := st.transcript ++
              (retape T₂ st).blindCommit tag (pIn + st.phaseOffset) holder w (T₂ st.blindNonce)
            blindNonce := st.blindNonce + 1 }
        (fun cur => evalSem φ δ' cur k)
        (evalSem φ δ' st₁ k)
        (by dsimp only [retape, st₁]; rw [hAbs])
        (by dsimp only [retape]; rw [hAbs])
        hRec
  | squeezeChallenge r _ _ k ih =>
    intro φ δ st hb T₂ hT
    dsimp only at hT ⊢
    simp only [evalSem, Term.padLog] at hT ⊢
    let ws := squeezeWords st.sponge st.transcript st.squeezeCursor (S.challengeWords r)
    let ch : (Ty.alg r).denote := S.decodeChallengeWords r ws
    let st' : MachineState :=
      { st with
        transcript := st.transcript ++ (squeezeDomainMarker st.squeezeCursor :: ws)
        squeezeCursor := st.squeezeCursor + S.challengeWords r }
    have hRec := ih (.cons ch φ) δ st' hb T₂ hT
    exact retapeOut_pre T₂ { StepObs.empty with transcriptCount := 1 + ws.length }
      { StepObs.empty with transcriptCount := 1 + ws.length }
      (evalSem (.cons ch φ) δ st' k) (evalSem (.cons ch φ) δ (retape T₂ st') k) rfl hRec
  | memLoad _ _ _ _ _ _ _ ih =>
    intro φ δ st hb T₂ hT
    dsimp only at hT ⊢
    simp only [evalSem, Term.padLog] at hT ⊢
    cases hm : (st.meter == 0) with
    | true =>
      simp only [retape, hm, ↓reduceIte]
      rfl
    | false =>
      simp only [retape, hm, Bool.false_eq_true, ↓reduceIte] at hT ⊢
      exact retapeOut_pre T₂ _ _ _ _ rfl
        (ih φ _ { st with meter := st.meter - 1 } hb T₂ hT)
  | memStore space width av sp x y _ ih =>
    intro φ δ st hb T₂ hT
    dsimp only at hT ⊢
    simp only [evalSem, Term.padLog] at hT ⊢
    cases hm : (st.meter == 0) with
    | true =>
      simp only [retape, hm, ↓reduceIte]
      rfl
    | false =>
      simp only [retape, hm, Bool.false_eq_true, ↓reduceIte] at hT ⊢
      let st' : MachineState :=
        { st with
          mem := fun spc adr =>
            if spc == space && decide (adr.toNat =
                BitVec.toNat (evalExpr φ (splitDeltaEnv av (splitDeltaEnv sp δ).1).1 x)) then
              width.maskWord64 (evalExpr φ (splitDeltaEnv av (splitDeltaEnv sp δ).1).2 y)
            else st.mem spc adr
          meter := st.meter - 1 }
      exact retapeOut_pre T₂ _ _ _ _ rfl (ih φ (splitDeltaEnv sp δ).2 st' hb T₂ hT)
  | specCapCheck _ _ _ _ _ ih | fillCut _ _ _ _ _ _ _ _ _ ih =>
    intro φ δ st hb T₂ hT
    dsimp only at hT ⊢
    simp only [evalSem, Term.padLog] at hT ⊢
    split
    · rename_i hCond
      simp only [hCond, ↓reduceIte] at hT
      exact ih φ _ st hb T₂ hT
    · rfl
  | parCommit rp sp w pc _ _ ih =>
    intro φ δ st hb T₂ hT
    dsimp only at hT ⊢
    cases pc with
    | none =>
      simp only [evalSem, Term.padLog] at hT ⊢
      cases hNd : !(listNodupNat (regWriteIds w)) with
      | true => rfl
      | false =>
        simp only [hNd, Bool.false_eq_true, ↓reduceIte] at hT
        simp only [Bool.false_eq_true, ↓reduceIte]
        let st' : MachineState :=
          { st with
            regs := applyRegUpdates st.regs
              (evalRegWriteBatch φ (splitDeltaEnv rp (splitDeltaEnv sp δ).1).1 w)
            pc := st.pc }
        exact retapeOut_pre T₂ _ _ _ _ rfl (ih φ (splitDeltaEnv sp δ).2 st' hb T₂ hT)
    | some ePc =>
      simp only [evalSem, Term.padLog] at hT ⊢
      cases hNd : !(listNodupNat (regWriteIds w)) with
      | true => rfl
      | false =>
        simp only [hNd, Bool.false_eq_true, ↓reduceIte] at hT
        simp only [Bool.false_eq_true, ↓reduceIte]
        let st' : MachineState :=
          { st with
            regs := applyRegUpdates st.regs
              (evalRegWriteBatch φ (splitDeltaEnv rp (splitDeltaEnv sp δ).1).1 w)
            pc := evalExpr φ (splitDeltaEnv rp (splitDeltaEnv sp δ).1).2 ePc }
        exact retapeOut_pre T₂ _ _ _ _ rfl (ih φ (splitDeltaEnv sp δ).2 st' hb T₂ hT)
  | caseSum _ _ _ _ sp x _ _ il ir =>
    intro φ δ st hb T₂ hT
    dsimp only at hT ⊢
    simp only [evalSem, Term.padLog] at hT ⊢
    cases hx : evalExpr φ (splitDeltaEnv sp δ).1 x with
    | inl v =>
      simp only [hx] at hT ⊢
      exact retapeOut_pre T₂ _ _ _ _ rfl (il φ _ st hb T₂ hT)
    | inr v =>
      simp only [hx] at hT ⊢
      exact retapeOut_pre T₂ _ _ _ _ rfl (ir φ _ st hb T₂ hT)
  | gammaMux sp _ _ _ iy ino =>
    intro φ δ st hb T₂ hT
    dsimp only at hT ⊢
    simp only [evalSem, Term.padLog] at hT ⊢
    split at hT
    · rename_i hc
      simp only [hc, ↓reduceIte]
      exact retapeOut_pre T₂ _ _ _ _ rfl (iy φ (splitDeltaEnv sp δ).2 st hb T₂ hT)
    · rename_i hc
      simp only [hc]
      exact retapeOut_pre T₂ _ _ _ _ rfl (ino φ (splitDeltaEnv sp δ).2 st hb T₂ hT)
  | @thetaLoop _ _ _ _ _ _ aTy bTy _ sec stride fuel sp x step cont ist ik =>
    intro φ δ st hb T₂ hT
    dsimp only at hT ⊢
    simp only [evalSem, Term.padLog] at hT ⊢
    cases stride with
    | zero =>
      exact runThetaLoop_transports
        (fun acc => ist φ (.cons (mkEntryVal (ty := aTy) (sec := sec) .lin acc) .nil))
        (fun acc cur => evalSem_frame step φ (.cons (mkEntryVal (ty := aTy) (sec := sec) .lin acc) .nil) cur)
        (fun v => ik φ (.cons (mkEntryVal (ty := bTy) (sec := sec) .lin v) (splitDeltaEnv sp δ).2))
        (fun v cur => evalSem_frame cont φ (.cons (mkEntryVal (ty := bTy) (sec := sec) .lin v) (splitDeltaEnv sp δ).2) cur)
        fuel (evalExpr φ (splitDeltaEnv sp δ).1 x) st hb T₂ hT
    | succ m =>
      exact runThetaPhases_transports (m + 1) st.phaseOffset
        (fun acc => ist φ (.cons (mkEntryVal (ty := aTy) (sec := sec) .lin acc) .nil))
        (fun acc cur => evalSem_frame step φ (.cons (mkEntryVal (ty := aTy) (sec := sec) .lin acc) .nil) cur)
        (fun v => ik φ (.cons (mkEntryVal (ty := bTy) (sec := sec) .lin v) (splitDeltaEnv sp δ).2))
        (fun v cur => evalSem_frame cont φ (.cons (mkEntryVal (ty := bTy) (sec := sec) .lin v) (splitDeltaEnv sp δ).2) cur)
        fuel 0 (evalExpr φ (splitDeltaEnv sp δ).1 x) st hb T₂ hT

/-- From a state with the default blinder, an `evalSem` run reads the pad tape only at the
nonces `[st.blindNonce, endNonce)` that it consumes. -/
theorem evalSem_tapeLocal (e : Term S Φ D p q a s) (φ : PhiEnv Φ) (δ : DeltaEnv D) :
    TapeLocal (fun cur => evalSem φ δ cur e) :=
  (evalSem_self_transports e φ δ).tapeLocal (e.padLog_diag φ δ)

set_option backward.match.sparseCases false in
/-- **Strict Prefix Causality of `Term.padLog` (`Term.padLog_prefix`):**
From a state `st` with the default blinder, the payload pair `(e.padLog φ ψ δ ε st n)`
committed at nonce `n` depends on `st.padTape` *only* through its entries at nonces `m < n`,
including across live `squeezeChallenge` challenges, `letPhi` sequencing, and
strided/unstrided `thetaLoop` iterations. -/
theorem Term.padLog_prefix (e : Term S Φ D p q a s) :
    ∀ (φ ψ : PhiEnv Φ) (δ ε : DeltaEnv D),
      PrefixLog (fun cur => e.padLog φ ψ δ ε cur) := by
  induction e with
  | ret _ _ | parkCut _ _ _ _ _ _ _ _ =>
    intro φ ψ δ ε st _ T n _; rfl
  | letNeed _ _ _ _ _ ih | letPair _ _ _ _ _ _ _ ih
  | readReg _ _ _ _ ih | readPc _ _ _ ih | bridgeCut _ _ _ _ _ _ _ _ _ ih =>
    intro φ ψ δ ε st hb T n hT
    simp only [Term.padLog]
    exact ih φ ψ _ _ st hb T n hT
  | letPhi sp x _ ix ik =>
    intro φ ψ δ ε
    exact seqLog_prefix
      (evalSem_tapeLocal x φ (splitDeltaEnv sp δ).1)
      (fun cur => evalSem_frame x φ (splitDeltaEnv sp δ).1 cur)
      (ix φ ψ (splitDeltaEnv sp δ).1 (splitDeltaEnv sp ε).1)
      (fun v => ik (.cons v φ) (.cons v ψ) (splitDeltaEnv sp δ).2 (splitDeltaEnv sp ε).2)
  | @shiftCommit _ _ _ _ pIn _ aTy _ secA _ holder tag g _ sp x _ ih =>
    intro φ ψ δ ε st hb T n hT
    dsimp only
    simp only [Term.padLog]
    let δ' := DeltaEnv.cons (mkEntryVal (ty := .downPos aTy) (sec := secA) g
      ({ val := evalExpr φ (splitDeltaEnv sp δ).1 x, phase := pIn + st.phaseOffset } :
        CommittedCell aTy.denote)) (splitDeltaEnv sp δ).2
    let ε' := DeltaEnv.cons (mkEntryVal (ty := .downPos aTy) (sec := secA) g
      ({ val := evalExpr ψ (splitDeltaEnv sp ε).1 x, phase := pIn + st.phaseOffset } :
        CommittedCell aTy.denote)) (splitDeltaEnv sp ε).2
    cases hc : (secA == SecrecyLabel.pub && holder == CommitHolder.localProver) with
    | true =>
      simp only [↓reduceIte]
      let st' : MachineState :=
        { st with transcript := st.transcript ++
            (tag :: UInt64.ofNat (pIn + st.phaseOffset) ::
              aTy.encodeWords (evalExpr φ (splitDeltaEnv sp δ).1 x)) }
      exact ih φ ψ δ' ε' st' hb T n hT
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      change joinLog (st.blindNonce + 1) _ _ n = joinLog (st.blindNonce + 1) _ _ n
      by_cases hlt : n < st.blindNonce + 1
      · rw [joinLog_lt hlt, joinLog_lt hlt]
      · rw [joinLog_ge hlt, joinLog_ge hlt]
        have hPadEq : T st.blindNonce = st.padTape st.blindNonce := hT st.blindNonce (by omega)
        let st' : MachineState :=
          { st with
            transcript := st.transcript ++
              st.blindCommit tag (pIn + st.phaseOffset) holder
                (aTy.encodeWords (evalExpr φ (splitDeltaEnv sp δ).1 x)) (st.padTape st.blindNonce)
            blindNonce := st.blindNonce + 1 }
        change _ = (fun cur => Term.padLog φ ψ δ' ε' cur _) st' n
        have hLhsEq :
            { retape T st with
              transcript := (retape T st).transcript ++
                (retape T st).blindCommit tag (pIn + (retape T st).phaseOffset) holder
                  (aTy.encodeWords (evalExpr φ (splitDeltaEnv sp δ).1 x))
                  ((retape T st).padTape (retape T st).blindNonce)
              blindNonce := (retape T st).blindNonce + 1 } = retape T st' := by
          dsimp only [retape, st']
          rw [hPadEq]
        rw [hLhsEq]
        exact ih φ ψ δ' ε' st' hb T n hT
  | squeezeChallenge r _ _ _ ih =>
    intro φ ψ δ ε st hb T n hT
    dsimp only
    simp only [Term.padLog]
    let ws := squeezeWords st.sponge st.transcript st.squeezeCursor (S.challengeWords r)
    let ch := S.decodeChallengeWords r ws
    let st' : MachineState :=
      { st with
        transcript := st.transcript ++ (squeezeDomainMarker st.squeezeCursor :: ws)
        squeezeCursor := st.squeezeCursor + S.challengeWords r }
    exact ih (.cons ch φ) (.cons ch ψ) δ ε st' hb T n hT
  | memLoad space width g _ sp x _ ih =>
    intro φ ψ δ ε st hb T n hT
    dsimp only
    simp only [Term.padLog]
    cases hm : (st.meter == 0) with
    | true =>
      simp only [retape, hm, ↓reduceIte]
    | false =>
      simp only [retape, hm, Bool.false_eq_true, ↓reduceIte]
      let δ' := DeltaEnv.cons (mkEntryVal (ty := .word 64) (sec := .pub) g
        (width.maskWord64 (st.mem space (evalExpr φ (splitDeltaEnv sp δ).1 x))))
        (splitDeltaEnv sp δ).2
      let ε' := DeltaEnv.cons (mkEntryVal (ty := .word 64) (sec := .pub) g
        (width.maskWord64 (st.mem space (evalExpr ψ (splitDeltaEnv sp ε).1 x))))
        (splitDeltaEnv sp ε).2
      exact ih φ ψ δ' ε' { st with meter := st.meter - 1 } hb T n hT
  | memStore space width av sp x y _ ih =>
    intro φ ψ δ ε st hb T n hT
    dsimp only
    simp only [Term.padLog]
    cases hm : (st.meter == 0) with
    | true =>
      simp only [retape, hm, ↓reduceIte]
    | false =>
      simp only [retape, hm, Bool.false_eq_true, ↓reduceIte]
      let st' : MachineState :=
        { st with
          mem := fun spc adr =>
            if spc == space && decide (adr.toNat =
                BitVec.toNat (evalExpr φ (splitDeltaEnv av (splitDeltaEnv sp δ).1).1 x)) then
              width.maskWord64 (evalExpr φ (splitDeltaEnv av (splitDeltaEnv sp δ).1).2 y)
            else st.mem spc adr
          meter := st.meter - 1 }
      exact ih φ ψ (splitDeltaEnv sp δ).2 (splitDeltaEnv sp ε).2 st' hb T n hT
  | specCapCheck _ _ _ _ _ ih | fillCut _ _ _ _ _ _ _ _ _ ih =>
    intro φ ψ δ ε st hb T n hT
    dsimp only
    simp only [Term.padLog]
    split
    · exact ih φ ψ _ _ st hb T n hT
    · rfl
  | parCommit rp sp w pc _ _ ih =>
    intro φ ψ δ ε st hb T n hT
    dsimp only
    cases pc with
    | none =>
      simp only [Term.padLog]
      split
      · rfl
      · let st' : MachineState :=
          { st with
            regs := applyRegUpdates st.regs
              (evalRegWriteBatch φ (splitDeltaEnv rp (splitDeltaEnv sp δ).1).1 w)
            pc := st.pc }
        exact ih φ ψ (splitDeltaEnv sp δ).2 (splitDeltaEnv sp ε).2 st' hb T n hT
    | some ePc =>
      simp only [Term.padLog]
      split
      · rfl
      · let st' : MachineState :=
          { st with
            regs := applyRegUpdates st.regs
              (evalRegWriteBatch φ (splitDeltaEnv rp (splitDeltaEnv sp δ).1).1 w)
            pc := evalExpr φ (splitDeltaEnv rp (splitDeltaEnv sp δ).1).2 ePc }
        exact ih φ ψ (splitDeltaEnv sp δ).2 (splitDeltaEnv sp ε).2 st' hb T n hT
  | caseSum _ _ _ _ sp x _ _ il ir =>
    intro φ ψ δ ε st hb T n hT
    dsimp only
    simp only [Term.padLog]
    cases evalExpr φ (splitDeltaEnv sp δ).1 x <;>
      cases evalExpr ψ (splitDeltaEnv sp ε).1 x
    · exact il φ ψ _ _ st hb T n hT
    · rfl
    · rfl
    · exact ir φ ψ _ _ st hb T n hT
  | gammaMux _ _ _ _ iy ino =>
    intro φ ψ δ ε st hb T n hT
    dsimp only
    simp only [Term.padLog]
    split
    · exact iy φ ψ _ _ st hb T n hT
    · exact ino φ ψ _ _ st hb T n hT
  | @thetaLoop _ _ _ _ _ _ aTy bTy _ sec stride fuel sp x step _ ist ik =>
    intro φ ψ δ ε st hb T n hT
    dsimp only
    simp only [Term.padLog, stridedLog]
    cases stride with
    | zero =>
      exact loopLog_prefix
        (fun acc => evalSem_tapeLocal step φ
          (.cons (mkEntryVal (ty := aTy) (sec := sec) .lin acc) .nil))
        (fun acc cur => evalSem_frame step φ
          (.cons (mkEntryVal (ty := aTy) (sec := sec) .lin acc) .nil) cur)
        (fun acc => ist φ ψ
          (.cons (mkEntryVal (ty := aTy) (sec := sec) .lin acc) .nil)
          (.cons (mkEntryVal (ty := aTy) (sec := sec) .lin acc) .nil))
        (fun v => ik φ ψ
          (.cons (mkEntryVal (ty := bTy) (sec := sec) .lin v) (splitDeltaEnv sp δ).2)
          (.cons (mkEntryVal (ty := bTy) (sec := sec) .lin v) (splitDeltaEnv sp ε).2))
        fuel (evalExpr φ (splitDeltaEnv sp δ).1 x) st hb T n hT
    | succ m =>
      exact phasesLog_prefix (m + 1) st.phaseOffset
        (fun acc => evalSem_tapeLocal step φ
          (.cons (mkEntryVal (ty := aTy) (sec := sec) .lin acc) .nil))
        (fun acc cur => evalSem_frame step φ
          (.cons (mkEntryVal (ty := aTy) (sec := sec) .lin acc) .nil) cur)
        (fun acc => ist φ ψ
          (.cons (mkEntryVal (ty := aTy) (sec := sec) .lin acc) .nil)
          (.cons (mkEntryVal (ty := aTy) (sec := sec) .lin acc) .nil))
        (fun v => ik φ ψ
          (.cons (mkEntryVal (ty := bTy) (sec := sec) .lin v) (splitDeltaEnv sp δ).2)
          (.cons (mkEntryVal (ty := bTy) (sec := sec) .lin v) (splitDeltaEnv sp ε).2))
        fuel 0 (evalExpr φ (splitDeltaEnv sp δ).1 x) st hb T n hT

theorem Term.padLog_prefix_retape (e : Term S Φ D p q a s)
    (φ ψ : PhiEnv Φ) (δ ε : DeltaEnv D) (st : MachineState)
    (hb : st.blindCommit = defaultBlindCommit)
    (T T' : PadTape) (n : Nat) (hEq : ∀ m, m < n → T' m = T m) :
    e.padLog φ ψ δ ε (retape T' st) n = e.padLog φ ψ δ ε (retape T st) n :=
  e.padLog_prefix φ ψ δ ε (retape T st) hb T' n hEq

set_option backward.match.sparseCases false in
private theorem padLog_transports_aux {hidOk : Ty S → Bool}
    (hLen : ∀ t, hidOk t = true → ∀ x y : t.denote,
      (t.encodeWords x).length = (t.encodeWords y).length)
    (e : Term S Φ D p q a s) (hs : s = .pub) (he : e.isPadSafe hidOk = true) :
    ∀ (φ ψ : PhiEnv Φ), PhiPubEq φ ψ →
      ∀ (δ ε : DeltaEnv D), DeltaPubEq δ ε →
      Transports (fun cur => evalSem φ δ cur e) (fun cur => evalSem ψ ε cur e)
        (fun cur => e.padLog φ ψ δ ε cur) := by
  induction e with
  | ret _ x | parkCut _ _ _ _ _ _ _ x =>
    subst hs
    intro φ ψ hp δ ε hd st _ T₂ _
    simp only [evalSem, secrecy_noninterference_expr x φ ψ hp δ ε hd]
    rfl
  | @letNeed _ _ _ _ _ _ _ _ label _ g _ sp x _ ih =>
    intro φ ψ hp δ ε hd st hb T₂ hT
    obtain ⟨hl, hr⟩ := splitDeltaEnv_pub_eq sp δ ε hd
    simp only [evalSem, Term.padLog] at hT ⊢
    refine ih hs he φ ψ hp _ _ ?_ st hb T₂ hT
    cases label with
    | hid => exact hr
    | pub => exact ⟨congrArg (mkEntryVal g) (secrecy_noninterference_expr x φ ψ hp _ _ hl), hr⟩
  | @letPair _ _ _ _ _ _ _ _ _ label _ g₁ g₂ _ _ sp x _ ih =>
    intro φ ψ hp δ ε hd st hb T₂ hT
    obtain ⟨hl, hr⟩ := splitDeltaEnv_pub_eq sp δ ε hd
    simp only [evalSem, Term.padLog] at hT ⊢
    refine ih hs he φ ψ hp _ _ ?_ st hb T₂ hT
    cases label with
    | hid => exact hr
    | pub =>
      rw [secrecy_noninterference_expr x φ ψ hp _ _ hl]
      exact ⟨rfl, rfl, hr⟩
  | letPhi sp x k ix ik =>
    intro φ ψ hp δ ε hd st hb T₂ hT
    obtain ⟨hl, hr⟩ := splitDeltaEnv_pub_eq sp δ ε hd
    obtain ⟨hx, hk⟩ := Bool.and_eq_true_iff.mp he
    have hSeq := seqRun_transports id (fun _ _ => rfl) (fun _ => rfl)
      (ix rfl hx φ ψ hp (splitDeltaEnv sp δ).1 (splitDeltaEnv sp ε).1 hl)
      (fun cur => evalSem_frame x φ (splitDeltaEnv sp δ).1 cur)
      (fun v => ik hs hk (.cons v φ) (.cons v ψ) ⟨rfl, hp⟩
        (splitDeltaEnv sp δ).2 (splitDeltaEnv sp ε).2 hr)
      (fun v cur => evalSem_frame k (.cons v φ) (splitDeltaEnv sp δ).2 cur)
    dsimp only at hT ⊢
    rw [evalSem_letPhi_eq] at hT
    rw [evalSem_letPhi_eq, evalSem_letPhi_eq]
    exact hSeq st hb T₂ hT
  | @shiftCommit _ _ _ _ pIn _ aTy _ secA _ holder tag g _ sp x k ih =>
    intro φ ψ hp δ ε hd st hb T₂ hT
    dsimp only at hT ⊢
    obtain ⟨hl, hr⟩ := splitDeltaEnv_pub_eq sp δ ε hd
    obtain ⟨hAdm, hk⟩ := Bool.and_eq_true_iff.mp he
    let v₁ := evalExpr φ (splitDeltaEnv sp δ).1 x
    let v₂ := evalExpr ψ (splitDeltaEnv sp ε).1 x
    let cell₁ : CommittedCell aTy.denote := { val := v₁, phase := pIn + st.phaseOffset }
    let cell₂ : CommittedCell aTy.denote := { val := v₂, phase := pIn + st.phaseOffset }
    let δ' := DeltaEnv.cons (mkEntryVal (ty := .downPos aTy) (sec := secA) g cell₁)
      (splitDeltaEnv sp δ).2
    let ε' := DeltaEnv.cons (mkEntryVal (ty := .downPos aTy) (sec := secA) g cell₂)
      (splitDeltaEnv sp ε).2
    have hd' : DeltaPubEq δ' ε' := by
      cases secA with
      | hid => exact hr
      | pub =>
        have hv : v₁ = v₂ := secrecy_noninterference_expr x φ ψ hp _ _ hl
        dsimp only [δ', ε', cell₁, cell₂]
        rw [hv]
        exact ⟨rfl, hr⟩
    simp only [evalSem, Term.padLog] at hT ⊢
    cases hc : (secA == SecrecyLabel.pub && holder == CommitHolder.localProver) with
    | true =>
      simp only [hc, ↓reduceIte] at hT ⊢
      have hSecPub : secA = .pub := beq_iff_eq.mp (Bool.and_eq_true_iff.mp hc).1
      subst hSecPub
      have hv : v₁ = v₂ := secrecy_noninterference_expr x φ ψ hp _ _ hl
      change (let absorbed := tag :: UInt64.ofNat (pIn + st.phaseOffset) :: aTy.encodeWords v₂
              let st' := { retape T₂ st with transcript := st.transcript ++ absorbed }
              let r := evalSem ψ ε' st' k
              (r.1, StepObs.append { StepObs.empty with transcriptCount := absorbed.length } r.2)) =
             retapeOut T₂
             (let absorbed := tag :: UInt64.ofNat (pIn + st.phaseOffset) :: aTy.encodeWords v₁
              let st' := { st with transcript := st.transcript ++ absorbed }
              let r := evalSem φ δ' st' k
              (r.1, StepObs.append { StepObs.empty with transcriptCount := absorbed.length } r.2))
      rw [← hv]
      let absorbed := tag :: UInt64.ofNat (pIn + st.phaseOffset) :: aTy.encodeWords v₁
      let st' : MachineState := { st with transcript := st.transcript ++ absorbed }
      have hRec := ih hs hk φ ψ hp δ' ε' hd' st' hb T₂ hT
      exact retapeOut_pre T₂ { StepObs.empty with transcriptCount := absorbed.length }
        { StepObs.empty with transcriptCount := absorbed.length }
        (evalSem φ δ' st' k) (evalSem ψ ε' (retape T₂ st') k) rfl hRec
    | false =>
      simp only [hc, Bool.false_eq_true, ↓reduceIte] at hT ⊢
      let w₁ := aTy.encodeWords v₁
      let w₂ := aTy.encodeWords v₂
      have hwLen : w₁.length = w₂.length := by
        cases Bool.or_eq_true_iff.mp hAdm with
        | inl hPub =>
          have hSec : secA = .pub := beq_iff_eq.mp hPub
          subst hSec
          have hv : v₁ = v₂ := secrecy_noninterference_expr x φ ψ hp _ _ hl
          dsimp only [w₁, w₂]
          rw [hv]
        | inr hOk => exact hLen aTy hOk v₁ v₂
      let absorbed₁ := st.blindCommit tag (pIn + st.phaseOffset) holder w₁ (st.padTape st.blindNonce)
      let st₁ : MachineState :=
        { st with transcript := st.transcript ++ absorbed₁, blindNonce := st.blindNonce + 1 }
      have hFr : StRel st₁ (outcomeState (evalSem φ δ' st₁ k).1) := evalSem_frame k φ δ' st₁
      have hLeft := hT.left hFr.2.2
      have hPad : T₂ st.blindNonce = (st.padTape st.blindNonce).map (shiftBlindPads w₁ w₂) :=
        hLeft st.blindNonce (Nat.le_refl _) (Nat.lt_succ_self _)
      have hAbs : st.blindCommit tag (pIn + st.phaseOffset) holder w₂
          (T₂ st.blindNonce) = absorbed₁ := by
        dsimp only [absorbed₁]
        rw [hb, hPad]
        exact defaultBlindCommit_shift tag (pIn + st.phaseOffset) holder w₁ w₂ hwLen
          (st.padTape st.blindNonce)
      have hRight : TapeShift st₁.padTape T₂ (k.padLog φ ψ δ' ε' st₁) st₁.blindNonce
          (outcomeState (evalSem φ δ' st₁ k).1).blindNonce :=
        hT.right (Nat.le_succ st.blindNonce)
      have hRec := ih hs hk φ ψ hp δ' ε' hd' st₁ hb T₂ hRight
      exact retapeOut_pre_state T₂
        { StepObs.empty with transcriptCount := absorbed₁.length }
        { StepObs.empty with
            transcriptCount := ((retape T₂ st).blindCommit tag (pIn + st.phaseOffset) holder w₂
              (T₂ st.blindNonce)).length }
        (retape T₂ st₁)
        { retape T₂ st with
            transcript := st.transcript ++
              (retape T₂ st).blindCommit tag (pIn + st.phaseOffset) holder w₂ (T₂ st.blindNonce)
            blindNonce := st.blindNonce + 1 }
        (fun cur => evalSem ψ ε' cur k)
        (evalSem φ δ' st₁ k)
        (by dsimp only [retape, st₁]; rw [hAbs])
        (by dsimp only [retape]; rw [hAbs])
        hRec
  | squeezeChallenge r _ _ k ih =>
    intro φ ψ hp δ ε hd st hb T₂ hT
    dsimp only at hT ⊢
    simp only [evalSem, Term.padLog] at hT ⊢
    let ws := squeezeWords st.sponge st.transcript st.squeezeCursor (S.challengeWords r)
    let ch : (Ty.alg r).denote := S.decodeChallengeWords r ws
    let st' : MachineState :=
      { st with
        transcript := st.transcript ++ (squeezeDomainMarker st.squeezeCursor :: ws)
        squeezeCursor := st.squeezeCursor + S.challengeWords r }
    have hRec := ih hs he (.cons ch φ) (.cons ch ψ) ⟨rfl, hp⟩ δ ε hd st' hb T₂ hT
    exact retapeOut_pre T₂ { StepObs.empty with transcriptCount := 1 + ws.length }
      { StepObs.empty with transcriptCount := 1 + ws.length }
      (evalSem (.cons ch φ) δ st' k) (evalSem (.cons ch ψ) ε (retape T₂ st') k) rfl hRec
  | readReg _ _ _ _ ih | readPc _ _ _ ih =>
    intro φ ψ hp δ ε hd st hb T₂ hT
    dsimp only at hT ⊢
    simp only [evalSem, Term.padLog] at hT ⊢
    refine ih hs he φ ψ hp _ _ ?_ st hb T₂ hT
    exact ⟨rfl, hd⟩
  | memLoad _ _ _ _ sp x _ ih =>
    intro φ ψ hp δ ε hd st hb T₂ hT
    dsimp only at hT ⊢
    obtain ⟨hl, hr⟩ := splitDeltaEnv_pub_eq sp δ ε hd
    simp only [evalSem, Term.padLog] at hT ⊢
    rw [secrecy_noninterference_expr x φ ψ hp _ _ hl] at hT ⊢
    cases hm : (st.meter == 0) with
    | true =>
      simp only [retape, hm, ↓reduceIte]
      rfl
    | false =>
      simp only [retape, hm, Bool.false_eq_true, ↓reduceIte] at hT ⊢
      refine retapeOut_pre T₂ _ _ _ _ rfl
        (ih hs he φ ψ hp _ _ ?_ { st with meter := st.meter - 1 } hb T₂ hT)
      exact ⟨rfl, hr⟩
  | memStore space width av sp x y _ ih =>
    intro φ ψ hp δ ε hd st hb T₂ hT
    dsimp only at hT ⊢
    obtain ⟨hl, hr⟩ := splitDeltaEnv_pub_eq sp δ ε hd
    obtain ⟨ha, hv⟩ := splitDeltaEnv_pub_eq av _ _ hl
    obtain ⟨_, hk⟩ := Bool.and_eq_true_iff.mp he
    simp only [evalSem, Term.padLog] at hT ⊢
    rw [secrecy_noninterference_expr x φ ψ hp _ _ ha,
        secrecy_noninterference_expr y φ ψ hp _ _ hv] at hT ⊢
    cases hm : (st.meter == 0) with
    | true =>
      simp only [retape, hm, ↓reduceIte]
      rfl
    | false =>
      simp only [retape, hm, Bool.false_eq_true, ↓reduceIte] at hT ⊢
      let st' : MachineState :=
        { st with
          mem := fun spc adr =>
            if spc == space && decide (adr.toNat =
                BitVec.toNat (evalExpr ψ (splitDeltaEnv av (splitDeltaEnv sp ε).1).1 x)) then
              width.maskWord64 (evalExpr ψ (splitDeltaEnv av (splitDeltaEnv sp ε).1).2 y)
            else st.mem spc adr
          meter := st.meter - 1 }
      exact retapeOut_pre T₂ _ _ _ _ rfl (ih hs hk φ ψ hp _ _ hr st' hb T₂ hT)
  | specCapCheck _ _ sp x _ ih =>
    intro φ ψ hp δ ε hd st hb T₂ hT
    dsimp only at hT ⊢
    obtain ⟨hl, hr⟩ := splitDeltaEnv_pub_eq sp δ ε hd
    simp only [evalSem, Term.padLog] at hT ⊢
    rw [secrecy_noninterference_expr x φ ψ hp _ _ hl] at hT ⊢
    split
    · rename_i hCond
      simp only [hCond, ↓reduceIte] at hT
      exact ih hs he φ ψ hp _ _ hr st hb T₂ hT
    · rfl
  | parCommit rp sp w pc _ _ ih =>
    intro φ ψ hp δ ε hd st hb T₂ hT
    dsimp only at hT ⊢
    obtain ⟨hl, hr⟩ := splitDeltaEnv_pub_eq sp δ ε hd
    obtain ⟨hw, hpc⟩ := splitDeltaEnv_pub_eq rp _ _ hl
    obtain ⟨_, hk⟩ := Bool.and_eq_true_iff.mp he
    cases pc with
    | none =>
      simp only [evalSem, Term.padLog] at hT ⊢
      rw [evalRegWriteBatch_pub_eq φ ψ hp _ _ hw w] at hT ⊢
      cases hNd : !(listNodupNat (regWriteIds w)) with
      | true => rfl
      | false =>
        simp only [hNd, Bool.false_eq_true, ↓reduceIte] at hT
        simp only [Bool.false_eq_true, ↓reduceIte]
        let st' : MachineState :=
          { st with
            regs := applyRegUpdates st.regs
              (evalRegWriteBatch ψ (splitDeltaEnv rp (splitDeltaEnv sp ε).1).1 w)
            pc := st.pc }
        exact retapeOut_pre T₂ _ _ _ _ rfl
          (ih hs hk φ ψ hp (splitDeltaEnv sp δ).2 (splitDeltaEnv sp ε).2 hr st' hb T₂ hT)
    | some ePc =>
      simp only [evalSem, Term.padLog] at hT ⊢
      rw [evalRegWriteBatch_pub_eq φ ψ hp _ _ hw w,
          secrecy_noninterference_expr ePc φ ψ hp _ _ hpc] at hT ⊢
      cases hNd : !(listNodupNat (regWriteIds w)) with
      | true => rfl
      | false =>
        simp only [hNd, Bool.false_eq_true, ↓reduceIte] at hT
        simp only [Bool.false_eq_true, ↓reduceIte]
        let st' : MachineState :=
          { st with
            regs := applyRegUpdates st.regs
              (evalRegWriteBatch ψ (splitDeltaEnv rp (splitDeltaEnv sp ε).1).1 w)
            pc := evalExpr ψ (splitDeltaEnv rp (splitDeltaEnv sp ε).1).2 ePc }
        exact retapeOut_pre T₂ _ _ _ _ rfl
          (ih hs hk φ ψ hp (splitDeltaEnv sp δ).2 (splitDeltaEnv sp ε).2 hr st' hb T₂ hT)
  | @caseSum _ _ _ _ _ _ a₁ a₂ _ secP _ g₁ g₂ _ _ sp x _ _ il ir =>
    subst hs
    intro φ ψ hp δ ε hd st hb T₂ hT
    dsimp only at hT ⊢
    obtain ⟨hl, hr⟩ := splitDeltaEnv_pub_eq sp δ ε hd
    simp only [Term.isPadSafe, Bool.and_eq_true] at he
    obtain ⟨⟨⟨hle, _⟩, hy⟩, hn⟩ := he
    have hSec : secP = .pub := padSafe_le_pub hle
    subst hSec
    simp only [evalSem, Term.padLog] at hT ⊢
    rw [← secrecy_noninterference_expr x φ ψ hp _ _ hl] at hT ⊢
    cases hx : evalExpr φ (splitDeltaEnv sp δ).1 x with
    | inl v =>
      simp only [hx] at hT ⊢
      exact retapeOut_pre T₂ _ _ _ _ rfl
        (il rfl hy φ ψ hp
          (.cons (mkEntryVal (ty := a₁) (sec := .pub) g₁ v) (splitDeltaEnv sp δ).2)
          (.cons (mkEntryVal (ty := a₁) (sec := .pub) g₁ v) (splitDeltaEnv sp ε).2)
          ⟨rfl, hr⟩ st hb T₂ hT)
    | inr v =>
      simp only [hx] at hT ⊢
      exact retapeOut_pre T₂ _ _ _ _ rfl
        (ir rfl hn φ ψ hp
          (.cons (mkEntryVal (ty := a₂) (sec := .pub) g₂ v) (splitDeltaEnv sp δ).2)
          (.cons (mkEntryVal (ty := a₂) (sec := .pub) g₂ v) (splitDeltaEnv sp ε).2)
          ⟨rfl, hr⟩ st hb T₂ hT)
  | @gammaMux _ _ _ _ _ _ _ secCond _ sp c _ _ iy ino =>
    subst hs
    intro φ ψ hp δ ε hd st hb T₂ hT
    dsimp only at hT ⊢
    obtain ⟨hl, hr⟩ := splitDeltaEnv_pub_eq sp δ ε hd
    simp only [Term.isPadSafe, Bool.and_eq_true] at he
    obtain ⟨⟨⟨hle, _⟩, hy⟩, hn⟩ := he
    have hSec : secCond = .pub := padSafe_le_pub hle
    subst hSec
    have hCondEq :
        (evalExpr φ (splitDeltaEnv sp δ).1 c : Bool) =
        (evalExpr ψ (splitDeltaEnv sp ε).1 c : Bool) :=
      secrecy_noninterference_expr c φ ψ hp _ _ hl
    simp only [evalSem, Term.padLog] at hT ⊢
    rw [← hCondEq]
    split at hT
    · rename_i hc
      simp only [hc, ↓reduceIte]
      exact retapeOut_pre T₂ _ _ _ _ rfl
        (iy rfl hy φ ψ hp (splitDeltaEnv sp δ).2 (splitDeltaEnv sp ε).2 hr st hb T₂ hT)
    · rename_i hc
      simp only [hc]
      exact retapeOut_pre T₂ _ _ _ _ rfl
        (ino rfl hn φ ψ hp (splitDeltaEnv sp δ).2 (splitDeltaEnv sp ε).2 hr st hb T₂ hT)
  | @thetaLoop _ _ _ _ _ _ aTy bTy _ sec stride fuel sp x step cont ist ik =>
    subst hs
    intro φ ψ hp δ ε hd st hb T₂ hT
    dsimp only at hT ⊢
    obtain ⟨hl, hr⟩ := splitDeltaEnv_pub_eq sp δ ε hd
    simp only [Term.isPadSafe, Bool.and_eq_true] at he
    obtain ⟨⟨_, hStep⟩, hCont⟩ := he
    simp only [evalSem, Term.padLog] at hT ⊢
    rw [← secrecy_noninterference_expr x φ ψ hp _ _ hl]
    cases stride with
    | zero =>
      exact runThetaLoop_transports
        (fun acc => ist rfl hStep φ ψ hp
          (.cons (mkEntryVal (ty := aTy) (sec := .pub) .lin acc) .nil)
          (.cons (mkEntryVal (ty := aTy) (sec := .pub) .lin acc) .nil) ⟨rfl, trivial⟩)
        (fun acc cur => evalSem_frame step φ
          (.cons (mkEntryVal (ty := aTy) (sec := .pub) .lin acc) .nil) cur)
        (fun v => ik rfl hCont φ ψ hp
          (.cons (mkEntryVal (ty := bTy) (sec := .pub) .lin v) (splitDeltaEnv sp δ).2)
          (.cons (mkEntryVal (ty := bTy) (sec := .pub) .lin v) (splitDeltaEnv sp ε).2) ⟨rfl, hr⟩)
        (fun v cur => evalSem_frame cont φ
          (.cons (mkEntryVal (ty := bTy) (sec := .pub) .lin v) (splitDeltaEnv sp δ).2) cur)
        fuel (evalExpr φ (splitDeltaEnv sp δ).1 x) st hb T₂ hT
    | succ m =>
      exact runThetaPhases_transports (m + 1) st.phaseOffset
        (fun acc => ist rfl hStep φ ψ hp
          (.cons (mkEntryVal (ty := aTy) (sec := .pub) .lin acc) .nil)
          (.cons (mkEntryVal (ty := aTy) (sec := .pub) .lin acc) .nil) ⟨rfl, trivial⟩)
        (fun acc cur => evalSem_frame step φ
          (.cons (mkEntryVal (ty := aTy) (sec := .pub) .lin acc) .nil) cur)
        (fun v => ik rfl hCont φ ψ hp
          (.cons (mkEntryVal (ty := bTy) (sec := .pub) .lin v) (splitDeltaEnv sp δ).2)
          (.cons (mkEntryVal (ty := bTy) (sec := .pub) .lin v) (splitDeltaEnv sp ε).2) ⟨rfl, hr⟩)
        (fun v cur => evalSem_frame cont φ
          (.cons (mkEntryVal (ty := bTy) (sec := .pub) .lin v) (splitDeltaEnv sp δ).2) cur)
        fuel 0 (evalExpr φ (splitDeltaEnv sp δ).1 x) st hb T₂ hT
  | @bridgeCut _ _ _ _ _ _ _ _ label _ _ _ _ _ _ _ sp x _ ih =>
    intro φ ψ hp δ ε hd st hb T₂ hT
    dsimp only at hT ⊢
    obtain ⟨hl, hr⟩ := splitDeltaEnv_pub_eq sp δ ε hd
    simp only [evalSem, Term.padLog] at hT ⊢
    refine ih hs he φ ψ hp _ _ ?_ st hb T₂ hT
    cases label with
    | hid => exact hr
    | pub =>
      rw [secrecy_noninterference_expr x φ ψ hp _ _ hl]
      exact ⟨rfl, rfl, hr⟩
  | fillCut _ _ _ _ sp sp' x y _ ih =>
    subst hs
    intro φ ψ hp δ ε hd st hb T₂ hT
    dsimp only at hT ⊢
    obtain ⟨hl, hr⟩ := splitDeltaEnv_pub_eq sp δ ε hd
    obtain ⟨hy, hk⟩ := splitDeltaEnv_pub_eq sp' _ _ hr
    obtain ⟨_, hBody⟩ := Bool.and_eq_true_iff.mp he
    simp only [evalSem, Term.padLog] at hT ⊢
    rw [← secrecy_noninterference_expr x φ ψ hp _ _ hl,
        ← secrecy_noninterference_expr y φ ψ hp _ _ hy] at hT ⊢
    split
    · rename_i hSat
      simp only [hSat, ↓reduceIte] at hT
      refine ih rfl hBody φ ψ hp _ _ ?_ st hb T₂ hT
      exact ⟨rfl, rfl, hk⟩
    · rfl

/-- **Coupled Transport of `evalSem` Along `Term.padLog` (`Term.padLog_transports`):**
For any `hidOk`-admitted `.pub` term `e`, publicly equal environments `(φ, ψ)` and `(δ, ε)`,
and `st.blindCommit = defaultBlindCommit`, shifting `st.padTape` by `e.padLog φ ψ δ ε st` on
the consumed nonces makes `evalSem ψ ε (retape T₂ st) e = retapeOut T₂ (evalSem φ δ st e)`. -/
theorem Term.padLog_transports {hidOk : Ty S → Bool}
    (hLen : ∀ t, hidOk t = true → ∀ x y : t.denote,
      (t.encodeWords x).length = (t.encodeWords y).length)
    (e : Term S Φ D p q a .pub) (he : e.isPadSafe hidOk = true)
    (φ ψ : PhiEnv Φ) (hp : PhiPubEq φ ψ)
    (δ ε : DeltaEnv D) (hd : DeltaPubEq δ ε) :
    Transports (fun cur => evalSem φ δ cur e) (fun cur => evalSem ψ ε cur e)
      (fun cur => e.padLog φ ψ δ ε cur) :=
  padLog_transports_aux hLen e rfl he φ ψ hp δ ε hd

/-! ## Whole-tape triangular pad bijection (`Term.padMap` / `Term.padUnmap`) -/

/-- Forward whole-tape pad coupling map `T ↦ shiftTape (e.padLog φ ψ δ ε (retape T st)) T`.
At `T = st.padTape` this reduces definitionally to `shiftTape (e.padLog φ ψ δ ε st) st.padTape`. -/
@[expose] def Term.padMap (e : Term S Φ D p q a s)
    (φ ψ : PhiEnv Φ) (δ ε : DeltaEnv D) (st : MachineState) (T : PadTape) : PadTape :=
  shiftTape (e.padLog φ ψ δ ε (retape T st)) T

/-- Inverse whole-tape pad coupling map inverting `Term.padMap` nonce-by-nonce via prefix causality. -/
@[expose] def Term.padUnmap (e : Term S Φ D p q a s)
    (φ ψ : PhiEnv Φ) (δ ε : DeltaEnv D) (st : MachineState) (T : PadTape) : PadTape :=
  unshiftTape (fun T' => e.padLog φ ψ δ ε (retape T' st)) T

theorem Term.padUnmap_padMap (e : Term S Φ D p q a s)
    (φ ψ : PhiEnv Φ) (δ ε : DeltaEnv D) (st : MachineState)
    (hb : st.blindCommit = defaultBlindCommit) (T : PadTape) :
    e.padUnmap φ ψ δ ε st (e.padMap φ ψ δ ε st T) = T :=
  unshiftTape_shiftTape (fun T' => e.padLog φ ψ δ ε (retape T' st))
    (e.padLog_prefix_retape φ ψ δ ε st hb) T

theorem Term.padMap_padUnmap (e : Term S Φ D p q a s)
    (φ ψ : PhiEnv Φ) (δ ε : DeltaEnv D) (st : MachineState)
    (hb : st.blindCommit = defaultBlindCommit) (T : PadTape) :
    e.padMap φ ψ δ ε st (e.padUnmap φ ψ δ ε st T) = T :=
  shiftTape_unshiftTape (fun T' => e.padLog φ ψ δ ε (retape T' st))
    (e.padLog_prefix_retape φ ψ δ ε st hb) T

/-- **Whole-Tape Pad Coupling Bijection (`evalSem_pad_bijection`):**
For any `isPadSafe hidOk` `.pub` term `e` over fixed-length hidden payload types (`hLen`),
publicly equal environments `(φ, ψ)` and `(δ, ε)`, and `st.blindCommit = defaultBlindCommit`:
1. `e.padMap` and `e.padUnmap` are exact mutual inverses on `PadTape` (zero Gaussian elimination,
   zero rejection-sampling retries);
2. For every tape `T`, executing `e` under `(ψ, ε)` on `retape (e.padMap ... T) st` returns the
   exact outcome and observations of executing `e` under `(φ, δ)` on `retape T st` with only the
   final `padTape` field replaced. -/
theorem evalSem_pad_bijection {hidOk : Ty S → Bool}
    (hLen : ∀ t, hidOk t = true → ∀ x y : t.denote,
      (t.encodeWords x).length = (t.encodeWords y).length)
    (e : Term S Φ D p q a .pub) (he : e.isPadSafe hidOk = true)
    (φ ψ : PhiEnv Φ) (hp : PhiPubEq φ ψ)
    (δ ε : DeltaEnv D) (hd : DeltaPubEq δ ε)
    (st : MachineState) (hb : st.blindCommit = defaultBlindCommit) :
    (∀ T : PadTape, e.padUnmap φ ψ δ ε st (e.padMap φ ψ δ ε st T) = T) ∧
    (∀ T : PadTape, e.padMap φ ψ δ ε st (e.padUnmap φ ψ δ ε st T) = T) ∧
    (∀ T : PadTape,
      evalSem ψ ε (retape (e.padMap φ ψ δ ε st T) st) e =
        retapeOut (e.padMap φ ψ δ ε st T) (evalSem φ δ (retape T st) e)) := by
  refine ⟨e.padUnmap_padMap φ ψ δ ε st hb, e.padMap_padUnmap φ ψ δ ε st hb, fun T => ?_⟩
  have hTr := e.padLog_transports hLen he φ ψ hp δ ε hd (retape T st) hb (e.padMap φ ψ δ ε st T)
    (fun _ _ _ => rfl)
  exact hTr

/-- Erase the private `padTape` field from an outcome while retaining return value/trap,
all public `MachineState` fields (`pc`, `regs`, `mem`, `transcript`, `meter`, `blindNonce`,
`squeezeCursor`), and `StepObs`. -/
@[expose] def eraseTapeOut {α : Type} (r : StepOutcome α × StepObs) : StepOutcome α × StepObs :=
  retapeOut (fun _ => none) r

theorem eraseTapeOut_retapeOut {α : Type} (T : PadTape) (r : StepOutcome α × StepObs) :
    eraseTapeOut (retapeOut T r) = eraseTapeOut r :=
  retapeOut_retapeOut T (fun _ => none) r

/-- **Event Bijection Under Coupled Pads (`evalSem_pad_events`):**
Every tape-blind predicate `P` on `(StepOutcome a.denote × StepObs)` (including any predicate on
return values, traps, `StepObs`, `transcript`, `regs`, `mem`, and `pc`) holds on tape `T` for
`(φ, δ)` if and only if it holds on `e.padMap φ ψ δ ε st T` for `(ψ, ε)`. -/
theorem evalSem_pad_events {hidOk : Ty S → Bool}
    (hLen : ∀ t, hidOk t = true → ∀ x y : t.denote,
      (t.encodeWords x).length = (t.encodeWords y).length)
    (e : Term S Φ D p q a .pub) (he : e.isPadSafe hidOk = true)
    (φ ψ : PhiEnv Φ) (hp : PhiPubEq φ ψ)
    (δ ε : DeltaEnv D) (hd : DeltaPubEq δ ε)
    (st : MachineState) (hb : st.blindCommit = defaultBlindCommit)
    (P : StepOutcome a.denote × StepObs → Prop)
    (hBlind : ∀ (T' : PadTape) (r : StepOutcome a.denote × StepObs), P (retapeOut T' r) ↔ P r)
    (T : PadTape) :
    P (evalSem ψ ε (retape (e.padMap φ ψ δ ε st T) st) e) ↔
      P (evalSem φ δ (retape T st) e) := by
  have hBij := (evalSem_pad_bijection hLen e he φ ψ hp δ ε hd st hb).2.2 T
  rw [hBij]
  exact hBlind (e.padMap φ ψ δ ε st T) (evalSem φ δ (retape T st) e)

/-- `evalSem_pad_events` for the tape-erased outcome: no condition on the event predicate
`Q`. The hypotheses on payload lengths, admission, public equality of the environments and
the default blinder remain. -/
theorem evalSem_pad_public_events {hidOk : Ty S → Bool}
    (hLen : ∀ t, hidOk t = true → ∀ x y : t.denote,
      (t.encodeWords x).length = (t.encodeWords y).length)
    (e : Term S Φ D p q a .pub) (he : e.isPadSafe hidOk = true)
    (φ ψ : PhiEnv Φ) (hp : PhiPubEq φ ψ)
    (δ ε : DeltaEnv D) (hd : DeltaPubEq δ ε)
    (st : MachineState) (hb : st.blindCommit = defaultBlindCommit)
    (Q : StepOutcome a.denote × StepObs → Prop) (T : PadTape) :
    Q (eraseTapeOut (evalSem ψ ε (retape (e.padMap φ ψ δ ε st T) st) e)) ↔
      Q (eraseTapeOut (evalSem φ δ (retape T st) e)) :=
  evalSem_pad_events hLen e he φ ψ hp δ ε hd st hb (fun r => Q (eraseTapeOut r))
    (fun T' r => by rw [eraseTapeOut_retapeOut]) T

/-! ## Where the coupling acts -/

/-- The pair recorded at nonce `n` is diagonal, or `n` is below `hi` and both
payloads have at most `W` words. -/
@[expose] def PairBounded (W hi : Nat) (pr : PadPair) (n : Nat) : Prop :=
  pr.1 = pr.2 ∨ (n < hi ∧ pr.1.length ≤ W ∧ pr.2.length ≤ W)

/-- Every off-diagonal pair of the log sits at a nonce the run consumes and
has at most `W` words on each side. -/
@[expose] def BoundedLog {α : Type} (W : Nat) (f : StRun α) (l : StLog) : Prop :=
  ∀ st n, PairBounded W (outcomeState (f st).1).blindNonce (l st n) n

theorem seqLog_bounded {α β : Type} {W : Nat} (fin : MachineState → MachineState)
    (hfn : ∀ t, (fin t).blindNonce = t.blindNonce)
    {f : StRun α} {g : α → StRun β} {l₁ : StLog} {l₂ : α → StLog}
    (h₁ : BoundedLog W f l₁) (h₂ : ∀ v, BoundedLog W (g v) (l₂ v)) (fg : ∀ v, Framed (g v)) :
    BoundedLog W (seqRun fin f g) (seqLog f l₁ l₂) := by
  intro st n
  have h := h₁ st n
  cases hr : f st with
  | mk o obs =>
    rw [hr] at h
    cases o with
    | trapped r t =>
      rw [seqRun_trapped hr, seqLog_trapped hr]
      rcases h with hd | ⟨hn, hw⟩
      · exact Or.inl hd
      · exact Or.inr ⟨by show n < (fin t).blindNonce; rw [hfn t]; exact hn, hw⟩
    | ok v mid =>
      rw [seqRun_ok hr, seqLog_ok hr]
      by_cases hlt : n < mid.blindNonce
      · rw [joinLog_lt hlt]
        rcases h with hd | ⟨_, hw⟩
        · exact Or.inl hd
        · exact Or.inr ⟨Nat.lt_of_lt_of_le hlt (fg v mid).2.2, hw⟩
      · rw [joinLog_ge hlt]
        exact h₂ v mid n

theorem loopLog_bounded {A B C : Type} {W : Nat} {s : A → StRun (Sum A B)} {c : B → StRun C}
    {sl : A → StLog} {cl : B → StLog}
    (hs : ∀ x, BoundedLog W (s x) (sl x)) (hsf : ∀ x, Framed (s x))
    (hc : ∀ y, BoundedLog W (c y) (cl y)) (hcf : ∀ y, Framed (c y)) :
    ∀ (fuel : Nat) (x : A), BoundedLog W (runThetaLoop s c fuel x) (loopLog s sl cl fuel x) := by
  intro fuel
  induction fuel with
  | zero => intro x st n; exact Or.inl rfl
  | succ k ih =>
    intro x st n
    have h := seqLog_bounded (W := W) id (fun _ => rfl) (hs x)
      (g := Sum.elim (runThetaLoop s c k) c) (l₂ := Sum.elim (loopLog s sl cl k) cl)
      (fun v => by
        cases v with
        | inl x' => exact ih x'
        | inr y => exact hc y)
      (fun v => by
        cases v with
        | inl x' => exact runThetaLoop_frame s c hsf hcf k x'
        | inr y => exact hcf y)
      st n
    rw [runThetaLoop_succ]
    exact h

theorem phasesLog_bounded {A B C : Type} {W : Nat} {s : A → StRun (Sum A B)} {c : B → StRun C}
    {sl : A → StLog} {cl : B → StLog} (stride base : Nat)
    (hs : ∀ x, BoundedLog W (s x) (sl x)) (hsf : ∀ x, Framed (s x))
    (hc : ∀ y, BoundedLog W (c y) (cl y)) (hcf : ∀ y, Framed (c y)) :
    ∀ (fuel i : Nat) (x : A),
      BoundedLog W (runThetaPhases s c stride base fuel i x)
        (phasesLog s sl cl stride base fuel i x) := by
  intro fuel
  induction fuel with
  | zero => intro i x st n; exact Or.inl rfl
  | succ k ih =>
    intro i x st n
    have h := seqLog_bounded (W := W) (fun t => { t with phaseOffset := base }) (fun _ => rfl) (hs x)
      (g := Sum.elim (runThetaPhases s c stride base k (i + 1))
        (fun y t => c y { t with phaseOffset := base }))
      (l₂ := Sum.elim (phasesLog s sl cl stride base k (i + 1))
        (fun y t => cl y { t with phaseOffset := base }))
      (fun v => by
        cases v with
        | inl x' => exact ih (i + 1) x'
        | inr y => exact fun t m => hc y { t with phaseOffset := base } m)
      (fun v => by
        cases v with
        | inl x' => exact runThetaPhases_frame s c stride base hsf hcf k (i + 1) x'
        | inr y => exact fun t => hcf y { t with phaseOffset := base })
      { st with phaseOffset := base + i * stride } n
    rw [runThetaPhases_succ]
    exact h

set_option backward.match.sparseCases false in
private theorem padLog_bounded_aux {hidOk : Ty S → Bool} {W : Nat}
    (hW : ∀ t, hidOk t = true → ∀ x : t.denote, (t.encodeWords x).length ≤ W)
    (e : Term S Φ D p q a s) (hs : s = .pub) (he : e.isPadSafe hidOk = true) :
    ∀ (φ ψ : PhiEnv Φ), PhiPubEq φ ψ →
      ∀ (δ ε : DeltaEnv D), DeltaPubEq δ ε →
      BoundedLog W (fun cur => evalSem φ δ cur e) (fun cur => e.padLog φ ψ δ ε cur) := by
  induction e with
  | ret _ x | parkCut _ _ _ _ _ _ _ x =>
    intro φ ψ hp δ ε hd st n
    exact Or.inl rfl
  | @letNeed _ _ _ _ _ _ _ _ label _ g _ sp x _ ih =>
    intro φ ψ hp δ ε hd st n
    obtain ⟨hl, hr⟩ := splitDeltaEnv_pub_eq sp δ ε hd
    simp only [evalSem, Term.padLog]
    refine ih hs he φ ψ hp _ _ ?_ st n
    cases label with
    | hid => exact hr
    | pub => exact ⟨congrArg (mkEntryVal g) (secrecy_noninterference_expr x φ ψ hp _ _ hl), hr⟩
  | @letPair _ _ _ _ _ _ _ _ _ label _ g₁ g₂ _ _ sp x _ ih =>
    intro φ ψ hp δ ε hd st n
    obtain ⟨hl, hr⟩ := splitDeltaEnv_pub_eq sp δ ε hd
    simp only [evalSem, Term.padLog]
    refine ih hs he φ ψ hp _ _ ?_ st n
    cases label with
    | hid => exact hr
    | pub =>
      rw [secrecy_noninterference_expr x φ ψ hp _ _ hl]
      exact ⟨rfl, rfl, hr⟩
  | letPhi sp x k ix ik =>
    intro φ ψ hp δ ε hd st n
    obtain ⟨hl, hr⟩ := splitDeltaEnv_pub_eq sp δ ε hd
    obtain ⟨hx, hk⟩ := Bool.and_eq_true_iff.mp he
    have hSeq := seqLog_bounded (W := W) id (fun _ => rfl)
      (ix rfl hx φ ψ hp (splitDeltaEnv sp δ).1 (splitDeltaEnv sp ε).1 hl)
      (fun v => ik hs hk (.cons v φ) (.cons v ψ) ⟨rfl, hp⟩
        (splitDeltaEnv sp δ).2 (splitDeltaEnv sp ε).2 hr)
      (fun v cur => evalSem_frame k (.cons v φ) (splitDeltaEnv sp δ).2 cur)
    dsimp only
    rw [evalSem_letPhi_eq]
    exact hSeq st n
  | @shiftCommit _ _ _ _ pIn _ aTy _ secA _ holder tag g _ sp x k ih =>
    intro φ ψ hp δ ε hd st n
    obtain ⟨hl, hr⟩ := splitDeltaEnv_pub_eq sp δ ε hd
    obtain ⟨hAdm, hk⟩ := Bool.and_eq_true_iff.mp he
    let v₁ := evalExpr φ (splitDeltaEnv sp δ).1 x
    let v₂ := evalExpr ψ (splitDeltaEnv sp ε).1 x
    let cell₁ : CommittedCell aTy.denote := { val := v₁, phase := pIn + st.phaseOffset }
    let cell₂ : CommittedCell aTy.denote := { val := v₂, phase := pIn + st.phaseOffset }
    let δ' := DeltaEnv.cons (mkEntryVal (ty := .downPos aTy) (sec := secA) g cell₁)
      (splitDeltaEnv sp δ).2
    let ε' := DeltaEnv.cons (mkEntryVal (ty := .downPos aTy) (sec := secA) g cell₂)
      (splitDeltaEnv sp ε).2
    have hd' : DeltaPubEq δ' ε' := by
      cases secA with
      | hid => exact hr
      | pub =>
        have hv : v₁ = v₂ := secrecy_noninterference_expr x φ ψ hp _ _ hl
        dsimp only [δ', ε', cell₁, cell₂]
        rw [hv]
        exact ⟨rfl, hr⟩
    simp only [evalSem, Term.padLog]
    cases hc : (secA == SecrecyLabel.pub && holder == CommitHolder.localProver) with
    | true =>
      simp only [↓reduceIte]
      exact ih hs hk φ ψ hp δ' ε' hd'
        { st with transcript := st.transcript ++
            (tag :: UInt64.ofNat (pIn + st.phaseOffset) :: aTy.encodeWords v₁) } n
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      let st₁ : MachineState :=
        { st with
          transcript := st.transcript ++
            st.blindCommit tag (pIn + st.phaseOffset) holder (aTy.encodeWords v₁)
              (st.padTape st.blindNonce)
          blindNonce := st.blindNonce + 1 }
      have hFr : StRel st₁ (outcomeState (evalSem φ δ' st₁ k).1) := evalSem_frame k φ δ' st₁
      show PairBounded W (outcomeState (evalSem φ δ' st₁ k).1).blindNonce
        (joinLog (st.blindNonce + 1) (fun _ => (aTy.encodeWords v₁, aTy.encodeWords v₂))
          (k.padLog φ ψ δ' ε' st₁) n) n
      by_cases hlt : n < st.blindNonce + 1
      · rw [joinLog_lt hlt]
        cases Bool.or_eq_true_iff.mp hAdm with
        | inl hPub =>
          have hSec : secA = .pub := beq_iff_eq.mp hPub
          subst hSec
          have hv : v₁ = v₂ := secrecy_noninterference_expr x φ ψ hp _ _ hl
          exact Or.inl (congrArg aTy.encodeWords hv)
        | inr hOk =>
          exact Or.inr ⟨Nat.lt_of_lt_of_le hlt hFr.2.2, hW aTy hOk v₁, hW aTy hOk v₂⟩
      · rw [joinLog_ge hlt]
        exact ih hs hk φ ψ hp δ' ε' hd' st₁ n
  | squeezeChallenge r _ _ k ih =>
    intro φ ψ hp δ ε hd st n
    simp only [evalSem, Term.padLog]
    let ws := squeezeWords st.sponge st.transcript st.squeezeCursor (S.challengeWords r)
    let ch : (Ty.alg r).denote := S.decodeChallengeWords r ws
    let st' : MachineState :=
      { st with
        transcript := st.transcript ++ (squeezeDomainMarker st.squeezeCursor :: ws)
        squeezeCursor := st.squeezeCursor + S.challengeWords r }
    exact ih hs he (.cons ch φ) (.cons ch ψ) ⟨rfl, hp⟩ δ ε hd st' n
  | readReg _ _ _ _ ih | readPc _ _ _ ih =>
    intro φ ψ hp δ ε hd st n
    simp only [evalSem, Term.padLog]
    refine ih hs he φ ψ hp _ _ ?_ st n
    exact ⟨rfl, hd⟩
  | memLoad _ _ _ _ sp x _ ih =>
    intro φ ψ hp δ ε hd st n
    obtain ⟨hl, hr⟩ := splitDeltaEnv_pub_eq sp δ ε hd
    simp only [evalSem, Term.padLog]
    rw [secrecy_noninterference_expr x φ ψ hp _ _ hl]
    cases hm : (st.meter == 0) with
    | true =>
      simp only [↓reduceIte]
      exact Or.inl rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine ih hs he φ ψ hp _ _ ?_ { st with meter := st.meter - 1 } n
      exact ⟨rfl, hr⟩
  | memStore space width av sp x y _ ih =>
    intro φ ψ hp δ ε hd st n
    obtain ⟨hl, hr⟩ := splitDeltaEnv_pub_eq sp δ ε hd
    obtain ⟨_, hk⟩ := Bool.and_eq_true_iff.mp he
    simp only [evalSem, Term.padLog]
    cases hm : (st.meter == 0) with
    | true =>
      simp only [↓reduceIte]
      exact Or.inl rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact ih hs hk φ ψ hp _ _ hr _ n
  | specCapCheck _ _ sp x _ ih =>
    intro φ ψ hp δ ε hd st n
    obtain ⟨hl, hr⟩ := splitDeltaEnv_pub_eq sp δ ε hd
    simp only [evalSem, Term.padLog]
    split
    · rename_i hCond
      try simp only [hCond, ↓reduceIte]
      exact ih hs he φ ψ hp _ _ hr st n
    · rename_i hCond
      exact Or.inl rfl
  | parCommit rp sp w pc _ _ ih =>
    intro φ ψ hp δ ε hd st n
    obtain ⟨hl, hr⟩ := splitDeltaEnv_pub_eq sp δ ε hd
    obtain ⟨_, hk⟩ := Bool.and_eq_true_iff.mp he
    cases pc with
    | none =>
      simp only [evalSem, Term.padLog]
      cases hNd : !(listNodupNat (regWriteIds w)) with
      | true => exact Or.inl rfl
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact ih hs hk φ ψ hp (splitDeltaEnv sp δ).2 (splitDeltaEnv sp ε).2 hr _ n
    | some ePc =>
      simp only [evalSem, Term.padLog]
      cases hNd : !(listNodupNat (regWriteIds w)) with
      | true => exact Or.inl rfl
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact ih hs hk φ ψ hp (splitDeltaEnv sp δ).2 (splitDeltaEnv sp ε).2 hr _ n
  | @caseSum _ _ _ _ _ _ a₁ a₂ _ secP _ g₁ g₂ _ _ sp x _ _ il ir =>
    subst hs
    intro φ ψ hp δ ε hd st n
    obtain ⟨hl, hr⟩ := splitDeltaEnv_pub_eq sp δ ε hd
    simp only [Term.isPadSafe, Bool.and_eq_true] at he
    obtain ⟨⟨⟨hle, _⟩, hy⟩, hn⟩ := he
    have hSec : secP = .pub := padSafe_le_pub hle
    subst hSec
    simp only [evalSem, Term.padLog]
    rw [← secrecy_noninterference_expr x φ ψ hp _ _ hl]
    cases hx : evalExpr φ (splitDeltaEnv sp δ).1 x with
    | inl v =>
      exact il rfl hy φ ψ hp
        (.cons (mkEntryVal (ty := a₁) (sec := .pub) g₁ v) (splitDeltaEnv sp δ).2)
        (.cons (mkEntryVal (ty := a₁) (sec := .pub) g₁ v) (splitDeltaEnv sp ε).2)
        ⟨rfl, hr⟩ st n
    | inr v =>
      exact ir rfl hn φ ψ hp
        (.cons (mkEntryVal (ty := a₂) (sec := .pub) g₂ v) (splitDeltaEnv sp δ).2)
        (.cons (mkEntryVal (ty := a₂) (sec := .pub) g₂ v) (splitDeltaEnv sp ε).2)
        ⟨rfl, hr⟩ st n
  | @gammaMux _ _ _ _ _ _ _ secCond _ sp c _ _ iy ino =>
    subst hs
    intro φ ψ hp δ ε hd st n
    obtain ⟨hl, hr⟩ := splitDeltaEnv_pub_eq sp δ ε hd
    simp only [Term.isPadSafe, Bool.and_eq_true] at he
    obtain ⟨⟨⟨hle, _⟩, hy⟩, hn⟩ := he
    simp only [evalSem, Term.padLog]
    split
    · rename_i hCond
      try simp only [hCond, ↓reduceIte]
      exact iy rfl hy φ ψ hp (splitDeltaEnv sp δ).2 (splitDeltaEnv sp ε).2 hr st n
    · rename_i hCond
      try simp only [hCond, ↓reduceIte]
      exact ino rfl hn φ ψ hp (splitDeltaEnv sp δ).2 (splitDeltaEnv sp ε).2 hr st n
  | @thetaLoop _ _ _ _ _ _ aTy bTy _ sec stride fuel sp x step cont ist ik =>
    subst hs
    intro φ ψ hp δ ε hd st n
    obtain ⟨hl, hr⟩ := splitDeltaEnv_pub_eq sp δ ε hd
    simp only [Term.isPadSafe, Bool.and_eq_true] at he
    obtain ⟨⟨_, hStep⟩, hCont⟩ := he
    simp only [evalSem, Term.padLog]
    cases stride with
    | zero =>
      exact loopLog_bounded
        (fun acc => ist rfl hStep φ ψ hp
          (.cons (mkEntryVal (ty := aTy) (sec := .pub) .lin acc) .nil)
          (.cons (mkEntryVal (ty := aTy) (sec := .pub) .lin acc) .nil) ⟨rfl, trivial⟩)
        (fun acc cur => evalSem_frame step φ
          (.cons (mkEntryVal (ty := aTy) (sec := .pub) .lin acc) .nil) cur)
        (fun v => ik rfl hCont φ ψ hp
          (.cons (mkEntryVal (ty := bTy) (sec := .pub) .lin v) (splitDeltaEnv sp δ).2)
          (.cons (mkEntryVal (ty := bTy) (sec := .pub) .lin v) (splitDeltaEnv sp ε).2) ⟨rfl, hr⟩)
        (fun v cur => evalSem_frame cont φ
          (.cons (mkEntryVal (ty := bTy) (sec := .pub) .lin v) (splitDeltaEnv sp δ).2) cur)
        fuel (evalExpr φ (splitDeltaEnv sp δ).1 x) st n
    | succ m =>
      exact phasesLog_bounded (m + 1) st.phaseOffset
        (fun acc => ist rfl hStep φ ψ hp
          (.cons (mkEntryVal (ty := aTy) (sec := .pub) .lin acc) .nil)
          (.cons (mkEntryVal (ty := aTy) (sec := .pub) .lin acc) .nil) ⟨rfl, trivial⟩)
        (fun acc cur => evalSem_frame step φ
          (.cons (mkEntryVal (ty := aTy) (sec := .pub) .lin acc) .nil) cur)
        (fun v => ik rfl hCont φ ψ hp
          (.cons (mkEntryVal (ty := bTy) (sec := .pub) .lin v) (splitDeltaEnv sp δ).2)
          (.cons (mkEntryVal (ty := bTy) (sec := .pub) .lin v) (splitDeltaEnv sp ε).2) ⟨rfl, hr⟩)
        (fun v cur => evalSem_frame cont φ
          (.cons (mkEntryVal (ty := bTy) (sec := .pub) .lin v) (splitDeltaEnv sp δ).2) cur)
        fuel 0 (evalExpr φ (splitDeltaEnv sp δ).1 x) st n
  | @bridgeCut _ _ _ _ _ _ _ _ label _ _ _ _ _ _ _ sp x _ ih =>
    intro φ ψ hp δ ε hd st n
    obtain ⟨hl, hr⟩ := splitDeltaEnv_pub_eq sp δ ε hd
    simp only [evalSem, Term.padLog]
    refine ih hs he φ ψ hp _ _ ?_ st n
    cases label with
    | hid => exact hr
    | pub =>
      rw [secrecy_noninterference_expr x φ ψ hp _ _ hl]
      exact ⟨rfl, rfl, hr⟩
  | fillCut _ _ _ _ sp sp' x y _ ih =>
    subst hs
    intro φ ψ hp δ ε hd st n
    obtain ⟨hl, hr⟩ := splitDeltaEnv_pub_eq sp δ ε hd
    obtain ⟨hy, hk⟩ := splitDeltaEnv_pub_eq sp' _ _ hr
    obtain ⟨_, hBody⟩ := Bool.and_eq_true_iff.mp he
    simp only [evalSem, Term.padLog]
    rw [← secrecy_noninterference_expr x φ ψ hp _ _ hl,
        ← secrecy_noninterference_expr y φ ψ hp _ _ hy]
    split
    · rename_i hSat
      try simp only [hSat, ↓reduceIte]
      refine ih rfl hBody φ ψ hp _ _ ?_ st n
      exact ⟨rfl, rfl, hk⟩
    · rename_i hSat
      exact Or.inl rfl


/-- Off the diagonal, the log of an admitted term is confined to the nonces the
first run consumes, and to `W` words when every accepted hidden payload type
encodes to at most `W` words. -/
theorem Term.padLog_bounded {hidOk : Ty S → Bool} {W : Nat}
    (hW : ∀ t, hidOk t = true → ∀ x : t.denote, (t.encodeWords x).length ≤ W)
    (e : Term S Φ D p q a .pub) (he : e.isPadSafe hidOk = true)
    (φ ψ : PhiEnv Φ) (hp : PhiPubEq φ ψ)
    (δ ε : DeltaEnv D) (hd : DeltaPubEq δ ε) :
    BoundedLog W (fun cur => evalSem φ δ cur e) (fun cur => e.padLog φ ψ δ ε cur) :=
  padLog_bounded_aux hW e rfl he φ ψ hp δ ε hd

/-! ## A static bound on the nonces a run consumes -/

/-- The most pad nonces a run of the term can consume: one per blinded
commitment, the larger branch of a choice, and `fuel` rounds of a loop body. -/
@[expose] def Term.padNonceBound {Φ : List (Ty S × SecrecyLabel)} {D : List (BindEntry S)}
    {p q : Nat} {a : Ty S} {s : SecrecyLabel} : Term S Φ D p q a s → Nat
  | .ret .. | .parkCut .. => 0
  | .letNeed _ _ _ _ k | .letPair _ _ _ _ _ _ k | .readReg _ _ _ k | .readPc _ _ k
  | .memLoad _ _ _ _ _ _ k | .specCapCheck _ _ _ _ k | .squeezeChallenge _ _ _ k
  | .bridgeCut _ _ _ _ _ _ _ _ k | .parCommit _ _ _ _ _ k | .memStore _ _ _ _ _ _ k
  | .fillCut _ _ _ _ _ _ _ _ k => k.padNonceBound
  | .letPhi _ x k => x.padNonceBound + k.padNonceBound
  | .gammaMux _ _ x y | .caseSum _ _ _ _ _ _ x y => max x.padNonceBound y.padNonceBound
  | .thetaLoop fuel _ _ step k => fuel * step.padNonceBound + k.padNonceBound
  | .shiftCommit (secA := l) holder _ _ _ _ _ k =>
    k.padNonceBound + (if l == .pub && holder == .localProver then 0 else 1)

theorem runThetaLoop_nonce_le {A B C : Type}
    (stepFn : A → MachineState → StepOutcome (Sum A B) × StepObs)
    (contFn : B → MachineState → StepOutcome C × StepObs) (bs bk : Nat)
    (hs : ∀ x st, (outcomeState (stepFn x st).1).blindNonce ≤ st.blindNonce + bs)
    (hk : ∀ y st, (outcomeState (contFn y st).1).blindNonce ≤ st.blindNonce + bk) :
    ∀ (fuel : Nat) (x : A) (st : MachineState),
      (outcomeState (runThetaLoop stepFn contFn fuel x st).1).blindNonce ≤
        st.blindNonce + (fuel * bs + bk) := by
  intro fuel
  induction fuel with
  | zero => intro x st; exact Nat.le_add_right _ _
  | succ n ih =>
    intro x st
    have hstep := hs x st
    have e : (n + 1) * bs = n * bs + bs := Nat.succ_mul n bs
    rw [runThetaLoop]
    cases hr : stepFn x st with
    | mk o obs =>
      rw [hr] at hstep
      cases o with
      | trapped reason sTr =>
        have h1 : sTr.blindNonce ≤ st.blindNonce + bs := hstep
        show sTr.blindNonce ≤ _
        rw [e]; omega
      | ok v sNext =>
        have h1 : sNext.blindNonce ≤ st.blindNonce + bs := hstep
        cases v with
        | inl next =>
          refine Nat.le_trans (ih next sNext) ?_
          rw [e]; omega
        | inr done =>
          refine Nat.le_trans (hk done sNext) ?_
          rw [e]; omega

theorem runThetaPhases_nonce_le {A B C : Type}
    (stepFn : A → MachineState → StepOutcome (Sum A B) × StepObs)
    (contFn : B → MachineState → StepOutcome C × StepObs) (stride base bs bk : Nat)
    (hs : ∀ x st, (outcomeState (stepFn x st).1).blindNonce ≤ st.blindNonce + bs)
    (hk : ∀ y st, (outcomeState (contFn y st).1).blindNonce ≤ st.blindNonce + bk) :
    ∀ (fuel i : Nat) (x : A) (st : MachineState),
      (outcomeState (runThetaPhases stepFn contFn stride base fuel i x st).1).blindNonce ≤
        st.blindNonce + (fuel * bs + bk) := by
  intro fuel
  induction fuel with
  | zero => intro i x st; exact Nat.le_add_right _ _
  | succ n ih =>
    intro i x st
    have hstep := hs x { st with phaseOffset := base + i * stride }
    have e : (n + 1) * bs = n * bs + bs := Nat.succ_mul n bs
    rw [runThetaPhases]
    cases hr : stepFn x { st with phaseOffset := base + i * stride } with
    | mk o obs =>
      rw [hr] at hstep
      cases o with
      | trapped reason sTr =>
        have h1 : sTr.blindNonce ≤ st.blindNonce + bs := hstep
        show sTr.blindNonce ≤ _
        rw [e]; omega
      | ok v sNext =>
        have h1 : sNext.blindNonce ≤ st.blindNonce + bs := hstep
        cases v with
        | inl next =>
          refine Nat.le_trans (ih (i + 1) next sNext) ?_
          rw [e]; omega
        | inr done =>
          have h2 : (outcomeState (contFn done { sNext with phaseOffset := base }).1).blindNonce ≤
              sNext.blindNonce + bk := hk done { sNext with phaseOffset := base }
          refine Nat.le_trans h2 ?_
          rw [e]; omega

set_option backward.match.sparseCases false in
/-- A run ends at most `padNonceBound` nonces after it starts. -/
theorem evalSem_nonce_le (t : Term S Φ D p q a s) :
    ∀ (φ : PhiEnv Φ) (δ : DeltaEnv D) (st : MachineState),
      (outcomeState (evalSem φ δ st t).1).blindNonce ≤ st.blindNonce + t.padNonceBound := by
  induction t with
  | ret _ x => intro φ δ st; exact Nat.le_add_right _ _
  | parkCut _ _ _ _ _ _ _ x => intro φ δ st; exact Nat.le_add_right _ _
  | letNeed _ _ _ _ _ ih | letPair _ _ _ _ _ _ _ ih | readReg _ _ _ _ ih | readPc _ _ _ ih =>
    intro φ δ st
    simp only [evalSem, Term.padNonceBound]
    exact ih φ _ st
  | bridgeCut _ _ _ _ _ _ _ _ _ ih =>
    intro φ δ st
    simp only [evalSem, Term.padNonceBound]
    exact ih φ _ st
  | letPhi sp x k ix ik =>
    intro φ δ st
    have h1 := ix φ (splitDeltaEnv sp δ).1 st
    simp only [evalSem, Term.padNonceBound]
    cases hr : evalSem φ (splitDeltaEnv sp δ).1 st x with
    | mk o obs =>
      rw [hr] at h1
      cases o with
      | trapped reason sTr => exact Nat.le_trans h1 (by omega)
      | ok v mid =>
        have h1' : mid.blindNonce ≤ st.blindNonce + x.padNonceBound := h1
        exact Nat.le_trans (ik _ _ mid) (by omega)
  | @shiftCommit _ _ _ _ _ _ _ _ secA _ holder tag g _ sp x _ ih =>
    intro φ δ st
    simp only [evalSem, Term.padNonceBound]
    cases hc : (secA == SecrecyLabel.pub && holder == CommitHolder.localProver) with
    | true =>
      simp only [↓reduceIte]
      exact ih φ _ _
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine Nat.le_trans (ih φ _ _) ?_
      show st.blindNonce + 1 + _ ≤ st.blindNonce + (_ + 1)
      omega
  | squeezeChallenge _ _ _ _ ih =>
    intro φ δ st
    simp only [evalSem, Term.padNonceBound]
    exact ih _ δ _
  | memLoad _ _ _ _ sp x _ ih =>
    intro φ δ st
    simp only [evalSem, Term.padNonceBound]
    split
    · exact Nat.le_add_right _ _
    · exact ih φ _ _
  | memStore _ _ _ _ _ _ _ ih =>
    intro φ δ st
    simp only [evalSem, Term.padNonceBound]
    split
    · exact Nat.le_add_right _ _
    · exact ih φ _ _
  | specCapCheck _ _ _ _ _ ih =>
    intro φ δ st
    simp only [evalSem, Term.padNonceBound]
    split
    · exact ih φ _ st
    · exact Nat.le_add_right _ _
  | fillCut _ _ _ _ _ _ _ _ _ ih =>
    intro φ δ st
    simp only [evalSem, Term.padNonceBound]
    split
    · exact ih φ _ st
    · exact Nat.le_add_right _ _
  | parCommit _ _ w pc _ _ ih =>
    intro φ δ st
    cases pc with
    | none =>
      simp only [evalSem, Term.padNonceBound]
      split
      · exact Nat.le_add_right _ _
      · exact ih φ _ _
    | some e =>
      simp only [evalSem, Term.padNonceBound]
      split
      · exact Nat.le_add_right _ _
      · exact ih φ _ _
  | gammaMux sp c _ _ iy ino =>
    intro φ δ st
    simp only [evalSem, Term.padNonceBound]
    split
    · exact Nat.le_trans (iy φ _ st) (Nat.add_le_add_left (Nat.le_max_left _ _) _)
    · exact Nat.le_trans (ino φ _ st) (Nat.add_le_add_left (Nat.le_max_right _ _) _)
  | caseSum _ _ _ _ sp x _ _ il ir =>
    intro φ δ st
    simp only [evalSem, Term.padNonceBound]
    split
    · exact Nat.le_trans (il φ _ st) (Nat.add_le_add_left (Nat.le_max_left _ _) _)
    · exact Nat.le_trans (ir φ _ st) (Nat.add_le_add_left (Nat.le_max_right _ _) _)
  | @thetaLoop _ _ _ _ _ _ _ _ _ _ stride fuel sp x _ _ ist ik =>
    intro φ δ st
    simp only [evalSem, Term.padNonceBound]
    cases stride with
    | zero =>
      exact runThetaLoop_nonce_le _ _ _ _ (fun acc cur => ist φ _ cur) (fun v cur => ik φ _ cur)
        fuel _ st
    | succ n =>
      exact runThetaPhases_nonce_le _ _ (n + 1) st.phaseOffset _ _ (fun acc cur => ist φ _ cur)
        (fun v cur => ik φ _ cur) fuel 0 _ st

/-! ## The coupling moves only a finite box of pad words -/

/-- `T'` has a stream exactly where `T` has one, and the two streams at a nonce
agree at every word outside the first `W` words of the nonces below `N`. -/
@[expose] def PadBoxEq (N W : Nat) (T T' : PadTape) : Prop :=
  ∀ n, (T n = none ∧ T' n = none) ∨
    ∃ pads pads', T n = some pads ∧ T' n = some pads' ∧
      ∀ i, (N ≤ n ∨ W ≤ i) → pads' i = pads i

theorem shiftTape_boxEq {N W : Nat} (d : Nat → PadPair) (T : PadTape)
    (h : ∀ n, PairBounded W N (d n) n) : PadBoxEq N W T (shiftTape d T) := by
  intro n
  cases hT : T n with
  | none => exact Or.inl ⟨rfl, by show (T n).map _ = none; rw [hT]; rfl⟩
  | some pads =>
    refine Or.inr ⟨pads, shiftBlindPads (d n).1 (d n).2 pads, rfl,
      by show (T n).map _ = _; rw [hT]; rfl, ?_⟩
    intro i hi
    rcases h n with hd | ⟨hn, h1, h2⟩
    · rw [hd, shiftBlindPads_same]
    · rcases hi with hi | hi
      · exact absurd hn (Nat.not_lt_of_ge hi)
      · exact shiftBlindPads_beyond _ _ pads i (Nat.le_trans h1 hi) (Nat.le_trans h2 hi)

/-- The preimage of `T` is `T` shifted by the log read at the preimage. -/
theorem Term.padUnmap_eq_shift (e : Term S Φ D p q a s)
    (φ ψ : PhiEnv Φ) (δ ε : DeltaEnv D) (st : MachineState)
    (hb : st.blindCommit = defaultBlindCommit) (T : PadTape) :
    e.padUnmap φ ψ δ ε st T =
      shiftTape (e.padLog φ ψ δ ε (retape (e.padUnmap φ ψ δ ε st T) st)) T :=
  funext fun n => unshiftTape_apply (fun T' => e.padLog φ ψ δ ε (retape T' st))
    (e.padLog_prefix_retape φ ψ δ ε st hb) T n

/-- Off the diagonal, the pair an admitted term records at a nonce sits within
`padNonceBound` nonces of the start of the run and has at most `W` words on
each side, from every state. -/
theorem Term.padLog_pairBounded {hidOk : Ty S → Bool} {W : Nat}
    (hW : ∀ t, hidOk t = true → ∀ x : t.denote, (t.encodeWords x).length ≤ W)
    (e : Term S Φ D p q a .pub) (he : e.isPadSafe hidOk = true)
    (φ ψ : PhiEnv Φ) (hp : PhiPubEq φ ψ)
    (δ ε : DeltaEnv D) (hd : DeltaPubEq δ ε) (st : MachineState) (n : Nat) :
    PairBounded W (st.blindNonce + e.padNonceBound) (e.padLog φ ψ δ ε st n) n := by
  rcases e.padLog_bounded hW he φ ψ hp δ ε hd st n with h | ⟨hn, hw⟩
  · exact Or.inl h
  · exact Or.inr ⟨Nat.lt_of_lt_of_le hn (evalSem_nonce_le e φ δ st), hw⟩

/-- **The coupling acts inside a finite box.** For an admitted term whose
accepted hidden payload types encode to at most `W` words, `padMap` and
`padUnmap` keep every stream present or absent as it was and change only the
first `W` words of the `padNonceBound` nonces from the start of the run. -/
theorem Term.padMap_boxEq {hidOk : Ty S → Bool} {W : Nat}
    (hW : ∀ t, hidOk t = true → ∀ x : t.denote, (t.encodeWords x).length ≤ W)
    (e : Term S Φ D p q a .pub) (he : e.isPadSafe hidOk = true)
    (φ ψ : PhiEnv Φ) (hp : PhiPubEq φ ψ)
    (δ ε : DeltaEnv D) (hd : DeltaPubEq δ ε)
    (st : MachineState) (hb : st.blindCommit = defaultBlindCommit) (T : PadTape) :
    PadBoxEq (st.blindNonce + e.padNonceBound) W T (e.padMap φ ψ δ ε st T) ∧
    PadBoxEq (st.blindNonce + e.padNonceBound) W T (e.padUnmap φ ψ δ ε st T) := by
  refine ⟨shiftTape_boxEq _ T
    (fun n => e.padLog_pairBounded hW he φ ψ hp δ ε hd (retape T st) n), ?_⟩
  have h := shiftTape_boxEq (N := st.blindNonce + e.padNonceBound)
    (e.padLog φ ψ δ ε (retape (e.padUnmap φ ψ δ ε st T) st)) T
    (fun n => e.padLog_pairBounded hW he φ ψ hp δ ε hd (retape (e.padUnmap φ ψ δ ε st T) st) n)
  rw [← e.padUnmap_eq_shift φ ψ δ ε st hb T] at h
  exact h

/-! ## Counting tapes -/

/-- **Equal counts over an invariant finite family of tapes.** Over a
duplicate-free list of tapes that `padMap` and `padUnmap` map into itself,
every Boolean test of the tape-erased outcome accepts the same number of tapes
in the two runs. -/
theorem evalSem_pad_view_count {hidOk : Ty S → Bool}
    (hLen : ∀ t, hidOk t = true → ∀ x y : t.denote,
      (t.encodeWords x).length = (t.encodeWords y).length)
    (e : Term S Φ D p q a .pub) (he : e.isPadSafe hidOk = true)
    (φ ψ : PhiEnv Φ) (hp : PhiPubEq φ ψ)
    (δ ε : DeltaEnv D) (hd : DeltaPubEq δ ε)
    (st : MachineState) (hb : st.blindCommit = defaultBlindCommit)
    (Ts : List PadTape) (hNd : Ts.Nodup)
    (hMap : ∀ T, T ∈ Ts → e.padMap φ ψ δ ε st T ∈ Ts)
    (hUnmap : ∀ T, T ∈ Ts → e.padUnmap φ ψ δ ε st T ∈ Ts)
    (Q : StepOutcome a.denote × StepObs → Bool) :
    (Ts.filter fun T => Q (eraseTapeOut (evalSem ψ ε (retape T st) e))).length =
      (Ts.filter fun T => Q (eraseTapeOut (evalSem φ δ (retape T st) e))).length := by
  obtain ⟨hUM, hMU, hRun⟩ := evalSem_pad_bijection hLen e he φ ψ hp δ ε hd st hb
  have hNdMap : (Ts.map (e.padMap φ ψ δ ε st)).Nodup :=
    List.Pairwise.map _ (fun T T' hne heq => hne (by
      have := congrArg (e.padUnmap φ ψ δ ε st) heq
      rwa [hUM, hUM] at this)) hNd
  have hPerm : (Ts.map (e.padMap φ ψ δ ε st)).Perm Ts :=
    (List.perm_ext_iff_of_nodup hNdMap hNd).mpr fun T' =>
      ⟨fun h => by
        obtain ⟨T, hT, rfl⟩ := List.mem_map.mp h
        exact hMap T hT,
       fun h => List.mem_map.mpr ⟨e.padUnmap φ ψ δ ε st T', hUnmap T' h, hMU T'⟩⟩
  rw [← (hPerm.filter _).length_eq, List.filter_map, List.length_map]
  refine congrArg List.length (List.filter_congr fun T _ => ?_)
  show Q (eraseTapeOut (evalSem ψ ε (retape (e.padMap φ ψ δ ε st T) st) e)) = _
  rw [hRun T, eraseTapeOut_retapeOut]

/-! ## The uniform box of pad words -/

open Aurora.Proof.PresSquares (coinDraws coinDraws_succ mem_coinDraws nodup_coinDraws)

/-- Every 64-bit word, once. This and its sole data consumer, `padBox`,
are enumeration specifications. Inline both at use sites so importing
the proofs never builds the 2^64-element list during initialization. -/
@[macro_inline, expose] def allPadWords : List UInt64 := (List.range (2 ^ 64)).map UInt64.ofNat

theorem mem_allPadWords (w : UInt64) : w ∈ allPadWords :=
  List.mem_map.mpr ⟨w.toNat, List.mem_range.mpr w.toNat_lt, UInt64.ofNat_toNat⟩

theorem nodup_allPadWords : allPadWords.Nodup :=
  List.pairwise_map.mpr (List.Pairwise.imp_of_mem (fun {a b} ha hb hne heq => hne (by
    have h := congrArg UInt64.toNat heq
    rw [UInt64.toNat_ofNat', UInt64.toNat_ofNat', Nat.mod_eq_of_lt (List.mem_range.mp ha),
      Nat.mod_eq_of_lt (List.mem_range.mp hb)] at h
    exact h)) List.nodup_range)

/-- Replace the leading words of a stream by `ws`. -/
@[expose] def overwritePads (ws : List UInt64) (pads : BlindPads) : BlindPads :=
  fun i => ws[i]?.getD (pads i)

/-- The tape `B` with the leading words of the stream at nonce `n` replaced by
row `n` of `m`. -/
@[expose] def boxTape (B : PadTape) (m : List (List UInt64)) : PadTape :=
  fun n => (B n).map (overwritePads (m[n]?.getD []))

/-- Every tape that agrees with `B` outside the first `W` words of the nonces
below `N`, listed by the `N` rows of `W` words it carries there. -/
@[macro_inline, expose] def padBox (B : PadTape) (N W : Nat) : List PadTape :=
  (coinDraws (coinDraws allPadWords W) N).map (boxTape B)

theorem PadBoxEq.refl (N W : Nat) (T : PadTape) : PadBoxEq N W T T := by
  intro n
  cases hT : T n with
  | none => exact Or.inl ⟨rfl, rfl⟩
  | some pads => exact Or.inr ⟨pads, pads, rfl, rfl, fun _ _ => rfl⟩

theorem PadBoxEq.trans_le {N₀ N W : Nat} {T₁ T₂ T₃ : PadTape}
    (h₁ : PadBoxEq N W T₁ T₂) (h₂ : PadBoxEq N₀ W T₂ T₃) (hN : N₀ ≤ N) :
    PadBoxEq N W T₁ T₃ := by
  intro n
  rcases h₁ n with ⟨a, b⟩ | ⟨pads, pads', a, b, c⟩
  · rcases h₂ n with ⟨_, b'⟩ | ⟨q, q', a', _, _⟩
    · exact Or.inl ⟨a, b'⟩
    · rw [b] at a'; cases a'
  · rcases h₂ n with ⟨a', _⟩ | ⟨q, q', a', b', c'⟩
    · rw [b] at a'; cases a'
    · rw [b] at a'
      cases a'
      exact Or.inr ⟨pads, q', a, b', fun i hi =>
        (c' i (hi.imp (Nat.le_trans hN) id)).trans (c i hi)⟩

theorem padBoxEq_of_mem_padBox {B T : PadTape} {N W : Nat} (h : T ∈ padBox B N W) :
    PadBoxEq N W B T := by
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp h
  obtain ⟨hmLen, hmRows⟩ := (mem_coinDraws _ N m).mp hm
  intro n
  cases hB : B n with
  | none => exact Or.inl ⟨rfl, by show (B n).map _ = none; rw [hB]; rfl⟩
  | some pads =>
    refine Or.inr ⟨pads, overwritePads (m[n]?.getD []) pads, rfl,
      by show (B n).map _ = _; rw [hB]; rfl, ?_⟩
    intro i hi
    show (m[n]?.getD [])[i]?.getD (pads i) = pads i
    have hNone : (m[n]?.getD [])[i]? = none := by
      cases hRow : m[n]? with
      | none => exact List.getElem?_nil
      | some row =>
        have hRowLen : row.length = W :=
          ((mem_coinDraws _ W row).mp (hmRows row (List.mem_of_getElem? hRow))).1
        rcases hi with hi | hi
        · have hOut : m[n]? = none := List.getElem?_eq_none (by omega)
          rw [hOut] at hRow
          cases hRow
        · exact List.getElem?_eq_none (by show row.length ≤ i; omega)
    rw [hNone]
    rfl

theorem mem_padBox_of_padBoxEq {B T : PadTape} {N W : Nat} (h : PadBoxEq N W B T) :
    T ∈ padBox B N W := by
  let word : Nat → Nat → UInt64 := fun n i =>
    match T n with
    | some pads => pads i
    | none => 0
  let m : List (List UInt64) := (List.range N).map fun n => (List.range W).map (word n)
  refine List.mem_map.mpr ⟨m, (mem_coinDraws _ N m).mpr
    ⟨by simp only [m, List.length_map, List.length_range], ?_⟩, ?_⟩
  · intro row hrow
    obtain ⟨n, _, rfl⟩ := List.mem_map.mp hrow
    exact (mem_coinDraws _ W _).mpr
      ⟨by simp only [List.length_map, List.length_range], fun w _ => mem_allPadWords w⟩
  · funext n
    rcases h n with ⟨hB, hT⟩ | ⟨pads, pads', hB, hT, hOut⟩
    · show (B n).map _ = T n
      rw [hB, hT]
      rfl
    · show (B n).map _ = T n
      rw [hB, hT]
      refine congrArg some (funext fun i => ?_)
      show (m[n]?.getD [])[i]?.getD (pads i) = pads' i
      by_cases hn : n < N
      · have hRow : m[n]? = some ((List.range W).map (word n)) := by
          simp only [m, List.getElem?_map, List.getElem?_range hn, Option.map_some]
        rw [hRow]
        show (((List.range W).map (word n))[i]?).getD (pads i) = pads' i
        by_cases hi : i < W
        · have hWord : ((List.range W).map (word n))[i]? = some (word n i) := by
            simp only [List.getElem?_map, List.getElem?_range hi, Option.map_some]
          rw [hWord]
          show word n i = pads' i
          simp only [word, hT]
        · have hWord : ((List.range W).map (word n))[i]? = none :=
            List.getElem?_eq_none (by simp only [List.length_map, List.length_range]; omega)
          rw [hWord]
          exact (hOut i (Or.inr (Nat.le_of_not_lt hi))).symm
      · have hRow : m[n]? = none :=
          List.getElem?_eq_none (by simp only [m, List.length_map, List.length_range]; omega)
        rw [hRow]
        exact (hOut i (Or.inl (Nat.le_of_not_lt hn))).symm

theorem nodup_padBox {B : PadTape} {N W : Nat}
    (hProv : ∀ n, n < N → ∃ pads, B n = some pads) : (padBox B N W).Nodup := by
  refine List.pairwise_map.mpr (List.Pairwise.imp_of_mem (fun {m m'} hm hm' hne heq => hne ?_)
    (nodup_coinDraws (nodup_coinDraws nodup_allPadWords W) N))
  obtain ⟨hLen, hRows⟩ := (mem_coinDraws _ N m).mp hm
  obtain ⟨hLen', hRows'⟩ := (mem_coinDraws _ N m').mp hm'
  refine List.ext_getElem? fun n => ?_
  by_cases hn : n < N
  · obtain ⟨pads, hB⟩ := hProv n hn
    obtain ⟨row, hr⟩ : ∃ row, m[n]? = some row :=
      ⟨m[n]'(by omega), List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨row', hr'⟩ : ∃ row', m'[n]? = some row' :=
      ⟨m'[n]'(by omega), List.getElem?_eq_getElem (by omega)⟩
    have hW : row.length = W := ((mem_coinDraws _ W row).mp (hRows row (List.mem_of_getElem? hr))).1
    have hW' : row'.length = W :=
      ((mem_coinDraws _ W row').mp (hRows' row' (List.mem_of_getElem? hr'))).1
    have hAt : (B n).map (overwritePads (m[n]?.getD [])) =
        (B n).map (overwritePads (m'[n]?.getD [])) := congrFun heq n
    rw [hB, hr, hr'] at hAt
    have hOv : overwritePads row pads = overwritePads row' pads := Option.some.inj hAt
    rw [hr, hr']
    refine congrArg some (List.ext_getElem? fun i => ?_)
    by_cases hi : i < W
    · obtain ⟨w, hw⟩ : ∃ w, row[i]? = some w :=
        ⟨row[i]'(by omega), List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨w', hw'⟩ : ∃ w', row'[i]? = some w' :=
        ⟨row'[i]'(by omega), List.getElem?_eq_getElem (by omega)⟩
      have hi' : row[i]?.getD (pads i) = row'[i]?.getD (pads i) := congrFun hOv i
      rw [hw, hw'] at hi'
      rw [hw, hw']
      exact congrArg some hi'
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

/-- **Equal counts over uniform pads.** Fix a tape `B` with a stream at every
nonce below `N`, where `N` covers the nonces the term can consume, and let the
first `W` words of those `N` streams range over all values, where `W` bounds
the encoding of every accepted hidden payload type. Then every Boolean test of
the tape-erased outcome accepts the same number of these tapes in the two
runs. -/
theorem evalSem_pad_uniform {hidOk : Ty S → Bool} {W : Nat}
    (hLen : ∀ t, hidOk t = true → ∀ x y : t.denote,
      (t.encodeWords x).length = (t.encodeWords y).length)
    (hW : ∀ t, hidOk t = true → ∀ x : t.denote, (t.encodeWords x).length ≤ W)
    (e : Term S Φ D p q a .pub) (he : e.isPadSafe hidOk = true)
    (φ ψ : PhiEnv Φ) (hp : PhiPubEq φ ψ)
    (δ ε : DeltaEnv D) (hd : DeltaPubEq δ ε)
    (st : MachineState) (hb : st.blindCommit = defaultBlindCommit)
    (B : PadTape) (N : Nat) (hN : st.blindNonce + e.padNonceBound ≤ N)
    (hProv : ∀ n, n < N → ∃ pads, B n = some pads)
    (Q : StepOutcome a.denote × StepObs → Bool) :
    ((padBox B N W).filter fun T => Q (eraseTapeOut (evalSem ψ ε (retape T st) e))).length =
      ((padBox B N W).filter fun T => Q (eraseTapeOut (evalSem φ δ (retape T st) e))).length :=
  evalSem_pad_view_count hLen e he φ ψ hp δ ε hd st hb (padBox B N W) (nodup_padBox hProv)
    (fun T hT => mem_padBox_of_padBoxEq ((padBoxEq_of_mem_padBox hT).trans_le
      (e.padMap_boxEq hW he φ ψ hp δ ε hd st hb T).1 hN))
    (fun T hT => mem_padBox_of_padBoxEq ((padBoxEq_of_mem_padBox hT).trans_le
      (e.padMap_boxEq hW he φ ψ hp δ ε hd st hb T).2 hN))
    Q

/-! ## Closed Two-Round Adaptive Witness (Premise Inhabitation & Gate 4 Witnesses) -/

/-- Two-round adaptive hidden-commitment program over `stdAlgSig`:
1. Commits secret input #0 (`s₀ : BitVec 64`, `.hid`) under `.blindedTwoParty` at nonce `0`;
2. Squeezes a live Fiat–Shamir challenge `ch : GF2_64` from the masked transcript;
3. Commits secret input #1 multiplied by the challenge (`s₁ * ch`, `.hid`) at nonce `1` and
   returns `ch`. The nonce-1 shift is then `(s₁ + s₁') * ch` for the two secrets `s₁`, `s₁'`,
   which varies with the challenge and so with the stream at nonce 0. (Committing `s₁ + ch`
   would not do: the challenge is the same in both runs and cancels in characteristic 2.) -/
@[expose] def adaptiveTwoCommitTerm :
    Term stdAlgSig [(.word 64, .hid), (.alg .gf2_64, .hid)] [] 0 1 (.alg .gf2_64) .pub :=
  .shiftCommit .blindedTwoParty 0xA1 .omega ⟨by decide, by decide⟩ .nil
    (.phiVar (sec := .hid) (.here rfl) .nil)
    (.squeezeChallenge .gf2_64 (by decide) ⟨.gf2_64, rfl⟩
      (.shiftCommit .blindedTwoParty 0xA2 .omega ⟨by decide, by decide⟩
        (.cons (g₁ := .zero) (g₂ := .omega) (by decide) (by decide) .nil)
        (.algBin .mul (.cons (g₁ := .zero) (g₂ := .zero) (by decide) (by decide) .nil)
          (.phiVar (sec := .hid) (.there (.there (.here rfl))) (.cons rfl .nil))
          (.weakenSec (s₁ := .pub) (s₂ := .hid) rfl
            (.phiVar (sec := .pub) (.here rfl) (.cons rfl .nil))))
        (.ret (Nat.le_refl 1)
          (.phiVar (sec := .pub) (.here rfl) (.cons rfl (.cons rfl .nil))))))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
/-- Closed joint witness inhabiting `TapeShift`, `StRel`, `Framed`, `Transports`, `TapeLocal`,
`PrefixLog`, `DiagLog`, `Term.isPadSafe`, and `evalSem_pad_bijection` on distinct secret pairs.
Changing only the first stream changes the shift at nonce 1. Both input tapes
carry the same zero stream there, and the two mapped streams differ at word 0. -/
theorem padCoupling_adaptive_witness :
    let e := adaptiveTwoCommitTerm
    let φ : PhiEnv [(.word (Sig := stdAlgSig) 64, .hid), (.alg .gf2_64, .hid)] :=
      .cons 0x1111#64 (.cons ⟨0x2222#64⟩ .nil)
    let ψ : PhiEnv [(.word (Sig := stdAlgSig) 64, .hid), (.alg .gf2_64, .hid)] :=
      .cons 0x9999#64 (.cons ⟨0xAAAA#64⟩ .nil)
    let T₀ : PadTape := fun n => some (fun _ => if n = 0 then 0xCAFE else 0)
    let T₁ : PadTape := fun n => if n = 0 then some (fun _ => 0xBEEF) else T₀ n
    let st₀ : MachineState :=
      { pc := 0, regs := fun _ => 0, mem := fun _ _ => 0,
        transcript := [], sponge := defaultSponge, squeezeCursor := 0,
        meter := 16, padTape := T₀, blindCommit := defaultBlindCommit, blindNonce := 0 }
    e.isPadSafe Ty.stdFixedWidth = true ∧
    e.isIfcSafe = false ∧
    TapeShift T₀ (e.padMap φ ψ .nil .nil st₀ T₀) (e.padLog φ ψ .nil .nil st₀) 0 2 ∧
    StRel st₀ (outcomeState (evalSem φ .nil st₀ e).1) ∧
    Framed (fun cur => evalSem φ .nil cur e) ∧
    DiagLog (fun cur => e.padLog φ φ .nil .nil cur) ∧
    TapeLocal (fun cur => evalSem φ .nil cur e) ∧
    PrefixLog (fun cur => e.padLog φ ψ .nil .nil cur) ∧
    Transports (fun cur => evalSem φ .nil cur e) (fun cur => evalSem ψ .nil cur e)
      (fun cur => e.padLog φ ψ .nil .nil cur) ∧
    e.padUnmap φ ψ .nil .nil st₀ (e.padMap φ ψ .nil .nil st₀ T₀) = T₀ ∧
    eraseTapeOut (evalSem ψ .nil (retape (e.padMap φ ψ .nil .nil st₀ T₀) st₀) e) =
      eraseTapeOut (evalSem φ .nil st₀ e) ∧
    T₁ 0 ≠ T₀ 0 ∧ (∀ n, n ≠ 0 → T₁ n = T₀ n) ∧ T₁ 1 = T₀ 1 ∧
    e.padMap φ ψ .nil .nil st₀ T₁ 1 ≠ e.padMap φ ψ .nil .nil st₀ T₀ 1 ∧
    shiftBlindPads (e.padLog φ ψ .nil .nil (retape T₁ st₀) 1).1
        (e.padLog φ ψ .nil .nil (retape T₁ st₀) 1).2 (fun _ => 0) 0 ≠
      shiftBlindPads (e.padLog φ ψ .nil .nil st₀ 1).1
        (e.padLog φ ψ .nil .nil st₀ 1).2 (fun _ => 0) 0 := by
  intro e φ ψ T₀ T₁ st₀
  have hSafe : e.isPadSafe Ty.stdFixedWidth = true := rfl
  have hp : PhiPubEq φ ψ := trivial
  have hd : DeltaPubEq (Sig := stdAlgSig) (Δ := []) .nil .nil := trivial
  have hBij := evalSem_pad_bijection Ty.stdFixedWidth_length e hSafe φ ψ hp .nil .nil hd st₀ rfl
  have shifted :
      shiftBlindPads (e.padLog φ ψ .nil .nil (retape T₁ st₀) 1).1
        (e.padLog φ ψ .nil .nil (retape T₁ st₀) 1).2 (fun _ => 0) 0 ≠
      shiftBlindPads (e.padLog φ ψ .nil .nil st₀ 1).1
        (e.padLog φ ψ .nil .nil st₀ 1).2 (fun _ => 0) 0 := by decide +kernel
  refine ⟨hSafe, rfl, fun _ _ _ => rfl, evalSem_frame e φ .nil st₀,
    fun cur => evalSem_frame e φ .nil cur,
    e.padLog_diag φ .nil,
    evalSem_tapeLocal e φ .nil,
    e.padLog_prefix φ ψ .nil .nil,
    e.padLog_transports Ty.stdFixedWidth_length hSafe φ ψ hp .nil .nil hd,
    hBij.1 T₀, ?_, ?_, fun n hn => ite_eq_right hn, rfl, ?_, shifted⟩
  · have hEq := hBij.2.2 T₀
    have hRet : retape T₀ st₀ = st₀ := rfl
    rw [hRet] at hEq
    rw [hEq, eraseTapeOut_retapeOut]
  · intro eq
    exact (by decide : (0xBEEF : UInt64) ≠ 0xCAFE)
      (congrArg (fun stream => stream.map (fun p => p 0) |>.getD 0) eq)
  · intro eq
    exact shifted (congrArg (fun stream => stream.map (fun p => p 0) |>.getD 0) eq)

/-! ## Closed witness: a strided loop, a public branch, three hidden commitments -/

/-- Loop body over a public flag: on `true` commit hidden input #0 under
`.blindedTwoParty` and continue with `false`; on `false` commit it again under
`.offlineDA` and leave the loop. -/
@[expose] def loopedCommitStep :
    Term stdAlgSig [(.word 64, .hid), (.alg .gf2_64, .hid)] [⟨.bool, .lin, .pub⟩] 0 (0 + 2)
      (.sum .bool .unit) .pub :=
  .gammaMux (secCond := .pub) (.cons (g₁ := .lin) (g₂ := .zero) (by decide) (by decide) .nil)
    (.deltaVar (.here rfl rfl .nil))
    (.shiftCommit .blindedTwoParty 0xB1 .omega ⟨by decide, by decide⟩
      (.cons (g₁ := .zero) (g₂ := .zero) (by decide) (by decide) .nil)
      (.phiVar (sec := .hid) (.here rfl) (.cons rfl .nil))
      (.ret (by decide) (.inl (.litBool false (.cons rfl (.cons rfl .nil))))))
    (.shiftCommit .offlineDA 0xB2 .omega ⟨by decide, by decide⟩
      (.cons (g₁ := .zero) (g₂ := .zero) (by decide) (by decide) .nil)
      (.phiVar (sec := .hid) (.here rfl) (.cons rfl .nil))
      (.ret (by decide) (.inr (.litUnit (.cons rfl (.cons rfl .nil))))))

/-- After the loop: squeeze a challenge from the masked transcript and commit
hidden input #1 times that challenge. -/
@[expose] def loopedCommitExit :
    Term stdAlgSig [(.word 64, .hid), (.alg .gf2_64, .hid)] [⟨.unit, .lin, .pub⟩]
      (0 + 2 * 2) 5 .unit .pub :=
  .squeezeChallenge .gf2_64 (by decide) ⟨.gf2_64, rfl⟩
    (.shiftCommit .blindedTwoParty 0xB3 .omega ⟨by decide, by decide⟩
      (.cons (g₁ := .zero) (g₂ := .lin) (by decide) (by decide) .nil)
      (.algBin .mul (.cons (g₁ := .zero) (g₂ := .zero) (by decide) (by decide) .nil)
        (.phiVar (sec := .hid) (.there (.there (.here rfl))) (.cons rfl .nil))
        (.weakenSec (s₁ := .pub) (s₂ := .hid) rfl
          (.phiVar (sec := .pub) (.here rfl) (.cons rfl .nil))))
      (.ret (Nat.le_refl 5) (.deltaVar (.there rfl (.here rfl rfl .nil)))))

/-- Two rounds of `loopedCommitStep` with phase stride 2, then `loopedCommitExit`. -/
@[expose] def loopedCommitTerm :
    Term stdAlgSig [(.word 64, .hid), (.alg .gf2_64, .hid)] [] 0 5 .unit .pub :=
  .thetaLoop (phaseStride := 2) (a := .bool) (b := .unit) 2 .nil (.litBool true .nil)
    loopedCommitStep loopedCommitExit

/-- Closed witness on two different pairs of hidden inputs: the term is
admitted with one-word hidden payloads and refused by `isIfcSafe`; it consumes
three nonces; the two runs commit different payloads at nonces 0 and 1; the
coupling stays inside the `3 × 1` box; and over all `2 ^ 192` tapes of that
box every Boolean test of the public outcome accepts equally many tapes in
the two runs. -/
theorem padCoupling_looped_witness :
    let e := loopedCommitTerm
    let φ : PhiEnv [(.word (Sig := stdAlgSig) 64, .hid), (.alg .gf2_64, .hid)] :=
      .cons 0x1111#64 (.cons ⟨0x2222#64⟩ .nil)
    let ψ : PhiEnv [(.word (Sig := stdAlgSig) 64, .hid), (.alg .gf2_64, .hid)] :=
      .cons 0x9999#64 (.cons ⟨0xAAAA#64⟩ .nil)
    let T₀ : PadTape := fun _ => some (fun _ => 0xCAFE)
    let st₀ : MachineState :=
      { pc := 0, regs := fun _ => 0, mem := fun _ _ => 0,
        transcript := [], sponge := defaultSponge, squeezeCursor := 0,
        meter := 16, padTape := T₀, blindCommit := defaultBlindCommit, blindNonce := 0 }
    e.isPadSafe (Ty.stdFixedWidthLe 1) = true ∧
    e.isIfcSafe = false ∧
    e.padNonceBound = 3 ∧
    e.padLog φ ψ .nil .nil st₀ 0 = ([0x1111], [0x9999]) ∧
    e.padLog φ ψ .nil .nil st₀ 1 = ([0x1111], [0x9999]) ∧
    BoundedLog 1 (fun cur => evalSem φ .nil cur e) (fun cur => e.padLog φ ψ .nil .nil cur) ∧
    PadBoxEq 3 1 T₀ (e.padMap φ ψ .nil .nil st₀ T₀) ∧
    PadBoxEq 3 1 T₀ (e.padUnmap φ ψ .nil .nil st₀ T₀) ∧
    eraseTapeOut (evalSem ψ .nil (retape (e.padMap φ ψ .nil .nil st₀ T₀) st₀) e) =
      eraseTapeOut (evalSem φ .nil st₀ e) ∧
    (padBox T₀ 3 1).Nodup ∧
    T₀ ∈ padBox T₀ 3 1 ∧
    ∀ Q : StepOutcome (Ty.denote (.unit : Ty stdAlgSig)) × StepObs → Bool,
      ((padBox T₀ 3 1).filter fun T =>
        Q (eraseTapeOut (evalSem ψ .nil (retape T st₀) e))).length =
      ((padBox T₀ 3 1).filter fun T =>
        Q (eraseTapeOut (evalSem φ .nil (retape T st₀) e))).length := by
  intro e φ ψ T₀ st₀
  have hSafe : e.isPadSafe (Ty.stdFixedWidthLe 1) = true := rfl
  have hp : PhiPubEq φ ψ := trivial
  have hd : DeltaPubEq (Sig := stdAlgSig) (Δ := []) .nil .nil := trivial
  have hProv : ∀ n, n < 3 → ∃ pads, T₀ n = some pads := fun _ _ => ⟨_, rfl⟩
  have hBij := evalSem_pad_bijection (Ty.stdFixedWidthLe_length 1) e hSafe φ ψ hp .nil .nil hd
    st₀ rfl
  have hBox := e.padMap_boxEq (Ty.stdFixedWidthLe_le 1) hSafe φ ψ hp .nil .nil hd st₀ rfl T₀
  refine ⟨hSafe, rfl, rfl, by decide, by decide,
    e.padLog_bounded (Ty.stdFixedWidthLe_le 1) hSafe φ ψ hp .nil .nil hd,
    hBox.1, hBox.2, ?_, nodup_padBox hProv, mem_padBox_of_padBoxEq (PadBoxEq.refl 3 1 T₀),
    fun Q => evalSem_pad_uniform (Ty.stdFixedWidthLe_length 1) (Ty.stdFixedWidthLe_le 1) e hSafe
      φ ψ hp .nil .nil hd st₀ rfl T₀ 3 (Nat.le_refl 3) hProv Q⟩
  have hEq := hBij.2.2 T₀
  have hRet : retape T₀ st₀ = st₀ := rfl
  rw [hRet] at hEq
  rw [hEq, eraseTapeOut_retapeOut]

end Aurora.Core.Syntax

end
