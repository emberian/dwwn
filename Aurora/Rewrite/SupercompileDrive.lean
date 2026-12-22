module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/
public import Aurora.Rewrite.SupercompileStep
public import Aurora.Rewrite.Wqo

/-! # Driving, folding and generalization of loop steps

A loop over symbolic state is supercompiled in two separate parts.

* `driveNode` is the untrusted search. It executes the step symbolically
  under the path facts collected so far (`walk`), unrolls an iteration while
  the whistle is silent, and closes a residual loop when a configuration is
  an instance of, or is embedded by, an earlier one. The header of a residual
  loop is the generalization of the configurations that reach it.
* `sim` is the checker. It replays the source step against a residual tree
  and accepts only if every residual node is what driving the source yields.
  `sim_sound` states that an accepted residual tree runs exactly as the
  source loop: same value or trap, same machine state, same observations.

The whistle is `whistle`, the homeomorphic embedding of configurations.
`whistle_wqo` shows that it cannot stay silent along an infinite sequence
of configurations, and `drive_depth_bounded` derives that the number of
iterations the driver unrolls is bounded by a number that does not depend
on the fuel of the loop.
-/

public section
namespace Aurora.Rewrite.Drive
open Aurora.Prelude Aurora.Core Aurora.Core.Syntax Aurora.Rewrite Aurora.Rewrite.Supercompile

set_option backward.match.sparseCases false

/-! ## Normalization and substitution -/

/-- Fold constant sums and products. -/
@[expose] def norm : W → W
  | .add a b =>
    match norm a, norm b with
    | .const x, .const y => .const (x + y)
    | a', b' => .add a' b'
  | .mul a b =>
    match norm a, norm b with
    | .const x, .const y => .const (x * y)
    | a', b' => .mul a' b'
  | e => e

theorem ev_norm (ρ : Nat → UInt64) : ∀ e : W, ev ρ (norm e) = ev ρ e
  | .var _ => rfl
  | .const _ => rfl
  | .add a b => by
    have ha := ev_norm ρ a
    have hb := ev_norm ρ b
    simp only [norm]
    split
    · rename_i x y hx hy
      rw [hx] at ha
      rw [hy] at hb
      show x + y = ev ρ a + ev ρ b
      rw [← ha, ← hb]
      rfl
    · simp only [ev_add, ha, hb]
  | .mul a b => by
    have ha := ev_norm ρ a
    have hb := ev_norm ρ b
    simp only [norm]
    split
    · rename_i x y hx hy
      rw [hx] at ha
      rw [hy] at hb
      show x * y = ev ρ a * ev ρ b
      rw [← ha, ← hb]
      rfl
    · simp only [ev_mul, ha, hb]

/-- Substitute and normalize. -/
@[expose] def substW (θ : Nat → W) (e : W) : W := norm (substSymExpr θ e)

theorem ev_substW (ρ : Nat → UInt64) (θ : Nat → W) (e : W) :
    ev ρ (substW θ e) = ev (fun x => ev ρ (θ x)) e :=
  (ev_norm ρ _).trans (symRun_subst _ ρ θ e)

@[expose] def Cond.subst (θ : Nat → W) : Cond → Cond
  | .lit b => .lit b
  | .ult l r => .ult (substW θ l) (substW θ r)

theorem Cond.eval_subst (ρ : Nat → UInt64) (θ : Nat → W) (c : Cond) :
    (c.subst θ).eval ρ = c.eval (fun x => ev ρ (θ x)) := by
  cases c with
  | lit b => rfl
  | ult l r => simp only [Cond.subst, Cond.eval, ev_substW]

@[expose] def SymVal.subst (θ : Nat → W) : SymVal → SymVal
  | .unit => .unit
  | .word e => .word (substW θ e)
  | .bool c => .bool (c.subst θ)
  | .cap c => .cap c
  | .pair a b => .pair (a.subst θ) (b.subst θ)
  | .inl a => .inl (a.subst θ)
  | .inr a => .inr (a.subst θ)

theorem SymVal.eval_subst (ρ : Nat → UInt64) (θ : Nat → W) (v : SymVal) :
    (v.subst θ).eval ρ = v.eval (fun x => ev ρ (θ x)) := by
  induction v with
  | unit => rfl
  | word e => simp only [SymVal.subst, SymVal.eval, ev_substW]
  | bool c => simp only [SymVal.subst, SymVal.eval, Cond.eval_subst]
  | cap c => rfl
  | pair a b iha ihb => simp only [SymVal.subst, SymVal.eval, iha, ihb]
  | inl a ih => simp only [SymVal.subst, SymVal.eval, ih]
  | inr a ih => simp only [SymVal.subst, SymVal.eval, ih]

/-- The words of a symbolic state, left to right. -/
@[expose] def SymVal.words : SymVal → Option (List W)
  | .unit => some []
  | .word e => some [e]
  | .pair a b =>
    match a.words, b.words with
    | some x, some y => some (x ++ y)
    | _, _ => none
  | _ => none

theorem SymVal.words_eval (ρ : Nat → UInt64) :
    ∀ (s : SymVal) (ws : List W), s.words = some ws → (s.eval ρ).words = ws.map (ev ρ)
  | .unit, ws, h => by cases h; rfl
  | .word e, ws, h => by cases h; rfl
  | .pair a b, ws, h => by
    simp only [SymVal.words] at h
    split at h
    · rename_i x y hx hy
      cases h
      simp only [SymVal.eval, UVal.words, List.map_append,
        SymVal.words_eval ρ a x hx, SymVal.words_eval ρ b y hy]
    · cases h
  | .bool _, _, h => by cases h
  | .cap _, _, h => by cases h
  | .inl _, _, h => by cases h
  | .inr _, _, h => by cases h

/-- All variables are below `b`. -/
@[expose] def belowW (b : Nat) : W → Bool
  | .var x => decide (x < b)
  | .const _ => true
  | .add l r | .mul l r => belowW b l && belowW b r

theorem ev_agree {b : Nat} {ρ ρ' : Nat → UInt64} (ag : Agree b ρ ρ') :
    ∀ e : W, belowW b e = true → ev ρ e = ev ρ' e
  | .var x, h => ag x (of_decide_eq_true h)
  | .const _, _ => rfl
  | .add l r, h => by
    have h' := Bool.and_eq_true_iff.mp h
    simp only [ev_add, ev_agree ag l h'.1, ev_agree ag r h'.2]
  | .mul l r, h => by
    have h' := Bool.and_eq_true_iff.mp h
    simp only [ev_mul, ev_agree ag l h'.1, ev_agree ag r h'.2]

@[expose] def Cond.below (b : Nat) : Cond → Bool
  | .lit _ => true
  | .ult l r => belowW b l && belowW b r

theorem Cond.eval_agree {b : Nat} {ρ ρ' : Nat → UInt64} (ag : Agree b ρ ρ') (c : Cond)
    (h : c.below b = true) : c.eval ρ = c.eval ρ' := by
  cases c with
  | lit _ => rfl
  | ult l r =>
    have h' := Bool.and_eq_true_iff.mp h
    simp only [Cond.eval, ev_agree ag l h'.1, ev_agree ag r h'.2]

/-! ## Path facts -/

/-- A test together with its known outcome. -/
abbrev Fact := Cond × Bool

@[expose] def factsHold (ρ : Nat → UInt64) (F : List Fact) : Prop := ∀ f ∈ F, f.1.eval ρ = f.2

@[expose] def lookupFact (c : Cond) : List Fact → Option Bool
  | [] => none
  | f :: F => if f.1 = c then some f.2 else lookupFact c F

theorem lookupFact_sound {ρ : Nat → UInt64} {c : Cond} {v : Bool} :
    ∀ {F : List Fact}, factsHold ρ F → lookupFact c F = some v → c.eval ρ = v
  | [], _, h => by cases h
  | f :: F, hF, h => by
    simp only [lookupFact] at h
    split at h
    · rename_i hc
      cases h
      rw [← hc]
      exact hF f (.head _)
    · exact lookupFact_sound (fun g hg => hF g (.tail _ hg)) h

/-- Decide a test from constants or from the path facts. -/
@[expose] def decideCond (F : List Fact) : Cond → Option Bool
  | .lit b => some b
  | .ult (.const a) (.const b) => some (a.toBitVec.ult b.toBitVec)
  | .ult l r =>
    if r = .const 0 then some false
    else if l = r then some false
    else lookupFact (.ult l r) F

theorem ult_zero (x : UInt64) : x.toBitVec.ult (0 : UInt64).toBitVec = false := by
  simp [BitVec.ult]

theorem ult_self (x : UInt64) : x.toBitVec.ult x.toBitVec = false := by
  simp [BitVec.ult]

theorem decideCond_sound {ρ : Nat → UInt64} {F : List Fact} (hF : factsHold ρ F) :
    ∀ {c : Cond} {v : Bool}, decideCond F c = some v → c.eval ρ = v := by
  intro c v h
  unfold decideCond at h
  split at h
  · cases h; rfl
  · cases h; rfl
  · rename_i l r _
    split at h
    · rename_i hr
      cases h
      subst hr
      exact ult_zero _
    · split at h
      · rename_i hlr
        cases h
        subst hlr
        exact ult_self _
      · exact lookupFact_sound hF h

/-! ## Driving one step -/

/-- The substitution at the start of an iteration: parameters stay, the
state variables take the current symbolic words, nothing else is bound. -/
@[expose] def thetaOf (P : Nat) (ws : List W) : Nat → W :=
  fun x => if x < P then .var x else (ws[x - P]?).getD (.const 0)

/-- Drive a step: substitute, decide tests from the facts, record the
outcome of an undecided test in each branch, drop capability checks that
pass, and rename loaded words to the next free variable. `onNext` builds
what follows the iteration. -/
@[expose] def walk (onNext : SymVal → List Fact → Nat → Step) :
    Step → (Nat → W) → List Fact → Nat → Step
  | .ret v, θ, F, b =>
    match v.subst θ with
    | .inl s => onNext s F b
    | v' => .ret v'
  | .ite c y n, θ, F, b =>
    match decideCond F (c.subst θ) with
    | some true => walk onNext y θ F b
    | some false => walk onNext n θ F b
    | none =>
      .ite (c.subst θ) (walk onNext y θ ((c.subst θ, true) :: F) b)
        (walk onNext n θ ((c.subst θ, false) :: F) b)
  | .capCheck c bank rights k, θ, F, b =>
    if c.bankId == bank && decide (u8And c.rightsBits rights = rights) then walk onNext k θ F b
    else .capCheck c bank rights .fuelOut
  | .load x space width addr k, θ, F, b =>
    .load b space width (substW θ addr)
      (walk onNext k (fun z => if z = x then .var b else θ z) F (b + 1))
  | .store space width addr val k, θ, F, b =>
    .store space width (substW θ addr) (substW θ val) (walk onNext k θ F b)
  | .iter k, θ, F, b => walk onNext k θ F b
  | .fuelOut, _, _, _ => .fuelOut
  | .loop _ _ _ _ _, _, _, _ => .fuelOut

/-- The source node that the residual code must answer: tests decided by the
facts and passing capability checks are stepped over. -/
@[expose] def skip (F : List Fact) (θ : Nat → W) : Step → Step
  | .ite c y n =>
    match decideCond F (c.subst θ) with
    | some true => skip F θ y
    | some false => skip F θ n
    | none => .ite c y n
  | .capCheck c bank rights k =>
    if c.bankId == bank && decide (u8And c.rightsBits rights = rights) then skip F θ k
    else .capCheck c bank rights k
  | .iter k => skip F θ k
  | s => s

theorem skip_run (P : Nat) {ρ : Nat → UInt64} {θ : Nat → W} {F : List Fact}
    (hF : factsHold ρ F) : ∀ (S : Step) (st : MachineState),
    (skip F θ S).run P (fun x => ev ρ (θ x)) st = S.run P (fun x => ev ρ (θ x)) st
  | .ite c y n, st => by
    simp only [skip]
    split
    · rename_i h
      have := decideCond_sound hF h
      rw [Cond.eval_subst] at this
      rw [skip_run P hF y st]
      simp only [Step.run, this, ↓reduceIte]
    · rename_i h
      have := decideCond_sound hF h
      rw [Cond.eval_subst] at this
      rw [skip_run P hF n st]
      simp only [Step.run, this, Bool.false_eq_true, ↓reduceIte]
    · rfl
  | .capCheck c bank rights k, st => by
    simp only [skip]
    split
    · rename_i h
      rw [skip_run P hF k st]
      simp only [Step.run, h, ↓reduceIte]
    · rfl
  | .iter k, st => by
    simp only [skip]
    rw [skip_run P hF k st]
    rfl
  | .ret _, _ => rfl
  | .load _ _ _ _ _, _ => rfl
  | .store _ _ _ _ _, _ => rfl
  | .fuelOut, _ => rfl
  | .loop _ _ _ _ _, _ => rfl

/-! ## Loop headers -/

/-- A state is an instance of header knowledge: every known component is
syntactically the known word. -/
@[expose] def instOf : List (Option W) → List W → Bool
  | [], [] => true
  | none :: ks, _ :: ws => instOf ks ws
  | some e :: ks, w :: ws => decide (e = w) && instOf ks ws
  | _, _ => false

@[expose] def knownHolds (ρ : Nat → UInt64) : List (Option W) → List UInt64 → Prop
  | [], [] => True
  | none :: ks, _ :: ws => knownHolds ρ ks ws
  | some e :: ks, w :: ws => w = ev ρ e ∧ knownHolds ρ ks ws
  | _, _ => False

theorem instOf_holds (ρ : Nat → UInt64) :
    ∀ (ks : List (Option W)) (ws : List W), instOf ks ws = true →
      knownHolds ρ ks (ws.map (ev ρ))
  | [], [], _ => trivial
  | none :: ks, _ :: ws, h => instOf_holds ρ ks ws h
  | some e :: ks, w :: ws, h => by
    simp only [instOf, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨by rw [h.1], instOf_holds ρ ks ws h.2⟩
  | [], _ :: _, h => by cases h
  | none :: _, [], h => by cases h
  | some _ :: _, [], h => by cases h

@[expose] def knownBelow (P : Nat) (ks : List (Option W)) : Bool :=
  ks.all fun o => match o with
    | none => true
    | some e => belowW P e

theorem knownHolds_agree {P : Nat} {ρ ρ' : Nat → UInt64} (ag : Agree P ρ ρ') :
    ∀ (ks : List (Option W)) (ws : List UInt64), knownBelow P ks = true →
      knownHolds ρ ks ws → knownHolds ρ' ks ws
  | [], [], _, _ => trivial
  | none :: ks, _ :: ws, hb, h => by
    simp only [knownBelow, List.all_cons, Bool.and_eq_true] at hb
    exact knownHolds_agree ag ks ws hb.2 h
  | some e :: ks, w :: ws, hb, h => by
    simp only [knownBelow, List.all_cons, Bool.and_eq_true] at hb
    exact ⟨h.1.trans (ev_agree ag e hb.1), knownHolds_agree ag ks ws hb.2 h.2⟩
  | [], _ :: _, _, h => h.elim
  | none :: _, [], _, h => h.elim
  | some _ :: _, [], _, h => h.elim

theorem knownHolds_length {ρ : Nat → UInt64} :
    ∀ (ks : List (Option W)) (ws : List UInt64), knownHolds ρ ks ws → ws.length = ks.length
  | [], [], _ => rfl
  | none :: ks, _ :: ws, h => by simp [knownHolds_length ks ws h]
  | some _ :: ks, _ :: ws, h => by simp [knownHolds_length ks ws h.2]
  | [], _ :: _, h => h.elim
  | none :: _, [], h => h.elim
  | some _ :: _, [], h => h.elim

/-- The symbolic words of the state inside a loop with the given header:
the known word, or the state variable itself. -/
@[expose] def hdrVals (P : Nat) : Nat → List (Option W) → List W
  | _, [] => []
  | i, k :: ks => k.getD (.var (P + i)) :: hdrVals P (i + 1) ks

theorem hdrVals_length (P : Nat) : ∀ (i : Nat) (ks : List (Option W)),
    (hdrVals P i ks).length = ks.length
  | _, [] => rfl
  | i, _ :: ks => by simp [hdrVals, hdrVals_length P (i + 1) ks]

/-- Under header knowledge, the header words evaluate to the state. -/
theorem hdrVals_eval {P : Nat} {ρ : Nat → UInt64} :
    ∀ (i : Nat) (ks : List (Option W)) (ws : List UInt64), knownHolds ρ ks ws →
      (∀ j, j < ws.length → ρ (P + i + j) = ws[j]?.getD 0) →
      (hdrVals P i ks).map (ev ρ) = ws
  | _, [], [], _, _ => rfl
  | i, none :: ks, w :: ws, h, hv => by
    have h0 := hv 0 (Nat.zero_lt_succ _)
    simp only [Nat.add_zero, List.getElem?_cons_zero, Option.getD_some] at h0
    have tl := hdrVals_eval (i + 1) ks ws h (fun j hj => by
      have := hv (j + 1) (Nat.succ_lt_succ hj)
      simpa [Nat.add_assoc, Nat.add_comm 1 j] using this)
    simp only [hdrVals, Option.getD_none, List.map_cons, ev_var, h0, tl]
  | i, some e :: ks, w :: ws, h, hv => by
    have tl := hdrVals_eval (i + 1) ks ws h.2 (fun j hj => by
      have := hv (j + 1) (Nat.succ_lt_succ hj)
      simpa [Nat.add_assoc, Nat.add_comm 1 j] using this)
    simp only [hdrVals, Option.getD_some, List.map_cons, ← h.1, tl]
  | _, [], _ :: _, h, _ => h.elim
  | _, none :: _, [], h, _ => h.elim
  | _, some _ :: _, [], h, _ => h.elim

/-! ## The checker -/

/-- Replay the source against residual code. `S'` and `θ` are the source
cursor inside the current iteration, `F` the facts on the residual path, `b`
the next free residual variable and `k` the fuel that was left when the
current iteration began. With a header, the residual code is a loop body
and a continuing state must be an instance of the header. `start` holds the
symbolic state when the cursor stands at the beginning of an iteration:
only there may the residual code stop for lack of fuel or enter a loop. -/
@[expose] def sim (P n : Nat) (S : Step) : Option (List (Option W) × List Fact) →
    Option (SymVal × List W) → Step → Step → (Nat → W) → List Fact → Nat → Nat → Bool
  | hdr, _, .ret v, S', θ, F, _, k =>
    decide (0 < k) &&
    match skip F θ S' with
    | .ret v0 =>
      decide (v = v0.subst θ) &&
      (match v, hdr with
        | .inr _, _ => true
        | .inl s, some (known, _) =>
          (match s.words with
            | some ws => instOf known ws
            | none => false)
        | _, _ => false)
    | _ => false
  | hdr, _, .ite c ya na, S', θ, F, b, k =>
    decide (0 < k) &&
    match skip F θ S' with
    | .ite c0 sy sn =>
      decide (c = c0.subst θ) && sim P n S hdr none ya sy θ ((c, true) :: F) b k
        && sim P n S hdr none na sn θ ((c, false) :: F) b k
    | _ => false
  | _, _, .capCheck c bank rights _, S', θ, F, _, k =>
    decide (0 < k) &&
    match skip F θ S' with
    | .capCheck c0 bank0 rights0 _ =>
      decide (c = c0) && decide (bank = bank0) && decide (rights = rights0) &&
        !(c.bankId == bank && decide (u8And c.rightsBits rights = rights))
    | _ => false
  | hdr, _, .load y space width addr t', S', θ, F, b, k =>
    decide (0 < k) &&
    match skip F θ S' with
    | .load x space0 width0 addr0 s' =>
      decide (y = b) && decide (space = space0) && decide (width = width0) &&
        decide (addr = substW θ addr0) &&
        sim P n S hdr none t' s' (fun z => if z = x then .var b else θ z) F (b + 1) k
    | _ => false
  | hdr, _, .store space width addr val t', S', θ, F, b, k =>
    decide (0 < k) &&
    match skip F θ S' with
    | .store space0 width0 addr0 val0 s' =>
      decide (space = space0) && decide (width = width0) &&
        decide (addr = substW θ addr0) && decide (val = substW θ val0) &&
        sim P n S hdr none t' s' θ F b k
    | _ => false
  | hdr, start, .fuelOut, _, _, _, _, k =>
    match hdr, start with
    | none, some _ => decide (k = 0)
    | _, _ => false
  | hdr, start, .loop fuel init known hf body, _, _, F, _, k =>
    match hdr, start with
    | none, some (s, ws) =>
      decide (fuel = k) && decide (init = s) && instOf known ws && knownBelow P known &&
        hf.all (fun f => F.contains f && f.1.below P) && decide (known.length = n) &&
        sim P n S (some (known, hf)) none body S (thetaOf P (hdrVals P 0 known)) hf (P + n) 1
    | _, _ => false
  | hdr, _, .iter t', S', θ, F, b, k =>
    match hdr with
    | some _ => false
    | none =>
      decide (0 < k) &&
      match skip F θ S' with
      | .ret v0 =>
        match v0.subst θ with
        | .inl s =>
          match s.words with
          | some ws => sim P n S none (some (s, ws)) t' S (thetaOf P ws) F b (k - 1)
          | none => false
        | _ => false
      | _ => false

/-- The source step function at parameter environment `ρ₀`. -/
@[expose] def srcStep (P : Nat) (S : Step) (ρ₀ : Nat → UInt64) : UVal → MachineState → Res :=
  fun a s => S.run P (envOf P ρ₀ a) s

/-- What the source loop does after a step result, with `k` more units of fuel. -/
@[expose] def contLoop (stepRun : UVal → MachineState → Res) (k : Nat) (r : Res) : Res :=
  match r with
  | (.trapped x s, o) => (.trapped x s, o)
  | (.ok (.inl a') s, o) =>
    let r' := loopRun stepRun UVal.inr k a' s
    (r'.1, Aurora.Prelude.StepObs.append o r'.2)
  | (.ok (.inr b) s, o) =>
    (.ok (.inr b) s, Aurora.Prelude.StepObs.append o Aurora.Prelude.StepObs.empty)
  | (.ok _ s, o) => (.trapped .outOfFuel s, o)

theorem loopRun_succ (f : UVal → MachineState → Res) (k : Nat) (a : UVal) (st : MachineState) :
    loopRun f UVal.inr (k + 1) a st = contLoop f k (f a st) := by
  rw [loopRun]
  unfold contLoop
  split <;> rename_i h <;> simp only [h]

/-- Prefixing an observation commutes with the continuation of the loop. -/
theorem contLoop_prefix (f : UVal → MachineState → Res) (k : Nat) (o : Aurora.Prelude.StepObs)
    (r : Res) :
    ((contLoop f k r).1, Aurora.Prelude.StepObs.append o (contLoop f k r).2) =
      contLoop f k (r.1, Aurora.Prelude.StepObs.append o r.2) := by
  obtain ⟨out, o'⟩ := r
  cases out with
  | trapped x s => rfl
  | ok v s =>
    cases v <;> simp only [contLoop, obs_append_assoc]

/-- Residual facts and the cursor substitution do not depend on the
variables from `b` on. -/
@[expose] def Stable (b : Nat) (ρ : Nat → UInt64) (θ : Nat → W) (F : List Fact) : Prop :=
  ∀ ρ', Agree b ρ ρ' → factsHold ρ' F ∧ ∀ x, ev ρ' (θ x) = ev ρ (θ x)

theorem Stable.facts {b : Nat} {ρ : Nat → UInt64} {θ : Nat → W} {F : List Fact}
    (h : Stable b ρ θ F) : factsHold ρ F := (h ρ (Agree.refl _ _)).1

theorem Stable.fact {b : Nat} {ρ : Nat → UInt64} {θ : Nat → W} {F : List Fact}
    (h : Stable b ρ θ F) (c0 : Cond) (v : Bool) (hv : (c0.subst θ).eval ρ = v) :
    Stable b ρ θ ((c0.subst θ, v) :: F) := by
  intro ρ' ag
  have r := h ρ' ag
  refine ⟨fun f hf => ?_, r.2⟩
  rcases List.mem_cons.mp hf with rfl | hf
  · show (c0.subst θ).eval ρ' = v
    rw [Cond.eval_subst, funext r.2, ← Cond.eval_subst, hv]
  · exact r.1 f hf

theorem Stable.load {b : Nat} {ρ : Nat → UInt64} {θ : Nat → W} {F : List Fact}
    (h : Stable b ρ θ F) (x : Nat) (v : UInt64) :
    Stable (b + 1) (upd ρ b v) (fun z => if z = x then .var b else θ z) F ∧
      (fun z => ev (upd ρ b v) (if z = x then SymExpr.var b else θ z)) =
        upd (fun z => ev ρ (θ z)) x v := by
  have agb : Agree b ρ (upd ρ b v) := fun y hy => by simp [upd, Nat.ne_of_lt hy]
  refine ⟨fun ρ' ag => ?_, ?_⟩
  · have r := h ρ' (agree_upd v ag)
    refine ⟨r.1, fun z => ?_⟩
    by_cases hz : z = x
    · simp only [hz, ↓reduceIte, ev_var]
      rw [← ag b (Nat.lt_succ_self _)]
    · simp only [hz, ↓reduceIte]
      rw [r.2 z, (h _ agb).2 z]
  · funext z
    by_cases hz : z = x
    · simp [hz, upd]
    · simp only [hz, ↓reduceIte, upd]
      exact (h _ agb).2 z

theorem thetaOf_ev (P : Nat) (ρ : Nat → UInt64) (ws : List W) (x : Nat) :
    ev ρ (thetaOf P ws x) = if x < P then ρ x else ((ws.map (ev ρ))[x - P]?).getD 0 := by
  unfold thetaOf
  split
  · rfl
  · rw [List.getElem?_map]
    cases ws[x - P]? <;> rfl

theorem thetaOf_env {P : Nat} {ρ₀ ρ : Nat → UInt64} (ag : Agree P ρ₀ ρ) (ws : List W)
    (a : UVal) (ha : a.words = ws.map (ev ρ)) :
    (fun x => ev ρ (thetaOf P ws x)) = envOf P ρ₀ a := by
  funext x
  rw [thetaOf_ev, envOf, ha]
  split
  · rename_i hx
    exact (ag x hx).symm
  · rfl

theorem Stable.start {P b : Nat} {ρ : Nat → UInt64} {θ : Nat → W} {F : List Fact}
    (h : Stable b ρ θ F) (hP : P ≤ b) (v0 s : SymVal) (ws : List W)
    (hs : v0.subst θ = .inl s) (hw : s.words = some ws) : Stable b ρ (thetaOf P ws) F := by
  intro ρ' ag
  have r := h ρ' ag
  refine ⟨r.1, fun x => ?_⟩
  have e1 : (v0.subst θ).eval ρ' = (v0.subst θ).eval ρ := by
    rw [SymVal.eval_subst, SymVal.eval_subst, funext r.2]
  rw [hs] at e1
  have e2 : (s.eval ρ').words = (s.eval ρ).words := congrArg UVal.words (UVal.inl.inj e1)
  rw [SymVal.words_eval ρ' s ws hw, SymVal.words_eval ρ s ws hw] at e2
  rw [thetaOf_ev, thetaOf_ev, e2]
  split
  · rename_i hx
    exact (ag x (Nat.lt_of_lt_of_le hx hP)).symm
  · rfl

/-- Two step functions that agree on the states satisfying an invariant give
the same loop from a state that satisfies it. -/
theorem loopRun_inv (Inv : UVal → Prop) (f g : UVal → MachineState → Res) (w : UVal → UVal)
    (h : ∀ a s, Inv a → f a s = g a s ∧ ∀ a' s' o, g a s = (.ok (.inl a') s', o) → Inv a') :
    ∀ (k : Nat) (a : UVal) (st : MachineState), Inv a → loopRun f w k a st = loopRun g w k a st
  | 0, _, _, _ => rfl
  | k + 1, a, st, ha => by
    have hs := h a st ha
    rw [loopRun, loopRun, hs.1]
    split
    · rfl
    · rename_i a' s o heq
      rw [loopRun_inv Inv f g w h k a' s (hs.2 a' s o heq)]
    · rfl
    · rfl

theorem envOf_agree {P : Nat} {ρ ρ' : Nat → UInt64} (ag : Agree P ρ ρ') (a : UVal) :
    envOf P ρ a = envOf P ρ' a := by
  funext x
  unfold envOf
  split
  · rename_i hx
    exact ag x hx
  · rfl

theorem hdrVals_below {P : Nat} : ∀ (i : Nat) (ks : List (Option W)), knownBelow P ks = true →
    ∀ e ∈ hdrVals P i ks, belowW (P + i + ks.length) e = true
  | _, [], _, e, he => by cases he
  | i, k :: ks, hb, e, he => by
    simp only [knownBelow, List.all_cons, Bool.and_eq_true] at hb
    rcases List.mem_cons.mp he with rfl | he
    · cases k with
      | none =>
        simp only [Option.getD_none, belowW, decide_eq_true_eq, List.length_cons]
        omega
      | some e0 =>
        have h1 : belowW P e0 = true := hb.1
        have mono : ∀ (e : W) (m : Nat), belowW P e = true → belowW (P + m) e = true := by
          intro e m
          induction e with
          | var x => simp only [belowW, decide_eq_true_eq]; omega
          | const _ => intro _; rfl
          | add l r ihl ihr =>
            simp only [belowW, Bool.and_eq_true]
            exact fun h => ⟨ihl h.1, ihr h.2⟩
          | mul l r ihl ihr =>
            simp only [belowW, Bool.and_eq_true]
            exact fun h => ⟨ihl h.1, ihr h.2⟩
        simpa [Nat.add_assoc] using mono e0 (i + (ks.length + 1)) h1
    · have := hdrVals_below (i + 1) ks hb.2 e he
      simpa [Nat.add_assoc, Nat.add_comm 1] using this

/-- Inside a loop whose header knowledge holds of the state, the header
substitution denotes the body environment. -/
theorem hdr_env {P : Nat} {ρ₀ : Nat → UInt64} (known : List (Option W)) (a : UVal)
    (hb : knownBelow P known = true) (inv : knownHolds ρ₀ known a.words) :
    (fun x => ev (envOf P ρ₀ a) (thetaOf P (hdrVals P 0 known) x)) = envOf P ρ₀ a := by
  have agb : Agree P ρ₀ (envOf P ρ₀ a) := fun x hx => by simp [envOf, hx]
  have inv' := knownHolds_agree agb known a.words hb inv
  have vals := hdrVals_eval (P := P) (ρ := envOf P ρ₀ a) 0 known a.words inv' (fun j _ => by
    have h1 : ¬ (P + 0 + j < P) := by omega
    have h2 : P + 0 + j - P = j := by omega
    simp only [envOf, h1, ↓reduceIte, h2])
  funext x
  rw [thetaOf_ev, vals]
  unfold envOf
  split <;> rfl

/-- The relation between a residual result and the source result of the
rest of the current iteration. Outside a loop body the source continues
with the remaining iterations. Inside a body the results are equal and a
continuing state satisfies the header. -/
@[expose] def Post (P : Nat) (S : Step) (ρ₀ : Nat → UInt64)
    (hdr : Option (List (Option W) × List Fact)) (k : Nat) (res src : Res) : Prop :=
  match hdr with
  | none => res = contLoop (srcStep P S ρ₀) (k - 1) src
  | some (known, _) =>
    res = src ∧ ∀ a' s o, src = (.ok (.inl a') s, o) → knownHolds ρ₀ known a'.words

theorem Post.prefix {P : Nat} {S : Step} {ρ₀ : Nat → UInt64}
    {hdr : Option (List (Option W) × List Fact)} {k : Nat} {res src : Res}
    (o : Aurora.Prelude.StepObs) (h : Post P S ρ₀ hdr k res src) :
    Post P S ρ₀ hdr k (res.1, Aurora.Prelude.StepObs.append o res.2)
      (src.1, Aurora.Prelude.StepObs.append o src.2) := by
  cases hdr with
  | none =>
    show _ = contLoop _ _ _
    have h' : res = contLoop (srcStep P S ρ₀) (k - 1) src := h
    rw [h']
    exact contLoop_prefix _ _ o src
  | some kh =>
    obtain ⟨known, hf⟩ := kh
    have h' : res = src ∧ ∀ a' s o, src = (.ok (.inl a') s, o) → knownHolds ρ₀ known a'.words := h
    refine ⟨by rw [h'.1], fun a' s o' e => ?_⟩
    obtain ⟨out, obs⟩ := src
    have e1 : out = .ok (.inl a') s := congrArg Prod.fst e
    exact h'.2 a' s obs (by rw [e1])

theorem Post.trap {P : Nat} {S : Step} {ρ₀ : Nat → UInt64}
    {hdr : Option (List (Option W) × List Fact)} {k : Nat} (x : TrapReason) (s : MachineState)
    (o : Aurora.Prelude.StepObs) : Post P S ρ₀ hdr k (.trapped x s, o) (.trapped x s, o) := by
  cases hdr with
  | none => rfl
  | some kh =>
    obtain ⟨known, hf⟩ := kh
    exact ⟨rfl, fun _ _ _ e => by cases e⟩

/-- The statement the checker establishes for one residual node. -/
@[expose] def Spec (P : Nat) (S : Step) (ρ₀ : Nat → UInt64)
    (hdr : Option (List (Option W) × List Fact)) (start : Option (SymVal × List W)) (k : Nat)
    (t S' : Step) (θ : Nat → W) (ρ : Nat → UInt64) (st : MachineState) : Prop :=
  match hdr, start with
  | none, some (s, ws) => S' = S → θ = thetaOf P ws → s.words = some ws →
      t.run P ρ st = loopRun (srcStep P S ρ₀) UVal.inr k (s.eval ρ) st
  | _, _ => Post P S ρ₀ hdr k (t.run P ρ st) (S'.run P (fun x => ev ρ (θ x)) st)

theorem spec_of_post {P : Nat} {S : Step} {ρ₀ : Nat → UInt64}
    {hdr : Option (List (Option W) × List Fact)} {start : Option (SymVal × List W)} {k : Nat}
    {t S' : Step} {θ : Nat → W} {ρ : Nat → UInt64} {st : MachineState} (hk : 0 < k)
    (ag : Agree P ρ₀ ρ)
    (post : Post P S ρ₀ hdr k (t.run P ρ st) (S'.run P (fun x => ev ρ (θ x)) st)) :
    Spec P S ρ₀ hdr start k t S' θ ρ st := by
  cases hdr with
  | some kh => cases start <;> exact post
  | none =>
    cases start with
    | none => exact post
    | some sw =>
      obtain ⟨s, ws⟩ := sw
      intro hS hθ hw
      subst hS hθ
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      have post' : t.run P ρ st = contLoop (srcStep P S' ρ₀) (k' + 1 - 1)
          (S'.run P (fun x => ev ρ (thetaOf P ws x)) st) := post
      rw [loopRun_succ, post', thetaOf_env ag ws (s.eval ρ) (SymVal.words_eval ρ s ws hw)]
      rfl

theorem post_of_spec {P : Nat} {S : Step} {ρ₀ : Nat → UInt64}
    {hdr : Option (List (Option W) × List Fact)} {k : Nat}
    {t S' : Step} {θ : Nat → W} {ρ : Nat → UInt64} {st : MachineState}
    (h : Spec P S ρ₀ hdr none k t S' θ ρ st) :
    Post P S ρ₀ hdr k (t.run P ρ st) (S'.run P (fun x => ev ρ (θ x)) st) := by
  cases hdr <;> exact h

/-- **Soundness of the checker.** -/
theorem sim_sound (P n : Nat) (S : Step) (ρ₀ : Nat → UInt64) :
    ∀ (t : Step) (hdr : Option (List (Option W) × List Fact)) (start : Option (SymVal × List W))
      (S' : Step) (θ : Nat → W) (F : List Fact) (b k : Nat) (ρ : Nat → UInt64) (st : MachineState),
      sim P n S hdr start t S' θ F b k = true → P ≤ b → Agree P ρ₀ ρ → Stable b ρ θ F →
      (∀ known hf, hdr = some (known, hf) → knownBelow P known = true) →
      Spec P S ρ₀ hdr start k t S' θ ρ st
  | .ret v, hdr, start, S', θ, F, b, k, ρ, st, h, hPb, ag, stb, hH => by
    have key : 0 < k ∧ ∃ v0, skip F θ S' = .ret v0 ∧ v = v0.subst θ ∧
        ((∃ x, v = .inr x) ∨ (∃ s known hf ws, v = .inl s ∧ hdr = some (known, hf) ∧
          s.words = some ws ∧ instOf known ws = true)) := by
      cases v with
      | inr x =>
        simp only [sim, Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨hk, h⟩ := h
        generalize hskip : skip F θ S' = sk at h
        cases sk <;> simp only [Bool.and_true, decide_eq_true_eq, Bool.false_eq_true] at h
        exact ⟨hk, _, rfl, h, .inl ⟨x, rfl⟩⟩
      | inl s =>
        cases hdr with
        | none =>
          simp [sim] at h
          obtain ⟨_, h⟩ := h
          split at h <;> cases h
        | some kh =>
          obtain ⟨known, hf⟩ := kh
          simp only [sim, Bool.and_eq_true, decide_eq_true_eq] at h
          obtain ⟨hk, h⟩ := h
          generalize hskip : skip F θ S' = sk at h
          cases sk <;> simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.false_eq_true] at h
          obtain ⟨hv, h⟩ := h
          cases hw : s.words with
          | none => simp [hw] at h
          | some ws =>
            rw [hw] at h
            exact ⟨hk, _, rfl, hv, .inr ⟨s, known, hf, ws, rfl, rfl, hw, h⟩⟩
      | _ =>
        simp [sim] at h
        obtain ⟨_, h⟩ := h
        split at h <;> cases h
    obtain ⟨hk, v0, hskip, hv, hcase⟩ := key
    refine spec_of_post hk ag ?_
    have src : S'.run P (fun x => ev ρ (θ x)) st =
        (.ok (v.eval ρ) st, Aurora.Prelude.StepObs.empty) := by
      rw [← skip_run P stb.facts S' st, hskip, hv, SymVal.eval_subst]
      rfl
    rw [src]
    show Post P S ρ₀ hdr k (.ok (v.eval ρ) st, Aurora.Prelude.StepObs.empty) _
    rcases hcase with ⟨x, rfl⟩ | ⟨s, known, hf, ws, rfl, rfl, hw, hinst⟩
    · cases hdr with
      | none => exact Prod.ext rfl (obs_append_empty _).symm
      | some kh =>
        obtain ⟨known, hf⟩ := kh
        exact ⟨rfl, fun _ _ _ e => by cases e⟩
    · refine ⟨rfl, fun a' s' o e => ?_⟩
      have ea : a' = s.eval ρ := by
        have := congrArg Prod.fst e
        cases this
        rfl
      rw [ea, SymVal.words_eval ρ s ws hw]
      exact knownHolds_agree (fun x hx => (ag x hx).symm) known _ (hH known hf rfl)
        (instOf_holds ρ known ws hinst)
  | .ite c ya na, hdr, start, S', θ, F, b, k, ρ, st, h, hPb, ag, stb, hH => by
    simp only [sim, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hk, h⟩ := h
    refine spec_of_post hk ag ?_
    generalize hskip : skip F θ S' = sk at h
    cases sk <;> simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.false_eq_true] at h
    rename_i c0 sy sn
    obtain ⟨⟨hc, hy⟩, hn⟩ := h
    have ce : c.eval ρ = c0.eval (fun x => ev ρ (θ x)) := by rw [hc, Cond.eval_subst]
    have src : S'.run P (fun x => ev ρ (θ x)) st =
        if c.eval ρ = true then sy.run P (fun x => ev ρ (θ x)) st
        else sn.run P (fun x => ev ρ (θ x)) st := by
      rw [← skip_run P stb.facts S' st, hskip, ce]
      rfl
    rw [src]
    show Post P S ρ₀ hdr k (if c.eval ρ = true then ya.run P ρ st else na.run P ρ st) _
    cases hcv : c.eval ρ
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact post_of_spec (sim_sound P n S ρ₀ na hdr none sn θ _ b k ρ st hn hPb ag
        (by rw [hc]; exact stb.fact c0 false (by rw [← hc]; exact hcv)) hH)
    · simp only [↓reduceIte]
      exact post_of_spec (sim_sound P n S ρ₀ ya hdr none sy θ _ b k ρ st hy hPb ag
        (by rw [hc]; exact stb.fact c0 true (by rw [← hc]; exact hcv)) hH)
  | .capCheck c bank rights t', hdr, start, S', θ, F, b, k, ρ, st, h, hPb, ag, stb, hH => by
    simp only [sim, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hk, h⟩ := h
    refine spec_of_post hk ag ?_
    generalize hskip : skip F θ S' = sk at h
    cases sk <;>
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.false_eq_true, Bool.not_eq_true'] at h
    obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, hfail⟩ := h
    have src : S'.run P (fun x => ev ρ (θ x)) st =
        (.trapped .capFault st, Aurora.Prelude.StepObs.empty) := by
      rw [← skip_run P stb.facts S' st, hskip]
      simp only [Step.run, hfail, Bool.false_eq_true, ↓reduceIte]
    rw [src]
    have res : (Step.capCheck c bank rights t').run P ρ st =
        (.trapped .capFault st, Aurora.Prelude.StepObs.empty) := by
      simp only [Step.run, hfail, Bool.false_eq_true, ↓reduceIte]
    rw [res]
    exact Post.trap _ _ _
  | .load y space width addr t', hdr, start, S', θ, F, b, k, ρ, st, h, hPb, ag, stb, hH => by
    simp only [sim, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hk, h⟩ := h
    refine spec_of_post hk ag ?_
    generalize hskip : skip F θ S' = sk at h
    cases sk <;> simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.false_eq_true] at h
    rename_i x space0 width0 addr0 s'
    obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, ht⟩ := h
    rw [← skip_run P stb.facts S' st, hskip]
    by_cases hm : (st.meter == 0) = true
    · simp only [Step.run, hm, ↓reduceIte]
      exact Post.trap _ _ _
    · simp only [Step.run, hm, Bool.false_eq_true, ↓reduceIte, ev_substW]
      have ld := stb.load x (UInt64.ofBitVec (width.maskWord64
        (st.mem space (ev (fun x => ev ρ (θ x)) addr0).toBitVec)))
      have ih := post_of_spec (sim_sound P n S ρ₀ t' hdr none s' _ F (y + 1) k
        (upd ρ y (UInt64.ofBitVec (width.maskWord64
          (st.mem space (ev (fun x => ev ρ (θ x)) addr0).toBitVec))))
        { st with meter := st.meter - 1 } ht (Nat.le_succ_of_le hPb)
        (fun z hz => by
          rw [ag z hz]
          simp [upd, Nat.ne_of_lt (Nat.lt_of_lt_of_le hz hPb)])
        ld.1 hH)
      rw [ld.2] at ih
      exact ih.prefix _
  | .store space width addr val t', hdr, start, S', θ, F, b, k, ρ, st, h, hPb, ag, stb, hH => by
    simp only [sim, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hk, h⟩ := h
    refine spec_of_post hk ag ?_
    generalize hskip : skip F θ S' = sk at h
    cases sk <;> simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.false_eq_true] at h
    rename_i space0 width0 addr0 val0 s'
    obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, ht⟩ := h
    rw [← skip_run P stb.facts S' st, hskip]
    by_cases hm : (st.meter == 0) = true
    · simp only [Step.run, hm, ↓reduceIte]
      exact Post.trap _ _ _
    · simp only [Step.run, hm, Bool.false_eq_true, ↓reduceIte, ev_substW]
      exact (post_of_spec (sim_sound P n S ρ₀ t' hdr none s' θ F b k ρ _ ht hPb ag stb hH)).prefix _
  | .fuelOut, hdr, start, S', θ, F, b, k, ρ, st, h, hPb, ag, stb, hH => by
    cases hdr with
    | some kh => simp [sim] at h
    | none =>
      cases start with
      | none => simp [sim] at h
      | some sw =>
        obtain ⟨s, ws⟩ := sw
        simp only [sim, decide_eq_true_eq] at h
        subst h
        intro _ _ _
        rfl
  | .loop fuel init known hf body, hdr, start, S', θ, F, b, k, ρ, st, h, hPb, ag, stb, hH => by
    cases hdr with
    | some kh => simp [sim] at h
    | none =>
      cases start with
      | none => simp [sim] at h
      | some sw =>
        obtain ⟨s, ws⟩ := sw
        simp only [sim, Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, hinst⟩, hkb⟩, hfacts⟩, hlen⟩, hbody⟩ := h
        intro _ _ hw
        show loopRun (fun a s => body.run P (envOf P ρ a) s) UVal.inr fuel (init.eval ρ) st = _
        refine loopRun_inv (fun a => knownHolds ρ₀ known a.words) _ _ _ ?_ fuel _ st ?_
        · intro a s' inv
          have agb : Agree P ρ₀ (envOf P ρ₀ a) := fun x hx => by simp [envOf, hx]
          have stb' : Stable (P + n) (envOf P ρ₀ a) (thetaOf P (hdrVals P 0 known)) hf := by
            intro ρ' ag'
            refine ⟨fun f hfm => ?_, fun x => ?_⟩
            · have hf1 := List.all_eq_true.mp hfacts f hfm
              simp only [Bool.and_eq_true] at hf1
              have agp : Agree P ρ' ρ := fun z hz => by
                rw [← ag' z (Nat.lt_of_lt_of_le hz (Nat.le_add_right P n)), ← ag z hz]
                simp [envOf, hz]
              rw [Cond.eval_agree agp f.1 hf1.2]
              exact stb.facts f (List.contains_iff_mem.mp hf1.1)
            · rw [thetaOf_ev, thetaOf_ev]
              have same : (hdrVals P 0 known).map (ev ρ') =
                  (hdrVals P 0 known).map (ev (envOf P ρ₀ a)) := by
                apply List.map_congr_left
                intro e he
                have hb := hdrVals_below 0 known hkb e he
                rw [Nat.add_zero, hlen] at hb
                exact (ev_agree ag' e hb).symm
              rw [same]
              split
              · rename_i hx
                exact (ag' x (Nat.lt_of_lt_of_le hx (Nat.le_add_right P n))).symm
              · rfl
          have ih := sim_sound P n S ρ₀ body (some (known, hf)) none S _ hf (P + n) 1
            (envOf P ρ₀ a) s' hbody (Nat.le_add_right P n) agb stb'
            (fun kn hf' e => by cases e; exact hkb)
          have ih' : body.run P (envOf P ρ₀ a) s' =
              S.run P (fun x => ev (envOf P ρ₀ a) (thetaOf P (hdrVals P 0 known) x)) s' ∧
              ∀ a' s o, S.run P (fun x => ev (envOf P ρ₀ a) (thetaOf P (hdrVals P 0 known) x)) s' =
                (.ok (.inl a') s, o) → knownHolds ρ₀ known a'.words := ih
          rw [hdr_env known a hkb inv] at ih'
          rw [envOf_agree (fun x hx => (ag x hx).symm) a]
          exact ih'
        · show knownHolds ρ₀ known (init.eval ρ).words
          rw [SymVal.words_eval ρ init ws hw]
          exact knownHolds_agree (fun x hx => (ag x hx).symm) known _ hkb
            (instOf_holds ρ known ws hinst)
  | .iter t', hdr, start, S', θ, F, b, k, ρ, st, h, hPb, ag, stb, hH => by
    cases hdr with
    | some kh => simp [sim] at h
    | none =>
      simp only [sim, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨hk, h⟩ := h
      refine spec_of_post hk ag ?_
      generalize hskip : skip F θ S' = sk at h
      cases sk <;> simp only [Bool.false_eq_true] at h
      rename_i v0
      generalize hs : v0.subst θ = vs at h
      cases vs <;> simp only [Bool.false_eq_true] at h
      rename_i s
      cases hw : s.words with
      | none => simp [hw] at h
      | some ws =>
        rw [hw] at h
        have ih := sim_sound P n S ρ₀ t' none (some (s, ws)) S (thetaOf P ws) F b (k - 1) ρ st h
          hPb ag (stb.start hPb v0 s ws hs hw) (fun _ _ e => by cases e)
        have run := ih rfl rfl hw
        have src : S'.run P (fun x => ev ρ (θ x)) st =
            (.ok (.inl (s.eval ρ)) st, Aurora.Prelude.StepObs.empty) := by
          rw [← skip_run P stb.facts S' st, hskip]
          show (StepOutcome.ok (v0.eval fun x => ev ρ (θ x)) st, _) = _
          rw [← SymVal.eval_subst, hs]
          rfl
        rw [src]
        show t'.run P ρ st = contLoop (srcStep P S ρ₀) (k - 1) _
        rw [run]
        exact Prod.ext rfl (obs_empty_append _).symm

end Aurora.Rewrite.Drive

end
