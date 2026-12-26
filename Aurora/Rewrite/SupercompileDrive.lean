module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/
public import Aurora.Rewrite.SupercompileStep
public import Std.Data.TreeMap.Lemmas
public import Std.Data.HashMap.Basic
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

/- A simultaneous substitution can put the same symbolic word in several
positions. Fold over the shared subterms once. An address is only a hint.
Every hit carries a checked result for its retained input. -/
namespace Shared

private abbrev Answer {α : Type} (a : α) := {v : α // v = a}
private abbrev Cache {α : Type} (f : W → α) := Std.HashMap USize ((e : W) × Answer (f e))

private def same (x y : W) : Bool :=
  withPtrEq x y (fun _ => decide (x = y)) (fun h => decide_eq_true h)

private def visit {α R : Type} [Subsingleton R] (f : W → α)
    (add mul : α → α → α)
    (ha : ∀ x y, f (.add x y) = add (f x) (f y))
    (hm : ∀ x y, f (.mul x y) = mul (f x) (f y))
    (e : W) (cache : Cache f) (k : Cache f → Answer (f e) → R) : R :=
  withPtrAddr e (fun ptr =>
    let hit : Option (Answer (f e)) :=
      match cache[ptr]? with
      | some p =>
        if h : same p.1 e then
          some ⟨p.2.val, p.2.property.trans (congrArg f (of_decide_eq_true h))⟩
        else none
      | none => none
    match hit with
    | some v => k cache v
    | none =>
      let save := fun (c : Cache f) (v : Answer (f e)) => k (c.insert ptr ⟨e, v⟩) v
      match e, save with
      | .var i, put => put cache ⟨f (.var i), rfl⟩
      | .const c, put => put cache ⟨f (.const c), rfl⟩
      | .add x y, put =>
        visit f add mul ha hm x cache fun c u =>
          visit f add mul ha hm y c fun c' v =>
            put c' ⟨add u.val v.val, by rw [u.property, v.property, ha]⟩
      | .mul x y, put =>
        visit f add mul ha hm x cache fun c u =>
          visit f add mul ha hm y c fun c' v =>
            put c' ⟨mul u.val v.val, by rw [u.property, v.property, hm]⟩)
    (fun _ _ => Subsingleton.elim _ _)
termination_by structural e

private def fold {α : Type} (f : W → α) (add mul : α → α → α)
    (ha : ∀ x y, f (.add x y) = add (f x) (f y))
    (hm : ∀ x y, f (.mul x y) = mul (f x) (f y))
    (e : W) : Answer (f e) :=
  match e with
  | .var i => ⟨f (.var i), rfl⟩
  | .const c => ⟨f (.const c), rfl⟩
  | .add (.const x) (.const y) => ⟨f (.add (.const x) (.const y)), rfl⟩
  | .mul (.const x) (.const y) => ⟨f (.mul (.const x) (.const y)), rfl⟩
  | t =>
    letI : Subsingleton (Answer (f t)) :=
      ⟨fun a b => Subtype.ext (a.property.trans b.property.symm)⟩
    visit f add mul ha hm t ∅ fun _ v => v

private def plus : W → W → W
  | .const x, .const y => .const (x + y)
  | a, b => .add a b

private def times : W → W → W
  | .const x, .const y => .const (x * y)
  | a, b => .mul a b

private def normalized := fold norm plus times (fun _ _ => rfl) (fun _ _ => rfl)

end Shared

def normFast (e : W) : W := (Shared.normalized e).val

@[csimp] theorem norm_csimp : norm = normFast :=
  funext fun e => (Shared.normalized e).property.symm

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

private def SymVal.prependWords : SymVal → List W → Option (List W)
  | .unit, tail => some tail
  | .word e, tail => some (e :: tail)
  | .pair a b, tail => (b.prependWords tail).bind a.prependWords
  | _, _ => none

private theorem SymVal.prependWords_eq (s : SymVal) (tail : List W) :
    s.prependWords tail = s.words.map (· ++ tail) := by
  induction s generalizing tail with
  | pair a b ha hb =>
    cases hx : a.words <;> cases hy : b.words <;>
      simp only [prependWords, words, hb, hy, Option.map_some, Option.bind_some,
        Option.map_none, Option.bind_none, ha, hx, List.append_assoc]
  | _ => rfl

/-- The driver reads the state in one pass without copying product prefixes. -/
def SymVal.wordsFast (s : SymVal) : Option (List W) := s.prependWords []

@[csimp] theorem SymVal.words_csimp : SymVal.words = SymVal.wordsFast := by
  funext s
  rw [wordsFast, prependWords_eq]
  cases s.words <;> simp only [Option.map_none, Option.map_some, List.append_nil]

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

private def Shared.within (b : Nat) :=
  fold (belowW b) Bool.and Bool.and (fun _ _ => rfl) (fun _ _ => rfl)

def belowWFast (b : Nat) (e : W) : Bool := (Shared.within b e).val

@[csimp] theorem belowW_csimp : belowW = belowWFast :=
  funext fun b => funext fun e => (Shared.within b e).property.symm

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

private theorem ult_zero (x : UInt64) : x.toBitVec.ult (0 : UInt64).toBitVec = false := by
  simp [BitVec.ult]

private theorem ult_self (x : UInt64) : x.toBitVec.ult x.toBitVec = false := by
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

/-- Capture the array in the substitution passed to the whole step. -/
@[macro_inline, expose] def thetaOfFast (P : Nat) (ws : List W) : Nat → W :=
  wordFrame P SymExpr.var ws.toArray (.const 0)

@[csimp] theorem thetaOf_csimp : thetaOf = thetaOfFast := by
  funext P ws x
  simp only [thetaOf, thetaOfFast, wordFrame, List.getElem?_toArray]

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

private theorem stable_singleton_witness :
    Stable 1 (fun _ => 5) (fun _ => .var 0) [(.ult (.var 0) (.const 9), true)] := by
  intro ρ' ag
  have h0 : ρ' 0 = 5 := (ag 0 Nat.zero_lt_one).symm
  refine ⟨fun f hf => ?_, fun _ => ?_⟩
  · rcases List.mem_singleton.mp hf with rfl
    show (ρ' 0).toBitVec.ult (9 : UInt64).toBitVec = true
    rw [h0]
    decide
  · show ρ' 0 = 5
    exact h0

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

/-! ## Checking a whole residual tree -/

/-- The substitution of the scope in which a residual tree starts: the
parameters and the state variables. -/
@[expose] def rootTheta (P n : Nat) : Nat → W :=
  fun x => if x < P + n then .var x else .const 0

/-- The root state as the checker and the driver see it. -/
@[expose] def rootState (P n : Nat) (root : SymVal) : SymVal := root.subst (rootTheta P n)

/-- Check residual code for the whole loop, started in state `root` with `fuel`. -/
@[expose] def checkRoot (P n : Nat) (S : Step) (root : SymVal) (fuel : Nat) (t : Step) : Bool :=
  sim P n S none none (.iter t) (.ret (.inl root)) (rootTheta P n) [] (P + n) (fuel + 1)

/-- **Accepted residual code runs as the source loop.** The residual tree is
run in an environment that holds the parameters and the state words; the
source loop is run from the state that the root denotes there. -/
theorem checkRoot_sound (P n : Nat) (S : Step) (ρ₀ : Nat → UInt64) (root : SymVal) (fuel : Nat)
    (t : Step) (h : checkRoot P n S root fuel t = true) (ρ : Nat → UInt64) (st : MachineState)
    (ag : Agree P ρ₀ ρ) :
    t.run P ρ st =
      loopRun (srcStep P S ρ₀) UVal.inr fuel (root.eval (fun x => ev ρ (rootTheta P n x))) st := by
  have stb : Stable (P + n) ρ (rootTheta P n) [] := by
    intro ρ' ag'
    refine ⟨fun f hf => (by cases hf), fun x => ?_⟩
    unfold rootTheta
    split
    · rename_i hx
      exact (ag' x hx).symm
    · rfl
  have spec := sim_sound P n S ρ₀ (.iter t) none none (.ret (.inl root)) (rootTheta P n) []
    (P + n) (fuel + 1) ρ st h (Nat.le_add_right P n) ag stb (fun _ _ e => by cases e)
  have post : (Step.iter t).run P ρ st = contLoop (srcStep P S ρ₀) (fuel + 1 - 1)
      ((Step.ret (.inl root)).run P (fun x => ev ρ (rootTheta P n x)) st) := spec
  rw [show (Step.iter t).run P ρ st = t.run P ρ st from rfl] at post
  rw [post]
  exact Prod.ext rfl (obs_empty_append _)

/-! ## The whistle -/

/-- What the driver compares: for each state word its value if it depends
on the parameters only, the loop-invariant facts on the path, and whether
the next iteration tests something undecided. -/
structure Cfg where
  known : List (Option W)
  inv : List Fact
  global : Bool

/-- A word as a tree. Every constant keeps its own tag. -/
@[expose] def exactTree : W → TreeTerm
  | .var _ => .leaf 1
  | .const c => .leaf (c.toNat + 6)
  | .add a b => .bin 2 (exactTree a) (exactTree b)
  | .mul a b => .bin 3 (exactTree a) (exactTree b)

/-- A word as a tree in which all constants share one tag. -/
@[expose] def coarseTree : W → TreeTerm
  | .var _ => .leaf 1
  | .const _ => .leaf 5
  | .add a b => .bin 2 (coarseTree a) (coarseTree b)
  | .mul a b => .bin 3 (coarseTree a) (coarseTree b)

@[expose] def cfgTree (f : W → TreeTerm) : List (Option W) → TreeTerm
  | [] => .leaf 4
  | none :: ks => .bin 0 (.leaf 0) (cfgTree f ks)
  | some e :: ks => .bin 0 (f e) (cfgTree f ks)

/-- `n` is an instance of `a`: it agrees with every known word of `a`. -/
@[expose] def instK : List (Option W) → List (Option W) → Bool
  | [], [] => true
  | none :: as, _ :: ns => instK as ns
  | some e :: as, some e' :: ns => decide (e = e') && instK as ns
  | _, _ => false

/-- The whistle: `n` knows no invariant fact that `a` lacks, and `a` is an
instance pattern of `n` or embeds homeomorphically in it. Two
configurations that both branch are also compared with constants
identified, so that a counter that only changes its constant is stopped. -/
@[expose] def whistle (a n : Cfg) : Bool :=
  n.inv.all (fun f => a.inv.contains f) &&
    (instK a.known n.known ||
      homeoEmbed (cfgTree exactTree a.known) (cfgTree exactTree n.known) ||
      (a.global && n.global &&
        homeoEmbed (cfgTree coarseTree a.known) (cfgTree coarseTree n.known)))

/-- Tags of configuration trees: six structural tags and one per 64-bit constant. -/
@[expose] def whistleSig : RankedTreeSig := ⟨2 ^ 64 + 6, 2⟩

theorem exactTree_inSig : ∀ e : W, InRankedTreeSig whistleSig (exactTree e)
  | .var _ => by show 1 < 2 ^ 64 + 6; omega
  | .const c => by
    show c.toNat + 6 < 2 ^ 64 + 6
    have := UInt64.toNat_lt c
    omega
  | .add a b => ⟨by show 2 < 2 ^ 64 + 6; omega, Nat.le_refl 2, exactTree_inSig a, exactTree_inSig b⟩
  | .mul a b => ⟨by show 3 < 2 ^ 64 + 6; omega, Nat.le_refl 2, exactTree_inSig a, exactTree_inSig b⟩

theorem cfgTree_inSig : ∀ ks : List (Option W), InRankedTreeSig whistleSig (cfgTree exactTree ks)
  | [] => by show 4 < 2 ^ 64 + 6; omega
  | none :: ks =>
    ⟨by show 0 < 2 ^ 64 + 6; omega, Nat.le_refl 2, by show 0 < 2 ^ 64 + 6; omega, cfgTree_inSig ks⟩
  | some e :: ks =>
    ⟨by show 0 < 2 ^ 64 + 6; omega, Nat.le_refl 2, exactTree_inSig e, cfgTree_inSig ks⟩

/-- The invariant facts of a configuration come from a fixed finite list. -/
@[expose] def InUniverse (U : List Fact) (c : Cfg) : Prop := ∀ f ∈ c.inv, f ∈ U

@[expose] def boolLists : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 => (boolLists n).flatMap fun l => [true :: l, false :: l]

theorem mem_boolLists : ∀ l : List Bool, l ∈ boolLists l.length
  | [] => List.mem_singleton.mpr rfl
  | b :: l => by
    simp only [List.length_cons, boolLists, List.mem_flatMap]
    exact ⟨l, mem_boolLists l, by cases b <;> simp⟩

/-- **The whistle is a well-quasi-order.** Among configurations whose
invariant facts lie in a finite universe, every infinite sequence contains
an earlier configuration that whistles at a later one. -/
theorem whistle_wqo (U : List Fact) :
    Wqo.Wqo (fun a n : {c : Cfg // InUniverse U c} => whistle a.val n.val = true) := by
  let key (c : {c : Cfg // InUniverse U c}) : List Bool := U.map fun u => c.val.inv.contains u
  have w1 : Wqo.Wqo (fun a n : {c : Cfg // InUniverse U c} => key a = key n) :=
    Wqo.Wqo.finite_key (boolLists U.length) key (fun c => by
      have := mem_boolLists (key c)
      simpa [key] using this)
  have w2 : Wqo.Wqo (fun a n : {c : Cfg // InUniverse U c} =>
      homeoEmbed (cfgTree exactTree a.val.known) (cfgTree exactTree n.val.known) = true) :=
    (Wqo.homeoEmbed_wqo whistleSig).pullback
      (fun c : {c : Cfg // InUniverse U c} =>
        (⟨cfgTree exactTree c.val.known, cfgTree_inSig _⟩ :
          {t : TreeTerm // InRankedTreeSig whistleSig t}))
  intro f
  obtain ⟨i, j, lt, hk, he⟩ := Wqo.Wqo.product w1 w2 (fun i => (f i, f i))
  refine ⟨i, j, lt, ?_⟩
  have hk' : key (f i) = key (f j) := hk
  have he' : homeoEmbed (cfgTree exactTree (f i).val.known)
      (cfgTree exactTree (f j).val.known) = true := he
  have facts : (f j).val.inv.all (fun g => (f i).val.inv.contains g) = true := by
    apply List.all_eq_true.mpr
    intro g hg
    have gU := (f j).property g hg
    have := List.map_inj_left.mp hk' g gU
    rw [this]
    exact List.contains_iff_mem.mpr hg
  simp only [whistle, facts, he', Bool.or_true, Bool.true_or, Bool.and_self]

/-! ## The driver -/

/-- The states at which the next iteration may begin, with the facts and the
next free variable on their paths. -/
@[expose] def leaves : Step → (Nat → W) → List Fact → Nat → List (SymVal × List Fact × Nat)
  | .ret v, θ, F, b =>
    match v.subst θ with
    | .inl s => [(s, F, b)]
    | _ => []
  | .ite c y n, θ, F, b =>
    match decideCond F (c.subst θ) with
    | some true => leaves y θ F b
    | some false => leaves n θ F b
    | none =>
      leaves y θ ((c.subst θ, true) :: F) b ++ leaves n θ ((c.subst θ, false) :: F) b
  | .capCheck c bank rights k, θ, F, b =>
    if c.bankId == bank && decide (u8And c.rightsBits rights = rights) then leaves k θ F b else []
  | .load x _ _ _ k, θ, F, b => leaves k (fun z => if z = x then .var b else θ z) F (b + 1)
  | .store _ _ _ _ k, θ, F, b => leaves k θ F b
  | .iter k, θ, F, b => leaves k θ F b
  | .fuelOut, _, _, _ => []
  | .loop _ _ _ _ _, _, _, _ => []

/-- Some test of the step is undecided. -/
@[expose] def branches : Step → (Nat → W) → List Fact → Nat → Bool
  | .ite c y n, θ, F, b =>
    match decideCond F (c.subst θ) with
    | some true => branches y θ F b
    | some false => branches n θ F b
    | none => true
  | .capCheck c bank rights k, θ, F, b =>
    (c.bankId == bank && decide (u8And c.rightsBits rights = rights)) && branches k θ F b
  | .load x _ _ _ k, θ, F, b => branches k (fun z => if z = x then .var b else θ z) F (b + 1)
  | .store _ _ _ _ k, θ, F, b => branches k θ F b
  | .iter k, θ, F, b => branches k θ F b
  | _, _, _, _ => false

/-- The tests of a step that mention parameters only, in both outcomes. -/
@[expose] def guardsOf (P : Nat) : Step → List Fact
  | .ite c y n =>
    (if c.below P then
        [(c.subst (fun x => .var x), true), (c.subst (fun x => .var x), false)]
      else []) ++ guardsOf P y ++ guardsOf P n
  | .capCheck _ _ _ k | .load _ _ _ _ k | .store _ _ _ _ k | .iter k => guardsOf P k
  | _ => []

@[expose] def absKnown (P : Nat) (ws : List W) : List (Option W) :=
  ws.map fun e => if belowW P e then some e else none

@[expose] def invFacts (U F : List Fact) : List Fact := U.filter fun u => F.contains u

@[expose] def cfgOf (P : Nat) (U : List Fact) (S : Step) (ws : List W) (F : List Fact) (b : Nat) :
    Cfg :=
  ⟨absKnown P ws, invFacts U F, branches S (thetaOf P ws) F b⟩

theorem cfgOf_inUniverse (P : Nat) (U : List Fact) (S : Step) (ws : List W) (F : List Fact)
    (b : Nat) : InUniverse U (cfgOf P U S ws F b) :=
  fun _ hf => (List.mem_filter.mp hf).1

/-- Most specific generalization of two configurations: keep what both know. -/
@[expose] def joinKnown : List (Option W) → List (Option W) → List (Option W)
  | some e :: as, some e' :: bs => (if e = e' then some e else none) :: joinKnown as bs
  | _ :: as, _ :: bs => none :: joinKnown as bs
  | _, _ => []

/-- Generalize header knowledge so that a state becomes an instance. -/
@[expose] def joinWs : List (Option W) → List W → List (Option W)
  | some e :: ks, w :: ws => (if e = w then some e else none) :: joinWs ks ws
  | none :: ks, _ :: ws => none :: joinWs ks ws
  | ks, _ => ks.map fun _ => none

/-- Generalize a header until every state that continues its loop is an
instance of it. Each round forgets at least one word, so `rounds` above the
number of words is never exhausted. -/
@[expose] def closeLoop (P n : Nat) (S : Step) (hf : List Fact) :
    Nat → List (Option W) → List (Option W)
  | 0, ks => ks.map fun _ => none
  | rounds + 1, ks =>
    let ks' := (leaves S (thetaOf P (hdrVals P 0 ks)) hf (P + n)).foldl
      (fun acc l => joinWs acc (l.1.words.getD [])) ks
    if ks' = ks then ks else closeLoop P n S hf rounds ks'

/-- Settle a node from the first ancestor hit, consulting successors only on a miss. -/
@[expose] def settleFrom (P n : Nat) (U : List Fact) (S : Step) (ancestor : Option Cfg) (K : Cfg)
    (ws : List W) (F : List Fact) (b : Nat) (test : Cfg → Bool) : Option (List (Option W)) :=
  match ancestor with
  | some A => some (closeLoop P n S K.inv (n + 1) (joinKnown A.known K.known))
  | none =>
    match (leaves S (thetaOf P ws) F b).find? (fun l =>
        test (cfgOf P U S (l.1.words.getD []) l.2.1 l.2.2)) with
    | some l => some (closeLoop P n S K.inv (n + 1) (joinWs K.known (l.1.words.getD [])))
    | none => none

/-- Decide whether a node closes a loop, and with which header: an ancestor
whistles at it, or it whistles at one of its own successors. -/
@[expose] def settle (P n : Nat) (U : List Fact) (S : Step) (hist : List Cfg) (K : Cfg)
    (ws : List W) (F : List Fact) (b : Nat) : Option (List (Option W)) :=
  settleFrom P n U S (hist.find? (fun A => whistle A K)) K ws F b (whistle K)

/-- The residual loop of a node with the given header. -/
@[expose] def loopNode (P n : Nat) (S : Step) (k : Nat) (sv : SymVal) (known : List (Option W))
    (hf : List Fact) : Step :=
  .loop k sv known hf
    (walk (fun s _ _ => .ret (.inl s)) S (thetaOf P (hdrVals P 0 known)) hf (P + n))

/-- The search. A node either closes a loop or unrolls one iteration and
continues at each state the iteration can end in. The recursion is on the
fuel of the source loop: unrolling an iteration spends one unit of it. -/
@[expose] def driveNode (P n : Nat) (U : List Fact) (S : Step) :
    Nat → List Cfg → SymVal → List Fact → Nat → Step
  | 0, hist, sv, F, b =>
    match settle P n U S hist (cfgOf P U S (sv.words.getD []) F b) (sv.words.getD []) F b with
    | some known => loopNode P n S 0 sv known (cfgOf P U S (sv.words.getD []) F b).inv
    | none => .fuelOut
  | k + 1, hist, sv, F, b =>
    match settle P n U S hist (cfgOf P U S (sv.words.getD []) F b) (sv.words.getD []) F b with
    | some known => loopNode P n S (k + 1) sv known (cfgOf P U S (sv.words.getD []) F b).inv
    | none =>
      walk (fun s F' b' =>
          .iter (driveNode P n U S k (cfgOf P U S (sv.words.getD []) F b :: hist) s F' b'))
        S (thetaOf P (sv.words.getD [])) F b

/-! ## Indexed driving

Keep one tag per literal and two for a symbolic word. Unknown words
contribute nothing. A variable can only embed in a variable or a compound.
An ancestor that whistles must have either the same key or a strictly
shorter key. In particular, an incrementing counter is
distinguishable even if other words contain large symbolic expressions.
A global ancestor may participate in a coarse comparison, so it always
goes into the empty-key bucket. -/

namespace Ancestors

private def headKey : Option W → List Nat
  | none => []
  | some (.const c) => [c.toNat + 6]
  | some (.var _) | some (.add ..) | some (.mul ..) => [0, 0]

private def signature (ws : List (Option W)) : List Nat := ws.flatMap headKey

private def key (a : Cfg) : List Nat := if a.global then [] else signature a.known

private abbrev Fits (x y : List Nat) : Prop := x = y ∨ x.length < y.length

private theorem fits_append {x y u v : List Nat} (h : Fits x y) (k : Fits u v) :
    Fits (x ++ u) (y ++ v) := by
  rcases h with rfl | h <;> rcases k with rfl | k
  · exact .inl rfl
  all_goals right; simp only [List.length_append]; omega

private theorem fits_nil (ys : List Nat) : Fits [] ys := by
  cases ys with
  | nil => exact .inl rfl
  | cons y ys => exact .inr (Nat.zero_lt_succ _)

private theorem fits_instance : ∀ (as ns : List (Option W)), instK as ns = true →
    Fits (signature as) (signature ns)
  | [], [], _ => .inl rfl
  | none :: as, w :: ns, h => fits_append (fits_nil (headKey w)) (fits_instance as ns h)
  | some e :: as, some f :: ns, h => by
    obtain ⟨rfl, hs⟩ : e = f ∧ instK as ns = true := by
      simpa only [instK, Bool.and_eq_true, decide_eq_true_eq] using h
    exact fits_append (x := headKey (some e)) (.inl rfl) (fits_instance as ns hs)
  | [], _ :: _, h => by cases h
  | none :: _, [], h => by cases h
  | some _ :: _, [], h => by cases h
  | some _ :: _, none :: _, h => by cases h

private def tree (x : Option W) := x.elim (TreeTerm.leaf 0) exactTree

private theorem cons_tree (x : Option W) (xs : List (Option W)) :
    cfgTree exactTree (x :: xs) = .bin 0 (tree x) (cfgTree exactTree xs) := by
  cases x <;> rfl

private theorem fits_head (x y : Option W) (h : homeoEmbed (tree x) (tree y) = true) :
    Fits (headKey x) (headKey y) := by
  cases x with
  | none => exact fits_nil _
  | some a =>
    cases y with
    | none => cases a <;> simp [tree, exactTree, homeoEmbed] at h
    | some b =>
      cases b with
      | add | mul =>
        cases a <;> first | exact .inl rfl | exact .inr (Nat.lt_succ_self 1)
      | var | const =>
        cases a <;> simp [tree, exactTree, homeoEmbed] at h
        all_goals exact .inl (by simp [headKey, h])

/-- Only the configuration spine has binary tag zero. Diving into a word
can never match an entire nonempty configuration. -/
private theorem no_dive (x y : TreeTerm) (e : W) :
    homeoEmbed (.bin 0 x y) (exactTree e) = false := by
  induction e with
  | var | const => rfl
  | add _ _ ha hb | mul _ _ ha hb =>
    simp only [exactTree, homeoEmbed, ha, hb]
    rfl

private theorem fits_embed (as ns : List (Option W))
    (h : homeoEmbed (cfgTree exactTree as) (cfgTree exactTree ns) = true) :
    Fits (signature as) (signature ns) := by
  induction ns generalizing as with
  | nil =>
    cases as with
    | nil => exact .inl rfl
    | cons => rw [cons_tree] at h; cases h
  | cons y ys ih =>
    cases as with
    | nil => exact fits_nil _
    | cons x xs =>
      rw [cons_tree, cons_tree] at h
      rcases Bool.or_eq_true_iff.mp h with hc | hd
      · obtain ⟨hh, ht⟩ := Bool.and_eq_true_iff.mp hc
        exact fits_append (fits_head x y (Bool.and_eq_true_iff.mp hh).2) (ih xs ht)
      · rcases Bool.or_eq_true_iff.mp hd with hw | ht
        · cases y with
          | none => cases hw
          | some e => rw [show tree (some e) = exactTree e from rfl, no_dive] at hw; cases hw
        · rw [← cons_tree] at ht
          exact fits_append (x := []) (u := signature (x :: xs))
            (fits_nil (headKey y)) (ih (x :: xs) ht)

private theorem eligible (a K : Cfg) (h : whistle a K = true) :
    key a = signature K.known ∨ (key a).length < (signature K.known).length := by
  unfold key
  split
  · exact fits_nil _
  · rename_i ng
    rcases Bool.or_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).2 with he | hg
    · rcases Bool.or_eq_true_iff.mp he with hi | he
      · exact fits_instance _ _ hi
      · exact fits_embed _ _ he
    · exact absurd (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hg).1).1 ng

/-- A successor gets the same cheap rejection test before building either
embedding tree. The history buckets already enforce this restriction. -/
private def possible (ts : List Nat) (K : Cfg) : Bool :=
  let us := signature K.known
  decide (ts = us ∨ ts.length < us.length)

private theorem guarded (a : Cfg) :
    (fun K => possible (key a) K && whistle a K) = whistle a := by
  funext K
  cases h : whistle a K with
  | true => exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true (eligible a K h), rfl⟩
  | false => exact Bool.and_false _

/-- The timestamp is the depth at insertion. Buckets are newest first.
Persistent trees let different branches of the walk share their prefix. -/
private abbrev Entry := Nat × Cfg
private structure Index where
  clock : Nat
  byKey : Std.TreeMap (List Nat) (List Entry)
  bySize : Std.TreeMap Nat (List Entry)

private def insert (a : Cfg) (h : Index) (ts : List Nat) : Index :=
  let e := (h.clock, a)
  ⟨h.clock + 1, h.byKey.insert ts (e :: h.byKey[ts]?.getD []),
    h.bySize.insert ts.length (e :: h.bySize[ts.length]?.getD [])⟩

private def push (a : Cfg) (h : Index) : Index := insert a h (key a)

private def build (xs : List Cfg) : Index := xs.foldr push ⟨0, ∅, ∅⟩

private def stamp : Option Entry → Nat
  | some e => e.1 + 1
  | none => 0

private def newest (x y : Option Entry) : Option Entry := if stamp x < stamp y then y else x

private def firstHit (K : Cfg) (xs : Option (List Entry)) : Option Entry :=
  (xs.getD []).find? fun e => whistle e.2 K

private theorem hit_push {α : Type} [Ord α] [DecidableEq α] [Std.TransOrd α] [Std.LawfulEqOrd α]
    (m : Std.TreeMap α (List Entry)) (i j : α) (a K : Cfg) (t : Nat) :
    firstHit K ((m.insert i ((t, a) :: m[i]?.getD []))[j]?) =
      if i = j ∧ whistle a K = true then some (t, a) else firstHit K m[j]? := by
  simp only [Std.TreeMap.getElem?_insert, Std.LawfulEqOrd.compare_eq_iff_eq]
  by_cases h : i = j
  · subst j
    cases hw : whistle a K <;>
      simp only [firstHit, ↓reduceIte, Option.getD_some, List.find?_cons, hw, true_and,
        Bool.false_eq_true]
  · simp only [h, ↓reduceIte, false_and]

private def best (h : Index) (K : Cfg) (ts : List Nat) : Nat → Option Entry
  | 0 => firstHit K h.byKey[ts]?
  | d + 1 => newest (firstHit K h.bySize[d]?) (best h K ts d)

private theorem hit_bound (xs : List Cfg) (K : Cfg) (ts : List Nat) (d : Nat) :
    stamp (firstHit K (build xs).byKey[ts]?) ≤ (build xs).clock ∧
    stamp (firstHit K (build xs).bySize[d]?) ≤ (build xs).clock := by
  induction xs with
  | nil =>
    simp only [build, List.foldr_nil, Std.TreeMap.getElem?_emptyc, firstHit,
      Option.getD_none, List.find?_nil, stamp, Nat.le_refl, and_self]
  | cons a xs ih =>
    rw [show build (a :: xs) = push a (build xs) from rfl]
    simp only [push, insert, hit_push]
    constructor
    · split
      · exact Nat.le_refl _
      · exact Nat.le_succ_of_le ih.1
    · split
      · exact Nat.le_refl _
      · exact Nat.le_succ_of_le ih.2

private theorem best_bound (xs : List Cfg) (K : Cfg) (ts : List Nat) (d : Nat) :
    stamp (best (build xs) K ts d) ≤ (build xs).clock := by
  induction d with
  | zero => exact (hit_bound xs K ts 0).1
  | succ d ih =>
    rw [best, newest]
    split
    · exact ih
    · exact (hit_bound xs K ts d).2

private theorem newest_push (x y : Option Entry) (a : Cfg) (t : Nat)
    (hx : stamp x ≤ t) (hy : stamp y ≤ t)
    (p q : Prop) [Decidable p] [Decidable q] :
    newest (if p then some (t, a) else x) (if q then some (t, a) else y) =
      if p ∨ q then some (t, a) else newest x y := by
  by_cases hp : p <;> by_cases hq : q <;>
    simp only [hp, hq, true_or, false_or, ↓reduceIte, newest,
      show stamp (some (t, a)) = t + 1 by rfl, Nat.lt_irrefl,
      Nat.lt_succ_of_le hx, show ¬ t + 1 < stamp y by omega]

private theorem best_push (xs : List Cfg) (a K : Cfg) (ts : List Nat) (d : Nat) :
    best (push a (build xs)) K ts d =
      if (key a = ts ∨ (key a).length < d) ∧ whistle a K = true then some ((build xs).clock, a)
      else best (build xs) K ts d := by
  induction d with
  | zero =>
    simp only [best, push, insert, hit_push, Nat.not_lt_zero, or_false]
  | succ d ih =>
    rw [best, ih, best]
    have hi := (hit_bound xs K ts d).2
    have hb := best_bound xs K ts d
    simp only [push, insert, hit_push]
    rw [newest_push _ _ _ _ hi hb]
    have e : ((key a).length = d ∧ whistle a K = true ∨
        (key a = ts ∨ (key a).length < d) ∧ whistle a K = true) ↔
        (key a = ts ∨ (key a).length < d + 1) ∧ whistle a K = true := by
      rw [Nat.lt_succ_iff, Nat.le_iff_lt_or_eq]
      grind
    simp only [e]

private theorem newest_none (x : Option Entry) : newest none x = x := by
  cases x with
  | none => rfl
  | some e => exact ite_eq_left (Nat.zero_lt_succ _)

private theorem newest_assoc (x y z : Option Entry) :
    newest (newest x y) z = newest x (newest y z) := by
  unfold newest
  (repeat' split) <;> first | rfl | omega

private theorem best_small (h : Index) (K : Cfg) (ts : List Nat) (d : Nat)
    (low : ∀ i ∈ h.bySize, d ≤ i) : best h K ts d = firstHit K h.byKey[ts]? := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have miss : h.bySize[d]? = none :=
      Std.TreeMap.getElem?_eq_none (fun mem => Nat.not_succ_le_self _ (low d mem))
    rw [best, miss, ih (fun i hi => Nat.le_of_succ_le (low i hi))]
    exact newest_none _

/-- Skip the unused range below the first occupied size bucket. For a
steady key length, only the exact-key bucket is ever probed. -/
private def scan (h : Index) (K : Cfg) (ts : List Nat) (lo : Nat) :
    Nat → Option Entry → Option Entry
  | 0, acc => newest acc (firstHit K h.byKey[ts]?)
  | d + 1, acc =>
    if d < lo then newest acc (firstHit K h.byKey[ts]?)
    else scan h K ts lo d (newest acc (firstHit K h.bySize[d]?))

private theorem scan_eq (h : Index) (K : Cfg) (ts : List Nat) (lo : Nat)
    (low : ∀ i ∈ h.bySize, lo ≤ i) (d : Nat) (acc : Option Entry) :
    scan h K ts lo d acc = newest acc (best h K ts d) := by
  induction d generalizing acc with
  | zero => rfl
  | succ d ih =>
    rw [scan]
    split
    · rename_i lt
      rw [best_small h K ts (d+1) (fun i hi => Nat.le_trans lt (low i hi))]
    · rw [ih, newest_assoc, best]

private def query (h : Index) (K : Cfg) (ts : List Nat) : Option Cfg :=
  (scan h K ts (h.bySize.minKey?.getD ts.length) ts.length none).map Prod.snd

private theorem query_eq (h : Index) (K : Cfg) (ts : List Nat) :
    query h K ts = (best h K ts ts.length).map Prod.snd := by
  have low : ∀ i ∈ h.bySize, h.bySize.minKey?.getD ts.length ≤ i := by
    intro i hi
    apply Nat.isLE_compare.mp
    refine Std.TreeMap.le_minKey?.mp ?_ i hi
    intro j hj
    rw [hj, Option.getD_some]
    exact Nat.isLE_compare.mpr (Nat.le_refl _)
  rw [query, scan_eq _ _ _ _ low, newest_none]


private theorem findAncestor_eq (xs : List Cfg) (K : Cfg) :
    query (build xs) K (signature K.known) = xs.find? (fun a => whistle a K) := by
  rw [query_eq]
  induction xs with
  | nil =>
    have b := best_bound [] K (signature K.known) (signature K.known).length
    generalize best (build []) K (signature K.known) (signature K.known).length = hit at b ⊢
    cases hit with
    | none => rfl
    | some e => exact absurd b (Nat.not_succ_le_zero _)
  | cons a xs ih =>
    rw [show build (a :: xs) = push a (build xs) from rfl]
    simp only [best_push, List.find?_cons]
    cases hw : whistle a K with
    | true => simp only [eligible a K hw, and_self, ↓reduceIte, Option.map_some]
    | false => simpa only [Bool.false_eq_true, and_false, ↓reduceIte] using ih

/-- Run the same search with a persistent path index. Each successor of a
branch shares its parent's updated index. -/
private def indexed (P n : Nat) (U : List Fact) (S : Step) :
    Nat → Index → SymVal → List Fact → Nat → Step
  | k, h, sv, F, b =>
    let ws := sv.words.getD []
    let K := cfgOf P U S ws F b
    let ts := signature K.known
    let kts := if K.global then [] else ts
    match settleFrom P n U S (query h K ts) K ws F b
        (fun D => possible kts D && whistle K D) with
    | some known => loopNode P n S k sv known K.inv
    | none =>
      match k with
      | 0 => .fuelOut
      | j + 1 =>
        let next := insert K h kts
        walk (fun s F' b' => .iter (indexed P n U S j next s F' b')) S (thetaOf P ws) F b
termination_by structural k => k

private theorem guarded_key (K : Cfg) :
    (fun D => possible (if K.global then [] else signature K.known) D && whistle K D) = whistle K :=
  guarded K

private theorem indexed_eq (P n : Nat) (U : List Fact) (S : Step)
    (k : Nat) (hist : List Cfg) (sv : SymVal) (F : List Fact) (b : Nat) :
    indexed P n U S k (build hist) sv F b = driveNode P n U S k hist sv F b := by
  induction k generalizing hist sv F b with
  | zero => simp only [indexed, driveNode, settle, findAncestor_eq, guarded_key]
  | succ k ih =>
    have extend (K : Cfg) :
        insert K (build hist) (if K.global then [] else signature K.known) = build (K :: hist) := rfl
    simp only [indexed, driveNode, settle, findAncestor_eq, guarded_key, extend, ih]

end Ancestors

def driveNodeFast (P n : Nat) (U : List Fact) (S : Step) (k : Nat) (hist : List Cfg)
    (sv : SymVal) (F : List Fact) (b : Nat) : Step :=
  Ancestors.indexed P n U S k (Ancestors.build hist) sv F b

@[csimp] theorem driveNode_csimp : driveNode = driveNodeFast := by
  funext P n U S k hist sv F b
  exact (Ancestors.indexed_eq P n U S k hist sv F b).symm

/-- Supercompile the loop with step `S` from state `root`. -/
@[expose] def drive (P n : Nat) (S : Step) (root : SymVal) (fuel : Nat) : Step :=
  driveNode P n (guardsOf P S) S fuel [] (rootState P n root) [] (P + n)

/-! ## The whistle bounds the unrolling -/

/-- Number of iteration marks on the longest path outside residual loops. -/
@[expose] def Step.depth : Step → Nat
  | .iter k => k.depth + 1
  | .ite _ y n => Nat.max y.depth n.depth
  | .capCheck _ _ _ k | .load _ _ _ _ k | .store _ _ _ _ k => k.depth
  | _ => 0

theorem walk_depth (onNext : SymVal → List Fact → Nat → Step) (N : Nat) :
    ∀ (S : Step) (θ : Nat → W) (F : List Fact) (b : Nat),
      (∀ l ∈ leaves S θ F b, (onNext l.1 l.2.1 l.2.2).depth ≤ N) →
      (walk onNext S θ F b).depth ≤ N
  | .ret v, θ, F, b, h => by
    simp only [walk, leaves] at h ⊢
    split
    · rename_i s hs
      rw [hs] at h
      exact h (s, F, b) (List.mem_singleton.mpr rfl)
    · exact Nat.zero_le _
  | .ite c y n, θ, F, b, h => by
    simp only [walk, leaves] at h ⊢
    split
    · rename_i hd
      rw [hd] at h
      exact walk_depth onNext N y θ F b h
    · rename_i hd
      rw [hd] at h
      exact walk_depth onNext N n θ F b h
    · rename_i hd
      rw [hd] at h
      exact Nat.max_le.mpr
        ⟨walk_depth onNext N y θ _ b (fun l hl => h l (List.mem_append.mpr (.inl hl))),
         walk_depth onNext N n θ _ b (fun l hl => h l (List.mem_append.mpr (.inr hl)))⟩
  | .capCheck c bank rights k, θ, F, b, h => by
    simp only [walk, leaves] at h ⊢
    split
    · rename_i hp
      simp only [hp, ↓reduceIte] at h
      exact walk_depth onNext N k θ F b h
    · exact Nat.zero_le _
  | .load x space width addr k, θ, F, b, h => walk_depth onNext N k _ F (b + 1) h
  | .store space width addr val k, θ, F, b, h => walk_depth onNext N k θ F b h
  | .iter k, θ, F, b, h => walk_depth onNext N k θ F b h
  | .fuelOut, _, _, _, _ => Nat.zero_le _
  | .loop _ _ _ _ _, _, _, _, _ => Nat.zero_le _

/-- The data of a node of the search. -/
structure Node where
  hist : List Cfg
  sv : SymVal
  F : List Fact
  b : Nat

/-- The history a node hands to its successors. -/
@[expose] def Node.past (P : Nat) (U : List Fact) (S : Step) (x : Node) : List Cfg :=
  cfgOf P U S (x.sv.words.getD []) x.F x.b :: x.hist

/-- `y` is a successor of `x` at which no ancestor whistles. -/
@[expose] def Unrolls (P : Nat) (U : List Fact) (S : Step) (y x : Node) : Prop :=
  y.hist = x.past P U S ∧
    ∀ a ∈ y.hist, ¬ whistle a (cfgOf P U S (y.sv.words.getD []) y.F y.b) = true

theorem unrolls_wf (P : Nat) (U : List Fact) (S : Step) : WellFounded (Unrolls P U S) := by
  have base := Wqo.badExt_wf (P := InUniverse U) (R := fun a n => whistle a n = true)
    (whistle_wqo U)
  refine Subrelation.wf ?_ (InvImage.wf (Node.past P U S) base)
  intro y x h
  refine ⟨cfgOf P U S (y.sv.words.getD []) y.F y.b, ?_, cfgOf_inUniverse P U S _ _ _, ?_⟩
  · show Node.past P U S y = _ :: Node.past P U S x
    rw [Node.past, h.1]
  · intro a ha
    exact h.2 a (h.1 ▸ ha)

private theorem bound_list {α : Type} (f : α → Nat → Nat) :
    ∀ L : List α, (∀ l ∈ L, ∃ N, ∀ k, f l k ≤ N) → ∃ N, ∀ l ∈ L, ∀ k, f l k ≤ N
  | [], _ => ⟨0, fun _ h => by cases h⟩
  | a :: L, h => by
    obtain ⟨Na, ha⟩ := h a (.head _)
    obtain ⟨NL, hL⟩ := bound_list f L (fun l hl => h l (.tail _ hl))
    refine ⟨Nat.max Na NL, fun l hl k => ?_⟩
    rcases List.mem_cons.mp hl with rfl | hl
    · exact Nat.le_trans (ha k) (Nat.le_max_left _ _)
    · exact Nat.le_trans (hL l hl k) (Nat.le_max_right _ _)

theorem driveNode_loop_depth (P n : Nat) (U : List Fact) (S : Step) (k : Nat) (hist : List Cfg)
    (sv : SymVal) (F : List Fact) (b : Nat) (known : List (Option W))
    (h : settle P n U S hist (cfgOf P U S (sv.words.getD []) F b) (sv.words.getD []) F b =
      some known) : (driveNode P n U S k hist sv F b).depth = 0 := by
  cases k <;> simp only [driveNode, h] <;> rfl

/-- From every node the search unrolls a number of iterations that is
bounded independently of the fuel. -/
theorem driveNode_depth (P n : Nat) (U : List Fact) (S : Step) (x : Node) :
    ∃ N, ∀ k, (driveNode P n U S k x.hist x.sv x.F x.b).depth ≤ N := by
  induction x using (unrolls_wf P U S).induction with
  | _ x ih =>
    cases hs : settle P n U S x.hist (cfgOf P U S (x.sv.words.getD []) x.F x.b)
        (x.sv.words.getD []) x.F x.b with
    | some known =>
      exact ⟨0, fun k => Nat.le_of_eq (driveNode_loop_depth P n U S k _ _ _ _ known hs)⟩
    | none =>
      have each : ∀ l ∈ leaves S (thetaOf P (x.sv.words.getD [])) x.F x.b, ∃ N, ∀ k,
          (driveNode P n U S k (x.past P U S) l.1 l.2.1 l.2.2).depth ≤ N := by
        intro l _
        cases hw : (x.past P U S).find? (fun A =>
            whistle A (cfgOf P U S (l.1.words.getD []) l.2.1 l.2.2)) with
        | some A =>
          refine ⟨0, fun k => Nat.le_of_eq ?_⟩
          exact driveNode_loop_depth P n U S k _ _ _ _ _ (by simp only [settle, hw]; rfl)
        | none =>
          exact ih ⟨x.past P U S, l.1, l.2.1, l.2.2⟩
            ⟨rfl, fun a ha hwa => by
              have := List.find?_eq_none.mp hw a ha
              exact this hwa⟩
      obtain ⟨N, hN⟩ := bound_list _ _ each
      refine ⟨N + 1, fun k => ?_⟩
      cases k with
      | zero => simp only [driveNode, hs]; exact Nat.zero_le _
      | succ k =>
        simp only [driveNode, hs]
        exact walk_depth _ (N + 1) S _ _ _ (fun l hl => Nat.succ_le_succ (hN l hl k))

/-- **The whistle, not the fuel, stops the unrolling.** For every loop step
and root state there is a bound on the number of iterations the driver
unrolls that holds for every fuel. The bound comes from `whistle_wqo`. -/
theorem drive_depth_bounded (P n : Nat) (S : Step) (root : SymVal) :
    ∃ N, ∀ fuel, (drive P n S root fuel).depth ≤ N :=
  driveNode_depth P n (guardsOf P S) S ⟨[], rootState P n root, [], P + n⟩

end Aurora.Rewrite.Drive

end
