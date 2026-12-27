module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.GuardedClock.Core

public section

namespace Aurora.Core.GuardedClock

open Aurora.Core
open Aurora.Core.Judge
open Aurora.Link

/-! ### 2.1 Fuel-Free Reactive `BiCTree` Coalgebras & Horizontal `linkBiCTree` Congruence -/

/-- One-step fuel-free `BiCTreeF` interaction functor (matching `Aurora.Link.BiCTree` constructors
without artificial `.outOfFuel` truncation). -/
inductive BiCTreeF (Ev Ans Wit R X : Type) where
  | ret       (v : R)
  | tau       (next : X)
  | visOut    (ev : Ev) (k : Ans → X)
  | visIn     (ansOf : Ev → Ans) (contOf : Ev → X)
  | brDem     (arity : Nat) (k : Fin (arity + 1) → X)
  | brAng     (k : Wit → X)
  | coinAlloc (sides : Nat) (k : Fin (sides + 1) → X)

/-- Coinductive/coalgebraic reactive `BiCTree` process over a concrete state carrier `S`
(models infinite reactive OS servers and actors without `Nat`-fuel truncation). -/
structure ReactiveBiCTree (Ev Ans Wit R S : Type) where
  step : S → BiCTreeF Ev Ans Wit R S
  init : S

/-- Install the previous horizon at every continuation of one interaction.
The finite interpreter and both guarded fixed points use this same layer. -/
@[expose] def expandBiCTree {Ev Ans Wit R S : Type}
    (prev : S → BiCTree Ev Ans Wit R) : BiCTreeF Ev Ans Wit R S → BiCTree Ev Ans Wit R
  | .ret v         => .ret v
  | .tau next      => .tau (prev next)
  | .visOut ev k   => .visOut ev (fun a => prev (k a))
  | .visIn a k     => .visIn a (fun ev => prev (k ev))
  | .brDem m k     => .brDem m (fun i => prev (k i))
  | .brAng k       => .brAng (fun w => prev (k w))
  | .coinAlloc m k => .coinAlloc m (fun c => prev (k c))

/-- Unfold a `ReactiveBiCTree` for `n` clock ticks into a finite `Aurora.Link.BiCTree`
(emitting `.outOfFuel` strictly at the `n = 0` observation horizon). -/
@[expose] def approxBiCTree {Ev Ans Wit R S : Type}
    (step : S → BiCTreeF Ev Ans Wit R S) : Nat → S → BiCTree Ev Ans Wit R
  | 0 => fun _ => .outOfFuel
  | n + 1 => fun s => expandBiCTree (approxBiCTree step n) (step s)

/-- Truncate an `Aurora.Link.BiCTree` to depth `n` (defining the restriction map of `biCTreeStratFamily`). -/
@[expose] def truncateBiCTree {Ev Ans Wit R : Type} :
    Nat → BiCTree Ev Ans Wit R → BiCTree Ev Ans Wit R
  | 0, _ => .outOfFuel
  | _ + 1, .ret v => .ret v
  | _ + 1, .outOfFuel => .outOfFuel
  | n + 1, .tau next => .tau (truncateBiCTree n next)
  | n + 1, .visOut ev k => .visOut ev (fun a => truncateBiCTree n (k a))
  | n + 1, .visIn a k => .visIn a (fun ev => truncateBiCTree n (k ev))
  | n + 1, .brDem m k => .brDem m (fun i => truncateBiCTree n (k i))
  | n + 1, .brAng k => .brAng (fun w => truncateBiCTree n (k w))
  | n + 1, .coinAlloc m k => .coinAlloc m (fun c => truncateBiCTree n (k c))

/-- Stratified presheaf family of depth-approximated `Aurora.Link.BiCTree`s. -/
@[expose] def biCTreeStratFamily (Ev Ans Wit R : Type) : StratFamily where
  Carrier  := fun _ => BiCTree Ev Ans Wit R
  restrict := @fun n t => truncateBiCTree n t

theorem truncate_expandBiCTree {Ev Ans Wit R S : Type} (n : Nat)
    (prev : S → BiCTree Ev Ans Wit R) (layer : BiCTreeF Ev Ans Wit R S) :
    truncateBiCTree (n + 1) (expandBiCTree prev layer) =
      expandBiCTree (fun s => truncateBiCTree n (prev s)) layer := by
  cases layer <;> rfl

theorem truncate_approxBiCTree {Ev Ans Wit R S : Type}
    (step : S → BiCTreeF Ev Ans Wit R S) :
    (n : Nat) → (s : S) →
    truncateBiCTree n (approxBiCTree step (n + 1) s) = approxBiCTree step n s
  | 0, _ => rfl
  | n + 1, s =>
    (truncate_expandBiCTree n (approxBiCTree step (n + 1)) (step s)).trans
      (congrArg (fun prev => expandBiCTree prev (step s))
        (funext fun x => truncate_approxBiCTree step n x))

/-- A section supplies an approximation for every machine state. Restriction
forgets one level in every tree, leaving the state indices untouched. -/
@[expose] def biCTreeStateFamily (Ev Ans Wit R S : Type) : StratFamily where
  Carrier _ := S → BiCTree Ev Ans Wit R
  restrict := @fun n prev s => truncateBiCTree n (prev s)

/-- The zero horizon observes no transition. Each later horizon uses only
the previous layer, even when an answer determines the next state. -/
@[expose] def biCTreeTowerHom {Ev Ans Wit R S : Type} (step : S → BiCTreeF Ev Ans Wit R S) :
    TowerHom (LaterFamily (biCTreeStateFamily Ev Ans Wit R S)) (biCTreeStateFamily Ev Ans Wit R S) where
  mapStage
    | 0     => fun _ _ => BiCTree.outOfFuel
    | _ + 1 => fun prev s => expandBiCTree prev (step s)
  natural
    | 0, _ => rfl
    | n + 1, prev => funext fun s => truncate_expandBiCTree n prev (step s)

/-- Seed the iteration with exhausted trees. Agreement strictly below stage
`n` gives agreement through stage `n` after a single interaction. -/
@[expose] def biCTreeContractiveMap {Ev Ans Wit R S : Type} (step : S → BiCTreeF Ev Ans Wit R S) :
    ContractiveMap (towerCofe (biCTreeStateFamily Ev Ans Wit R S)) where
  fn t := (biCTreeTowerHom step).apply (nextTower t)
  seed := { atStage := fun _ _ => BiCTree.outOfFuel
            coherent := fun n => by cases n <;> rfl }
  contractive := by
    intro n x y h k hk
    cases k with
    | zero => rfl
    | succ k =>
      exact congrArg ((biCTreeTowerHom step).mapStage (k + 1))
        (h k (Nat.lt_of_succ_lt_succ hk))

/-- The limit of the iterates solves the very same guarded recursion as the
natural transformation. -/
theorem biCTree_gfix_eq_towerGfix {Ev Ans Wit R S : Type} (step : S → BiCTreeF Ev Ans Wit R S) :
    gfix (biCTreeContractiveMap step) = towerGfix (biCTreeTowerHom step) :=
  towerGfix_unique (biCTreeTowerHom step) (gfix (biCTreeContractiveMap step))
    (gfix_unfold (biCTreeContractiveMap step))

/-- Every finite observation of the guarded solution is executable by
`approxBiCTree`, uniformly in the initial state. -/
theorem biCTree_gfix_atStage {Ev Ans Wit R S : Type} (step : S → BiCTreeF Ev Ans Wit R S)
    (n : Nat) : (gfix (biCTreeContractiveMap step)).atStage n = approxBiCTree step n := by
  rw [biCTree_gfix_eq_towerGfix]
  induction n with
  | zero => rfl
  | succ n ih =>
    have unfoldStage := congrArg (fun t => t.atStage (n + 1))
      (towerGfix_unfold (biCTreeTowerHom step))
    exact unfoldStage.symm.trans (congrArg (fun prev s => expandBiCTree prev (step s)) ih)

/-- Project any fuel-free `ReactiveBiCTree` into a coherent clocked `Tower` of `Aurora.Link.BiCTree`s. -/
@[expose] def toClockedBiCTree {Ev Ans Wit R S : Type}
    (P : ReactiveBiCTree Ev Ans Wit R S) : Tower (biCTreeStratFamily Ev Ans Wit R) where
  atStage  := fun n => approxBiCTree P.step n P.init
  coherent := fun n => truncate_approxBiCTree P.step n P.init

/-- One-step demonic/angelic refinement operator over `BiCTreeF` (matching `Aurora.Link.RefinesBiCTree`
without `.outOfFuel`). -/
inductive BiCTreeRefinesStep {Ev Ans Wit R X Y : Type} (RelXY : X → Y → Prop) :
    BiCTreeF Ev Ans Wit R X → BiCTreeF Ev Ans Wit R Y → Prop where
  | ret (v : R) :
      BiCTreeRefinesStep RelXY (.ret v) (.ret v)
  | tau {x : X} {y : Y} :
      RelXY x y →
      BiCTreeRefinesStep RelXY (.tau x) (.tau y)
  | visOut (ev : Ev) {k₁ : Ans → X} {k₂ : Ans → Y} :
      (∀ a : Ans, RelXY (k₁ a) (k₂ a)) →
      BiCTreeRefinesStep RelXY (.visOut ev k₁) (.visOut ev k₂)
  | visIn {a₁ a₂ : Ev → Ans} {k₁ : Ev → X} {k₂ : Ev → Y} :
      (∀ ev : Ev, a₁ ev = a₂ ev) →
      (∀ ev : Ev, RelXY (k₁ ev) (k₂ ev)) →
      BiCTreeRefinesStep RelXY (.visIn a₁ k₁) (.visIn a₂ k₂)
  | brDem {n₁ n₂ : Nat} {k₁ : Fin (n₁ + 1) → X} {k₂ : Fin (n₂ + 1) → Y}
      (choiceMap : Fin (n₁ + 1) → Fin (n₂ + 1)) :
      (∀ i : Fin (n₁ + 1), RelXY (k₁ i) (k₂ (choiceMap i))) →
      BiCTreeRefinesStep RelXY (.brDem n₁ k₁) (.brDem n₂ k₂)
  | brAng {k₁ : Wit → X} {k₂ : Wit → Y}
      (witMap : Wit → Wit) :
      (∀ w₂ : Wit, RelXY (k₁ (witMap w₂)) (k₂ w₂)) →
      BiCTreeRefinesStep RelXY (.brAng k₁) (.brAng k₂)
  | coinAlloc (s : Nat) {k₁ : Fin (s + 1) → X} {k₂ : Fin (s + 1) → Y} :
      (∀ c : Fin (s + 1), RelXY (k₁ c) (k₂ c)) →
      BiCTreeRefinesStep RelXY (.coinAlloc s k₁) (.coinAlloc s k₂)

theorem biCTreeRefinesStep_mono {Ev Ans Wit R X Y : Type}
    {R₁ R₂ : X → Y → Prop} (hLe : ∀ x y, R₁ x y → R₂ x y)
    {u : BiCTreeF Ev Ans Wit R X} {v : BiCTreeF Ev Ans Wit R Y}
    (hStep : BiCTreeRefinesStep R₁ u v) :
    BiCTreeRefinesStep R₂ u v := by
  cases hStep with
  | ret val => exact .ret val
  | tau h => exact .tau (hLe _ _ h)
  | visOut ev hk => exact .visOut ev (fun a => hLe _ _ (hk a))
  | visIn ha hk => exact .visIn ha (fun ev => hLe _ _ (hk ev))
  | brDem cm hk => exact .brDem cm (fun i => hLe _ _ (hk i))
  | brAng wm hk => exact .brAng wm (fun w => hLe _ _ (hk w))
  | coinAlloc s hk => exact .coinAlloc s (fun c => hLe _ _ (hk c))

/-- Monotone relation transformer on `(S₁ ⊕ S₂)` or uniform state carrier `S` powering `GPaco`. -/
@[expose] def reactiveRefinesMono {Ev Ans Wit R S : Type}
    (step : S → BiCTreeF Ev Ans Wit R S) : MonoRel S where
  fn RelS s₁ s₂ := BiCTreeRefinesStep RelS (step s₁) (step s₂)
  mono hLe _ _ h := biCTreeRefinesStep_mono hLe h

/-- **Fuel-Free Coinductive `GPaco` Refinement (`CoindRefinesBiCTree`):**
Relates two `ReactiveBiCTree` processes over arbitrary heterogeneous state spaces `(S₁, S₂)` by
lifting both into `Sum S₁ S₂` and taking `gpaco (reactiveRefinesMono ...) Rel.bot Rel.bot` (`0` fuel!). -/
@[expose] def sumStep {Ev Ans Wit R S₁ S₂ : Type}
    (step₁ : S₁ → BiCTreeF Ev Ans Wit R S₁)
    (step₂ : S₂ → BiCTreeF Ev Ans Wit R S₂) :
    Sum S₁ S₂ → BiCTreeF Ev Ans Wit R (Sum S₁ S₂)
  | .inl s₁ =>
    match step₁ s₁ with
    | .ret v         => .ret v
    | .tau n         => .tau (.inl n)
    | .visOut ev k   => .visOut ev (fun a => .inl (k a))
    | .visIn a k     => .visIn a (fun ev => .inl (k ev))
    | .brDem m k     => .brDem m (fun i => .inl (k i))
    | .brAng k       => .brAng (fun w => .inl (k w))
    | .coinAlloc m k => .coinAlloc m (fun c => .inl (k c))
  | .inr s₂ =>
    match step₂ s₂ with
    | .ret v         => .ret v
    | .tau n         => .tau (.inr n)
    | .visOut ev k   => .visOut ev (fun a => .inr (k a))
    | .visIn a k     => .visIn a (fun ev => .inr (k ev))
    | .brDem m k     => .brDem m (fun i => .inr (k i))
    | .brAng k       => .brAng (fun w => .inr (k w))
    | .coinAlloc m k => .coinAlloc m (fun c => .inr (k c))

@[expose] def CoindRefinesBiCTree {Ev Ans Wit R S₁ S₂ : Type}
    (P₁ : ReactiveBiCTree Ev Ans Wit R S₁)
    (P₂ : ReactiveBiCTree Ev Ans Wit R S₂) : Prop :=
  gpaco (reactiveRefinesMono (sumStep P₁.step P₂.step)) Rel.bot Rel.bot
    (.inl P₁.init) (.inr P₂.init)

/-- A seed can close after two steps even when it is not itself a simulation.
The inner step can use the seed under the guard. The outer step can then
use that accumulated derivation, and accumulation discharges the extra guard. -/
theorem gpaco_two_steps {α : Type} (F : MonoRel α) (seed : Rel α)
    (cycle : Rel.le seed (F.fn (F.fn seed))) : Rel.le seed F.gfp := by
  have inner : Rel.le (F.fn seed) (gpaco F Rel.bot seed) := by
    intro x y h
    left
    refine paco_fold F _ x y ?_
    exact F.mono (R := seed) (fun _ _ hs => Or.inr (Or.inr hs)) x y h
  have outer : Rel.le seed (gpaco F Rel.bot (gupaco F Rel.bot seed)) := by
    intro x y h
    left
    refine paco_fold F _ x y ?_
    exact F.mono (R := F.fn seed) (fun a b hs => Or.inr (Or.inr (Or.inl (inner a b hs))))
      x y (cycle x y h)
  have accumulated := Rel.le_trans outer (gpaco_acc F Rel.bot seed)
  -- Each use of the seed is now justified by a guarded derivation.
  have closed : Rel.le (gpaco F Rel.bot seed) (F.fn (gpaco F Rel.bot seed)) := by
    intro x y h
    rcases h with hp | hf
    · refine F.mono ?_ x y (paco_unfold F (Rel.union Rel.bot seed) x y hp)
      intro a b hab
      rcases hab with hstep | hf | hs
      · exact Or.inl hstep
      · exact False.elim hf
      · exact accumulated a b hs
    · exact False.elim hf
  exact Rel.le_trans accumulated (F.le_gfp closed)

/-- Two encodings of the same server. The initial phase adds one to a
request and the other phase adds two, then the cycle starts again. -/
@[expose] def alternatingServer (initial : Bool) : ReactiveBiCTree Nat Nat Unit Unit Bool where
  init := initial
  step phase := .visIn (fun n => if phase == initial then n + 1 else n + 2) (fun _ => !phase)

@[expose] def alternatingSeed (initial : Bool) : Rel (Sum Bool Bool) :=
  fun x y => x = .inl initial ∧ y = .inr (!initial)

/-- The singleton seed really is nonempty and fails the one-step test.
Both continuations leave it after any first request. -/
theorem alternatingSeed_not_closed :
    alternatingSeed false (.inl false) (.inr true) ∧
    ¬ Rel.le (alternatingSeed false)
      ((reactiveRefinesMono (sumStep (alternatingServer false).step
        (alternatingServer true).step)).fn (alternatingSeed false)) := by
  refine ⟨⟨rfl, rfl⟩, ?_⟩
  intro closed
  have h := closed (.inl false) (.inr true) ⟨rfl, rfl⟩
  change BiCTreeRefinesStep (Ev := Nat) (Ans := Nat) (R := Unit) (Wit := Unit)
    (alternatingSeed false) (.visIn Nat.succ (fun _ => .inl true))
      (.visIn Nat.succ (fun _ => .inr false)) at h
  cases h with
  | visIn _ next => cases (next 0).1

/-- Changing the bit convention preserves every request and reply in
both directions. After two requests we can use the initial pair again. -/
theorem alternatingServer_refines (initial : Bool) :
    CoindRefinesBiCTree (alternatingServer initial) (alternatingServer (!initial)) := by
  unfold CoindRefinesBiCTree
  rw [gpaco_init]
  refine gpaco_two_steps _ (alternatingSeed initial) ?_ _ _ ⟨rfl, rfl⟩
  rintro _ _ ⟨rfl, rfl⟩
  cases initial <;>
    exact BiCTreeRefinesStep.visIn (fun _ => rfl) (fun _ =>
      BiCTreeRefinesStep.visIn (fun _ => rfl) (fun _ => ⟨rfl, rfl⟩))

/-- Heterogeneous simulation rule into `CoindRefinesBiCTree` powered directly by `gpaco_coind`. -/
theorem coindRefinesBiCTree_of_sim {Ev Ans Wit R S₁ S₂ : Type}
    (P₁ : ReactiveBiCTree Ev Ans Wit R S₁)
    (P₂ : ReactiveBiCTree Ev Ans Wit R S₂)
    (Sim : S₁ → S₂ → Prop)
    (hSimStep : ∀ s₁ s₂, Sim s₁ s₂ → BiCTreeRefinesStep Sim (P₁.step s₁) (P₂.step s₂))
    (hInit : Sim P₁.init P₂.init) :
    CoindRefinesBiCTree P₁ P₂ := by
  let Rsum : Rel (Sum S₁ S₂) := fun x y =>
    match x, y with
    | .inl s₁, .inr s₂ => Sim s₁ s₂
    | _, _ => False
  refine gpaco_coind (reactiveRefinesMono (sumStep P₁.step P₂.step)) Rsum Rel.bot Rel.bot
    (fun x y hxy => ?_) hInit
  cases x with
  | inr _ => exact False.elim hxy
  | inl s₁ =>
    cases y with
    | inl _ => exact False.elim hxy
    | inr s₂ =>
      left
      change BiCTreeRefinesStep _ (sumStep P₁.step P₂.step (.inl s₁))
        (sumStep P₁.step P₂.step (.inr s₂))
      have hSt := hSimStep s₁ s₂ hxy
      dsimp only [sumStep]
      generalize P₁.step s₁ = u₁ at hSt ⊢
      generalize P₂.step s₂ = u₂ at hSt ⊢
      cases hSt with
      | ret v => exact .ret v
      | tau h => exact .tau (Or.inl h)
      | visOut ev hk => exact .visOut ev (fun a => Or.inl (hk a))
      | visIn ha hk => exact .visIn ha (fun ev => Or.inl (hk ev))
      | brDem cm hk => exact .brDem cm (fun i => Or.inl (hk i))
      | brAng wm hk => exact .brAng wm (fun w => Or.inl (hk w))
      | coinAlloc m hk => exact .coinAlloc m (fun c => Or.inl (hk c))

private theorem sumStep_inv {Ev Ans Wit R S₁ S₂ : Type}
    (step₁ : S₁ → BiCTreeF Ev Ans Wit R S₁)
    (step₂ : S₂ → BiCTreeF Ev Ans Wit R S₂)
    (RelSum : Rel (Sum S₁ S₂)) (s₁ : S₁) (s₂ : S₂)
    (h : BiCTreeRefinesStep RelSum (sumStep step₁ step₂ (.inl s₁))
           (sumStep step₁ step₂ (.inr s₂))) :
    BiCTreeRefinesStep (fun a b => RelSum (.inl a) (.inr b)) (step₁ s₁) (step₂ s₂) := by
  dsimp only [sumStep] at h
  cases h1 : step₁ s₁ <;> cases h2 : step₂ s₂ <;> rw [h1, h2] at h <;>
    (cases h <;> first
      | exact .ret _
      | exact .tau ‹_›
      | exact .visOut _ ‹_›
      | exact .visIn ‹_› ‹_›
      | exact .brDem _ ‹_›
      | exact .brAng _ ‹_›
      | exact .coinAlloc _ ‹_›)

/-- Unpack any `CoindRefinesBiCTree P₁ P₂` into an explicit fuel-free bisimulation relation `Sim`. -/
theorem coindRefinesBiCTree_to_sim {Ev Ans Wit R S₁ S₂ : Type}
    {P₁ : ReactiveBiCTree Ev Ans Wit R S₁}
    {P₂ : ReactiveBiCTree Ev Ans Wit R S₂}
    (hCo : CoindRefinesBiCTree P₁ P₂) :
    ∃ Sim : S₁ → S₂ → Prop,
      Sim P₁.init P₂.init ∧
      ∀ s₁ s₂, Sim s₁ s₂ → BiCTreeRefinesStep Sim (P₁.step s₁) (P₂.step s₂) := by
  let F := reactiveRefinesMono (sumStep P₁.step P₂.step)
  have hGfp : F.gfp (.inl P₁.init) (.inr P₂.init) := by
    have hEq := gpaco_init F
    unfold CoindRefinesBiCTree at hCo
    rwa [hEq] at hCo
  refine ⟨fun s₁ s₂ => F.gfp (.inl s₁) (.inr s₂), hGfp, ?_⟩
  intro s₁ s₂ hS
  have hUnf := F.gfp_unfold (.inl s₁) (.inr s₂) hS
  exact sumStep_inv P₁.step P₂.step F.gfp s₁ s₂ hUnf

/-- **Reflexivity of Fuel-Free `CoindRefinesBiCTree` (`coindRefinesBiCTree_refl`).** -/
theorem coindRefinesBiCTree_refl {Ev Ans Wit R S : Type}
    (P : ReactiveBiCTree Ev Ans Wit R S) :
    CoindRefinesBiCTree P P := by
  refine coindRefinesBiCTree_of_sim P P (fun s₁ s₂ => s₁ = s₂) ?_ rfl
  intro s _ rfl
  cases P.step s with
  | ret v => exact .ret v
  | tau n => exact .tau rfl
  | visOut ev k => exact .visOut ev (fun _ => rfl)
  | visIn a k => exact .visIn (fun _ => rfl) (fun _ => rfl)
  | brDem m k => exact .brDem id (fun _ => rfl)
  | brAng k => exact .brAng id (fun _ => rfl)
  | coinAlloc m k => exact .coinAlloc m (fun _ => rfl)

/-- **Transitivity of Fuel-Free `CoindRefinesBiCTree` (`coindRefinesBiCTree_trans`).** -/
theorem coindRefinesBiCTree_trans {Ev Ans Wit R S₁ S₂ S₃ : Type}
    {P₁ : ReactiveBiCTree Ev Ans Wit R S₁}
    {P₂ : ReactiveBiCTree Ev Ans Wit R S₂}
    {P₃ : ReactiveBiCTree Ev Ans Wit R S₃}
    (h₁₂ : CoindRefinesBiCTree P₁ P₂)
    (h₂₃ : CoindRefinesBiCTree P₂ P₃) :
    CoindRefinesBiCTree P₁ P₃ := by
  obtain ⟨Sim₁₂, hInit₁₂, hStep₁₂⟩ := coindRefinesBiCTree_to_sim h₁₂
  obtain ⟨Sim₂₃, hInit₂₃, hStep₂₃⟩ := coindRefinesBiCTree_to_sim h₂₃
  refine coindRefinesBiCTree_of_sim P₁ P₃
    (fun s₁ s₃ => ∃ s₂, Sim₁₂ s₁ s₂ ∧ Sim₂₃ s₂ s₃)
    ?_ ⟨P₂.init, hInit₁₂, hInit₂₃⟩
  rintro s₁ s₃ ⟨s₂, h12, h23⟩
  have u12 := hStep₁₂ s₁ s₂ h12
  have u23 := hStep₂₃ s₂ s₃ h23
  generalize P₁.step s₁ = a at u12 ⊢
  generalize P₂.step s₂ = b at u12 u23
  generalize P₃.step s₃ = c at u23 ⊢
  cases u12 with
  | ret v =>
    cases u23
    exact .ret v
  | tau hL =>
    cases u23 with
    | tau hR => exact .tau ⟨_, hL, hR⟩
  | visOut ev hkL =>
    cases u23 with
    | visOut _ hkR => exact .visOut ev (fun a => ⟨_, hkL a, hkR a⟩)
  | visIn haL hkL =>
    cases u23 with
    | visIn haR hkR => exact .visIn (fun ev => (haL ev).trans (haR ev)) (fun ev => ⟨_, hkL ev, hkR ev⟩)
  | brDem cmL hkL =>
    cases u23 with
    | brDem cmR hkR => exact .brDem (fun i => cmR (cmL i)) (fun i => ⟨_, hkL i, hkR (cmL i)⟩)
  | brAng wmL hkL =>
    cases u23 with
    | brAng wmR hkR => exact .brAng (fun w => wmL (wmR w)) (fun w => ⟨_, hkL (wmR w), hkR w⟩)
  | coinAlloc m hkL =>
    cases u23 with
    | coinAlloc _ hkR => exact .coinAlloc m (fun c => ⟨_, hkL c, hkR c⟩)

/-- **Fuel-Free Polarized Horizontal Cut (`linkReactiveBiCTree`):**
Links a reactive client `ReactiveBiCTree Ev Ans Wit R S_c` against an infinite reactive server
`ReactiveBiCTree Ev Ans Wit Unit S_s` over product state `S_c × S_s` with **zero `Nat` fuel**
and **zero `.outOfFuel` truncation**! -/
@[expose] def linkReactiveBiCTree {Ev Ans Wit R S_c S_s : Type}
    (client : ReactiveBiCTree Ev Ans Wit R S_c)
    (server : ReactiveBiCTree Ev Ans Wit Unit S_s) :
    ReactiveBiCTree Ev Ans Wit R (S_c × S_s) where
  init := (client.init, server.init)
  step := fun (sc, ss) =>
    match client.step sc with
    | .ret v         => .ret v
    | .tau cNext     => .tau (cNext, ss)
    | .brDem n k     => .brDem n (fun i => (k i, ss))
    | .brAng k       => .brAng (fun w => (k w, ss))
    | .coinAlloc m k => .coinAlloc m (fun c => (k c, ss))
    | .visIn a k     => .visIn a (fun ev => (k ev, ss))
    | .visOut ev k   =>
      match server.step ss with
      | .visIn srvAns srvCont =>
        .tau (k (srvAns ev), srvCont ev)
      | .tau sNext =>
        .tau (sc, sNext)
      | .brDem n f =>
        .brDem n (fun i => (sc, f i))
      | .brAng f =>
        .brAng (fun w => (sc, f w))
      | .coinAlloc n f =>
        .coinAlloc n (fun c => (sc, f c))
      | .ret _ | .visOut _ _ =>
        .visOut ev (fun a => (k a, ss))

/-- **Fuel-Free Horizontal Cut Congruence (`linkReactiveBiCTree_congr`):**
Proves via `GPaco` coinduction that `linkReactiveBiCTree` preserves `CoindRefinesBiCTree` across
infinite reactive client/server loops with **zero fuel truncation**! -/
theorem linkReactiveBiCTree_congr {Ev Ans Wit R Sc₁ Sc₂ Ss₁ Ss₂ : Type}
    {c₁ : ReactiveBiCTree Ev Ans Wit R Sc₁}
    {c₂ : ReactiveBiCTree Ev Ans Wit R Sc₂}
    {s₁ : ReactiveBiCTree Ev Ans Wit Unit Ss₁}
    {s₂ : ReactiveBiCTree Ev Ans Wit Unit Ss₂}
    (hC : CoindRefinesBiCTree c₁ c₂)
    (hS : CoindRefinesBiCTree s₁ s₂) :
    CoindRefinesBiCTree (linkReactiveBiCTree c₁ s₁) (linkReactiveBiCTree c₂ s₂) := by
  obtain ⟨SimC, hInitC, hStepC⟩ := coindRefinesBiCTree_to_sim hC
  obtain ⟨SimS, hInitS, hStepS⟩ := coindRefinesBiCTree_to_sim hS
  refine coindRefinesBiCTree_of_sim
    (linkReactiveBiCTree c₁ s₁) (linkReactiveBiCTree c₂ s₂)
    (fun p₁ p₂ => SimC p₁.1 p₂.1 ∧ SimS p₁.2 p₂.2)
    ?_ ⟨hInitC, hInitS⟩
  rintro ⟨sc₁, ss₁⟩ ⟨sc₂, ss₂⟩ ⟨hc, hs⟩
  have uc := hStepC sc₁ sc₂ hc
  have us := hStepS ss₁ ss₂ hs
  dsimp only [linkReactiveBiCTree]
  generalize c₁.step sc₁ = uC₁ at uc ⊢
  generalize c₂.step sc₂ = uC₂ at uc ⊢
  cases uc with
  | ret v => exact .ret v
  | tau hNext => exact .tau ⟨hNext, hs⟩
  | brDem cm hk => exact .brDem cm (fun i => ⟨hk i, hs⟩)
  | brAng wm hk => exact .brAng wm (fun w => ⟨hk w, hs⟩)
  | coinAlloc m hk => exact .coinAlloc m (fun c => ⟨hk c, hs⟩)
  | visIn ha hk => exact .visIn ha (fun ev => ⟨hk ev, hs⟩)
  | visOut ev hk =>
    generalize s₁.step ss₁ = uS₁ at us ⊢
    generalize s₂.step ss₂ = uS₂ at us ⊢
    cases us with
    | visIn hSrvAns hSrvCont =>
      dsimp only
      rw [hSrvAns ev]
      exact .tau ⟨hk _, hSrvCont ev⟩
    | tau hSrvNext => exact .tau ⟨hc, hSrvNext⟩
    | brDem srvMap hSrvBr => exact .brDem srvMap (fun i => ⟨hc, hSrvBr i⟩)
    | brAng srvWMap hSrvBr => exact .brAng srvWMap (fun w => ⟨hc, hSrvBr w⟩)
    | coinAlloc srvN hSrvCoins => exact .coinAlloc srvN (fun c => ⟨hc, hSrvCoins c⟩)
    | ret _ => exact .visOut ev (fun a => ⟨hk a, hs⟩)
    | visOut _ _ => exact .visOut ev (fun a => ⟨hk a, hs⟩)

private theorem linkReactive_agrees_aux {Ev Ans Wit R S_c S_s : Type}
    (client : ReactiveBiCTree Ev Ans Wit R S_c)
    (server : ReactiveBiCTree Ev Ans Wit Unit S_s) :
    (r : Nat) → {cDepth sDepth : Nat} →
    r ≤ cDepth → r ≤ sDepth →
    (sc : S_c) → (ss : S_s) →
    approxBiCTree (linkReactiveBiCTree client server).step r (sc, ss) =
      linkBiCTree r (approxBiCTree client.step cDepth sc) (approxBiCTree server.step sDepth ss)
  | 0, _, _, _, _, _, _ => rfl
  | r + 1, cDepth, sDepth, hCLe, hSLe, sc, ss => by
    cases cDepth with
    | zero => exact False.elim (Nat.not_succ_le_zero r hCLe)
    | succ c' =>
      cases sDepth with
      | zero => exact False.elim (Nat.not_succ_le_zero r hSLe)
      | succ s' =>
        have hrc : r ≤ c' := Nat.le_of_succ_le_succ hCLe
        have hrs : r ≤ s' := Nat.le_of_succ_le_succ hSLe
        have hrc1 : r ≤ c' + 1 := Nat.le_succ_of_le hrc
        have hrs1 : r ≤ s' + 1 := Nat.le_succ_of_le hrs
        dsimp only [approxBiCTree, expandBiCTree, linkReactiveBiCTree]
        cases hCl : client.step sc with
        | ret v => rfl
        | tau cNext =>
          dsimp only [linkBiCTree]
          exact congrArg BiCTree.tau
            (linkReactive_agrees_aux client server r hrc hrs1 cNext ss)
        | brDem ar k =>
          dsimp only [linkBiCTree]
          exact congrArg (BiCTree.brDem ar) (funext fun i =>
            linkReactive_agrees_aux client server r hrc hrs1 (k i) ss)
        | brAng k =>
          dsimp only [linkBiCTree]
          exact congrArg BiCTree.brAng (funext fun w =>
            linkReactive_agrees_aux client server r hrc hrs1 (k w) ss)
        | coinAlloc s k =>
          dsimp only [linkBiCTree]
          exact congrArg (BiCTree.coinAlloc s) (funext fun c =>
            linkReactive_agrees_aux client server r hrc hrs1 (k c) ss)
        | visIn a k =>
          dsimp only [linkBiCTree]
          exact congrArg (BiCTree.visIn a) (funext fun ev =>
            linkReactive_agrees_aux client server r hrc hrs1 (k ev) ss)
        | visOut ev k =>
          dsimp only [linkBiCTree]
          cases hSr : server.step ss with
          | visIn srvAns srvCont =>
            dsimp only
            exact congrArg BiCTree.tau
              (linkReactive_agrees_aux client server r hrc hrs (k (srvAns ev)) (srvCont ev))
          | tau sNext =>
            dsimp only
            have ih := linkReactive_agrees_aux client server r hrc1 hrs sc sNext
            dsimp only [approxBiCTree, expandBiCTree] at ih
            rw [hCl] at ih
            exact congrArg BiCTree.tau ih
          | brDem ar f =>
            dsimp only
            exact congrArg (BiCTree.brDem ar) (funext fun i => by
              have ih := linkReactive_agrees_aux client server r hrc1 hrs sc (f i)
              dsimp only [approxBiCTree, expandBiCTree] at ih
              rw [hCl] at ih
              exact ih)
          | brAng f =>
            dsimp only
            exact congrArg BiCTree.brAng (funext fun w => by
              have ih := linkReactive_agrees_aux client server r hrc1 hrs sc (f w)
              dsimp only [approxBiCTree, expandBiCTree] at ih
              rw [hCl] at ih
              exact ih)
          | coinAlloc s f =>
            dsimp only
            exact congrArg (BiCTree.coinAlloc s) (funext fun c => by
              have ih := linkReactive_agrees_aux client server r hrc1 hrs sc (f c)
              dsimp only [approxBiCTree, expandBiCTree] at ih
              rw [hCl] at ih
              exact ih)
          | ret _ | visOut _ _ =>
            dsimp only
            exact congrArg (BiCTree.visOut ev) (funext fun a => by
              have ih := linkReactive_agrees_aux client server r hrc hrs1 (k a) ss
              dsimp only [approxBiCTree, expandBiCTree] at ih
              rw [hSr] at ih
              exact ih)

/-- **Exact Agreement Between Fuel-Free `linkReactiveBiCTree` and Horizon-`n` `Aurora.Link.linkBiCTree`
(`linkReactive_agrees_with_linkBiCTree`):**
At every clock horizon `n : Nat`, the `n`-tick unfolding of `linkReactiveBiCTree client server`
is **identically equal** to `Aurora.Link.linkBiCTree n (approx client n) (approx server n)`
(and refines `Aurora.Link.RefinesBiCTree` at every horizon `n`)! -/
theorem linkReactive_agrees_with_linkBiCTree {Ev Ans Wit R S_c S_s : Type}
    (client : ReactiveBiCTree Ev Ans Wit R S_c)
    (server : ReactiveBiCTree Ev Ans Wit Unit S_s) :
    ∀ (n : Nat) (sc : S_c) (ss : S_s),
      approxBiCTree (linkReactiveBiCTree client server).step n (sc, ss) =
        linkBiCTree n (approxBiCTree client.step n sc) (approxBiCTree server.step n ss) :=
  fun n sc ss => linkReactive_agrees_aux client server n (Nat.le_refl n) (Nat.le_refl n) sc ss

/-- At every horizon the guarded solution for the linked machine agrees
with the finite linker on separate observations of client and server. -/
theorem biCTree_gfix_link {Ev Ans Wit R Sc Ss : Type}
    (client : ReactiveBiCTree Ev Ans Wit R Sc) (server : ReactiveBiCTree Ev Ans Wit Unit Ss)
    (n : Nat) :
    (gfix (biCTreeContractiveMap (linkReactiveBiCTree client server).step)).atStage n
      (client.init, server.init) =
    linkBiCTree n ((toClockedBiCTree client).atStage n) ((toClockedBiCTree server).atStage n) := by
  rw [biCTree_gfix_atStage]
  exact linkReactive_agrees_with_linkBiCTree client server n client.init server.init

/-- Every `CoindRefinesBiCTree P₁ P₂` induces `Aurora.Link.RefinesBiCTree` at **all** clock horizons `n`. -/
theorem coindRefinesBiCTree_implies_refinesAtAllHorizons {Ev Ans Wit R S₁ S₂ : Type}
    {P₁ : ReactiveBiCTree Ev Ans Wit R S₁}
    {P₂ : ReactiveBiCTree Ev Ans Wit R S₂}
    (hCo : CoindRefinesBiCTree P₁ P₂) :
    ∀ n : Nat,
      RefinesBiCTree ((toClockedBiCTree P₁).atStage n) ((toClockedBiCTree P₂).atStage n) := by
  obtain ⟨Sim, hInit, hStep⟩ := coindRefinesBiCTree_to_sim hCo
  have hGen : ∀ (n : Nat) (s₁ : S₁) (s₂ : S₂), Sim s₁ s₂ →
      RefinesBiCTree (approxBiCTree P₁.step n s₁) (approxBiCTree P₂.step n s₂) := by
    intro n
    induction n with
    | zero => intro _ _ _; exact .outOfFuel
    | succ m ih =>
      intro s₁ s₂ hS
      have hSt := hStep s₁ s₂ hS
      dsimp only [approxBiCTree, expandBiCTree]
      generalize P₁.step s₁ = u₁ at hSt ⊢
      generalize P₂.step s₂ = u₂ at hSt ⊢
      cases hSt with
      | ret v => exact .ret v
      | tau hN => exact .tau (ih _ _ hN)
      | visOut ev hk => exact .visOut ev (fun a => ih _ _ (hk a))
      | visIn ha hk => exact .visIn ha (fun ev => ih _ _ (hk ev))
      | brDem cm hk => exact .brDem cm (fun i => ih _ _ (hk i))
      | brAng wm hk => exact .brAng wm (fun w => ih _ _ (hk w))
      | coinAlloc s hk => exact .coinAlloc s (fun c => ih _ _ (hk c))
  exact fun n => hGen n P₁.init P₂.init hInit

end Aurora.Core.GuardedClock

end
