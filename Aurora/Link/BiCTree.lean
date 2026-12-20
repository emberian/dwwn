module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

/-! # Choice trees and the deterministic tape interpreter -/

public section
namespace Aurora.Link

/-- Constructive Mode-`K` Bipolar Choice Tree (`0 Classical.choice`, `0 Axiom K`, explicit
`.outOfFuel` constructor so `linkBiCTree 0` NEVER silently drops the server). -/
inductive BiCTree (Ev Ans Wit R : Type) where
  | ret       (v : R)
  | outOfFuel
  | tau       (next : BiCTree Ev Ans Wit R)
  | visOut    (ev : Ev) (k : Ans → BiCTree Ev Ans Wit R)
  | visIn     (ansOf : Ev → Ans) (contOf : Ev → BiCTree Ev Ans Wit R)
  | brDem     (arity : Nat) (k : Fin (arity + 1) → BiCTree Ev Ans Wit R)
  | brAng     (k : Wit → BiCTree Ev Ans Wit R)
  | coinAlloc (sides : Nat) (k : Fin (sides + 1) → BiCTree Ev Ans Wit R)

/-- Interpret an incoming tape seed at the current arity. -/
@[expose] def BiCTree.seedIndex (n raw : Nat) : Fin (n + 1) :=
  ⟨raw % (n + 1), Nat.mod_lt _ (Nat.zero_lt_succ _)⟩

theorem BiCTree.seedIndex_val {n : Nat} (i : Fin (n + 1)) :
    seedIndex n i.val = i := by
  apply Fin.ext
  obtain ⟨raw, h⟩ := i
  cases raw with
  | zero => rfl
  | succ k =>
    change Nat.mod (k + 1) (n + 1) = k + 1
    exact ite_eq_right (Nat.not_le_of_gt h)

/-- Deterministic VOPR seeded fault-and-coin runner for closed `BiCTree` processes. -/
@[expose] def execVoprBiCTree {Ev Ans Wit R : Type}
    (envOracle : Ev → Ans) (defaultWit : Wit) :
    List Nat → BiCTree Ev Ans Wit R → Option R
  | _, .ret v => some v
  | _, .outOfFuel => none
  | [], .tau next => execVoprBiCTree envOracle defaultWit [] next
  | _ :: rest, .tau next => execVoprBiCTree envOracle defaultWit rest next
  | tape, .visOut ev k => execVoprBiCTree envOracle defaultWit tape (k (envOracle ev))
  | _, .visIn _ _ => none
  | [], .brDem _ k => execVoprBiCTree envOracle defaultWit [] (k ⟨0, Nat.zero_lt_succ _⟩)
  | seed :: rest, .brDem arity k =>
    let idx : Fin (arity + 1) := BiCTree.seedIndex arity seed
    execVoprBiCTree envOracle defaultWit rest (k idx)
  | tape, .brAng k => execVoprBiCTree envOracle defaultWit tape (k defaultWit)
  | [], .coinAlloc _ k => execVoprBiCTree envOracle defaultWit [] (k ⟨0, Nat.zero_lt_succ _⟩)
  | seed :: rest, .coinAlloc sides k =>
    let idx : Fin (sides + 1) := BiCTree.seedIndex sides seed
    execVoprBiCTree envOracle defaultWit rest (k idx)

/-- Constructive demonic/angelic `BiCTree` refinement (`impl ≼_bict spec`). -/
inductive RefinesBiCTree {Ev Ans Wit R : Type} :
    BiCTree Ev Ans Wit R → BiCTree Ev Ans Wit R → Prop where
  | ret (v : R) :
      RefinesBiCTree (.ret v) (.ret v)
  | outOfFuel :
      RefinesBiCTree .outOfFuel .outOfFuel
  | tau {t₁ t₂ : BiCTree Ev Ans Wit R} :
      RefinesBiCTree t₁ t₂ →
      RefinesBiCTree (.tau t₁) (.tau t₂)
  | visOut (ev : Ev) {k₁ k₂ : Ans → BiCTree Ev Ans Wit R} :
      (∀ a : Ans, RefinesBiCTree (k₁ a) (k₂ a)) →
      RefinesBiCTree (.visOut ev k₁) (.visOut ev k₂)
  | visIn {a₁ a₂ : Ev → Ans} {k₁ k₂ : Ev → BiCTree Ev Ans Wit R} :
      (∀ ev : Ev, a₁ ev = a₂ ev) →
      (∀ ev : Ev, RefinesBiCTree (k₁ ev) (k₂ ev)) →
      RefinesBiCTree (.visIn a₁ k₁) (.visIn a₂ k₂)
  | brDem {n₁ n₂ : Nat} {k₁ : Fin (n₁ + 1) → BiCTree Ev Ans Wit R}
      {k₂ : Fin (n₂ + 1) → BiCTree Ev Ans Wit R}
      (choiceMap : Fin (n₁ + 1) → Fin (n₂ + 1)) :
      (∀ i : Fin (n₁ + 1), RefinesBiCTree (k₁ i) (k₂ (choiceMap i))) →
      RefinesBiCTree (.brDem n₁ k₁) (.brDem n₂ k₂)
  | brAng {k₁ k₂ : Wit → BiCTree Ev Ans Wit R}
      (witMap : Wit → Wit) :
      (∀ w₂ : Wit, RefinesBiCTree (k₁ (witMap w₂)) (k₂ w₂)) →
      RefinesBiCTree (.brAng k₁) (.brAng k₂)
  | coinAlloc (s : Nat) {k₁ k₂ : Fin (s + 1) → BiCTree Ev Ans Wit R} :
      (∀ c : Fin (s + 1), RefinesBiCTree (k₁ c) (k₂ c)) →
      RefinesBiCTree (.coinAlloc s k₁) (.coinAlloc s k₂)

theorem refinesBiCTree_refl {Ev Ans Wit R : Type} :
    (t : BiCTree Ev Ans Wit R) → RefinesBiCTree t t
  | .ret v => .ret v
  | .outOfFuel => .outOfFuel
  | .tau next => .tau (refinesBiCTree_refl next)
  | .visOut ev k => .visOut ev (fun a => refinesBiCTree_refl (k a))
  | .visIn _ k => .visIn (fun _ => rfl) (fun ev => refinesBiCTree_refl (k ev))
  | .brDem _ k => .brDem id (fun i => refinesBiCTree_refl (k i))
  | .brAng k => .brAng id (fun w => refinesBiCTree_refl (k w))
  | .coinAlloc s k => .coinAlloc s (fun c => refinesBiCTree_refl (k c))

theorem refinesBiCTree_trans {Ev Ans Wit R : Type}
    {t₁ t₂ t₃ : BiCTree Ev Ans Wit R}
    (h₁₂ : RefinesBiCTree t₁ t₂) :
    RefinesBiCTree t₂ t₃ → RefinesBiCTree t₁ t₃ := by
  induction h₁₂ generalizing t₃ with
  | ret _ =>
    intro h₂₃; exact h₂₃
  | outOfFuel =>
    intro h₂₃; exact h₂₃
  | tau _ ih =>
    intro h₂₃
    cases h₂₃ with
    | tau hNext => exact .tau (ih hNext)
  | visOut ev _ ih =>
    intro h₂₃
    cases h₂₃ with
    | visOut _ hNext => exact .visOut ev (fun a => ih a (hNext a))
  | visIn hAns₁₂ _ ih =>
    intro h₂₃
    cases h₂₃ with
    | visIn hAns₂₃ hCont₂₃ =>
      exact .visIn (fun ev => (hAns₁₂ ev).trans (hAns₂₃ ev)) (fun ev => ih ev (hCont₂₃ ev))
  | brDem cMap₁₂ _ ih =>
    intro h₂₃
    cases h₂₃ with
    | brDem cMap₂₃ hNext₂₃ =>
      exact .brDem (fun i => cMap₂₃ (cMap₁₂ i)) (fun i => ih i (hNext₂₃ (cMap₁₂ i)))
  | brAng wMap₁₂ _ ih =>
    intro h₂₃
    cases h₂₃ with
    | brAng wMap₂₃ hNext₂₃ =>
      exact .brAng (fun w₃ => wMap₁₂ (wMap₂₃ w₃)) (fun w₃ => ih (wMap₂₃ w₃) (hNext₂₃ w₃))
  | coinAlloc s _ ih =>
    intro h₂₃
    cases h₂₃ with
    | coinAlloc _ hNext => exact .coinAlloc s (fun c => ih c (hNext c))

/-- Inputs to a simulation strategy come from the common public execution path.
A demonic step records the raw tape seed before reducing it modulo the arity. An angelic step
records the specification's witness. Neither record contains the secret. -/
inductive BiCMove (Ev Ans Wit : Type) where
  | tau
  | visOut (ev : Ev) (reply : Ans)
  | visIn (ev : Ev) (reply : Ans)
  | dem (raw : Nat)
  | ang (w : Wit)
  | coin (index : Nat)

structure BiCPolicy (Ev Ans Wit : Type) where
  choiceMap : List (BiCMove Ev Ans Wit) → Nat → Nat
  witMap : List (BiCMove Ev Ans Wit) → Wit → Wit

/-- Use a common seed for equal observed paths and input choices. In particular,
the implementation cannot signal its secret by varying its own branch arity. -/
@[expose] def BiCPolicy.pick {Ev Ans Wit : Type} (p : BiCPolicy Ev Ans Wit)
    (path : List (BiCMove Ev Ans Wit)) (n raw : Nat) : Fin (n + 1) :=
  BiCTree.seedIndex n (p.choiceMap path raw)

/-- A refinement with *fixed* choices on every prefix, in reverse path order. -/
inductive RefinesBiCTreeBy {Ev Ans Wit R : Type} (p : BiCPolicy Ev Ans Wit) :
    List (BiCMove Ev Ans Wit) → BiCTree Ev Ans Wit R → BiCTree Ev Ans Wit R → Prop where
  | ret {path} (v : R) : RefinesBiCTreeBy p path (.ret v) (.ret v)
  | outOfFuel {path} : RefinesBiCTreeBy p path .outOfFuel .outOfFuel
  | tau {path t u} :
      RefinesBiCTreeBy p (.tau :: path) t u →
      RefinesBiCTreeBy p path (.tau t) (.tau u)
  | visOut {path k l} (ev : Ev) :
      (∀ a, RefinesBiCTreeBy p (.visOut ev a :: path) (k a) (l a)) →
      RefinesBiCTreeBy p path (.visOut ev k) (.visOut ev l)
  | visIn {path a b k l} :
      (∀ ev, a ev = b ev) →
      (∀ ev, RefinesBiCTreeBy p (.visIn ev (b ev) :: path) (k ev) (l ev)) →
      RefinesBiCTreeBy p path (.visIn a k) (.visIn b l)
  | brDem {path m n} {k : Fin (m + 1) → BiCTree Ev Ans Wit R}
      {l : Fin (n + 1) → BiCTree Ev Ans Wit R} :
      (∀ raw, RefinesBiCTreeBy p (.dem raw :: path)
        (k (BiCTree.seedIndex m raw)) (l (p.pick path n raw))) →
      RefinesBiCTreeBy p path (.brDem m k) (.brDem n l)
  | brAng {path k l} :
      (∀ w, RefinesBiCTreeBy p (.ang w :: path) (k (p.witMap path w)) (l w)) →
      RefinesBiCTreeBy p path (.brAng k) (.brAng l)
  | coinAlloc {path s} {k l : Fin (s + 1) → BiCTree Ev Ans Wit R} :
      (∀ i, RefinesBiCTreeBy p (.coin i.val :: path) (k i) (l i)) →
      RefinesBiCTreeBy p path (.coinAlloc s k) (.coinAlloc s l)

/-- Forgetting strategy uniformity recovers ordinary refinement for composition. -/
theorem RefinesBiCTreeBy.forget {Ev Ans Wit R : Type} {p : BiCPolicy Ev Ans Wit}
    {path} {t u : BiCTree Ev Ans Wit R} (h : RefinesBiCTreeBy p path t u) :
    RefinesBiCTree t u := by
  induction h with
  | ret v => exact .ret v
  | outOfFuel => exact .outOfFuel
  | tau _ ih => exact .tau ih
  | visOut ev _ ih => exact .visOut ev ih
  | visIn hEq _ ih => exact .visIn hEq ih
  | @brDem path _ n _ _ _ ih =>
    refine .brDem (fun i => p.pick path n i.val) (fun i => ?_)
    have h := ih i.val
    rw [BiCTree.seedIndex_val] at h
    exact h
  | @brAng path _ _ _ ih => exact .brAng (p.witMap path) ih
  | coinAlloc _ ih => exact .coinAlloc _ ih

/-- A single policy must serve every member, including all nested choice nodes. -/
@[expose] def RefinesBiCTreeFam {Secret Ev Ans Wit R : Type}
    (impl spec : Secret → BiCTree Ev Ans Wit R) : Prop :=
  ∃ p : BiCPolicy Ev Ans Wit, ∀ s, RefinesBiCTreeBy p [] (impl s) (spec s)

/-- Replaying the same raw seed selects the same branch on both sides. -/
theorem biCTree_uniform_choice_witness :
    RefinesBiCTreeBy (Ev := Bool) (Ans := Unit) (Wit := Unit)
      ⟨fun _ raw => raw, fun _ => id⟩ []
      (.brDem 1 (fun i => .visOut (i.val == 1) (fun _ => .ret ())))
      (.brDem 1 (fun i => .visOut (i.val == 1) (fun _ => .ret ()))) :=
  .brDem (fun _ => .visOut _ (fun _ => .ret ()))

/-- Polarized `System D` horizontal cut `<client | Ev/Ans | server>`.
Fuel exhaustion (`fuel = 0`) explicitly emits `.outOfFuel` and NEVER drops `server` to expose `client`. -/
@[expose] def linkBiCTree {Ev Ans Wit R : Type} :
    Nat → BiCTree Ev Ans Wit R → BiCTree Ev Ans Wit Unit → BiCTree Ev Ans Wit R
  | 0, _, _ => .outOfFuel
  | fuel + 1, client, server =>
    match client with
    | .ret v => .ret v
    | .outOfFuel => .outOfFuel
    | .tau cNext => .tau (linkBiCTree fuel cNext server)
    | .brDem n k => .brDem n (fun i => linkBiCTree fuel (k i) server)
    | .brAng k => .brAng (fun w => linkBiCTree fuel (k w) server)
    | .coinAlloc s k => .coinAlloc s (fun c => linkBiCTree fuel (k c) server)
    | .visIn a k => .visIn a (fun ev => linkBiCTree fuel (k ev) server)
    | .visOut ev k =>
      match server with
      | .visIn srvAns srvCont =>
        .tau (linkBiCTree fuel (k (srvAns ev)) (srvCont ev))
      | .tau t => .tau (linkBiCTree fuel client t)
      | .brDem n f => .brDem n (fun i => linkBiCTree fuel client (f i))
      | .brAng f => .brAng (fun i => linkBiCTree fuel client (f i))
      | .coinAlloc n f => .coinAlloc n (fun i => linkBiCTree fuel client (f i))
      | .outOfFuel => .outOfFuel
      | .ret _ | .visOut _ _ =>
        .visOut ev (fun a => linkBiCTree fuel (k a) server)

/-- An exhausted server cannot release a pending client request to the environment. -/
theorem linkBiCTree_server_exhausted {Ev Ans Wit R : Type} (fuel : Nat)
    (ev : Ev) (k : Ans → BiCTree Ev Ans Wit R) :
    linkBiCTree fuel (.visOut ev k) .outOfFuel = .outOfFuel := by
  cases fuel <;> rfl

theorem linkBiCTree_tau_handshake {Ev Ans Wit R : Type} (fuel : Nat)
    (ev : Ev) (k : Ans → BiCTree Ev Ans Wit R) (a : Ev → Ans)
    (c : Ev → BiCTree Ev Ans Wit Unit) :
    linkBiCTree (fuel + 2) (.visOut ev k) (.tau (.visIn a c)) =
      .tau (.tau (linkBiCTree fuel (k (a ev)) (c ev))) := rfl

/-- **Fuel-0 Non-Drop Guarantee (`linkBiCTree_zero_fuel_exhausts`):**
At `fuel = 0`, `linkBiCTree` transitions explicitly to `.outOfFuel` (and VOPR returns `none`),
never silently exposing raw `client` with `server` dropped. -/
theorem linkBiCTree_zero_fuel_exhausts {Ev Ans Wit R : Type}
    (client : BiCTree Ev Ans Wit R) (server : BiCTree Ev Ans Wit Unit)
    (envOracle : Ev → Ans) (defaultWit : Wit) (tape : List Nat) :
    linkBiCTree 0 client server = .outOfFuel ∧
    execVoprBiCTree envOracle defaultWit tape (linkBiCTree 0 client server) = none :=
  ⟨rfl, rfl⟩

/-- **Polarized Horizontal Cut Congruence (`linkBiCTree_congr`).** -/
theorem linkBiCTree_congr {Ev Ans Wit R : Type} :
    (fuel : Nat) →
    {c₁ c₂ : BiCTree Ev Ans Wit R} →
    {s₁ s₂ : BiCTree Ev Ans Wit Unit} →
    RefinesBiCTree c₁ c₂ →
    RefinesBiCTree s₁ s₂ →
    RefinesBiCTree (linkBiCTree fuel c₁ s₁) (linkBiCTree fuel c₂ s₂)
  | 0, _, _, _, _, _, _ => .outOfFuel
  | fuel + 1, _, _, _, _, hC, hS => by
    cases hC with
    | ret v => exact .ret v
    | outOfFuel => exact .outOfFuel
    | tau hNext =>
      exact .tau (linkBiCTree_congr fuel hNext hS)
    | brDem cMap hBranches =>
      exact .brDem cMap (fun i => linkBiCTree_congr fuel (hBranches i) hS)
    | brAng wMap hBranches =>
      exact .brAng wMap (fun w₂ => linkBiCTree_congr fuel (hBranches w₂) hS)
    | coinAlloc n hCoins =>
      exact .coinAlloc n (fun c => linkBiCTree_congr fuel (hCoins c) hS)
    | visIn hAns hCont =>
      exact .visIn hAns (fun ev => linkBiCTree_congr fuel (hCont ev) hS)
    | visOut ev hCont =>
      cases hS with
      | visIn hSrvAns hSrvCont =>
        dsimp only [linkBiCTree]
        rw [hSrvAns ev]
        exact .tau (linkBiCTree_congr fuel (hCont _) (hSrvCont ev))
      | ret v =>
        exact .visOut ev (fun a => linkBiCTree_congr fuel (hCont a) (.ret v))
      | outOfFuel => exact .outOfFuel
      | tau hSrvNext =>
        exact .tau (linkBiCTree_congr fuel (.visOut ev hCont) hSrvNext)
      | visOut srvEv hSrvCont =>
        exact .visOut ev (fun a => linkBiCTree_congr fuel (hCont a) (.visOut srvEv hSrvCont))
      | brDem srvMap hSrvBranches =>
        exact .brDem srvMap (fun i => linkBiCTree_congr fuel (.visOut ev hCont) (hSrvBranches i))
      | brAng srvWMap hSrvBranches =>
        exact .brAng srvWMap (fun i => linkBiCTree_congr fuel (.visOut ev hCont) (hSrvBranches i))
      | coinAlloc srvN hSrvCoins =>
        exact .coinAlloc srvN (fun i => linkBiCTree_congr fuel (.visOut ev hCont) (hSrvCoins i))

theorem biCTree_refines_closed_witness :
    RefinesBiCTree (Ev := Nat) (Ans := Nat) (Wit := Unit) (R := Nat) (.ret 0) (.ret 0) :=
  .ret 0

end Aurora.Link
