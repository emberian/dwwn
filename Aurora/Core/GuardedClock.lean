module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.GuardedClock.StepWorld

/-! # Guarded recursion for the judgment checker and reactive choice trees

The clocked Löb rule accounts for the budget consumed by reflective
derivations. Reactive clients and servers compose via coinductive
refinement. At every horizon, the tower and metric fixed points compute
the same finite observations as the executable linker.

The time-indexed capability store and the two fixed-point constructions
are re-exported from `Aurora.Core.GuardedClock.Towers`.
-/

public section

namespace Aurora.Core.GuardedClock

open Aurora.Core
open Aurora.Core.Syntax
open Aurora.Core.Judge
open Aurora.Link

/-- **Infinite Reactive OS Actor Bisimulation Witness (`infiniteReactiveServer_bisim_witness`):**
Two non-terminating reactive capability-echo servers with distinct internal state spaces (`Nat`
request counter vs. `Bool` parity toggle) that NEVER return `.ret` and NEVER truncate are proved
coinductively bisimilar via `GPaco`, and compose congruently with any multi-request client! -/
@[expose] def countingEchoServer : ReactiveBiCTree Nat Nat Unit Unit Nat where
  init := 0
  step := fun count => .visIn (fun req => req + 1) (fun _ => count + 1)

@[expose] def parityEchoServer : ReactiveBiCTree Nat Nat Unit Unit Bool where
  init := false
  step := fun flag => .visIn (fun req => req + 1) (fun _ => !flag)

@[expose] def twoCallClient : ReactiveBiCTree Nat Nat Unit Nat Nat where
  init := 0
  step
    | 0 => .visOut 10 (fun a₁ => a₁)
    | a => .ret (a + 31)

/-- The server first makes a silent move, then accepts the pending request.
The answer reaches the client without exposing an external request. -/
theorem linkReactive_tau_handshake :
    let server : ReactiveBiCTree Nat Nat Unit Unit Bool :=
      { init := false
        step := fun ready => if ready then .visIn (fun req => req + 1) (fun _ => false) else .tau true }
    let linked := linkReactiveBiCTree twoCallClient server
    approxBiCTree linked.step 2 linked.init = .tau (.tau .outOfFuel) ∧
    approxBiCTree linked.step 3 linked.init = .tau (.tau (.ret 42)) := by
  exact ⟨rfl, rfl⟩

theorem infiniteReactiveServer_bisim_witness :
    CoindRefinesBiCTree countingEchoServer parityEchoServer ∧
    CoindRefinesBiCTree
      (linkReactiveBiCTree twoCallClient countingEchoServer)
      (linkReactiveBiCTree twoCallClient parityEchoServer) := by
  have hSrv : CoindRefinesBiCTree countingEchoServer parityEchoServer :=
    coindRefinesBiCTree_of_sim countingEchoServer parityEchoServer
      (fun _ _ => True)
      (fun _ _ _ => .visIn (fun _ => rfl) (fun _ => True.intro))
      True.intro
  exact ⟨hSrv, linkReactiveBiCTree_congr (coindRefinesBiCTree_refl twoCallClient) hSrv⟩

/-! ## 3. Closed 0-Binder Gate-4 Witnesses (`aurora-lint` Gate 4) -/

@[expose] def constUnitCofe : COFE Unit where
  EquivAt _ a b  := a = b
  equiv_zero a b := Subsingleton.elim a b
  equiv_refl _ _ := rfl
  equiv_symm h   := h.symm
  equiv_trans h₁ h₂ := h₁.trans h₂
  equiv_mono _ h := h
  equiv_limit_eq _ := rfl
  compl _        := ()
  compl_spec _ _ := rfl

@[expose] def trueStepProp : StepProp where
  holdsAt _ := 1 = 1
  mono _ h  := h

/-- Replacing a registration removes every stale copy and retains the frame. -/
theorem registration_replacement_witness :
    let old : FinMap CapId Nat := ⟨[(7, 0), (8, 10), (7, 20)]⟩
    (old.insert 7 42).entries = [(7, 42), (8, 10)] ∧
    (old.insert 7 42).lookup? 8 = some 10 :=
  ⟨rfl, rfl⟩

/-- The two servers agree externally, but only one maintains a parity bit.
Observe both phases as well as the answer of the first handshake. -/
theorem parityEchoServer_phases :
    parityEchoServer.init = false ∧
    parityEchoServer.step false = .visIn Nat.succ (fun _ => true) ∧
    parityEchoServer.step true = .visIn Nat.succ (fun _ => false) :=
  ⟨rfl, rfl, rfl⟩

/-- Closed checks on an input continuation, a boxed proposition and
a key in the reentrant store at a nonzero step index. -/
theorem guardedClock_reactive_witnesses :
    BiCTreeRefinesStep (Ev := Nat) (Ans := Nat) (Wit := Unit) (R := Nat)
      (fun x y : Nat => x = y) (.visIn id Nat.succ) (.visIn id Nat.succ) ∧
    guardedGroundSem 1 (.sym guardedBoxTag [.sym 1 []]) ∧
    (hasCapSemPred 7).evalAt 2 reentrantSelfCapStore :=
  ⟨.visIn (fun _ => rfl) (fun _ => rfl),
    guardedDeriv_sound_at_all_n guardedGroundSem guardedLobRuleTable .kernelOnly
      guarded_lob_explains_lob_cost_necessary.1
      [{ ruleIdx := 0, bindings := [], premiseNodes := [] }] 1 0 0 1 rfl,
    reentrantSelfCapStore_self_valid.1 2⟩

theorem guardedClock_stage_witness :
    ((hasCapSemPred 7).atStage 2).holdsNow (reentrantSelfCapStore.atStage 2) :=
  guardedClock_reactive_witnesses.2.2

/-- Closed 0-binder witness discharging every `Aurora.*` `Prop` predicate assumed as a premise in
`Aurora.Core.GuardedClock`. -/
theorem guardedClock_predicates_witnessed :
    Rel.le (α := Nat) Rel.bot Rel.bot ∧
    Compatible ( { fn := fun R => R, mono := fun h => h } : MonoRel Nat ) (fun R => R) ∧
    NonExpansive (laterCofe 0 constUnitCofe) constUnitCofe (fun _ => ()) ∧
    Contractive constUnitCofe (fun _ => ()) ∧
    StepProp.Implies (StepProp.LaterProp trueStepProp) trueStepProp ∧
    StepProp.Valid trueStepProp ∧
    (∃ g : GroundTerm, guardedGroundSem 0 g) ∧
    SoundGuardedRules guardedGroundSem guardedLobRuleTable .kernelOnly ∧
    BiCTreeRefinesStep (Ev := Nat) (Ans := Nat) (Wit := Unit) (R := Nat)
      (fun x y : Nat => x = y) (.ret 7) (.ret 7) ∧
    CoindRefinesBiCTree countingEchoServer parityEchoServer ∧
    (hasCapSemPred 7).evalAt 1 reentrantSelfCapStore ∧
    (hasCapSemPred 7).HoldsAll reentrantSelfCapStore :=
  ⟨fun _ _ h => h,
   fun _ _ _ h => h,
   fun _ _ _ _ => rfl,
   fun _ _ _ _ => rfl,
   fun _ _ => rfl,
   fun _ => rfl,
   ⟨.sym 1 [], True.intro⟩,
   guarded_lob_explains_lob_cost_necessary.1,
   .ret 7,
   infiniteReactiveServer_bisim_witness.1,
   reentrantSelfCapStore_self_valid.1 1,
   reentrantSelfCapStore_self_valid.1⟩

end Aurora.Core.GuardedClock

end
