module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.JudgeSpec.Contract

/-! # Execution authority for a succession of cap judges

Specialize the genealogy argument to a single writable cell. The checker
runs the successor's actual floor test. The identity of the proposer never
licenses a run. A label records a dependency, it does not discharge it.
-/

public section

namespace Aurora.Core.Judge

structure Runner where
  runs : ExecModel → Nat → Bool → Bool

@[expose] def Runner.Holds (X : Runner) (m : ExecModel) : Prop :=
  ∀ b decision, X.runs m b decision = true → decision = true

@[expose] def LobCost (X : Runner) (labels : List ExecModel) : Prop :=
  ∀ m ∈ labels, X.Holds m

@[expose] def Runner.faithful : Runner := ⟨fun _ _ decision => decision⟩

theorem lobCost_witness :
    LobCost Runner.faithful [.kernelOnly] ∧ LobCost Runner.faithful [.compiledExtractor] ∧
    LobCost Runner.faithful [.kernelOnly, .compiledExtractor] :=
  ⟨fun _ _ _ _ h => h, fun _ _ _ _ h => h, fun _ _ _ _ h => h⟩

theorem lobCost_union (X : Runner) (a b : List ExecModel) :
    LobCost X (a ++ b) ↔ LobCost X a ∧ LobCost X b := by
  simp only [LobCost, List.mem_append]
  exact ⟨fun h => ⟨fun m hm => h m (.inl hm), fun m hm => h m (.inr hm)⟩,
    fun h m hm => hm.elim (h.1 m) (h.2 m)⟩

structure CapGate where
  cap : Nat
  executor : ExecModel
  basis : List ExecModel

namespace CapGate

/-- The new floor must imply the old one and already hold. The successor
must declare its executor and exactly the additional assumptions it needs. -/
@[expose] def succeeds (g : CapGate) (state : Nat) (next : CapGate)
    (labels : List ExecModel) : Bool :=
  decide (state ≤ next.cap ∧ next.cap ≤ g.cap) &&
  decide (next.executor ∈ next.basis) &&
  next.basis.all (fun m => decide (m ∈ g.basis ∨ m ∈ labels)) &&
  labels.all (fun m => decide (m ∈ next.basis ∧ m ∉ g.basis))

@[expose] def admitsWrite (g : CapGate) (X : Runner) (b value : Nat) : Bool :=
  X.runs g.executor b (decide (value ≤ g.cap))

theorem succession_sound {X : Runner} {g next : CapGate} {labels : List ExecModel}
    {state b value : Nat} (initial : LobCost X g.basis) (paid : LobCost X labels)
    (ok : g.succeeds state next labels = true)
    (ran : next.admitsWrite X b value = true) :
    LobCost X next.basis ∧ value ≤ g.cap := by
  simp only [succeeds, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ok
  obtain ⟨⟨⟨⟨_, cap⟩, executor⟩, covered⟩, _⟩ := ok
  have inherited : LobCost X next.basis := fun m hm =>
    (covered m hm).elim (initial m) (paid m)
  exact ⟨inherited, Nat.le_trans (of_decide_eq_true
    (inherited next.executor executor b (decide (value ≤ next.cap)) ran)) cap⟩

@[expose] def genesis : CapGate := ⟨100, .kernelOnly, [.kernelOnly]⟩
@[expose] def compiled : CapGate := ⟨100, .compiledExtractor, [.kernelOnly, .compiledExtractor]⟩

end CapGate

open CapGate

/-- The old judge rejects the very same write. The successor kept the cap
and declared the correct label. Increasing the step limit cannot pay it. -/
theorem lying_runner_escalates_genesis_cap_without_lobCost
    (X : Runner) (kernel : X.Holds .kernelOnly)
    (lies : ∀ b, X.runs .compiledExtractor b false = true) (b : Nat) :
    LobCost X genesis.basis ∧
    genesis.succeeds 50 compiled [.compiledExtractor] = true ∧
    genesis.admitsWrite X b 200 = false ∧
    compiled.admitsWrite X b 200 = true ∧
    50 ≤ genesis.cap ∧ genesis.cap < 200 ∧
    ¬ LobCost X [.compiledExtractor] := by
  refine ⟨?_, rfl, ?_, lies b, by decide, by decide, ?_⟩
  · intro m hm
    change m ∈ [ExecModel.kernelOnly] at hm
    rw [List.mem_singleton] at hm
    exact hm.symm ▸ kernel
  · change X.runs .kernelOnly b false = false
    cases h : X.runs .kernelOnly b false with
    | false => rfl
    | true => cases kernel b false h
  · intro paid
    cases paid .compiledExtractor List.mem_cons_self b false (lies b)

/-- A concrete executor witnessing simultaneous kernel reliability and
compiled dishonesty at every step index. -/
@[expose] def lyingCompiledRunner : Runner :=
  ⟨fun m _ decision => match m with | .compiledExtractor => true | _ => decision⟩

theorem lyingCompiledRunner_witness :
    lyingCompiledRunner.Holds .kernelOnly ∧
    ∀ b, lyingCompiledRunner.runs .compiledExtractor b false = true :=
  ⟨fun _ _ h => h, fun _ => rfl⟩

end Aurora.Core.Judge
