module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.Polygraph.CaTT

public section

namespace Aurora.Core.Polygraph

open Aurora.Core
open Aurora.Core.GIDesc
open Aurora.Proof.Soundcalc

/-! ## 3. Proof-Relevant `Type`-Valued 3-Cells (`Rewrite3`), Directed 4-Cells (`SuperOpt4`), & Zero-Word `Orn₀` Erasure -/

/-- Semantic 2-diagram specification `(evalRel, cost, rbrErr)` serving as 2-cells of the
$(\omega,\omega)$-polygraph. -/
structure DiagramSpec (Stmt Wit State : Type) where
  evalRel : Stmt → Wit → State → Prop
  cost    : Nat
  rbrErr  : RatBound

/-- Monotonicity of the exact budget sum, including unequal denominators. -/
theorem ratBound_add_mono {a b c d : RatBound} (hab : a.le b) (hcd : c.le d) :
    (a.add c).le (b.add d) := by
  unfold ExactRat.le at hab hcd
  simp only [ExactRat.le, ExactRat.add, Nat.add_mul]
  apply Nat.add_le_add
  · simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using
      Nat.mul_le_mul_right (c.den * d.den) hab
  · simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using
      Nat.mul_le_mul_right (a.den * b.den) hcd

private theorem ratBound_add_assoc (a b c : RatBound) :
    (a.add b).add c = a.add (b.add c) := by
  simp only [ExactRat.add, ExactRat.mk.injEq, Nat.add_mul, Nat.mul_assoc, Nat.add_assoc, and_true]
  rw [Nat.mul_comm a.den c.den, Nat.mul_comm a.den b.den]

/-- **Proof-Relevant 3-Cell (`Rewrite3`):**
Lives strictly in **`Type`** (NEVER `Prop`!), carrying computational forward/backward witness
transports (`pushWit`, `pullWit`), parked-state migration (`migrateState`), verifier cost
(`verifySteps`), RBR error shift (`rbrShift`), and soundness/completeness proofs. -/
structure Rewrite3 {Stmt Wit State : Type}
    (D₁ D₂ : DiagramSpec Stmt Wit State) : Type where
  certId        : Nat
  verifySteps   : Nat
  pushWit       : Wit → Wit
  pullWit       : Wit → Wit
  migrateState  : State → State
  rbrShift      : RatBound
  rbr_bound     : D₂.rbrErr.le (ExactRat.add D₁.rbrErr rbrShift)
  sound_pull    : ∀ s w st, D₂.evalRel s w st → D₁.evalRel s (pullWit w) st
  complete_push : ∀ s w st, D₁.evalRel s w st → D₂.evalRel s (pushWit w) (migrateState st)

namespace Rewrite3

/-- Identity 3-cell `id D : Rewrite3 D D`. -/
@[expose] def id {Stmt Wit State : Type} (D : DiagramSpec Stmt Wit State) : Rewrite3 D D where
  certId        := 0
  verifySteps   := 0
  pushWit       := fun w => w
  pullWit       := fun w => w
  migrateState  := fun st => st
  rbrShift      := ExactRat.zero
  rbr_bound     := ExactRat.le_add_left _ _
  sound_pull    := fun _ _ _ h => h
  complete_push := fun _ _ _ h => h

/-- Vertical composition of proof-relevant 3-cells `Θ₁ : D₁ ⇛ D₂` and `Θ₂ : D₂ ⇛ D₃`,
composing computational witness maps, state migration, verification steps, and RBR error shifts. -/
@[expose] def vcomp {Stmt Wit State : Type} {D₁ D₂ D₃ : DiagramSpec Stmt Wit State}
    (Θ₁ : Rewrite3 D₁ D₂) (Θ₂ : Rewrite3 D₂ D₃) : Rewrite3 D₁ D₃ where
  certId        := Θ₁.certId * 131 + Θ₂.certId + 1
  verifySteps   := Θ₁.verifySteps + Θ₂.verifySteps
  pushWit       := fun w => Θ₂.pushWit (Θ₁.pushWit w)
  pullWit       := fun w => Θ₁.pullWit (Θ₂.pullWit w)
  migrateState  := fun st => Θ₂.migrateState (Θ₁.migrateState st)
  rbrShift      := ExactRat.add Θ₁.rbrShift Θ₂.rbrShift
  rbr_bound     := by
    rw [← ratBound_add_assoc]
    exact ExactRat.le_trans Θ₂.rbr_bound
      (ratBound_add_mono Θ₁.rbr_bound (ExactRat.le_refl _))
  sound_pull    := fun s w st h3 => Θ₁.sound_pull s (Θ₂.pullWit w) st (Θ₂.sound_pull s w st h3)
  complete_push := fun s w st h1 =>
    Θ₂.complete_push s (Θ₁.pushWit w) (Θ₁.migrateState st) (Θ₁.complete_push s w st h1)

theorem vcomp_verifySteps {Stmt Wit State : Type} {D₁ D₂ D₃ : DiagramSpec Stmt Wit State}
    (Θ₁ : Rewrite3 D₁ D₂) (Θ₂ : Rewrite3 D₂ D₃) :
    (vcomp Θ₁ Θ₂).verifySteps = Θ₁.verifySteps + Θ₂.verifySteps :=
  rfl

variable {Stmt Wit State : Type} {D₁ D₂ D₃ : DiagramSpec Stmt Wit State}

/-- Diagram cost change, signed so that savings survive subtraction. -/
@[expose] def costDelta (_Θ : Rewrite3 D₁ D₂) : Int :=
  Int.ofNat D₂.cost - Int.ofNat D₁.cost

/-- Net change when the declared verification steps are charged once. -/
@[expose] def verifiedDelta (Θ : Rewrite3 D₁ D₂) : Int :=
  Θ.costDelta + Int.ofNat Θ.verifySteps

theorem id_accounting (D : DiagramSpec Stmt Wit State) :
    (id D).rbrShift = ExactRat.zero ∧ (id D).verifySteps = 0 ∧ (id D).verifiedDelta = 0 := by
  exact ⟨rfl, rfl, by simp only [verifiedDelta, costDelta, Int.sub_self]; rfl⟩

theorem vcomp_costDelta (Θ₁ : Rewrite3 D₁ D₂) (Θ₂ : Rewrite3 D₂ D₃) :
    (vcomp Θ₁ Θ₂).costDelta = Θ₁.costDelta + Θ₂.costDelta := by
  unfold costDelta
  rw [Int.add_comm, ← Int.add_sub_assoc, Int.sub_add_cancel]

theorem vcomp_verifiedDelta (Θ₁ : Rewrite3 D₁ D₂) (Θ₂ : Rewrite3 D₂ D₃) :
    (vcomp Θ₁ Θ₂).verifiedDelta = Θ₁.verifiedDelta + Θ₂.verifiedDelta := by
  unfold verifiedDelta
  rw [vcomp_costDelta, vcomp_verifySteps]
  change _ + (Int.ofNat Θ₁.verifySteps + Int.ofNat Θ₂.verifySteps) = _
  rw [Int.add_assoc, Int.add_assoc, Int.add_left_comm Θ₂.costDelta]

theorem rbr_bound_decide (Θ : Rewrite3 D₁ D₂) :
    decide (D₂.rbrErr.le (D₁.rbrErr.add Θ.rbrShift)) = true :=
  decide_eq_true Θ.rbr_bound

/-- Even a noncanonical zero shift, such as 0/7, forbids any error increase. -/
theorem zero_shift_bound (Θ : Rewrite3 D₁ D₂) (hz : Θ.rbrShift.num = 0) :
    D₂.rbrErr.le D₁.rbrErr := by
  apply ExactRat.le_trans Θ.rbr_bound
  simp only [ExactRat.le, ExactRat.add, hz, Nat.zero_mul, Nat.add_zero]
  rw [Nat.mul_assoc, Nat.mul_comm Θ.rbrShift.den]
  exact Nat.le_refl _

end Rewrite3

/-- Independent diagrams run on disjoint statements, witnesses and parked
states. Both the work and the error budget add across the pair. -/
def DiagramSpec.tensor {S W P T V Q : Type}
    (A : DiagramSpec S W P) (B : DiagramSpec T V Q) :
    DiagramSpec (S × T) (W × V) (P × Q) where
  evalRel s w p := A.evalRel s.1 w.1 p.1 ∧ B.evalRel s.2 w.2 p.2
  cost := A.cost + B.cost
  rbrErr := A.rbrErr.add B.rbrErr

theorem DiagramSpec.tensor_eval {S W P T V Q : Type}
    (A : DiagramSpec S W P) (B : DiagramSpec T V Q) (s : S × T) (w : W × V) (p : P × Q) :
    (A.tensor B).evalRel s w p ↔ A.evalRel s.1 w.1 p.1 ∧ B.evalRel s.2 w.2 p.2 :=
  Iff.rfl

private theorem ratBound_add_exchange (a b c d : RatBound) :
    (a.add b).add (c.add d) = (a.add c).add (b.add d) := by
  have bc : b.add c = c.add b := by
    simp only [ExactRat.add, ExactRat.mk.injEq]
    exact ⟨Nat.add_comm _ _, Nat.mul_comm _ _⟩
  rw [ratBound_add_assoc, ratBound_add_assoc a c, ← ratBound_add_assoc b,
      ← ratBound_add_assoc c, bc]

/-- Horizontal composition transports both witnesses and both parked states.
The combined bound first adds the two local bounds and then collects shifts. -/
@[expose] def Rewrite3.hcomp {S W P T V Q : Type}
    {A B : DiagramSpec S W P} {X Y : DiagramSpec T V Q}
    (f : Rewrite3 A B) (g : Rewrite3 X Y) : Rewrite3 (A.tensor X) (B.tensor Y) where
  certId := f.certId * 131 + g.certId + 2
  verifySteps := f.verifySteps + g.verifySteps
  pushWit w := (f.pushWit w.1, g.pushWit w.2)
  pullWit w := (f.pullWit w.1, g.pullWit w.2)
  migrateState p := (f.migrateState p.1, g.migrateState p.2)
  rbrShift := f.rbrShift.add g.rbrShift
  rbr_bound := by
    have h := ratBound_add_mono f.rbr_bound g.rbr_bound
    rw [ratBound_add_exchange] at h
    exact h
  sound_pull s w p h := by
    have ok := (B.tensor_eval Y s w p).mp h
    exact (A.tensor_eval X s _ p).mpr
      ⟨f.sound_pull s.1 w.1 p.1 ok.1, g.sound_pull s.2 w.2 p.2 ok.2⟩
  complete_push s w p h := by
    have ok := (A.tensor_eval X s w p).mp h
    exact (B.tensor_eval Y s _ _).mpr
      ⟨f.complete_push s.1 w.1 p.1 ok.1, g.complete_push s.2 w.2 p.2 ok.2⟩

theorem DiagramSpec.tensor_accounting {S W P T V Q : Type}
    (A : DiagramSpec S W P) (B : DiagramSpec T V Q) :
    (A.tensor B).cost = A.cost + B.cost ∧
    (A.tensor B).rbrErr = A.rbrErr.add B.rbrErr :=
  ⟨rfl, rfl⟩

/-- Replaying a composite certificate reconstructs its exact identifier and
charges. The identifier is a trace label and need not be injective. -/
theorem Rewrite3.hcomp_accounting {S W P T V Q : Type}
    {A B : DiagramSpec S W P} {X Y : DiagramSpec T V Q}
    (f : Rewrite3 A B) (g : Rewrite3 X Y) :
    (f.hcomp g).certId = f.certId * 131 + g.certId + 2 ∧
    (f.hcomp g).verifySteps = f.verifySteps + g.verifySteps ∧
    (f.hcomp g).rbrShift = f.rbrShift.add g.rbrShift :=
  ⟨rfl, rfl, rfl⟩

theorem Rewrite3.vcomp_accounting {S W P : Type} {A B C : DiagramSpec S W P}
    (f : Rewrite3 A B) (g : Rewrite3 B C) :
    (f.vcomp g).certId = f.certId * 131 + g.certId + 1 ∧
    (f.vcomp g).verifySteps = f.verifySteps + g.verifySteps ∧
    (f.vcomp g).rbrShift = f.rbrShift.add g.rbrShift :=
  ⟨rfl, f.vcomp_verifySteps g, rfl⟩

/-- Symmetric XOR diagram specification over `Wit := Bool × Bool` witnessing non-subsingleton
proof-relevant 3-cells (`pushWit = id` vs `pushWit = Prod.swap`). -/
@[expose] def swapDiagramSpec : DiagramSpec Bool (Bool × Bool) Unit where
  evalRel s w _ := xor w.1 w.2 = s
  cost          := 2
  rbrErr        := ExactRat.zero

/-- Closed witness establishing `DiagramSpec.evalRel` on `swapDiagramSpec`. -/
theorem swapDiagramSpec_evalRel_witness : swapDiagramSpec.evalRel true (true, false) () :=
  rfl

/-- First proof-relevant 3-cell on `swapDiagramSpec`: identity witness transport. -/
@[expose] def idSwapRewrite3 (steps : Nat) : Rewrite3 swapDiagramSpec swapDiagramSpec where
  certId        := 1
  verifySteps   := steps
  pushWit       := fun w => w
  pullWit       := fun w => w
  migrateState  := fun _ => ()
  rbrShift      := ExactRat.zero
  rbr_bound     := by decide
  sound_pull    := fun _ _ _ h => h
  complete_push := fun _ _ _ h => h

/-- Second proof-relevant 3-cell on `swapDiagramSpec`: involution-swap witness transport
`fun (a, b) => (b, a)`. -/
@[expose] def flipSwapRewrite3 (steps : Nat) : Rewrite3 swapDiagramSpec swapDiagramSpec where
  certId        := 1
  verifySteps   := steps
  pushWit       := fun w => (w.2, w.1)
  pullWit       := fun w => (w.2, w.1)
  migrateState  := fun _ => ()
  rbrShift      := ExactRat.zero
  rbr_bound     := by decide
  sound_pull    := by
    intro s ⟨a, b⟩ _ h
    cases a <;> cases b <;> exact h
  complete_push := by
    intro s ⟨a, b⟩ _ h
    cases a <;> cases b <;> exact h

/-- Saving one diagram step while spending one verification step breaks even.
An increase of 1/4 in the declared error rules out every zero-shift certificate. -/
theorem rewrite3_accounting_witness :
    let D := { swapDiagramSpec with cost := 1, rbrErr := ExactRat.mkPos 1 4 }
    (∃ Θ : Rewrite3 swapDiagramSpec D,
      Θ.costDelta = -1 ∧ Θ.verifiedDelta = 0 ∧ Θ.rbrShift = ExactRat.mkPos 1 4) ∧
    ∀ Θ : Rewrite3 swapDiagramSpec D, Θ.rbrShift.num ≠ 0 := by
  intro D
  let Θ : Rewrite3 swapDiagramSpec D :=
    { certId := 2, verifySteps := 1, pushWit := id, pullWit := id, migrateState := id,
      rbrShift := ExactRat.mkPos 1 4, rbr_bound := by decide,
      sound_pull := fun _ _ _ h => h, complete_push := fun _ _ _ h => h }
  exact ⟨⟨Θ, rfl, rfl, rfl⟩, fun Ψ hz =>
    (show ¬ D.rbrErr.le swapDiagramSpec.rbrErr by decide) (Ψ.zero_shift_bound hz)⟩

/-- **3-Cell Proof Relevance (`rewrite3_not_subsingleton`):**
Exhibits two inhabited 3-cells `Θ₁, Θ₂ : Rewrite3 swapDiagramSpec swapDiagramSpec` with identical
`certId` and `verifySteps` yet distinct computational witness maps (`Θ₁.pushWit ≠ Θ₂.pushWit`),
proving `Θ₁ ≠ Θ₂` — impossible if 3-cells were collapsed into `Prop`! -/
theorem rewrite3_not_subsingleton :
    ∃ (Θ₁ Θ₂ : Rewrite3 swapDiagramSpec swapDiagramSpec),
      Θ₁.pushWit ≠ Θ₂.pushWit ∧ Θ₁ ≠ Θ₂ := by
  refine ⟨idSwapRewrite3 4, flipSwapRewrite3 4, ?_, ?_⟩
  · intro hPush
    have hApp : (idSwapRewrite3 4).pushWit (true, false) =
                (flipSwapRewrite3 4).pushWit (true, false) :=
      congrFun hPush (true, false)
    cases hApp
  · intro hEq
    have hApp : (idSwapRewrite3 4).pushWit (true, false) =
                (flipSwapRewrite3 4).pushWit (true, false) :=
      congrFun (congrArg Rewrite3.pushWit hEq) (true, false)
    cases hApp

/-! ### Zero-Word `Orn₀` Runtime Erasure of `Type`-Valued `Rewrite3` Certificates -/

/-- Unornamented 1-word runtime constructor carrying one `.uniq` `UInt64` payload. -/
@[expose] def basePayloadBranch : GIBranch Unit PUnit :=
  .field .uniq (fun _ => UInt64) (.done (fun _ => ()))

/-- Ornamented constructor inserting a proof-relevant `Type`-valued `Rewrite3` certificate at
grade `FIPGrade.zero` beside the `.uniq` `UInt64` payload. -/
@[expose] def rewrite3GhostBranch : GIBranch Unit PUnit :=
  .field .zero (fun _ => Rewrite3 swapDiagramSpec swapDiagramSpec)
    (.field .uniq (fun _ => UInt64) (.done (fun _ => ())))

/-- Zero-cost `Orn₀` ornament inserting `Rewrite3` at grade `.zero` via `Orn₀.insert`. -/
@[expose] def rewrite3Orn0 :
    Orn₀ (fun u : Unit => u) (fun γ : PUnit => γ) rewrite3GhostBranch basePayloadBranch :=
  .insert (fun _ => Rewrite3 swapDiagramSpec swapDiagramSpec)
    (.keep .uniq (fun _ => UInt64) (.done (fun _ => rfl)))

/-- **Zero-Word `Orn₀` Runtime Erasure (`rewrite3_orn0_zero_runtime_words`):**
Carrying a proof-relevant `Type`-valued `Rewrite3` 3-cell in a `FIPGrade.zero` field via
`Orn₀.insert` adds **0 physical runtime words** (`branchWords = 1` before and after) and leaves
the emitted physical `RWord` trace completely invariant under `Orn₀.forget`. -/
theorem rewrite3_orn0_zero_runtime_words :
    GIBranch.branchWords rewrite3GhostBranch = GIBranch.branchWords basePayloadBranch ∧
    GIBranch.branchWords rewrite3GhostBranch = 1 ∧
    ∀ (X : Unit → Type) (l : GIBranch.Interp X rewrite3GhostBranch PUnit.unit),
      GIBranch.words basePayloadBranch PUnit.unit (Orn₀.forget X rewrite3Orn0 PUnit.unit l) =
        (GIBranch.words rewrite3GhostBranch PUnit.unit l).map (GIBranch.RWord.reindex (fun u => u)) :=
  ⟨Orn₀.branchWords_eq rewrite3Orn0, rfl, fun X l => Orn₀.words_forget X rewrite3Orn0 PUnit.unit l⟩

/-! ### Directed Proof-Relevant `Type`-Valued 4-Cells (`SuperOpt4`) -/

/-- Clients can inspect the returned witnesses in either direction, resume
from a parked state, and charge the declared error shift against a budget.
The maps agree extensionally. Budget refinement is directed, since unused
budget can be discarded. Certificate IDs and compression traces are internal. -/
structure SuperOpt4.ObservableEq {S W P : Type} {A B : DiagramSpec S W P}
    (slow fast : Rewrite3 A B) : Prop where
  nonincreasingShift : fast.rbrShift.le slow.rbrShift
  preserves_pushWit : ∀ w, fast.pushWit w = slow.pushWit w
  preserves_pullWit : ∀ w, fast.pullWit w = slow.pullWit w
  preserves_migrateState : ∀ p, fast.migrateState p = slow.migrateState p

/-- Directed proof-relevant optimization of parallel rewrites. -/
structure SuperOpt4 {Stmt Wit State : Type} {D₁ D₂ : DiagramSpec Stmt Wit State}
    (Θ_slow Θ_fast : Rewrite3 D₁ D₂) : Type where
  compressionTrace : List UInt64
  strictlyFaster : Θ_fast.verifySteps < Θ_slow.verifySteps
  observable : SuperOpt4.ObservableEq Θ_slow Θ_fast

namespace SuperOpt4

variable {S W P T V Q : Type} {A B C : DiagramSpec S W P} {X Y : DiagramSpec T V Q}
  {f f' f'' : Rewrite3 A B} {g g' : Rewrite3 B C} {u u' : Rewrite3 X Y}

theorem nonincreasingShift (ξ : SuperOpt4 f f') : f'.rbrShift.le f.rbrShift :=
  ξ.observable.nonincreasingShift

theorem preserves_pushWit (ξ : SuperOpt4 f f') (w : W) : f'.pushWit w = f.pushWit w :=
  ξ.observable.preserves_pushWit w

theorem preserves_pullWit (ξ : SuperOpt4 f f') (w : W) : f'.pullWit w = f.pullWit w :=
  ξ.observable.preserves_pullWit w

theorem preserves_migrateState (ξ : SuperOpt4 f f') (p : P) : f'.migrateState p = f.migrateState p :=
  ξ.observable.preserves_migrateState p

namespace ObservableEq

theorem refl (a : Rewrite3 A B) : ObservableEq a a :=
  ⟨ExactRat.le_refl _, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

theorem trans (h : ObservableEq f f') (k : ObservableEq f' f'') : ObservableEq f f'' :=
  ⟨ExactRat.le_trans k.nonincreasingShift h.nonincreasingShift,
    fun w => (k.preserves_pushWit w).trans (h.preserves_pushWit w),
    fun w => (k.preserves_pullWit w).trans (h.preserves_pullWit w),
    fun p => (k.preserves_migrateState p).trans (h.preserves_migrateState p)⟩

/-- Sequential transport reverses the order for pullback only. -/
theorem vcomp (h : ObservableEq f f') (k : ObservableEq g g') :
    ObservableEq (f.vcomp g) (f'.vcomp g') :=
  ⟨ratBound_add_mono h.nonincreasingShift k.nonincreasingShift,
    fun w => (k.preserves_pushWit (f'.pushWit w)).trans (congrArg g.pushWit (h.preserves_pushWit w)),
    fun w => (h.preserves_pullWit (g'.pullWit w)).trans (congrArg f.pullWit (k.preserves_pullWit w)),
    fun p => (k.preserves_migrateState (f'.migrateState p)).trans
      (congrArg g.migrateState (h.preserves_migrateState p))⟩

theorem hcomp (h : ObservableEq f f') (k : ObservableEq u u') :
    ObservableEq (f.hcomp u) (f'.hcomp u') :=
  ⟨ratBound_add_mono h.nonincreasingShift k.nonincreasingShift,
    fun w => Prod.ext (h.preserves_pushWit w.1) (k.preserves_pushWit w.2),
    fun w => Prod.ext (h.preserves_pullWit w.1) (k.preserves_pullWit w.2),
    fun p => Prod.ext (h.preserves_migrateState p.1) (k.preserves_migrateState p.2)⟩

/-- The client may branch on the migrated continuation state and use both
witness maps, including on witnesses outside the diagram's relation. -/
theorem resume {R : Sort _} (h : ObservableEq f f') (k : W → W → P → R)
    (x y : W) (p : P) :
    k (f'.pushWit x) (f'.pullWit y) (f'.migrateState p) =
      k (f.pushWit x) (f.pullWit y) (f.migrateState p) := by
  rw [h.preserves_pushWit, h.preserves_pullWit, h.preserves_migrateState]

theorem budget (h : ObservableEq f f') {cap : RatBound} (fits : f.rbrShift.le cap) :
    f'.rbrShift.le cap := ExactRat.le_trans h.nonincreasingShift fits

end ObservableEq

/-- Consecutive optimizations of the same certificate. -/
@[expose] def vcomp (ξ : SuperOpt4 f f') (η : SuperOpt4 f' f'') : SuperOpt4 f f'' :=
  ⟨ξ.compressionTrace ++ η.compressionTrace, Nat.lt_trans η.strictlyFaster ξ.strictlyFaster,
    ξ.observable.trans η.observable⟩

/-- Congruence for sequential composition of rewrites. -/
def seq (ξ : SuperOpt4 f f') (η : SuperOpt4 g g') :
    SuperOpt4 (f.vcomp g) (f'.vcomp g') :=
  ⟨ξ.compressionTrace ++ η.compressionTrace, Nat.add_lt_add ξ.strictlyFaster η.strictlyFaster,
    ξ.observable.vcomp η.observable⟩

/-- Congruence for independent parallel rewrites. -/
def hcomp (ξ : SuperOpt4 f f') (η : SuperOpt4 u u') :
    SuperOpt4 (f.hcomp u) (f'.hcomp u') :=
  ⟨ξ.compressionTrace ++ η.compressionTrace, Nat.add_lt_add ξ.strictlyFaster η.strictlyFaster,
    ξ.observable.hcomp η.observable⟩

/-- Whiskering keeps one context fixed, so a strict identity optimization
is never required. -/
def whiskerLeft (a : Rewrite3 A B) (η : SuperOpt4 g g') :
    SuperOpt4 (a.vcomp g) (a.vcomp g') :=
  ⟨η.compressionTrace, Nat.add_lt_add_left η.strictlyFaster _,
    (ObservableEq.refl a).vcomp η.observable⟩

def whiskerRight (ξ : SuperOpt4 f f') (b : Rewrite3 B C) :
    SuperOpt4 (f.vcomp b) (f'.vcomp b) :=
  ⟨ξ.compressionTrace, Nat.add_lt_add_right ξ.strictlyFaster _,
    ξ.observable.vcomp (ObservableEq.refl b)⟩

def tensorLeft (a : Rewrite3 A B) (η : SuperOpt4 u u') :
    SuperOpt4 (a.hcomp u) (a.hcomp u') :=
  ⟨η.compressionTrace, Nat.add_lt_add_left η.strictlyFaster _,
    (ObservableEq.refl a).hcomp η.observable⟩

def tensorRight (ξ : SuperOpt4 f f') (b : Rewrite3 X Y) :
    SuperOpt4 (f.hcomp b) (f'.hcomp b) :=
  ⟨ξ.compressionTrace, Nat.add_lt_add_right ξ.strictlyFaster _,
    ξ.observable.hcomp (ObservableEq.refl b)⟩

/-- A client can replace a rewrite in the middle of a pipeline. It keeps
the original shift allowance and may resume by inspecting both directions
of witness transport and the final parked state together. -/
theorem contextual {D E : DiagramSpec S W P} {R : Type}
    (a : Rewrite3 D A) (ξ : SuperOpt4 f f') (b : Rewrite3 B E)
    (k : W → W → P → R) (x y : W) (p : P) :
    let slow := (a.vcomp f).vcomp b
    let fast := (a.vcomp f').vcomp b
    fast.verifySteps < slow.verifySteps ∧ fast.rbrShift.le slow.rbrShift ∧
      k (fast.pushWit x) (fast.pullWit y) (fast.migrateState p) =
        k (slow.pushWit x) (slow.pullWit y) (slow.migrateState p) := by
  let η := whiskerRight (whiskerLeft a ξ) b
  exact ⟨η.strictlyFaster, η.observable.budget (ExactRat.le_refl _),
    η.observable.resume k x y p⟩

/-- Both certificates have the same endpoints. Optimization decreases the
net cost including verification and never loosens the certified error budget. -/
theorem preserves_cost_rbr {Stmt Wit State : Type} {D₁ D₂ : DiagramSpec Stmt Wit State}
    {slow fast : Rewrite3 D₁ D₂} (Ξ : SuperOpt4 slow fast) :
    fast.costDelta = slow.costDelta ∧ fast.verifiedDelta < slow.verifiedDelta ∧
    D₂.rbrErr.le (D₁.rbrErr.add fast.rbrShift) ∧
    (D₁.rbrErr.add fast.rbrShift).le (D₁.rbrErr.add slow.rbrShift) :=
  ⟨rfl, Int.add_lt_add_left (Int.ofNat_lt.mpr Ξ.strictlyFaster) _, fast.rbr_bound,
    ratBound_add_mono (ExactRat.le_refl _) Ξ.nonincreasingShift⟩

end SuperOpt4

/-- **4-Cell Proof Relevance (`superOpt4_not_subsingleton`):**
Exhibits two inhabited directed 4-cells `Ξ₁, Ξ₂ : SuperOpt4 (idSwapRewrite3 10) (idSwapRewrite3 2)`
carrying distinct computational compression traces (`[1, 2]` vs `[3, 4]`), proving `Ξ₁ ≠ Ξ₂`. -/
theorem superOpt4_not_subsingleton :
    ∃ (Ξ₁ Ξ₂ : SuperOpt4 (idSwapRewrite3 10) (idSwapRewrite3 2)),
      Ξ₁.compressionTrace ≠ Ξ₂.compressionTrace ∧ Ξ₁ ≠ Ξ₂ := by
  let Ξ₁ : SuperOpt4 (idSwapRewrite3 10) (idSwapRewrite3 2) :=
    { compressionTrace := [1, 2], strictlyFaster := by decide,
        observable := ⟨by decide, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩ }
  let Ξ₂ : SuperOpt4 (idSwapRewrite3 10) (idSwapRewrite3 2) :=
    { compressionTrace := [3, 4], strictlyFaster := by decide,
        observable := ⟨by decide, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩ }
  refine ⟨Ξ₁, Ξ₂, by decide, ?_⟩
  intro hEq
  have hTr : Ξ₁.compressionTrace = Ξ₂.compressionTrace := congrArg SuperOpt4.compressionTrace hEq
  have hNe : ([1, 2] : List UInt64) ≠ [3, 4] := by decide
  exact hNe hTr

/-- A single nonempty composable chain for both sequential and parallel
optimization. The middle certificate also fits a zero budget. -/
theorem superOpt4_observable_witness :
    SuperOpt4.ObservableEq (idSwapRewrite3 10) (idSwapRewrite3 5) ∧
    SuperOpt4.ObservableEq (idSwapRewrite3 5) (idSwapRewrite3 2) ∧
    (idSwapRewrite3 5).rbrShift.le ExactRat.zero :=
  ⟨⟨by decide, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩,
   ⟨by decide, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩, by decide⟩

/-- Transitive 4-cell composition witness shrinking `verifySteps` from `10 → 5 → 2` while
concatenating compression traces. -/
theorem superOpt4_vcomp_witness :
    let Ξ₁ : SuperOpt4 (idSwapRewrite3 10) (idSwapRewrite3 5) :=
      { compressionTrace := [0x10], strictlyFaster := by decide,
        observable := superOpt4_observable_witness.1 }
    let Ξ₂ : SuperOpt4 (idSwapRewrite3 5) (idSwapRewrite3 2) :=
      { compressionTrace := [0x20, 0x30], strictlyFaster := by decide,
        observable := superOpt4_observable_witness.2.1 }
    (SuperOpt4.vcomp Ξ₁ Ξ₂).compressionTrace = [0x10, 0x20, 0x30] :=
  rfl

/-- A pull-only swap is sound for XOR and even verifies faster. Its
pullback of the witness (true, false) reveals the mutation. -/
theorem superOpt4_rejects_pull_mutation :
    ∃ slow fast : Rewrite3 swapDiagramSpec swapDiagramSpec,
      fast.verifySteps < slow.verifySteps ∧ fast.pushWit = slow.pushWit ∧
      fast.migrateState = slow.migrateState ∧ fast.rbrShift = slow.rbrShift ∧
      ¬ Nonempty (SuperOpt4 slow fast) := by
  let bad := { flipSwapRewrite3 2 with
    pushWit := fun w => w
    complete_push := fun _ _ _ h => h }
  refine ⟨idSwapRewrite3 10, bad, by decide, rfl, rfl, rfl, ?_⟩
  rintro ⟨ξ⟩
  have h := ξ.preserves_pullWit (true, false)
  exact Bool.false_ne_true (congrArg Prod.fst h)

/-- A parked program counter is observable even when the current diagram
only inspects the flag. Advancing it silently invalidates the optimization. -/
theorem superOpt4_rejects_migration_mutation :
    ∃ (D : DiagramSpec Bool Bool (Bool × Nat)) (slow fast : Rewrite3 D D),
      fast.verifySteps < slow.verifySteps ∧ fast.pushWit = slow.pushWit ∧
      fast.pullWit = slow.pullWit ∧ fast.rbrShift = slow.rbrShift ∧
      ¬ Nonempty (SuperOpt4 slow fast) := by
  let D : DiagramSpec Bool Bool (Bool × Nat) :=
    ⟨fun s w p => xor w p.1 = s, 1, ExactRat.zero⟩
  let slow := { Rewrite3.id D with verifySteps := 3 }
  let bad := { Rewrite3.id D with
    migrateState := fun p => (p.1, p.2 + 1)
    complete_push := fun _ _ _ h => h }
  refine ⟨D, slow, bad, by decide, rfl, rfl, rfl, ?_⟩
  rintro ⟨ξ⟩
  exact Nat.succ_ne_zero 0 (congrArg Prod.snd (ξ.preserves_migrateState (false, 0)))

/-- A looser error allowance remains a valid 3-cell on the same diagram,
but fails the client budget at zero. -/
theorem superOpt4_rejects_shift_mutation :
    ∃ slow fast : Rewrite3 swapDiagramSpec swapDiagramSpec,
      fast.verifySteps < slow.verifySteps ∧ fast.pushWit = slow.pushWit ∧
      fast.pullWit = slow.pullWit ∧ fast.migrateState = slow.migrateState ∧
      ¬ Nonempty (SuperOpt4 slow fast) := by
  let bad := { idSwapRewrite3 2 with rbrShift := ExactRat.one, rbr_bound := by decide }
  refine ⟨idSwapRewrite3 10, bad, by decide, rfl, rfl, rfl, ?_⟩
  rintro ⟨ξ⟩
  exact (show ¬ ExactRat.one.le ExactRat.zero by decide) ξ.nonincreasingShift

end Aurora.Core.Polygraph

end
