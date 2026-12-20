module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Mounts.JauneEvmMount.Refinement.SemanticLink

/-! Two ways to reuse the arithmetic schedule. The linker accepts a certified
slice of code with a caller-supplied budget. Repeated reductions additionally
supply one cut per operation for the table loop validator. -/

set_option autoImplicit false
set_option maxRecDepth 4096

public section
namespace Aurora.Mounts.JauneEvmMount.Arithmetic
open Aurora.Lift Aurora.Link Regions

/-- Package a checked bytecode interval for generic backend linking. -/
@[expose] def blockCert (code : List UInt8) :
    BackendCompilerCert (SrcTerm := Boundary × Boundary) jauneCancunTable callingConv
      (fun e => (num e.1.pc, num e.2.pc)) where
  SourceTyped := fun _ a b B e =>
    ∃ ρ f tr, Block code e.1 e.2 f tr ∧ a = contract code e.1 ρ ∧
      b = contract code e.2 (image e.1.depth f ρ) ∧ (budget tr).le B
  simulates := by
    rintro _ _ _ _ _ ⟨ρ, f, tr, h, rfl, rfl, hs, hm, hc⟩
    have cert := jauneCancunBlock_inhabits_semFn h ρ
    refine ⟨cert.1, ?_⟩
    intro x y Δ fr tot _ split xp yp pre saved
    obtain ⟨n, x', y', ts, Δ', tot', l, r, h₁, h₂, h₃, post⟩ :=
      cert.2 x y Δ fr tot trivial split xp yp pre saved
    exact ⟨n, x', y', ts, Δ', tot', l, r, Nat.le_trans h₁ hs,
      Nat.le_trans h₂ hm, Nat.le_trans h₃ hc, post⟩

/-- A reduction of n+1 operands takes n additions. At cut i the next
n-i instructions must be ADD. All untouched stack words remain live. -/
@[expose] def AddCut (pc n i : Nat) (s : CancunState) (xs : Stack) : Prop :=
  s.pc = pc + i ∧ s.world.stack = xs ∧ n-i < xs.length ∧
  gasVeryLow * (n-i) ≤ s.gasRem ∧
  ∀ j, i ≤ j → j < n → decodeCancunAt s.world.code (pc+j) = .add

@[expose] def addCuts (pc : Nat) :
    TableLoopCert CancunState Stack CancunValue
      (runTableCuts (runTracedSteps jauneCancunTable 1))
      (runTracedSteps jauneCancunTable 1) (onTwo .add)
      (fun _ s xs => s.world.stack = xs) where
  zeroSched := []
  entrySched := []
  exitSched := []
  bodySched := fun i => [observation (pc+i) gasVeryLow [0,1] 1 1]
  zeroClean := rfl
  entryClean := rfl
  exitClean := rfl
  bodyClean := fun _ => rfl
  LoopRel := AddCut pc
  zero_cut := fun s _ h => ⟨s, rfl, h.2.1⟩
  pos_entry := by
    intro k s xs h
    refine ⟨s, h, ?_⟩
    intro t tr hr ht
    exact ⟨t, by simpa only [List.nil_append, List.append_nil] using hr, ht.2.1⟩
  pos_body := by
    rintro n i ⟨w,g,p⟩ xs hi ⟨hp, hw, hl, hg, hd⟩
    change p = pc + i at hp
    change w.stack = xs at hw
    change gasVeryLow * (n-i) ≤ g at hg
    subst xs p
    have cost : gasVeryLow ≤ g := by unfold gasVeryLow at *; omega
    let entry : Boundary := ⟨pc+i, g, w.stack.length - 2 + 2⟩
    let exit : Boundary := ⟨pc+i+1, g-gasVeryLow, w.stack.length - 2 + 1⟩
    have block : Block w.code entry exit (id ∘ onTwo .add)
        [observation (pc+i) gasVeryLow [0,1] 1 1] := by
      refine .cons (q := exit) (f := onTwo .add) ?_ (.nil exit)
      change FixedStep (jauneCancunTableSem (decodeCancunAt w.code (pc+i))) _ _ _ _
      rw [hd i (Nat.le_refl _) hi]
      exact .binary .add rfl cost
    obtain ⟨hr, len, _⟩ := block.run w rfl (by dsimp [entry]; omega)
    refine ⟨exit.state {w with stack := onTwo .add w.stack}, hr, ?_, rfl, ?_, ?_, ?_⟩
    · exact Nat.add_assoc _ _ _
    · change (onTwo .add w.stack).length = w.stack.length - 2 + 1 at len
      omega
    · change gasVeryLow * (n-(i+1)) ≤ g-gasVeryLow
      unfold gasVeryLow at *
      omega
    · intro j hj hj'
      exact hd j (by omega) hj'

namespace AddExample

abbrev sample : List UInt8 := [0x01, 0x01]
abbrev input : Boundary := ⟨0, 6, 3⟩
abbrev mid : Boundary := ⟨1, 3, 2⟩
abbrev output : Boundary := ⟨2, 0, 1⟩
abbrev first := observation 0 3 [0,1] 1 1
abbrev second := observation 1 3 [0,1] 1 1
abbrev reduce3 := (id ∘ onTwo .add) ∘ onTwo .add
abbrev secret : StackRel := fun xs ys => xs.length = ys.length
abbrev sampleState : CancunState :=
  let w := (startFrame sample [] 6 (fun _ => 0) (fun _ => 0)).world
  input.state {w with stack := [BitVec.allOnes 256, 1, 2]}

/-- A nonempty certificate for modular addition with a carry out of bit 255.
The other run starts from different operands and consumes the same trace. -/
theorem arithmetic_certificates :
    FixedStep (jauneCancunTableSem .add) input mid (onTwo .add) first ∧
    Block sample input output reduce3 [first,second] ∧
    (addCuts 0).LoopRel 2 0 sampleState [BitVec.allOnes 256, 1, 2] ∧
    (budget [first,second]).le ⟨2,6,2⟩ ∧
    (blockCert sample).SourceTyped True (contract sample input secret)
      (contract sample output (image 3 reduce3 secret)) ⟨2,6,2⟩ (input,output) ∧
    (contract sample input secret).ViewRel .hole (jauneCancunEnc sampleState)
      (jauneCancunEnc {sampleState with world := {sampleState.world with stack := [4,5,6]}}) ∧
    InhabitsSemFn jauneCancunTable callingConv (num 0) (num 2) True
      (contract sample input secret) (contract sample output (image 3 reduce3 secret)) ⟨2,6,2⟩ := by
  have fst : FixedStep (jauneCancunTableSem .add) input mid (onTwo .add) first :=
    .binary (n := 1) .add rfl (by decide)
  have block : Block sample input output reduce3 [first,second] :=
    .cons fst (.cons (.binary (n := 0) .add rfl (by decide)) (.nil _))
  have bound : (budget [first,second]).le ⟨2,6,2⟩ := WcetBudget.le_refl _
  have typed : (blockCert sample).SourceTyped True (contract sample input secret)
      (contract sample output (image 3 reduce3 secret)) ⟨2,6,2⟩ (input,output) :=
    ⟨secret, reduce3, [first,second], block, rfl, rfl, bound⟩
  refine ⟨fst, block, ⟨rfl, rfl, by decide, by decide, ?_⟩, bound, typed,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    (blockCert sample).simulates _ _ _ _ (input,output) typed⟩
  intro j _ hj
  have hj' : j = 0 ∨ j = 1 := by omega
  rcases hj' with rfl | rfl <;> rfl

end AddExample
end Aurora.Mounts.JauneEvmMount.Arithmetic
