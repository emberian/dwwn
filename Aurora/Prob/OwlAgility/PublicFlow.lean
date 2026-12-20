module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Prob.FinProb

public section

namespace Aurora.Prob.OwlAgility

open Aurora.Proof.MBP
open Aurora.Prob.FinProb

/-! ## Public lengths and independent-pad message views -/

/-- Distinct parties are incomparable. The top label represents a join of
unrelated secrets. Corruption identifies the corresponding atom with public. -/
inductive OwlLabel where
  | pub
  | secret (party : Nat)
  | top
  deriving DecidableEq, Repr

@[expose] def OwlLabel.normal (corrupted : List Nat) : OwlLabel → OwlLabel
  | .secret p => if memBool p corrupted then .pub else .secret p
  | .pub => .pub
  | .top => .top

@[expose] def OwlLabel.le (corrupted : List Nat) (a b : OwlLabel) : Bool :=
  let x := a.normal corrupted
  let y := b.normal corrupted
  decide (x = .pub ∨ y = .top ∨ x = y)

@[expose] def OwlLabel.join (corrupted : List Nat) (a b : OwlLabel) : OwlLabel :=
  if a.le corrupted b then b else if b.le corrupted a then a else .top

@[expose] def OwlLabel.meet (corrupted : List Nat) (a b : OwlLabel) : OwlLabel :=
  if a.le corrupted b then a else if b.le corrupted a then b else .pub

theorem owlLabel_lattice (c : List Nat) (a b z : OwlLabel) :
    ((OwlLabel.join c a b).le c z = true ↔ a.le c z = true ∧ b.le c z = true) ∧
    (z.le c (OwlLabel.meet c a b) = true ↔ z.le c a = true ∧ z.le c b = true) := by
  unfold OwlLabel.join OwlLabel.meet
  split <;> simp only [OwlLabel.le, decide_eq_true_eq] at * <;> grind [OwlLabel.le, OwlLabel.normal]

theorem owl_secret_public_iff (c : List Nat) (p : Nat) :
    (OwlLabel.secret p).le c .pub = true ↔ p ∈ c := by
  by_cases h : p ∈ c <;> simp [OwlLabel.le, OwlLabel.normal, memBool_eq_true_iff, h]

/-- A message carries either a public constant size or the length of a named
party's buffer. The checker derives the label from the actual size source. -/
inductive OwlLength where
  | fixed (n : Nat)
  | buffer (party : Nat)
  deriving DecidableEq, Repr

@[expose] def OwlLength.label : OwlLength → OwlLabel
  | .fixed _ => .pub
  | .buffer p => .secret p

@[expose] def OwlLength.eval (store : Nat → List Bool) : OwlLength → Nat
  | .fixed n => n
  | .buffer p => (store p).length

@[expose] def checkOwlFlow (corrupted : List Nat) (party : Nat) (len : OwlLength)
    (encrypted : Bool) : Bool :=
  len.label.le corrupted .pub && (encrypted || (OwlLabel.secret party).le corrupted .pub)

theorem checkOwlFlow_blocks_secret_length (c : List Nat) (owner p : Nat)
    (h : p ∉ c) (enc : Bool) : checkOwlFlow c owner (.buffer p) enc = false := by
  simp [checkOwlFlow, OwlLength.label, owl_secret_public_iff, h]

/-- A fixed-size buffer truncates excess bits and zero-pads short inputs before
encryption. The encrypted view includes the entire ciphertext, hence its length. -/
@[expose] def owlBufferView (party : Nat) (len : OwlLength) (encrypted : Bool)
    (store : Nat → List Bool) : SampleDist (List Bool) :=
  let n := len.eval store
  let payload := (store party ++ List.replicate n false).take n
  if encrypted then otpBuffer payload else SampleDist.pure payload

/-- The public observation may include subsequent protocol messages and
the verifier result, as long as it only reads this checked buffer. -/
theorem checkOwlFlow_map_tv_zero {α : Type} [DecidableEq α] (view : List Bool → α)
    (c : List Nat) (party : Nat)
    (len : OwlLength) (enc : Bool) (s t : Nat → List Bool)
    (agree : ∀ p ∈ c, s p = t p) (ok : checkOwlFlow c party len enc = true) :
    QProb.eq (SampleDist.tv ((owlBufferView party len enc s).map view)
      ((owlBufferView party len enc t).map view)) QProb.zero := by
  rw [checkOwlFlow, Bool.and_eq_true] at ok
  have hl : len.eval s = len.eval t := by
    cases len with
    | fixed => rfl
    | buffer p => exact congrArg List.length (agree p ((owl_secret_public_iff c p).mp ok.1))
  unfold owlBufferView
  rw [hl]
  apply tv_zero_exact
  cases enc with
  | true =>
    apply otpBuffer_map_tv_zero
    simp only [List.length_take, List.length_append, List.length_replicate,
      Nat.min_eq_left (Nat.le_add_left _ _)]
  | false =>
    have pub := ok.2
    simp only [Bool.false_or, owl_secret_public_iff] at pub
    rw [agree party pub]
    exact sampleDist_tv_self _

theorem checkOwlFlow_pub_noninterference_tv_zero (c : List Nat) (party : Nat)
    (len : OwlLength) (enc : Bool) (s t : Nat → List Bool)
    (agree : ∀ p ∈ c, s p = t p) (ok : checkOwlFlow c party len enc = true) :
    QProb.eq (SampleDist.tv (owlBufferView party len enc s)
      (owlBufferView party len enc t)) QProb.zero :=
  checkOwlFlow_map_tv_zero id c party len enc s t agree ok

/-- Unpadded one- and two-bit messages have disjoint ciphertext supports,
even with independent uniform coins for every bit. -/
theorem secretDependentLength_leaks_one_bit :
    let s := fun _ : Nat => [false]
    let t := fun _ : Nat => [false,true]
    checkOwlFlow [] 0 (.buffer 0) true = false ∧
    QProb.eq (SampleDist.tv (owlBufferView 0 (.buffer 0) true s)
      (owlBufferView 0 (.buffer 0) true t)) QProb.one ∧
    checkOwlFlow [] 0 (.fixed 2) true = true ∧
    QProb.eq (SampleDist.tv (owlBufferView 0 (.fixed 2) true s)
      (owlBufferView 0 (.fixed 2) true t)) QProb.zero := by
  refine ⟨rfl, ?_, rfl, checkOwlFlow_pub_noninterference_tv_zero [] 0 (.fixed 2)
    true _ _ (by simp) rfl⟩
  unfold QProb.eq
  decide

end Aurora.Prob.OwlAgility

end
