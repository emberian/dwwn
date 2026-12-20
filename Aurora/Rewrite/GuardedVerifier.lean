module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Rewrite.GuardedLoop
public import Aurora.Rewrite.ArenaPlan

/-! Compile a guarded accumulator update with the same checked arena
projection as arbitrary statements. The public input vector holds the
initial accumulator, a selector and the claimed final value. -/

set_option autoImplicit false
public section

namespace Aurora.Rewrite.CutDp

open Aurora.Core.Syntax Aurora.Target.Receiver Aurora.Rewrite.ArenaCuts
open Aurora.Rewrite.Supercompile

@[expose] def compileGuardedVerifier (steps : Nat) (yes no : UInt64) (maxDeg width : Nat) :
    Except String Plan :=
  match guardedLoopVops? u64RingModel (guardedStep yes no) steps.toUInt64 with
  | none => .error "loop branches are not invariant translations"
  | some ops => compileArenaCuts 3 ops maxDeg width

private theorem odd_coprime (x : Nat) (h : x % 2 = 1) : (2 ^ 64).Coprime x := by
  apply Nat.Coprime.pow_left
  rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_rec, h]
  rfl

/-- The selector equation used by the verifier has exactly two solutions
on the wrapping-word ABI. Of two consecutive factors one is odd, hence
coprime to the entire modulus. -/
theorem word_selector_is_bit (s : UInt64) (h : s * (s - 1) = 0) :
    s = u64RingModel.zero ∨ s = u64RingModel.one := by
  change s = 0 ∨ s = 1
  have hh := congrArg UInt64.toNat h
  rw [UInt64.toNat_mul] at hh
  have z : 2^64 ∣ s.toNat * (s - 1).toNat := Nat.dvd_iff_mod_eq_zero.mpr hh
  have zero (w : UInt64) (hw : 2^64 ∣ w.toNat) : w = 0 := by
    have hw0 := Nat.dvd_iff_mod_eq_zero.mp hw
    rw [Nat.mod_eq_of_lt w.toNat_lt] at hw0
    rw [← (UInt64.ofNat_toNat : UInt64.ofNat w.toNat = w), hw0]
    rfl
  by_cases hs : s = 0
  · exact .inl hs
  have pos : 1 ≤ s := by
    apply UInt64.le_iff_toNat_le.mpr
    rw [UInt64.toNat_one]
    exact Nat.pos_of_ne_zero fun e => hs (by rw [← (UInt64.ofNat_toNat : UInt64.ofNat s.toNat = s), e]; rfl)
  rcases Nat.mod_two_eq_zero_or_one s.toNat with even | odd
  · have prev : (s - 1).toNat % 2 = 1 := by
      rw [UInt64.toNat_sub_of_le _ _ pos, UInt64.toNat_one]
      have hp : 1 ≤ s.toNat := UInt64.le_iff_toNat_le.mp pos
      rcases Nat.mod_two_eq_zero_or_one (s.toNat - 1) with h0 | h1
      · have e := Nat.add_mod (s.toNat - 1) 1 2
        rw [Nat.sub_add_cancel hp, even, h0] at e
        exact False.elim ((by decide : (0 : Nat) ≠ 1) e)
      · exact h1
    exact .inl (zero s ((odd_coprime _ prev).dvd_of_dvd_mul_right z))
  · have sub := zero (s - 1) ((odd_coprime _ odd).dvd_of_dvd_mul_left z)
    exact .inr (by rw [← UInt64.sub_add_cancel s 1, sub, UInt64.zero_add])

private theorem word_multiple (steps : Nat) :
    ringNatScale u64RingModel steps u64RingModel.one = steps.toUInt64 := by
  induction steps with
  | zero => rfl
  | succ n ih =>
    rw [ringNatScale, ih]
    exact (UInt64.ofNat_add n 1).symm

/-- End-to-end claim for a dynamically chosen branch pair and loop length.
The checked arena tape accepts a valuation exactly when the selector really
is a bit and the claim agrees with iteration of the original expression. -/
theorem compileGuardedVerifier_sound (steps : Nat) (yes no : UInt64)
    (maxDeg width : Nat) (plan : Plan)
    (hc : compileGuardedVerifier steps yes no maxDeg width = .ok plan)
    (x sel claim : UInt64) :
    (evalVProg u64RingModel [x, sel, claim] plan.ops).2 = true ↔
      (sel = 0 ∨ sel = 1) ∧
      iterLoop (sourceStep u64RingModel (fun _ => sel) (guardedStep yes no)
        (fun _ => x)) steps x = claim := by
  unfold compileGuardedVerifier at hc
  split at hc
  · cases hc
  · rename_i ops ok
    rw [compileArenaCuts_sound hc]
    have run := guardedLoopVops?_sound u64RingModel (guardedStep yes no)
      steps ops (by rw [word_multiple]; exact ok) (fun _ => x) (fun _ => sel) claim
    have bits (h : sel = 0 ∨ sel = 1) :
        u64RingModel.ofBool (sel == 1) = sel := by
      rcases h with rfl | rfl <;> rfl
    constructor
    · intro accepted
      have eq := guardedLoopVops?_checkedBit u64RingModel _ _ _ ok x sel claim accepted
      have bit := word_selector_is_bit sel (by rw [UInt64.sub_eq_add_neg]; exact eq)
      refine ⟨bit, run.mp ?_⟩
      simpa only [bits bit] using accepted
    · rintro ⟨bit, claimed⟩
      simpa only [bits bit] using run.mpr claimed

/-- Embedding the generated tape into a field scales in that field.
Only zero, one and the public loop count require exact embeddings. The
host does not precompute the increment modulo the native word size. -/
theorem compileGuardedVerifier_mapped {R : Type} [DecidableEq R]
    (C : Aurora.Prelude.CommRingModel R) (f : UInt64 → R)
    (zero : f 0 = C.zero) (one : f 1 = C.one)
    (steps : Nat) (yes no : UInt64) (maxDeg width : Nat) (plan : Plan)
    (hc : compileGuardedVerifier steps yes no maxDeg width = .ok plan)
    (factor : f steps.toUInt64 = ringNatScale C steps C.one)
    (env : Nat → R) (u : Nat → UInt64) (claim : R) :
    (evalVProg C [env 0, C.ofBool (u 0 == 1), claim] (plan.ops.map (mapOp f))).2 = true ↔
      iterLoop (sourceStep C u (guardedStep (f yes) (f no)) env) steps (env 0) = claim := by
  unfold compileGuardedVerifier at hc
  split at hc
  · cases hc
  · rename_i ops ok
    rw [compileArenaCuts_mapped hc C f zero]
    apply guardedLoopVops?_sound
    rw [guardedLoopVops?, guardedIncrements?_step] at ok ⊢
    cases ok
    simp only [Option.bind_eq_bind, Option.bind_some, pure, List.map_cons, List.map_nil, mapOp,
      factor, show f u64RingModel.one = C.one from one]

open CutAssign CutAssign.Lower

/-- The commitment plan evaluated as a Core term checks the very same
claim as the target, including the separate selector residual. -/
theorem compileGuardedVerifier_core (steps : Nat) (yes no : UInt64)
    (maxDeg width : Nat) (plan : Plan)
    (hc : compileGuardedVerifier steps yes no maxDeg width = .ok plan)
    (x sel claim : UInt64) (st : MachineState) :
    let term := lowerCutAssign wordSig () 0 plan.graph ⟨plan.mask, maxDeg⟩
    let φ := inputs wordSig () (ports plan.graph.nodes)
      (vTapeGet u64RingModel [x, sel, claim]) (fun _ => false)
    ((outcomeVal (evalSem φ .nil st term).1).map (unpack wordSig () plan.graph.outputs)).map
        (fun (roots : List UInt64) => roots.all (fun v => decide (v = u64RingModel.zero))) =
      some true ↔ (sel = 0 ∨ sel = 1) ∧
      iterLoop (sourceStep u64RingModel (fun _ => sel) (guardedStep yes no)
        (fun _ => x)) steps x = claim := by
  have claimEq := compileGuardedVerifier_sound steps yes no maxDeg width plan hc x sel claim
  unfold compileGuardedVerifier at hc
  split at hc
  · cases hc
  · have eval := (compileArenaCuts_core hc [x,sel,claim] st).2
    rw [← compileArenaCuts_sound hc] at eval
    exact (show _ ↔ _ from ⟨fun h => Option.some.inj (eval.symm.trans h),
      fun h => eval.trans (congrArg some h)⟩).trans claimEq

end Aurora.Rewrite.CutDp
end
