module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Rewrite.ArenaPlan
public import Aurora.Target.EvmStackProof

/-!
# The arena pass commutes with modular execution

The CLI maps coefficients to Nat after sharing. Relate that exact list
to Core's residue ring before applying the generic arena theorem. This
works without a bound on intermediate products or a primality assumption.
-/

set_option autoImplicit false
public section
namespace Aurora.Rewrite.ArenaCuts
open Aurora.Core.Syntax Aurora.Proof.FoldCore Aurora.Target.JauneEvm

variable {q : Nat} (hq : 1 < q)

private abbrev intoRing (n : Nat) : ModRing q hq := ModRing.ofNat n

private theorem get_ring (xs : List Nat) (i : Nat) :
    (vTapeGet (ModRing.ringModel q hq) (xs.map (intoRing hq)) i).val =
      p251TapeGet xs i q := by
  unfold vTapeGet p251TapeGet
  rw [List.getElem?_map]
  cases xs[i]? <;> rfl

private theorem zeroTest (x : ModRing q hq) :
    decide (x = (ModRing.ringModel q hq).zero) = decide (x.val = 0) := by
  rw [decide_eq_decide]
  exact ⟨fun h => congrArg ModRing.val h, fun h => ModRing.mk_eq h⟩

private theorem step_ring (xs tape : List Nat) (ok : Bool) (op : Op) :
    evalVOp (ModRing.ringModel q hq) (xs.map (intoRing hq))
        (tape.map (intoRing hq), ok) (mapOp (intoRing hq ∘ UInt64.toNat) op) =
      Prod.map (List.map (intoRing hq)) id
        (evalVOpModP251 xs (tape, ok) (mapOp UInt64.toNat op) q) := by
  have reduce (i : Nat) : (p251TapeGet xs i q) % q = p251TapeGet xs i q :=
    Nat.mod_eq_of_lt (p251TapeGet_lt_p251 xs i q (Nat.lt_trans Nat.zero_lt_one hq))
  cases op with
  | assertZero i =>
    simp only [mapOp, evalVOp, evalVOpModP251, Prod.map, id_eq, zeroTest, get_ring]
  | _ =>
    simp only [mapOp, evalVOp, evalVOpModP251, Prod.map, id_eq, List.map_append,
      List.map_cons, List.map_nil]
    apply congrArg (fun v => (tape.map (intoRing hq) ++ [v], ok))
    apply ModRing.mk_eq
    simp only [show (ModRing.ringModel q hq).add = ModRing.add from rfl,
      show (ModRing.ringModel q hq).mul = ModRing.mul from rfl,
      show (ModRing.ringModel q hq).neg = ModRing.neg from rfl,
      ModRing.add, ModRing.mul, ModRing.neg, intoRing, ModRing.ofNat, get_ring,
      Function.comp_apply, Nat.mod_mod, Nat.add_mod_mod, reduce]

private theorem ring_verdict (xs : List Nat) (ops : List Op) :
    (evalVProg (ModRing.ringModel q hq) (xs.map (intoRing hq))
      (ops.map (mapOp (intoRing hq ∘ UInt64.toNat)))).2 =
    (evalVProgModP251 xs (ops.map (mapOp UInt64.toNat)) q).2 := by
  suffices hs : ∀ st : List Nat × Bool,
      (ops.map (mapOp (intoRing hq ∘ UInt64.toNat))).foldl
        (evalVOp (ModRing.ringModel q hq) (xs.map (intoRing hq)))
        (Prod.map (List.map (intoRing hq)) id st) =
      Prod.map (List.map (intoRing hq)) id
        ((ops.map (mapOp UInt64.toNat)).foldl (evalVOpModP251 xs (modulusP := q)) st) from
    congrArg Prod.snd (hs ([], true))
  induction ops with
  | nil => intro; rfl
  | cons op ops ih =>
    rintro ⟨ys, ok⟩
    rw [List.map_cons, List.map_cons, List.foldl_cons, List.foldl_cons, Prod.map, id_eq,
      step_ring, ih]

include hq in
theorem compileArenaCuts_mod {n cap width : Nat} {ops : List Op} {spec : ProofBackendSpec}
    {plan : Plan} (h : compileArenaCuts n ops cap width spec = .ok plan)
    (xs : List Nat) :
    (evalVProgModP251 xs (plan.ops.map (mapOp UInt64.toNat)) q).2 =
    (evalVProgModP251 xs (ops.map (mapOp UInt64.toNat)) q).2 := by
  rw [← ring_verdict hq, ← ring_verdict hq]
  apply compileArenaCuts_mapped h
  exact ModRing.mk_eq (Nat.zero_mod q)

/-- The exact machine generated from the checked plan implements the
unoptimized verifier with the same canonicality and length guards. -/
theorem compileArenaCuts_cancun {n cap width : Nat} {ops : List Op} {spec : ProofBackendSpec}
    {plan : Plan} (h : compileArenaCuts n ops cap width spec = .ok plan)
    (data code : List UInt8) (gas : Nat)
    (hc : compileEvmStack n (plan.ops.map (mapOp UInt64.toNat)) q = some code)
    (hd : data.length < evmWordMod) (hg : 8 * code.length + 40 ≤ gas) :
    runMountedEvm code data gas = some (StackSched.accepts n (ops.map (mapOp UInt64.toNat)) data q) := by
  obtain ⟨_, _, _, _, _, _, _, hq', _⟩ := compileEvmStack_checked hc
  rw [compileEvmStack_sound _ _ _ _ _ hc hd hg, StackSched.accepts, compileArenaCuts_mod hq' h]
  rfl

end Aurora.Rewrite.ArenaCuts
end

