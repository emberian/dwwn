module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Rewrite.ArenaPlan
public import Aurora.Target.EvmStackRing

/-!
# The arena pass commutes with modular execution

The CLI maps coefficients to Nat after sharing. Relate that exact list
to Core's residue ring before applying the generic arena theorem. This
works without a bound on intermediate products or a primality assumption.
-/

set_option autoImplicit false
public section
namespace Aurora.Rewrite.ArenaCuts
open Aurora.Core.Syntax Aurora.Proof.FoldCore Aurora.Target.JauneEvm Aurora.Target.Receiver

variable {q : Nat} (hq : 1 < q)

private abbrev intoRing (n : Nat) : ModRing q hq := ModRing.ofNat n

/-- Mapping natural constants into the residue ring on syntax is the same
receiver read through that map. -/
theorem residueAlg_mapOp (inputs : List (ModRing q hq)) (ops : List (VOp Nat)) :
    evalVProg (ModRing.ringModel q hq) inputs (ops.map (mapOp (ModRing.ofNat (hq := hq)))) =
      evalVProgAlg (residueAlg q hq) inputs ops := by
  suffices h : ∀ st : List (ModRing q hq) × Bool,
      (ops.map (mapOp (ModRing.ofNat (hq := hq)))).foldl
          (evalVOp (ModRing.ringModel q hq) inputs) st =
        ops.foldl (evalVOpAlg (residueAlg q hq) inputs) st from h ([], true)
  induction ops with
  | nil => intro; rfl
  | cons op ops ih =>
    rintro ⟨tape, ok⟩
    have step : evalVOp (ModRing.ringModel q hq) inputs (tape, ok)
          (mapOp (ModRing.ofNat (hq := hq)) op) =
        evalVOpAlg (residueAlg q hq) inputs (tape, ok) op := by
      cases op <;> rfl
    rw [List.map_cons, List.foldl_cons, List.foldl_cons, step, ih]

private theorem ring_verdict (xs : List Nat) (ops : List Op) :
    (evalVProg (ModRing.ringModel q hq) (xs.map (intoRing hq))
      (ops.map (mapOp (intoRing hq ∘ UInt64.toNat)))).2 =
    (evalVProgModP251 xs (ops.map (mapOp UInt64.toNat)) q).2 := by
  change (evalVProg (ModRing.ringModel q hq) (xs.map (ModRing.ofNat (hq := hq)))
    (ops.map (mapOp (ModRing.ofNat (hq := hq) ∘ UInt64.toNat)))).2 = _
  have split : ops.map (mapOp (ModRing.ofNat (hq := hq) ∘ UInt64.toNat)) =
      (ops.map (mapOp UInt64.toNat)).map (mapOp (ModRing.ofNat (hq := hq))) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro op _
    cases op <;> rfl
  rw [split, residueAlg_mapOp, residueAlg_agrees hq xs]
  cases evalVProgModP251 xs (ops.map (mapOp UInt64.toNat)) q
  rfl

private theorem mapOp_ofNat_val (op : VOp (ModRing q hq)) :
    mapOp (ModRing.ofNat (hq := hq)) (mapOp ModRing.val op) = op := by
  cases op with
  | loadConst c => exact congrArg VOp.loadConst (ModRing.mk_eq (Nat.mod_eq_of_lt c.lt))
  | scaleWire k i =>
    exact congrArg (fun c => VOp.scaleWire c i) (ModRing.mk_eq (Nat.mod_eq_of_lt k.lt))
  | _ => rfl

/-- Typed entry. A program whose constants are residues compiles through
their canonical representatives. On every typed input vector of its arity
the published bytes return the verdict of Core's ring evaluator, at any
representable modulus and with the length and range guards executed on chain. -/
theorem compileEvmStack_typed (prog : List (VOp (ModRing q hq)))
    (inputs : List (ModRing q hq)) (code : List UInt8) (gas : Nat)
    (hc : compileEvmStack inputs.length (prog.map (mapOp ModRing.val)) q = some code)
    (hg : 8 * code.length + 40 ≤ gas) :
    runMountedEvm code (encodeResidues inputs) gas =
      some (evalVProg (ModRing.ringModel q hq) inputs prog).2 := by
  have back : ∀ ops : List (VOp (ModRing q hq)),
      (ops.map (mapOp ModRing.val)).map (mapOp (ModRing.ofNat (hq := hq))) = ops := by
    intro ops
    induction ops with
    | nil => rfl
    | cons op ops ih => rw [List.map_cons, List.map_cons, ih, mapOp_ofNat_val]
  rw [compileEvmStack_residues hq _ inputs code gas hc hg, ← residueAlg_mapOp, back]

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

