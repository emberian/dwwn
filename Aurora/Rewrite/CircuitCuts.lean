module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Rewrite.ArenaPlan
public import Aurora.Exec.CircuitVerifier
public import Std.Data.HashMap.Basic

/-!
# Sparse GF(2^192) circuits through the shared verifier arena

The arena has 64-bit literal slots. For field programs these hold indices
into the full source coefficient pool. Its zero entry also covers 0-x
introduced by the arena. The compiler replays the entire source with the
inverse lookup before accepting the arena's output.
-/

set_option autoImplicit false
public section
namespace Aurora.DynamicCli

open Aurora.Core.Syntax Aurora.Exec.Circuit384 Aurora.Exec.FieldsSoA
open Aurora.Proof.ProvableCircuit Aurora.Rewrite.ArenaCuts Aurora.Target.Receiver

@[expose] def internCoefficients (ops : List (VOp GF2_192)) :
    Array GF2_192 × List (VOp UInt64) := Id.run do
  let mut pool := #[GF2_192.zero]
  let mut index : Std.HashMap (List UInt64) UInt64 :=
    ({} : Std.HashMap (List UInt64) UInt64).insert GF2_192.zero.encodeWords 0
  let mut encoded := #[]
  for op in ops do
    match op with
    | .loadConst k | .scaleWire k _ =>
      let key := k.encodeWords
      if !index.contains key then
        index := index.insert key pool.size.toUInt64
        pool := pool.push k
    | _ => pure ()
    encoded := encoded.push (mapOp (fun k => index.getD k.encodeWords 0) op)
  return (pool, encoded.toList)

@[expose] def decodeCoefficient (pool : Array GF2_192) (i : UInt64) :=
  pool[i.toNat]?.getD GF2_192.zero

/-- On success the first component is the algebraic target tape. The price
and mask come from the checked plan used to emit that very tape. -/
@[expose] def compileCircuitCuts (arity : Nat) (ops : List (VOp GF2_192))
    (maxDeg width : Nat) : Except String (List (VOp GF2_192) × Nat × List Bool) :=
  let (pool, encoded) := internCoefficients ops
  if decodeCoefficient pool 0 = GF2_192.zero ∧ encoded.map (mapOp (decodeCoefficient pool)) = ops then
    match compileArenaCuts arity encoded maxDeg width with
    | .error msg => .error msg
    | .ok plan =>
      let target := plan.ops.map (mapOp (decodeCoefficient pool))
      if checkVProgWellScoped arity target then .ok (target, plan.price, plan.mask)
      else .error "ill-scoped GF(2^192) replay"
  else .error "field coefficient pool failed round-trip"

/-- Arbitrary coefficients and arbitrary assignments, including the two
upper limbs. No correctness assumption about the hash map. -/
theorem compileCircuitCuts_sound (arity : Nat) (ops : List (VOp GF2_192))
    (cap width : Nat) (target : List (VOp GF2_192)) (price : Nat) (mask : List Bool)
    (h : compileCircuitCuts arity ops cap width = .ok (target, price, mask))
    (inputs : List GF2_192) :
    checkVProgWellScoped arity target = true ∧
      (evalVProg GF2_192.ringModel inputs target).2 = (evalVProg GF2_192.ringModel inputs ops).2 := by
  unfold compileCircuitCuts at h
  dsimp only at h
  split at h
  · rename_i roundtrip
    split at h
    · contradiction
    · rename_i plan accepted
      split at h
      · rename_i scopedOk
        cases h
        have agree := compileArenaCuts_mapped accepted GF2_192.ringModel _ roundtrip.1 inputs
        rw [roundtrip.2] at agree
        exact ⟨scopedOk, agree⟩
      · contradiction
  · contradiction

theorem compileCircuitCuts_evalClear (pubIn w : Array GF192Word) (c : ProvableCircuit GF192Word)
    (arity cap width : Nat) (target : List (VOp GF2_192)) (price : Nat) (mask : List Bool)
    (h : compileCircuitCuts arity (emitRows pubIn 0 c.rows) cap width = .ok (target, price, mask)) :
    (evalVProg GF2_192.ringModel (w.toList.map toSyntaxGF192) target).2 =
      c.evalClear gf192RingModel pubIn w :=
  (compileCircuitCuts_sound _ _ _ _ _ _ _ h _).2.trans (emitRows_evalClear pubIn w c)

end Aurora.DynamicCli
end
