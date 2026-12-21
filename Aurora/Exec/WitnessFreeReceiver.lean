module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Exec.CircuitWire
public import Aurora.Exec.CircuitSigmaView

set_option autoImplicit false
set_option backward.match.sparseCases false
public section

namespace Aurora.Exec.Circuit384
open Aurora.Prelude Aurora.Exec.FieldsSoA Aurora.Exec.KeccakDuplexMerkle
open Aurora.Exec.Scaled (W Tab limbs)
open Aurora.Proof.ProvableCircuit

/-- Public executable contract. The relation is checked before materializing
the private table and does not depend on the salt or the oracle root. -/
@[expose] def proveCircuitBytes384 (s : CircuitDynamicStatement) (w : CircuitDynamicWitness) :
    Option ByteArray :=
  (proveCircuitDynamic384 s w).map (encodeCircuit384 s)

/-- The sender succeeds exactly for admissible, satisfying wire assignments.
The proof certified here is the byte array consumed by the command-line tool. -/
theorem proveCircuitBytes384_iff (s : CircuitDynamicStatement) (w : CircuitDynamicWitness) :
    ValidCircuitWitness s w = true ↔ ∃ raw, proveCircuitBytes384 s w = some raw ∧
      raw.size ≤ Wire.circuitProofBytes s.queries ∧ verifyCircuitBytes384 s raw = true ∧
      ∃ p, decodeCircuit384 s raw = some p ∧ p.root = commitCircuit384 s w := by
  constructor
  · intro hv
    obtain ⟨p,h,root,cap,decoded,ok⟩ := circuit_wire_complete s w hv
    exact ⟨_,by rw [proveCircuitBytes384,h,Option.map_some],cap,ok,p,decoded,root⟩
  · rintro ⟨_,hp,_⟩
    unfold proveCircuitBytes384 proveCircuitDynamic384 at hp
    split at hp
    · assumption
    · contradiction

/-- A successful transfer of the algebraic view includes every masked
cubic message, all three terminal hats, and the correlated correction.
The pad translation is for fixed public coins, excluding the product response and WHIR proof. -/
theorem blinded_circuit_view (s : CircuitDynamicStatement) (a b : CircuitDynamicWitness)
    (ha : ValidCircuitWitness s a = true) (hb : ValidCircuitWitness s b = true)
    (init : Digest384) :
    let τ := separation s.circuit.depth init
    let f := columns gf192RingModel s.circuit s.pubInputs a.privWires τ
    let g := columns gf192RingModel s.circuit s.pubInputs b.privWires τ
    let mask := pads s.numWires s.circuit.depth (witnessBank s a).read
    let ms := sendRounds mask s.circuit.depth (0,⟨s.circuit.depth,f⟩) init
    let tr := (replayRounds init ms).2
    let xs := tr.map Prod.snd
    proveCircuitZerocheck gf192RingModel s.circuit s.pubInputs b.privWires τ
      (translatePads gf192RingModel f g xs mask) xs =
      ⟨tr,oracleOpening gf192RingModel f mask xs⟩ := by
  intro τ f g mask ms tr xs
  have h : xs.length = s.circuit.depth := by
    unfold xs
    rw [List.length_map, ← List.length_map (f := Prod.fst) (as := tr)]
    exact (congrArg List.length (replay_messages init ms)).trans (send_length _ _ _ _)
  exact (proveCircuitZerocheck_same_view gf192RingModel s.circuit s.pubInputs _ _ τ xs mask
    (Bool.and_eq_true_iff.mp ha).2 (Bool.and_eq_true_iff.mp hb).2 h).trans
      (send_prover s a.privWires mask init)

/-- Fixed-coin algebraic view, including both product messages. The two
pad translations are bijective on the ideal mask spaces. No sampling claim
about expanding a 384-bit seed, the root or the authenticated rows follows. -/
theorem blinded_response_view (s : CircuitDynamicStatement) (a b : CircuitDynamicWitness)
    (ha : ValidCircuitWitness s a = true) (hb : ValidCircuitWitness s b = true)
    (init : Digest384) :
    let τ := separation s.circuit.depth init
    let f := columns gf192RingModel s.circuit s.pubInputs a.privWires τ
    let g := columns gf192RingModel s.circuit s.pubInputs b.privWires τ
    let bank := witnessBank s a
    let mask := pads s.numWires s.circuit.depth bank.read
    let ms := sendRounds mask s.circuit.depth (0,⟨s.circuit.depth,f⟩) init
    let seed := (replayRounds init ms).1
    let tr := (replayRounds init ms).2
    let xs := tr.map Prod.snd
    let x := atPoint gf192RingModel (m := s.circuit.depth) tr
    let w := eqAt gf192RingModel τ x
    let o := oracleOpening gf192RingModel f mask xs
    let v := atColumns gf192RingModel f x
    let v' := atColumns gf192RingModel g x
    let z := answerSeal s.base bank.read seed v w o
    let e := CircuitFS.sample (maskSeed seed o z.k0 z.k1)
    let u := ((bank.read (s.base+3),bank.read (s.base+4)),
      (bank.read (s.base+5),bank.read (s.base+6)))
    ∃ p : ResponseMasks W,
      translateResponse gf192RingModel w e v'.1 v'.2.1 v.1 v.2.1 p = u ∧
      proveCircuitZerocheck gf192RingModel s.circuit s.pubInputs b.privWires τ
        (translatePads gf192RingModel f g xs mask) xs = ⟨tr,o⟩ ∧
      preResponse w v'.1 v'.2.1 p.1.1 p.1.2 p.2.1 p.2.2 = (z.k0,z.k1) ∧
      respond w v'.1 v'.2.1 p.1.1 p.1.2 p.2.1 p.2.2 e = z := by
  intro τ f g bank mask ms seed tr xs x w o v v' z e u
  have view := respond_same_view w e v.1 v.2.1 v'.1 v'.2.1 u
  exact ⟨_,view.1,blinded_circuit_view s a b ha hb init,view.2.1,view.2.2⟩

end Aurora.Exec.Circuit384

end
