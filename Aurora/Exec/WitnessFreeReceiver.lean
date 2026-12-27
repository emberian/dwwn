module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Exec.CircuitWire
public import Aurora.Exec.CircuitSigmaView
public import Aurora.Exec.CircuitStage0RomZk
public import Aurora.Exec.CircuitExample

/-!
# Witness-free byte contract and whole-view zero-knowledge bijections

`proveCircuitBytes384_iff` certifies completeness and admission on the exact
serialized `.aprf` byte stream verified by `verifyCircuitBytes384`.

For privacy on the ideal Stage-0 pad and companion-mask spaces (at any fixed
post-commitment coin seed `init : Digest384`, without making any PRG claim
about expanding a 384-bit `hidingSalt`):
- `blinded_circuit_view` translates the `3 * s.circuit.depth + 3` cubic and
  terminal `SealC` pads (`translatePads`).
- `blinded_response_view` adjoins the four `SealC` product response pads
  (`translateResponse`).
- `blinded_whole_circuit_view` (defined in `Aurora.Exec.CircuitWholeViewZk`
  and specialized below in `blinded_whole_view_witnessBank`) proves the full
  involutive bijection on `(f_wit pads, f_mask)` across the entire multi-stage
  2-table salted WHIR recursion: `messages`, `opening`, `response`,
  `maskEval` (`σ`), combiner `γ`, all recursive WHIR stages `1 .. end`, and
  Stage 0's sumcheck messages, Stage-1 root, DEEP OOD answer, query indices,
  and raw opened 2-table coset rows, leaf salts, and leaf digests are all
  identical between any two valid witnesses `a` and `b`.
-/

set_option autoImplicit false
set_option backward.match.sparseCases false
public section

namespace Aurora.Exec.Circuit384
open Aurora.Prelude Aurora.Exec.FieldsSoA Aurora.Exec.KeccakDuplexMerkle
open Aurora.Exec.Scaled (W Tab limbs)
open Aurora.Proof.ProvableCircuit

/-- Fixed-coin zerocheck and terminal-opening projection of the pad translation.
For the product response and full multi-stage `[f_wit, f_mask]` WHIR bijection,
see `blinded_response_view` and `blinded_whole_circuit_view`. -/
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

/-- Fixed-coin algebraic view through both `SealC` product messages. Both pad
translations are involutive bijections on their ideal mask spaces; the full
multi-stage `[f_wit, f_mask]` WHIR extension is `blinded_whole_circuit_view`. -/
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

/-- Specialization of `blinded_whole_circuit_view` to `(witnessBank s a).read`
and `(maskBank s a).read`. -/
theorem blinded_whole_view_witnessBank (s : CircuitDynamicStatement)
    (a b : CircuitDynamicWitness) (ha : ValidCircuitWitness s a = true)
    (hb : ValidCircuitWitness s b = true) (init : Digest384) :
    let f_a := (witnessBank s a).read
    let f_mask := (maskBank s a).read
    let salts := witnessSalts a
    let outPair := translateWholeView s a b init salts (f_a, f_mask)
    let f_b := outPair.1
    let f_mask' := outPair.2
    let tree_a := Scaled384.commitSalted s.depth 2 (salts 0) [f_a, f_mask]
    let tree_b := Scaled384.commitSalted s.depth 2 (salts 0) [f_b, f_mask']
    let τ := separation s.circuit.depth init
    let ms_a := sendRounds (pads s.numWires s.circuit.depth f_a) s.circuit.depth
      (0, ⟨s.circuit.depth, columns gf192RingModel s.circuit s.pubInputs a.privWires τ⟩) init
    let ms_b := sendRounds (pads s.numWires s.circuit.depth f_b) s.circuit.depth
      (0, ⟨s.circuit.depth, columns gf192RingModel s.circuit s.pubInputs b.privWires τ⟩) init
    let log_a := replayRounds init ms_a
    let log_b := replayRounds init ms_b
    let p_a := finishProof s a.privWires f_a f_mask salts tree_a τ ms_a log_a.1 log_a.2
    let p_b := finishProof s b.privWires f_b f_mask' salts tree_b τ ms_b log_b.1 log_b.2
    (∀ i < s.numWires, f_b i = b.privWires[i]?.getD gf192Zero) ∧
    translateWholeView s b a init salts (f_b, f_mask') = (f_a, f_mask) ∧
    p_b.messages = p_a.messages ∧
    p_b.opening = p_a.opening ∧
    p_b.response = p_a.response ∧
    p_b.maskEval = p_a.maskEval ∧
    p_b.stages.tail = p_a.stages.tail ∧
    ∃ st0_a st0_b,
      p_a.stages.head? = some st0_a ∧
      p_b.stages.head? = some st0_b ∧
      st0_b.messages = st0_a.messages ∧
      st0_b.root = st0_a.root ∧
      st0_b.ood = st0_a.ood ∧
      st0_b.opening.rows = st0_a.opening.rows ∧
      st0_b.opening.salts = st0_a.opening.salts ∧
      st0_b.opening.path.indices = st0_a.opening.path.indices := by
  have hwires : ∀ i < s.numWires, (witnessBank s a).read i = a.privWires[i]?.getD gf192Zero := by
    intro i hi
    rw [witnessBank, Scaled.materialize_eq, ite_eq_left hi]
  obtain ⟨hw, _, hinv, _, hm, ho, hr, hmk, _, htl, st0_a, st0_b, hhA, hhB,
    hm0, hr0, hood0, hrows0, hsalts0, _, hidx0, _⟩ :=
    blinded_whole_circuit_view s a b ha hb init (witnessSalts a)
      (witnessBank s a).read (maskBank s a).read hwires
  exact ⟨hw, hinv, hm, ho, hr, hmk, htl, st0_a, st0_b, hhA, hhB,
    hm0, hr0, hood0, hrows0, hsalts0, hidx0⟩

/-- A byte observer receives the canonical encoding of the *entire* ROM proof.
The left budget covers statement and root challenges and the right one direct
queries to the leaf table, whose keys are the salt and the encoded row that
`rowHashSalted` hashes. The ideal side uses the other witness under the same
coins and the involution of `blinded_stage0_rom`. -/
theorem blinded_whole_bytes_tv (s : CircuitDynamicStatement) (a b : CircuitDynamicWitness)
    (ha : ValidCircuitWitness s a = true) (hb : ValidCircuitWitness s b = true)
    (rest : Scaled384.SaltSource) (u : Tab × Tab)
    (hw : ∀ i < s.numWires, u.1 i = a.privWires[i]?.getD gf192Zero)
    {d : Nat} (encode : Scaled.Payload → Fin d)
    (A : ByteArray → Stage0Rom.Test (2^384) (Stage0Rom.domain s d) (2^384))
    {qInit qRo : Nat}
    (budget : ∀ raw, Aurora.Prob.OwlAgility.WithinBudget ⟨qInit,qRo⟩ (A raw)) :
    let obs : Stage0Rom.Distinguisher s d := fun _ p => A (encodeCircuit384 s p)
    let N := Stage0Rom.count s
    let n := N - Scaled384.stageCount (Scaled.remain s.depth) 2 s.queries
    Aurora.Prob.FinProb.QProb.le (Aurora.Prob.FinProb.SampleDist.tv
      (Stage0Rom.realRo s a rest u encode obs) (Stage0Rom.idealRo s a b rest u encode obs))
      (Aurora.Prob.OwlAgility.roPrfAdvBound (N * (N - 1) / 2 + n * qRo) (2^384)
        Stage0Rom.positive) := by
  intro obs N n
  exact Stage0Rom.whole_view_tv s a b ha hb rest u hw encode obs
    (qInit := qInit) (fun _ p => budget (encodeCircuit384 s p))

/-- Specialization of `blinded_whole_bytes_tv` to the canonical injective
`Stage0Rom.encodeStage0Row (Scaled.width s.depth)`, covering all `2 * 2^(width s.depth)`
`GF192Word` cells hashed by `Scaled384.rowHashSalted` with zero free `encode` gap. -/
theorem blinded_whole_bytes_tv_stage0Row (s : CircuitDynamicStatement)
    (a b : CircuitDynamicWitness)
    (ha : ValidCircuitWitness s a = true) (hb : ValidCircuitWitness s b = true)
    (rest : Scaled384.SaltSource) (u : Tab × Tab)
    (hw : ∀ i < s.numWires, u.1 i = a.privWires[i]?.getD gf192Zero)
    (A : ByteArray →
      Stage0Rom.Test (2^384) (Stage0Rom.domain s (Stage0Rom.stage0RowCard (Scaled.width s.depth)))
        (2^384))
    {qInit qRo : Nat}
    (budget : ∀ raw, Aurora.Prob.OwlAgility.WithinBudget ⟨qInit, qRo⟩ (A raw)) :
    let encode := Stage0Rom.encodeStage0Row (Scaled.width s.depth)
    let obs : Stage0Rom.Distinguisher s (Stage0Rom.stage0RowCard (Scaled.width s.depth)) :=
      fun _ p => A (encodeCircuit384 s p)
    let N := Stage0Rom.count s
    let n := N - Scaled384.stageCount (Scaled.remain s.depth) 2 s.queries
    Aurora.Prob.FinProb.QProb.le (Aurora.Prob.FinProb.SampleDist.tv
      (Stage0Rom.realRo s a rest u encode obs) (Stage0Rom.idealRo s a b rest u encode obs))
      (Aurora.Prob.OwlAgility.roPrfAdvBound (N * (N - 1) / 2 + n * qRo) (2^384)
        Stage0Rom.positive) :=
  blinded_whole_bytes_tv s a b ha hb rest u hw
    (Stage0Rom.encodeStage0Row (Scaled.width s.depth)) A budget

/-- Concrete non-vacuity witness for `blinded_whole_bytes_tv_stage0Row`:
an admitted `factorStatement` with two distinct valid witnesses `w₁ ≠ w₂` (`#[x, y]` vs `#[y, x]`),
the canonical injective 96-limb `Stage0Rom.encodeStage0Row 4` key encoder, and a 1-query ROM
byte observer (`qRo = 1`, `N = 2048` Stage-0 leaves, `n = 1792` unopened leaves). -/
theorem blinded_whole_bytes_tv_stage0Row_witness :
    let x : W := ⟨0x1234, 0x77, 0x5⟩
    let y : W := ⟨0xbeef, 0x1, 0x9⟩
    let s := factorStatement (gf192MulExec x y) (gf192AddExec x y) ⟨1, 2, 3, 4⟩
    let a : CircuitDynamicWitness := ⟨#[x, y], default⟩
    let b : CircuitDynamicWitness := ⟨#[y, x], default⟩
    let u : Tab × Tab := ((witnessBank s a).read, (maskBank s a).read)
    let encode := Stage0Rom.encodeStage0Row (Scaled.width s.depth)
    let A : ByteArray →
        Stage0Rom.Test (2^384) (Stage0Rom.domain s (Stage0Rom.stage0RowCard (Scaled.width s.depth)))
          (2^384) :=
      fun raw => .query
        (.inr (⟨0, Stage0Rom.positive⟩, Stage0Rom.address s (encode (Stage0Rom.rows s u 0))))
        (fun reply => .pure (reply.val == raw.size))
    a ≠ b ∧
    ValidCircuitWitness s a = true ∧
    ValidCircuitWitness s b = true ∧
    Scaled.width s.depth = 4 ∧
    Stage0Rom.count s = 2048 ∧
    Stage0Rom.count s - Scaled384.stageCount (Scaled.remain s.depth) 2 s.queries = 1792 ∧
    Aurora.Prob.FinProb.QProb.le
      (Aurora.Prob.FinProb.SampleDist.tv
        (Stage0Rom.realRo s a (witnessSalts a) u encode (fun _ p => A (encodeCircuit384 s p)))
        (Stage0Rom.idealRo s a b (witnessSalts a) u encode (fun _ p => A (encodeCircuit384 s p))))
      (Aurora.Prob.OwlAgility.roPrfAdvBound (2048 * 2047 / 2 + 1792 * 1) (2^384)
        Stage0Rom.positive) := by
  intro x y s a b u encode A
  have hNe : a ≠ b := by
    intro h
    have h0 := congrArg (fun w : CircuitDynamicWitness => (w.privWires[0]?.getD gf192Zero).w0) h
    exact (show (0x1234 : UInt64) ≠ 0xbeef by decide) h0
  have ha : ValidCircuitWitness s a = true :=
    (factorStatement_valid _ _ _ _ _).mpr ⟨rfl, rfl⟩
  have hb : ValidCircuitWitness s b = true :=
    (factorStatement_valid _ _ _ _ _).mpr ⟨gf192RingModel.mul_comm y x, gf192RingModel.add_comm y x⟩
  have hw : ∀ i < s.numWires, u.1 i = a.privWires[i]?.getD gf192Zero := by
    intro i hi
    rw [show u.1 = (witnessBank s a).read from rfl, witnessBank, Scaled.materialize_eq, ite_eq_left hi]
  have hDepth : s.depth = 13 := by decide
  have hWidth : Scaled.width s.depth = 4 := by rw [hDepth]; decide
  have hCount : Stage0Rom.count s = 2048 := by
    simp only [Stage0Rom.count, hDepth]; decide
  have hUnop : Stage0Rom.count s - Scaled384.stageCount (Scaled.remain s.depth) 2 s.queries = 1792 := by
    rw [hCount, hDepth]; decide
  have hBudget : ∀ raw, Aurora.Prob.OwlAgility.WithinBudget ⟨0, 1⟩ (A raw) :=
    fun raw => .queryRight _ _ fun _ => .pure _ _
  have hTv := blinded_whole_bytes_tv_stage0Row s a b ha hb (witnessSalts a) u hw A hBudget
  dsimp only at hTv
  rw [hUnop, hCount] at hTv
  exact ⟨hNe, ha, hb, hWidth, hCount, hUnop, hTv⟩

end Aurora.Exec.Circuit384

end
