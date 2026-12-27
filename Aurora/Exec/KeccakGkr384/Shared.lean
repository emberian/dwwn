module

public import Aurora.Exec.KeccakGkr384.PlaneEval
import all Aurora.Exec.KeccakGkr384.Boundary

/-!
# Sharing one circuit commitment with the permutation reduction

The two matrices refer to the same seventeen columns at different
permutation points. A single salted circuit proof authenticates both
sets of rows and the original circuit against the root used by GKR.
These matrices are unmasked. This is a correctness protocol.
-/

set_option autoImplicit false
public section
namespace Aurora.Exec.KeccakGkr384
open Aurora.Prelude Aurora.Exec.FieldsSoA Aurora.Exec.Circuit384
open Aurora.Proof.ProvableCircuit
open Aurora.Exec.Scaled (W)
variable {p : Nat}

@[expose] def readBatch (t : Records p) (out : Bool) : Batch p :=
  fun j => if out then (unpack (t j)).2 else (unpack (t j)).1

theorem readBatch_records (x y : Batch p) (out : Bool) :
    readBatch (records x y) out = if out then y else x := by
  funext j
  cases out <;> simp only [readBatch, records, unpack_pack, Bool.false_eq_true, ↓reduceIte]

/-- The unused limb is immaterial to the 3,200 coordinates. In particular
this holds before a circuit has checked any shape or padding invariant. -/
theorem bitEval_read (t : Records p) (out : Bool) (q : Point p) (u : Point 11) :
    bitEval (records (readBatch t false) (readBatch t true)) out q u = bitEval t out q u := by
  unfold bitEval
  apply congrArg (Aurora.Proof.JaggedLayout.cubeSum1 gf192RingModel)
  funext j
  apply congrArg (gf192RingModel.mul _)
  apply congrArg (Aurora.Proof.JaggedLayout.cubeSum1 gf192RingModel)
  funext i
  apply congrArg (gf192RingModel.mul _)
  unfold boundaryBit
  split
  · rename_i hi
    cases out
    · simp only [records, Bool.false_eq_true, ↓reduceIte, Nat.zero_add,
        packedBit_input _ _ _ hi, readBatch, unpack, read_lane _ _ (show cubeIndex i / 64 < 25 by omega)]
      rfl
    · simp only [records, ↓reduceIte, packedBit_output _ _ _ hi, readBatch, unpack,
        read_lane _ _ (show cubeIndex i / 64 < 25 by omega)]
      simp only [packedBit,
        show (1600 + cubeIndex i) / 64 = 25 + cubeIndex i / 64 by omega,
        show (1600 + cubeIndex i) % 64 = cubeIndex i % 64 by omega]
  · rfl

@[expose] def GoodBatch (t : Records p) : Prop :=
  ∀ j, readBatch t true j = keccakF1600 (readBatch t false j)

@[expose] def outputPerm (p : Nat) (st root : Digest384) : Point p :=
  instances (n := 11) (outputPoint p st root)

@[expose] def outputBit (p : Nat) (st root : Digest384) : Point 11 :=
  positions (p := p) (outputPoint p st root)

@[expose] def fitsRequests (st root : Digest384) (r : Requests p) (a b : PlaneBatch) : Bool :=
  decide (r.output = planeEval a true (outputBit p st root)) &&
    decide (r.input = planeEval b false r.bit)

theorem fitsRequests_iff (st root : Digest384) (r : Requests p) (a b : PlaneBatch)
    (off : Nat) (priv : Array W)
    (h₀ : ∀ k, ∀ i < 192, a k i = honestPlanes off (permWeights (outputPerm p st root)) priv k i)
    (h₁ : ∀ k, ∀ i < 192, b k i = honestPlanes off (permWeights r.perm) priv k i) :
    fitsRequests st root r a b = true ↔ r.TrueOn st root (bankRecords p off priv) := by
  rw [fitsRequests, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq,
    planeEval_exact _ _ _ _ _ _ h₀, planeEval_exact _ _ _ _ _ _ h₁]
  rfl

@[expose] def verifyShared (p : Nat) (s : CircuitDynamicStatement) (off : Nat)
    (root : Digest384) (a b : PlaneBatch) (g raw : ByteArray) : Bool :=
  match verifyKeccakGkr384 p s.digest root g with
  | none => false
  | some r => fitsRequests s.digest root r a b &&
      verifyBindingBytes s root r.seed off (permWeights (outputPerm p s.digest root))
        (permWeights r.perm) a b raw

@[expose] def SharedCharge (s : CircuitDynamicStatement) (off : Nat) (root : Digest384)
    (r : Requests p) (a b : PlaneBatch) (t : Array W) (g : ByteArray) : Prop :=
  let q := permWeights (outputPerm p s.digest root)
  let seed := bindingContext s root r.seed
  let bank := bankRecords p off t
  BindingFlip off q a t (bindingAlpha seed off q a) ∨
  BindingFlip off (permWeights r.perm) b t
    (bindingAlpha (bindingSeed seed off q a) off (permWeights r.perm) b) ∨
  ReductionFlip s.digest root g (readBatch bank false) (readBatch bank true)

theorem shared_sound (p : Nat) (s : CircuitDynamicStatement) (off : Nat)
    (root : Digest384) (a b : PlaneBatch) (g raw : ByteArray)
    (log : PreChallenge384) (decoder : Scaled384.Decoder)
    (ok : verifyShared p s off root a b g raw = true) :
    ∃ r, verifyKeccakGkr384 p s.digest root g = some r ∧
      let z := boundStatement s root r.seed off (permWeights (outputPerm p s.digest root))
        (permWeights r.perm) a b
      ∃ π, decodeCircuit384 z raw = some π ∧ π.root = root ∧
        ((∃ w, extractCircuitWitness384 z root log = some w ∧ ValidCircuitWitness z w = true ∧
          w.privWires.size = s.numWires ∧
          s.circuit.evalClear gf192RingModel s.pubInputs w.privWires = true ∧
          (GoodBatch (bankRecords p off w.privWires) ∨ SharedCharge s off root r a b w.privWires g)) ∨
        AlgebraicCharge z π log ∨ RecursiveCharge z π log decoder) := by
  unfold verifyShared at ok
  cases e : verifyKeccakGkr384 p s.digest root g with
  | none => simp [e] at ok
  | some r =>
    simp only [e, Bool.and_eq_true] at ok
    obtain ⟨π,rd,eq,step⟩ := binding_wire_extract _ _ _ _ _ _ _ _ _ log decoder ok.2
    refine ⟨r,rfl,π,rd,eq,step.imp_left ?_⟩
    rintro ⟨w,ex,val,sz,clear,h₀,h₁⟩
    refine ⟨w,ex,val,sz,clear,?_⟩
    rcases h₀ with ha | bad
    · rcases h₁ with hb | bad
      · let t := bankRecords p off w.privWires
        have hh := (fitsRequests_iff _ _ _ _ _ off w.privWires ha hb).mp ok.1
        by_cases wrong : ∃ j, readBatch t true j ≠ keccakF1600 (readBatch t false j)
        · refine .inr (.inr (.inr ((verifyKeccakGkr384_sound _ _ _ _ _ _ e wrong).resolve_left ?_)))
          intro nope
          apply nope
          simp only [Requests.TrueOn, bitEval_read]
          exact hh
        · exact .inl fun j => Decidable.not_not.mp fun h => wrong ⟨j,h⟩
      · exact .inr (.inr (.inl bad))
    · exact .inr (.inl bad)

theorem shared_complete (p : Nat) (s : CircuitDynamicStatement) (off : Nat)
    (w : CircuitDynamicWitness) (valid : ValidCircuitWitness s w = true)
    (fits : off + 17*2^p ≤ s.numWires)
    (room : s.circuit.rows.length + 34 ≤ CircuitDynamicStatement.maxBank)
    (budget : s.words.length + 17*(15+4*2^p) + 17*(15+4*2^p) ≤ CircuitDynamicStatement.maxWords)
    (good : GoodBatch (bankRecords p off w.privWires)) :
    let root := bindingRoot s w
    let t := bankRecords p off w.privWires
    let g := encodeProof s.digest root
      (proveKeccakGkr384 s.digest root (readBatch t false) (readBatch t true))
    ∃ r, verifyKeccakGkr384 p s.digest root g = some r ∧
      let ws := permWeights (outputPerm p s.digest root)
      let us := permWeights r.perm
      let a := honestPlanes off ws w.privWires
      let b := honestPlanes off us w.privWires
      ∃ raw, proveCircuitBytes384 (boundStatement s root r.seed off ws us a b) w = some raw ∧
        raw.size ≤ Wire.circuitProofBytes s.queries ∧ verifyShared p s off root a b g raw = true := by
  intro root t g
  obtain ⟨_,r,ok,truth⟩ := proveKeccakGkr384_complete s.digest root
    (readBatch t false) (readBatch t true) good
  refine ⟨r,ok,?_⟩
  intro ws us a b
  have l : ws.length = 2^p := permWeights_length _
  have m : us.length = 2^p := permWeights_length _
  obtain ⟨raw,pr,sz,ver⟩ := binding_wire_complete s w r.seed off ws us valid
    (by rwa [l]) (by rwa [m]) room (by rwa [l,m])
  refine ⟨raw,pr,sz,?_⟩
  have checked : verifyKeccakGkr384 p s.digest root g = some r := ok
  rw [verifyShared,checked]
  refine Bool.and_eq_true_iff.mpr ⟨?_,ver⟩
  apply (fitsRequests_iff _ _ _ _ _ off w.privWires (fun _ _ _ => rfl) (fun _ _ _ => rfl)).mpr
  simp only [Requests.TrueOn, bitEval_read] at truth
  exact truth

end Aurora.Exec.KeccakGkr384
end
