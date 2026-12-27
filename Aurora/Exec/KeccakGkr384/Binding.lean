module

public import Aurora.Exec.KeccakGkr384.Bridge
public import Aurora.Exec.CircuitKnowledgeWire

/-!
# Binding transposed Keccak planes to the circuit's witness bank

Each of the seventeen packed positions is a strided column of the same
private bank. A single challenge, sampled after the complete matrix, gives
seventeen rank-one equalities at each point. This module takes the planes as parameters
and does not change the circuit wire format.
-/

set_option autoImplicit false
public section
namespace Aurora.Exec.KeccakGkr384

open Aurora.Prelude Aurora.Exec.FieldsSoA Aurora.Proof.ProvableCircuit
open Aurora.Exec.PrivateWorkloads Aurora.Exec.Circuit384
open Aurora.Exec.InCircuitJoinSplit (Holds holds_append)
open Aurora.Exec.Scaled (limbs)

@[expose] def wireCells (ports : List (W × Nat)) (priv : Array W) : List (W × W) :=
  ports.map fun p => (p.1, priv[p.2]?.getD gf192Zero)

@[expose] def bridgeAffine (alpha : W) (ports : List (W × Nat)) : SparseAffine W :=
  ⟨gf192Zero, [], ports.map fun p => (p.2, bridgeWeight alpha p.1)⟩

@[expose] def bridgeRow (alpha : W) (ports : List (W × Nat)) (f : Nat → W) : GateRow W :=
  eqRow (affConst (bridgeClaim alpha f)) (bridgeAffine alpha ports)

theorem bridgeAffine_eval (alpha : W) (ports : List (W × Nat)) (pub priv : Array W) :
    evalAff (bridgeAffine alpha ports) pub priv = bridgeOpening alpha (wireCells ports priv) := by
  induction ports with
  | nil => rfl
  | cons p ps ih =>
    simp only [evalAff, bridgeAffine, SparseAffine.eval, List.foldr_nil, List.map_cons,
      List.foldr_cons, wireCells] at ih ⊢
    rw [ih, bridgeOpening]
    rfl

theorem bridgeRow_iff (alpha : W) (ports : List (W × Nat)) (f : Nat → W) (pub priv : Array W) :
    rowHolds (bridgeRow alpha ports f) pub priv ↔
      bridgeClaim alpha f = bridgeOpening alpha (wireCells ports priv) := by
  rw [bridgeRow, eqRow_iff, evalAff_const, bridgeAffine_eval]

theorem bridgeRow_extract (alpha : W) (ports : List (W × Nat)) (f : Nat → W) (pub priv : Array W)
    (ok : rowHolds (bridgeRow alpha ports f) pub priv) :
    (∀ i < 192, f i = planes (wireCells ports priv) i) ∨
      BridgeFlip (wireCells ports priv) f alpha := by
  by_cases h : ∃ i < 192, f i ≠ planes (wireCells ports priv) i
  · exact .inr ⟨h,(bridgeRow_iff _ _ _ _ _).mp ok⟩
  · exact .inl fun i hi => Decidable.not_not.mp fun ne => h ⟨i,hi,ne⟩

abbrev PlaneBatch := Fin 17 → Nat → W

@[expose] def slotPorts (start : Nat) (weights : List W) (k : Fin 17) : List (W × Nat) :=
  List.ofFn fun j : Fin weights.length => (weights[j], start + 17*j.val + k.val)

theorem slotPorts_fits (start : Nat) (weights : List W) (k : Fin 17) (n : Nat)
    (fits : start + 17*weights.length ≤ n) (p : W × Nat) (hp : p ∈ slotPorts start weights k) :
    p.2 < n := by
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hp
  dsimp only
  omega

@[expose] def honestPlanes (start : Nat) (weights : List W) (priv : Array W) : PlaneBatch :=
  fun k => planes (wireCells (slotPorts start weights k) priv)

/-- Materialize the 17 by 192 matrix before transposing. Returning a
concrete array keeps construction outside the individual scalar reads. -/
@[noinline, expose] def cachePlanes (fs : PlaneBatch) : Array (Array W) :=
  Array.ofFn fun k : Fin 17 => Array.ofFn fun i : Fin 192 => fs k i.val

/-- Higher indices preserve the original total function. All transposed
entries are obtained directly from the concrete cache. -/
@[noinline, expose] def readPlaneTable (data : Array (Array W)) (fs : PlaneBatch)
    (k : Fin 17) (i : Nat) : W :=
  if i < 192 then (data[k.val]?.getD #[])[i]?.getD gf192Zero else fs k i

theorem cachePlanes_eq (fs : PlaneBatch) : readPlaneTable (cachePlanes fs) fs = fs := by
  funext k i
  unfold readPlaneTable
  split
  · rename_i h
    rw [cachePlanes, Array.getElem?_ofFn, dite_eq_left k.isLt, Option.getD_some,
      Array.getElem?_ofFn, dite_eq_left h, Option.getD_some]
  · rfl

@[expose] def bindingValues (fs : PlaneBatch) : List W :=
  List.ofFn fun j : Fin (17*192) => fs ⟨j.val/192, by omega⟩ (j.val%192)

theorem bindingValues_length (fs : PlaneBatch) : (bindingValues fs).length = 17*192 :=
  List.length_ofFn

@[expose] def bindingFrame (start : Nat) (weights : List W) (fs : PlaneBatch) : List UInt64 :=
  [UInt64.ofNat start, UInt64.ofNat weights.length] ++ weights.flatMap limbs ++
    (bindingValues fs).flatMap limbs

/-- The caller chains the preceding GKR transcript from the original
statement digest and the Stage-0 root. Include start and all public weights
in the frame before the row-major 17 by 192 matrix of field elements. -/
@[expose] def bindingSeed (prev : Digest384) (start : Nat) (weights : List W) (fs : PlaneBatch) :=
  CircuitFS.step prev 0x4b4752504c414e45 (bindingFrame start weights fs)

private theorem flatMap_limbs_inj {xs ys : List W}
    (h : xs.flatMap limbs = ys.flatMap limbs) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys => simp [limbs] at h
  | cons x xs ih =>
    cases ys with
    | nil => simp [limbs] at h
    | cons y ys =>
      simp only [List.flatMap_cons, limbs, List.cons_append, List.nil_append,
        List.cons.injEq] at h
      obtain ⟨h0, h1, h2, htail⟩ := h
      obtain ⟨a0, a1, a2⟩ := x
      obtain ⟨b0, b1, b2⟩ := y
      subst h0; subst h1; subst h2
      exact congrArg (List.cons _) (ih htail)

private theorem uint64_ofNat_inj {a b : Nat} (ha : a < 2^64) (hb : b < 2^64)
    (h : UInt64.ofNat a = UInt64.ofNat b) : a = b := by
  have ht := congrArg UInt64.toNat h
  rwa [UInt64.toNat_ofNat_of_lt' ha, UInt64.toNat_ofNat_of_lt' hb] at ht

theorem bindingFrame_injective {start₁ start₂ : Nat} {weights₁ weights₂ : List W}
    {fs₁ fs₂ : PlaneBatch}
    (hs₁ : start₁ < 2^64) (hs₂ : start₂ < 2^64)
    (hw₁ : weights₁.length < 2^64) (hw₂ : weights₂.length < 2^64)
    (h : bindingFrame start₁ weights₁ fs₁ = bindingFrame start₂ weights₂ fs₂) :
    start₁ = start₂ ∧ weights₁ = weights₂ ∧ ∀ k, ∀ i < 192, fs₁ k i = fs₂ k i := by
  simp only [bindingFrame, List.cons_append, List.nil_append, List.cons.injEq] at h
  obtain ⟨hStart, hLen, hRest⟩ := h
  have eqStart : start₁ = start₂ := uint64_ofNat_inj hs₁ hs₂ hStart
  have eqLen : weights₁.length = weights₂.length := uint64_ofNat_inj hw₁ hw₂ hLen
  have hFlatLen : (weights₁.flatMap limbs).length = (weights₂.flatMap limbs).length := by
    rw [flatMap_limbs_length, flatMap_limbs_length, eqLen]
  obtain ⟨hWeightsFlat, hValsFlat⟩ := List.append_inj hRest hFlatLen
  have eqWeights : weights₁ = weights₂ := flatMap_limbs_inj hWeightsFlat
  have eqVals : bindingValues fs₁ = bindingValues fs₂ := flatMap_limbs_inj hValsFlat
  refine ⟨eqStart, eqWeights, ?_⟩
  intro k i hi
  have hj : 192 * k.val + i < 17 * 192 := by omega
  have get := congrArg (fun l : List W => l[192 * k.val + i]?) eqVals
  rw [List.getElem?_eq_getElem (by rw [bindingValues_length]; exact hj),
      List.getElem?_eq_getElem (by rw [bindingValues_length]; exact hj),
      Option.some.injEq] at get
  simp only [bindingValues, List.getElem_ofFn,
    show (192 * k.val + i) / 192 = k.val by omega,
    show (192 * k.val + i) % 192 = i by omega] at get
  exact get

theorem bindingSeed_binding {prev₁ prev₂ : Digest384} {start₁ start₂ : Nat}
    {weights₁ weights₂ : List W} {fs₁ fs₂ : PlaneBatch}
    (hs₁ : start₁ < 2^64) (hs₂ : start₂ < 2^64)
    (hw₁ : weights₁.length < 2^64) (hw₂ : weights₂.length < 2^64)
    (h : bindingSeed prev₁ start₁ weights₁ fs₁ = bindingSeed prev₂ start₂ weights₂ fs₂) :
    (prev₁ = prev₂ ∧ start₁ = start₂ ∧ weights₁ = weights₂ ∧
      ∀ k, ∀ i < 192, fs₁ k i = fs₂ k i) ∨
    ((prev₁ ≠ prev₂ ∨ bindingFrame start₁ weights₁ fs₁ ≠ bindingFrame start₂ weights₂ fs₂) ∧
      CircuitFS.step prev₁ 0x4b4752504c414e45 (bindingFrame start₁ weights₁ fs₁) =
        CircuitFS.step prev₂ 0x4b4752504c414e45 (bindingFrame start₂ weights₂ fs₂)) := by
  by_cases hp : prev₁ = prev₂
  · by_cases hf : bindingFrame start₁ weights₁ fs₁ = bindingFrame start₂ weights₂ fs₂
    · obtain ⟨hst, hw, hfs⟩ := bindingFrame_injective hs₁ hs₂ hw₁ hw₂ hf
      exact .inl ⟨hp, hst, hw, hfs⟩
    · exact .inr ⟨.inr hf, h⟩
  · exact .inr ⟨.inl hp, h⟩

@[expose] def bindingAlpha (prev : Digest384) (start : Nat) (weights : List W) (fs : PlaneBatch) :=
  CircuitFS.sample (bindingSeed prev start weights fs)

@[expose] def bindingRowsAt (alpha : W) (start : Nat) (weights : List W) (fs : PlaneBatch) :=
  List.ofFn fun k : Fin 17 => bridgeRow alpha (slotPorts start weights k) (fs k)

@[expose] def bindingRows (prev : Digest384) (start : Nat) (weights : List W) (fs : PlaneBatch) :=
  let table := cachePlanes fs
  let batch := readPlaneTable table fs
  bindingRowsAt (bindingAlpha prev start weights batch) start weights batch

theorem bindingRows_length (prev : Digest384) (start : Nat) (weights : List W) (fs : PlaneBatch) :
    (bindingRows prev start weights fs).length = 17 := List.length_ofFn

theorem bindingRowsAt_iff (alpha : W) (start : Nat) (weights : List W) (fs : PlaneBatch)
    (pub priv : Array W) :
    Holds pub priv (bindingRowsAt alpha start weights fs) ↔
      ∀ k, bridgeClaim alpha (fs k) =
        bridgeOpening alpha (wireCells (slotPorts start weights k) priv) := by
  constructor
  · intro rows k
    exact (bridgeRow_iff _ _ _ _ _).mp (rows _ (List.mem_ofFn.mpr ⟨k,rfl⟩))
  · intro ok row hr
    obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hr
    exact (bridgeRow_iff _ _ _ _ _).mpr (ok k)

theorem bindingRows_complete (prev : Digest384) (start : Nat) (weights : List W)
    (pub priv : Array W) :
    Holds pub priv (bindingRows prev start weights (honestPlanes start weights priv)) := by
  simp only [bindingRows, cachePlanes_eq, bindingRowsAt_iff]
  exact fun k => bridge_complete _ _

/-- All seventeen equations must hold at the same challenge. A fixed
incorrect matrix has a fixed incorrect slot, so the count remains 191. -/
@[expose] def BindingFlip (start : Nat) (weights : List W) (fs : PlaneBatch)
    (priv : Array W) (alpha : W) : Prop :=
  (∃ k, ∃ i < 192, fs k i ≠ honestPlanes start weights priv k i) ∧
    ∀ k, bridgeClaim alpha (fs k) = bridgeOpening alpha (wireCells (slotPorts start weights k) priv)

/-- A genuine single-permutation column. At the zero challenge the
constant transpose coefficient is the low bit of each plane. The other
coefficients impose independent constraints. -/
theorem bindingFlip_witness :
    BindingFlip 0 [gf192One] (fun _ _ => ⟨2,0,0⟩) (Array.replicate 17 gf192Zero) gf192Zero := by
  have cells (k : Fin 17) :
      wireCells (slotPorts 0 [gf192One] k) (Array.replicate 17 gf192Zero) =
        [(gf192One,gf192Zero)] := by
    change [(gf192One, (Array.replicate 17 gf192Zero)[0+17*0+k.val]?.getD gf192Zero)] = _
    simp [Array.getElem?_replicate,k.isLt]
  constructor
  · refine ⟨0,0,by decide,?_⟩
    rw [honestPlanes,cells,planes,planes]
    change (⟨2,0,0⟩ : W) ≠ gf192RingModel.add
      (gf192RingModel.mul gf192One gf192RingModel.zero) gf192RingModel.zero
    rw [gf192RingModel.mul_zero,gf192RingModel.add_zero]
    exact fun h => absurd (congrArg GF192Word.w0 h) (by decide)
  · intro k
    rw [cells,bridgeOpening,bridgeOpening]
    have z (x : W) : gf192RingModel.mul x gf192Zero = gf192Zero := gf192RingModel.mul_zero x
    have z' (x : W) : gf192RingModel.mul gf192Zero x = gf192Zero := gf192RingModel.zero_mul x
    rw [z,bridgeClaim,List.ofFn_succ,horner,z']
    apply congrArg (fun x => gf192RingModel.add x gf192Zero)
    apply cellBit_ext
    intro i hi
    rw [bitTranspose_entry _ _ _ hi]
    exact (show cellBit (⟨2,0,0⟩ : W) 0 = gf192Zero from rfl).trans
      (show cellBit gf192Zero i = gf192Zero by
        rw [cellBit]
        have e : limb gf192Zero (i/64) = 0 := by unfold limb; split <;> first | rfl | split <;> rfl
        rw [e]
        change PrivateWorkloads.ofBit ((0#64).getLsbD (i%64)) = _
        rw [BitVec.getLsbD_zero]
        rfl).symm

theorem binding_flip_le (start : Nat) (weights : List W) (fs : PlaneBatch)
    (priv : Array W) (coins : List W) (nd : coins.Nodup)
    (flips : ∀ a ∈ coins, BindingFlip start weights fs priv a) : coins.length ≤ 191 := by
  cases coins with
  | nil => decide
  | cons a rest =>
    obtain ⟨k,bad⟩ := (flips a (.head _)).1
    exact bridge_flip_le (wireCells (slotPorts start weights k) priv) (fs k) _ nd
      fun b hb => ⟨bad,(flips b hb).2 k⟩

@[expose] def withBinding (s : CircuitDynamicStatement) (prev : Digest384)
    (start : Nat) (weights : List W) (fs : PlaneBatch) : CircuitDynamicStatement :=
  {s with circuit := {s.circuit with rows := s.circuit.rows ++ bindingRows prev start weights fs}}

theorem withBinding_valid_iff (s : CircuitDynamicStatement) (prev : Digest384) (start : Nat)
    (weights : List W) (fs : PlaneBatch) (w : CircuitDynamicWitness) :
    ValidCircuitWitness (withBinding s prev start weights fs) w = true ↔
      (withBinding s prev start weights fs).admitted = true ∧ w.privWires.size = s.numWires ∧
      s.circuit.evalClear gf192RingModel s.pubInputs w.privWires = true ∧
      Holds s.pubInputs w.privWires (bindingRows prev start weights fs) := by
  simp only [ValidCircuitWitness, Bool.and_eq_true, decide_eq_true_eq,
    ProvableCircuit.evalClear_iff_rows, and_assoc]
  exact and_congr_right fun _ => and_congr_right fun _ =>
    holds_append s.pubInputs w.privWires s.circuit.rows (bindingRows prev start weights fs)

theorem binding_complete (s : CircuitDynamicStatement) (prev : Digest384)
    (start : Nat) (weights : List W) (w : CircuitDynamicWitness)
    (valid : ValidCircuitWitness s w = true)
    (adm : (withBinding s prev start weights (honestPlanes start weights w.privWires)).admitted = true) :
    ValidCircuitWitness (withBinding s prev start weights (honestPlanes start weights w.privWires)) w =
      true := by
  obtain ⟨checks,clear⟩ := Bool.and_eq_true_iff.mp valid
  exact (withBinding_valid_iff _ _ _ _ _ _).mpr
    ⟨adm,of_decide_eq_true (Bool.and_eq_true_iff.mp checks).2,clear,bindingRows_complete _ _ _ _ _⟩

theorem binding_extract (s : CircuitDynamicStatement) (prev : Digest384) (start : Nat)
    (weights : List W) (fs : PlaneBatch) (w : CircuitDynamicWitness)
    (valid : ValidCircuitWitness (withBinding s prev start weights fs) w = true) :
    w.privWires.size = s.numWires ∧ s.circuit.evalClear gf192RingModel s.pubInputs w.privWires = true ∧
    ((∀ k, ∀ i < 192, fs k i = honestPlanes start weights w.privWires k i) ∨
      BindingFlip start weights fs w.privWires (bindingAlpha prev start weights fs)) := by
  obtain ⟨_,size,clear,rows⟩ := (withBinding_valid_iff _ _ _ _ _ _).mp valid
  refine ⟨size,clear,?_⟩
  simp only [bindingRows,cachePlanes_eq,bindingRowsAt_iff] at rows
  by_cases bad : ∃ k, ∃ i < 192, fs k i ≠ honestPlanes start weights w.privWires k i
  · exact .inr ⟨bad,rows⟩
  · exact .inl fun k i hi => Decidable.not_not.mp fun ne => bad ⟨k,i,hi,ne⟩

/-! ## Shape, admission, and the Stage-0 root -/

private theorem bindingRows_words (prev : Digest384) (start : Nat)
    (weights : List W) (fs : PlaneBatch) :
    rowsWordCount (bindingRows prev start weights fs) = 17 * (15 + 4*weights.length) := by
  have cost (r : GateRow W) (hr : r ∈ bindingRows prev start weights fs) :
      affineWordCount r.left + affineWordCount r.right + affineWordCount r.out =
        15 + 4*weights.length := by
    obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hr
    simp only [bridgeRow, eqRow, affAdd, affConst, affOne, affZero, bridgeAffine,
      affineWordCount, List.nil_append, List.length_nil, List.length_map, slotPorts,
      List.length_ofFn]
    omega
  rw [← bindingRows_length prev start weights fs]
  generalize bindingRows prev start weights fs = rows at cost ⊢
  induction rows with
  | nil => rw [List.length_nil, Nat.zero_mul]; rfl
  | cons g gs ih =>
    rw [List.length_cons, Nat.succ_mul, rowsWordCount, List.foldr_cons, cost g (.head _)]
    rw [← ih (fun r hr => cost r (.tail _ hr)), Nat.add_comm]
    rfl

theorem withBinding_words (s : CircuitDynamicStatement) (prev : Digest384)
    (start : Nat) (weights : List W) (fs : PlaneBatch) :
    (withBinding s prev start weights fs).words.length =
      s.words.length + 17 * (15 + 4*weights.length) := by
  rw [CircuitDynamicStatement.words_length, s.words_length, ← rowsWords_length,
    ← rowsWords_length, ← bindingRows_words prev start weights fs]
  simp only [withBinding, List.flatMap_append, List.length_append, Nat.add_assoc, rowsWords_length]

theorem withBinding_admitted (s : CircuitDynamicStatement) (prev : Digest384)
    (start : Nat) (weights : List W) (fs : PlaneBatch) (adm : s.admitted = true)
    (fits : start + 17*weights.length ≤ s.numWires)
    (room : s.circuit.rows.length + 17 ≤ CircuitDynamicStatement.maxBank)
    (budget : s.words.length + 17 * (15 + 4*weights.length) ≤ CircuitDynamicStatement.maxWords) :
    (withBinding s prev start weights fs).admitted = true := by
  simp only [CircuitDynamicStatement.admitted, Bool.and_eq_true, decide_eq_true_eq] at adm ⊢
  obtain ⟨⟨⟨⟨⟨pub,wires,inputs,_⟩,old⟩,shell⟩,_⟩,queries⟩ := adm
  refine ⟨⟨⟨⟨⟨pub,wires,inputs,?_⟩,?_⟩,shell⟩,?_⟩,queries⟩
  · simpa only [withBinding,List.length_append,bindingRows_length] using room
  · simp only [withBinding,List.all_append,Bool.and_eq_true]
    refine ⟨old,?_⟩
    rw [List.all_eq_true]
    intro r hr
    obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hr
    simp only [bridgeRow, eqRow, affAdd, affConst, affOne, affZero, bridgeAffine, List.nil_append,
      List.all_nil, Bool.true_and, Bool.and_true, List.all_eq_true]
    intro t ht
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ht
    exact decide_eq_true (slotPorts_fits start weights k s.numWires fits p hp)
  · rw [withBinding_words]
    exact budget

theorem withBinding_base_valid (s : CircuitDynamicStatement) (prev : Digest384)
    (start : Nat) (weights : List W) (fs : PlaneBatch) (w : CircuitDynamicWitness)
    (valid : ValidCircuitWitness (withBinding s prev start weights fs) w = true) :
    ValidCircuitWitness s w = true := by
  obtain ⟨adm,sz,clear,_⟩ := (withBinding_valid_iff _ _ _ _ _ _).mp valid
  simp only [ValidCircuitWitness, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨?_,sz⟩,clear⟩
  simp only [CircuitDynamicStatement.admitted, Bool.and_eq_true, decide_eq_true_eq] at adm ⊢
  obtain ⟨⟨⟨⟨⟨pub,wires,inputs,n⟩,gs⟩,shell⟩,budget⟩,queries⟩ := adm
  simp only [withBinding,List.all_append,Bool.and_eq_true] at gs
  simp only [withBinding,List.length_append,bindingRows_length] at n
  rw [withBinding_words] at budget
  exact ⟨⟨⟨⟨⟨pub,wires,inputs,by omega⟩,gs.1⟩,shell⟩,by omega⟩,queries⟩

/-- Reserve the final row count before the GKR transcript. The commitment
uses only the layout, witness and salt, so no plane values are needed here. -/
@[expose] def bindingRoot (s : CircuitDynamicStatement) (w : CircuitDynamicWitness) : Digest384 :=
  let shape := {s with circuit := {s.circuit with
    rows := s.circuit.rows ++ List.replicate 34 (zeroRow affZero)}}
  commitCircuit384 shape w

/-- Feed the original statement, the root used for this layout, and the
preceding transcript digest into the plane-binding step. -/
@[expose] def bindingContext (s : CircuitDynamicStatement) (root prev : Digest384) :=
  CircuitFS.step (beginProof s root) 0x4b475250524556 (CircuitFS.words prev)

/-- The first point is the output request, the second the input request.
Both open precisely the same bank at the same stride. The second squeeze
inherits the frame for the first matrix. -/
@[expose] def boundStatement (s : CircuitDynamicStatement) (root prev : Digest384)
    (start : Nat) (ws₀ ws₁ : List W) (fs₀ fs₁ : PlaneBatch) :=
  let seed := bindingContext s root prev
  withBinding (withBinding s seed start ws₀ fs₀) (bindingSeed seed start ws₀ fs₀) start ws₁ fs₁

theorem bindingRoot_eq (s : CircuitDynamicStatement) (w : CircuitDynamicWitness)
    (root prev : Digest384) (start : Nat) (ws₀ ws₁ : List W) (fs₀ fs₁ : PlaneBatch) :
    commitCircuit384 (boundStatement s root prev start ws₀ ws₁ fs₀ fs₁) w = bindingRoot s w := by
  simp only [bindingRoot, boundStatement, withBinding, commitCircuit384, witnessBank, maskBank,
    CircuitDynamicStatement.depth, CircuitDynamicStatement.base, ProvableCircuit.depth,
    List.length_append, List.length_replicate, bindingRows_length, Nat.add_assoc]
  rfl

/-- Both matrices and the previous transcript digest are explicit parameters.
Only the ordinary circuit proof is parsed from bytes. Check that its root
is the one supplied to the GKR transcript. -/
@[expose] def verifyBindingBytes (s : CircuitDynamicStatement) (root prev : Digest384)
    (start : Nat) (ws₀ ws₁ : List W) (fs₀ fs₁ : PlaneBatch) (raw : ByteArray) : Bool :=
  let b := boundStatement s root prev start ws₀ ws₁ fs₀ fs₁
  match decodeCircuit384 b raw with
  | none => false
  | some p => decide (p.root = root) && verifyCircuitDynamic384 b p

theorem verifyBindingBytes_iff (s : CircuitDynamicStatement) (root prev : Digest384)
    (start : Nat) (ws₀ ws₁ : List W) (fs₀ fs₁ : PlaneBatch) (raw : ByteArray) :
    let b := boundStatement s root prev start ws₀ ws₁ fs₀ fs₁
    verifyBindingBytes s root prev start ws₀ ws₁ fs₀ fs₁ raw = true ↔
      verifyCircuitBytes384 b raw = true ∧ ∃ p, decodeCircuit384 b raw = some p ∧ p.root = root := by
  intro b
  change (match decodeCircuit384 b raw with
    | none => false
    | some p => decide (p.root = root) && verifyCircuitDynamic384 b p) = true ↔ _
  cases hd : decodeCircuit384 b raw <;> simp only [verifyCircuitBytes384,hd,Bool.and_eq_true,
    decide_eq_true_eq, Option.some.injEq, exists_eq_left', reduceCtorEq, false_and]
  exact and_comm

theorem binding_wire_complete (s : CircuitDynamicStatement) (w : CircuitDynamicWitness)
    (prev : Digest384) (start : Nat) (ws₀ ws₁ : List W)
    (valid : ValidCircuitWitness s w = true)
    (fits₀ : start + 17*ws₀.length ≤ s.numWires) (fits₁ : start + 17*ws₁.length ≤ s.numWires)
    (room : s.circuit.rows.length + 34 ≤ CircuitDynamicStatement.maxBank)
    (budget : s.words.length + 17 * (15 + 4*ws₀.length) + 17 * (15 + 4*ws₁.length) ≤
      CircuitDynamicStatement.maxWords) :
    let root := bindingRoot s w
    let fs₀ := honestPlanes start ws₀ w.privWires
    let fs₁ := honestPlanes start ws₁ w.privWires
    let b := boundStatement s root prev start ws₀ ws₁ fs₀ fs₁
    ∃ raw, proveCircuitBytes384 b w = some raw ∧ raw.size ≤ Wire.circuitProofBytes s.queries ∧
      verifyBindingBytes s root prev start ws₀ ws₁ fs₀ fs₁ raw = true := by
  intro root fs₀ fs₁ b
  let seed := bindingContext s root prev
  let mid := withBinding s seed start ws₀ fs₀
  have adm := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp valid).1).1
  have a₀ : mid.admitted = true :=
    withBinding_admitted s seed start ws₀ fs₀ adm fits₀ (by omega) (by omega)
  have v₀ : ValidCircuitWitness mid w = true := binding_complete s seed start ws₀ w valid a₀
  have a₁ : b.admitted = true := by
    apply withBinding_admitted mid (bindingSeed seed start ws₀ fs₀) start ws₁ fs₁ a₀ fits₁
    · simp only [mid,withBinding,List.length_append,bindingRows_length]
      omega
    · rw [show mid = withBinding s seed start ws₀ fs₀ from rfl, withBinding_words]
      exact budget
  have hv : ValidCircuitWitness b w = true :=
    binding_complete mid (bindingSeed seed start ws₀ fs₀) start ws₁ w v₀ a₁
  obtain ⟨raw,hp,sz,ok,p,rd,eq⟩ := (proveCircuitBytes384_iff b w).mp hv
  exact ⟨raw,hp,sz,(verifyBindingBytes_iff _ _ _ _ _ _ _ _ _).mpr
    ⟨ok,p,rd,eq.trans (bindingRoot_eq ..)⟩⟩

theorem binding_wire_extract (s : CircuitDynamicStatement) (root prev : Digest384)
    (start : Nat) (ws₀ ws₁ : List W) (fs₀ fs₁ : PlaneBatch) (raw : ByteArray)
    (log : PreChallenge384) (decoder : Scaled384.Decoder)
    (ok : verifyBindingBytes s root prev start ws₀ ws₁ fs₀ fs₁ raw = true) :
    let seed := bindingContext s root prev
    let b := boundStatement s root prev start ws₀ ws₁ fs₀ fs₁
    ∃ p, decodeCircuit384 b raw = some p ∧ p.root = root ∧
      ((∃ w, extractCircuitWitness384 b root log = some w ∧ ValidCircuitWitness b w = true ∧
        w.privWires.size = s.numWires ∧
        s.circuit.evalClear gf192RingModel s.pubInputs w.privWires = true ∧
        ((∀ k, ∀ i < 192, fs₀ k i = honestPlanes start ws₀ w.privWires k i) ∨
          BindingFlip start ws₀ fs₀ w.privWires (bindingAlpha seed start ws₀ fs₀)) ∧
        ((∀ k, ∀ i < 192, fs₁ k i = honestPlanes start ws₁ w.privWires k i) ∨
          BindingFlip start ws₁ fs₁ w.privWires
            (bindingAlpha (bindingSeed seed start ws₀ fs₀) start ws₁ fs₁))) ∨
       AlgebraicCharge b p log ∨ RecursiveCharge b p log decoder) := by
  intro seed b
  obtain ⟨verified,q,decoded,rootEq⟩ := (verifyBindingBytes_iff _ _ _ _ _ _ _ _ _).mp ok
  obtain ⟨p,rd,hit⟩ := verifyCircuitBytes384_cover b raw log decoder verified
  have peq : p.root = root := (congrArg CircuitProof384.root
    (Option.some.inj (rd.symm.trans decoded))).trans rootEq
  refine ⟨p,rd,peq,?_⟩
  rcases hit with ⟨w,ex,valid⟩ | bad
  · rw [peq] at ex
    let mid := withBinding s seed start ws₀ fs₀
    let next := bindingSeed seed start ws₀ fs₀
    have v₀ := withBinding_base_valid mid next start ws₁ fs₁ w valid
    obtain ⟨sz,clear,first⟩ := binding_extract s seed start ws₀ fs₀ w v₀
    have second := (binding_extract mid next start ws₁ fs₁ w valid).2.2
    exact .inl ⟨w,ex,valid,sz,clear,first,second⟩
  · exact .inr bad

private theorem firstCell (a : Array W) :
    rowHolds (eqRow (affWire 0) (affInput 0)) #[a[0]?.getD gf192Zero] a := by
  rw [eqRow_iff,evalAff_wire,evalAff_input]
  rfl

/-- A real 17-cell permutation bank with its first cell fixed by a
public-input constraint. The same proof bytes bind both sets of planes. -/
theorem binding_wire_witness (x : KState) (salt prev : Digest384) :
    let a := pack x (keccakF1600 x)
    let s : CircuitDynamicStatement :=
      { circuit := ⟨[eqRow (affWire 0) (affInput 0)],1⟩
        pubInputs := #[a[0]?.getD gf192Zero], numWires := 17 }
    let w : CircuitDynamicWitness := ⟨a,salt⟩
    let root := bindingRoot s w
    let ws₀ : List W := [⟨1,2,3⟩]
    let ws₁ : List W := [⟨4,5,6⟩]
    let fs₀ := honestPlanes 0 ws₀ a
    let fs₁ := honestPlanes 0 ws₁ a
    ∃ raw, proveCircuitBytes384 (boundStatement s root prev 0 ws₀ ws₁ fs₀ fs₁) w = some raw ∧
      raw.size ≤ Wire.circuitProofBytes s.queries ∧
      verifyBindingBytes s root prev 0 ws₀ ws₁ fs₀ fs₁ raw = true := by
  intro a s w root ws₀ ws₁ fs₀ fs₁
  have len : s.words.length = 32 := by rw [CircuitDynamicStatement.words_length]; rfl
  have valid : ValidCircuitWitness s w = true := by
    simp only [ValidCircuitWitness, Bool.and_eq_true, decide_eq_true_eq,
      ProvableCircuit.evalClear_iff_rows]
    refine ⟨⟨?_,pack_size ..⟩,?_⟩
    · simp only [CircuitDynamicStatement.admitted, len]
      rfl
    · intro r hr
      obtain rfl := List.mem_singleton.mp hr
      exact firstCell a
  exact binding_wire_complete s w prev 0 ws₀ ws₁ valid (by change 0+17*1 ≤ 17; decide)
    (by change 0+17*1 ≤ 17; decide) (by change 1+34 ≤ CircuitDynamicStatement.maxBank; decide)
    (by rw [len]; change 32+17*(15+4*1)+17*(15+4*1) ≤ CircuitDynamicStatement.maxWords; decide)

end Aurora.Exec.KeccakGkr384
end
