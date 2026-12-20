module

public import Aurora.Exec.FieldBridge
public import Aurora.Exec.Horner

set_option autoImplicit false
set_option maxRecDepth 8192

public section

namespace Aurora.Exec.FieldsSoA

open Aurora.Prelude (CommRingModel)

@[inline, expose] def rsPoint (i : Nat) : GF192Word := ⟨UInt64.ofNat i, 0, 0⟩

theorem rsPoint_injective (i j : Nat) (hi : i < 2^64) (hj : j < 2^64)
    (h : rsPoint i = rsPoint j) : i = j := by
  have he := congrArg (fun x => x.w0.toNat) h
  simpa only [rsPoint, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] using he

@[expose] def rsCoefficients (a : SoA3GF192) : List GF192Word :=
  (List.range (soa3Size a)).map (soa3Get a)

/-- Packing into parallel lanes and reading monomial coefficients preserves
the original array, including leading and trailing zero coefficients. -/
theorem rsCoefficients_soa3OfWords (ws : Array GF192Word) :
    rsCoefficients (soa3OfWords ws) = ws.toList := by
  unfold rsCoefficients
  apply List.ext_getElem
  · simp [soa3OfWords_size]
  · intro i _ hi
    rw [List.getElem_map, List.getElem_range, Array.getElem_toList]
    exact soa3OfWords_get ws i hi

@[specialize, expose] def rsLane (proj : GF192Word → UInt64) (x : UInt64) :
    List GF192Word → UInt64
  | [] => 0
  | v :: vs => proj v ^^^ reducedProductLoop true 64 x (rsLane proj x vs) 0 0 0

@[inline, expose] def rsEval (xs : List GF192Word) (x : UInt64) : GF192Word :=
  ⟨rsLane GF192Word.w0 x xs,rsLane GF192Word.w1 x xs,rsLane GF192Word.w2 x xs⟩

private theorem rsEval_correct (xs : List GF192Word) (i : Nat) :
    rsEval xs (UInt64.ofNat i) = horner gf192RingModel (rsPoint i) xs := by
  induction xs with
  | nil => rfl
  | cons v vs ih =>
    have step : rsEval (v :: vs) (UInt64.ofNat i) =
        gf192AddExec v (gf192ScaleGF64Exec (UInt64.ofNat i) (rsEval vs (UInt64.ofNat i))) := by
      simp only [rsEval, rsLane, reducedProductLoop_correct, gf192AddExec, gf192ScaleGF64Exec,
        gf64MulExec, clmul64]
    rw [step, ih, horner]
    change gf192AddExec v _ = gf192AddExec v (gf192MulExec (rsPoint i) _)
    apply congrArg (gf192AddExec v)
    apply gf192_eq_of_toSyntax
    rw [gf192ScaleGF64Exec_eq_syntax, gf192MulExec_eq_syntax]
    rfl

/-- Evaluate exactly 2k points, including non-power-of-two k. The separate
LCH transform accepts novel-basis coefficients on a full binary subspace. -/
@[expose] def soa3EncodeRsMonomial (a : SoA3GF192) : SoA3GF192 :=
  let xs := rsCoefficients a
  let words := Array.ofFn (fun i : Fin (2 * soa3Size a) => rsEval xs (UInt64.ofNat i.val))
  ⟨words.map GF192Word.w0, words.map GF192Word.w1, words.map GF192Word.w2⟩

theorem soa3EncodeRsMonomial_size (a : SoA3GF192) :
    soa3Size (soa3EncodeRsMonomial a) = 2 * soa3Size a := by
  simp [soa3Size, soa3EncodeRsMonomial]

theorem soa3EncodeRsMonomial_get (a : SoA3GF192) (i : Nat) (hi : i < 2 * soa3Size a) :
    soa3Get (soa3EncodeRsMonomial a) i = horner gf192RingModel (rsPoint i) (rsCoefficients a) := by
  simp [soa3Get, soa3EncodeRsMonomial, Array.getD, hi, rsEval_correct]

theorem rsAgreement (a b : SoA3GF192) (indices : List Nat)
    (ha : soa3Size a = indices.length) (hb : soa3Size b = indices.length)
    (range : ∀ i ∈ indices, i < 2 * indices.length)
    (units : (indices.map rsPoint).Pairwise (fun r x => ∃ u,
      gf192MulExec u (gf192AddExec x r) = gf192One))
    (eq : ∀ i ∈ indices, soa3Get (soa3EncodeRsMonomial a) i =
      soa3Get (soa3EncodeRsMonomial b) i) :
    rsCoefficients a = rsCoefficients b := by
  apply horner_agreement gf192RingModel (indices.map rsPoint) _ _
    (by simp [rsCoefficients, ha]) (by simp [rsCoefficients, hb]) units
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
  have hh := eq i hi
  rw [soa3EncodeRsMonomial_get _ _ (by rw [ha]; exact range i hi),
      soa3EncodeRsMonomial_get _ _ (by rw [hb]; exact range i hi)] at hh
  exact hh

/-- Every nonzero scalar difference is invertible in the cubic extension. -/
private theorem rsScalar_diff_isUnit (i j : UInt64) (ne : i ≠ j) :
    ∃ u, gf192MulExec u (gf192AddExec ⟨j,0,0⟩ ⟨i,0,0⟩) = gf192One := by
  let d := j ^^^ i
  have nz : d ≠ 0 := by
    intro h
    apply ne
    have e := congrArg (fun y => y ^^^ i) h
    simpa only [d, UInt64.xor_assoc, UInt64.xor_self, UInt64.xor_zero, UInt64.zero_xor] using e.symm
  let v : GF192Word := ⟨gf64InvExec d,0,0⟩
  refine ⟨v, ?_⟩
  have diff : gf192AddExec ⟨j,0,0⟩ ⟨i,0,0⟩ = (⟨d,0,0⟩ : GF192Word) := by
    simp only [gf192AddExec, UInt64.xor_zero, d]
  have scale : gf192MulExec ⟨d,0,0⟩ v = gf192ScaleGF64Exec d v := by
    apply gf192_eq_of_toSyntax
    rw [gf192MulExec_eq_syntax, gf192ScaleGF64Exec_eq_syntax]
    rfl
  have zero : gf64MulExec d 0 = 0 := gf64RingModel.mul_zero d
  rw [diff, show gf192MulExec v ⟨d,0,0⟩ = gf192MulExec ⟨d,0,0⟩ v from
    gf192RingModel.mul_comm _ _, scale]
  simp only [gf192ScaleGF64Exec, v, gf64MulExec_inv_right d nz, zero, gf192One]

theorem rsPoint_diff_isUnit (i j : Nat) (hi : i < 2^64) (hj : j < 2^64) (ne : i ≠ j) :
    ∃ u, gf192MulExec u (gf192AddExec (rsPoint j) (rsPoint i)) = gf192One := by
  apply rsScalar_diff_isUnit
  intro eq
  exact ne (rsPoint_injective i j hi hj (congrArg (fun w => GF192Word.mk w 0 0) eq))

/-- Interpolation uniqueness at arbitrary distinct 64-bit coordinates,
independent of any particular enumeration or ambient code length. -/
theorem rsEval_agreement (points : List UInt64) (xs ys : List GF192Word)
    (hx : xs.length = points.length) (hy : ys.length = points.length)
    (distinct : points.Nodup) (eq : ∀ x ∈ points, rsEval xs x = rsEval ys x) : xs = ys := by
  apply horner_agreement gf192RingModel (points.map fun x => ⟨x,0,0⟩) _ _
    (by rw [List.length_map, hx]) (by rw [List.length_map, hy])
  · rw [List.pairwise_map]
    exact List.Pairwise.imp (fun {i j} ne => rsScalar_diff_isUnit i j ne) distinct
  · intro x hx'
    obtain ⟨y,hy',rfl⟩ := List.mem_map.mp hx'
    have h (zs : List GF192Word) : rsEval zs y = horner gf192RingModel ⟨y,0,0⟩ zs := by
      simpa only [rsPoint, UInt64.ofNat_toNat] using rsEval_correct zs y.toNat
    rw [← h, ← h, eq _ hy']

/-- Rate-half MDS agreement for the whole representable domain, including
length 2^64. No unit witnesses are required from callers. -/
theorem rsAgreement_full (a b : SoA3GF192) (indices : List Nat)
    (ha : soa3Size a = indices.length) (hb : soa3Size b = indices.length)
    (domain : 2 * indices.length ≤ 2^64) (distinct : indices.Nodup)
    (range : ∀ i ∈ indices, i < 2 * indices.length)
    (eq : ∀ i ∈ indices, soa3Get (soa3EncodeRsMonomial a) i =
      soa3Get (soa3EncodeRsMonomial b) i) :
    rsCoefficients a = rsCoefficients b := by
  refine rsAgreement a b indices ha hb range ?_ eq
  rw [List.pairwise_map]
  refine List.Pairwise.imp_of_mem ?_ distinct
  intro i j hi hj ne
  exact rsPoint_diff_isUnit i j (Nat.lt_of_lt_of_le (range i hi) domain)
    (Nat.lt_of_lt_of_le (range j hj) domain) ne

/-- Agreement recovers the original input arrays at the packing boundary. -/
theorem rsAgreement_words (a b : Array GF192Word) (indices : List Nat)
    (ha : a.size = indices.length) (hb : b.size = indices.length)
    (domain : 2 * indices.length ≤ 2^64) (distinct : indices.Nodup)
    (range : ∀ i ∈ indices, i < 2 * indices.length)
    (eq : ∀ i ∈ indices, soa3Get (soa3EncodeRsMonomial (soa3OfWords a)) i =
      soa3Get (soa3EncodeRsMonomial (soa3OfWords b)) i) :
    a = b := by
  have h := rsAgreement_full (soa3OfWords a) (soa3OfWords b) indices
    ((soa3OfWords_size a).trans ha) ((soa3OfWords_size b).trans hb) domain distinct range eq
  rw [rsCoefficients_soa3OfWords, rsCoefficients_soa3OfWords] at h
  exact Array.toList_inj.mp h

/-- Specialization to the shipped profile, including all 128-of-256 choices. -/
theorem rsAgreement_128 (a b : SoA3GF192) (indices : List Nat)
    (ha : soa3Size a = indices.length) (hb : soa3Size b = indices.length)
    (k : indices.length ≤ 128) (distinct : indices.Nodup)
    (range : ∀ i ∈ indices, i < 2 * indices.length)
    (eq : ∀ i ∈ indices, soa3Get (soa3EncodeRsMonomial a) i =
      soa3Get (soa3EncodeRsMonomial b) i) :
    rsCoefficients a = rsCoefficients b :=
  rsAgreement_full a b indices ha hb (by omega) distinct range eq

end Aurora.Exec.FieldsSoA

end
