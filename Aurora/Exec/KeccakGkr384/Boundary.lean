module

public import Aurora.Exec.InCircuitJoinSplit.Basic
import all Aurora.Exec.PrivateWorkloads

/-!
# In-place Keccak boundary

Each permutation occupies seventeen consecutive cubic-extension symbols.
The last input lane and the first two output lanes share symbol eight.
Only the high limb of symbol sixteen is padding. Bits are projected at
Boolean addresses before multilinear extension, since projection to a
binary coefficient need not commute with multiplication by a field coin.
-/

set_option autoImplicit false
public section
namespace Aurora.Exec.KeccakGkr384

open Aurora.Prelude Aurora.Exec.FieldsSoA Aurora.Exec.PrivateWorkloads
open Aurora.Target.ChainPackage.KeccakSchedule
open Aurora.Exec.KeccakDuplexMerkle (permState25ToKState)

@[expose] def port (x y : KState) (i : Nat) : UInt64 :=
  if i < 25 then (lanes x)[i]?.getD 0 else (lanes y)[i-25]?.getD 0

/-- The layout concatenates the two 25-lane states before grouping by three. -/
@[expose] def pack (x y : KState) : Array GF192Word :=
  let f := port x y
  Array.ofFn fun j : Fin 17 => ⟨f (3*j.val), f (3*j.val+1), f (3*j.val+2)⟩

theorem pack_size (x y : KState) : (pack x y).size = 17 := Array.size_ofFn

@[inline, expose] def limb (a : GF192Word) (k : Nat) : UInt64 :=
  if k = 0 then a.w0 else if k = 1 then a.w1 else a.w2

@[inline, expose] def packedLane (a : Array GF192Word) (i : Nat) : UInt64 :=
  limb (a[i/3]?.getD gf192Zero) (i%3)

private theorem packedLane_pack (x y : KState) (i : Nat) (hi : i < 51) :
    packedLane (pack x y) i = port x y i := by
  rw [packedLane, pack, Array.getElem?_ofFn, dite_eq_left (show i/3 < 17 by omega),
    Option.getD_some, limb]
  dsimp only
  split
  · exact congrArg (port x y) (by omega)
  split <;> exact congrArg (port x y) (by omega)

@[expose] def readPortState (f : Nat → UInt64) : KState :=
  permState25ToKState ⟨fun i => f i.val, fun i => f (17+i.val)⟩

private theorem read_lane (f : Nat → UInt64) (i : Nat) (hi : i < 25) :
    (lanes (readPortState f))[i]?.getD 0 = f i := by
  have h : lanes (readPortState f) = List.ofFn (fun j : Fin 25 => f j.val) := rfl
  rw [h, List.getElem?_eq_getElem (by simpa only [List.length_ofFn] using hi), List.getElem_ofFn]
  rfl

private theorem read_eq (f : Nat → UInt64) (s : KState)
    (h : ∀ i < 25, f i = (lanes s)[i]?.getD 0) : readPortState f = s := by
  have eq : lanes (readPortState f) = lanes s := by
    apply List.ext_getElem?
    intro i
    by_cases hi : i < 25
    · have hi₁ : i < (lanes (readPortState f)).length := hi
      have hi₂ : i < (lanes s).length := hi
      have e := (read_lane f i hi).trans (h i hi)
      simp only [List.getElem?_eq_getElem hi₁, List.getElem?_eq_getElem hi₂,
        Option.getD_some, Option.some.injEq] at e ⊢
      exact e
    · rw [List.getElem?_eq_none (show (lanes (readPortState f)).length ≤ i from Nat.le_of_not_lt hi),
        List.getElem?_eq_none (show (lanes s).length ≤ i from Nat.le_of_not_lt hi)]
  exact congrArg (fun l : List UInt64 => readPortState fun j => l[j]?.getD 0) eq

@[expose] def unpack (a : Array GF192Word) : KState × KState :=
  (readPortState (packedLane a), readPortState fun j => packedLane a (25+j))

theorem unpack_pack (x y : KState) : unpack (pack x y) = (x,y) := by
  dsimp only [unpack]
  apply Prod.ext
  · refine read_eq (packedLane (pack x y)) x ?_
    intro i hi
    rw [packedLane_pack _ _ _ (by omega), port, ite_eq_left hi]
  · refine read_eq (fun j => packedLane (pack x y) (25+j)) y ?_
    intro i hi
    rw [packedLane_pack _ _ _ (by omega), port, ite_eq_right (by omega), Nat.add_sub_cancel_left]

theorem pack_injective {x y u v : KState} (e : pack x y = pack u v) : x = u ∧ y = v := by
  simpa only [unpack_pack, Prod.mk.injEq] using congrArg unpack e

/-- All 3,200 data bits are free. Reject a different length or nonzero padding. -/
@[expose] def canonical (a : Array GF192Word) : Bool :=
  a.size == 17 && packedLane a 50 == 0

theorem canonical_pack (x y : KState) : canonical (pack x y) = true := by
  rw [canonical, pack_size, packedLane_pack x y 50 (by decide)]
  rfl

private theorem pack_get (x y : KState) (i : Nat) (hi : i < (pack x y).size) :
    (pack x y)[i] = ⟨port x y (3*i), port x y (3*i+1), port x y (3*i+2)⟩ := by
  have lt : i < 17 := by rw [pack_size] at hi; exact hi
  apply Option.some.inj
  rw [← Array.getElem?_eq_getElem hi, pack, Array.getElem?_ofFn, dite_eq_left lt]

theorem pack_unpack {a : Array GF192Word} (h : canonical a = true) :
    pack (unpack a).1 (unpack a).2 = a := by
  simp only [canonical, Bool.and_eq_true, beq_iff_eq] at h
  have atPort (i : Nat) (hi : i < 51) :
      port (unpack a).1 (unpack a).2 i = packedLane a i := by
    rw [port, unpack]
    split
    · exact read_lane _ i ‹_›
    · by_cases top : i = 50
      · subst i
        exact h.2.symm
      · rw [read_lane _ _ (by omega), Nat.add_sub_of_le (by omega)]
  apply Array.ext
  · rw [pack_size, h.1]
  · intro i _ hi
    rw [h.1] at hi
    rw [pack_get, atPort (3*i) (by omega), atPort (3*i+1) (by omega),
      atPort (3*i+2) (by omega)]
    have e : i < a.size := h.1.symm ▸ hi
    simp only [packedLane, show 3*i/3 = i by omega, show (3*i+1)/3 = i by omega,
      show (3*i+2)/3 = i by omega, show 3*i%3 = 0 by omega, show (3*i+1)%3 = 1 by omega,
      show (3*i+2)%3 = 2 by omega, Array.getElem?_eq_getElem e, Option.getD_some]
    rfl

/-- Coefficients of one cubic-extension symbol in little-endian bit order. -/
@[inline, expose] def cellBit (a : GF192Word) (i : Nat) : GF192Word :=
  ofBit ((limb a (i/64)).toBitVec.getLsbD (i%64))

@[inline, expose] def packedBit (a : Array GF192Word) (i : Nat) : GF192Word :=
  ofBit ((packedLane a (i/64)).toBitVec.getLsbD (i%64))

theorem packedBit_cell (a : Array GF192Word) (i : Nat) :
    packedBit a i = cellBit (a[i/192]?.getD gf192Zero) (i%192) := by
  rw [packedBit, packedLane, cellBit, Nat.div_div_eq_div_mul,
    show i/64%3 = i%192/64 by omega, show i%192%64 = i%64 by omega]

theorem packedBit_binary (a : Array GF192Word) (i : Nat) : IsGf192Bit (packedBit a i) :=
  isGf192Bit_ofBit _

theorem packedBit_input (x y : KState) (i : Nat) (hi : i < 1600) :
    packedBit (pack x y) i = ofBit (((lanes x)[i/64]?.getD 0).toBitVec.getLsbD (i%64)) := by
  rw [packedBit, packedLane_pack _ _ _ (by omega), port, ite_eq_left (by omega)]

theorem packedBit_output (x y : KState) (i : Nat) (hi : i < 1600) :
    packedBit (pack x y) (1600+i) = ofBit (((lanes y)[i/64]?.getD 0).toBitVec.getLsbD (i%64)) := by
  rw [packedBit, packedLane_pack _ _ _ (by omega), port, ite_eq_right (by omega),
    show (1600+i)/64-25 = i/64 by omega, show (1600+i)%64 = i%64 by omega]

/-! ## Reconstruction in the tower basis -/

/-- Polynomial-basis bit weights embedded in the low subfield. -/
@[expose] def bitSum : Nat → (Nat → GF192Word) → GF192Word
  | 0, _ => gf192Zero
  | k+1, f => gf192AddExec (gf192MulExec (laneWord (UInt64.ofNat (2^k))) (f k)) (bitSum k f)

private theorem bitSum_eq (k : Nat) (f : Nat → GF192Word) :
    bitSum k f = evalAff (packLaneAff k (fun j => affConst (f j))) #[] #[] := by
  induction k with
  | zero => rfl
  | succ k ih => rw [bitSum, packLaneAff, evalAff_add, evalAff_scale, evalAff_const, ih]

private theorem decode_lane (f : Nat → GF192Word) (hb : ∀ i < 64, IsGf192Bit (f i)) :
    ∃ x : UInt64, bitSum 64 f = laneWord x ∧ ∀ i < 64, f i = ofBit (x.toBitVec.getLsbD i) := by
  let b := fun j => affConst (f j)
  let n := bitsEvalNat 64 b #[] #[]
  have h : ∀ i < 64, IsGf192Bit (evalAff (b i) #[] #[]) := hb
  refine ⟨UInt64.ofNat n, (bitSum_eq _ f).trans (packLaneAff_eval 64 (by decide) b #[] #[] h), ?_⟩
  intro i hi
  have e := bit_eq_ofBit_of_bitsEvalNat 64 b #[] #[] n h rfl i hi
  change f i = ofBit ((UInt64.ofNat n).toNat.testBit i)
  rw [UInt64.toNat_ofNat_of_lt' (show n < 2^64 from bitsEvalNat_lt _ _ _ _),
    Nat.testBit_eq_decide_div_mod_eq]
  rw [Bool.beq_eq_decide_eq] at e
  exact e

/-- The middle and high limbs have respective weights Z and Z². -/
@[expose] def inBasis (x y z : GF192Word) : GF192Word :=
  gf192AddExec x (gf192AddExec (gf192MulExec y ⟨0,1,0⟩) (gf192MulExec z ⟨0,0,1⟩))

theorem inBasis_lanes (x y z : UInt64) :
    inBasis (laneWord x) (laneWord y) (laneWord z) = ⟨x,y,z⟩ := by
  have scale (a : UInt64) (v : GF192Word) :
      gf192MulExec (laneWord a) v = gf192ScaleGF64Exec a v := by
    apply gf192_eq_of_toSyntax
    rw [gf192MulExec_eq_syntax, gf192ScaleGF64Exec_eq_syntax]
    rfl
  have z0 (a : UInt64) : gf64MulExec a 0 = 0 := gf64RingModel.mul_zero a
  have z1 (a : UInt64) : gf64MulExec a 1 = a := gf64RingModel.mul_one a
  simp only [inBasis, scale, gf192ScaleGF64Exec, z0, z1, gf192AddExec]
  simp [laneWord]

@[expose] def packBits (v : Nat → GF192Word) :=
  inBasis (bitSum 64 v) (bitSum 64 fun i => v (64+i)) (bitSum 64 fun i => v (128+i))

/-- Matching the packed value pins every *binary* coefficient individually. -/
theorem packBits_iff (v : Nat → GF192Word) (a : GF192Word) :
    ((∀ i < 192, IsGf192Bit (v i)) ∧ packBits v = a) ↔ ∀ i < 192, v i = cellBit a i := by
  have decodeAll (hb : ∀ i < 192, IsGf192Bit (v i)) :
      ∀ i < 192, v i = cellBit (packBits v) i := by
    obtain ⟨x,hx,fx⟩ := decode_lane v (fun i h => hb i (by omega))
    obtain ⟨y,hy,fy⟩ := decode_lane (fun i => v (64+i)) (fun i h => hb _ (by omega))
    obtain ⟨z,hz,fz⟩ := decode_lane (fun i => v (128+i)) (fun i h => hb _ (by omega))
    intro i hi
    rw [packBits, hx, hy, hz, inBasis_lanes, cellBit, limb]
    split
    · rw [Nat.mod_eq_of_lt (show i < 64 by omega)]
      exact fx _ (by omega)
    split
    · have e := fy (i-64) (by omega)
      rw [Nat.add_sub_of_le (by omega : 64 ≤ i)] at e
      rw [show i%64 = i-64 by omega]
      exact e
    · have e := fz (i-128) (by omega)
      rw [Nat.add_sub_of_le (by omega : 128 ≤ i)] at e
      rw [show i%64 = i-128 by omega]
      exact e
  constructor
  · rintro ⟨hb,rfl⟩
    exact decodeAll hb
  · intro hv
    have hb : ∀ i < 192, IsGf192Bit (v i) := fun i hi => by rw [hv i hi]; exact isGf192Bit_ofBit _
    refine ⟨hb,?_⟩
    have eq (k : Nat) (hk : k < 3) : limb (packBits v) k = limb a k := by
      apply UInt64.toBitVec_inj.mp
      apply BitVec.eq_of_getLsbD_eq
      intro j hj
      have h : 64*k+j < 192 := by omega
      have e := (decodeAll hb _ h).symm.trans (hv _ h)
      rw [cellBit, cellBit, show (64*k+j)/64 = k by omega, show (64*k+j)%64 = j by omega] at e
      exact InCircuitJoinSplit.bit_inj e
    exact congr (congr (congrArg GF192Word.mk (eq 0 (by decide))) (eq 1 (by decide))) (eq 2 (by decide))

/-- A diagnostic for an explicitly supplied decomposition. The GKR reader
uses the coefficients of the packed symbol itself. -/
@[expose] def checkCellBits (a : GF192Word) (v : Array GF192Word) : Bool :=
  decide (v = Array.ofFn fun i : Fin 192 => cellBit a i.val)

theorem checkCellBits_iff (a : GF192Word) (v : Array GF192Word) :
    checkCellBits a v = true ↔ v.size = 192 ∧ (∀ i < 192, IsGf192Bit (v[i]?.getD gf192Zero)) ∧
      packBits (fun i => v[i]?.getD gf192Zero) = a := by
  rw [checkCellBits, decide_eq_true_eq, packBits_iff]
  constructor
  · rintro rfl
    refine ⟨Array.size_ofFn, fun i hi => ?_⟩
    rw [Array.getElem?_ofFn, dite_eq_left hi]
    rfl
  · rintro ⟨hs,hv⟩
    apply Array.ext
    · rw [Array.size_ofFn, hs]
    · intro i hi _
      have e := hv i (by omega)
      rw [Array.getElem?_eq_getElem hi, Option.getD_some] at e
      rw [Array.getElem_ofFn]
      exact e

end Aurora.Exec.KeccakGkr384
end
