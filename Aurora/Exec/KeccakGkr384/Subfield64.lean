module
/-
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Exec.KeccakGkr384.PlaneEval
import all Aurora.Exec.KeccakGkr384.PlaneEval
public import Aurora.Exec.JaggedOpening

/-!
# Binding a contiguous bank of 64-bit lanes

One transposed row authenticates a 64-plane message extended by 128 zeros.
For Pool5's seven-byte prefix two optional rows reuse that message, checking
the two disjoint pieces of each lane required by the byte alignment. The
point and scalar are shared within a bank. The point depends on the prior
statement and commitment, and the scalar also absorbs the plane message.
-/

set_option autoImplicit false
public section
namespace Aurora.Exec.KeccakGkr384
open Aurora.Prelude Aurora.Exec.FieldsSoA Aurora.Exec.PrivateWorkloads
open Aurora.Exec.InCircuitJoinSplit (Holds Rows)
open Aurora.Exec.Circuit384
open Aurora.Proof.MBP Aurora.Proof.JaggedLayout Aurora.Proof.ProvableCircuit
open Aurora.Proof.JaggedPcsReduction (rowBasis mle_eq_range)
open Aurora.Proof.PresSquares (coinDraws)
open Aurora.Proof.JaggedRound (cube_add)
open Aurora.Exec.JaggedOpening (natWords natWords_append_inj natWords_injective)

local notation "F" => gf192RingModel
abbrev Low64 := Fin 64 → W

@[expose] def LaneBank (off q : Nat) (shift : Bool) (priv : Array W) : Prop :=
  ∀ m < 2^q, ∃ x : UInt64, priv[off+m]?.getD gf192Zero = laneWord x ∧
    (shift = true → priv[off+2^q+m]?.getD gf192Zero = laneWord (x >>> 8) ∧
      priv[off+2*2^q+m]?.getD gf192Zero = laneWord (x <<< 56))

@[expose] def lanePorts (off : Nat) (ws : List W) : List (W × Nat) :=
  List.ofFn fun j : Fin ws.length => (ws[j], off+j.val)

@[expose] def extendLow64 (low : Low64) (i : Nat) : W :=
  if h : i < 64 then low ⟨i,h⟩ else gf192Zero

@[expose] def lanePointFrame (off q : Nat) : List UInt64 :=
  natWords off ++ natWords q

@[expose] def lanePointSeed (prev : Digest384) (off q : Nat) : Digest384 :=
  CircuitFS.step prev 0x4c414e455054 (lanePointFrame off q)

@[expose] def lanePoint (prev : Digest384) (off q : Nat) : Point q :=
  separation q (lanePointSeed prev off q)

@[expose] def laneAlphaFrame (off : Nat) (ws : List W) (shift : Bool) (low : Low64) : List UInt64 :=
  natWords off ++ natWords ws.length ++ [if shift then 1 else 0] ++
    ws.flatMap Scaled.limbs ++ (List.ofFn low).flatMap Scaled.limbs

@[expose] def laneAlphaSeed (prev : Digest384) (off : Nat) (ws : List W) (shift : Bool)
    (low : Low64) : Digest384 :=
  CircuitFS.step prev 0x4c414e45414c (laneAlphaFrame off ws shift low)

@[expose] def laneAlpha (prev : Digest384) (off : Nat) (ws : List W) (shift : Bool)
    (low : Low64) : W :=
  CircuitFS.sample (laneAlphaSeed prev off ws shift low)

private theorem flatMap_limbs_inj {xs ys : List W}
    (h : xs.flatMap Scaled.limbs = ys.flatMap Scaled.limbs) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys => simp [Scaled.limbs] at h
  | cons x xs ih =>
    cases ys with
    | nil => simp [Scaled.limbs] at h
    | cons y ys =>
      simp only [List.flatMap_cons, Scaled.limbs, List.cons_append, List.nil_append,
        List.cons.injEq] at h
      obtain ⟨h0, h1, h2, htail⟩ := h
      obtain ⟨a0, a1, a2⟩ := x
      obtain ⟨b0, b1, b2⟩ := y
      subst h0; subst h1; subst h2
      exact congrArg (List.cons _) (ih htail)

/-- `natWords` is prefix-free, so `lanePointFrame` is unconditionally injective
with no `< 2^64` range bound on `off` or `q`. -/
theorem lanePointFrame_injective {off₁ off₂ q₁ q₂ : Nat}
    (h : lanePointFrame off₁ q₁ = lanePointFrame off₂ q₂) :
    off₁ = off₂ ∧ q₁ = q₂ := by
  obtain ⟨hOff, hRest⟩ := natWords_append_inj off₁ off₂ (natWords q₁) (natWords q₂) h
  exact ⟨hOff, natWords_injective hRest⟩

theorem lanePointSeed_binding {prev₁ prev₂ : Digest384} {off₁ off₂ q₁ q₂ : Nat}
    (h : lanePointSeed prev₁ off₁ q₁ = lanePointSeed prev₂ off₂ q₂) :
    (prev₁ = prev₂ ∧ off₁ = off₂ ∧ q₁ = q₂) ∨
    ((prev₁ ≠ prev₂ ∨ lanePointFrame off₁ q₁ ≠ lanePointFrame off₂ q₂) ∧
      CircuitFS.step prev₁ 0x4c414e455054 (lanePointFrame off₁ q₁) =
        CircuitFS.step prev₂ 0x4c414e455054 (lanePointFrame off₂ q₂)) := by
  by_cases hp : prev₁ = prev₂
  · by_cases hf : lanePointFrame off₁ q₁ = lanePointFrame off₂ q₂
    · obtain ⟨hOff, hQ⟩ := lanePointFrame_injective hf
      exact .inl ⟨hp, hOff, hQ⟩
    · exact .inr ⟨.inr hf, h⟩
  · exact .inr ⟨.inl hp, h⟩

/-- Prefix-free `natWords` encoding and `Scaled.limbs` injectivity make
`laneAlphaFrame` unconditionally injective with no `< 2^64` range bound on
`off` or `ws.length`. -/
theorem laneAlphaFrame_injective {off₁ off₂ : Nat} {ws₁ ws₂ : List W}
    {shift₁ shift₂ : Bool} {low₁ low₂ : Low64}
    (h : laneAlphaFrame off₁ ws₁ shift₁ low₁ = laneAlphaFrame off₂ ws₂ shift₂ low₂) :
    off₁ = off₂ ∧ ws₁ = ws₂ ∧ shift₁ = shift₂ ∧ low₁ = low₂ := by
  simp only [laneAlphaFrame, List.append_assoc, List.cons_append, List.nil_append] at h
  obtain ⟨hOff, h1⟩ := natWords_append_inj off₁ off₂ _ _ h
  obtain ⟨hLen, h2⟩ := natWords_append_inj ws₁.length ws₂.length _ _ h1
  obtain ⟨hShiftWord, hFlat⟩ := List.cons.inj h2
  have eqShift : shift₁ = shift₂ := by
    cases shift₁ <;> cases shift₂
    · rfl
    · exact absurd hShiftWord (by decide)
    · exact absurd hShiftWord (by decide)
    · rfl
  have hFlatLen : (ws₁.flatMap Scaled.limbs).length = (ws₂.flatMap Scaled.limbs).length := by
    rw [flatMap_limbs_length, flatMap_limbs_length, hLen]
  obtain ⟨hWsFlat, hLowFlat⟩ := List.append_inj hFlat hFlatLen
  have eqWs : ws₁ = ws₂ := flatMap_limbs_inj hWsFlat
  have eqLowList : List.ofFn low₁ = List.ofFn low₂ := flatMap_limbs_inj hLowFlat
  have eqLow : low₁ = low₂ := by
    funext i
    have get := congrArg (fun l : List W => l[i.val]?) eqLowList
    rw [List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact i.isLt),
        List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact i.isLt),
        Option.some.injEq, List.getElem_ofFn, List.getElem_ofFn] at get
    exact get
  exact ⟨hOff, eqWs, eqShift, eqLow⟩

theorem laneAlphaSeed_binding {prev₁ prev₂ : Digest384} {off₁ off₂ : Nat}
    {ws₁ ws₂ : List W} {shift₁ shift₂ : Bool} {low₁ low₂ : Low64}
    (h : laneAlphaSeed prev₁ off₁ ws₁ shift₁ low₁ = laneAlphaSeed prev₂ off₂ ws₂ shift₂ low₂) :
    (prev₁ = prev₂ ∧ off₁ = off₂ ∧ ws₁ = ws₂ ∧ shift₁ = shift₂ ∧ low₁ = low₂) ∨
    ((prev₁ ≠ prev₂ ∨
        laneAlphaFrame off₁ ws₁ shift₁ low₁ ≠ laneAlphaFrame off₂ ws₂ shift₂ low₂) ∧
      CircuitFS.step prev₁ 0x4c414e45414c (laneAlphaFrame off₁ ws₁ shift₁ low₁) =
        CircuitFS.step prev₂ 0x4c414e45414c (laneAlphaFrame off₂ ws₂ shift₂ low₂)) := by
  by_cases hp : prev₁ = prev₂
  · by_cases hf : laneAlphaFrame off₁ ws₁ shift₁ low₁ = laneAlphaFrame off₂ ws₂ shift₂ low₂
    · obtain ⟨hOff, hWs, hShift, hLow⟩ := laneAlphaFrame_injective hf
      exact .inl ⟨hp, hOff, hWs, hShift, hLow⟩
    · exact .inr ⟨.inr hf, h⟩
  · exact .inr ⟨.inl hp, h⟩

/-- Materialize the `q` point coordinates once so `permWeights` does not
re-run `lanePointSeed` and `separation` on every coordinate lookup. -/
@[noinline, expose] def lanePointTable (prev : Digest384) (off q : Nat) : Array W :=
  let seed := lanePointSeed prev off q
  Array.ofFn fun i : Fin q =>
    CircuitFS.sample (CircuitFS.step seed 0x544155 [UInt64.ofNat i.val])

@[noinline, expose] def readPoint (q : Nat) (a : Array W) (i : Fin q) : W :=
  a[i.val]?.getD gf192Zero

private theorem tauPoint_get {m : Nat} (cs : List W) (i : Fin m) :
    tauPoint F cs i = cs[i.val]?.getD gf192Zero := by
  induction m generalizing cs with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    cases cs with
    | nil => rfl
    | cons x cs =>
      match i with
      | ⟨0, _⟩ => rfl
      | ⟨k + 1, hk⟩ => exact ih cs ⟨k, Nat.lt_of_succ_lt_succ hk⟩

theorem readPoint_lanePointTable (prev : Digest384) (off q : Nat) :
    readPoint q (lanePointTable prev off q) = lanePoint prev off q := by
  funext i
  simp only [readPoint, lanePointTable, Array.getElem?_ofFn, dite_eq_left i.isLt,
    Option.getD_some, lanePoint, separation, tauPoint_get, List.getElem?_map,
    List.getElem?_range i.isLt, Option.map_some]

@[noinline, expose] def readLow64 (a : Array W) (i : Fin 64) : W :=
  a[i.val]?.getD gf192Zero

/-- Materialize the 64 evaluations before passing a reader to the transpose.
Otherwise eta expansion can recompute the whole table on each read. -/
@[noinline, expose] def lowTable (prev : Digest384) (off q : Nat) (priv : Array W) : Array W :=
  let pt := lanePointTable prev off q
  let ws := permWeights (readPoint q pt)
  let cells := wireCells (lanePorts off ws) priv
  Array.ofFn fun i : Fin 64 => planes cells i.val

@[expose] def lowPlanes (prev : Digest384) (off q : Nat) (priv : Array W) : Low64 :=
  readLow64 (lowTable prev off q priv)

/-- Index 0 is the direct opening, 1 and 2 are its byte-aligned projections. -/
@[expose] def laneSource (k i : Nat) : Nat :=
  if k = 0 then i else if k = 1 then i+8 else if 56 ≤ i ∧ i < 64 then i-56 else 64

@[expose] def laneProjection (k : Nat) (low : Low64) (i : Nat) : W :=
  extendLow64 low (laneSource k i)

@[expose] def subfield64Row (alpha : W) (off : Nat) (ws : List W) (low : Low64) :=
  bridgeRow alpha (lanePorts off ws) (extendLow64 low)

@[expose] def laneRowsAt (alpha : W) (off q : Nat) (shift : Bool) (ws : List W)
    (low : Low64) : Rows :=
  (List.range (if shift then 3 else 1)).map fun k =>
    bridgeRow alpha (lanePorts (off+k*2^q) ws) (laneProjection k low)

@[expose] def laneRows (prev : Digest384) (off q : Nat) (shift : Bool) (low : Low64) : Rows :=
  let pt := lanePointTable prev off q
  let ws := permWeights (readPoint q pt)
  laneRowsAt (laneAlpha prev off ws shift low) off q shift ws low

theorem laneRows_eq (prev : Digest384) (off q : Nat) (shift : Bool) (low : Low64) :
    laneRows prev off q shift low =
      let ws := permWeights (lanePoint prev off q)
      laneRowsAt (laneAlpha prev off ws shift low) off q shift ws low := by
  simp only [laneRows, readPoint_lanePointTable]

theorem laneRows_length (prev : Digest384) (off q : Nat) (shift : Bool) (low : Low64) :
    (laneRows prev off q shift low).length = if shift then 3 else 1 := by
  rw [laneRows, laneRowsAt, List.length_map, List.length_range]

theorem laneRows_mem (prev : Digest384) (off q : Nat) (shift : Bool) (low : Low64)
    (row : GateRow W) (hr : row ∈ laneRows prev off q shift low) :
    ∃ alpha start ws f, row = bridgeRow alpha (lanePorts start ws) f ∧
      ws.length = 2^q ∧ start+2^q ≤ off+(if shift then 3 else 1)*2^q := by
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hr
  refine ⟨_,_,_,_,rfl,permWeights_length _,?_⟩
  rw [Nat.add_assoc, ← Nat.succ_mul]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (List.mem_range.mp hk)) _

theorem laneRows_first (alpha : W) (off q : Nat) (ws : List W) (low : Low64) :
    laneRowsAt alpha off q false ws low = [subfield64Row alpha off ws low] := by
  simp only [laneRowsAt, Bool.false_eq_true, ↓reduceIte, List.range_one, List.map_cons,
    List.map_nil, Nat.zero_mul, Nat.add_zero]
  rfl

@[expose] def lanePart (k : Nat) (x : UInt64) : UInt64 :=
  if k = 0 then x else if k = 1 then x >>> 8 else x <<< 56

@[expose] def laneDefect (off q k i : Nat) (priv : Array W) (y : Cube q) : W :=
  let a := priv[off+cubeIndex y]?.getD gf192Zero
  let b := priv[off+k*2^q+cubeIndex y]?.getD gf192Zero
  (F).add (cellBit b i) (cellBit (laneWord (lanePart k a.w0)) i)

/-- Every defect evaluates to zero, including a fixed nonzero one. -/
@[expose] def SubfieldPointFlip (off q : Nat) (shift : Bool) (priv : Array W) (z : Point q) : Prop :=
  (∃ k < (if shift then 3 else 1), ∃ i < 192, ∃ y, laneDefect off q k i priv y ≠ (F).zero) ∧
    ∀ k < (if shift then 3 else 1), ∀ i < 192, mle F (laneDefect off q k i priv) z = (F).zero

/-- One incorrect plane suffices to count all scalars passing the simultaneous rows. -/
@[expose] def SubfieldBridgeFlip (off q : Nat) (shift : Bool) (ws : List W)
    (low : Low64) (priv : Array W) (alpha : W) : Prop :=
  (∃ k < (if shift then 3 else 1), ∃ i < 192,
    laneProjection k low i ≠ planes (wireCells (lanePorts (off+k*2^q) ws) priv) i) ∧
  ∀ k < (if shift then 3 else 1), bridgeClaim alpha (laneProjection k low) =
    bridgeOpening alpha (wireCells (lanePorts (off+k*2^q) ws) priv)

@[expose] def SubfieldCharge (prev : Digest384) (off q : Nat) (shift : Bool)
    (low : Low64) (priv : Array W) : Prop :=
  let z := lanePoint prev off q
  let ws := permWeights z
  SubfieldPointFlip off q shift priv z ∨
    SubfieldBridgeFlip off q shift ws low priv (laneAlpha prev off ws shift low)

variable {q : Nat}

private theorem lane_cells (off : Nat) (priv : Array W) (z : Point q) :
    wireCells (lanePorts off (permWeights z)) priv =
      List.ofFn fun m : Fin (2^q) => (rowBasis F z m.val, priv[off+m.val]?.getD gf192Zero) := by
  apply List.ext_getElem?
  intro j
  have len : (wireCells (lanePorts off (permWeights z)) priv).length = 2^q := by
    rw [wireCells, List.length_map, lanePorts, List.length_ofFn, permWeights_length]
  by_cases h : j < 2^q
  · rw [List.getElem?_eq_getElem (by rwa [len]),
      List.getElem?_eq_getElem (by rwa [List.length_ofFn])]
    have val (a : List W) (t : Fin a.length) : a[t] = a[t.val] := rfl
    simp only [wireCells, List.getElem_map, lanePorts, List.getElem_ofFn, val, permWeights]
  · rw [List.getElem?_eq_none (by rw [len]; omega),
      List.getElem?_eq_none (by rw [List.length_ofFn]; omega)]

theorem lanePlanes_mle (off : Nat) (priv : Array W) (z : Point q) (i : Nat) :
    planes (wireCells (lanePorts off (permWeights z)) priv) i =
      mle F (fun y => cellBit (priv[off+cubeIndex y]?.getD gf192Zero) i) z := by
  rw [lane_cells, planes_range (rowBasis F z) (fun j => priv[off+j]?.getD gf192Zero) i (2^q),
    ← mle_eq_range F (fun j => cellBit (priv[off+j]?.getD gf192Zero) i) z]

private theorem lowPlanes_get (prev : Digest384) (off q : Nat) (priv : Array W) (i : Fin 64) :
    lowPlanes prev off q priv i =
      planes (wireCells (lanePorts off (permWeights (lanePoint prev off q))) priv) i.val := by
  simp only [lowPlanes, lowTable, readLow64, Array.getElem?_ofFn, dite_eq_left i.isLt,
    Option.getD_some, readPoint_lanePointTable]

private theorem lane_bit (x : UInt64) (i : Nat) :
    cellBit (laneWord x) i = ofBit (x.toBitVec.getLsbD i) := by
  by_cases hi : i < 64
  · rw [cellBit, Nat.div_eq_of_lt hi, Nat.mod_eq_of_lt hi]
    rfl
  · have h : limb (laneWord x) (i/64) = 0 := by
      rw [limb, ite_eq_right (by omega)]
      split <;> rfl
    rw [cellBit, h, BitVec.getLsbD_of_ge x.toBitVec i (by omega)]
    change ofBit ((0#64).getLsbD _) = _
    rw [BitVec.getLsbD_zero]

private theorem part_bit (a : W) (k i : Nat) :
    cellBit (laneWord (lanePart k a.w0)) i =
      if laneSource k i < 64 then cellBit a (laneSource k i) else gf192Zero := by
  have read (j : Nat) : ofBit (a.w0.toBitVec.getLsbD j) =
      if j < 64 then cellBit a j else gf192Zero := by
    split
    · rename_i hj
      rw [cellBit, Nat.div_eq_of_lt hj, Nat.mod_eq_of_lt hj]
      rfl
    · rw [BitVec.getLsbD_of_ge _ _ (by omega)]
      rfl
  rw [← read, lane_bit, lanePart, laneSource]
  split
  · rfl
  split
  · rw [show (a.w0 >>> 8).toBitVec = a.w0.toBitVec >>> (8 : Nat) by rfl,
        BitVec.getLsbD_ushiftRight, Nat.add_comm 8 i]
  · rw [show (a.w0 <<< 56).toBitVec = a.w0.toBitVec <<< (56 : Nat) by rfl,
        BitVec.getLsbD_shiftLeft]
    by_cases h : i < 56
    · simp only [decide_eq_true h, Bool.not_true, Bool.and_false, Bool.false_and,
        ite_eq_right (show ¬(56 ≤ i ∧ i < 64) by omega), BitVec.getLsbD_of_ge a.w0.toBitVec 64 (by decide)]
    · split
      · simp only [decide_eq_false h, Bool.not_false, Bool.true_and,
          decide_eq_true (show i < 64 by omega)]
      · simp only [decide_eq_false (show ¬i < 64 by omega), Bool.false_and,
          BitVec.getLsbD_of_ge a.w0.toBitVec 64 (by decide)]

private theorem projection_mle (prev : Digest384) (off q : Nat) (priv : Array W) (k i : Nat) :
    laneProjection k (lowPlanes prev off q priv) i =
      mle F (fun y => cellBit (laneWord
        (lanePart k (priv[off+cubeIndex y]?.getD gf192Zero).w0)) i) (lanePoint prev off q) := by
  simp only [laneProjection, extendLow64, part_bit]
  split
  · simp only [lowPlanes_get, lanePlanes_mle]
  · simp only [mle_eq_cubeSum1, cube_const]

private theorem actual_part (off q : Nat) (shift : Bool) (priv : Array W)
    (bank : LaneBank off q shift priv) (k : Nat) (hk : k < (if shift then 3 else 1))
    (m : Nat) (hm : m < 2^q) :
    priv[off+k*2^q+m]?.getD gf192Zero =
      laneWord (lanePart k (priv[off+m]?.getD gf192Zero).w0) := by
  obtain ⟨x,hx,hs⟩ := bank m hm
  rw [hx]
  have choices : k = 0 ∨ (k = 1 ∨ k = 2) ∧ shift = true := by
    cases shift with
    | false =>
      change k < 1 at hk
      exact .inl (by omega)
    | true =>
      change k < 3 at hk
      by_cases h : k = 0
      · exact .inl h
      · exact .inr ⟨by omega,rfl⟩
  rcases choices with rfl | ⟨rfl | rfl,h⟩
  · rw [Nat.zero_mul, Nat.add_zero]
    exact hx
  · rw [Nat.one_mul]
    exact (hs h).1
  · exact (hs h).2

theorem subfield64_complete (prev : Digest384) (off q : Nat) (shift : Bool) (pub priv : Array W)
    (bank : LaneBank off q shift priv) :
    Holds pub priv (laneRows prev off q shift (lowPlanes prev off q priv)) := by
  rw [laneRows_eq]
  intro row hr
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hr
  have good : laneProjection k (lowPlanes prev off q priv) =
      planes (wireCells (lanePorts (off+k*2^q) (permWeights (lanePoint prev off q))) priv) := by
    funext i
    rw [projection_mle, lanePlanes_mle]
    apply congrArg (fun t => mle F t (lanePoint prev off q))
    funext y
    rw [actual_part off q shift priv bank k (List.mem_range.mp hk) _ (toNatBits_lt_two_pow y)]
  rw [bridgeRow_iff, good, bridge_complete]

private theorem laneBank_of_zero (off q : Nat) (shift : Bool) (priv : Array W)
    (zero : ∀ k < (if shift then 3 else 1), ∀ i < 192, ∀ y,
      laneDefect off q k i priv y = (F).zero) :
    LaneBank off q shift priv := by
  intro m hm
  obtain ⟨y,rfl⟩ := cubeIndex_surjective m hm
  let a := priv[off+cubeIndex y]?.getD gf192Zero
  have good (k : Nat) (hk : k < (if shift then 3 else 1)) :
      priv[off+k*2^q+cubeIndex y]?.getD gf192Zero = laneWord (lanePart k a.w0) := by
    apply cellBit_ext
    intro i hi
    exact (F).neg_unique (zero k hk i hi y)
  have main := good 0 (by split <;> decide)
  rw [Nat.zero_mul, Nat.add_zero] at main
  refine ⟨a.w0,main,?_⟩
  intro hs
  have right := good 1 (by rw [hs]; decide)
  rw [Nat.one_mul] at right
  exact ⟨right, good 2 (by rw [hs]; decide)⟩

private theorem laneDefect_zero (prev : Digest384) (off q : Nat) (shift : Bool)
    (low : Low64) (priv : Array W)
    (eq : ∀ k < (if shift then 3 else 1), ∀ i < 192,
      laneProjection k low i = planes
        (wireCells (lanePorts (off+k*2^q) (permWeights (lanePoint prev off q))) priv) i) :
    ∀ k < (if shift then 3 else 1), ∀ i < 192,
      mle F (laneDefect off q k i priv) (lanePoint prev off q) = (F).zero := by
  have honest : low = lowPlanes prev off q priv := by
    funext j
    have atZero := eq 0 (by split <;> decide) j.val (by omega)
    rw [Nat.zero_mul, Nat.add_zero, laneProjection, laneSource, ite_eq_left rfl,
      extendLow64, dite_eq_left j.isLt, ← lowPlanes_get prev off q priv j] at atZero
    exact atZero
  subst low
  intro k hk i hi
  have step := eq k hk i hi
  rw [projection_mle, lanePlanes_mle, mle_eq_cubeSum1, mle_eq_cubeSum1] at step
  simp only [laneDefect, mle_eq_cubeSum1, (F).left_distrib, cube_add, step]
  exact (F).add_right_neg _

/-- Every bank word is the zero extension of its first limb. In shift mode
the same conclusion also fixes the two byte pieces with no extra planes. -/
theorem subfield64_extract (prev : Digest384) (off q : Nat) (shift : Bool) (low : Low64)
    (pub priv : Array W) (ok : Holds pub priv (laneRows prev off q shift low)) :
    LaneBank off q shift priv ∨ SubfieldCharge prev off q shift low priv := by
  rw [laneRows_eq] at ok
  let z := lanePoint prev off q
  let ws := permWeights z
  let alpha := laneAlpha prev off ws shift low
  have rows (k : Nat) (hk : k < (if shift then 3 else 1)) :
      rowHolds (bridgeRow alpha (lanePorts (off+k*2^q) ws) (laneProjection k low)) pub priv :=
    ok _ (List.mem_map.mpr ⟨k,List.mem_range.mpr hk,rfl⟩)
  by_cases bad : ∃ k < (if shift then 3 else 1), ∃ i < 192,
      laneProjection k low i ≠ planes (wireCells (lanePorts (off+k*2^q) ws) priv) i
  · exact .inr (.inr ⟨bad, fun k hk => (bridgeRow_iff ..).mp (rows k hk)⟩)
  have eq (k : Nat) (hk : k < (if shift then 3 else 1)) :
      ∀ i < 192, laneProjection k low i = planes (wireCells (lanePorts (off+k*2^q) ws) priv) i :=
    (bridgeRow_extract _ _ _ _ _ (rows k hk)).resolve_right fun h => bad ⟨k,hk,h.1⟩
  by_cases nz : ∃ k < (if shift then 3 else 1), ∃ i < 192, ∃ y,
      laneDefect off q k i priv y ≠ (F).zero
  · exact .inr (.inl ⟨nz, laneDefect_zero prev off q shift low priv eq⟩)
  exact .inl (laneBank_of_zero off q shift priv fun k hk i hi y =>
    Decidable.not_not.mp fun ne => nz ⟨k,hk,i,hi,y,ne⟩)

theorem LaneBank.word_eq {off q : Nat} {shift : Bool} {priv : Array W}
    (bank : LaneBank off q shift priv) (m : Nat) (hm : m < 2^q) :
    priv[off+m]?.getD gf192Zero = laneWord (priv[off+m]?.getD gf192Zero).w0 := by
  obtain ⟨x,hx,_⟩ := bank m hm
  exact hx.trans (congrArg (fun a : W => laneWord a.w0) hx).symm

/-- A nonzero middle or high limb cannot satisfy the lane rows outside a
point-separation or transpose event for this same committed bank. -/
theorem subfield64_high_limb {prev : Digest384} {off q : Nat} {shift : Bool} {low : Low64}
    {pub priv : Array W} (ok : Holds pub priv (laneRows prev off q shift low))
    (m : Nat) (hm : m < 2^q)
    (bad : (priv[off+m]?.getD gf192Zero).w1 ≠ 0 ∨ (priv[off+m]?.getD gf192Zero).w2 ≠ 0) :
    SubfieldCharge prev off q shift low priv := by
  refine (subfield64_extract prev off q shift low pub priv ok).resolve_left ?_
  intro bank
  have h := bank.word_eq m hm
  exact bad.elim (fun ne => ne (congrArg GF192Word.w1 h))
    (fun ne => ne (congrArg GF192Word.w2 h))

/-- A single fixed row and plane witnesses the error independently of the
point. All bad tapes are contained in its zero set, at most a q/|S| fraction
of the grid on any nonempty alphabet S without repeats. -/
theorem subfield_point_bound (off q : Nat) (shift : Bool) (priv : Array W)
    (bad : ¬LaneBank off q shift priv) (coins : List W) (nd : coins.Nodup) :
    ∃ k < (if shift then 3 else 1), ∃ i < 192,
      (∀ z, SubfieldPointFlip off q shift priv z →
        mle F (laneDefect off q k i priv) z = (F).zero) ∧
      ((coinDraws coins q).filter (fun cs =>
        decide (mle F (laneDefect off q k i priv) (tauPoint F cs) = (F).zero))).length *
        coins.length ≤ q * (coinDraws coins q).length := by
  by_cases nz : ∃ k < (if shift then 3 else 1), ∃ i < 192, ∃ y,
      laneDefect off q k i priv y ≠ (F).zero
  · obtain ⟨k,hk,i,hi,live⟩ := nz
    exact ⟨k,hk,i,hi,fun _ h => h.2 k hk i hi,
      tau_separation_bound F gf192_cancel _ live coins nd⟩
  · exact False.elim (bad (laneBank_of_zero off q shift priv fun k hk i hi y =>
      Decidable.not_not.mp fun ne => nz ⟨k,hk,i,hi,y,ne⟩))

/-- A fixed incorrect message passes all rows for at most 191 scalars even
when the same challenge binds both byte projections. -/
theorem subfield_bridge_bound (off q : Nat) (shift : Bool) (ws : List W)
    (low : Low64) (priv : Array W) (coins : List W) (nd : coins.Nodup)
    (bad : ∀ a ∈ coins, SubfieldBridgeFlip off q shift ws low priv a) :
    coins.length ≤ 191 := by
  cases coins with
  | nil => decide
  | cons a rest =>
    obtain ⟨k,hk,wrong⟩ := (bad a (.head _)).1
    exact bridge_flip_le (wireCells (lanePorts (off+k*2^q) ws) priv) (laneProjection k low) _ nd
      fun b hb => ⟨wrong, (bad b hb).2 k hk⟩

/-- Two independent lanes with both pieces at their actual offsets. -/
theorem laneBank_pair (x y : UInt64) :
    LaneBank 0 1 true #[laneWord x, laneWord y, laneWord (x >>> 8), laneWord (y >>> 8),
      laneWord (x <<< 56), laneWord (y <<< 56)] := by
  intro m hm
  have pair : m = 0 ∨ m = 1 := by omega
  rcases pair with rfl | rfl
  · exact ⟨x,rfl,fun _ => ⟨rfl,rfl⟩⟩
  · exact ⟨y,rfl,fun _ => ⟨rfl,rfl⟩⟩

/-- At alpha zero only the low bit of each plane contributes. This erroneous
message differs from the single-word zero table on coefficient one. -/
theorem subfieldBridgeFlip_witness :
    SubfieldBridgeFlip 0 0 false [gf192One] (fun _ => ⟨2,0,0⟩) #[gf192Zero] gf192Zero := by
  have cells : wireCells (lanePorts (0+0*2^0) [gf192One]) #[gf192Zero] =
      [(gf192One,gf192Zero)] := rfl
  have zero (i : Nat) : cellBit gf192Zero i = gf192Zero := by
    change cellBit (laneWord 0) i = gf192Zero
    rw [lane_bit]
    change ofBit ((0#64).getLsbD i) = _
    rw [BitVec.getLsbD_zero]
    rfl
  have z (x : W) : gf192RingModel.mul x gf192Zero = gf192Zero := (F).mul_zero x
  have z' (x : W) : gf192RingModel.mul gf192Zero x = gf192Zero := (F).zero_mul x
  constructor
  · refine ⟨0,by decide,0,by decide,?_⟩
    rw [cells, planes, planes, zero, z]
    exact fun e => absurd (show (2 : UInt64) = 0 from congrArg GF192Word.w0 e) (by decide)
  · intro k hk
    obtain rfl : k = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hk)
    rw [cells, bridgeOpening, bridgeOpening, z, bridgeClaim, List.ofFn_succ, horner, z']
    apply congrArg (fun x => gf192RingModel.add x gf192Zero)
    apply cellBit_ext
    intro i hi
    rw [bitTranspose_entry _ _ _ hi, zero]
    change cellBit (extendLow64 (fun _ => ⟨2,0,0⟩) i) 0 = gf192Zero
    rw [extendLow64]
    split <;> rfl

end Aurora.Exec.KeccakGkr384
end
