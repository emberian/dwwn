module
/-
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Proof.MoeFold
public import Aurora.Proof.OcpStableTopK

/-!
# Packed MXFP4 contractions with one final BF16 rounding

OCP MX v1.0 §§5.3.3, 5.4.1, 6.1–6.2 specifies the block values and the shared
scale. This profile uses aligned blocks, low nibble first, rejects NaN scales,
and sums exactly. All integer numerators below are in units of 2⁻²⁵⁶.

The public router API lives in `OcpStableTopK`. The last two sections
use its certificates for sparse expert evaluation and QSA key selection.
-/

public section
namespace Aurora.Proof.OcpMxfp4AndTopK

open Aurora.Proof.MoeFold Aurora.Proof.MBP

/-- Signed double of an E2M1 element in OCP bit order. -/
@[expose] def ocpDecodeTwiceE2M1 (nib : Fin 16) : Int :=
  let mag : Int := #[0, 1, 2, 3, 4, 6, 8, 12][nib.val % 8]'(Nat.mod_lt _ (by decide))
  if nib.val < 8 then mag else -mag

/-- Move positive codes to slots 8–15, reverse the negative half into 7–0.
The two zero *codes* stay distinct even though both decode to zero. -/
@[expose] def ocpRecodeToPalette (n : Fin 16) : Fin 16 :=
  if h : n.val < 8 then ⟨8 + n.val, by omega⟩ else ⟨15 - n.val, by omega⟩

@[expose] def paletteToOcp (n : Fin 16) : Fin 16 :=
  if h : n.val < 8 then ⟨15 - n.val, by omega⟩ else ⟨n.val - 8, by omega⟩

theorem ocpRecodeToPalette_bijective :
    (∀ n, paletteToOcp (ocpRecodeToPalette n) = n) ∧
    (∀ n, ocpRecodeToPalette (paletteToOcp n) = n) := by decide

theorem ocpDecodeTwiceE2M1_eq_palette_recode :
    ∀ n : Fin 16, ocpDecodeTwiceE2M1 n = e2m1PaletteInt (ocpRecodeToPalette n) := by decide

/-- Unbiased binary exponent. Even byte zero denotes a nonzero scale. -/
@[expose] def ocpDecodeE8M0? (byte : UInt8) : Option Int :=
  if byte == 255 then none else some ((byte.toNat : Int) - 127)

theorem ocpDecodeE8M0_spec (b : UInt8) :
    (ocpDecodeE8M0? b = none ↔ b = 255) ∧
    (b ≠ 255 → ocpDecodeE8M0? b = some ((b.toNat : Int) - 127)) := by
  simp [ocpDecodeE8M0?]

/-- Logical 17-byte block. The vector length is checked at construction. -/
structure OcpMxBlock17 where
  payload : Vector UInt8 16
  scale : UInt8
  deriving Repr, Inhabited

@[expose] def OcpMxBlock17.nibble (b : OcpMxBlock17) (i : Fin 32) : Fin 16 :=
  let byte := b.payload[i.val / 2]'(by omega)
  ⟨(if i.val % 2 = 0 then byte.toNat else byte.toNat / 16) % 16, Nat.mod_lt _ (by decide)⟩

/-- Recover every original payload byte at its physical index. A common
permutation on the two inputs could preserve every dot while violating this. -/
theorem nibble_repack (x : OcpMxBlock17) (i : Fin 16) :
    (x.nibble ⟨2 * i.val, by omega⟩).val +
      16 * (x.nibble ⟨2 * i.val + 1, by omega⟩).val = x.payload[i].toNat := by
  simp only [OcpMxBlock17.nibble]
  simp only [show 2 * i.val / 2 = i.val by omega, show (2 * i.val + 1) / 2 = i.val by omega,
      ite_eq_left (show 2 * i.val % 2 = 0 by omega),
      ite_eq_right (show ¬(2 * i.val + 1) % 2 = 0 by omega)]
  have := x.payload[i.val].toNat_lt
  change _ = x.payload[i.val].toNat
  omega

/-- Direct read of the 32 raw lanes without a palette permutation buffer. -/
@[expose] def dot32Unscaled (x w : OcpMxBlock17) : Int :=
  Fin.foldr 32 (fun i acc =>
    ocpDecodeTwiceE2M1 (x.nibble i) * ocpDecodeTwiceE2M1 (w.nibble i) + acc) 0

private theorem foldr_eq_finSum {n : Nat} (f : Fin n → Int) :
    Fin.foldr n (fun i acc => f i + acc) 0 = finSum intRingModel f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Fin.foldr_succ]
    exact congrArg (f 0 + ·) (ih (fun i => f i.succ))

theorem dot32Unscaled_eq_moeFold (x w : OcpMxBlock17) :
    dot32Unscaled x w = mxfp4MicroBlockDotInt
      (ocpRecodeToPalette ∘ x.nibble) (ocpRecodeToPalette ∘ w.nibble) := by
  simp only [dot32Unscaled, mxfp4MicroBlockDotInt, Function.comp_apply,
    ocpDecodeTwiceE2M1_eq_palette_recode]
  exact foldr_eq_finSum (fun i => e2m1PaletteInt (ocpRecodeToPalette (x.nibble i)) *
    e2m1PaletteInt (ocpRecodeToPalette (w.nibble i)))

theorem dot32Unscaled_bounds (x w : OcpMxBlock17) :
    -4608 ≤ dot32Unscaled x w ∧ dot32Unscaled x w ≤ 4608 := by
  rw [dot32Unscaled_eq_moeFold]
  exact ⟨(mxfp4_microBlock32_dot_bounds _ _).1, (mxfp4_microBlock32_dot_bounds _ _).2.1⟩

/-- Validate both full arrays before taking the zip. A zero dot cannot mask NaN. -/
@[expose] def validBlocks (xs ws : Array OcpMxBlock17) : Bool :=
  xs.size == ws.size && xs.all (fun b => (ocpDecodeE8M0? b.scale).isSome) &&
    ws.all (fun b => (ocpDecodeE8M0? b.scale).isSome)

theorem validBlocks_iff (xs ws : Array OcpMxBlock17) :
    validBlocks xs ws = true ↔ xs.size = ws.size ∧
      (∀ x ∈ xs, x.scale ≠ 255) ∧ (∀ w ∈ ws, w.scale ≠ 255) := by
  have h (b : UInt8) : (ocpDecodeE8M0? b).isSome = true ↔ b ≠ 255 := by
    simp [ocpDecodeE8M0?]
  simp only [validBlocks, Bool.and_eq_true, beq_iff_eq, Array.all_eq_true_iff_forall_mem, h,
    and_assoc]

/-- Cached block product. Subtracting both biases and halving both mantissas
gives 2^(bx + bw - 256), so the raw byte sum is already the bit offset. -/
structure BlockProduct where
  coeff : Int
  offset : Nat
  bound : coeff.natAbs ≤ 4608

@[expose] def blockProduct (x w : OcpMxBlock17) : BlockProduct :=
  ⟨dot32Unscaled x w, x.scale.toNat + w.scale.toNat, by
    have h := dot32Unscaled_bounds x w
    omega⟩

@[expose] def products (xs ws : Array OcpMxBlock17) : Array BlockProduct :=
  Array.zipWith blockProduct xs ws

@[expose] def alignedSum (ps : Array BlockProduct) (anchor : Nat) : Int :=
  ps.foldl (fun a p => a + p.coeff * 2 ^ (p.offset - anchor)) 0

/-- Arithmetic projection on the common prefix. Only interpreted after validation. -/
@[expose] def exactDyadicDotVal (xs ws : Array OcpMxBlock17) : Int :=
  alignedSum (products xs ws) 0

@[expose] def exactDyadicDot (xs ws : Array OcpMxBlock17) : Option Int :=
  if validBlocks xs ws then some (exactDyadicDotVal xs ws) else none

theorem exactDyadicDot_eq_none_iff (xs ws : Array OcpMxBlock17) :
    exactDyadicDot xs ws = none ↔ xs.size ≠ ws.size ∨
      (∃ x ∈ xs, x.scale = 255) ∨ (∃ w ∈ ws, w.scale = 255) := by
  simp only [exactDyadicDot, ite_eq_right_iff, validBlocks_iff, reduceCtorEq, imp_false]
  simp [not_and]
  grind

/-- Reconstruct the integer at unit 2⁻²⁵⁶ from the unbiased exponents and
the independent palette dot. The factor 2⁻² undoes the two doubled mantissas.
The zero default for missing exponents is unreachable on a validated pair. -/
theorem exactDyadicDot_eq_decoded_sum (xs ws : Array OcpMxBlock17)
    (h : validBlocks xs ws = true) :
    exactDyadicDot xs ws = some ((xs.toList.zip ws.toList).map (fun (x,w) =>
      let ex := (ocpDecodeE8M0? x.scale).getD 0
      let ew := (ocpDecodeE8M0? w.scale).getD 0
      mxfp4MicroBlockDotInt (ocpRecodeToPalette ∘ x.nibble) (ocpRecodeToPalette ∘ w.nibble) *
        2 ^ (ex + ew - 2 + 256).toNat)).sum := by
  obtain ⟨_, hx, hw⟩ := (validBlocks_iff xs ws).mp h
  rw [exactDyadicDot, ite_eq_left h, exactDyadicDotVal, alignedSum, ← Array.foldl_toList,
    products, Array.toList_zipWith, ← List.map_uncurry_zip_eq_zipWith, List.sum_eq_foldl]
  simp only [List.foldl_map, Function.uncurry, Nat.sub_zero, Option.some.injEq]
  refine List.foldl_rel (r := Eq) rfl ?_
  rintro ⟨x,w⟩ hp a _ rfl
  have hm := List.of_mem_zip hp
  rw [(ocpDecodeE8M0_spec _).2 (hx _ (Array.mem_def.mpr hm.1)),
      (ocpDecodeE8M0_spec _).2 (hw _ (Array.mem_def.mpr hm.2))]
  simp only [blockProduct, dot32Unscaled_eq_moeFold, Option.getD_some]
  rw [show ((x.scale.toNat : Int) - 127 + (w.scale.toNat - 127) - 2 + 256).toNat =
    x.scale.toNat + w.scale.toNat by omega]

/-- Min and max of nonzero terms only. The empty interval starts inverted. -/
@[expose] def exponentWindow (ps : Array BlockProduct) : Nat × Nat :=
  ps.foldl (fun r p => if p.coeff = 0 then r else
    (min r.1 p.offset, max r.2 p.offset)) (509, 0)

/-- The shift factor is at most 2^44. Both multiplication and addition are Int64. -/
@[expose] def accumulate64 (ps : Array BlockProduct) (anchor : Nat) : Int64 :=
  ps.foldl (fun (a : Int64) (p : BlockProduct) => if p.coeff = (0 : Int) then a else
    a + Int64.ofInt p.coeff * Int64.ofNat (1 <<< (p.offset - anchor))) (Int64.ofInt 0)

@[expose] def fastProducts (ps : Array BlockProduct) : Option (Int × Nat) :=
  if ps.size ≤ 64 then
    let (lo, hi) := exponentWindow ps
    if hi - lo ≤ 44 then
      let anchor := if hi < lo then 0 else lo
      some ((accumulate64 ps anchor).toInt, anchor)
    else none
  else none

@[expose] def fastDotSpan44 (xs ws : Array OcpMxBlock17) : Option (Int × Nat) :=
  if validBlocks xs ws then fastProducts (products xs ws) else none

/-- Nearest integer quotient with ties resolved by the low bit of the quotient. -/
@[expose] def rneQuotient (m d : Nat) : Nat :=
  let q := m / d
  let r := m % d
  if 2*r > d ∨ (2*r = d ∧ q % 2 = 1) then q + 1 else q

/-- One rounding from units of 2⁻²⁵⁶ to BF16 bits. Subnormals and the first
normal binade share spacing 2⁻¹³³ (bit 123). Each subsequent binade moves
the spacing up one bit and adds 128 to the code. This also encodes carries
across binades, including the transition to infinity. Exact zero is +0.
A nonzero negative input retains its sign even if it rounds to zero. -/
@[expose] def roundDyadicToBf16Rne (z : Int) : UInt16 :=
  let m := z.natAbs
  let bin := m.log2 - 130
  let bits := bin * 128 + rneQuotient m (2 ^ (123 + bin))
  UInt16.ofNat ((if z < 0 then 0x8000 else 0) + min 0x7f80 bits)

/-- Reuse the decoded products on replay. The unbounded integer reference
also covers inputs longer than the nine-limb implementation's contract. -/
@[expose] def dotWithFallback (xs ws : Array OcpMxBlock17) : Option UInt16 :=
  if validBlocks xs ws then
    let ps := products xs ws
    some (roundDyadicToBf16Rne (match fastProducts ps with
      | some (a, lo) => a * 2 ^ lo
      | none => alignedSum ps 0))
  else none

/-! ## Width invariants -/

private theorem scale_le (b : UInt8) (h : b ≠ 255) : b.toNat ≤ 254 := by
  have hu := b.toNat_lt
  have hn : b.toNat ≠ 255 := fun he => h (UInt8.toNat_inj.mp he)
  omega

theorem products_offset_le {xs ws : Array OcpMxBlock17} (h : validBlocks xs ws = true)
    (p : BlockProduct) (hp : p ∈ products xs ws) : p.offset ≤ 508 := by
  obtain ⟨_, hx, hw⟩ := (validBlocks_iff xs ws).mp h
  obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp hp
  unfold products at *
  rw [Array.getElem_zipWith]
  rw [Array.size_zipWith] at hi
  exact Nat.add_le_add (scale_le _ (hx _ (Array.getElem_mem (by omega))))
    (scale_le _ (hw _ (Array.getElem_mem (by omega))))

/-- The bound applies to every prefix, including prefixes free of cancellation. -/
theorem alignedSum_bound (ps : Array BlockProduct) (anchor width : Nat)
    (h : ∀ p ∈ ps, p.coeff ≠ 0 → p.offset - anchor ≤ width) :
    (alignedSum ps anchor).natAbs ≤ ps.size * (4608 * 2 ^ width) := by
  refine Array.foldl_induction (as := ps)
    (fun i (a : Int) => a.natAbs ≤ i * (4608 * 2 ^ width)) (by simp) ?_
  intro i a ha
  have hb : (ps[i].coeff * (2 : Int) ^ (ps[i].offset - anchor)).natAbs ≤ 4608 * 2 ^ width := by
    by_cases hz : ps[i].coeff = 0
    · rw [hz, Int.zero_mul]; simp
    rw [Int.natAbs_mul, Int.natAbs_pow]
    exact Nat.mul_le_mul ps[i].bound
      (Nat.pow_le_pow_right (by decide) (h _ (Array.getElem_mem i.isLt) hz))
  rw [Nat.succ_mul]
  exact Nat.le_trans (Int.natAbs_add_le ..) (Nat.add_le_add ha hb)

theorem exactDyadicDot_width {xs ws : Array OcpMxBlock17} {z : Int}
    (h : exactDyadicDot xs ws = some z) :
    z.natAbs ≤ xs.size * (4608 * 2^508) := by
  unfold exactDyadicDot at h
  split at h
  next hv =>
    cases h
    have hp := alignedSum_bound (products xs ws) 0 508
      (fun p hm _ => products_offset_le hv p hm)
    rw [show (products xs ws).size = xs.size by
      simp only [products, Array.size_zipWith, (validBlocks_iff xs ws |>.mp hv).1, Nat.min_self]] at hp
    exact hp
  next => contradiction

set_option exponentiation.threshold 576 in
theorem exactDyadicDot_fits {xs ws : Array OcpMxBlock17} {z : Int}
    (h : exactDyadicDot xs ws = some z) :
    (xs.size ≤ 64 → z.natAbs < 2^527) ∧ (xs.size ≤ 8192 → z.natAbs < 2^(9*64-1)) := by
  have hw := exactDyadicDot_width h
  constructor <;> intro hs <;>
    exact Nat.lt_of_le_of_lt (Nat.le_trans hw (Nat.mul_le_mul_right _ hs)) (by decide)

private theorem window_contains (ps : Array BlockProduct) :
    ∀ p ∈ ps, p.coeff ≠ 0 →
      (exponentWindow ps).1 ≤ p.offset ∧ p.offset ≤ (exponentWindow ps).2 := by
  have step : ∀ j (hj : j < ps.size), j < ps.size → ps[j].coeff ≠ 0 →
      (exponentWindow ps).1 ≤ ps[j].offset ∧ ps[j].offset ≤ (exponentWindow ps).2 := by
    refine Array.foldl_induction (as := ps) (fun n (r : Nat × Nat) =>
      ∀ j (hj : j < ps.size), j < n → ps[j].coeff ≠ 0 →
        r.1 ≤ ps[j].offset ∧ ps[j].offset ≤ r.2) (by intros; omega) ?_
    intro i r ih j hj hj' hn
    by_cases hji : j = i.val
    · subst j
      rw [ite_eq_right (show ps[i].coeff ≠ 0 from hn)]
      exact ⟨Nat.min_le_right .., Nat.le_max_right ..⟩
    · have prior := ih j hj (by omega) hn
      split
      · exact prior
      · exact ⟨Nat.le_trans (Nat.min_le_left ..) prior.1, Nat.le_trans prior.2 (Nat.le_max_left ..)⟩
  intro p hp
  obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp hp
  exact step i hi hi

/-- Homomorphism into the machine word. The independent magnitude lemma
below is what lets us recover the signed value with no modular ambiguity. -/
private theorem accumulate64_eq (ps : Array BlockProduct) (anchor : Nat) :
    accumulate64 ps anchor = Int64.ofInt (alignedSum ps anchor) := by
  unfold accumulate64 alignedSum
  apply Array.foldl_hom Int64.ofInt
  intro x p
  split
  next hz => simp only [hz, Int.zero_mul, Int.add_zero]
  next =>
    rw [Nat.one_shiftLeft, Int64.ofInt_add, Int64.ofInt_mul]
    rfl

private theorem alignedSum_scale (ps : Array BlockProduct) (anchor : Nat)
    (h : ∀ p ∈ ps, p.coeff ≠ 0 → anchor ≤ p.offset) :
    alignedSum ps anchor * 2 ^ anchor = alignedSum ps 0 := by
  unfold alignedSum
  refine Array.foldl_rel (xs := ps) (r := fun a b : Int => a * 2 ^ anchor = b)
    (by simp) ?_
  intro p hp a b hab
  rw [Int.add_mul, hab, Nat.sub_zero, Int.mul_assoc, ← Int.pow_add]
  by_cases hz : p.coeff = 0
  · rw [hz, Int.zero_mul]; simp
  rw [Nat.sub_add_cancel (h p hp hz)]

private theorem fastProducts_sound {ps : Array BlockProduct} {a : Int} {anchor : Nat}
    (h : fastProducts ps = some (a, anchor)) :
    a * 2 ^ anchor = alignedSum ps 0 ∧ a.natAbs < 2^63 := by
  unfold fastProducts at h
  dsimp only at h
  split at h
  next hs =>
    split at h
    next hw =>
      let lo := (exponentWindow ps).1
      let hi := (exponentWindow ps).2
      let base := if hi < lo then 0 else lo
      have hcover : ∀ p ∈ ps, p.coeff ≠ 0 → base ≤ p.offset ∧ p.offset - base ≤ 44 := by
        intro p hp hn
        have hr := window_contains ps p hp hn
        unfold base hi lo
        split <;> omega
      have hb := alignedSum_bound ps base 44 (fun p hp hn => (hcover p hp hn).2)
      have h64 : (alignedSum ps base).natAbs < 2^63 :=
        Nat.lt_of_le_of_lt (Nat.le_trans hb (Nat.mul_le_mul_right _ hs)) (by decide)
      change some ((accumulate64 ps base).toInt, base) = some (a, anchor) at h
      rw [accumulate64_eq, Int64.toInt_ofInt_of_le (by omega) (by omega)] at h
      obtain ⟨ha, he⟩ := Prod.mk.inj (Option.some.inj h)
      rw [← ha, ← he]
      exact ⟨alignedSum_scale ps base (fun p hp hn => (hcover p hp hn).1), h64⟩
    next => contradiction
  next => contradiction

theorem fastDotSpan44_sound {xs ws : Array OcpMxBlock17} {acc : Int} {expMin : Nat}
    (h : fastDotSpan44 xs ws = some (acc, expMin)) :
    acc * 2 ^ expMin = exactDyadicDotVal xs ws ∧ acc.natAbs < 2^63 := by
  unfold fastDotSpan44 at h
  split at h
  · exact fastProducts_sound h
  · contradiction

theorem dotWithFallback_eq_roundRef (xs ws : Array OcpMxBlock17) :
    dotWithFallback xs ws = (exactDyadicDot xs ws).map roundDyadicToBf16Rne := by
  unfold dotWithFallback exactDyadicDot exactDyadicDotVal
  split
  · dsimp only [Option.map]
    cases h : fastProducts (products xs ws) with
    | none => rfl
    | some pair =>
      obtain ⟨a, lo⟩ := pair
      rw [← (fastProducts_sound h).1]
  · rfl

/-- Exact fast-path admission, phrased independently of the extrema scan.
The empty support (in particular an empty contraction) fits at anchor zero. -/
theorem fastDotSpan44_isSome_iff (xs ws : Array OcpMxBlock17) :
    (fastDotSpan44 xs ws).isSome = true ↔
      validBlocks xs ws = true ∧ xs.size ≤ 64 ∧
      ∃ lo, ∀ p ∈ products xs ws, p.coeff ≠ 0 → lo ≤ p.offset ∧ p.offset ≤ lo + 44 := by
  let ps := products xs ws
  unfold fastDotSpan44
  split
  next hv =>
    have hs : ps.size = xs.size := by
      simp only [ps, products, Array.size_zipWith, (validBlocks_iff xs ws |>.mp hv).1, Nat.min_self]
    change (fastProducts ps).isSome = true ↔ _ ∧ _ ∧ ∃ lo, ∀ p ∈ ps, _
    simp only [fastProducts, hs, hv, true_and]
    split
    next hsz =>
      simp only [hsz, true_and]
      split
      next hw =>
        refine iff_of_true rfl ⟨(exponentWindow ps).1, ?_⟩
        intro p hp hn
        have := window_contains ps p hp hn
        omega
      next hw =>
        constructor
        · intro h; contradiction
        rintro ⟨lo, hl⟩
        have hb : min lo 509 ≤ (exponentWindow ps).1 ∧ (exponentWindow ps).2 ≤ lo + 44 := by
          refine Array.foldl_induction (as := ps)
            (fun _ (r : Nat × Nat) => min lo 509 ≤ r.1 ∧ r.2 ≤ lo + 44)
            ⟨Nat.min_le_right .., Nat.zero_le _⟩ ?_
          intro i r ih
          split
          · exact ih
          next hn =>
            have hm := Array.getElem_mem (xs := ps) i.isLt
            have h₁ := hl _ hm hn
            exact ⟨Nat.le_min.mpr ⟨ih.1, Nat.le_trans (Nat.min_le_left ..) h₁.1⟩,
              Nat.max_le.mpr ⟨ih.2, h₁.2⟩⟩
        have hc : (exponentWindow ps).2 ≤ 508 := by
          refine Array.foldl_induction (as := ps) (fun _ (r : Nat × Nat) => r.2 ≤ 508)
            (Nat.zero_le _) ?_
          intro i r ih
          split
          · exact ih
          · exact Nat.max_le.mpr ⟨ih, products_offset_le hv _ (Array.getElem_mem i.isLt)⟩
        omega
    next hsz => simp [hsz]
  next hv => simp [hv]

/-- The executable significand rounding satisfies the signed residual
contract used by the existing quantization proofs, including both ties. -/
theorem rneQuotient_spec (m d : Nat) (hd : 0 < d) :
    let q := (rneQuotient m d : Int)
    RoundHalfToEven m d q ((m : Int) - q * d) := by
  have hm := Nat.mod_lt m hd
  have he : ((m / d : Nat) : Int) * d + ↑(m % d) = (m : Int) := by
    rw [Int.mul_comm, ← Int.natCast_mul, ← Int.natCast_add, Nat.div_add_mod]
  unfold rneQuotient RoundHalfToEven
  dsimp only
  split
  · rw [Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul]
    omega
  · omega

private theorem binade_iff (m b : Nat) :
    m.log2 - 130 = b ↔ (b = 0 ∨ 2 ^ (130 + b) ≤ m) ∧ m < 2 ^ (131 + b) := by
  by_cases hm : m = 0
  · subst m
    simp [Nat.pow_pos, eq_comm]
  rw [← Nat.le_log2 hm, ← Nat.log2_lt hm]
  omega

/-- Certificate for BF16 rounding without computing a logarithm, quotient or
remainder. Two power comparisons locate the spacing. The first interval
includes subnormals. The signed residual must be within half that spacing,
and either midpoint requires an even significand. -/
@[expose] def Bf16Rne (z : Int) (bits : UInt16) : Prop :=
  ∃ (bin q : Nat) (r : Int),
    (bin = 0 ∨ 2 ^ (130 + bin) ≤ z.natAbs) ∧ z.natAbs < 2 ^ (131 + bin) ∧
    RoundHalfToEven z.natAbs (2 ^ (123 + bin)) q r ∧
    bits = UInt16.ofNat ((if z < 0 then 0x8000 else 0) + min 0x7f80 (128 * bin + q))

theorem roundDyadicToBf16Rne_iff (z : Int) (bits : UInt16) :
    roundDyadicToBf16Rne z = bits ↔ Bf16Rne z bits := by
  let b := z.natAbs.log2 - 130
  let d := 2 ^ (123 + b)
  have hr := rneQuotient_spec z.natAbs d (Nat.pow_pos (by decide))
  have hb := (binade_iff z.natAbs b).mp rfl
  unfold roundDyadicToBf16Rne
  dsimp only
  rw [Nat.mul_comm _ 128]
  constructor
  · intro h
    exact ⟨b, rneQuotient z.natAbs d, _, hb.1, hb.2, hr, h.symm⟩
  · rintro ⟨bin, q, r, hl, hu, cert, he⟩
    have heq := (binade_iff z.natAbs bin).mpr ⟨hl, hu⟩
    subst bin
    have hq : rneQuotient z.natAbs d = q := Int.ofNat_inj.mp (roundHalfToEven_unique hr cert).1
    subst q
    exact he.symm

/-- The public result also admits an independent residual certificate on
the exact, validated numerator, regardless of the path taken. -/
theorem dotWithFallback_iff (xs ws : Array OcpMxBlock17) (bits : UInt16) :
    dotWithFallback xs ws = some bits ↔
      ∃ z, exactDyadicDot xs ws = some z ∧ Bf16Rne z bits := by
  rw [dotWithFallback_eq_roundRef]
  cases exactDyadicDot xs ws <;> simp [roundDyadicToBf16Rne_iff]

/-! ## Closed boundary witnesses -/

@[expose] def uniformBlock (payload scale : UInt8) : OcpMxBlock17 :=
  ⟨Vector.replicate 16 payload, scale⟩

/-- Exactly one +½ lane, with the remaining 31 lanes zero. -/
@[expose] def unitBlock (scale : UInt8) : OcpMxBlock17 :=
  ⟨Vector.ofFn (fun i => if i.val = 0 then 1 else 0), scale⟩

theorem dot32_extrema :
    dot32Unscaled (uniformBlock 0x77 254) (uniformBlock 0x77 254) = 4608 ∧
    dot32Unscaled (uniformBlock 0x77 254) (uniformBlock 0xff 254) = -4608 ∧
    dot32Unscaled (unitBlock 0) (unitBlock 0) = 1 := by decide

set_option exponentiation.threshold 576 in
set_option maxRecDepth 2048 in
theorem catastrophic_cancellation :
    let x := uniformBlock 0x77 254
    let w := uniformBlock 0xff 254
    let u := unitBlock 0
    fastDotSpan44 #[x,x,u] #[x,w,u] = none ∧
    exactDyadicDot #[x,x,u] #[x,w,u] = some 1 ∧
    dotWithFallback #[x,x,u] #[x,w,u] = some 0 := by
  simp only [dotWithFallback_eq_roundRef, exactDyadicDot, fastDotSpan44, fastProducts, exponentWindow,
    validBlocks, ← Array.all_toList, exactDyadicDotVal, products, alignedSum,
    ← Array.foldl_toList, Array.toList_zipWith]
  simp only [Array.size_zipWith]
  decide

/- The residual alone is too small to survive rounding. With a midpoint at
1 + 2⁻⁸, adding that same unit after cancellation changes the low BF16 bit. -/
set_option exponentiation.threshold 576 in
set_option maxRecDepth 2048 in
theorem cancellation_breaks_tie :
    let x := uniformBlock 0x77 254
    let w := uniformBlock 0xff 254
    let one := unitBlock 128
    let half := unitBlock 124
    let u := unitBlock 0
    dotWithFallback #[x,x,one,half] #[x,w,one,half] = some 0x3f80 ∧
    dotWithFallback #[x,x,one,half,u] #[x,w,one,half,u] = some 0x3f81 := by
  simp only [dotWithFallback_eq_roundRef, exactDyadicDot, validBlocks,
    ← Array.all_toList, exactDyadicDotVal, products, alignedSum,
    ← Array.foldl_toList, Array.toList_zipWith]
  decide

set_option exponentiation.threshold 576 in
set_option maxRecDepth 2048 in
theorem bf16_boundary_bits :
    roundDyadicToBf16Rne 0 = 0 ∧
    roundDyadicToBf16Rne (-(2^122)) = 0x8000 ∧
    roundDyadicToBf16Rne (2^122 + 1) = 1 ∧
    roundDyadicToBf16Rne (2^130 - 2^122) = 0x0080 ∧
    roundDyadicToBf16Rne (2^257 - 2^248) = 0x4000 ∧
    roundDyadicToBf16Rne (2^384 - 2^375 - 1) = 0x7f7f ∧
    roundDyadicToBf16Rne (2^384 - 2^375) = 0x7f80 ∧
    roundDyadicToBf16Rne (-(2^384)) = 0xff80 := by decide

/-! ## Consuming a certified MoE mask -/

open Aurora.Proof.PresSquares

/-- Only invoke active experts, in increasing ID order, after checking the mask. -/
@[expose] def checkedMoeSum {R : Type} (C : CommRingModel R) (scores : Array Int)
    (mask : Array Bool) (p k : Nat) (gate expertOut : Fin scores.size → R) : Option R :=
  if checkTopK scores mask p k then
    some (moeActiveSum C (fun e => if mask.getD e.val false then gate e else C.zero)
      expertOut ((List.finRange scores.size).filter fun e => mask.getD e.val false))
  else none

private theorem finRange_unique (n : Nat) : ListNodup (List.finRange n) := by
  suffices ∀ ids : List (Fin n), ids.Nodup → ListNodup ids from this _ (List.nodup_finRange n)
  intro ids
  induction ids with
  | nil => exact fun _ => True.intro
  | cons a as ih =>
    intro h
    exact ⟨(List.nodup_cons.mp h).1, ih (List.nodup_cons.mp h).2⟩

/-- The checked sparse evaluation agrees with the dense, stable top-k reference,
without assuming duplicate freedom or zero gates outside the mask. -/
theorem checkedMoeSum_iff {R : Type} (C : CommRingModel R) (scores : Array Int)
    (mask : Array Bool) (p k : Nat) (gate expertOut : Fin scores.size → R) (y : R) :
    checkedMoeSum C scores mask p k gate expertOut = some y ↔
      0 < k ∧ k ≤ scores.size ∧ (rankedIds scores)[k - 1]? = some p ∧
      mask = stableTopK scores k ∧
      moeFullSum C (fun e => if (stableTopK scores k).getD e.val false then gate e else C.zero)
        expertOut = y := by
  let keep := fun e : Fin scores.size => mask.getD e.val false
  have sparse : RouterSparsity C (fun e => if keep e then gate e else C.zero)
      ((List.finRange scores.size).filter keep) := by
    intro e absent
    have off : ¬ keep e := fun h => absent (List.mem_filter.mpr ⟨List.mem_finRange e, h⟩)
    exact ite_eq_right off
  rw [checkedMoeSum, sparseMoe_active_only_eq_full C _ _ _
    ((finRange_unique _).filter keep) sparse]
  split <;> rename_i h <;> rw [checkTopK_iff_ranked] at h
  · obtain ⟨hk, hn, hp, hm⟩ := h
    simp only [keep, hm, hk, hn, hp, true_and, Option.some.injEq]
  · exact ⟨(fun he => nomatch he),
      fun ⟨hk, hn, hp, hm, _⟩ => (h ⟨hk, hn, hp, hm⟩).elim⟩

/-! ## Complete groups and the causal tail of a sparse-attention query -/

/-- The score array contains exactly one entry per complete four-key group.
For short contexts select every available group. There is no pivot before
the first group is complete. -/
@[expose] def checkQsaGroups (contextLen : Nat) (scores : Array Int) (mask : Array Bool)
    (pivot : Option Nat) : Bool :=
  scores.size == contextLen / 4 &&
    match pivot with
    | none => scores.size == 0 && mask.size == 0
    | some p => checkTopK scores mask p (min 512 scores.size)

theorem checkQsaGroups_iff (n : Nat) (s : Array Int) (m : Array Bool) :
    (∃ p, checkQsaGroups n s m p = true) ↔
      s.size = n / 4 ∧ m = stableTopK s (min 512 s.size) := by
  have empty (h : s.size = 0) : stableTopK s (min 512 s.size) = #[] := by
    simp [stableTopK, h]
  constructor
  · rintro ⟨_ | p, hp⟩
    · simp only [checkQsaGroups, Bool.and_eq_true, beq_iff_eq] at hp
      rw [empty hp.2.1]
      exact ⟨hp.1, Array.eq_empty_of_size_eq_zero hp.2.2⟩
    · simp only [checkQsaGroups, Bool.and_eq_true, beq_iff_eq] at hp
      exact ⟨hp.1, ((checkTopK_iff_stableTopK _ _ _).mp ⟨p, hp.2⟩).2.2⟩
  · rintro ⟨hs, hm⟩
    by_cases hz : s.size = 0
    · exact ⟨none, by rw [hm, empty hz]; simp [checkQsaGroups, ← hs, hz]⟩
    obtain ⟨p, hp⟩ := (checkTopK_iff_stableTopK _ _ _).mpr ⟨by omega, Nat.min_le_right .., hm⟩
    exact ⟨some p, by simp [checkQsaGroups, hp, ← hs]⟩

/-- Expand the group selection without accessing a future key. The incomplete
tail has zero to three visible entries and bypasses the ranked groups. -/
@[expose] def qsaKeepsKey (n : Nat) (mask : Array Bool) (pos : Nat) : Bool :=
  decide (pos < n) && (pos / 4 == n / 4 || mask.getD (pos / 4) false)

theorem qsaKeepsKey_iff (n : Nat) (s : Array Int) (m : Array Bool) (p : Option Nat)
    (pos : Nat) (h : checkQsaGroups n s m p = true) :
    qsaKeepsKey n m pos = true ↔ pos < n ∧
      (4 * s.size ≤ pos ∨ (stableTopK s (min 512 s.size)).getD (pos / 4) false = true) := by
  obtain ⟨hs, rfl⟩ := (checkQsaGroups_iff n s m).mp ⟨p, h⟩
  simp only [qsaKeepsKey, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq]
  apply and_congr_right
  intro hpos
  have he : pos / 4 = n / 4 ↔ 4 * s.size ≤ pos := by omega
  rw [he]

end Aurora.Proof.OcpMxfp4AndTopK
