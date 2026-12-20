module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Prelude.BoundedXor

/-!
# Width-generic carry-save and parallel-prefix networks

Following the bit-weight argument of `SiliconEquiv`, prove the integer identity *before*
dropping the high carry, then compose in `BitVec w`. All alignment shifts occur in the
datapath. The prefix proof uses the carry into the low end of each doubling block.
-/

public section
namespace Aurora.Hardware

open Aurora.Prelude Aurora.Prelude.BoundedXor

variable {w : Nat}

/-- Keep the executable circuit structural, including where the logical gate is OR. -/
@[expose] def gateOr (x y : BitVec w) : BitVec w :=
  bvXor (bvXor x y) (boundedAnd x y)

theorem gateOr_eq (x y : BitVec w) : gateOr x y = x ||| y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp only [gateOr, bvXor_eq_native, boundedAnd_eq_native, BitVec.getLsbD_xor,
    BitVec.getLsbD_and, BitVec.getLsbD_or]
  cases x.getLsbD i <;> cases y.getLsbD i <;> rfl

/-- The value of one wire. -/
@[expose] def bitNat (b : Bool) : Nat := if b then 1 else 0

/-- Shared PAST compressor. The second row has weight two in integer mode. -/
@[expose] def csa3to2 (x y z : BitVec w) (modeGf2 : Bool) : BitVec w × BitVec w :=
  let p := bvXor x y
  let sum := bvXor p z
  let carry := if modeGf2 then 0#w else bvXor (boundedAnd x y) (boundedAnd z p)
  (sum, carry)

theorem csa3to2_bit (x y z : BitVec w) (i : Nat) :
    let (sInt, cInt) := csa3to2 x y z false
    let (sGf2, cGf2) := csa3to2 x y z true
    bitNat (x.getLsbD i) + bitNat (y.getLsbD i) + bitNat (z.getLsbD i) =
      bitNat (sInt.getLsbD i) + 2 * bitNat (cInt.getLsbD i) ∧
    sGf2.getLsbD i = xor (xor (x.getLsbD i) (y.getLsbD i)) (z.getLsbD i) ∧
    cGf2 = 0#w := by
  dsimp only [csa3to2]
  refine ⟨?_, ?_, rfl⟩
  · simp only [Bool.false_eq_true, ↓reduceIte, bvXor_eq_native, boundedAnd_eq_native, BitVec.getLsbD_xor,
      BitVec.getLsbD_and]
    cases x.getLsbD i <;> cases y.getLsbD i <;> cases z.getLsbD i <;> decide
  · simp only [bvXor_eq_native, BitVec.getLsbD_xor]

/-- **Shared Tri-Modal 3:2 Compressor Soundness (`past_csa3to2_trimodal_sound`):**
At every bit position `i < 64`:
- when `modeGf2 = false`, `(sum, carry)` satisfies the exact integer carry-save identity
  `bit(x) + bit(y) + bit(z) = bit(sum) + 2 * bit(carry)`;
- when `modeGf2 = true`, `sum` computes exact $\mathbb{F}_2$ parity `x_i ⊕ y_i ⊕ z_i` and
  `carry = 0#64` (zero carry propagation). -/
theorem past_csa3to2_trimodal_sound (x y z : BitVec 64) (i : Nat) (_hi : i < 64) :
    let (sInt, cInt) := csa3to2 x y z false
    let (sGf2, cGf2) := csa3to2 x y z true
    bitNat (x.getLsbD i) + bitNat (y.getLsbD i) + bitNat (z.getLsbD i) =
      bitNat (sInt.getLsbD i) + 2 * bitNat (cInt.getLsbD i) ∧
    sGf2.getLsbD i = xor (xor (x.getLsbD i) (y.getLsbD i)) (z.getLsbD i) ∧
    cGf2 = 0#64 :=
  csa3to2_bit x y z i

/-- Pack a little-endian column function by its bit weights. -/
@[expose] def natOfBits : Nat → (Nat → Bool) → Nat
  | 0, _ => 0
  | n+1, f => bitNat (f 0) + 2 * natOfBits n (fun i => f (i+1))

theorem testBit_natOfBits (n : Nat) (f : Nat → Bool) (i : Nat) :
    (natOfBits n f).testBit i = (decide (i < n) && f i) := by
  induction n generalizing f i with
  | zero => simp [natOfBits]
  | succ n ih =>
    cases i with
    | zero =>
      rw [natOfBits, Nat.testBit_zero, Nat.add_mul_mod_self_left]
      cases f 0 <;> simp [bitNat]
    | succ i =>
      have hd : (bitNat (f 0) + 2 * natOfBits n (fun j => f (j+1))) / 2 =
          natOfBits n (fun j => f (j+1)) := by
        cases f 0 <;> simp only [bitNat, Bool.false_eq_true, ↓reduceIte] <;> omega
      rw [natOfBits, Nat.testBit_succ, hd, ih]
      simp only [Nat.succ_lt_succ_iff]

private theorem pack_eq (x : BitVec w) : natOfBits w x.getLsbD = x.toNat := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_natOfBits]
  by_cases h : i < w
  · rw [decide_eq_true h, Bool.true_and]; rfl
  · rw [decide_eq_false h, Bool.false_and]
    exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x.isLt
      (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt h)))).symm

private theorem sum_columns (n : Nat) (x y z s c : Nat → Bool)
    (hc : ∀ i, bitNat (x i) + bitNat (y i) + bitNat (z i) = bitNat (s i) + 2 * bitNat (c i)) :
    natOfBits n s + 2 * natOfBits n c = natOfBits n x + natOfBits n y + natOfBits n z := by
  induction n generalizing x y z s c with
  | zero => rfl
  | succ n ih =>
    have hh := ih (fun i => x (i+1)) (fun i => y (i+1)) (fun i => z (i+1))
      (fun i => s (i+1)) (fun i => c (i+1)) (fun i => hc (i+1))
    have hl := hc 0
    simp only [natOfBits]
    omega

theorem csa3to2_exact (x y z : BitVec w) :
    (csa3to2 x y z false).1.toNat + 2 * (csa3to2 x y z false).2.toNat =
      x.toNat + y.toNat + z.toNat := by
  simpa only [pack_eq] using sum_columns w x.getLsbD y.getLsbD z.getLsbD
    (csa3to2 x y z false).1.getLsbD (csa3to2 x y z false).2.getLsbD
    (fun i => (csa3to2_bit x y z i).1)

/-- Aligned rows in the same width as the datapath. -/
@[expose] def rtlCsa32 (a b c : BitVec w) : BitVec w × BitVec w :=
  let p := csa3to2 a b c false
  (p.1, p.2 <<< 1)

theorem rtlCsa32_sound (a b c : BitVec w) :
    (rtlCsa32 a b c).1 + (rtlCsa32 a b c).2 = a + b + c := by
  apply BitVec.eq_of_toNat_eq
  simp only [rtlCsa32, BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
    Nat.pow_one, Nat.add_mod_mod, Nat.mod_add_mod, Nat.mul_comm _ 2, csa3to2_exact]

@[expose] def rtlCsa42 (a b c d : BitVec w) : BitVec w × BitVec w :=
  let p := rtlCsa32 a b c
  rtlCsa32 p.1 p.2 d

theorem rtlCsa42_sound (a b c d : BitVec w) :
    (rtlCsa42 a b c d).1 + (rtlCsa42 a b c d).2 = a + b + c + d := by
  simp only [rtlCsa42, rtlCsa32_sound]

@[expose] def rtlCsa52 (a b c d e : BitVec w) : BitVec w × BitVec w :=
  let p := rtlCsa32 a b c
  let q := rtlCsa32 p.1 d e
  rtlCsa32 q.1 q.2 p.2

theorem rtlCsa52_sound (a b c d e : BitVec w) :
    (rtlCsa52 a b c d e).1 + (rtlCsa52 a b c d e).2 = a + b + c + d + e := by
  simp only [rtlCsa52, rtlCsa32_sound]
  rw [← rtlCsa32_sound a b c]
  ac_rfl

/-- Independent groups of five, with up to four wires bypassing the level. -/
@[expose] def csaLevel : List (BitVec w) → List (BitVec w)
  | a :: b :: c :: d :: e :: xs =>
    let p := rtlCsa52 a b c d e
    p.1 :: p.2 :: csaLevel xs
  | [] => []
  | [a] => [a]
  | [a,b] => [a,b]
  | [a,b,c] => [a,b,c]
  | [a,b,c,d] => [a,b,c,d]
termination_by structural xs => xs

private theorem csaLevel_length : ∀ xs : List (BitVec w), (csaLevel xs).length ≤ xs.length
  | a :: b :: c :: d :: e :: xs => by
    rw [csaLevel]
    exact Nat.le_trans (Nat.succ_le_succ (Nat.succ_le_succ (csaLevel_length xs))) (Nat.le_add_right _ 3)
  | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] => Nat.le_refl _
termination_by structural xs => xs

private theorem csaLevel_sum : ∀ xs : List (BitVec w), (csaLevel xs).sum = xs.sum
  | a :: b :: c :: d :: e :: xs => by
    simp only [csaLevel, List.sum_cons, csaLevel_sum xs]
    rw [← BitVec.add_assoc, rtlCsa52_sound]
    simp only [BitVec.add_assoc]
  | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] => rfl
termination_by structural xs => xs

private theorem csaLevel_decreases (a b c d e : BitVec w) (xs : List (BitVec w)) :
    (csaLevel (a :: b :: c :: d :: e :: xs)).length < (a :: b :: c :: d :: e :: xs).length := by
  have h := Nat.succ_le_succ (Nat.succ_le_succ (csaLevel_length xs))
  exact Nat.lt_of_le_of_lt h (Nat.lt_add_of_pos_right (by decide : 0 < 3))

/-- The tree terminates at two rows. No input cardinality or power-of-two restriction. -/
@[expose] def rtlCsaReduce : List (BitVec w) → BitVec w × BitVec w
  | [] => (0#w, 0#w)
  | [a] => (a, 0#w)
  | [a,b] => (a, b)
  | [a,b,c] => rtlCsa32 a b c
  | [a,b,c,d] => rtlCsa42 a b c d
  | a :: b :: c :: d :: e :: xs =>
    rtlCsaReduce (csaLevel (a :: b :: c :: d :: e :: xs))
termination_by xs => xs.length
decreasing_by exact csaLevel_decreases _ _ _ _ _ _

theorem rtlCsaReduce_sound : ∀ xs : List (BitVec w),
    (rtlCsaReduce xs).1 + (rtlCsaReduce xs).2 = xs.sum
  | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] => by
    simp [rtlCsaReduce, rtlCsa32_sound, rtlCsa42_sound, BitVec.add_assoc]
  | a :: b :: c :: d :: e :: xs => by
    rw [rtlCsaReduce, rtlCsaReduce_sound (csaLevel (a :: b :: c :: d :: e :: xs)), csaLevel_sum]
termination_by xs => xs.length
decreasing_by exact csaLevel_decreases _ _ _ _ _ _

/-! ## Parallel-prefix carry networks -/

inductive PrefixNetwork
  | koggeStone
  | hanCarlson
  deriving DecidableEq, Repr

/-- Han–Carlson computes pair endpoints in the tree and fills even positions in the last stage. -/
@[expose] def PrefixNetwork.keeps : PrefixNetwork → Nat → Bool
  | .koggeStone, _ => true
  | .hanCarlson, i => decide (i % 2 = 1)

@[expose] def PrefixNetwork.mask (arch : PrefixNetwork) (w : Nat) : BitVec w :=
  .ofNat w (natOfBits w arch.keeps)

private theorem mask_bit (arch : PrefixNetwork) {i : Nat} (hi : i < w) :
    (arch.mask w).getLsbD i = arch.keeps i := by
  simp only [PrefixNetwork.mask, BitVec.getLsbD_ofNat, testBit_natOfBits,
    decide_eq_true hi, Bool.true_and]

/-- At layer k the packed generate/propagate rows describe blocks of up to 2^k bits.
The first Han–Carlson layer joins even and odd bits, all later strides are even. -/
@[expose] def prefixBlocks (arch : PrefixNetwork) (x y : BitVec w) :
    Nat → BitVec w × BitVec w
  | 0 => (boundedAnd x y, bvXor x y)
  | k + 1 =>
    let prev := prefixBlocks arch x y k
    let d : Nat := 2 ^ k
    let m := arch.mask w
    (boundedAnd m (gateOr prev.1 (boundedAnd prev.2 (prev.1 <<< d))),
     boundedAnd (boundedAnd m prev.2) (prev.2 <<< d))

private theorem generate_bit (x y : BitVec w) (i : Nat) :
    ((x.getLsbD i && y.getLsbD i) ||
       ((x.getLsbD i ^^ y.getLsbD i) && BitVec.carry i x y false)) =
      BitVec.carry (i+1) x y false := by
  rw [BitVec.carry_succ]
  cases x.getLsbD i <;> cases y.getLsbD i <;> cases BitVec.carry i x y false <;> rfl

private theorem lower_active (arch : PrefixNetwork) (k i : Nat) (h : arch.keeps i = true)
    (hd : ¬ i < 2 ^ k) : k = 0 ∨ arch.keeps (i - 2 ^ k) = true := by
  cases arch with
  | koggeStone => exact .inr rfl
  | hanCarlson =>
    cases k with
    | zero => exact .inl rfl
    | succ k =>
      right
      simp only [PrefixNetwork.keeps, decide_eq_true_eq, Nat.pow_succ] at h hd ⊢
      rw [← Nat.sub_add_cancel (Nat.le_of_not_lt hd), Nat.add_mul_mod_self_right] at h
      exact decide_eq_true h

private theorem combine_carry (g p g' p' c : Bool) :
    ((g || (p && g')) || ((p && p') && c)) = (g || (p && (g' || (p' && c)))) := by
  cases p <;> simp [Bool.or_assoc]

private theorem prefixBlocks_spec (arch : PrefixNetwork) (x y : BitVec w) (k i : Nat)
    (hi : i < w) (ha : k = 0 ∨ arch.keeps i = true) :
    ((prefixBlocks arch x y k).1.getLsbD i ||
      ((prefixBlocks arch x y k).2.getLsbD i && BitVec.carry (i+1 - 2^k) x y false)) =
      BitVec.carry (i+1) x y false := by
  induction k generalizing i with
  | zero =>
    simpa only [prefixBlocks, boundedAnd_eq_native, bvXor_eq_native, BitVec.getLsbD_xor, BitVec.getLsbD_and,
      Nat.pow_zero, Nat.add_sub_cancel] using generate_bit x y i
  | succ k ih =>
    have h := ha.resolve_left (Nat.succ_ne_zero k)
    have upper := ih i hi (.inr h)
    rw [prefixBlocks]
    simp only [boundedAnd_eq_native, gateOr_eq, BitVec.getLsbD_and, BitVec.getLsbD_or, mask_bit arch hi, h,
      Bool.true_and, BitVec.getLsbD_shiftLeft, decide_eq_true hi]
    by_cases hd : i < 2 ^ k
    · rw [show i+1 - 2^k = 0 by omega, BitVec.carry_zero] at upper
      simpa only [decide_eq_true hd, Bool.not_true, Bool.false_and, Bool.and_false,
        Bool.or_false] using upper
    · have lower := ih (i - 2^k) (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hi) (lower_active arch k i h hd)
      rw [decide_eq_false hd, Bool.not_false, Bool.true_and, Bool.true_and, combine_carry]
      rw [show i+1 - 2^(k+1) = i - 2^k + 1 - 2^k by rw [Nat.pow_succ]; omega,
        lower, show i - 2^k + 1 = i + 1 - 2^k by omega]
      exact upper

private theorem tree_generate (arch : PrefixNetwork) (x y : BitVec w) (i : Nat)
    (hi : i < w) (ha : arch.keeps i = true) :
    (prefixBlocks arch x y (w.log2+1)).1.getLsbD i = BitVec.carry (i+1) x y false := by
  have h := prefixBlocks_spec arch x y (w.log2+1) i hi (.inr ha)
  have hw : w < 2 ^ (w.log2+1) := Nat.lt_log2_self
  simpa only [show i+1 - 2^(w.log2+1) = 0 by omega, BitVec.carry_zero,
    Bool.and_false, Bool.or_false] using h

/-- Assemble the per-bit outgoing carries. Kogge–Stone keeps every generator.
For Han–Carlson an even position only needs the adjacent odd generator. -/
@[expose] def prefixCarries (arch : PrefixNetwork) (x y : BitVec w) : BitVec w :=
  let g := (prefixBlocks arch x y (w.log2+1)).1
  let m := arch.mask w
  let fill := gateOr (boundedAnd x y) (boundedAnd (bvXor x y) (g <<< 1))
  gateOr (boundedAnd m g) (boundedAnd (bvXor (BitVec.allOnes w) m) fill)

theorem prefixCarries_bit (arch : PrefixNetwork) (x y : BitVec w) (i : Nat) (hi : i < w) :
    (prefixCarries arch x y).getLsbD i = BitVec.carry (i+1) x y false := by
  have hnot (m : BitVec w) : bvXor (BitVec.allOnes w) m = ~~~m := bvXor_eq_native _ _
  simp only [prefixCarries, hnot, gateOr_eq, bvXor_eq_native, boundedAnd_eq_native, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_xor, mask_bit arch hi, decide_eq_true hi, Bool.true_and]
  cases ha : arch.keeps i with
  | true => simp only [Bool.true_and, Bool.not_true, Bool.false_and, Bool.or_false,
      tree_generate arch x y i hi ha]
  | false =>
    simp only [Bool.false_and, Bool.false_or, Bool.not_false, Bool.true_and]
    have hp : ((prefixBlocks arch x y (w.log2+1)).1 <<< 1).getLsbD i =
        BitVec.carry i x y false := by
      cases i with
      | zero => simp
      | succ i =>
        have hkeep : arch.keeps i = true := by
          cases arch <;> simp [PrefixNetwork.keeps] at ha ⊢
          omega
        simp only [BitVec.getLsbD_shiftLeft, decide_eq_true hi, Bool.true_and,
          Nat.succ_sub_one, Nat.succ_lt_succ_iff, Nat.not_lt_zero, decide_false, Bool.not_false,
          tree_generate arch x y i (by omega) hkeep]
    rw [hp, generate_bit]

@[expose] def parallelPrefixAdder (arch : PrefixNetwork) (x y : BitVec w) : BitVec w :=
  bvXor x (bvXor y (prefixCarries arch x y <<< 1))

theorem parallelPrefixAdder_eq_bvAdd (arch : PrefixNetwork) (x y : BitVec w) :
    parallelPrefixAdder arch x y = x + y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [parallelPrefixAdder, bvXor_eq_native, bvXor_eq_native, BitVec.getLsbD_add hi, BitVec.getLsbD_xor, BitVec.getLsbD_xor]
  cases i with
  | zero => simp
  | succ i =>
    simp only [BitVec.getLsbD_shiftLeft, decide_eq_true hi, Bool.true_and,
      Nat.succ_sub_one, Nat.succ_lt_succ_iff, Nat.not_lt_zero, decide_false, Bool.not_false,
      prefixCarries_bit arch x y i (by omega)]

/-- The complete carry-save tree with either final carry-propagate network. -/
@[expose] def rtlSum (arch : PrefixNetwork) (rows : List (BitVec w)) : BitVec w :=
  let p := rtlCsaReduce rows
  parallelPrefixAdder arch p.1 p.2

theorem rtlSum_eq_sum (arch : PrefixNetwork) (rows : List (BitVec w)) :
    rtlSum arch rows = rows.sum := by
  rw [rtlSum, parallelPrefixAdder_eq_bvAdd, rtlCsaReduce_sound]

/-- Sum `f 0 + f 1 + ... + f (n - 1)` over naturals. -/
@[expose] def sumRangeNat : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumRangeNat n f + f n

/-- Align all partial products of a rectangular array before a single reduction.
There is only one carry-propagate step, even for a multi-row multiplier. -/
@[expose] def rtlSumGrid (arch : PrefixNetwork) (w n m : Nat) (f : Nat → Nat → Nat) : BitVec w :=
  rtlSum arch ((List.range n).flatMap fun i =>
    (List.range m).map fun j => BitVec.ofNat w (f i j))

private theorem row_sum (n : Nat) (f : Nat → Nat) :
    ((List.range n).map fun j => BitVec.ofNat w (f j)).sum = BitVec.ofNat w (sumRangeNat n f) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, sumRangeNat, BitVec.ofNat_add]
    simp

theorem rtlSumGrid_sound (arch : PrefixNetwork) (w n m : Nat) (f : Nat → Nat → Nat) :
    rtlSumGrid arch w n m f =
      BitVec.ofNat w (sumRangeNat n fun i => sumRangeNat m (f i)) := by
  rw [rtlSumGrid, rtlSum_eq_sum]
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.sum_append, ih, sumRangeNat, BitVec.ofNat_add,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, row_sum]

/-- Omitting the carry alignment or the even-position fill changes the result. -/
theorem unaligned_carry_rejected :
    let p := csa3to2 1#3 1#3 0#3 false
    parallelPrefixAdder .hanCarlson p.1 p.2 ≠ rtlSum .hanCarlson [1#3, 1#3, 0#3] := by
  simp only [parallelPrefixAdder_eq_bvAdd, rtlSum_eq_sum]
  decide

theorem missing_even_fill_rejected :
    let g := (prefixBlocks .hanCarlson 3#4 1#4 3).1
    (3#4 ^^^ 1#4 ^^^ (g <<< 1)) ≠ parallelPrefixAdder .hanCarlson 3#4 1#4 := by
  simp only [parallelPrefixAdder_eq_bvAdd]
  decide

end Aurora.Hardware
