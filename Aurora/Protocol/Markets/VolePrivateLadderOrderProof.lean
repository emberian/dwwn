module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Proof.VoleInTheHead
public import Aurora.Exec.InCircuitJoinSplit.Basic
public import Aurora.Exec.ByteCursor
public import Aurora.Exec.CircuitWholeViewZk
import all Aurora.Exec.PrivateWorkloads

/-!
# Zero-leak private-escrow orders on a 128-tick price ladder

Only the venue's price ladder `(base, step, size)` is baked into the circuit;
the public input array is empty (`numInputs = 0`). The order side, limit tick,
lot count, escrow amount, slack and all 128 demand wires remain private.

For a buy order (`isSell = false`) the required escrow is
`lots * (base + limitTick * step) = lots * base + (lots * limitTick) * step`.
For a sell order (`isSell = true`) the required escrow is `lots * size`.
Defining `buyTick = (1 - isSell) * limitTick` (`7` bits) and
`firstCoeff = if isSell then size else base` (`24` bits) unifies both branches:
`requiredEscrow = lots * firstCoeff + (lots * buyTick) * step`.

In characteristic 2, `sideLot = isSell * lots` (`31` gates) lets every bit-plane
of `lots * firstCoeff` be expressed as a pure affine vector (`0`, `lots`, `sideLot`,
or `lots + sideLot`). A `31 × 7`-bit binary shift-and-add multiplier computes
`lots * buyTick` (`217` partial-product gates + `186` ripple rows), sparse
shift-and-add accumulates the active bit-planes of `firstCoeff` and `step`, a
54-bit ripple adder sums both terms, and a 56-bit non-overflowing ripple adder
enforces `requiredEscrow + slack = escrowAmount < 2^56`.
-/

set_option autoImplicit false
@[expose] public section
namespace Aurora.Protocol.Markets.VolePrivateLadderOrderProof

open Aurora.Exec.FieldsSoA Aurora.Exec.PrivateWorkloads Aurora.Exec.InCircuitJoinSplit
open Aurora.Exec.Circuit384 (gf192InvExec gf192MulExec_inv_right)
open Aurora.Proof.ProvableCircuit Aurora.Proof.VoleInTheHead

/-! ## Public ladder bounds and private order specification -/

/-- Venue price ladder bounds baked into the circuit (`numInputs = 0`). -/
structure LadderBounds where
  base : Nat
  step : Nat
  size : Nat
  buyMax_lt : base + 127 * step < 2 ^ 24
  size_lt : size < 2 ^ 24
  deriving Repr

def demoLadder : LadderBounds := ⟨10, 2, 8, by decide, by decide⟩

theorem LadderBounds.base_lt (l : LadderBounds) : l.base < 2 ^ 24 := by
  have := l.buyMax_lt; omega

theorem LadderBounds.step_lt (l : LadderBounds) : l.step < 2 ^ 18 := by
  have := l.buyMax_lt; omega

theorem LadderBounds.price_lt (l : LadderBounds) (isSell : Bool) (limitTick : Nat)
    (ht : limitTick < 128) :
    (if isSell then l.size else l.base + limitTick * l.step) < 2 ^ 24 := by
  cases isSell
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hmul : limitTick * l.step ≤ 127 * l.step := Nat.mul_le_mul_right l.step (by omega)
    have := l.buyMax_lt; omega
  · simpa using l.size_lt

/-- Private order witness (all fields remain in private VOLE wires). -/
structure PrivateLadderOrder where
  isSell : Bool
  limitTick : Nat
  lots : Nat
  escrowAmount : Nat
  deriving DecidableEq, Repr

def requiredEscrow (ladder : LadderBounds) (o : PrivateLadderOrder) : Nat :=
  o.lots * (if o.isSell then ladder.size else ladder.base + o.limitTick * ladder.step)

def Valid (ladder : LadderBounds) (o : PrivateLadderOrder) : Prop :=
  o.limitTick < 128 ∧ 1 ≤ o.lots ∧ o.lots ≤ 2 ^ 30 ∧
  o.escrowAmount < 2 ^ 56 ∧ requiredEscrow ladder o ≤ o.escrowAmount

def active (sell : Bool) (limit t : Nat) : Bool :=
  if sell then decide (limit ≤ t) else decide (t ≤ limit)

def stepVector (o : PrivateLadderOrder) (t : Fin 128) : Nat :=
  if active o.isSell o.limitTick t.val then o.lots else 0

theorem requiredEscrow_lt (ladder : LadderBounds) (o : PrivateLadderOrder)
    (ht : o.limitTick < 128) (hl : o.lots ≤ 2 ^ 30) :
    requiredEscrow ladder o < 2 ^ 54 := by
  rcases o with ⟨isSell, limitTick, lots, escrowAmount⟩
  dsimp only at ht hl
  unfold requiredEscrow
  dsimp only
  have hp := ladder.price_lt isSell limitTick ht
  have h1 : lots * (if isSell then ladder.size else ladder.base + limitTick * ladder.step) ≤
      2 ^ 30 * (2 ^ 24 - 1) :=
    Nat.mul_le_mul hl (by omega)
  exact Nat.lt_of_le_of_lt h1 (by decide)

def word (n : Nat) : W := Aurora.Exec.laneWord (UInt64.ofNat n)

def read (w : Array W) (i : Nat) : W := w[i]?.getD gf192Zero
private theorem read_eq (w : Array W) (i : Nat) : read w i = w[i]?.getD gf192Zero := rfl

private theorem add0 (x : W) : gf192AddExec x gf192Zero = x := gf192RingModel.add_zero _
private theorem zeroAdd (x : W) : gf192AddExec gf192Zero x = x := gf192RingModel.zero_add _
private theorem addSelf (x : W) : gf192AddExec x x = gf192Zero := gf192_char2 _
private theorem mul0 (x : W) : gf192MulExec x gf192Zero = gf192Zero := gf192RingModel.mul_zero _
private theorem zeroMul (x : W) : gf192MulExec gf192Zero x = gf192Zero := gf192RingModel.zero_mul _
private theorem mul1 (x : W) : gf192MulExec x gf192One = x := gf192RingModel.mul_one _
private theorem oneMul (x : W) : gf192MulExec gf192One x = x := gf192RingModel.one_mul _
private theorem cancel (x y : W) : gf192AddExec (gf192AddExec x y) y = x :=
  (gf192RingModel.add_assoc x y y).trans (by rw [show gf192RingModel.add y y = _ from gf192_char2 y,
    gf192RingModel.add_zero])

private theorem distinct : gf192One ≠ gf192Zero :=
  fun h => (show (1 : UInt64) ≠ 0 by decide) (congrArg GF192Word.w0 h)

private theorem gf192BitNat_zero : gf192BitNat gf192Zero = 0 := by
  simp [gf192BitNat, distinct.symm]

private theorem gf192BitNat_one : gf192BitNat gf192One = 1 := by
  simp [gf192BitNat]

private theorem bit_read (x : W) (hx : IsGf192Bit x) : x = ofBit (decide (x = gf192One)) := by
  rcases hx with rfl | rfl <;> simp [ofBit, distinct.symm]

private theorem word_ne {n : Nat} (lo : 1 ≤ n) (hi : n < 2 ^ 64) : word n ≠ gf192Zero := by
  intro e
  have h : (UInt64.ofNat n).toNat = 0 := congrArg (fun x => x.w0.toNat) e
  rw [UInt64.toNat_ofNat_of_lt' hi] at h
  omega

private theorem segBits {w : Array W} {off n x : Nat} (h : Segment w off (natBitsArray n x)) :
    ∀ i < n, read w (off + i) = ofBit (natBit x i == 1) := by
  intro i hi
  rw [read_eq, h i (by simp [natBitsArray, hi])]
  simp [natBitsArray, hi]

private theorem natBit_div_two (n j : Nat) : natBit (n / 2) j = natBit n (j + 1) := by
  unfold natBit
  rw [Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]

private theorem natBit_mod_pow_of_lt (n k j : Nat) (hj : j < k) :
    natBit (n % 2 ^ k) j = natBit n j := by
  unfold natBit
  have hsplit : 2 ^ k = 2 ^ j * (2 * 2 ^ (k - j - 1)) := by
    rw [← Nat.pow_succ', ← Nat.pow_add, show j + (k - j - 1 + 1) = k by omega]
  have hdiv : n = 2 ^ k * (n / 2 ^ k) + n % 2 ^ k := (Nat.div_add_mod n (2 ^ k)).symm
  conv => rhs; rw [hdiv, Nat.add_comm]
  rw [hsplit, Nat.mul_assoc, Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)),
    Nat.mul_assoc, Nat.add_mul_mod_self_left]

private theorem natBit_eq_of_lt_two_pow_succ (n k : Nat) (h : n < 2 ^ (k + 1)) :
    (natBit n k == 1) = decide (n ≥ 2 ^ k) := by
  unfold natBit
  have hpow : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ _ _
  have hq : n / 2 ^ k < 2 := by
    rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))]; omega
  by_cases hge : n ≥ 2 ^ k
  · have hq1 : n / 2 ^ k = 1 := by
      have : 1 ≤ n / 2 ^ k := (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide))).mpr (by omega)
      omega
    simp [hge, hq1]
  · have hq0 : n / 2 ^ k = 0 := Nat.div_eq_of_lt (by omega)
    simp [hge, hq0]

private theorem bitsEvalNat_succ_lsb :
    ∀ (k : Nat) (f : Nat → Aff) (p w : Array W),
      bitsEvalNat (k + 1) f p w =
        gf192BitNat (evalAff (f 0) p w) + 2 * bitsEvalNat k (fun j => f (j + 1)) p w
  | 0, f, p, w => by simp [bitsEvalNat]
  | k + 1, f, p, w => by
    conv => lhs; unfold bitsEvalNat
    rw [bitsEvalNat_succ_lsb k f p w]
    conv => rhs; unfold bitsEvalNat
    rw [Nat.pow_succ, Nat.mul_add, ← Nat.mul_assoc 2 (2 ^ k) _, Nat.mul_comm 2 (2 ^ k), Nat.add_assoc]

private theorem bitsEvalNat_cons_shift (wPred : Nat) (f : Nat → Aff) (top : Aff) (p w : Array W) :
    gf192BitNat (evalAff (f 0) p w) +
      2 * bitsEvalNat (wPred + 1) (fun j => if j < wPred then f (j + 1) else top) p w =
    bitsEvalNat (wPred + 1) f p w + 2 ^ (wPred + 1) * gf192BitNat (evalAff top p w) := by
  have hhi : bitsEvalNat (wPred + 1) (fun j => if j < wPred then f (j + 1) else top) p w =
      bitsEvalNat wPred (fun j => f (j + 1)) p w + 2 ^ wPred * gf192BitNat (evalAff top p w) := by
    conv => lhs; unfold bitsEvalNat
    simp only [Nat.lt_irrefl, ↓reduceIte]
    congr 1
    exact bitsEvalNat_congr fun j hj => by simp [hj]
  rw [hhi, bitsEvalNat_succ_lsb wPred f p w, Nat.mul_add, ← Nat.mul_assoc 2 (2 ^ wPred) _,
    Nat.mul_comm 2 (2 ^ wPred), ← Nat.pow_succ, Nat.add_assoc]

private theorem bitsEvalNat_of_eval_natBit (k n : Nat) (f : Nat → Aff) (p w : Array W)
    (hf : ∀ j < k, evalAff (f j) p w = ofBit (natBit n j == 1)) :
    bitsEvalNat k f p w = n % 2 ^ k := by
  have hStep : ∀ m ≤ k,
      bitsEvalNat m f p w =
        (List.range m).foldl (fun acc j => acc + 2 ^ j * natBit n j) 0 := by
    intro m hm
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [bitsEvalNat, ih (Nat.le_of_succ_le hm), List.range_succ, List.foldl_append,
        List.foldl_cons, List.foldl_nil, hf m hm, gf192BitNat_ofBit]
      have hMod : natBit n m < 2 := Nat.mod_lt _ (by decide)
      rcases (show natBit n m = 0 ∨ natBit n m = 1 by omega) with h | h <;> simp [h]
  rw [hStep k (Nat.le_refl k), natBits_reconstruct k n]

private theorem bitsEvalNat_trunc_of_lt (m k : Nat) (hmk : m ≤ k) (f : Nat → Aff) (p w : Array W)
    (hlt : bitsEvalNat k f p w < 2 ^ m) :
    bitsEvalNat m f p w = bitsEvalNat k f p w := by
  induction k with
  | zero =>
    have hm : m = 0 := by omega
    subst hm; rfl
  | succ k ih =>
    rcases Nat.lt_or_eq_of_le hmk with hlt' | rfl
    · unfold bitsEvalNat at hlt
      conv => rhs; unfold bitsEvalNat
      have hpow : 2 ^ m ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
      have hb2 := gf192BitNat_lt_two (w := evalAff (f k) p w)
      rcases (show gf192BitNat (evalAff (f k) p w) = 0 ∨ gf192BitNat (evalAff (f k) p w) = 1 by omega)
        with h0 | h1
      · rw [h0, Nat.mul_zero, Nat.add_zero] at hlt ⊢
        exact ih (by omega) hlt
      · rw [h1, Nat.mul_one] at hlt
        omega
    · rfl

/-! ## Shift-and-add binary accumulator gadget -/

structure ShiftAddRes where
  rows : Rows
  lo : List Aff
  hi : Nat → Aff
  usedWires : Nat

/-- Combine low list bits (`0..lo.length-1`) and high bits (`lo.length..`). -/
def shiftAddOut (lo : List Aff) (hi : Nat → Aff) (j : Nat) : Aff :=
  match lo[j]? with
  | some a => a
  | none => hi (j - lo.length)

private theorem shiftAddOut_nil (hi : Nat → Aff) (j : Nat) :
    shiftAddOut [] hi j = hi j := by
  simp [shiftAddOut]

private theorem shiftAddOut_cons_zero (b : Aff) (rest : List Aff) (hi : Nat → Aff) :
    shiftAddOut (b :: rest) hi 0 = b := rfl

private theorem shiftAddOut_cons_succ (b : Aff) (rest : List Aff) (hi : Nat → Aff) (j : Nat) :
    shiftAddOut (b :: rest) hi (j + 1) = shiftAddOut rest hi j := by
  simp [shiftAddOut]

/-- Pure wire/row count for `shiftAddChain`, avoiding gate allocation during dimension checks. -/
def shiftAddUsed (w : Nat) : Bool → List Bool → Nat
  | _, [] => 0
  | hasInit, false :: rest => shiftAddUsed w hasInit rest
  | false, true :: rest => shiftAddUsed w true rest
  | true, true :: rest => w + shiftAddUsed w true rest

/-- Sparse shift-and-add chain over `(wPred + 1)`-bit Boolean vectors.
Skipped (`none`) bit-planes and the first active bit-plane emit zero rows and
allocate zero carry wires. Each subsequent active bit-plane uses one
`(wPred + 1)`-bit ripple adder. -/
def shiftAddChain (wPred : Nat) :
    Bool → (Nat → Aff) → Nat → List (Option (Nat → Aff)) → ShiftAddRes
  | _, hi, _, [] => ⟨[], [], hi, 0⟩
  | hasInit, hi, cOff, none :: rest =>
    let bit0 := hi 0
    let hi' := fun j => if j < wPred then hi (j + 1) else affZero
    let res := shiftAddChain wPred hasInit hi' cOff rest
    ⟨res.rows, bit0 :: res.lo, res.hi, res.usedWires⟩
  | false, _, cOff, some t :: rest =>
    let bit0 := t 0
    let hi' := fun j => if j < wPred then t (j + 1) else affZero
    let res := shiftAddChain wPred true hi' cOff rest
    ⟨res.rows, bit0 :: res.lo, res.hi, res.usedWires⟩
  | true, hi, cOff, some t :: rest =>
    let w := wPred + 1
    let sum := rippleSumAff hi t cOff
    let carry := rippleCarryAff cOff w
    let bit0 := sum 0
    let hi' := fun j => if j < wPred then sum (j + 1) else carry
    let res := shiftAddChain wPred true hi' (cOff + w) rest
    ⟨rippleRows w hi t cOff ++ res.rows, bit0 :: res.lo, res.hi, w + res.usedWires⟩

def shiftAddCarries (wPred : Nat) : Bool → Nat → List (Option Nat) → Array W
  | _, _, [] => #[]
  | hasInit, hiVal, none :: rest => shiftAddCarries wPred hasInit (hiVal / 2) rest
  | false, _, some tVal :: rest => shiftAddCarries wPred true (tVal / 2) rest
  | true, hiVal, some tVal :: rest =>
    rippleCarriesArray (wPred + 1) hiVal tVal ++
      shiftAddCarries wPred true ((hiVal + tVal) / 2) rest

def shiftAddSpec : List (Option Nat) → Nat
  | [] => 0
  | none :: rest => 2 * shiftAddSpec rest
  | some v :: rest => v + 2 * shiftAddSpec rest

private theorem shiftAddSpec_append (xs ys : List (Option Nat)) :
    shiftAddSpec (xs ++ ys) = shiftAddSpec xs + 2 ^ xs.length * shiftAddSpec ys := by
  induction xs with
  | nil => simp [shiftAddSpec]
  | cons x xs ih =>
    cases x <;>
      simp only [List.cons_append, List.length_cons, shiftAddSpec, ih, Nat.pow_succ, Nat.mul_add,
        ← Nat.mul_assoc, Nat.mul_comm 2 (2 ^ xs.length), Nat.add_assoc]

private theorem shiftAddSpec_range_mul (val k m : Nat) (f : Nat → Option Nat)
    (hf : ∀ s < m, (f s = none ∧ natBit k s = 0) ∨ f s = some (val * natBit k s)) :
    shiftAddSpec ((List.range m).map f) = val * (k % 2 ^ m) := by
  induction m with
  | zero => simp [shiftAddSpec, Nat.mod_one]
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.map_cons, List.map_nil, shiftAddSpec_append,
      List.length_map, List.length_range, ih (fun s hs => hf s (Nat.lt_succ_of_lt hs)),
      Nat.pow_succ, mod_pow_succ_step k m, Nat.mul_add]
    change val * (k % 2 ^ m) + 2 ^ m * shiftAddSpec [f m] =
      val * (k % 2 ^ m) + val * (2 ^ m * natBit k m)
    rcases hf m (Nat.lt_succ_self m) with ⟨hn, hz⟩ | hs
    · rw [hn, hz]; simp [shiftAddSpec]
    · rw [hs]; simp [shiftAddSpec, Nat.mul_left_comm]

private theorem shiftAddChain_usedWires_eq (wPred : Nat) (hasInit : Bool) (hi : Nat → Aff)
    (cOff : Nat) (terms : List (Option (Nat → Aff))) :
    (shiftAddChain wPred hasInit hi cOff terms).usedWires =
      shiftAddUsed (wPred + 1) hasInit (terms.map Option.isSome) := by
  induction terms generalizing hasInit hi cOff with
  | nil => rfl
  | cons x rest ih =>
    cases x with
    | none => simpa [shiftAddChain, shiftAddUsed] using ih hasInit _ cOff
    | some t =>
      cases hasInit with
      | false => simpa [shiftAddChain, shiftAddUsed] using ih true _ cOff
      | true =>
        simp only [shiftAddChain, shiftAddUsed, List.map_cons, Option.isSome_some]
        rw [ih true _ (cOff + (wPred + 1))]

private theorem shiftAddChain_rows_length (wPred : Nat) (hasInit : Bool) (hi : Nat → Aff)
    (cOff : Nat) (terms : List (Option (Nat → Aff))) :
    (shiftAddChain wPred hasInit hi cOff terms).rows.length =
      (shiftAddChain wPred hasInit hi cOff terms).usedWires := by
  induction terms generalizing hasInit hi cOff with
  | nil => rfl
  | cons x rest ih =>
    cases x with
    | none => simpa [shiftAddChain] using ih hasInit _ cOff
    | some t =>
      cases hasInit with
      | false => simpa [shiftAddChain] using ih true _ cOff
      | true =>
        simp only [shiftAddChain, List.length_append, rippleRows, List.length_map, List.length_range]
        rw [ih]

private theorem shiftAddUsed_le (w : Nat) (hasInit : Bool) (bs : List Bool) :
    shiftAddUsed w hasInit bs ≤ bs.length * w := by
  induction bs generalizing hasInit with
  | nil => simp [shiftAddUsed]
  | cons b rest ih =>
    cases b with
    | false =>
      have h := ih hasInit
      simp only [shiftAddUsed, List.length_cons, Nat.succ_mul]
      omega
    | true =>
      cases hasInit with
      | false =>
        have h := ih true
        simp only [shiftAddUsed, List.length_cons, Nat.succ_mul]
        omega
      | true =>
        have h := ih true
        simp only [shiftAddUsed, List.length_cons, Nat.succ_mul]
        omega

private theorem shiftAddCarries_size (wPred : Nat) (hasInit : Bool)
    (hiVal : Nat) (vals : List (Option Nat)) :
    (shiftAddCarries wPred hasInit hiVal vals).size =
      shiftAddUsed (wPred + 1) hasInit (vals.map Option.isSome) := by
  induction vals generalizing hasInit hiVal with
  | nil => rfl
  | cons v rest ih =>
    cases v with
    | none => exact ih hasInit (hiVal / 2)
    | some tVal =>
      cases hasInit with
      | false => exact ih true (tVal / 2)
      | true =>
        simp only [shiftAddCarries, shiftAddUsed, List.map_cons, Option.isSome_some,
          Array.size_append, rippleCarriesArray, Array.size_ofFn]
        rw [ih true ((hiVal + tVal) / 2)]

private theorem shiftAddChain_sound (wPred : Nat) (hasInit : Bool) (hi : Nat → Aff)
    (cOff : Nat) (terms : List (Option (Nat → Aff))) (p w : Array W)
    (hRows : Holds p w (shiftAddChain wPred hasInit hi cOff terms).rows)
    (hZero : hasInit = false → ∀ j < wPred + 1, evalAff (hi j) p w = gf192Zero)
    (hHi : ∀ j < wPred + 1, IsGf192Bit (evalAff (hi j) p w))
    (hTerms : ∀ t, some t ∈ terms → ∀ j < wPred + 1, IsGf192Bit (evalAff (t j) p w)) :
    let res := shiftAddChain wPred hasInit hi cOff terms
    let out := shiftAddOut res.lo res.hi
    (∀ j < terms.length + (wPred + 1), IsGf192Bit (evalAff (out j) p w)) ∧
    bitsEvalNat (terms.length + (wPred + 1)) out p w =
      bitsEvalNat (wPred + 1) hi p w +
        shiftAddSpec (terms.map (Option.map fun t => bitsEvalNat (wPred + 1) t p w)) := by
  induction terms generalizing hasInit hi cOff with
  | nil =>
    refine ⟨fun j hj => ?_, ?_⟩
    · simp only [shiftAddChain, shiftAddOut_nil]; exact hHi j (by simpa using hj)
    · simp only [List.length_nil, Nat.zero_add, shiftAddChain, List.map_nil, shiftAddSpec, Nat.add_zero]
      rfl
  | cons x rest ih =>
    have hRestTerms : ∀ t, some t ∈ rest → ∀ j < wPred + 1, IsGf192Bit (evalAff (t j) p w) :=
      fun t ht => hTerms t (List.mem_cons_of_mem x ht)
    cases x with
    | none =>
      let hi' := fun j => if j < wPred then hi (j + 1) else affZero
      have hHi' : ∀ j < wPred + 1, IsGf192Bit (evalAff (hi' j) p w) := by
        intro j hj
        dsimp only [hi']
        split
        · exact hHi (j + 1) (by omega)
        · exact Or.inl rfl
      have hZ' : hasInit = false → ∀ j < wPred + 1, evalAff (hi' j) p w = gf192Zero := by
        intro hf j hj
        dsimp only [hi']
        split
        · exact hZero hf (j + 1) (by omega)
        · rfl
      obtain ⟨hOutB, hOutV⟩ := ih hasInit hi' cOff hRows hZ' hHi' hRestTerms
      refine ⟨fun j hj => ?_, ?_⟩
      · cases j with
        | zero => simpa [shiftAddChain, shiftAddOut_cons_zero] using hHi 0 (by omega)
        | succ j' =>
          simpa [shiftAddChain, shiftAddOut_cons_succ] using hOutB j' (by simp at hj; omega)
      · have hlen : (none :: rest).length + (wPred + 1) = (rest.length + (wPred + 1)) + 1 := by
          simp; omega
        rw [hlen, bitsEvalNat_succ_lsb]
        simp only [shiftAddChain, shiftAddOut_cons_zero, shiftAddOut_cons_succ, List.map_cons,
          Option.map_none, shiftAddSpec]
        rw [hOutV]
        have hsh := bitsEvalNat_cons_shift wPred hi affZero p w
        simp only [evalAff_zero, gf192BitNat_zero, Nat.mul_zero, Nat.add_zero] at hsh
        dsimp only [hi'] at hsh ⊢
        omega
    | some t =>
      have hTBits : ∀ j < wPred + 1, IsGf192Bit (evalAff (t j) p w) :=
        hTerms t (List.mem_cons_self ..)
      cases hasInit with
      | false =>
        have hHiZero : bitsEvalNat (wPred + 1) hi p w = 0 := by
          have h0 : bitsEvalNat (wPred + 1) hi p w =
              bitsEvalNat (wPred + 1) (fun _ => affZero) p w :=
            bitsEvalNat_congr fun j hj => hZero rfl j hj
          have hz : ∀ m, bitsEvalNat m (fun _ => affZero) p w = 0 := by
            intro m; induction m with
            | zero => rfl
            | succ m ihm => simp [bitsEvalNat, ihm, gf192BitNat_zero]
          exact h0.trans (hz (wPred + 1))
        let hi' := fun j => if j < wPred then t (j + 1) else affZero
        have hHi' : ∀ j < wPred + 1, IsGf192Bit (evalAff (hi' j) p w) := by
          intro j hj
          dsimp only [hi']
          split
          · exact hTBits (j + 1) (by omega)
          · exact Or.inl rfl
        obtain ⟨hOutB, hOutV⟩ := ih true hi' cOff hRows (by intro h; cases h) hHi' hRestTerms
        refine ⟨fun j hj => ?_, ?_⟩
        · cases j with
          | zero => simpa [shiftAddChain, shiftAddOut_cons_zero] using hTBits 0 (by omega)
          | succ j' =>
            simpa [shiftAddChain, shiftAddOut_cons_succ] using hOutB j' (by simp at hj; omega)
        · have hlen : (some t :: rest).length + (wPred + 1) = (rest.length + (wPred + 1)) + 1 := by
            simp; omega
          rw [hlen, bitsEvalNat_succ_lsb]
          simp only [shiftAddChain, shiftAddOut_cons_zero, shiftAddOut_cons_succ, List.map_cons,
            Option.map_some, shiftAddSpec]
          rw [hOutV, hHiZero, Nat.zero_add]
          have hsh := bitsEvalNat_cons_shift wPred t affZero p w
          simp only [evalAff_zero, gf192BitNat_zero, Nat.mul_zero, Nat.add_zero] at hsh
          dsimp only [hi'] at hsh ⊢
          omega
      | true =>
        simp only [shiftAddChain, holds_append] at hRows
        obtain ⟨hRip, hRestRows⟩ := hRows
        obtain ⟨hCarB, hSumB, hRipEq⟩ := rippleRows_sound (wPred + 1) hi t cOff p w hRip hHi hTBits
        let sum := rippleSumAff hi t cOff
        let carry := rippleCarryAff cOff (wPred + 1)
        let hi' := fun j => if j < wPred then sum (j + 1) else carry
        have hHi' : ∀ j < wPred + 1, IsGf192Bit (evalAff (hi' j) p w) := by
          intro j hj
          dsimp only [hi']
          split
          · exact hSumB (j + 1) (by omega)
          · exact hCarB (wPred + 1) (Nat.le_refl _)
        obtain ⟨hOutB, hOutV⟩ :=
          ih true hi' (cOff + (wPred + 1)) hRestRows (by intro h; cases h) hHi' hRestTerms
        refine ⟨fun j hj => ?_, ?_⟩
        · cases j with
          | zero => simpa [shiftAddChain, shiftAddOut_cons_zero] using hSumB 0 (by omega)
          | succ j' =>
            simpa [shiftAddChain, shiftAddOut_cons_succ] using hOutB j' (by simp at hj; omega)
        · have hlen : (some t :: rest).length + (wPred + 1) = (rest.length + (wPred + 1)) + 1 := by
            simp; omega
          rw [hlen, bitsEvalNat_succ_lsb]
          simp only [shiftAddChain, shiftAddOut_cons_zero, shiftAddOut_cons_succ, List.map_cons,
            Option.map_some, shiftAddSpec]
          rw [hOutV]
          have hsh := bitsEvalNat_cons_shift wPred sum carry p w
          dsimp only [hi', sum, carry] at hsh ⊢
          omega

private inductive OptionPair (P : (Nat → Aff) → Nat → Prop) :
    List (Option (Nat → Aff)) → List (Option Nat) → Prop where
  | nil : OptionPair P [] []
  | none {ts vs} : OptionPair P ts vs → OptionPair P (none :: ts) (none :: vs)
  | some {t v ts vs} : P t v → OptionPair P ts vs → OptionPair P (some t :: ts) (some v :: vs)

private theorem OptionPair.append {P : (Nat → Aff) → Nat → Prop}
    {ts₁ ts₂ : List (Option (Nat → Aff))} {vs₁ vs₂ : List (Option Nat)}
    (h₁ : OptionPair P ts₁ vs₁) (h₂ : OptionPair P ts₂ vs₂) :
    OptionPair P (ts₁ ++ ts₂) (vs₁ ++ vs₂) := by
  induction h₁ with
  | nil => exact h₂
  | none _ ih => exact .none ih
  | some hp _ ih => exact .some hp ih

private theorem optionPair_range {P : (Nat → Aff) → Nat → Prop} (n : Nat)
    (f : Nat → Option (Nat → Aff)) (g : Nat → Option Nat)
    (h : ∀ s < n, (f s = none ∧ g s = none) ∨ ∃ t v, f s = some t ∧ g s = some v ∧ P t v) :
    OptionPair P ((List.range n).map f) ((List.range n).map g) := by
  induction n with
  | zero => exact .nil
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.map_append, List.map_cons, List.map_nil,
      List.map_cons, List.map_nil]
    apply OptionPair.append (ih fun s hs => h s (Nat.lt_succ_of_lt hs))
    rcases h n (Nat.lt_succ_self n) with ⟨hf, hg⟩ | ⟨t, v, hf, hg, hp⟩
    · rw [hf, hg]; exact .none .nil
    · rw [hf, hg]; exact .some hp .nil

private theorem OptionPair.mem_some {P : (Nat → Aff) → Nat → Prop}
    {ts : List (Option (Nat → Aff))} {vs : List (Option Nat)}
    (h : OptionPair P ts vs) {t : Nat → Aff} (ht : Option.some t ∈ ts) :
    ∃ v, P t v := by
  induction h with
  | nil => cases ht
  | none _ ih =>
    rcases List.mem_cons.mp ht with heq | hmem
    · cases heq
    · exact ih hmem
  | some hp _ ih =>
    rcases List.mem_cons.mp ht with heq | hmem
    · cases heq; exact ⟨_, hp⟩
    · exact ih hmem

private theorem OptionPair.map_eq {P : (Nat → Aff) → Nat → Prop}
    {ts : List (Option (Nat → Aff))} {vs : List (Option Nat)}
    (h : OptionPair P ts vs) (f : (Nat → Aff) → Nat)
    (hf : ∀ t v, P t v → f t = v) :
    ts.map (Option.map f) = vs := by
  induction h with
  | nil => rfl
  | none _ ih => simp only [List.map_cons, Option.map_none, ih]
  | some hp _ ih => simp only [List.map_cons, Option.map_some, hf _ _ hp, ih]

private theorem shiftAddChain_complete (wPred : Nat) (hasInit : Bool) (hi : Nat → Aff)
    (cOff hiVal : Nat) (terms : List (Option (Nat → Aff))) (vals : List (Option Nat))
    (p w : Array W)
    (hHiLt : hiVal < 2 ^ (wPred + 1))
    (hZero : hasInit = false → hiVal = 0)
    (hHi : ∀ j < wPred + 1, evalAff (hi j) p w = ofBit (natBit hiVal j == 1))
    (hSeg : Segment w cOff (shiftAddCarries wPred hasInit hiVal vals))
    (hPair : OptionPair
      (fun t v => v < 2 ^ (wPred + 1) ∧ ∀ j < wPred + 1, evalAff (t j) p w = ofBit (natBit v j == 1))
      terms vals) :
    let res := shiftAddChain wPred hasInit hi cOff terms
    let out := shiftAddOut res.lo res.hi
    Holds p w res.rows ∧
    bitsEvalNat (terms.length + (wPred + 1)) out p w = hiVal + shiftAddSpec vals ∧
    ∀ j < terms.length + (wPred + 1),
      evalAff (out j) p w = ofBit (natBit (hiVal + shiftAddSpec vals) j == 1) := by
  have hRows : Holds p w (shiftAddChain wPred hasInit hi cOff terms).rows := by
    induction hPair generalizing hasInit hi cOff hiVal with
    | nil =>
      intro _ hg; cases hg
    | none _ ih =>
      let hi' := fun j => if j < wPred then hi (j + 1) else affZero
      have hHi' : ∀ j < wPred + 1, evalAff (hi' j) p w = ofBit (natBit (hiVal / 2) j == 1) := by
        intro j hj
        dsimp only [hi']
        split
        · rw [hHi (j + 1) (by omega), natBit_div_two]
        · have hjw : j = wPred := by omega
          rw [hjw]
          have hq : hiVal / 2 < 2 ^ wPred := by
            rw [Nat.div_lt_iff_lt_mul (by decide), ← Nat.pow_succ]; exact hHiLt
          have hbit : natBit (hiVal / 2) wPred = 0 := by
            unfold natBit; rw [Nat.div_eq_of_lt hq]
          rw [hbit]; rfl
      have hZ' : hasInit = false → hiVal / 2 = 0 := fun hf => by rw [hZero hf]
      exact ih hasInit hi' cOff (hiVal / 2) (by omega) hZ' hHi' hSeg
    | @some t tVal _ _ hhd _ ih =>
      obtain ⟨htLt, htEval⟩ := hhd
      cases hasInit with
      | false =>
        let hi' := fun j => if j < wPred then t (j + 1) else affZero
        have hHi' : ∀ j < wPred + 1, evalAff (hi' j) p w = ofBit (natBit (tVal / 2) j == 1) := by
          intro j hj
          dsimp only [hi']
          split
          · rw [htEval (j + 1) (by omega), natBit_div_two]
          · have hjw : j = wPred := by omega
            rw [hjw]
            have hq : tVal / 2 < 2 ^ wPred := by
              rw [Nat.div_lt_iff_lt_mul (by decide), ← Nat.pow_succ]; exact htLt
            have hbit : natBit (tVal / 2) wPred = 0 := by
              unfold natBit; rw [Nat.div_eq_of_lt hq]
            rw [hbit]; rfl
        exact ih true hi' cOff (tVal / 2) (by omega) (by intro h; cases h) hHi' hSeg
      | true =>
        simp only [shiftAddCarries, segment_append, rippleCarriesArray, Array.size_ofFn] at hSeg
        obtain ⟨hCarSeg, hRestSeg⟩ := hSeg
        have hCarEval : ∀ j < wPred + 1, w[cOff + j]?.getD gf192Zero =
            ofBit (decide (hiVal % 2 ^ (j + 1) + tVal % 2 ^ (j + 1) ≥ 2 ^ (j + 1))) := by
          intro j hj
          rw [hCarSeg j (by simp [hj])]
          simp [hj]
        have hRipRows : Holds p w (rippleRows (wPred + 1) hi t cOff) :=
          rippleStepRow_complete_of_vals (wPred + 1) hi t cOff p w hiVal tVal hHi htEval hCarEval
        have hHiB : ∀ j < wPred + 1, IsGf192Bit (evalAff (hi j) p w) := fun j hj => by
          rw [hHi j hj]; exact isGf192Bit_ofBit _
        have hTB : ∀ j < wPred + 1, IsGf192Bit (evalAff (t j) p w) := fun j hj => by
          rw [htEval j hj]; exact isGf192Bit_ofBit _
        obtain ⟨_, hSumB, hRipEq⟩ := rippleRows_sound (wPred + 1) hi t cOff p w hRipRows hHiB hTB
        have hHiV : bitsEvalNat (wPred + 1) hi p w = hiVal :=
          (bitsEvalNat_of_eval_natBit (wPred + 1) hiVal hi p w hHi).trans (Nat.mod_eq_of_lt hHiLt)
        have hTV : bitsEvalNat (wPred + 1) t p w = tVal :=
          (bitsEvalNat_of_eval_natBit (wPred + 1) tVal t p w htEval).trans (Nat.mod_eq_of_lt htLt)
        rw [hHiV, hTV] at hRipEq
        have hSumLt := bitsEvalNat_lt (wPred + 1) (rippleSumAff hi t cOff) p w
        have hSumMod : bitsEvalNat (wPred + 1) (rippleSumAff hi t cOff) p w =
            (hiVal + tVal) % 2 ^ (wPred + 1) := by
          conv => rhs; rw [hRipEq]
          rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hSumLt]
        have hSumEval := bit_eq_ofBit_of_bitsEvalNat (wPred + 1) (rippleSumAff hi t cOff) p w
          ((hiVal + tVal) % 2 ^ (wPred + 1)) hSumB hSumMod
        let sum := rippleSumAff hi t cOff
        let carry := rippleCarryAff cOff (wPred + 1)
        let hi' := fun j => if j < wPred then sum (j + 1) else carry
        have hHi' : ∀ j < wPred + 1,
            evalAff (hi' j) p w = ofBit (natBit ((hiVal + tVal) / 2) j == 1) := by
          intro j hj
          dsimp only [hi']
          split
          · rw [hSumEval (j + 1) (by omega),
              natBit_mod_pow_of_lt (hiVal + tVal) (wPred + 1) (j + 1) (by omega),
              natBit_div_two]
          · have hjw : j = wPred := by omega
            rw [hjw]
            dsimp only [carry, rippleCarryAff]
            rw [evalAff_wire, hCarEval wPred (Nat.lt_succ_self wPred),
              Nat.mod_eq_of_lt hHiLt, Nat.mod_eq_of_lt htLt, natBit_div_two]
            have hSumBound : hiVal + tVal < 2 ^ (wPred + 2) := by
              rw [Nat.pow_succ]; omega
            rw [natBit_eq_of_lt_two_pow_succ (hiVal + tVal) (wPred + 1) hSumBound]
        have hRest := ih true hi' (cOff + (wPred + 1)) ((hiVal + tVal) / 2)
          (by rw [Nat.div_lt_iff_lt_mul (by decide)]; omega) (by intro h; cases h) hHi' hRestSeg
        exact (holds_append p w _ _).mpr ⟨hRipRows, hRest⟩
  have hHiZero : hasInit = false → ∀ j < wPred + 1, evalAff (hi j) p w = gf192Zero := by
    intro hf j hj
    rw [hHi j hj, hZero hf]
    simp [natBit, ofBit]
  have hHiB : ∀ j < wPred + 1, IsGf192Bit (evalAff (hi j) p w) := fun j hj => by
    rw [hHi j hj]; exact isGf192Bit_ofBit _
  have hTB : ∀ t, some t ∈ terms → ∀ j < wPred + 1, IsGf192Bit (evalAff (t j) p w) := by
    intro t ht j hj
    obtain ⟨v, _, hv⟩ := hPair.mem_some ht
    rw [hv j hj]
    exact isGf192Bit_ofBit _
  obtain ⟨hOutB, hOutV⟩ := shiftAddChain_sound wPred hasInit hi cOff terms p w hRows hHiZero hHiB hTB
  have hHiV : bitsEvalNat (wPred + 1) hi p w = hiVal :=
    (bitsEvalNat_of_eval_natBit (wPred + 1) hiVal hi p w hHi).trans (Nat.mod_eq_of_lt hHiLt)
  have hMapEq : terms.map (Option.map fun t => bitsEvalNat (wPred + 1) t p w) = vals :=
    hPair.map_eq _ fun t v hv =>
      (bitsEvalNat_of_eval_natBit (wPred + 1) v t p w hv.2).trans (Nat.mod_eq_of_lt hv.1)
  rw [hHiV, hMapEq] at hOutV
  exact ⟨hRows, hOutV, bit_eq_ofBit_of_bitsEvalNat _ _ p w _ hOutB hOutV⟩

/-! ## Private wire layout and circuit construction -/

def side := 0
def lot := 1
def packed := 32
def inverse := 33
def tickBit := 34
def flag := 41
def demand := 169
def escrowBit := 297
def slackBit := 353
def sideLot := 409
def buyTick := 440
def ltProd := 447
def ltCarry := 664
def arithBase := 850

def bank (off j : Nat) : Aff := affWire (off + j)
def lotBits : Nat → Aff := bank lot
def tickBits : Nat → Aff := bank tickBit
def escrowBits : Nat → Aff := bank escrowBit
def slackBits : Nat → Aff := bank slackBit
def sideLotBits : Nat → Aff := bank sideLot
def buyTickBits : Nat → Aff := bank buyTick

/-- Partial-product bit-plane `s` (`0 ≤ s < 7`) of `lots * buyTick`. -/
def ltPlaneAff (s j : Nat) : Aff := affWire (ltProd + s * 31 + j)

def ltTerms : List (Option (Nat → Aff)) :=
  (List.range 7).map fun s => some (ltPlaneAff s)

def ltRes : ShiftAddRes := shiftAddChain 30 false (fun _ => affZero) ltCarry ltTerms

def ltOut : Nat → Aff := shiftAddOut ltRes.lo ltRes.hi

theorem ltRes_usedWires : ltRes.usedWires = 186 := by
  rw [ltRes, shiftAddChain_usedWires_eq]
  decide

/-- Bit-plane `s` (`0 ≤ s < 24`) of `lots * (if isSell then size else base)` as a pure affine vector. -/
def firstPlaneOpt (ladder : LadderBounds) (s : Nat) : Option (Nat → Aff) :=
  match natBit ladder.base s == 1, natBit ladder.size s == 1 with
  | false, false => none
  | true, true => some lotBits
  | false, true => some sideLotBits
  | true, false => some fun j => affAdd (lotBits j) (sideLotBits j)

def firstMask (ladder : LadderBounds) : List Bool :=
  (List.range 24).map fun s => (natBit ladder.base s == 1) || (natBit ladder.size s == 1)

def firstTerms (ladder : LadderBounds) : List (Option (Nat → Aff)) :=
  (List.range 24).map (firstPlaneOpt ladder)

private theorem firstTerms_mask (ladder : LadderBounds) :
    (firstTerms ladder).map Option.isSome = firstMask ladder := by
  simp only [firstTerms, firstMask, List.map_map, Function.comp_def]
  apply List.map_congr_left
  intro s _
  unfold firstPlaneOpt
  cases natBit ladder.base s == 1 <;> cases natBit ladder.size s == 1 <;> rfl

def firstUsed (ladder : LadderBounds) : Nat :=
  shiftAddUsed 31 false (firstMask ladder)

def firstRes (ladder : LadderBounds) : ShiftAddRes :=
  shiftAddChain 30 false (fun _ => affZero) arithBase (firstTerms ladder)

theorem firstRes_usedWires (ladder : LadderBounds) :
    (firstRes ladder).usedWires = firstUsed ladder := by
  rw [firstRes, shiftAddChain_usedWires_eq, firstTerms_mask, firstUsed]

def firstOut (ladder : LadderBounds) : Nat → Aff :=
  shiftAddOut (firstRes ladder).lo (firstRes ladder).hi

def secondOff (ladder : LadderBounds) : Nat :=
  arithBase + firstUsed ladder

def secondMask (ladder : LadderBounds) : List Bool :=
  (List.range 18).map fun s => natBit ladder.step s == 1

def secondPlaneOpt (ladder : LadderBounds) (s : Nat) : Option (Nat → Aff) :=
  if natBit ladder.step s == 1 then some ltOut else none

def secondTerms (ladder : LadderBounds) : List (Option (Nat → Aff)) :=
  (List.range 18).map (secondPlaneOpt ladder)

private theorem secondTerms_mask (ladder : LadderBounds) :
    (secondTerms ladder).map Option.isSome = secondMask ladder := by
  simp only [secondTerms, secondMask, List.map_map, Function.comp_def]
  apply List.map_congr_left
  intro s _
  unfold secondPlaneOpt
  cases natBit ladder.step s == 1 <;> rfl

def secondUsed (ladder : LadderBounds) : Nat :=
  shiftAddUsed 38 false (secondMask ladder)

def secondRes (ladder : LadderBounds) : ShiftAddRes :=
  shiftAddChain 37 false (fun _ => affZero) (secondOff ladder) (secondTerms ladder)

theorem secondRes_usedWires (ladder : LadderBounds) :
    (secondRes ladder).usedWires = secondUsed ladder := by
  rw [secondRes, shiftAddChain_usedWires_eq, secondTerms_mask, secondUsed]

def secondOut (ladder : LadderBounds) : Nat → Aff :=
  shiftAddOut (secondRes ladder).lo (secondRes ladder).hi

def reqCarryOff (ladder : LadderBounds) : Nat :=
  secondOff ladder + secondUsed ladder

def reqOut (ladder : LadderBounds) (j : Nat) : Aff :=
  if j < 54 then rippleSumAff (firstOut ladder) (secondOut ladder) (reqCarryOff ladder) j
  else affZero

def escrowCarryOff (ladder : LadderBounds) : Nat :=
  reqCarryOff ladder + 54

def width (ladder : LadderBounds) : Nat :=
  escrowCarryOff ladder + 56

theorem width_lt (ladder : LadderBounds) : width ladder < 2500 := by
  have h1 : firstUsed ladder ≤ 24 * 31 := by
    unfold firstUsed
    simpa [firstMask] using shiftAddUsed_le 31 false (firstMask ladder)
  have h2 : secondUsed ladder ≤ 18 * 38 := by
    unfold secondUsed
    simpa [secondMask] using shiftAddUsed_le 38 false (secondMask ladder)
  unfold width escrowCarryOff reqCarryOff secondOff arithBase
  omega

/-- Xor with the side bit turns either direction into a decreasing prefix. -/
def norm (t : Nat) : Aff := affAdd (bank flag t) (affWire side)

def adjacent (t : Nat) : GateRow W :=
  ⟨norm (t + 1), affAdd affOne (norm t), affZero⟩

def transition (label : Nat → W) (n : Nat) : Aff :=
  (List.range n).foldl (fun acc i =>
    affAdd (affScale (gf192AddExec (label (i + 1)) (label i)) (norm i)) acc) (affConst (label 0))

private theorem transition_succ (label : Nat → W) (n : Nat) :
    transition label (n + 1) =
      affAdd (affScale (gf192AddExec (label (n + 1)) (label n)) (norm n))
        (transition label n) := by
  rw [transition, List.range_succ, List.foldl_append]; rfl

def buyLabel (n : Nat) : W := word (n - 1)

def tickRow : GateRow W :=
  let buy := transition buyLabel 128
  let sell := transition word 128
  ⟨affWire side, affAdd sell buy, affAdd (packLaneAff 7 tickBits) buy⟩

def stepRows : Rows :=
  [boolRow side,
   ⟨affAdd affOne (affWire side), affAdd affOne (bank flag 0), affZero⟩,
   ⟨affWire side, affAdd affOne (bank flag 127), affZero⟩,
   tickRow] ++
  boolRangeRows flag 128 ++
  (List.range 127).map adjacent ++
  (List.range 128).map fun t => prodRow (bank flag t) (affWire packed) (demand + t)

def sideLotRows : Rows :=
  (List.range 31).map fun j => prodRow (affWire side) (lotBits j) (sideLot + j)

def buyTickRows : Rows :=
  (List.range 7).map fun k => prodRow (affAdd affOne (affWire side)) (tickBits k) (buyTick + k)

def ltProdRows : Rows :=
  (List.range 7).flatMap fun s =>
    (List.range 31).map fun j => prodRow (buyTickBits s) (lotBits j) (ltProd + s * 31 + j)

private theorem ltProdRows_length : ltProdRows.length = 217 := by
  simp only [ltProdRows, List.length_flatMap, List.length_map, List.length_range]
  decide

def fundingRows (ladder : LadderBounds) : Rows :=
  boolRangeRows lot 31 ++
  boolRangeRows tickBit 7 ++
  boolRangeRows escrowBit 56 ++
  boolRangeRows slackBit 56 ++
  [eqRow (packLaneAff 31 lotBits) (affWire packed),
   ⟨affWire (lot + 30), packLaneAff 30 lotBits, affZero⟩,
   ⟨affWire packed, affWire inverse, affOne⟩] ++
  sideLotRows ++
  buyTickRows ++
  ltProdRows ++
  ltRes.rows ++
  (firstRes ladder).rows ++
  (secondRes ladder).rows ++
  rippleRows 54 (firstOut ladder) (secondOut ladder) (reqCarryOff ladder) ++
  rippleRows 56 (reqOut ladder) slackBits (escrowCarryOff ladder) ++
  [zeroRow (affWire (escrowCarryOff ladder + 55)),
   eqRow (packLaneAff 56 (rippleSumAff (reqOut ladder) slackBits (escrowCarryOff ladder)))
     (packLaneAff 56 escrowBits)]

/-- Zero-public-input (`numInputs = 0`) private-escrow ladder order circuit. -/
def privateLadderOrderCircuit (ladder : LadderBounds) : ProvableCircuit W :=
  ⟨fundingRows ladder ++ stepRows, 0⟩

theorem row_count_eq (ladder : LadderBounds) :
    (privateLadderOrderCircuit ladder).rows.length =
      1093 + firstUsed ladder + secondUsed ladder := by
  have h1 : (firstRes ladder).rows.length = firstUsed ladder := by
    rw [firstRes, shiftAddChain_rows_length, ← firstRes, firstRes_usedWires]
  have h2 : (secondRes ladder).rows.length = secondUsed ladder := by
    rw [secondRes, shiftAddChain_rows_length, ← secondRes, secondRes_usedWires]
  have hlt : ltRes.rows.length = 186 := by
    rw [ltRes, shiftAddChain_rows_length]; exact ltRes_usedWires
  simp only [privateLadderOrderCircuit, fundingRows, stepRows, boolRangeRows, sideLotRows,
    buyTickRows, rippleRows, List.length_append, List.length_cons, List.length_nil,
    List.length_map, List.length_range, ltProdRows_length, hlt, h1, h2]
  omega

theorem row_count_lt (ladder : LadderBounds) :
    (privateLadderOrderCircuit ladder).rows.length < 3500 := by
  have h1 : firstUsed ladder ≤ 24 * 31 := by
    unfold firstUsed
    simpa [firstMask] using shiftAddUsed_le 31 false (firstMask ladder)
  have h2 : secondUsed ladder ≤ 18 * 38 := by
    unfold secondUsed
    simpa [secondMask] using shiftAddUsed_le 38 false (secondMask ladder)
  rw [row_count_eq]
  omega

theorem demo_dims :
    width demoLadder = 991 ∧ (privateLadderOrderCircuit demoLadder).rows.length = 1124 := by
  rw [row_count_eq]
  constructor <;> decide

/-! ## Witness builder -/

def ltVals (lots buyTickVal : Nat) : List (Option Nat) :=
  (List.range 7).map fun s => some (lots * natBit buyTickVal s)

def firstVals (ladder : LadderBounds) (isSell : Bool) (lots : Nat) : List (Option Nat) :=
  let coeff := if isSell then ladder.size else ladder.base
  (List.range 24).map fun s =>
    match natBit ladder.base s == 1, natBit ladder.size s == 1 with
    | false, false => none
    | _, _ => some (lots * natBit coeff s)

def secondVals (ladder : LadderBounds) (ltVal : Nat) : List (Option Nat) :=
  (List.range 18).map fun s =>
    if natBit ladder.step s == 1 then some ltVal else none

def ltProdArray (lots buyTickVal : Nat) : Array W :=
  Array.ofFn fun idx : Fin 217 =>
    let s := idx.val / 31
    let j := idx.val % 31
    ofBit (natBit (lots * natBit buyTickVal s) j == 1)

def wires (ladder : LadderBounds) (o : PrivateLadderOrder) : Array W :=
  let buyT := if o.isSell then 0 else o.limitTick
  let ltVal := o.lots * buyT
  let firstCoeff := if o.isSell then ladder.size else ladder.base
  let firstVal := o.lots * firstCoeff
  let secondVal := ltVal * ladder.step
  let reqVal := firstVal + secondVal
  let slackVal := o.escrowAmount - reqVal
  let sideLotVal := if o.isSell then o.lots else 0
  #[ofBit o.isSell] ++
  natBitsArray 31 o.lots ++
  #[word o.lots, gf192InvExec (word o.lots)] ++
  natBitsArray 7 o.limitTick ++
  (Array.ofFn fun t : Fin 128 => ofBit (active o.isSell o.limitTick t.val)) ++
  (Array.ofFn fun t : Fin 128 => word (stepVector o t)) ++
  natBitsArray 56 o.escrowAmount ++
  natBitsArray 56 slackVal ++
  natBitsArray 31 sideLotVal ++
  natBitsArray 7 buyT ++
  ltProdArray o.lots buyT ++
  shiftAddCarries 30 false 0 (ltVals o.lots buyT) ++
  shiftAddCarries 30 false 0 (firstVals ladder o.isSell o.lots) ++
  shiftAddCarries 37 false 0 (secondVals ladder ltVal) ++
  rippleCarriesArray 54 firstVal secondVal ++
  rippleCarriesArray 56 reqVal slackVal

private theorem firstVals_mask (ladder : LadderBounds) (isSell : Bool) (lots : Nat) :
    (firstVals ladder isSell lots).map Option.isSome = firstMask ladder := by
  simp only [firstVals, firstMask, List.map_map, Function.comp_def]
  apply List.map_congr_left
  intro s _
  cases natBit ladder.base s == 1 <;> cases natBit ladder.size s == 1 <;> rfl

private theorem secondVals_mask (ladder : LadderBounds) (ltVal : Nat) :
    (secondVals ladder ltVal).map Option.isSome = secondMask ladder := by
  simp only [secondVals, secondMask, List.map_map, Function.comp_def]
  apply List.map_congr_left
  intro s _
  cases natBit ladder.step s == 1 <;> rfl

private theorem ltCarries_size (lots buyT : Nat) :
    (shiftAddCarries 30 false 0 (ltVals lots buyT)).size = 186 := by
  rw [shiftAddCarries_size]
  simp only [ltVals, List.map_map, Function.comp_def, Option.isSome_some]
  decide

private theorem firstCarries_size (ladder : LadderBounds) (isSell : Bool) (lots : Nat) :
    (shiftAddCarries 30 false 0 (firstVals ladder isSell lots)).size = firstUsed ladder := by
  rw [shiftAddCarries_size, firstVals_mask, firstUsed]

private theorem secondCarries_size (ladder : LadderBounds) (ltVal : Nat) :
    (shiftAddCarries 37 false 0 (secondVals ladder ltVal)).size = secondUsed ladder := by
  rw [shiftAddCarries_size, secondVals_mask, secondUsed]

private theorem natBitsArray_size (k n : Nat) : (natBitsArray k n).size = k := Array.size_ofFn
private theorem rippleCarriesArray_size (k u v : Nat) : (rippleCarriesArray k u v).size = k := Array.size_ofFn
private theorem ltProdArray_size (lots buyT : Nat) : (ltProdArray lots buyT).size = 217 := Array.size_ofFn

theorem wires_size (ladder : LadderBounds) (o : PrivateLadderOrder) :
    (wires ladder o).size = width ladder := by
  simp only [wires, Array.size_append, natBitsArray_size, rippleCarriesArray_size, ltProdArray_size,
    Array.size_ofFn, List.size_toArray, List.length_cons, List.length_nil,
    ltCarries_size, firstCarries_size, secondCarries_size,
    width, escrowCarryOff, reqCarryOff, secondOff, arithBase]

def policy : Aurora.Proof.FoldCore.DispatchPolicy :=
  { Example.policy with statementLog2Size := 12 }

/-! ## Step-curve soundness and completeness -/

private theorem norm_eval (p w : Array W) (s : Bool) (b : Nat → Bool)
    (hs : read w side = ofBit s) (hb : ∀ i < 128, read w (flag + i) = ofBit (b i))
    (i : Nat) (hi : i < 128) :
    evalAff (norm i) p w = ofBit (b i ^^ s) := by
  simp only [norm, bank, evalAff_add, evalAff_wire, ← read_eq, hs, hb i hi]
  cases b i <;> cases s <;> rfl

private theorem transition_eval (p w : Array W) (n k : Nat) (label : Nat → W)
    (h : ∀ i < n, evalAff (norm i) p w = ofBit (decide (i < k))) :
    evalAff (transition label n) p w = label (min k n) := by
  induction n with
  | zero => simp [transition]
  | succ n ih =>
    rw [transition_succ, evalAff_add, evalAff_scale, ih (fun i hi => h i (by omega)), h n (by omega)]
    by_cases lt : n < k
    · rw [Nat.min_eq_right (by omega : n ≤ k), Nat.min_eq_right (by omega : n + 1 ≤ k),
        decide_eq_true lt]
      exact (congrArg (fun x => gf192AddExec x _) (mul1 _)).trans (cancel _ _)
    · rw [Nat.min_eq_left (by omega : k ≤ n), Nat.min_eq_left (by omega : k ≤ n + 1),
        decide_eq_false lt]
      exact (congrArg (fun x => gf192AddExec x _) (mul0 _)).trans (zeroAdd _)

private theorem tick_iff (p w : Array W) (s : Bool) (k : Nat) (hk : k ≤ 128)
    (hs : read w side = ofBit s)
    (h : ∀ i < 128, evalAff (norm i) p w = ofBit (decide (i < k))) :
    rowHolds tickRow p w ↔ evalAff (packLaneAff 7 tickBits) p w = word (if s then k else k - 1) := by
  simp only [tickRow, rowHolds, evalAff_add, evalAff_wire, ← read_eq, hs,
    transition_eval p w 128 k _ h, Nat.min_eq_left hk]
  cases s <;> simp only [ofBit, Bool.false_eq_true, ↓reduceIte, oneMul, zeroMul, buyLabel]
  · constructor
    · intro e
      rw [← cancel (evalAff (packLaneAff 7 tickBits) p w) (word (k - 1)), ← e, zeroAdd]
    · intro e
      rw [e, addSelf]
  · constructor
    · intro e
      exact (cancel _ _).symm.trans ((congrArg (fun x => gf192AddExec x _) e.symm).trans (cancel _ _))
    · intro e
      rw [e]

private theorem forbidden (x y : Bool) :
    gf192MulExec (ofBit x) (gf192AddExec gf192One (ofBit y)) = gf192Zero ↔
      (x = true → y = true) := by
  cases x <;> cases y <;> simp [ofBit, distinct]

private theorem cut_exists (b : Nat → Bool) (n : Nat)
    (h : ∀ i, i + 1 < n → b (i + 1) = true → b i = true) :
    ∃ k ≤ n, ∀ i < n, b i = decide (i < k) := by
  induction n with
  | zero => exact ⟨0, by decide, fun i hi => by omega⟩
  | succ n ih =>
    obtain ⟨k, hk, pre⟩ := ih fun i hi => h i (by omega)
    cases e : b n with
    | false =>
      refine ⟨k, by omega, fun i hi => ?_⟩
      by_cases lt : i < n
      · exact pre i lt
      · rw [show i = n by omega, e, decide_eq_false (by omega)]
    | true =>
      have eq : k = n := by
        by_cases z : n = 0
        · omega
        have last := h (n - 1) (by omega) (by rw [show n - 1 + 1 = n by omega, e])
        rw [pre _ (by omega), decide_eq_true_eq] at last
        omega
      refine ⟨n + 1, Nat.le_refl _, fun i hi => ?_⟩
      rw [decide_eq_true hi]
      by_cases lt : i < n
      · rw [pre i lt, decide_eq_true (by omega)]
      · rwa [show i = n by omega]

private theorem adjacent_iff (p w : Array W) (i : Nat) (x y : Bool)
    (hx : evalAff (norm (i + 1)) p w = ofBit x) (hy : evalAff (norm i) p w = ofBit y) :
    rowHolds (adjacent i) p w ↔ (x = true → y = true) := by
  simp only [rowHolds, adjacent, evalAff_add, evalAff_one, evalAff_zero, hx, hy, forbidden]

private theorem step_iff (p w : Array W) :
    Holds p w stepRows ↔
    IsGf192Bit (read w side) ∧
    gf192MulExec (gf192AddExec gf192One (read w side))
      (gf192AddExec gf192One (read w (flag + 0))) = gf192Zero ∧
    gf192MulExec (read w side) (gf192AddExec gf192One (read w (flag + 127))) = gf192Zero ∧
    rowHolds tickRow p w ∧
    (∀ i < 128, IsGf192Bit (read w (flag + i))) ∧
    (∀ i < 127, rowHolds (adjacent i) p w) ∧
    (∀ i < 128, read w (demand + i) = gf192MulExec (read w (flag + i)) (read w packed)) := by
  simp only [stepRows, List.forall_mem_append, Holds, List.forall_mem_cons, List.not_mem_nil,
    false_implies, implies_true, and_true, boolRangeRows_iff, boolRow_iff, List.forall_mem_map,
    List.mem_range, prodRow_iff, bank, evalAff_wire, read, and_assoc]
  simp only [rowHolds, evalAff_add, evalAff_wire, evalAff_one, evalAff_zero]

def Curve (w : Array W) (s : Bool) (t l : Nat) : Prop :=
  read w side = ofBit s ∧ evalAff (packLaneAff 7 tickBits) #[] w = word t ∧
  (∀ i < 128, read w (flag + i) = ofBit (active s t i)) ∧
  ∀ i < 128, read w (demand + i) = word (if active s t i then l else 0)

private theorem signal (s : Bool) (t i : Nat) :
    (active s t i ^^ s) = decide (i < if s then t else t + 1) := by
  cases s <;> by_cases e : t ≤ i <;> by_cases h : i < t <;>
    simp [active, e, h, Nat.lt_succ_iff] <;> omega

private theorem scale_bit (b : Bool) (l : Nat) :
    gf192MulExec (ofBit b) (word l) = word (if b then l else 0) := by
  cases b
  · exact zeroMul _
  · exact oneMul _

private theorem step_complete (w : Array W) (s : Bool) (t l : Nat)
    (ht : t < 128) (hp : read w packed = word l) (curve : Curve w s t l) :
    Holds #[] w stepRows := by
  obtain ⟨hs, hw, hb, hv⟩ := curve
  let k := if s then t else t + 1
  have hk : k ≤ 128 := by unfold k; split <;> omega
  have hn (i : Nat) (hi : i < 128) : evalAff (norm i) #[] w = ofBit (decide (i < k)) := by
    rw [norm_eval #[] w s (active s t) hs hb i hi, signal]
  apply (step_iff #[] w).mpr
  refine ⟨hs.symm ▸ isGf192Bit_ofBit s, ?_, ?_, (tick_iff #[] w s k hk hs hn).mpr ?_,
    fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
  · rw [hs, hb _ (by decide)]
    cases s <;> simp [active, ofBit]
  · rw [hs, hb _ (by decide)]
    cases s <;> simp [active, ofBit, show t ≤ 127 by omega]
  · rw [hw]; cases s <;> simp [k]
  · rw [hb i hi]; exact isGf192Bit_ofBit _
  · apply (adjacent_iff #[] w i _ _ (hn _ (by omega)) (hn i (by omega))).mpr
    simp only [decide_eq_true_eq]; omega
  · rw [hv i hi, hb i hi, hp, scale_bit]

private theorem step_sound (w : Array W) (l : Nat) (hp : read w packed = word l)
    (h : Holds #[] w stepRows) : ∃ s t, t < 128 ∧ Curve w s t l := by
  obtain ⟨hside, left, right, ht, hbits, adj, prod⟩ := (step_iff #[] w).mp h
  let s := decide (read w side = gf192One)
  let b := fun i => decide (read w (flag + i) = gf192One)
  have hs : read w side = ofBit s := bit_read _ hside
  have hb (i : Nat) (hi : i < 128) : read w (flag + i) = ofBit (b i) := bit_read _ (hbits i hi)
  have hn := norm_eval #[] w s b hs hb
  obtain ⟨k, hk, cut⟩ := cut_exists (fun i => b i ^^ s) 128 fun i hi =>
    (adjacent_iff #[] w i _ _ (hn _ hi) (hn i (by omega))).mp (adj i (by omega))
  have prefixEq (i : Nat) (hi : i < 128) : evalAff (norm i) #[] w = ofBit (decide (i < k)) :=
    (hn i hi).trans (congrArg ofBit (cut i hi))
  rw [hs, hb _ (by decide)] at left right
  let t := if s then k else k - 1
  have endpoints : t < 128 ∧ (if s then t else t + 1) = k := by
    have first := cut 0 (by decide)
    have last := cut 127 (by decide)
    unfold t
    cases es : s
    · rw [es] at left first
      have h0 : b 0 = true := (forbidden true (b 0)).mp left rfl
      simp [h0] at first
      simp only [Bool.false_eq_true, ↓reduceIte]; omega
    · rw [es] at right last
      have h1 : b 127 = true := (forbidden true (b 127)).mp right rfl
      simp [h1] at last
      simp; omega
  have bits (i : Nat) (hi : i < 128) : read w (flag + i) = ofBit (active s t i) := by
    have eq : (b i ^^ s) = (active s t i ^^ s) := by rw [cut i hi, signal, endpoints.2]
    rw [hb i hi]
    exact congrArg ofBit (by simpa using eq)
  refine ⟨s, t, endpoints.1, hs, (tick_iff #[] w s k hk hs prefixEq).mp ht, bits, fun i hi => ?_⟩
  rw [prod i hi, bits i hi, hp, scale_bit]

/-! ## Private funding arithmetic soundness and completeness -/

def quantity (w : Array W) : Nat := bitsEvalNat 31 lotBits #[] w
def tickVal (w : Array W) : Nat := bitsEvalNat 7 tickBits #[] w
def escrowVal (w : Array W) : Nat := bitsEvalNat 56 escrowBits #[] w
def slackVal (w : Array W) : Nat := bitsEvalNat 56 slackBits #[] w

private theorem packed_val (w : Array W) (n off : Nat) (hn : n ≤ 64)
    (hb : ∀ i < n, IsGf192Bit (read w (off + i))) :
    evalAff (packLaneAff n (bank off)) #[] w = word (bitsEvalNat n (bank off) #[] w) :=
  packLaneAff_eval n hn _ #[] w fun i hi => by rw [bank, evalAff_wire]; exact hb i hi

private theorem bitsEvalNat_scale_bit (k : Nat) (a : Nat → Aff) (b : W) (p w : Array W)
    (ha : ∀ j < k, IsGf192Bit (evalAff (a j) p w)) (hb : IsGf192Bit b)
    (c : Nat → Aff) (hc : ∀ j < k, evalAff (c j) p w = gf192MulExec b (evalAff (a j) p w)) :
    (∀ j < k, IsGf192Bit (evalAff (c j) p w)) ∧
    bitsEvalNat k c p w = bitsEvalNat k a p w * gf192BitNat b := by
  have hEach : ∀ j < k, IsGf192Bit (evalAff (c j) p w) ∧
      gf192BitNat (evalAff (c j) p w) = gf192BitNat (evalAff (a j) p w) * gf192BitNat b := by
    intro j hj
    rw [hc j hj]
    obtain ⟨hb', hn'⟩ := isGf192Bit_mul hb (ha j hj)
    exact ⟨hb', hn'.trans (Nat.mul_comm _ _)⟩
  refine ⟨fun j hj => (hEach j hj).1, ?_⟩
  have hScale : ∀ m ≤ k, bitsEvalNat m c p w = bitsEvalNat m a p w * gf192BitNat b := by
    intro m hm
    induction m with
    | zero => simp [bitsEvalNat]
    | succ m ih =>
      rw [bitsEvalNat, bitsEvalNat, ih (Nat.le_of_succ_le hm), (hEach m hm).2,
        Nat.add_mul, Nat.mul_assoc]
  exact hScale k (Nat.le_refl k)

private theorem bitsEvalNat_xor_scale (k : Nat) (a : Nat → Aff) (b : W) (p w : Array W)
    (ha : ∀ j < k, IsGf192Bit (evalAff (a j) p w)) (hb : IsGf192Bit b)
    (c : Nat → Aff) (hc : ∀ j < k, evalAff (c j) p w = gf192MulExec b (evalAff (a j) p w)) :
    (∀ j < k, IsGf192Bit (evalAff (affAdd (a j) (c j)) p w)) ∧
    bitsEvalNat k (fun j => affAdd (a j) (c j)) p w =
      bitsEvalNat k a p w * (1 - gf192BitNat b) := by
  have hEq : ∀ j < k, evalAff (affAdd (a j) (c j)) p w =
      gf192MulExec (gf192AddExec gf192One b) (evalAff (a j) p w) := by
    intro j hj
    rw [evalAff_add, hc j hj]
    rcases hb with rfl | rfl
    · rw [add0, zeroMul, oneMul, add0]
    · rw [addSelf, oneMul, zeroMul, addSelf]
  obtain ⟨hNotB, _⟩ := isGf192Bit_add (Or.inr rfl) hb
  have hSub : gf192BitNat (gf192AddExec gf192One b) = 1 - gf192BitNat b := by
    rcases hb with rfl | rfl
    · simp [gf192BitNat_zero, gf192BitNat_one]
    · simp [gf192BitNat_zero, gf192BitNat_one]
  obtain ⟨hB, hV⟩ := bitsEvalNat_scale_bit k a (gf192AddExec gf192One b) p w ha hNotB
    (fun j => affAdd (a j) (c j)) hEq
  exact ⟨hB, hV.trans (by rw [hSub])⟩

private theorem funding_sound (ladder : LadderBounds) (w : Array W)
    (hSide : IsGf192Bit (read w side)) (h : Holds #[] w (fundingRows ladder)) :
    let s := decide (read w side = gf192One)
    1 ≤ quantity w ∧ quantity w ≤ 2 ^ 30 ∧
    read w packed = word (quantity w) ∧
    evalAff (packLaneAff 7 tickBits) #[] w = word (tickVal w) ∧
    escrowVal w < 2 ^ 56 ∧
    quantity w * (if s then ladder.size else ladder.base + tickVal w * ladder.step) +
      slackVal w = escrowVal w := by
  intro s
  simp only [fundingRows, holds_append] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hLotB, hTickB⟩, hEscB⟩, hSlkB⟩, hCore⟩, hSideLotR⟩, hBuyTickR⟩,
    hLtProdR⟩, hLtAddR⟩, hFirstR⟩, hSecondR⟩, hReqRipR⟩, hEscRipR⟩, hEndR⟩ := h
  have bl : ∀ j < 31, IsGf192Bit (read w (lot + j)) := (boolRangeRows_iff lot 31 #[] w).mp hLotB
  have bt : ∀ j < 7, IsGf192Bit (read w (tickBit + j)) := (boolRangeRows_iff tickBit 7 #[] w).mp hTickB
  have be : ∀ j < 56, IsGf192Bit (read w (escrowBit + j)) := (boolRangeRows_iff escrowBit 56 #[] w).mp hEscB
  have bs : ∀ j < 56, IsGf192Bit (read w (slackBit + j)) := (boolRangeRows_iff slackBit 56 #[] w).mp hSlkB
  simp only [Holds, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    at hCore hEndR
  obtain ⟨hPackEq, hCapRow, hInvRow⟩ := hCore
  obtain ⟨hEscCarryZ, hEscPackEq⟩ := hEndR
  rw [eqRow_iff, evalAff_wire, ← read_eq] at hPackEq
  rw [rowHolds, evalAff_wire, evalAff_zero, ← read_eq] at hCapRow
  rw [rowHolds, evalAff_wire, evalAff_wire, evalAff_one, ← read_eq, ← read_eq] at hInvRow
  rw [zeroRow_iff, evalAff_wire, ← read_eq] at hEscCarryZ
  rw [eqRow_iff] at hEscPackEq
  have hPackVal : read w packed = word (quantity w) :=
    hPackEq.symm.trans (packed_val w 31 lot (by decide) bl)
  have hTickPack : evalAff (packLaneAff 7 tickBits) #[] w = word (tickVal w) :=
    packed_val w 7 tickBit (by decide) bt
  have hPos : 1 ≤ quantity w := by
    apply Nat.le_of_not_lt
    intro bad
    rw [hPackVal, show quantity w = 0 by omega] at hInvRow
    exact distinct (hInvRow.symm.trans (zeroMul _))
  have hCap : quantity w ≤ 2 ^ 30 := by
    have hDecomp : quantity w = bitsEvalNat 30 lotBits #[] w + 2 ^ 30 * gf192BitNat (read w (lot + 30)) := by
      conv => lhs; unfold quantity bitsEvalNat
      simp only [lotBits, bank, evalAff_wire, ← read_eq]
    rcases bl 30 (by decide) with h0 | h1
    · rw [hDecomp, h0, gf192BitNat_zero, Nat.mul_zero, Nat.add_zero]
      have := bitsEvalNat_lt 30 lotBits #[] w; omega
    · rw [h1, oneMul] at hCapRow
      have hLo0 : bitsEvalNat 30 lotBits #[] w = 0 :=
        (packLaneAff_eq_laneWord_iff 30 (by decide) lotBits #[] w 0
          (fun j hj => by rw [lotBits, bank, evalAff_wire]; exact bl j (by omega))
          (by decide)).mp hCapRow
      rw [hDecomp, h1, gf192BitNat_one, hLo0]; omega
  have hLotAffB : ∀ j < 31, IsGf192Bit (evalAff (lotBits j) #[] w) := fun j hj => by
    rw [lotBits, bank, evalAff_wire]; exact bl j hj
  have hTickAffB : ∀ j < 7, IsGf192Bit (evalAff (tickBits j) #[] w) := fun j hj => by
    rw [tickBits, bank, evalAff_wire]; exact bt j hj
  -- Side * lots
  have hSideLotEq : ∀ j < 31, evalAff (sideLotBits j) #[] w =
      gf192MulExec (read w side) (evalAff (lotBits j) #[] w) := by
    intro j hj
    have hg := hSideLotR _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)
    rw [prodRow_iff, evalAff_wire, ← read_eq, ← read_eq] at hg
    rw [sideLotBits, bank, evalAff_wire, ← read_eq]
    exact hg
  obtain ⟨hSideLotB, hSideLotV⟩ :=
    bitsEvalNat_scale_bit 31 lotBits (read w side) #[] w hLotAffB hSide sideLotBits hSideLotEq
  obtain ⟨hNotSideLotB, hNotSideLotV⟩ :=
    bitsEvalNat_xor_scale 31 lotBits (read w side) #[] w hLotAffB hSide sideLotBits hSideLotEq
  -- BuyTick = (1 - side) * tickBits
  have hBuyTickEq : ∀ k < 7, evalAff (buyTickBits k) #[] w =
      gf192MulExec (gf192AddExec gf192One (read w side)) (evalAff (tickBits k) #[] w) := by
    intro k hk
    have hg := hBuyTickR _ (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩)
    rw [prodRow_iff, evalAff_add, evalAff_one, evalAff_wire, ← read_eq, ← read_eq] at hg
    rw [buyTickBits, bank, evalAff_wire, ← read_eq]
    exact hg
  obtain ⟨hNotSideB, _⟩ := isGf192Bit_add (Or.inr rfl) hSide
  obtain ⟨hBuyTickB, hBuyTickV⟩ :=
    bitsEvalNat_scale_bit 7 tickBits (gf192AddExec gf192One (read w side)) #[] w hTickAffB hNotSideB
      buyTickBits hBuyTickEq
  have hsBit : gf192BitNat (read w side) = if s then 1 else 0 := by
    rcases hSide with h0 | h1
    · simp [s, h0, distinct.symm, gf192BitNat_zero]
    · simp [s, h1, gf192BitNat_one]
  have hNotSideBit : gf192BitNat (gf192AddExec gf192One (read w side)) = if s then 0 else 1 := by
    rcases hSide with h0 | h1
    · simp [s, h0, distinct.symm, gf192BitNat_one]
    · simp [s, h1, gf192BitNat_zero]
  have hBuyTickNat : bitsEvalNat 7 buyTickBits #[] w = if s then 0 else tickVal w := by
    rw [hBuyTickV, hNotSideBit]
    cases s <;> simp [tickVal]
  -- lt = lots * buyTick
  have hLtPlane : ∀ r < 7,
      (∀ j < 31, IsGf192Bit (evalAff (ltPlaneAff r j) #[] w)) ∧
      bitsEvalNat 31 (ltPlaneAff r) #[] w =
        quantity w * gf192BitNat (evalAff (buyTickBits r) #[] w) := by
    intro r hr
    have hEq : ∀ j < 31, evalAff (ltPlaneAff r j) #[] w =
        gf192MulExec (evalAff (buyTickBits r) #[] w) (evalAff (lotBits j) #[] w) := by
      intro j hj
      have hg := hLtProdR _ (List.mem_flatMap.mpr ⟨r, List.mem_range.mpr hr,
        List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩⟩)
      rw [prodRow_iff] at hg
      simpa [ltPlaneAff, evalAff_wire] using hg
    exact bitsEvalNat_scale_bit 31 lotBits _ #[] w hLotAffB (hBuyTickB r hr) _ hEq
  have hLtTermsB : ∀ t, some t ∈ ltTerms → ∀ j < 31, IsGf192Bit (evalAff (t j) #[] w) := by
    intro t ht
    simp only [ltTerms, List.mem_map, List.mem_range, Option.some.injEq] at ht
    obtain ⟨r, hr, rfl⟩ := ht
    exact (hLtPlane r hr).1
  obtain ⟨hLtOutB, hLtOutV⟩ := shiftAddChain_sound 30 false (fun _ => affZero) ltCarry ltTerms #[] w
    hLtAddR (fun _ _ _ => rfl) (fun _ _ => Or.inl rfl) hLtTermsB
  have hLtLen : ltTerms.length = 7 := by simp [ltTerms]
  rw [hLtLen] at hLtOutB hLtOutV
  have hZeroAll : ∀ m, bitsEvalNat m (fun _ => affZero) #[] w = 0 := by
    intro m; induction m with | zero => rfl | succ m ih => simp [bitsEvalNat, ih, gf192BitNat_zero]
  have hLtVal : bitsEvalNat 38 ltOut #[] w = quantity w * (if s then 0 else tickVal w) := by
    change bitsEvalNat 38 ltOut #[] w = _ at hLtOutV
    rw [hZeroAll 31, Nat.zero_add] at hLtOutV
    have hBitNat : ∀ r < 7, gf192BitNat (evalAff (buyTickBits r) #[] w) =
        natBit (bitsEvalNat 7 buyTickBits #[] w) r := fun r hr =>
      (bitsEvalNat_extract_bit buyTickBits #[] w 7 r hr).symm
    have hSpec := shiftAddSpec_range_mul (quantity w) (bitsEvalNat 7 buyTickBits #[] w) 7
      (fun r => some (bitsEvalNat 31 (ltPlaneAff r) #[] w))
      (fun r hr => Or.inr (by rw [(hLtPlane r hr).2, hBitNat r hr]))
    have hMod : bitsEvalNat 7 buyTickBits #[] w % 2 ^ 7 = bitsEvalNat 7 buyTickBits #[] w :=
      Nat.mod_eq_of_lt (bitsEvalNat_lt 7 buyTickBits #[] w)
    rw [hLtOutV]
    simp only [ltTerms, List.map_map, Function.comp_def, Option.map_some]
    rw [hSpec, hMod, hBuyTickNat]
  -- firstTerm = lots * (if s then size else base)
  have hFirstTermsB : ∀ t, some t ∈ firstTerms ladder → ∀ j < 31, IsGf192Bit (evalAff (t j) #[] w) := by
    intro t ht
    simp only [firstTerms, List.mem_map, List.mem_range] at ht
    obtain ⟨r, _, hEq⟩ := ht
    unfold firstPlaneOpt at hEq
    cases hb0 : natBit ladder.base r == 1 <;> cases hs0 : natBit ladder.size r == 1 <;>
      simp [hb0, hs0] at hEq
    · subst hEq; exact hSideLotB
    · subst hEq; exact hNotSideLotB
    · subst hEq; exact hLotAffB
  obtain ⟨hFirstOutB, hFirstOutV⟩ := shiftAddChain_sound 30 false (fun _ => affZero) arithBase
    (firstTerms ladder) #[] w hFirstR (fun _ _ _ => rfl) (fun _ _ => Or.inl rfl) hFirstTermsB
  have hFirstLen : (firstTerms ladder).length = 24 := by simp [firstTerms]
  rw [hFirstLen] at hFirstOutB hFirstOutV
  have hFirstVal55 : bitsEvalNat 55 (firstOut ladder) #[] w =
      quantity w * (if s then ladder.size else ladder.base) := by
    change bitsEvalNat 55 (firstOut ladder) #[] w = _ at hFirstOutV
    rw [hZeroAll 31, Nat.zero_add] at hFirstOutV
    let coeff := if s then ladder.size else ladder.base
    have hCoeffLt : coeff < 2 ^ 24 := by
      dsimp only [coeff]; cases s; exact ladder.base_lt; exact ladder.size_lt
    have hSpec := shiftAddSpec_range_mul (quantity w) coeff 24
      (fun r => (firstPlaneOpt ladder r).map fun t => bitsEvalNat 31 t #[] w) fun r _ => by
        unfold firstPlaneOpt
        have hbn : natBit ladder.base r < 2 := Nat.mod_lt _ (by decide)
        have hsn : natBit ladder.size r < 2 := Nat.mod_lt _ (by decide)
        rcases (show natBit ladder.base r = 0 ∨ natBit ladder.base r = 1 by omega) with hb0 | hb1 <;>
          rcases (show natBit ladder.size r = 0 ∨ natBit ladder.size r = 1 by omega) with hs0 | hs1
        · left; refine ⟨by simp [hb0, hs0], ?_⟩; dsimp only [coeff]; cases s <;> assumption
        · right
          simp only [hb0, hs1, show (0 == 1) = false by decide, show (1 == 1) = true by decide,
            Option.map_some]
          rw [hSideLotV, hsBit]; dsimp only [coeff]; cases s <;> simp [hb0, hs1, quantity]
        · right
          simp only [hb1, hs0, show (1 == 1) = true by decide, show (0 == 1) = false by decide,
            Option.map_some]
          rw [hNotSideLotV, hsBit]; dsimp only [coeff]; cases s <;> simp [hb1, hs0, quantity]
        · right
          simp only [hb1, hs1, show (1 == 1) = true by decide, Option.map_some]
          dsimp only [coeff]; cases s <;> simp [hb1, hs1, quantity]
    rw [hFirstOutV]
    simp only [firstTerms, List.map_map, Function.comp_def]
    rw [hSpec, Nat.mod_eq_of_lt hCoeffLt]
  have hFirstLt54 : bitsEvalNat 55 (firstOut ladder) #[] w < 2 ^ 54 := by
    rw [hFirstVal55]
    have hc : (if s then ladder.size else ladder.base) < 2 ^ 24 := by
      cases s; exact ladder.base_lt; exact ladder.size_lt
    have hm : quantity w * (if s then ladder.size else ladder.base) ≤ 2 ^ 30 * (2 ^ 24 - 1) :=
      Nat.mul_le_mul hCap (by omega)
    exact Nat.lt_of_le_of_lt hm (by decide)
  have hFirstVal54 : bitsEvalNat 54 (firstOut ladder) #[] w =
      quantity w * (if s then ladder.size else ladder.base) :=
    (bitsEvalNat_trunc_of_lt 54 55 (by decide) _ #[] w hFirstLt54).trans hFirstVal55
  -- secondTerm = lt * step
  have hSecondTermsB : ∀ t, some t ∈ secondTerms ladder → ∀ j < 38, IsGf192Bit (evalAff (t j) #[] w) := by
    intro t ht
    simp only [secondTerms, List.mem_map, List.mem_range] at ht
    obtain ⟨r, _, hEq⟩ := ht
    unfold secondPlaneOpt at hEq
    split at hEq
    · cases hEq; exact hLtOutB
    · cases hEq
  obtain ⟨hSecondOutB, hSecondOutV⟩ := shiftAddChain_sound 37 false (fun _ => affZero)
    (secondOff ladder) (secondTerms ladder) #[] w hSecondR (fun _ _ _ => rfl)
    (fun _ _ => Or.inl rfl) hSecondTermsB
  have hSecondLen : (secondTerms ladder).length = 18 := by simp [secondTerms]
  rw [hSecondLen] at hSecondOutB hSecondOutV
  have hSecondVal56 : bitsEvalNat 56 (secondOut ladder) #[] w =
      (quantity w * (if s then 0 else tickVal w)) * ladder.step := by
    change bitsEvalNat 56 (secondOut ladder) #[] w = _ at hSecondOutV
    rw [hZeroAll 38, Nat.zero_add] at hSecondOutV
    have hSpec := shiftAddSpec_range_mul (quantity w * (if s then 0 else tickVal w)) ladder.step 18
      (fun r => (secondPlaneOpt ladder r).map fun t => bitsEvalNat 38 t #[] w) fun r _ => by
        unfold secondPlaneOpt
        have hsn : natBit ladder.step r < 2 := Nat.mod_lt _ (by decide)
        rcases (show natBit ladder.step r = 0 ∨ natBit ladder.step r = 1 by omega) with hs0 | hs1
        · left; exact ⟨by simp [hs0], hs0⟩
        · right; simp [hs1, hLtVal]
    rw [hSecondOutV]
    simp only [secondTerms, List.map_map, Function.comp_def]
    rw [hSpec, Nat.mod_eq_of_lt ladder.step_lt]
  have hTickLt : tickVal w < 128 := bitsEvalNat_lt 7 tickBits #[] w
  have hReqSumEq :
      quantity w * (if s then ladder.size else ladder.base) +
        quantity w * (if s then 0 else tickVal w) * ladder.step =
      quantity w * (if s then ladder.size else ladder.base + tickVal w * ladder.step) := by
    cases s <;> simp [Nat.mul_add, Nat.mul_assoc]
  have hReqLt54 :
      quantity w * (if s then ladder.size else ladder.base + tickVal w * ladder.step) < 2 ^ 54 := by
    have hp := ladder.price_lt s (tickVal w) hTickLt
    have hm := Nat.mul_le_mul hCap
      (show (if s then ladder.size else ladder.base + tickVal w * ladder.step) ≤ 2 ^ 24 - 1 by omega)
    exact Nat.lt_of_le_of_lt hm (by decide)
  have hSecondLt54 : bitsEvalNat 56 (secondOut ladder) #[] w < 2 ^ 54 := by
    rw [hSecondVal56]; omega
  have hSecondVal54 : bitsEvalNat 54 (secondOut ladder) #[] w =
      (quantity w * (if s then 0 else tickVal w)) * ladder.step :=
    (bitsEvalNat_trunc_of_lt 54 56 (by decide) _ #[] w hSecondLt54).trans hSecondVal56
  -- req = firstTerm + secondTerm (54 bits, carry automatically 0 since sum < 2^54)
  obtain ⟨_, hReqB54, hReqRipEq⟩ := rippleRows_sound 54 (firstOut ladder) (secondOut ladder)
    (reqCarryOff ladder) #[] w hReqRipR
    (fun j hj => hFirstOutB j (by omega))
    (fun j hj => hSecondOutB j (by omega))
  rw [hFirstVal54, hSecondVal54, hReqSumEq] at hReqRipEq
  have hReqCarry0 : gf192BitNat (evalAff (rippleCarryAff (reqCarryOff ladder) 54) #[] w) = 0 := by
    have hb := gf192BitNat_lt_two (w := evalAff (rippleCarryAff (reqCarryOff ladder) 54) #[] w)
    rcases (show gf192BitNat (evalAff (rippleCarryAff (reqCarryOff ladder) 54) #[] w) = 0 ∨
                 gf192BitNat (evalAff (rippleCarryAff (reqCarryOff ladder) 54) #[] w) = 1 by omega)
      with h0 | h1
    · exact h0
    · rw [h1, Nat.mul_one] at hReqRipEq; omega
  rw [hReqCarry0, Nat.mul_zero, Nat.add_zero] at hReqRipEq
  have hReqB56 : ∀ j < 56, IsGf192Bit (evalAff (reqOut ladder j) #[] w) := by
    intro j _
    unfold reqOut
    split
    · exact hReqB54 j (by assumption)
    · exact Or.inl rfl
  have hReqVal56 : bitsEvalNat 56 (reqOut ladder) #[] w =
      quantity w * (if s then ladder.size else ladder.base + tickVal w * ladder.step) := by
    have hPad := bitsEvalNat_pad_zero 54 56 (by decide)
      (rippleSumAff (firstOut ladder) (secondOut ladder) (reqCarryOff ladder)) #[] w
    exact hPad.trans hReqRipEq.symm
  -- req + slack = escrowAmount (56-bit non-overflowing ripple)
  obtain ⟨_, hEscSumB, hEscRipEq⟩ := rippleRows_sound 56 (reqOut ladder) slackBits
    (escrowCarryOff ladder) #[] w hEscRipR hReqB56
    (fun j hj => by rw [slackBits, bank, evalAff_wire]; exact bs j hj)
  rw [hReqVal56, rippleCarryAff, evalAff_wire, ← read_eq, hEscCarryZ, gf192BitNat_zero,
    Nat.mul_zero, Nat.add_zero] at hEscRipEq
  have hEscPackVal : evalAff (packLaneAff 56 escrowBits) #[] w = word (escrowVal w) :=
    packed_val w 56 escrowBit (by decide) be
  rw [hEscPackVal] at hEscPackEq
  have hEscLt : escrowVal w < 2 ^ 56 := bitsEvalNat_lt 56 escrowBits #[] w
  have hEscU64 : (UInt64.ofNat (escrowVal w)).toNat = escrowVal w :=
    UInt64.toNat_ofNat_of_lt' (by change escrowVal w < 2 ^ 64; omega)
  have hEscEq : bitsEvalNat 56 (rippleSumAff (reqOut ladder) slackBits (escrowCarryOff ladder)) #[] w =
      escrowVal w :=
    ((packLaneAff_eq_laneWord_iff 56 (by decide) _ #[] w (UInt64.ofNat (escrowVal w)) hEscSumB
      (by rw [hEscU64]; exact hEscLt)).mp hEscPackEq).trans hEscU64
  refine ⟨hPos, hCap, hPackVal, hTickPack, hEscLt, hEscRipEq.trans hEscEq⟩

/-! ## Completeness -/

private theorem funding_complete_segments (ladder : LadderBounds) (w : Array W)
    (isSell : Bool) (limitTick lots escrowAmount : Nat)
    (h : Valid ladder ⟨isSell, limitTick, lots, escrowAmount⟩)
    (sSide : read w side = ofBit isSell)
    (sLot : Segment w lot (natBitsArray 31 lots))
    (sPack : read w packed = word lots)
    (sInv : read w inverse = gf192InvExec (word lots))
    (sTick : Segment w tickBit (natBitsArray 7 limitTick))
    (sEsc : Segment w escrowBit (natBitsArray 56 escrowAmount))
    (sSlk : Segment w slackBit (natBitsArray 56 (escrowAmount - requiredEscrow ladder ⟨isSell, limitTick, lots, escrowAmount⟩)))
    (sSideLot : Segment w sideLot (natBitsArray 31 (if isSell then lots else 0)))
    (sBuyT : Segment w buyTick (natBitsArray 7 (if isSell then 0 else limitTick)))
    (sLtP : Segment w ltProd (ltProdArray lots (if isSell then 0 else limitTick)))
    (sLtC : Segment w ltCarry (shiftAddCarries 30 false 0 (ltVals lots (if isSell then 0 else limitTick))))
    (s1C : Segment w arithBase (shiftAddCarries 30 false 0 (firstVals ladder isSell lots)))
    (s2C : Segment w (secondOff ladder)
      (shiftAddCarries 37 false 0 (secondVals ladder (lots * (if isSell then 0 else limitTick)))))
    (sReqC : Segment w (reqCarryOff ladder)
      (rippleCarriesArray 54 (lots * (if isSell then ladder.size else ladder.base))
        (lots * (if isSell then 0 else limitTick) * ladder.step)))
    (sEscC : Segment w (escrowCarryOff ladder)
      (rippleCarriesArray 56
        (requiredEscrow ladder ⟨isSell, limitTick, lots, escrowAmount⟩)
        (escrowAmount - requiredEscrow ladder ⟨isSell, limitTick, lots, escrowAmount⟩))) :
    Holds #[] w (fundingRows ladder) ∧
    evalAff (packLaneAff 7 tickBits) #[] w = word limitTick := by
  dsimp only [Valid] at h
  let buyT := if isSell then 0 else limitTick
  let ltVal := lots * buyT
  let firstCoeff := if isSell then ladder.size else ladder.base
  let firstVal := lots * firstCoeff
  let secondVal := ltVal * ladder.step
  let reqVal := firstVal + secondVal
  let slackVal := escrowAmount - reqVal
  let sideLotVal := if isSell then lots else 0
  have hReqEq : reqVal = requiredEscrow ladder ⟨isSell, limitTick, lots, escrowAmount⟩ := by
    dsimp only [reqVal, firstVal, secondVal, ltVal, firstCoeff, buyT, requiredEscrow]
    cases isSell <;> simp [Nat.mul_add, Nat.mul_assoc]
  have hLotsLt31 : lots < 2 ^ 31 := by have := h.2.2.1; omega
  have hBuyTLt7 : buyT < 2 ^ 7 := by
    dsimp only [buyT]; cases isSell
    · simpa using h.1
    · simp
  have hSideLotLt31 : sideLotVal < 2 ^ 31 := by
    dsimp only [sideLotVal]; cases isSell <;> simp <;> omega
  have hFirstCoeffLt24 : firstCoeff < 2 ^ 24 := by
    dsimp only [firstCoeff]; cases isSell; exact ladder.base_lt; exact ladder.size_lt
  have hLtLt38 : ltVal < 2 ^ 38 := by
    dsimp only [ltVal]
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul h.2.2.1 (by omega : buyT ≤ 127)) (by decide)
  have hReqLt54 : reqVal < 2 ^ 54 := by
    rw [hReqEq]; exact requiredEscrow_lt ladder ⟨isSell, limitTick, lots, escrowAmount⟩ h.1 h.2.2.1
  have hLotSeg : ∀ j < 31, read w (lot + j) = ofBit (natBit lots j == 1) := segBits sLot
  have hTickSeg : ∀ j < 7, read w (tickBit + j) = ofBit (natBit limitTick j == 1) := segBits sTick
  have hEscSeg : ∀ j < 56, read w (escrowBit + j) = ofBit (natBit escrowAmount j == 1) := segBits sEsc
  have hSlkSeg : ∀ j < 56, read w (slackBit + j) = ofBit (natBit slackVal j == 1) := by
    rw [← hReqEq] at sSlk
    exact segBits sSlk
  have hSideLotSeg : ∀ j < 31, read w (sideLot + j) = ofBit (natBit sideLotVal j == 1) := segBits sSideLot
  have hBuyTSeg : ∀ j < 7, read w (buyTick + j) = ofBit (natBit buyT j == 1) := segBits sBuyT
  have hLotEval : ∀ j < 31, evalAff (lotBits j) #[] w = ofBit (natBit lots j == 1) := fun j hj => by
    rw [lotBits, bank, evalAff_wire]; exact hLotSeg j hj
  have hTickEval : ∀ j < 7, evalAff (tickBits j) #[] w = ofBit (natBit limitTick j == 1) := fun j hj => by
    rw [tickBits, bank, evalAff_wire]; exact hTickSeg j hj
  have hSlkEval : ∀ j < 56, evalAff (slackBits j) #[] w = ofBit (natBit slackVal j == 1) := fun j hj => by
    rw [slackBits, bank, evalAff_wire]; exact hSlkSeg j hj
  have hSideLotEval : ∀ j < 31, evalAff (sideLotBits j) #[] w = ofBit (natBit sideLotVal j == 1) := fun j hj => by
    rw [sideLotBits, bank, evalAff_wire]; exact hSideLotSeg j hj
  have hBuyTEval : ∀ j < 7, evalAff (buyTickBits j) #[] w = ofBit (natBit buyT j == 1) := fun j hj => by
    rw [buyTickBits, bank, evalAff_wire]; exact hBuyTSeg j hj
  have hLotPackVal : evalAff (packLaneAff 31 lotBits) #[] w = word lots := by
    rw [lotBits, packed_val w 31 lot (by decide) (fun j hj => by rw [hLotSeg j hj]; exact isGf192Bit_ofBit _)]
    congr 1
    exact (bitsEvalNat_of_natBit 31 lots lot #[] w hLotSeg).trans (Nat.mod_eq_of_lt hLotsLt31)
  have hTickPackVal : evalAff (packLaneAff 7 tickBits) #[] w = word limitTick := by
    rw [tickBits, packed_val w 7 tickBit (by decide) (fun j hj => by rw [hTickSeg j hj]; exact isGf192Bit_ofBit _)]
    congr 1
    exact (bitsEvalNat_of_natBit 7 limitTick tickBit #[] w hTickSeg).trans (Nat.mod_eq_of_lt h.1)
  have hEscPackVal : evalAff (packLaneAff 56 escrowBits) #[] w = word escrowAmount := by
    rw [escrowBits, packed_val w 56 escrowBit (by decide) (fun j hj => by rw [hEscSeg j hj]; exact isGf192Bit_ofBit _)]
    congr 1
    exact (bitsEvalNat_of_natBit 56 escrowAmount escrowBit #[] w hEscSeg).trans (Nat.mod_eq_of_lt h.2.2.2.1)
  -- Core rows: packed, cap, inverse
  have hCapHolds : gf192MulExec (read w (lot + 30)) (evalAff (packLaneAff 30 lotBits) #[] w) = gf192Zero := by
    rcases Nat.lt_or_eq_of_le h.2.2.1 with hlt | heq
    · rw [hLotSeg 30 (by decide)]
      have hz : natBit lots 30 = 0 := by unfold natBit; rw [Nat.div_eq_of_lt hlt]
      simp [hz, ofBit]
    · rw [lotBits, packed_val w 30 lot (by decide) (fun j hj => by rw [hLotSeg j (by omega)]; exact isGf192Bit_ofBit _)]
      have hMod : bitsEvalNat 30 (bank lot) #[] w = 0 := by
        have e := bitsEvalNat_of_natBit 30 lots lot #[] w (fun j hj => hLotSeg j (by omega))
        rw [heq] at e; exact e
      rw [hMod]
      change gf192MulExec _ gf192Zero = gf192Zero
      exact mul0 _
  have hInvHolds : gf192MulExec (read w packed) (read w inverse) = gf192One := by
    rw [sPack, sInv]; exact gf192MulExec_inv_right _ (word_ne h.2.1 (by omega))
  -- Side * lots rows
  have hSideLotRows : Holds #[] w sideLotRows := by
    intro g hg
    simp only [sideLotRows, List.mem_map, List.mem_range] at hg
    obtain ⟨j, hj, rfl⟩ := hg
    rw [prodRow_iff, evalAff_wire, ← read_eq, ← read_eq, sSide, hLotEval j hj, hSideLotSeg j hj]
    dsimp only [sideLotVal]
    cases isSell
    · simp [natBit, ofBit]
    · simp [ofBit]
  -- BuyTick rows
  have hBuyTickRows : Holds #[] w buyTickRows := by
    intro g hg
    simp only [buyTickRows, List.mem_map, List.mem_range] at hg
    obtain ⟨k, hk, rfl⟩ := hg
    rw [prodRow_iff, evalAff_add, evalAff_one, evalAff_wire, ← read_eq, ← read_eq,
      sSide, hTickEval k hk, hBuyTSeg k hk]
    dsimp only [buyT]
    cases isSell
    · simp [ofBit]
    · simp [natBit, ofBit]
  -- ltProd rows + bit eval
  have hLtProdEval : ∀ r < 7, ∀ j < 31,
      evalAff (ltPlaneAff r j) #[] w = ofBit (natBit (lots * natBit buyT r) j == 1) := by
    intro r hr j hj
    rw [ltPlaneAff, evalAff_wire, Nat.add_assoc, sLtP (r * 31 + j) (by rw [ltProdArray_size]; omega)]
    have hd : (r * 31 + j) / 31 = r := by omega
    have hm : (r * 31 + j) % 31 = j := by omega
    dsimp only [buyT]
    simp [ltProdArray, hd, hm, show r * 31 + j < 217 by omega]
  have hLtProdRows : Holds #[] w ltProdRows := by
    intro g hg
    simp only [ltProdRows, List.mem_flatMap, List.mem_map, List.mem_range] at hg
    obtain ⟨r, hr, j, hj, rfl⟩ := hg
    rw [prodRow_iff, hBuyTEval r hr, hLotEval j hj, ← evalAff_wire (ltProd + r * 31 + j) #[] w]
    change evalAff (ltPlaneAff r j) #[] w = _
    rw [hLtProdEval r hr j hj]
    have hbn : natBit buyT r < 2 := Nat.mod_lt _ (by decide)
    rcases (show natBit buyT r = 0 ∨ natBit buyT r = 1 by omega) with hb0 | hb1
    · rw [hb0, Nat.mul_zero]; simp [natBit, ofBit]
    · rw [hb1, Nat.mul_one]; simp [ofBit]
  -- lt shift-and-add chain
  have hLtPair := optionPair_range
    (P := fun t v => v < 2 ^ 31 ∧ ∀ j < 31, evalAff (t j) #[] w = ofBit (natBit v j == 1))
    7 (fun s => some (ltPlaneAff s))
    (fun s => some (lots * natBit buyT s)) fun r hr => by
      right
      refine ⟨ltPlaneAff r, lots * natBit buyT r, rfl, rfl, ?_, hLtProdEval r hr⟩
      have hbn : natBit buyT r ≤ 1 := by
        unfold natBit; exact Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
      have hm := Nat.mul_le_mul_left lots hbn; omega
  obtain ⟨hLtAddRows, _, hLtOutEval⟩ := shiftAddChain_complete 30 false (fun _ => affZero) ltCarry 0
    ltTerms (ltVals lots buyT) #[] w (by decide : 0 < 2 ^ 31) (fun _ => rfl)
    (fun _ _ => by simp [natBit, ofBit]) sLtC hLtPair
  have hLtSpecEq : 0 + shiftAddSpec (ltVals lots buyT) = ltVal := by
    rw [Nat.zero_add, ltVals, shiftAddSpec_range_mul lots buyT 7 _ (fun s _ => Or.inr rfl),
      Nat.mod_eq_of_lt hBuyTLt7]
  have hLtLen : ltTerms.length = 7 := by simp [ltTerms]
  rw [hLtLen, hLtSpecEq] at hLtOutEval
  -- firstTerm shift-and-add chain
  have hFirstPair := optionPair_range
    (P := fun t v => v < 2 ^ 31 ∧ ∀ j < 31, evalAff (t j) #[] w = ofBit (natBit v j == 1))
    24 (firstPlaneOpt ladder)
    (fun s => match natBit ladder.base s == 1, natBit ladder.size s == 1 with
      | false, false => none | _, _ => some (lots * natBit firstCoeff s)) fun r _ => by
      unfold firstPlaneOpt
      have hbn : natBit ladder.base r < 2 := Nat.mod_lt _ (by decide)
      have hsn : natBit ladder.size r < 2 := Nat.mod_lt _ (by decide)
      rcases (show natBit ladder.base r = 0 ∨ natBit ladder.base r = 1 by omega) with hb0 | hb1 <;>
        rcases (show natBit ladder.size r = 0 ∨ natBit ladder.size r = 1 by omega) with hs0 | hs1
      · left; simp [hb0, hs0]
      · right
        refine ⟨sideLotBits, lots * natBit firstCoeff r, ?_, ?_, ?_, fun j hj => ?_⟩
        · simp [hb0, hs1]
        · simp [hb0, hs1]
        · cases isSell <;> simp [firstCoeff, hb0, hs1, hLotsLt31]
        · rw [hSideLotEval j hj]; dsimp only [sideLotVal, firstCoeff]
          cases isSell <;> simp [hb0, hs1]
      · right
        refine ⟨fun j => affAdd (lotBits j) (sideLotBits j), lots * natBit firstCoeff r, ?_, ?_, ?_, fun j hj => ?_⟩
        · simp [hb1, hs0]
        · simp [hb1, hs0]
        · cases isSell <;> simp [firstCoeff, hb1, hs0, hLotsLt31]
        · rw [evalAff_add, hLotEval j hj, hSideLotEval j hj]; dsimp only [sideLotVal, firstCoeff]
          cases isSell
          · simp only [Bool.false_eq_true, ↓reduceIte, hb1, Nat.mul_one]
            simp [natBit, ofBit]
          · simp only [↓reduceIte, hs0, Nat.mul_zero]
            simp [natBit, ofBit]
      · right
        refine ⟨lotBits, lots * natBit firstCoeff r, ?_, ?_, ?_, fun j hj => ?_⟩
        · simp [hb1, hs1]
        · simp [hb1, hs1]
        · cases isSell <;> simp [firstCoeff, hb1, hs1, hLotsLt31]
        · rw [hLotEval j hj]; dsimp only [firstCoeff]
          cases isSell <;> simp [hb1, hs1]
  obtain ⟨hFirstRows, _, hFirstOutEval⟩ := shiftAddChain_complete 30 false (fun _ => affZero)
    arithBase 0 (firstTerms ladder) (firstVals ladder isSell lots) #[] w (by decide : 0 < 2 ^ 31)
    (fun _ => rfl) (fun _ _ => by simp [natBit, ofBit]) s1C hFirstPair
  have hFirstSpecEq : 0 + shiftAddSpec (firstVals ladder isSell lots) = firstVal := by
    rw [Nat.zero_add, firstVals, shiftAddSpec_range_mul lots firstCoeff 24 _ fun r _ => by
      have hbn : natBit ladder.base r < 2 := Nat.mod_lt _ (by decide)
      have hsn : natBit ladder.size r < 2 := Nat.mod_lt _ (by decide)
      rcases (show natBit ladder.base r = 0 ∨ natBit ladder.base r = 1 by omega) with hb0 | hb1 <;>
        rcases (show natBit ladder.size r = 0 ∨ natBit ladder.size r = 1 by omega) with hs0 | hs1
      · left; refine ⟨by simp [hb0, hs0], ?_⟩; dsimp only [firstCoeff]; cases isSell <;> assumption
      · right; simp [hb0, hs1, firstCoeff]
      · right; simp [hb1, hs0, firstCoeff]
      · right; simp [hb1, hs1, firstCoeff], Nat.mod_eq_of_lt hFirstCoeffLt24]
  have hFirstLen : (firstTerms ladder).length = 24 := by simp [firstTerms]
  rw [hFirstLen, hFirstSpecEq] at hFirstOutEval
  -- secondTerm shift-and-add chain
  have hSecondPair := optionPair_range
    (P := fun t v => v < 2 ^ 38 ∧ ∀ j < 38, evalAff (t j) #[] w = ofBit (natBit v j == 1))
    18 (secondPlaneOpt ladder)
    (fun s => if natBit ladder.step s == 1 then some ltVal else none) fun r _ => by
      unfold secondPlaneOpt
      cases hbit : natBit ladder.step r == 1
      · left; simp
      · right; exact ⟨ltOut, ltVal, by simp, by simp, hLtLt38, hLtOutEval⟩
  obtain ⟨hSecondRows, _, hSecondOutEval⟩ := shiftAddChain_complete 37 false (fun _ => affZero)
    (secondOff ladder) 0 (secondTerms ladder) (secondVals ladder ltVal) #[] w (by decide : 0 < 2 ^ 38)
    (fun _ => rfl) (fun _ _ => by simp [natBit, ofBit]) s2C hSecondPair
  have hSecondSpecEq : 0 + shiftAddSpec (secondVals ladder ltVal) = secondVal := by
    rw [Nat.zero_add, secondVals, shiftAddSpec_range_mul ltVal ladder.step 18 _ fun r _ => by
      have hsn : natBit ladder.step r < 2 := Nat.mod_lt _ (by decide)
      rcases (show natBit ladder.step r = 0 ∨ natBit ladder.step r = 1 by omega) with hs0 | hs1
      · left; exact ⟨by simp [hs0], hs0⟩
      · right; simp [hs1], Nat.mod_eq_of_lt ladder.step_lt]
  have hSecondLen : (secondTerms ladder).length = 18 := by simp [secondTerms]
  rw [hSecondLen, hSecondSpecEq] at hSecondOutEval
  -- 54-bit ripple: req = firstVal + secondVal
  obtain ⟨hReqRows, _, _, _, hReqSumEval⟩ := nonOverflowRipple_complete 53
    (firstOut ladder) (secondOut ladder) (reqCarryOff ladder) #[] w firstVal secondVal hReqLt54
    (fun j hj => hFirstOutEval j (by omega))
    (fun j hj => hSecondOutEval j (by omega))
    (fun j hj => by
      simpa [rippleCarriesArray, hj] using sReqC j (by rw [rippleCarriesArray_size]; exact hj))
  have hReqOutEval : ∀ j < 56, evalAff (reqOut ladder j) #[] w = ofBit (natBit reqVal j == 1) := by
    intro j hj
    unfold reqOut
    split
    · rename_i h54; exact hReqSumEval j h54
    · rename_i h54
      have hbit : natBit reqVal j = 0 := by
        unfold natBit
        have hpow : 2 ^ 54 ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) (by omega)
        rw [Nat.div_eq_of_lt (by omega)]
      simp [hbit, ofBit]
  -- 56-bit non-overflowing ripple: reqVal + slackVal = escrowAmount
  have hSumEsc : reqVal + slackVal = escrowAmount := by
    have hle : reqVal ≤ escrowAmount := hReqEq ▸ h.2.2.2.2
    omega
  rw [← hReqEq] at sEscC
  obtain ⟨hEscRows, hEscZ, hEscSumB, hEscSumV, _⟩ := nonOverflowRipple_complete 55
    (reqOut ladder) slackBits (escrowCarryOff ladder) #[] w reqVal slackVal
    (by rw [hSumEsc]; exact h.2.2.2.1) hReqOutEval hSlkEval
    (fun j hj => by
      simpa [rippleCarriesArray, hj] using sEscC j (by rw [rippleCarriesArray_size]; exact hj))
  have hEscPackRow : rowHolds
      (eqRow (packLaneAff 56 (rippleSumAff (reqOut ladder) slackBits (escrowCarryOff ladder)))
        (packLaneAff 56 escrowBits)) #[] w := by
    rw [eqRow_iff, packLaneAff_eval 56 (by decide) _ #[] w hEscSumB, hEscSumV, hSumEsc, hEscPackVal]
    rfl
  refine ⟨?_, hTickPackVal⟩
  simp only [fundingRows, holds_append]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, hSideLotRows⟩, hBuyTickRows⟩,
    hLtProdRows⟩, hLtAddRows⟩, hFirstRows⟩, hSecondRows⟩, hReqRows⟩, hEscRows⟩, ?_⟩
  · exact (boolRangeRows_iff lot 31 #[] w).mpr fun j hj => by
      rw [← read_eq, hLotSeg j hj]; exact isGf192Bit_ofBit _
  · exact (boolRangeRows_iff tickBit 7 #[] w).mpr fun j hj => by
      rw [← read_eq, hTickSeg j hj]; exact isGf192Bit_ofBit _
  · exact (boolRangeRows_iff escrowBit 56 #[] w).mpr fun j hj => by
      rw [← read_eq, hEscSeg j hj]; exact isGf192Bit_ofBit _
  · exact (boolRangeRows_iff slackBit 56 #[] w).mpr fun j hj => by
      rw [← read_eq, hSlkSeg j hj]; exact isGf192Bit_ofBit _
  · simp only [Holds, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    refine ⟨(eqRow_iff ..).mpr ?_, ?_, ?_⟩
    · rw [evalAff_wire, ← read_eq]; exact hLotPackVal.trans sPack.symm
    · rw [rowHolds, evalAff_wire, evalAff_zero, ← read_eq]; exact hCapHolds
    · rw [rowHolds, evalAff_wire, evalAff_wire, evalAff_one, ← read_eq, ← read_eq]; exact hInvHolds
  · simp only [Holds, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨hEscZ, hEscPackRow⟩

/-! ## Top-level completeness, soundness and routed 128-bit RBR soundness -/

theorem clear_complete (ladder : LadderBounds) (o : PrivateLadderOrder) (h : Valid ladder o) :
    (privateLadderOrderCircuit ladder).evalClear gf192RingModel #[] (wires ladder o) = true := by
  rcases o with ⟨isSell, limitTick, lots, escrowAmount⟩
  have hReqEq : lots * (if isSell then ladder.size else ladder.base) +
      lots * (if isSell then 0 else limitTick) * ladder.step =
      requiredEscrow ladder ⟨isSell, limitTick, lots, escrowAmount⟩ := by
    unfold requiredEscrow; cases isSell <;> simp [Nat.mul_add, Nat.mul_assoc]
  suffices hMain : ∀ w : Array W,
      Segment w 0 (wires ladder ⟨isSell, limitTick, lots, escrowAmount⟩) →
      (privateLadderOrderCircuit ladder).evalClear gf192RingModel #[] w = true from
    hMain _ (Segment.refl _)
  intro w hSeg
  simp only [wires, segment_append, Array.size_append, natBitsArray_size, rippleCarriesArray_size,
    ltProdArray_size, Array.size_ofFn, List.size_toArray, List.length_cons, List.length_nil,
    ltCarries_size, firstCarries_size, secondCarries_size, Nat.zero_add] at hSeg
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨sSide, sLot⟩, sPI⟩, sTick⟩, sFlag⟩, sDem⟩, sEsc⟩, sSlk⟩,
    sSideLot⟩, sBuyT⟩, sLtP⟩, sLtC⟩, s1C⟩, s2C⟩, sReqC⟩, sEscC⟩ := hSeg
  have hSide : read w side = ofBit isSell := (sSide 0 (by simp)).trans rfl
  have hPack : read w packed = word lots := (sPI 0 (by simp)).trans rfl
  have hInv : read w inverse = gf192InvExec (word lots) := (sPI 1 (by simp)).trans rfl
  have hFlag : ∀ i < 128, read w (flag + i) = ofBit (active isSell limitTick i) := fun i hi =>
    (sFlag i (by simp [hi])).trans (by simp [hi])
  have hDem : ∀ i < 128, read w (demand + i) = word (if active isSell limitTick i then lots else 0) :=
    fun i hi => (sDem i (by simp [hi])).trans (by simp [hi, stepVector])
  obtain ⟨hf, ht⟩ := funding_complete_segments ladder w isSell limitTick lots escrowAmount h
    hSide sLot hPack hInv sTick sEsc (hReqEq ▸ sSlk) sSideLot sBuyT sLtP sLtC s1C s2C sReqC
    (hReqEq ▸ sEscC)
  apply (ProvableCircuit.evalClear_iff_rows _ _ _ _).mpr
  apply (holds_append #[] w (fundingRows ladder) stepRows).mpr
  exact ⟨hf, step_complete w isSell limitTick lots h.1 hPack ⟨hSide, ht, hFlag, hDem⟩⟩

theorem privateLadderOrderCircuit_complete (ladder : LadderBounds) (o : PrivateLadderOrder)
    (h : Valid ladder o) (roots : List (Fin Keccak.seedCard)) (count : roots.length = 26) :
    let c := privateLadderOrderCircuit ladder
    let w := wires ladder o
    c.evalClear gf192RingModel #[] w = true ∧
    ∃ π, routedProve policy 6 26 c #[] w roots = some π ∧
      routedVerify policy 6 26 c #[] π = true := by
  intro c w
  have sat := clear_complete ladder o h
  have route := route_small_hid policy rfl rfl (by decide)
  have hrc : c.rows.length < 10 ^ 4 := Nat.lt_trans (row_count_lt ladder) (by decide)
  have adm : admissible policy 6 26 c = true := by
    simp only [admissible, Bool.and_eq_true, decide_eq_true_eq, route.2.2.2]
    exact ⟨⟨⟨⟨⟨route.1, rfl⟩, by decide⟩, by decide⟩, by decide⟩, hrc⟩
  have hsz : w.size < 10 ^ 4 := by
    rw [show w = wires ladder o from rfl, wires_size]
    exact Nat.lt_trans (width_lt ladder) (by decide)
  have made : ∃ π, routedProve policy 6 26 c #[] w roots = some π := by
    rw [routedProve, ite_eq_left ⟨adm, hsz, count⟩]
    exact ⟨_, rfl⟩
  obtain ⟨π, hπ⟩ := made
  exact ⟨sat, π, hπ, routedVerify_routedProve _ _ _ _ _ _ _ _ hπ sat⟩

/-- Extracted private order matching the witness under zero-extension semantics. -/
def Extracted (ladder : LadderBounds) (w : Array W) : Prop :=
  ∃ o : PrivateLadderOrder, Valid ladder o ∧
    requiredEscrow ladder o + slackVal w = o.escrowAmount ∧
    quantity w = o.lots ∧ read w packed = word o.lots ∧
    tickVal w = o.limitTick ∧ escrowVal w = o.escrowAmount ∧
    Curve w o.isSell o.limitTick o.lots ∧
    ∀ t : Fin 128, read w (demand + t.val) = word (stepVector o t)

theorem privateLadderOrderCircuit_sound (ladder : LadderBounds) (w : Array W)
    (ok : (privateLadderOrderCircuit ladder).evalClear gf192RingModel #[] w = true) :
    Extracted ladder w := by
  obtain ⟨fh, sh⟩ := (holds_append #[] w (fundingRows ladder) stepRows).mp
    ((ProvableCircuit.evalClear_iff_rows _ _ _ _).mp ok)
  have hSide : IsGf192Bit (read w side) := ((step_iff #[] w).mp sh).1
  obtain ⟨hPos, hCap, hPack, hTickPack, hEscLt, hBal⟩ := funding_sound ladder w hSide fh
  obtain ⟨s, t, ht, curve⟩ := step_sound w (quantity w) hPack sh
  have hsEq : s = decide (read w side = gf192One) := by
    have h1 := curve.1
    cases s <;> simp [h1, ofBit, distinct.symm]
  have htEq : tickVal w = t := by
    have hPackEq : word (tickVal w) = word t := hTickPack.symm.trans curve.2.1
    have hU : (UInt64.ofNat (tickVal w)).toNat = (UInt64.ofNat t).toNat :=
      congrArg (fun x => x.w0.toNat) hPackEq
    have hTickLt64 : tickVal w < 2 ^ 64 :=
      Nat.lt_trans (bitsEvalNat_lt 7 tickBits #[] w) (by decide)
    have hTLt64 : t < 2 ^ 64 := Nat.lt_trans ht (by decide)
    rw [UInt64.toNat_ofNat_of_lt' hTickLt64, UInt64.toNat_ofNat_of_lt' hTLt64] at hU
    exact hU
  rw [← hsEq, htEq] at hBal
  let o : PrivateLadderOrder := ⟨s, t, quantity w, escrowVal w⟩
  have hReqLe : requiredEscrow ladder o ≤ o.escrowAmount := by
    dsimp only [o, requiredEscrow]; omega
  refine ⟨o, ⟨ht, hPos, hCap, hEscLt, hReqLe⟩, hBal, rfl, hPack, htEq, rfl, curve, ?_⟩
  intro i
  exact curve.2.2.2 i.val i.isLt

/-- Composed 128-bit RBR soundness at `(d = 6, reps = 26)` with empty public input `pub = #[]`. -/
theorem privateLadderOrder_routed_sound (ladder : LadderBounds) (π : KeccakProof)
    (ok : routedVerify policy 6 26 (privateLadderOrderCircuit ladder) #[] π = true) :
    let C := gf192RingModel
    let P := Keccak.params 6 26
    let c := privateLadderOrderCircuit ladder
    let fs := Keccak.challenger 6 26
    let χ := fs.batch c #[] (π.map (·.commit))
    π.length = 26 ∧ 128 ≤ 26 * (6 - 1) ∧ c.rows.length < 3500 ∧
    ∀ (k : Nat) (hk : k < π.length) (leaf : List Bool → Fin Keccak.seedCard),
      P.hashAll (committedComs P leaf) = π[k].commit.root →
      let s := sharesOf P leaf
      let d := π[k].commit.delta
      let w := opened C 6 s d
      let i := toIndex 6 (fs.pick c #[] (π.map (·.commit)) (π.map (·.response)) k)
      let bad := fun x => batchDefect C #[] c x w = C.zero
      let root := fun j => horner C (tagWord j)
        (residual C #[] c tagWord 6 s d χ π[k].response) = C.zero
      OpeningCollision P leaf π[k].opening ∨ Extracted ladder w ∨
        (bad χ ∧ ∀ xs : List W, xs.Nodup → (∀ x ∈ xs, bad x) → xs.length < c.rows.length) ∨
        (¬bad χ ∧ root i ∧ ∀ js : List (List Bool), js.Nodup →
          (∀ j ∈ js, j.length = 6) → (∀ j ∈ js, root j) → js.length ≤ 2) := by
  intro C P c fs χ
  obtain ⟨_, _, tier, _, verifyOk⟩ := routedVerify_sound _ _ _ _ _ _ ok
  obtain ⟨shape, trees⟩ := verify_sound C P fs gf192_char2 c #[] π verifyOk
  refine ⟨shape.2.2, tier, row_count_lt ladder, ?_⟩
  intro k hk leaf h s d w i bad root
  by_cases sat : c.evalClear C #[] w = true
  · exact .inr (.inl (privateLadderOrderCircuit_sound ladder w sat))
  have fail := Bool.eq_false_iff.mpr sat
  obtain ⟨batches, leaves⟩ := gf192_bad_counts c #[] 6 (by decide) s d fail
  rcases trees k hk leaf h with collision | clear | batch | residualRoot
  · exact .inl collision
  · exact (sat clear).elim
  · exact .inr (.inr (.inl ⟨batch.2, batches⟩))
  · exact .inr (.inr (.inr ⟨residualRoot.1, residualRoot.2, leaves χ _ residualRoot.1⟩))

/-! ## Proof encoding and executable audit check -/

open Aurora.Exec (ByteWriter writeU64LE writeGF192LE writeDigest384LE)

/-- Fixed-profile encoding parameterized by the ladder width. -/
def encodeProof (ladder : LadderBounds) (π : KeccakProof) : Option ByteArray := do
  let m := width ladder
  guard (π.length = 26)
  let mut w : ByteWriter := ⟨ByteArray.emptyWithCapacity (26 * (144 + 24 * m + 6 * 17))⟩
  for t in π do
    guard (t.commit.delta.size = m ∧ t.opening.coPath.length = 6)
    w := writeDigest384LE w t.commit.root
    for v in t.commit.delta do
      w := writeGF192LE w v
    w := writeGF192LE (writeGF192LE w t.response.a) t.response.b
    for (b, seed) in t.opening.coPath do
      w := ⟨w.raw.push (if b then 1 else 0)⟩
      w := (Keccak.seedWords seed).foldl writeU64LE w
    w := writeDigest384LE w t.opening.hidden
  return w.raw

set_option compiler.extract_closed false in
@[noinline] def privateLadderOrderAuditCheck (roots : List (Fin Keccak.seedCard)) : Bool := Id.run do
  let l := demoLadder
  let c := privateLadderOrderCircuit l
  let clear := c.evalClear gf192RingModel #[]
  -- Honest buy and honest sell on demoLadder = ⟨10, 2, 8⟩
  let buyOrder : PrivateLadderOrder := ⟨false, 79, 123456789, 20740745552⟩
  let sellOrder : PrivateLadderOrder := ⟨true, 79, 123456789, 987654412⟩
  let wBuy := wires l buyOrder
  let wSell := wires l sellOrder
  unless clear wBuy && clear wSell do return false
  -- Boundary ticks (0 and 127) and boundary lots (1 and 2^30)
  for sell in [false, true] do
    for t in [0, 127] do
      let oMin : PrivateLadderOrder := ⟨sell, t, 1, requiredEscrow l ⟨sell, t, 1, 0⟩⟩
      let oMax : PrivateLadderOrder := ⟨sell, t, 2 ^ 30, requiredEscrow l ⟨sell, t, 2 ^ 30, 0⟩⟩
      unless clear (wires l oMin) && clear (wires l oMax) do return false
  -- Non-sparse general ladder bounds check
  let denseLadder : LadderBounds := ⟨0x12345, 0x357, 0x2468a, by decide, by decide⟩
  let cDense := privateLadderOrderCircuit denseLadder
  let oDenseBuy : PrivateLadderOrder := ⟨false, 127, 2 ^ 30, requiredEscrow denseLadder ⟨false, 127, 2 ^ 30, 0⟩ + 77⟩
  let oDenseSell : PrivateLadderOrder := ⟨true, 0, 2 ^ 30, requiredEscrow denseLadder ⟨true, 0, 2 ^ 30, 0⟩ + 77⟩
  unless cDense.evalClear gf192RingModel #[] (wires denseLadder oDenseBuy) &&
      cDense.evalClear gf192RingModel #[] (wires denseLadder oDenseSell) do
    return false
  -- Reject underfunded buy, underfunded sell, zero lots, over-cap lots, out-of-range tick
  let underBuy : PrivateLadderOrder := ⟨false, 79, 123456789, requiredEscrow l buyOrder - 1⟩
  let underSell : PrivateLadderOrder := ⟨true, 79, 123456789, requiredEscrow l sellOrder - 1⟩
  for bad in [wires l underBuy, wires l underSell,
      wires l { buyOrder with lots := 0 },
      wires l { buyOrder with lots := 2 ^ 30 + 1 },
      wires l { buyOrder with limitTick := 128 }] do
    if clear bad then return false
  -- Reject non-monotone step curve, bad demand wire, tampered carry, tampered tick bit, tampered inverse
  for (i, x) in [(flag + 10, gf192Zero), (flag + 100, gf192One), (demand + 5, gf192Zero),
      (side, word 2), (tickBit + 0, gf192Zero), (escrowCarryOff l + 55, gf192One),
      (inverse, gf192Zero)] do
    if clear (wBuy.mapIdx fun j old => if i == j then x else old) then return false
  -- Reject modular wrap-around overflow attempt (req + (2^56 - 1) ≡ req - 1 mod 2^56)
  let reqBuy := requiredEscrow l buyOrder
  let wrapSlack := 2 ^ 56 - 1
  let wWrap := wBuy.mapIdx fun idx old =>
    if escrowBit ≤ idx && idx < escrowBit + 56 then
      ofBit (natBit (reqBuy - 1) (idx - escrowBit) == 1)
    else if slackBit ≤ idx && idx < slackBit + 56 then
      ofBit (natBit wrapSlack (idx - slackBit) == 1)
    else if escrowCarryOff l ≤ idx && idx < escrowCarryOff l + 56 then
      let j := idx - escrowCarryOff l
      ofBit (decide (reqBuy % 2 ^ (j + 1) + wrapSlack % 2 ^ (j + 1) ≥ 2 ^ (j + 1)))
    else old
  if clear wWrap then return false
  -- Full routed 128-bit proof/verify on honest buy and honest sell with pub = #[]
  let some πBuy := routedProve policy 6 26 c #[] wBuy roots | return false
  let some bytesBuy := encodeProof l πBuy | return false
  let some πSell := routedProve policy 6 26 c #[] wSell roots | return false
  let some bytesSell := encodeProof l πSell | return false
  return bytesBuy.size == 624780 && bytesSell.size == 624780 &&
    routedVerify policy 6 26 c #[] πBuy && routedVerify policy 6 26 c #[] πSell

end Aurora.Protocol.Markets.VolePrivateLadderOrderProof
end
