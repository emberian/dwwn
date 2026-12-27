module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Proof.ProvableCircuit
public import Aurora.Exec.CircuitField
public import Aurora.Exec.Workloads

/-!
# Universal Private-Witness R1CS Workloads over `GF192Word`

Upgrades the shipped workload suite (`w1`, `w2`, `w3`) from public-cell linear
checks to universal, bit-decomposed private-witness `ProvableCircuit GF192Word`
relations with mechanized soundness and completeness theorems:

1. **Characteristic-2 Integer & Bit-Packing Gadgets**:
   - `boolRow` (`w * (w + 1) = 0 ↔ w ∈ {0, 1}`, proved via `Frobenius.fixed`);
   - `packLaneAff` (linear `GF(2^64)` basis packing bijecting 64 Boolean wires
     to `laneWord u` with `bitsEvalNat 64 b = u.toNat`);
   - `rippleRows` (1-gate-per-bit ripple-carry full adder over `{0, 1} ⊂ GF(2^192)`
     proving exact `ℕ` addition with optional `carry_k = 0` overflow exclusion).
2. **`w1PrivateIsaCircuit` (Private 64-Bit RV64 Staged ISA Block)**:
   - Secret 64-bit RV64 register `r0 : UInt64` executing `XORI; ANDI; ADDI`
     against public immediates `(immXor, immAnd, immAdd)` and public output `outReg`
     (`w1PrivateIsaCircuit_sound`, `w1PrivateIsaCircuit_complete`).
3. **`w2JoinSplitCircuit` (Private `Pool5` JoinSplit Non-Overflowing Conservation)**:
   - Secret 64-bit note values `(vIn0, vIn1, vOut0, vOut1)` proved in `[0, 2^64)`
     with exact non-overflowing `ℕ` balance
     `vIn0 + vIn1 + pubDeposit = vOut0 + vOut1 + pubWithdraw + relayerFee`
     against `pubInputs[20..22]` (`w2JoinSplitCircuit_conservation_sound`,
     `w2JoinSplitCircuit_complete`). `Aurora.Exec.WorkloadStatements.w2Statement`
     binds all 23 `pubInputs` words (`root, nf0, nf1, cm0, cm1, pubDeposit,
     pubWithdraw, relayerFee`) injectively into `s.words` / `s.digest` and
     enforces authenticated `Pool5` Merkle root boundary checks in `s.shell`.
4. **`w3Mxfp4Circuit` (Private 32-Weight OCP E2M1 MXFP4 Dot-Product & Quantization)**:
   - Secret 32-element 4-bit OCP MX v1.0 §5.3.3 E2M1 weight block `wBlock`
     contracted with public activation words `(xLo, xHi)` (`unpackHalfBlock xLo xHi`),
     scaled, and proved equal to `roundEven (dot * scale) 8` via round-to-even
     remainder verification (`w3Mxfp4Circuit_dot_sound`,
     `unpackHalfBlock_packBlockHalf`, `w3Mxfp4Circuit_evalClear_all`; end-to-end
     byte-prover completeness `w3Statement_proves` in
     `Aurora.Exec.WorkloadStatements`).
-/

set_option autoImplicit false

public section

namespace Aurora.Exec.PrivateWorkloads

open Aurora.Prelude
open Aurora.Core.Syntax
open Aurora.Proof.ProvableCircuit
open Aurora.Proof.OcpMxfp4AndTopK
open Aurora.Exec.FieldsSoA
open Aurora.Exec.Circuit384

abbrev W := GF192Word

/-! ## 1. Boolean Bit Domain `{0, 1} ⊂ GF192Word` via Frobenius Period -/

@[expose] def IsGf192Bit (w : W) : Prop := w = gf192Zero ∨ w = gf192One

@[expose] def gf192BitNat (w : W) : Nat := if w = gf192One then 1 else 0

@[expose] def ofBit (b : Bool) : W := if b then gf192One else gf192Zero

@[expose] def ofBitNat (n : Nat) : W := ofBit (n % 2 == 1)

private theorem gf192One_ne_zero : gf192One ≠ gf192Zero := by
  intro h
  exact (show (1 : UInt64) ≠ 0 by decide) (congrArg GF192Word.w0 h)

@[simp] private theorem gf192_zero_ne_one : gf192Zero ≠ gf192One := gf192One_ne_zero.symm
@[simp] private theorem gf192_add_zero (x : W) : gf192AddExec x gf192Zero = x := gf192RingModel.add_zero x
@[simp] private theorem gf192_zero_add (x : W) : gf192AddExec gf192Zero x = x := gf192RingModel.zero_add x
@[simp] private theorem gf192_add_self (x : W) : gf192AddExec x x = gf192Zero := gf192RingModel.add_left_neg x
private theorem gf192_add_assoc (x y z : W) :
    gf192AddExec (gf192AddExec x y) z = gf192AddExec x (gf192AddExec y z) := gf192RingModel.add_assoc x y z
private theorem gf192_add_comm (x y : W) : gf192AddExec x y = gf192AddExec y x := gf192RingModel.add_comm x y
@[simp] private theorem gf192_mul_zero (x : W) : gf192MulExec x gf192Zero = gf192Zero := gf192RingModel.mul_zero x
@[simp] private theorem gf192_zero_mul (x : W) : gf192MulExec gf192Zero x = gf192Zero := gf192RingModel.zero_mul x
@[simp] private theorem gf192_mul_one (x : W) : gf192MulExec x gf192One = x := gf192RingModel.mul_one x
@[simp] private theorem gf192_one_mul (x : W) : gf192MulExec gf192One x = x := gf192RingModel.one_mul x
private theorem gf192_mul_assoc (x y z : W) :
    gf192MulExec (gf192MulExec x y) z = gf192MulExec x (gf192MulExec y z) := gf192RingModel.mul_assoc x y z
private theorem gf192_left_distrib (x y z : W) :
    gf192MulExec x (gf192AddExec y z) = gf192AddExec (gf192MulExec x y) (gf192MulExec x z) :=
  gf192RingModel.left_distrib x y z

theorem isGf192Bit_ofBit (b : Bool) : IsGf192Bit (ofBit b) := by
  cases b
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem gf192BitNat_ofBit (b : Bool) : gf192BitNat (ofBit b) = if b then 1 else 0 := by
  cases b with
  | false => simp [ofBit, gf192BitNat]
  | true => simp [ofBit, gf192BitNat]

theorem gf192BitNat_lt_two {w : W} : gf192BitNat w < 2 := by
  unfold gf192BitNat
  split <;> decide

theorem gf192_bool_iff (w : W) :
    gf192MulExec w (gf192AddExec w gf192One) = gf192Zero ↔ IsGf192Bit w := by
  constructor
  · intro h
    have hDist : gf192AddExec (gf192MulExec w w) w = gf192Zero := by
      simpa only [gf192_left_distrib, gf192_mul_one] using h
    have hSq : gf192SqExec w = w := by
      rw [gf192SqExec_eq_mul_self]
      have hAdd := congrArg (fun z => gf192AddExec z w) hDist
      simpa only [gf192_add_assoc, gf192_add_self, gf192_add_zero, gf192_zero_add] using hAdd
    exact Frobenius.fixed w hSq
  · intro hBit
    rcases hBit with rfl | rfl <;> simp

theorem isGf192Bit_add {a b : W} (ha : IsGf192Bit a) (hb : IsGf192Bit b) :
    IsGf192Bit (gf192AddExec a b) ∧
      gf192BitNat (gf192AddExec a b) = (gf192BitNat a + gf192BitNat b) % 2 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · simp [IsGf192Bit, gf192BitNat]
  · simp [IsGf192Bit, gf192BitNat]
  · simp [IsGf192Bit, gf192BitNat]
  · simp [IsGf192Bit, gf192BitNat]

theorem isGf192Bit_mul {a b : W} (ha : IsGf192Bit a) (hb : IsGf192Bit b) :
    IsGf192Bit (gf192MulExec a b) ∧
      gf192BitNat (gf192MulExec a b) = gf192BitNat a * gf192BitNat b := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · simp [IsGf192Bit, gf192BitNat]
  · simp [IsGf192Bit, gf192BitNat]
  · simp [IsGf192Bit, gf192BitNat]
  · simp [IsGf192Bit, gf192BitNat]

/-! ## 2. `SparseAffine` & `GateRow` Combinators over `gf192RingModel` -/

@[expose] def affZero : SparseAffine W := ⟨gf192Zero, [], []⟩
@[expose] def affOne  : SparseAffine W := ⟨gf192One, [], []⟩
@[expose] def affConst (c : W) : SparseAffine W := ⟨c, [], []⟩
@[expose] def affWire (i : Nat) : SparseAffine W := ⟨gf192Zero, [], [(i, gf192One)]⟩
@[expose] def affInput (i : Nat) : SparseAffine W := ⟨gf192Zero, [(i, gf192One)], []⟩

@[expose] def affAdd (a b : SparseAffine W) : SparseAffine W :=
  ⟨gf192AddExec a.offset b.offset, a.inputs ++ b.inputs, a.wires ++ b.wires⟩

@[expose] def affScale (c : W) (a : SparseAffine W) : SparseAffine W :=
  ⟨gf192MulExec c a.offset,
   a.inputs.map (fun t => (t.1, gf192MulExec c t.2)),
   a.wires.map (fun t => (t.1, gf192MulExec c t.2))⟩

@[expose] def evalAff (a : SparseAffine W) (pub priv : Array W) : W :=
  a.eval gf192RingModel pub priv

@[expose] def rowHolds (g : GateRow W) (pub priv : Array W) : Prop :=
  gf192MulExec (evalAff g.left pub priv) (evalAff g.right pub priv) = evalAff g.out pub priv

@[simp] theorem evalAff_zero (pub priv : Array W) : evalAff affZero pub priv = gf192Zero := rfl
@[simp] theorem evalAff_one (pub priv : Array W) : evalAff affOne pub priv = gf192One := rfl
@[simp] theorem evalAff_const (c : W) (pub priv : Array W) : evalAff (affConst c) pub priv = c := rfl

@[simp] theorem evalAff_wire (i : Nat) (pub priv : Array W) :
    evalAff (affWire i) pub priv = priv[i]?.getD gf192Zero := by
  change gf192AddExec (gf192MulExec gf192One (priv[i]?.getD gf192Zero)) gf192Zero = _
  exact (gf192RingModel.add_zero _).trans (gf192RingModel.one_mul _)

@[simp] theorem evalAff_input (i : Nat) (pub priv : Array W) :
    evalAff (affInput i) pub priv = pub[i]?.getD gf192Zero := by
  change gf192AddExec (gf192MulExec gf192One (pub[i]?.getD gf192Zero)) gf192Zero = _
  exact (gf192RingModel.add_zero _).trans (gf192RingModel.one_mul _)

private theorem foldr_add_append (xs ys : List W) :
    (xs ++ ys).foldr gf192AddExec gf192Zero =
      gf192AddExec (xs.foldr gf192AddExec gf192Zero) (ys.foldr gf192AddExec gf192Zero) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.cons_append, List.foldr_cons, List.foldr_cons, ih, ← gf192_add_assoc]

private theorem foldr_scale_bank (c : W) (bank : Array W) (ts : List (Nat × W)) :
    ((ts.map fun t => (t.1, gf192MulExec c t.2)).map (evalCoeff gf192RingModel bank)).foldr
        gf192AddExec gf192Zero =
      gf192MulExec c ((ts.map (evalCoeff gf192RingModel bank)).foldr gf192AddExec gf192Zero) := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    simp only [List.map_cons, List.foldr_cons]
    rw [ih]
    change gf192AddExec (gf192MulExec (gf192MulExec c t.2) (bank[t.1]?.getD gf192Zero)) _ =
      gf192MulExec c (gf192AddExec (gf192MulExec t.2 (bank[t.1]?.getD gf192Zero)) _)
    rw [gf192_left_distrib, gf192_mul_assoc]

@[simp] theorem evalAff_add (a b : SparseAffine W) (pub priv : Array W) :
    evalAff (affAdd a b) pub priv = gf192AddExec (evalAff a pub priv) (evalAff b pub priv) := by
  unfold evalAff affAdd
  rw [SparseAffine.eval_sum, SparseAffine.eval_sum, SparseAffine.eval_sum,
      List.map_append, List.map_append]
  dsimp only [gf192RingModel]
  rw [foldr_add_append, foldr_add_append]
  let p1 := (a.inputs.map (evalCoeff gf192RingModel pub)).foldr gf192AddExec gf192Zero
  let p2 := (b.inputs.map (evalCoeff gf192RingModel pub)).foldr gf192AddExec gf192Zero
  let w1 := (a.wires.map (evalCoeff gf192RingModel priv)).foldr gf192AddExec gf192Zero
  let w2 := (b.wires.map (evalCoeff gf192RingModel priv)).foldr gf192AddExec gf192Zero
  change gf192AddExec (gf192AddExec (gf192AddExec p1 p2) (gf192AddExec w1 w2)) (gf192AddExec a.offset b.offset) =
    gf192AddExec (gf192AddExec (gf192AddExec p1 w1) a.offset) (gf192AddExec (gf192AddExec p2 w2) b.offset)
  have hMid : gf192AddExec (gf192AddExec p1 p2) (gf192AddExec w1 w2) =
      gf192AddExec (gf192AddExec p1 w1) (gf192AddExec p2 w2) := by
    rw [gf192_add_assoc p1 p2 (gf192AddExec w1 w2), ← gf192_add_assoc p2 w1 w2, gf192_add_comm p2 w1,
        gf192_add_assoc w1 p2 w2, ← gf192_add_assoc p1 w1 (gf192AddExec p2 w2)]
  rw [hMid]
  let u1 := gf192AddExec p1 w1
  let u2 := gf192AddExec p2 w2
  rw [gf192_add_assoc u1 u2 (gf192AddExec a.offset b.offset),
      ← gf192_add_assoc u2 a.offset b.offset, gf192_add_comm u2 a.offset,
      gf192_add_assoc a.offset u2 b.offset, ← gf192_add_assoc u1 a.offset (gf192AddExec u2 b.offset)]

@[simp] theorem evalAff_scale (c : W) (a : SparseAffine W) (pub priv : Array W) :
    evalAff (affScale c a) pub priv = gf192MulExec c (evalAff a pub priv) := by
  unfold evalAff affScale
  rw [SparseAffine.eval_sum, SparseAffine.eval_sum]
  change gf192AddExec (gf192AddExec
      (((a.inputs.map fun t => (t.1, gf192MulExec c t.2)).map (evalCoeff gf192RingModel pub)).foldr
        gf192AddExec gf192Zero)
      (((a.wires.map fun t => (t.1, gf192MulExec c t.2)).map (evalCoeff gf192RingModel priv)).foldr
        gf192AddExec gf192Zero))
      (gf192MulExec c a.offset) =
    gf192MulExec c (gf192AddExec (gf192AddExec
      ((a.inputs.map (evalCoeff gf192RingModel pub)).foldr gf192AddExec gf192Zero)
      ((a.wires.map (evalCoeff gf192RingModel priv)).foldr gf192AddExec gf192Zero))
      a.offset)
  rw [foldr_scale_bank, foldr_scale_bank, ← gf192_left_distrib, ← gf192_left_distrib]

@[expose] def boolRow (i : Nat) : GateRow W :=
  ⟨affWire i, affAdd (affWire i) affOne, affZero⟩

@[expose] def eqRow (a b : SparseAffine W) : GateRow W :=
  ⟨affAdd a b, affOne, affZero⟩

@[expose] def zeroRow (a : SparseAffine W) : GateRow W :=
  ⟨a, affOne, affZero⟩

@[expose] def prodRow (a b : SparseAffine W) (dst : Nat) : GateRow W :=
  ⟨a, b, affWire dst⟩

theorem boolRow_iff (i : Nat) (pub priv : Array W) :
    rowHolds (boolRow i) pub priv ↔ IsGf192Bit (priv[i]?.getD gf192Zero) := by
  unfold rowHolds boolRow
  simp only [evalAff_wire, evalAff_add, evalAff_one, evalAff_zero]
  exact gf192_bool_iff _

private theorem gf192_add_eq_zero_iff (x y : W) :
    gf192AddExec x y = gf192Zero ↔ x = y := by
  constructor
  · intro h
    have h1 := congrArg (fun z => gf192AddExec z y) h
    simpa only [gf192_add_assoc, gf192_add_self, gf192_add_zero, gf192_zero_add] using h1
  · intro h; subst h; exact gf192_add_self x

theorem eqRow_iff (a b : SparseAffine W) (pub priv : Array W) :
    rowHolds (eqRow a b) pub priv ↔ evalAff a pub priv = evalAff b pub priv := by
  unfold rowHolds eqRow
  simp only [evalAff_add, evalAff_one, evalAff_zero, gf192_mul_one]
  exact gf192_add_eq_zero_iff _ _

theorem zeroRow_iff (a : SparseAffine W) (pub priv : Array W) :
    rowHolds (zeroRow a) pub priv ↔ evalAff a pub priv = gf192Zero := by
  unfold rowHolds zeroRow
  simp only [evalAff_one, evalAff_zero, gf192_mul_one]

theorem prodRow_iff (a b : SparseAffine W) (dst : Nat) (pub priv : Array W) :
    rowHolds (prodRow a b dst) pub priv ↔
      priv[dst]?.getD gf192Zero = gf192MulExec (evalAff a pub priv) (evalAff b pub priv) := by
  unfold rowHolds prodRow
  simp only [evalAff_wire, eq_comm]

@[expose] def boolRangeRows (off count : Nat) : List (GateRow W) :=
  (List.range count).map fun j => boolRow (off + j)

theorem boolRangeRows_iff (off count : Nat) (pub priv : Array W) :
    (∀ g ∈ boolRangeRows off count, rowHolds g pub priv) ↔
      ∀ j < count, IsGf192Bit (priv[off + j]?.getD gf192Zero) := by
  simp only [boolRangeRows, List.forall_mem_map, List.mem_range, boolRow_iff]

/-! ## 3. Binary Value Evaluation & `GF(2^64)` `laneWord` Packing Bijection -/

@[expose] def bitsEvalNat : Nat → (Nat → SparseAffine W) → Array W → Array W → Nat
  | 0, _, _, _ => 0
  | k + 1, b, pub, priv =>
    bitsEvalNat k b pub priv + 2 ^ k * gf192BitNat (evalAff (b k) pub priv)

theorem bitsEvalNat_lt :
    ∀ (k : Nat) (b : Nat → SparseAffine W) (pub priv : Array W),
      bitsEvalNat k b pub priv < 2 ^ k
  | 0, _, _, _ => by simp [bitsEvalNat]
  | k + 1, b, pub, priv => by
    unfold bitsEvalNat
    have ih := bitsEvalNat_lt k b pub priv
    have hb : gf192BitNat (evalAff (b k) pub priv) ≤ 1 := by
      have := gf192BitNat_lt_two (w := evalAff (b k) pub priv); omega
    have hmul : 2 ^ k * gf192BitNat (evalAff (b k) pub priv) ≤ 2 ^ k * 1 :=
      Nat.mul_le_mul_left (2 ^ k) hb
    rw [Nat.pow_succ]
    omega

theorem bitsEvalNat_congr {k : Nat} {b₁ b₂ : Nat → SparseAffine W} {pub priv : Array W}
    (h : ∀ j < k, evalAff (b₁ j) pub priv = evalAff (b₂ j) pub priv) :
    bitsEvalNat k b₁ pub priv = bitsEvalNat k b₂ pub priv := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [bitsEvalNat]
    rw [ih (fun j hj => h j (Nat.lt_succ_of_lt hj)), h k (Nat.lt_succ_self k)]

@[expose] def packLaneAff : Nat → (Nat → SparseAffine W) → SparseAffine W
  | 0, _ => affZero
  | k + 1, b => affAdd (affScale (laneWord (UInt64.ofNat (2 ^ k))) (b k)) (packLaneAff k b)

private theorem nat_xor_two_pow_add : ∀ (k lo : Nat), lo < 2 ^ k → ((2 ^ k) ^^^ lo) = 2 ^ k + lo
  | 0, lo, h => by
    have h0 : lo = 0 := by omega
    subst h0; rfl
  | k + 1, lo, h => by
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
    have hdiv : ((2 ^ (k + 1)) ^^^ lo) / 2 = (2 ^ k) ^^^ (lo / 2) := by
      rw [Nat.xor_div_two, hpow, Nat.mul_div_right _ (by decide)]
    have hmod : ((2 ^ (k + 1)) ^^^ lo) % 2 = lo % 2 := by
      rw [Nat.xor_mod_two_pow (n := 1), hpow, Nat.pow_one, Nat.mul_mod_right]
      rcases Nat.mod_two_eq_zero_or_one lo with h0 | h1
      · rw [h0]; rfl
      · rw [h1]; rfl
    have ih := nat_xor_two_pow_add k (lo / 2) (by omega)
    have hre := (Nat.div_add_mod ((2 ^ (k + 1)) ^^^ lo) 2).symm
    have hlo := (Nat.div_add_mod lo 2).symm
    omega

private theorem uint64_xor_two_pow_add (k lo : Nat) (hk : k < 64) (hlo : lo < 2 ^ k) :
    (UInt64.ofNat (2 ^ k) ^^^ UInt64.ofNat lo) = UInt64.ofNat (2 ^ k + lo) := by
  have hk2 : 2 ^ k < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) hk
  have hsum : 2 ^ k + lo < 2 ^ 64 := by
    have : 2 ^ k + 2 ^ k ≤ 2 ^ 64 := by
      have : 2 ^ (k + 1) ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) hk
      rw [Nat.pow_succ] at this; omega
    omega
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  change ((UInt64.ofNat (2 ^ k)).toBitVec ^^^ (UInt64.ofNat lo).toBitVec).toNat =
    (UInt64.ofNat (2 ^ k + lo)).toBitVec.toNat
  rw [BitVec.toNat_xor]
  change (UInt64.ofNat (2 ^ k)).toNat ^^^ (UInt64.ofNat lo).toNat =
    (UInt64.ofNat (2 ^ k + lo)).toNat
  rw [UInt64.toNat_ofNat_of_lt' hk2, UInt64.toNat_ofNat_of_lt' (Nat.lt_trans hlo hk2),
      UInt64.toNat_ofNat_of_lt' hsum]
  exact nat_xor_two_pow_add k lo hlo

theorem packLaneAff_eval :
    ∀ (k : Nat), k ≤ 64 →
      ∀ (b : Nat → SparseAffine W) (pub priv : Array W),
        (∀ j < k, IsGf192Bit (evalAff (b j) pub priv)) →
        evalAff (packLaneAff k b) pub priv = laneWord (UInt64.ofNat (bitsEvalNat k b pub priv))
  | 0, _, _, _, _, _ => rfl
  | k + 1, hk, b, pub, priv, hBits => by
    unfold packLaneAff bitsEvalNat
    rw [evalAff_add, evalAff_scale,
        packLaneAff_eval k (Nat.le_of_succ_le hk) b pub priv
          (fun j hj => hBits j (Nat.lt_succ_of_lt hj))]
    have hBitK := hBits k (Nat.lt_succ_self k)
    have hLo := bitsEvalNat_lt k b pub priv
    rcases hBitK with h0 | h1
    · rw [h0, gf192_mul_zero, gf192_zero_add]
      simp [gf192BitNat]
    · rw [h1, gf192_mul_one]
      simp only [gf192BitNat, ↓reduceIte, Nat.mul_one]
      have hLaneXor : gf192AddExec (laneWord (UInt64.ofNat (2 ^ k)))
          (laneWord (UInt64.ofNat (bitsEvalNat k b pub priv))) =
          laneWord (UInt64.ofNat (2 ^ k) ^^^ UInt64.ofNat (bitsEvalNat k b pub priv)) := by
        simp [gf192AddExec, laneWord]
      rw [hLaneXor, uint64_xor_two_pow_add k (bitsEvalNat k b pub priv) hk hLo, Nat.add_comm]

theorem packLaneAff_eq_laneWord_iff (k : Nat) (hk : k ≤ 64)
    (b : Nat → SparseAffine W) (pub priv : Array W) (u : UInt64)
    (hBits : ∀ j < k, IsGf192Bit (evalAff (b j) pub priv))
    (_hu : u.toNat < 2 ^ k) :
    evalAff (packLaneAff k b) pub priv = laneWord u ↔
      bitsEvalNat k b pub priv = u.toNat := by
  rw [packLaneAff_eval k hk b pub priv hBits]
  have hLt64 : bitsEvalNat k b pub priv < 2 ^ 64 :=
    Nat.lt_of_lt_of_le (bitsEvalNat_lt k b pub priv) (Nat.pow_le_pow_right (by decide) hk)
  constructor
  · intro hEq
    have hW0 : UInt64.ofNat (bitsEvalNat k b pub priv) = u := congrArg GF192Word.w0 hEq
    have hNat := congrArg UInt64.toNat hW0
    rwa [UInt64.toNat_ofNat_of_lt' hLt64] at hNat
  · intro hNat
    have hU : UInt64.ofNat (bitsEvalNat k b pub priv) = u := by
      rw [hNat, UInt64.ofNat_toNat]
    rw [hU]

/-! ## 4. Exact 1-Gate-Per-Bit Ripple-Carry Full Adder over `{0, 1} ⊂ GF192Word` -/

@[expose] def rippleCarryAff (cOff : Nat) : Nat → SparseAffine W
  | 0 => affZero
  | j + 1 => affWire (cOff + j)

@[expose] def rippleSumAff (u v : Nat → SparseAffine W) (cOff j : Nat) : SparseAffine W :=
  affAdd (affAdd (u j) (v j)) (rippleCarryAff cOff j)

@[expose] def rippleStepRow (u v : Nat → SparseAffine W) (cOff j : Nat) : GateRow W :=
  let cj := rippleCarryAff cOff j
  let cj1 := rippleCarryAff cOff (j + 1)
  ⟨affAdd (u j) cj, affAdd (v j) cj, affAdd cj1 cj⟩

@[expose] def rippleRows (k : Nat) (u v : Nat → SparseAffine W) (cOff : Nat) : List (GateRow W) :=
  (List.range k).map (rippleStepRow u v cOff)

private theorem full_adder_step {u v c cNext : W}
    (hu : IsGf192Bit u) (hv : IsGf192Bit v) (hc : IsGf192Bit c)
    (hGate : gf192MulExec (gf192AddExec u c) (gf192AddExec v c) = gf192AddExec cNext c) :
    let s := gf192AddExec (gf192AddExec u v) c
    IsGf192Bit cNext ∧ IsGf192Bit s ∧
      gf192BitNat u + gf192BitNat v + gf192BitNat c =
        gf192BitNat s + 2 * gf192BitNat cNext := by
  have hNextEq : cNext = gf192AddExec (gf192MulExec (gf192AddExec u c) (gf192AddExec v c)) c := by
    have h1 := congrArg (fun z => gf192AddExec z c) hGate.symm
    simpa only [gf192_add_assoc, gf192_add_self, gf192_add_zero] using h1
  subst hNextEq
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> rcases hc with rfl | rfl
  all_goals
    simp [IsGf192Bit, gf192BitNat]

theorem rippleRows_sound (k : Nat) (u v : Nat → SparseAffine W) (cOff : Nat)
    (pub priv : Array W)
    (hRows : ∀ g ∈ rippleRows k u v cOff, rowHolds g pub priv)
    (hu : ∀ j < k, IsGf192Bit (evalAff (u j) pub priv))
    (hv : ∀ j < k, IsGf192Bit (evalAff (v j) pub priv)) :
    (∀ j ≤ k, IsGf192Bit (evalAff (rippleCarryAff cOff j) pub priv)) ∧
    (∀ j < k, IsGf192Bit (evalAff (rippleSumAff u v cOff j) pub priv)) ∧
    bitsEvalNat k u pub priv + bitsEvalNat k v pub priv =
      bitsEvalNat k (rippleSumAff u v cOff) pub priv +
        2 ^ k * gf192BitNat (evalAff (rippleCarryAff cOff k) pub priv) := by
  induction k with
  | zero =>
    refine ⟨?_, ?_, ?_⟩
    · intro j hj
      have : j = 0 := by omega
      subst this; exact Or.inl rfl
    · intro j hj; omega
    · simp [bitsEvalNat, rippleCarryAff, gf192BitNat, gf192One_ne_zero.symm]
  | succ k ih =>
    have hSubRows : ∀ g ∈ rippleRows k u v cOff, rowHolds g pub priv := by
      intro g hg
      simp only [rippleRows, List.mem_map, List.mem_range] at hg ⊢
      obtain ⟨j, hj, rfl⟩ := hg
      exact hRows _ (List.mem_map.mpr ⟨j, List.mem_range.mpr (Nat.lt_succ_of_lt hj), rfl⟩)
    obtain ⟨hCarries, hSums, hEq⟩ := ih hSubRows
      (fun j hj => hu j (Nat.lt_succ_of_lt hj))
      (fun j hj => hv j (Nat.lt_succ_of_lt hj))
    have hRowK : rowHolds (rippleStepRow u v cOff k) pub priv :=
      hRows _ (List.mem_map.mpr ⟨k, List.mem_range.mpr (Nat.lt_succ_self k), rfl⟩)
    unfold rowHolds rippleStepRow at hRowK
    simp only [evalAff_add] at hRowK
    obtain ⟨hCk1, hSk, hStepNat⟩ := full_adder_step
      (hu k (Nat.lt_succ_self k))
      (hv k (Nat.lt_succ_self k))
      (hCarries k (Nat.le_refl k))
      hRowK
    have hSkBit : IsGf192Bit (evalAff (rippleSumAff u v cOff k) pub priv) := by
      simpa only [rippleSumAff, evalAff_add] using hSk
    refine ⟨?_, ?_, ?_⟩
    · intro j hj
      rcases Nat.lt_or_eq_of_le hj with hlt | rfl
      · exact hCarries j (Nat.le_of_lt_succ hlt)
      · exact hCk1
    · intro j hj
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | rfl
      · exact hSums j hlt
      · exact hSkBit
    · simp only [bitsEvalNat, rippleSumAff, evalAff_add]
      have hPow : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ _ _
      rw [hPow]
      have hMulStep := congrArg (fun n => 2 ^ k * n) hStepNat
      simp only [Nat.mul_add, ← Nat.mul_assoc] at hMulStep
      have hComm : 2 ^ k * 2 * gf192BitNat (evalAff (rippleCarryAff cOff (k + 1)) pub priv) =
          2 ^ k * gf192BitNat (evalAff (rippleCarryAff cOff (k + 1)) pub priv) * 2 := by
        rw [Nat.mul_assoc, Nat.mul_comm 2 _, ← Nat.mul_assoc]
      omega

/-! ## 5. Witness Bit & Ripple Builders + Completeness Lemmas -/

@[expose] def natBit (n j : Nat) : Nat := (n / 2 ^ j) % 2

@[expose] def natBitsArray (k n : Nat) : Array W :=
  Array.ofFn fun j : Fin k => ofBit (natBit n j.val == 1)

private theorem mod_pow_succ_step (n k : Nat) :
    n % (2 ^ k * 2) = n % 2 ^ k + 2 ^ k * ((n / 2 ^ k) % 2) := by
  let q1 := n / 2 ^ k
  let r1 := n % 2 ^ k
  let q2 := q1 / 2
  let b := q1 % 2
  have h1 : 2 ^ k * q1 + r1 = n := Nat.div_add_mod n (2 ^ k)
  have h2 : 2 * q2 + b = q1 := Nat.div_add_mod q1 2
  have hLt1 : r1 < 2 ^ k := Nat.mod_lt n (Nat.pow_pos (by decide))
  have hLt2 : b < 2 := Nat.mod_lt q1 (by decide)
  have hDecomp : n = (r1 + 2 ^ k * b) + (2 ^ k * 2) * q2 := by
    calc n = 2 ^ k * q1 + r1 := h1.symm
      _ = 2 ^ k * (2 * q2 + b) + r1 := by rw [← h2]
      _ = 2 ^ k * (2 * q2) + 2 ^ k * b + r1 := by rw [Nat.mul_add]
      _ = (2 ^ k * 2) * q2 + 2 ^ k * b + r1 := by rw [← Nat.mul_assoc]
      _ = (r1 + 2 ^ k * b) + (2 ^ k * 2) * q2 := by omega
  have hBound : r1 + 2 ^ k * b < 2 ^ k * 2 := by
    rcases (show b = 0 ∨ b = 1 by omega) with hb | hb <;> rw [hb] <;> omega
  change n % (2 ^ k * 2) = r1 + 2 ^ k * b
  conv => lhs; rw [hDecomp]
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hBound]

private theorem natBits_reconstruct :
    ∀ (k n : Nat),
      (List.range k).foldl (fun acc j => acc + 2 ^ j * natBit n j) 0 = n % 2 ^ k
  | 0, n => by simp [Nat.mod_one]
  | k + 1, n => by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        natBits_reconstruct k n, Nat.pow_succ]
    exact (mod_pow_succ_step n k).symm

theorem bitsEvalNat_of_natBit (k n off : Nat) (pub priv : Array W)
    (hPriv : ∀ j < k, priv[off + j]?.getD gf192Zero = ofBit (natBit n j == 1)) :
    bitsEvalNat k (fun j => affWire (off + j)) pub priv = n % 2 ^ k := by
  have hStep : ∀ m ≤ k,
      bitsEvalNat m (fun j => affWire (off + j)) pub priv =
        (List.range m).foldl (fun acc j => acc + 2 ^ j * natBit n j) 0 := by
    intro m hm
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [bitsEvalNat, ih (Nat.le_of_succ_le hm), List.range_succ, List.foldl_append,
          List.foldl_cons, List.foldl_nil, evalAff_wire, hPriv m hm, gf192BitNat_ofBit]
      have hMod : natBit n m < 2 := Nat.mod_lt _ (by decide)
      have hIf : (if (natBit n m == 1) = true then 1 else 0) = natBit n m := by
        rcases (show natBit n m = 0 ∨ natBit n m = 1 by omega) with h | h <;> simp [h]
      rw [hIf]
  rw [hStep k (Nat.le_refl k), natBits_reconstruct k n]

@[expose] def rippleCarriesArray (k uVal vVal : Nat) : Array W :=
  Array.ofFn fun j : Fin k =>
    let mask := 2 ^ (j.val + 1)
    ofBit (decide (uVal % mask + vVal % mask ≥ mask))

theorem rippleStepRow_complete_of_vals (k : Nat) (u v : Nat → SparseAffine W) (cOff : Nat)
    (pub priv : Array W) (uVal vVal : Nat)
    (hu : ∀ j < k, evalAff (u j) pub priv = ofBit (natBit uVal j == 1))
    (hv : ∀ j < k, evalAff (v j) pub priv = ofBit (natBit vVal j == 1))
    (hc : ∀ j < k, priv[cOff + j]?.getD gf192Zero =
      ofBit (decide (uVal % 2 ^ (j + 1) + vVal % 2 ^ (j + 1) ≥ 2 ^ (j + 1)))) :
    ∀ g ∈ rippleRows k u v cOff, rowHolds g pub priv := by
  simp only [rippleRows, List.forall_mem_map, List.mem_range]
  intro j hj
  unfold rowHolds rippleStepRow
  simp only [evalAff_add]
  have huJ := hu j hj
  have hvJ := hv j hj
  have hcNext : evalAff (rippleCarryAff cOff (j + 1)) pub priv =
      ofBit (decide (uVal % 2 ^ (j + 1) + vVal % 2 ^ (j + 1) ≥ 2 ^ (j + 1))) := by
    simp [rippleCarryAff, hc j hj]
  have hcCur : evalAff (rippleCarryAff cOff j) pub priv =
      ofBit (decide (uVal % 2 ^ j + vVal % 2 ^ j ≥ 2 ^ j)) := by
    cases j with
    | zero => simp [rippleCarryAff, ofBit, Nat.mod_one]
    | succ j' => simp [rippleCarryAff, hc j' (Nat.lt_of_succ_lt hj)]
  rw [huJ, hvJ, hcCur, hcNext]
  let uj := natBit uVal j
  let vj := natBit vVal j
  let cj : Bool := decide (uVal % 2 ^ j + vVal % 2 ^ j ≥ 2 ^ j)
  let cj1 : Bool := decide (uVal % 2 ^ (j + 1) + vVal % 2 ^ (j + 1) ≥ 2 ^ (j + 1))
  have hUj : uj = 0 ∨ uj = 1 := by unfold uj natBit; omega
  have hVj : vj = 0 ∨ vj = 1 := by unfold vj natBit; omega
  have hCarryArith : cj1 = decide (uj + vj + (if cj then 1 else 0) ≥ 2) := by
    have hPow : 2 ^ (j + 1) = 2 ^ j * 2 := Nat.pow_succ _ _
    have hU : uVal % (2 ^ j * 2) = uVal % 2 ^ j + 2 ^ j * uj := mod_pow_succ_step uVal j
    have hV : vVal % (2 ^ j * 2) = vVal % 2 ^ j + 2 ^ j * vj := mod_pow_succ_step vVal j
    dsimp only [cj1, cj]
    rw [hPow, hU, hV]
    have hULt : uVal % 2 ^ j < 2 ^ j := Nat.mod_lt _ (Nat.pow_pos (by decide))
    have hVLt : vVal % 2 ^ j < 2 ^ j := Nat.mod_lt _ (Nat.pow_pos (by decide))
    rcases hUj with hU | hU <;> rcases hVj with hV | hV <;>
      by_cases hC : uVal % 2 ^ j + vVal % 2 ^ j ≥ 2 ^ j <;>
      simp [hU, hV, hC] <;> omega
  change gf192MulExec (gf192AddExec (ofBit (uj == 1)) (ofBit cj))
      (gf192AddExec (ofBit (vj == 1)) (ofBit cj)) =
    gf192AddExec (ofBit cj1) (ofBit cj)
  rw [hCarryArith]
  rcases hUj with hU | hU <;> rcases hVj with hV | hV <;> cases cj <;>
    simp [hU, hV, ofBit]

/-! ## 6. Workload 1 (`w1PrivateIsaCircuit`): Private 64-Bit RV64 `XORI; ANDI; ADDI` -/

/-- Universal 384-wire private RV64 staged ISA block circuit:
- `0..63`: private initial RV64 register `r0` bits
- `64..127`: `immXor` bits unpacked from `pubInputs[0]`
- `128..191`: `immAnd` bits unpacked from `pubInputs[1]`
- `192..255`: `immAdd` bits unpacked from `pubInputs[2]`
- `256..319`: `(r0 ^^^ immXor) &&& immAnd` bitwise product wires
- `320..383`: 64-bit ripple-carry full-adder wires for `+ immAdd` mod `2^64`,
  packed and checked against `pubInputs[3] = outReg`. -/
@[expose] def w1NumWires : Nat := 384

@[expose] def w1AndRows : List (GateRow W) :=
  (List.range 64).map fun j =>
    prodRow (affAdd (affWire j) (affWire (64 + j))) (affWire (128 + j)) (256 + j)

@[expose] def w1PrivateIsaCircuit : ProvableCircuit W where
  numInputs := 4
  rows :=
    boolRangeRows 0 256 ++
    [eqRow (packLaneAff 64 (fun j => affWire (64 + j))) (affInput 0),
     eqRow (packLaneAff 64 (fun j => affWire (128 + j))) (affInput 1),
     eqRow (packLaneAff 64 (fun j => affWire (192 + j))) (affInput 2)] ++
    w1AndRows ++
    rippleRows 64 (fun j => affWire (256 + j)) (fun j => affWire (192 + j)) 320 ++
    [eqRow (packLaneAff 64 (rippleSumAff (fun j => affWire (256 + j)) (fun j => affWire (192 + j)) 320))
           (affInput 3)]

@[expose] def w1PubInputs (immXor immAnd immAdd outReg : UInt64) : Array W :=
  #[laneWord immXor, laneWord immAnd, laneWord immAdd, laneWord outReg]

@[expose] def w1BuildPrivWires (r0 immXor immAnd immAdd : UInt64) : Array W :=
  let masked := (r0 ^^^ immXor) &&& immAnd
  natBitsArray 64 r0.toNat ++
  natBitsArray 64 immXor.toNat ++
  natBitsArray 64 immAnd.toNat ++
  natBitsArray 64 immAdd.toNat ++
  natBitsArray 64 masked.toNat ++
  rippleCarriesArray 64 masked.toNat immAdd.toNat

theorem w1BuildPrivWires_size (r0 immXor immAnd immAdd : UInt64) :
    (w1BuildPrivWires r0 immXor immAnd immAdd).size = w1NumWires := by
  simp [w1BuildPrivWires, natBitsArray, rippleCarriesArray, w1NumWires]

private theorem nat_and_div_pow : ∀ (k a b : Nat), (a &&& b) / 2 ^ k = (a / 2 ^ k) &&& (b / 2 ^ k)
  | 0, _, _ => by simp
  | k + 1, a, b => by
    rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
        nat_and_div_pow k a b, Nat.and_div_two]

private theorem nat_xor_div_pow : ∀ (k a b : Nat), (a ^^^ b) / 2 ^ k = (a / 2 ^ k) ^^^ (b / 2 ^ k)
  | 0, _, _ => by simp
  | k + 1, a, b => by
    rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
        nat_xor_div_pow k a b, Nat.xor_div_two]

private theorem bits_xor_and_reconstruct :
    ∀ (k r x m : Nat),
      (List.range k).foldl
          (fun acc j => acc + 2 ^ j * (((natBit r j + natBit x j) % 2) * natBit m j)) 0 =
        ((r ^^^ x) &&& m) % 2 ^ k
  | 0, _, _, _ => by simp [Nat.mod_one]
  | k + 1, r, x, m => by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        bits_xor_and_reconstruct k r x m]
    let v := (r ^^^ x) &&& m
    have hvBit : ((natBit r k + natBit x k) % 2) * natBit m k = natBit v k := by
      dsimp only [v, natBit]
      rw [nat_and_div_pow k (r ^^^ x) m, nat_xor_div_pow k r x,
          Nat.and_mod_two_pow (n := 1), Nat.xor_mod_two_pow (n := 1), Nat.pow_one]
      rcases Nat.mod_two_eq_zero_or_one (r / 2 ^ k) with hR | hR <;>
        rcases Nat.mod_two_eq_zero_or_one (x / 2 ^ k) with hX | hX <;>
        rcases Nat.mod_two_eq_zero_or_one (m / 2 ^ k) with hM | hM <;>
        simp [hR, hX, hM]
    rw [hvBit, Nat.pow_succ]
    exact (mod_pow_succ_step v k).symm

/-- **Universal Soundness of `w1PrivateIsaCircuit`**:
Every satisfying witness `priv` for ANY public tuple `(immXor, immAnd, immAdd, outReg)`
extracts a genuine 64-bit RV64 register `r0 : UInt64` whose staged RV64 execution
`((r0 ^^^ immXor) &&& immAnd) + immAdd` equals `outReg`. -/
theorem w1PrivateIsaCircuit_sound (immXor immAnd immAdd outReg : UInt64) (priv : Array W)
    (hClear : w1PrivateIsaCircuit.evalClear gf192RingModel
      (w1PubInputs immXor immAnd immAdd outReg) priv = true) :
    let pub := w1PubInputs immXor immAnd immAdd outReg
    let r0 : UInt64 := UInt64.ofNat (bitsEvalNat 64 (fun j => affWire j) pub priv)
    (((r0 ^^^ immXor) &&& immAnd) + immAdd) = outReg := by
  intro pub r0
  rw [ProvableCircuit.evalClear_iff_rows] at hClear
  have hRows : ∀ g ∈ w1PrivateIsaCircuit.rows, rowHolds g pub priv := hClear
  have hBools : ∀ j < 256, IsGf192Bit (priv[j]?.getD gf192Zero) := by
    have hSub : ∀ g ∈ boolRangeRows 0 256, rowHolds g pub priv := fun g hg =>
      hRows g (by simp [w1PrivateIsaCircuit, hg])
    simpa [Nat.zero_add] using (boolRangeRows_iff 0 256 pub priv).mp hSub
  have hEq0 : rowHolds (eqRow (packLaneAff 64 (fun j => affWire (64 + j))) (affInput 0)) pub priv :=
    hRows _ (by simp [w1PrivateIsaCircuit])
  have hEq1 : rowHolds (eqRow (packLaneAff 64 (fun j => affWire (128 + j))) (affInput 1)) pub priv :=
    hRows _ (by simp [w1PrivateIsaCircuit])
  have hEq2 : rowHolds (eqRow (packLaneAff 64 (fun j => affWire (192 + j))) (affInput 2)) pub priv :=
    hRows _ (by simp [w1PrivateIsaCircuit])
  have hEq3 : rowHolds
      (eqRow (packLaneAff 64 (rippleSumAff (fun j => affWire (256 + j)) (fun j => affWire (192 + j)) 320))
             (affInput 3)) pub priv :=
    hRows _ (by simp [w1PrivateIsaCircuit])
  have hImm0Nat : bitsEvalNat 64 (fun j => affWire (64 + j)) pub priv = immXor.toNat := by
    rw [eqRow_iff, evalAff_input] at hEq0
    exact (packLaneAff_eq_laneWord_iff 64 (by decide) _ pub priv immXor
      (fun j hj => by simpa using hBools (64 + j) (by omega)) immXor.toNat_lt).mp hEq0
  have hImm1Nat : bitsEvalNat 64 (fun j => affWire (128 + j)) pub priv = immAnd.toNat := by
    rw [eqRow_iff, evalAff_input] at hEq1
    exact (packLaneAff_eq_laneWord_iff 64 (by decide) _ pub priv immAnd
      (fun j hj => by simpa using hBools (128 + j) (by omega)) immAnd.toNat_lt).mp hEq1
  have hImm2Nat : bitsEvalNat 64 (fun j => affWire (192 + j)) pub priv = immAdd.toNat := by
    rw [eqRow_iff, evalAff_input] at hEq2
    exact (packLaneAff_eq_laneWord_iff 64 (by decide) _ pub priv immAdd
      (fun j hj => by simpa using hBools (192 + j) (by omega)) immAdd.toNat_lt).mp hEq2
  have hAndAll : ∀ j < 64,
      IsGf192Bit (priv[256 + j]?.getD gf192Zero) ∧
      gf192BitNat (priv[256 + j]?.getD gf192Zero) =
        ((gf192BitNat (priv[j]?.getD gf192Zero) +
          gf192BitNat (priv[64 + j]?.getD gf192Zero)) % 2) *
          gf192BitNat (priv[128 + j]?.getD gf192Zero) := by
    intro j hj
    have hG : rowHolds (prodRow (affAdd (affWire j) (affWire (64 + j))) (affWire (128 + j)) (256 + j)) pub priv :=
      hRows _ (by
        simp only [w1PrivateIsaCircuit, List.mem_append]
        left; left; right; exact List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)
    rw [prodRow_iff, evalAff_add, evalAff_wire, evalAff_wire, evalAff_wire] at hG
    rw [hG]
    obtain ⟨hAddB, hAddN⟩ := isGf192Bit_add (hBools j (by omega)) (hBools (64 + j) (by omega))
    obtain ⟨hMulB, hMulN⟩ := isGf192Bit_mul hAddB (hBools (128 + j) (by omega))
    exact ⟨hMulB, hMulN.trans (by rw [hAddN])⟩
  -- Each bit wire `off + j` matches `natBit (bitsEvalNat 64 ...) j`
  have hBitExtract : ∀ (off : Nat),
      (∀ j < 64, IsGf192Bit (priv[off + j]?.getD gf192Zero)) →
      ∀ j < 64, gf192BitNat (priv[off + j]?.getD gf192Zero) =
        natBit (bitsEvalNat 64 (fun i => affWire (off + i)) pub priv) j := by
    intro off _ j hj
    have hSplit : ∀ m, j < m →
        (bitsEvalNat m (fun i => affWire (off + i)) pub priv / 2 ^ j) % 2 =
          gf192BitNat (priv[off + j]?.getD gf192Zero) := by
      intro m hm
      induction m with
      | zero => omega
      | succ m ih =>
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hm) with hlt | rfl
        · unfold bitsEvalNat
          have hPow : 2 ^ m = 2 ^ j * 2 ^ (m - j) := by
            rw [← Nat.pow_add, show j + (m - j) = m by omega]
          have hEven : 2 ∣ 2 ^ (m - j) := by
            have : m - j = (m - j - 1) + 1 := by omega
            rw [this, Nat.pow_succ]; exact ⟨2 ^ (m - j - 1), Nat.mul_comm _ _⟩
          obtain ⟨q, hq⟩ := hEven
          have hTerm : 2 ^ m * gf192BitNat (evalAff (affWire (off + m)) pub priv) =
              2 ^ j * (2 * (q * gf192BitNat (evalAff (affWire (off + m)) pub priv))) := by
            rw [hPow, hq, Nat.mul_assoc, Nat.mul_assoc]
          rw [hTerm, Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)), Nat.add_mul_mod_self_left]
          exact ih hlt
        · unfold bitsEvalNat
          have hLo := bitsEvalNat_lt j (fun i => affWire (off + i)) pub priv
          rw [Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)),
              Nat.div_eq_of_lt hLo, Nat.zero_add, evalAff_wire]
          have hB := gf192BitNat_lt_two (w := priv[off + j]?.getD gf192Zero)
          exact Nat.mod_eq_of_lt hB
    exact (hSplit 64 hj).symm
  have hAndEval : bitsEvalNat 64 (fun j => affWire (256 + j)) pub priv =
      ((r0 ^^^ immXor) &&& immAnd).toNat := by
    have hR0Nat : r0.toNat = bitsEvalNat 64 (fun j => affWire j) pub priv :=
      UInt64.toNat_ofNat_of_lt' (bitsEvalNat_lt 64 _ pub priv)
    have hFoldEq : ∀ m ≤ 64,
        bitsEvalNat m (fun j => affWire (256 + j)) pub priv =
          (List.range m).foldl
            (fun acc j => acc + 2 ^ j * (((natBit r0.toNat j + natBit immXor.toNat j) % 2) * natBit immAnd.toNat j)) 0 := by
      intro m hm
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [bitsEvalNat, ih (Nat.le_of_succ_le hm), List.range_succ, List.foldl_append,
            List.foldl_cons, List.foldl_nil, evalAff_wire, (hAndAll m hm).2]
        have b0 := hBitExtract 0 (fun i hi => by simpa using hBools i (by omega)) m hm
        have b1 := hBitExtract 64 (fun i hi => by simpa using hBools (64 + i) (by omega)) m hm
        have b2 := hBitExtract 128 (fun i hi => by simpa using hBools (128 + i) (by omega)) m hm
        simp only [Nat.zero_add] at b0
        rw [b0, b1, b2, ← hR0Nat, hImm0Nat, hImm1Nat]
    rw [hFoldEq 64 (Nat.le_refl 64), bits_xor_and_reconstruct 64 r0.toNat immXor.toNat immAnd.toNat]
    have hV : ((r0 ^^^ immXor) &&& immAnd).toNat = (r0.toNat ^^^ immXor.toNat) &&& immAnd.toNat := by
      change (((r0.toBitVec ^^^ immXor.toBitVec) &&& immAnd.toBitVec)).toNat = _
      rw [BitVec.toNat_and, BitVec.toNat_xor]
      rfl
    rw [← hV, Nat.mod_eq_of_lt ((r0 ^^^ immXor) &&& immAnd).toNat_lt]
  have hRippleSub : ∀ g ∈ rippleRows 64 (fun j => affWire (256 + j)) (fun j => affWire (192 + j)) 320,
      rowHolds g pub priv := fun g hg =>
    hRows g (by simp [w1PrivateIsaCircuit, hg])
  obtain ⟨_, hSumBits, hRippleEq⟩ := rippleRows_sound 64
    (fun j => affWire (256 + j)) (fun j => affWire (192 + j)) 320 pub priv hRippleSub
    (fun j hj => by simpa using (hAndAll j hj).1)
    (fun j hj => by simpa using hBools (192 + j) (by omega))
  rw [eqRow_iff, evalAff_input] at hEq3
  have hOutNat : bitsEvalNat 64 (rippleSumAff (fun j => affWire (256 + j)) (fun j => affWire (192 + j)) 320) pub priv =
      outReg.toNat :=
    (packLaneAff_eq_laneWord_iff 64 (by decide) _ pub priv outReg hSumBits outReg.toNat_lt).mp hEq3
  rw [hAndEval, hImm2Nat, hOutNat] at hRippleEq
  have hMod : (((r0 ^^^ immXor) &&& immAnd).toNat + immAdd.toNat) % 2 ^ 64 = outReg.toNat := by
    rw [hRippleEq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt outReg.toNat_lt]
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  simpa [UInt64.toNat_add] using hMod

/-! ### Fixed-Chunk Witness Indexing & Universal `w1PrivateIsaCircuit` Completeness -/

@[simp] private theorem size_natBitsArray (k n : Nat) : (natBitsArray k n).size = k :=
  Array.size_ofFn

@[simp] private theorem size_rippleCarriesArray (k u v : Nat) : (rippleCarriesArray k u v).size = k :=
  Array.size_ofFn

private theorem getD_natBitsArray (k n j : Nat) (hj : j < k) :
    (natBitsArray k n)[j]?.getD gf192Zero = ofBit (natBit n j == 1) := by
  simp [natBitsArray, hj]

private theorem getD_rippleCarriesArray (k u v j : Nat) (hj : j < k) :
    (rippleCarriesArray k u v)[j]?.getD gf192Zero =
      ofBit (decide (u % 2 ^ (j + 1) + v % 2 ^ (j + 1) ≥ 2 ^ (j + 1))) := by
  simp [rippleCarriesArray, hj]

private theorem foldl_chunks_prefix :
    ∀ (cs : List (Array W)) (init : Array W) (i : Nat),
      i < init.size →
      (cs.foldl (· ++ ·) init)[i]?.getD gf192Zero = init[i]?.getD gf192Zero
  | [], init, _, _ => rfl
  | c :: cs, init, i, hi => by
    rw [List.foldl_cons, foldl_chunks_prefix cs (init ++ c) i (by rw [Array.size_append]; omega),
        Array.getElem?_append_left hi]

private theorem foldl_chunks_getD (width : Nat) :
    ∀ (cs : List (Array W)) (init : Array W) (off : Nat),
      init.size = width * off →
      (∀ c ∈ cs, c.size = width) →
      ∀ (m j : Nat) (hm : m < cs.length), j < width →
        (cs.foldl (· ++ ·) init)[width * (off + m) + j]?.getD gf192Zero =
          (cs[m]'hm)[j]?.getD gf192Zero
  | [], _, _, _, _, m, _, hm, _ => absurd hm (Nat.not_lt_zero m)
  | c :: cs, init, off, hInit, hSz, 0, j, _, hj => by
    have hc : c.size = width := hSz c (List.mem_cons_self ..)
    rw [List.foldl_cons, Nat.add_zero,
        foldl_chunks_prefix cs (init ++ c) (width * off + j) (by rw [Array.size_append, hInit, hc]; omega),
        Array.getElem?_append_right (by rw [hInit]; omega), hInit, Nat.add_sub_cancel_left]
    rfl
  | c :: cs, init, off, hInit, hSz, m + 1, j, hm, hj => by
    have hc : c.size = width := hSz c (List.mem_cons_self ..)
    rw [List.foldl_cons, show off + (m + 1) = off + 1 + m by omega]
    exact foldl_chunks_getD width cs (init ++ c) (off + 1)
      (by rw [Array.size_append, hInit, hc, Nat.mul_succ])
      (fun x hx => hSz x (List.mem_cons_of_mem c hx))
      m j (Nat.lt_of_succ_lt_succ hm) hj

private theorem foldl_chunks64_boolRange (vals : List Nat) (rest : List (Array W))
    (hRest : ∀ c ∈ rest, c.size = 64) (pub : Array W) :
    let cs := vals.map (natBitsArray 64) ++ rest
    let priv := cs.foldl (· ++ ·) #[]
    ∀ g ∈ boolRangeRows 0 (64 * vals.length), rowHolds g pub priv := by
  intro cs priv
  have hAllSz : ∀ c ∈ cs, c.size = 64 := by
    intro c hc
    rcases List.mem_append.mp hc with hL | hR
    · obtain ⟨v, _, rfl⟩ := List.mem_map.mp hL
      exact size_natBitsArray 64 v
    · exact hRest c hR
  rw [boolRangeRows_iff]
  intro idx hIdx
  simp only [Nat.zero_add]
  let m := idx / 64
  let j := idx % 64
  have hm : m < vals.length := by dsimp [m]; omega
  have hj : j < 64 := Nat.mod_lt idx (by decide)
  have hMapLen : (vals.map (natBitsArray 64)).length = vals.length := List.length_map _
  have hmMap : m < (vals.map (natBitsArray 64)).length := by omega
  have hmCs : m < cs.length := by
    dsimp [cs]; rw [List.length_append, hMapLen]; omega
  have hIdxEq : idx = 64 * (0 + m) + j := by
    have hDivMod := (Nat.div_add_mod idx 64).symm
    dsimp [m, j]; omega
  rw [hIdxEq, foldl_chunks_getD 64 cs #[] 0 rfl hAllSz m j hmCs hj]
  have hElem : cs[m]'hmCs = natBitsArray 64 (vals[m]'hm) := by
    dsimp [cs]
    rw [List.getElem_append_left hmMap, List.getElem_map]
  rw [hElem, getD_natBitsArray 64 _ j hj]
  exact isGf192Bit_ofBit _

/-- **Universal Completeness of `w1PrivateIsaCircuit`**:
For EVERY 64-bit private register `r0 : UInt64` and EVERY public immediate triple
`(immXor, immAnd, immAdd)`, `w1BuildPrivWires r0 immXor immAnd immAdd` satisfies
`w1PrivateIsaCircuit` against `outReg = ((r0 ^^^ immXor) &&& immAnd) + immAdd`. -/
theorem w1PrivateIsaCircuit_complete (r0 immXor immAnd immAdd : UInt64) :
    let outReg := (((r0 ^^^ immXor) &&& immAnd) + immAdd)
    w1PrivateIsaCircuit.evalClear gf192RingModel
      (w1PubInputs immXor immAnd immAdd outReg)
      (w1BuildPrivWires r0 immXor immAnd immAdd) = true := by
  intro outReg
  let pub := w1PubInputs immXor immAnd immAdd outReg
  let masked := (r0 ^^^ immXor) &&& immAnd
  let cs : List (Array W) :=
    [natBitsArray 64 r0.toNat, natBitsArray 64 immXor.toNat,
     natBitsArray 64 immAnd.toNat, natBitsArray 64 immAdd.toNat,
     natBitsArray 64 masked.toNat, rippleCarriesArray 64 masked.toNat immAdd.toNat]
  let priv := w1BuildPrivWires r0 immXor immAnd immAdd
  have hPrivEq : priv = cs.foldl (· ++ ·) #[] := by
    simp [priv, cs, w1BuildPrivWires, masked]
  have hAllSz : ∀ c ∈ cs, c.size = 64 := by
    intro c hc
    simp only [cs, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  have hChunk (m : Nat) (hm : m < 6) (j : Nat) (hj : j < 64) :
      priv[64 * m + j]?.getD gf192Zero = (cs[m]'(by simpa [cs] using hm))[j]?.getD gf192Zero := by
    rw [hPrivEq]
    have h0 : 64 * m + j = 64 * (0 + m) + j := by omega
    rw [h0]
    exact foldl_chunks_getD 64 cs #[] 0 rfl hAllSz m j (by simpa [cs] using hm) hj
  have hW0 : ∀ j < 64, priv[j]?.getD gf192Zero = ofBit (natBit r0.toNat j == 1) := fun j hj => by
    have h := hChunk 0 (by decide) j hj
    simpa [cs, getD_natBitsArray 64 _ j hj] using h
  have hW1 : ∀ j < 64, priv[64 + j]?.getD gf192Zero = ofBit (natBit immXor.toNat j == 1) := fun j hj => by
    have h := hChunk 1 (by decide) j hj
    simpa [cs, getD_natBitsArray 64 _ j hj] using h
  have hW2 : ∀ j < 64, priv[128 + j]?.getD gf192Zero = ofBit (natBit immAnd.toNat j == 1) := fun j hj => by
    have h := hChunk 2 (by decide) j hj
    have hIdx : 64 * 2 + j = 128 + j := by omega
    rw [hIdx] at h
    simpa [cs, getD_natBitsArray 64 _ j hj] using h
  have hW3 : ∀ j < 64, priv[192 + j]?.getD gf192Zero = ofBit (natBit immAdd.toNat j == 1) := fun j hj => by
    have h := hChunk 3 (by decide) j hj
    have hIdx : 64 * 3 + j = 192 + j := by omega
    rw [hIdx] at h
    simpa [cs, getD_natBitsArray 64 _ j hj] using h
  have hW4 : ∀ j < 64, priv[256 + j]?.getD gf192Zero = ofBit (natBit masked.toNat j == 1) := fun j hj => by
    have h := hChunk 4 (by decide) j hj
    have hIdx : 64 * 4 + j = 256 + j := by omega
    rw [hIdx] at h
    simpa [cs, getD_natBitsArray 64 _ j hj] using h
  have hW5 : ∀ j < 64, priv[320 + j]?.getD gf192Zero =
      ofBit (decide (masked.toNat % 2 ^ (j + 1) + immAdd.toNat % 2 ^ (j + 1) ≥ 2 ^ (j + 1))) := fun j hj => by
    have h := hChunk 5 (by decide) j hj
    have hIdx : 64 * 5 + j = 320 + j := by omega
    rw [hIdx] at h
    simpa [cs, getD_rippleCarriesArray 64 _ _ j hj] using h
  have hBools : ∀ g ∈ boolRangeRows 0 256, rowHolds g pub priv := by
    rw [hPrivEq]
    exact foldl_chunks64_boolRange [r0.toNat, immXor.toNat, immAnd.toNat, immAdd.toNat]
      [natBitsArray 64 masked.toNat, rippleCarriesArray 64 masked.toNat immAdd.toNat]
      (by intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl <;> simp) pub
  have hPackEq (off : Nat) (u : UInt64)
      (hW : ∀ j < 64, priv[off + j]?.getD gf192Zero = ofBit (natBit u.toNat j == 1)) :
      evalAff (packLaneAff 64 (fun j => affWire (off + j))) pub priv = laneWord u := by
    apply (packLaneAff_eq_laneWord_iff 64 (by decide) (fun j => affWire (off + j)) pub priv u
      (fun j hj => by rw [evalAff_wire, hW j hj]; exact isGf192Bit_ofBit _) u.toNat_lt).mpr
    rw [bitsEvalNat_of_natBit 64 u.toNat off pub priv hW, Nat.mod_eq_of_lt u.toNat_lt]
  have hEq0 : rowHolds (eqRow (packLaneAff 64 (fun j => affWire (64 + j))) (affInput 0)) pub priv := by
    rw [eqRow_iff, evalAff_input]; exact hPackEq 64 immXor hW1
  have hEq1 : rowHolds (eqRow (packLaneAff 64 (fun j => affWire (128 + j))) (affInput 1)) pub priv := by
    rw [eqRow_iff, evalAff_input]; exact hPackEq 128 immAnd hW2
  have hEq2 : rowHolds (eqRow (packLaneAff 64 (fun j => affWire (192 + j))) (affInput 2)) pub priv := by
    rw [eqRow_iff, evalAff_input]; exact hPackEq 192 immAdd hW3
  have hAnd : ∀ g ∈ w1AndRows, rowHolds g pub priv := by
    simp only [w1AndRows, List.forall_mem_map, List.mem_range]
    intro j hj
    rw [prodRow_iff, evalAff_add, evalAff_wire, evalAff_wire, evalAff_wire,
        hW0 j hj, hW1 j hj, hW2 j hj, hW4 j hj]
    have hMaskNat : masked.toNat = (r0.toNat ^^^ immXor.toNat) &&& immAnd.toNat := by
      dsimp [masked]
      change (((r0.toBitVec ^^^ immXor.toBitVec) &&& immAnd.toBitVec)).toNat = _
      rw [BitVec.toNat_and, BitVec.toNat_xor]; rfl
    have hvBit : natBit masked.toNat j = ((natBit r0.toNat j + natBit immXor.toNat j) % 2) * natBit immAnd.toNat j := by
      rw [hMaskNat]
      dsimp only [natBit]
      rw [nat_and_div_pow j (r0.toNat ^^^ immXor.toNat) immAnd.toNat,
          nat_xor_div_pow j r0.toNat immXor.toNat,
          Nat.and_mod_two_pow (n := 1), Nat.xor_mod_two_pow (n := 1), Nat.pow_one]
      rcases Nat.mod_two_eq_zero_or_one (r0.toNat / 2 ^ j) with hR | hR <;>
        rcases Nat.mod_two_eq_zero_or_one (immXor.toNat / 2 ^ j) with hX | hX <;>
        rcases Nat.mod_two_eq_zero_or_one (immAnd.toNat / 2 ^ j) with hM | hM <;>
        simp [hR, hX, hM]
    rw [hvBit]
    have hrB : natBit r0.toNat j = 0 ∨ natBit r0.toNat j = 1 := by unfold natBit; omega
    have hxB : natBit immXor.toNat j = 0 ∨ natBit immXor.toNat j = 1 := by unfold natBit; omega
    have hmB : natBit immAnd.toNat j = 0 ∨ natBit immAnd.toNat j = 1 := by unfold natBit; omega
    rcases hrB with hR | hR <;> rcases hxB with hX | hX <;> rcases hmB with hM | hM <;>
      simp [hR, hX, hM, ofBit]
  have hRipple : ∀ g ∈ rippleRows 64 (fun j => affWire (256 + j)) (fun j => affWire (192 + j)) 320,
      rowHolds g pub priv :=
    rippleStepRow_complete_of_vals 64 (fun j => affWire (256 + j)) (fun j => affWire (192 + j)) 320
      pub priv masked.toNat immAdd.toNat
      (fun j hj => by rw [evalAff_wire]; exact hW4 j hj)
      (fun j hj => by rw [evalAff_wire]; exact hW3 j hj)
      hW5
  obtain ⟨_, hSumBits, hRippleEq⟩ := rippleRows_sound 64
    (fun j => affWire (256 + j)) (fun j => affWire (192 + j)) 320 pub priv hRipple
    (fun j hj => by rw [evalAff_wire, hW4 j hj]; exact isGf192Bit_ofBit _)
    (fun j hj => by rw [evalAff_wire, hW3 j hj]; exact isGf192Bit_ofBit _)
  have hMaskEval : bitsEvalNat 64 (fun j => affWire (256 + j)) pub priv = masked.toNat := by
    rw [bitsEvalNat_of_natBit 64 masked.toNat 256 pub priv hW4, Nat.mod_eq_of_lt masked.toNat_lt]
  have hAddEval : bitsEvalNat 64 (fun j => affWire (192 + j)) pub priv = immAdd.toNat := by
    rw [bitsEvalNat_of_natBit 64 immAdd.toNat 192 pub priv hW3, Nat.mod_eq_of_lt immAdd.toNat_lt]
  have hEq3 : rowHolds
      (eqRow (packLaneAff 64 (rippleSumAff (fun j => affWire (256 + j)) (fun j => affWire (192 + j)) 320))
             (affInput 3)) pub priv := by
    rw [eqRow_iff, evalAff_input]
    change evalAff (packLaneAff 64 (rippleSumAff (fun j => affWire (256 + j)) (fun j => affWire (192 + j)) 320)) pub priv =
      laneWord outReg
    apply (packLaneAff_eq_laneWord_iff 64 (by decide) _ pub priv outReg hSumBits outReg.toNat_lt).mpr
    have hSumLt := bitsEvalNat_lt 64 (rippleSumAff (fun j => affWire (256 + j)) (fun j => affWire (192 + j)) 320) pub priv
    have hOutMod : outReg.toNat = (masked.toNat + immAdd.toNat) % 2 ^ 64 := UInt64.toNat_add masked immAdd
    rw [hOutMod, hMaskEval.symm, hAddEval.symm, hRippleEq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hSumLt]
  rw [ProvableCircuit.evalClear_iff_rows]
  intro g hg
  simp only [w1PrivateIsaCircuit, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with (((h1 | (rfl | rfl | rfl)) | h2) | h3) | rfl
  · exact hBools g h1
  · exact hEq0
  · exact hEq1
  · exact hEq2
  · exact hAnd g h2
  · exact hRipple g h3
  · exact hEq3

/-! ## 7. Workload 2 (`w2JoinSplitCircuit`): Private `Pool5` JoinSplit Non-Overflowing Conservation -/

/-- Universal 768-wire private `Pool5` JoinSplit conservation circuit:
- `pubInputs` (`23` words): `root (4), nf0 (4), nf1 (4), cm0 (4), cm1 (4), pubDeposit, pubWithdraw, relayerFee`
- `privWires` (`768` wires):
  - `0..63`: `vIn0` bits; `64..127`: `vIn1` bits; `128..191`: `vOut0` bits; `192..255`: `vOut1` bits
  - `256..319`: `pubDeposit` bits; `320..383`: `pubWithdraw` bits; `384..447`: `relayerFee` bits
  - `448..511`: non-overflowing ripple carries `sIn1 = vIn0 + vIn1` (`c_64 = 0`)
  - `512..575`: non-overflowing ripple carries `totIn = sIn1 + pubDeposit` (`c_64 = 0`)
  - `576..639`: non-overflowing ripple carries `sOut1 = vOut0 + vOut1` (`c_64 = 0`)
  - `640..703`: non-overflowing ripple carries `sOut2 = sOut1 + pubWithdraw` (`c_64 = 0`)
  - `704..767`: non-overflowing ripple carries `totOut = sOut2 + relayerFee` (`c_64 = 0`)
  - Exact conservation row: `packLaneAff 64 totIn = packLaneAff 64 totOut`. -/
@[expose] def w2NumWires : Nat := 768

@[expose] def w2JoinSplitCircuit : ProvableCircuit W where
  numInputs := 23
  rows :=
    let vIn0 := fun j => affWire j
    let vIn1 := fun j => affWire (64 + j)
    let vOut0 := fun j => affWire (128 + j)
    let vOut1 := fun j => affWire (192 + j)
    let pDep := fun j => affWire (256 + j)
    let pWit := fun j => affWire (320 + j)
    let pFee := fun j => affWire (384 + j)
    let sIn1 := rippleSumAff vIn0 vIn1 448
    let totIn := rippleSumAff sIn1 pDep 512
    let sOut1 := rippleSumAff vOut0 vOut1 576
    let sOut2 := rippleSumAff sOut1 pWit 640
    let totOut := rippleSumAff sOut2 pFee 704
    boolRangeRows 0 448 ++
    [eqRow (packLaneAff 64 pDep) (affInput 20),
     eqRow (packLaneAff 64 pWit) (affInput 21),
     eqRow (packLaneAff 64 pFee) (affInput 22)] ++
    rippleRows 64 vIn0 vIn1 448 ++ [zeroRow (affWire 511)] ++
    rippleRows 64 sIn1 pDep 512 ++ [zeroRow (affWire 575)] ++
    rippleRows 64 vOut0 vOut1 576 ++ [zeroRow (affWire 639)] ++
    rippleRows 64 sOut1 pWit 640 ++ [zeroRow (affWire 703)] ++
    rippleRows 64 sOut2 pFee 704 ++ [zeroRow (affWire 767)] ++
    [eqRow (packLaneAff 64 totIn) (packLaneAff 64 totOut)]

@[expose] def w2BuildPrivWires (vIn0 vIn1 vOut0 vOut1 pubDep pubWit fee : UInt64) : Array W :=
  let sIn1 := vIn0.toNat + vIn1.toNat
  let sOut1 := vOut0.toNat + vOut1.toNat
  let sOut2 := sOut1 + pubWit.toNat
  natBitsArray 64 vIn0.toNat ++
  natBitsArray 64 vIn1.toNat ++
  natBitsArray 64 vOut0.toNat ++
  natBitsArray 64 vOut1.toNat ++
  natBitsArray 64 pubDep.toNat ++
  natBitsArray 64 pubWit.toNat ++
  natBitsArray 64 fee.toNat ++
  rippleCarriesArray 64 vIn0.toNat vIn1.toNat ++
  rippleCarriesArray 64 sIn1 pubDep.toNat ++
  rippleCarriesArray 64 vOut0.toNat vOut1.toNat ++
  rippleCarriesArray 64 sOut1 pubWit.toNat ++
  rippleCarriesArray 64 sOut2 fee.toNat

theorem w2BuildPrivWires_size (vIn0 vIn1 vOut0 vOut1 pubDep pubWit fee : UInt64) :
    (w2BuildPrivWires vIn0 vIn1 vOut0 vOut1 pubDep pubWit fee).size = w2NumWires := by
  simp [w2BuildPrivWires, natBitsArray, rippleCarriesArray, w2NumWires]

/-- **Universal Non-Overflowing Conservation Soundness of `w2JoinSplitCircuit`**:
For EVERY 23-word public JoinSplit header whose public deposit/withdraw/fee slots
are `(laneWord pubDeposit, laneWord pubWithdraw, laneWord relayerFee)` and EVERY
satisfying private witness `priv`, the witness extracts four genuine 64-bit note
values `vIn0, vIn1, vOut0, vOut1 : UInt64` satisfying exact natural-number balance
with zero `2^64` wrap-around. -/
theorem w2JoinSplitCircuit_conservation_bounded
    (pub : Array W) (pubDeposit pubWithdraw relayerFee : UInt64) (priv : Array W)
    (hPub20 : pub[20]?.getD gf192Zero = laneWord pubDeposit)
    (hPub21 : pub[21]?.getD gf192Zero = laneWord pubWithdraw)
    (hPub22 : pub[22]?.getD gf192Zero = laneWord relayerFee)
    (hClear : w2JoinSplitCircuit.evalClear gf192RingModel pub priv = true) :
    let vIn0 : UInt64 := UInt64.ofNat (bitsEvalNat 64 (fun j => affWire j) pub priv)
    let vIn1 : UInt64 := UInt64.ofNat (bitsEvalNat 64 (fun j => affWire (64 + j)) pub priv)
    let vOut0 : UInt64 := UInt64.ofNat (bitsEvalNat 64 (fun j => affWire (128 + j)) pub priv)
    let vOut1 : UInt64 := UInt64.ofNat (bitsEvalNat 64 (fun j => affWire (192 + j)) pub priv)
    vIn0.toNat + vIn1.toNat + pubDeposit.toNat < 2 ^ 64 ∧
    vIn0.toNat + vIn1.toNat + pubDeposit.toNat =
      vOut0.toNat + vOut1.toNat + pubWithdraw.toNat + relayerFee.toNat := by
  intro vIn0 vIn1 vOut0 vOut1
  rw [ProvableCircuit.evalClear_iff_rows] at hClear
  have hRows : ∀ g ∈ w2JoinSplitCircuit.rows, rowHolds g pub priv := hClear
  have hBools : ∀ j < 448, IsGf192Bit (priv[j]?.getD gf192Zero) := by
    have hSub : ∀ g ∈ boolRangeRows 0 448, rowHolds g pub priv := fun g hg =>
      hRows g (by simp [w2JoinSplitCircuit, hg])
    simpa [Nat.zero_add] using (boolRangeRows_iff 0 448 pub priv).mp hSub
  let fIn0 := fun j => affWire j
  let fIn1 := fun j => affWire (64 + j)
  let fOut0 := fun j => affWire (128 + j)
  let fOut1 := fun j => affWire (192 + j)
  let fDep := fun j => affWire (256 + j)
  let fWit := fun j => affWire (320 + j)
  let fFee := fun j => affWire (384 + j)
  let sIn1 := rippleSumAff fIn0 fIn1 448
  let totIn := rippleSumAff sIn1 fDep 512
  let sOut1 := rippleSumAff fOut0 fOut1 576
  let sOut2 := rippleSumAff sOut1 fWit 640
  let totOut := rippleSumAff sOut2 fFee 704
  have hDepNat : bitsEvalNat 64 fDep pub priv = pubDeposit.toNat := by
    have hG : rowHolds (eqRow (packLaneAff 64 fDep) (affInput 20)) pub priv :=
      hRows _ (by simp [w2JoinSplitCircuit, fDep])
    rw [eqRow_iff, evalAff_input, hPub20] at hG
    exact (packLaneAff_eq_laneWord_iff 64 (by decide) fDep pub priv pubDeposit
      (fun j hj => by simpa [fDep] using hBools (256 + j) (by omega)) pubDeposit.toNat_lt).mp hG
  have hWitNat : bitsEvalNat 64 fWit pub priv = pubWithdraw.toNat := by
    have hG : rowHolds (eqRow (packLaneAff 64 fWit) (affInput 21)) pub priv :=
      hRows _ (by simp [w2JoinSplitCircuit, fWit])
    rw [eqRow_iff, evalAff_input, hPub21] at hG
    exact (packLaneAff_eq_laneWord_iff 64 (by decide) fWit pub priv pubWithdraw
      (fun j hj => by simpa [fWit] using hBools (320 + j) (by omega)) pubWithdraw.toNat_lt).mp hG
  have hFeeNat : bitsEvalNat 64 fFee pub priv = relayerFee.toNat := by
    have hG : rowHolds (eqRow (packLaneAff 64 fFee) (affInput 22)) pub priv :=
      hRows _ (by simp [w2JoinSplitCircuit, fFee])
    rw [eqRow_iff, evalAff_input, hPub22] at hG
    exact (packLaneAff_eq_laneWord_iff 64 (by decide) fFee pub priv relayerFee
      (fun j hj => by simpa [fFee] using hBools (384 + j) (by omega)) relayerFee.toNat_lt).mp hG
  have zeroCarryNat {idx : Nat} (hZ : rowHolds (zeroRow (affWire idx)) pub priv) :
      gf192BitNat (evalAff (affWire idx) pub priv) = 0 := by
    rw [zeroRow_iff] at hZ
    rw [hZ]
    simp [gf192BitNat, gf192One_ne_zero.symm]
  obtain ⟨_, hsIn1Bits, hAddIn1⟩ := rippleRows_sound 64 fIn0 fIn1 448 pub priv
    (fun g hg => hRows g (by simp [w2JoinSplitCircuit, fIn0, fIn1, hg]))
    (fun j hj => by simpa [fIn0] using hBools j (by omega))
    (fun j hj => by simpa [fIn1] using hBools (64 + j) (by omega))
  have hc511 := zeroCarryNat (hRows (zeroRow (affWire 511)) (by simp [w2JoinSplitCircuit]))
  have hr511 : rippleCarryAff 448 64 = affWire 511 := rfl
  rw [hr511, hc511, Nat.mul_zero, Nat.add_zero] at hAddIn1
  obtain ⟨_, hTotInBits, hAddIn2⟩ := rippleRows_sound 64 sIn1 fDep 512 pub priv
    (fun g hg => hRows g (by simp [w2JoinSplitCircuit, fIn0, fIn1, fDep, sIn1, hg]))
    hsIn1Bits
    (fun j hj => by simpa [fDep] using hBools (256 + j) (by omega))
  have hc575 := zeroCarryNat (hRows (zeroRow (affWire 575)) (by simp [w2JoinSplitCircuit]))
  have hr575 : rippleCarryAff 512 64 = affWire 575 := rfl
  rw [hr575, hc575, Nat.mul_zero, Nat.add_zero] at hAddIn2
  obtain ⟨_, hsOut1Bits, hAddOut1⟩ := rippleRows_sound 64 fOut0 fOut1 576 pub priv
    (fun g hg => hRows g (by simp [w2JoinSplitCircuit, fOut0, fOut1, hg]))
    (fun j hj => by simpa [fOut0] using hBools (128 + j) (by omega))
    (fun j hj => by simpa [fOut1] using hBools (192 + j) (by omega))
  have hc639 := zeroCarryNat (hRows (zeroRow (affWire 639)) (by simp [w2JoinSplitCircuit]))
  have hr639 : rippleCarryAff 576 64 = affWire 639 := rfl
  rw [hr639, hc639, Nat.mul_zero, Nat.add_zero] at hAddOut1
  obtain ⟨_, hsOut2Bits, hAddOut2⟩ := rippleRows_sound 64 sOut1 fWit 640 pub priv
    (fun g hg => hRows g (by simp [w2JoinSplitCircuit, fOut0, fOut1, fWit, sOut1, hg]))
    hsOut1Bits
    (fun j hj => by simpa [fWit] using hBools (320 + j) (by omega))
  have hc703 := zeroCarryNat (hRows (zeroRow (affWire 703)) (by simp [w2JoinSplitCircuit]))
  have hr703 : rippleCarryAff 640 64 = affWire 703 := rfl
  rw [hr703, hc703, Nat.mul_zero, Nat.add_zero] at hAddOut2
  obtain ⟨_, hTotOutBits, hAddOut3⟩ := rippleRows_sound 64 sOut2 fFee 704 pub priv
    (fun g hg => hRows g (by simp [w2JoinSplitCircuit, fOut0, fOut1, fWit, fFee, sOut1, sOut2, hg]))
    hsOut2Bits
    (fun j hj => by simpa [fFee] using hBools (384 + j) (by omega))
  have hc767 := zeroCarryNat (hRows (zeroRow (affWire 767)) (by simp [w2JoinSplitCircuit]))
  have hr767 : rippleCarryAff 704 64 = affWire 767 := rfl
  rw [hr767, hc767, Nat.mul_zero, Nat.add_zero] at hAddOut3
  have hBalRow : rowHolds (eqRow (packLaneAff 64 totIn) (packLaneAff 64 totOut)) pub priv :=
    hRows _ (by simp [w2JoinSplitCircuit, fIn0, fIn1, fDep, fOut0, fOut1, fWit, fFee, sIn1, totIn, sOut1, sOut2, totOut])
  rw [eqRow_iff, packLaneAff_eval 64 (by decide) totOut pub priv hTotOutBits] at hBalRow
  have hTotEq : bitsEvalNat 64 totIn pub priv = bitsEvalNat 64 totOut pub priv := by
    have hLtOut : bitsEvalNat 64 totOut pub priv < 2 ^ 64 := bitsEvalNat_lt 64 totOut pub priv
    have hEq := (packLaneAff_eq_laneWord_iff 64 (by decide) totIn pub priv
      (UInt64.ofNat (bitsEvalNat 64 totOut pub priv)) hTotInBits
      (by rw [UInt64.toNat_ofNat_of_lt' hLtOut]; exact hLtOut)).mp hBalRow
    rwa [UInt64.toNat_ofNat_of_lt' hLtOut] at hEq
  have hv0 : vIn0.toNat = bitsEvalNat 64 fIn0 pub priv :=
    UInt64.toNat_ofNat_of_lt' (bitsEvalNat_lt 64 fIn0 pub priv)
  have hv1 : vIn1.toNat = bitsEvalNat 64 fIn1 pub priv :=
    UInt64.toNat_ofNat_of_lt' (bitsEvalNat_lt 64 fIn1 pub priv)
  have hu0 : vOut0.toNat = bitsEvalNat 64 fOut0 pub priv :=
    UInt64.toNat_ofNat_of_lt' (bitsEvalNat_lt 64 fOut0 pub priv)
  have hu1 : vOut1.toNat = bitsEvalNat 64 fOut1 pub priv :=
    UInt64.toNat_ofNat_of_lt' (bitsEvalNat_lt 64 fOut1 pub priv)
  have hTotLt := bitsEvalNat_lt 64 totIn pub priv
  dsimp only [sIn1, totIn, sOut1, sOut2, totOut] at *
  omega

theorem w2JoinSplitCircuit_conservation_sound
    (pub : Array W) (pubDeposit pubWithdraw relayerFee : UInt64) (priv : Array W)
    (hPub20 : pub[20]?.getD gf192Zero = laneWord pubDeposit)
    (hPub21 : pub[21]?.getD gf192Zero = laneWord pubWithdraw)
    (hPub22 : pub[22]?.getD gf192Zero = laneWord relayerFee)
    (hClear : w2JoinSplitCircuit.evalClear gf192RingModel pub priv = true) :
    let vIn0 : UInt64 := UInt64.ofNat (bitsEvalNat 64 (fun j => affWire j) pub priv)
    let vIn1 : UInt64 := UInt64.ofNat (bitsEvalNat 64 (fun j => affWire (64 + j)) pub priv)
    let vOut0 : UInt64 := UInt64.ofNat (bitsEvalNat 64 (fun j => affWire (128 + j)) pub priv)
    let vOut1 : UInt64 := UInt64.ofNat (bitsEvalNat 64 (fun j => affWire (192 + j)) pub priv)
    vIn0.toNat + vIn1.toNat + pubDeposit.toNat =
      vOut0.toNat + vOut1.toNat + pubWithdraw.toNat + relayerFee.toNat := by
  exact (w2JoinSplitCircuit_conservation_bounded pub pubDeposit pubWithdraw relayerFee priv
    hPub20 hPub21 hPub22 hClear).2

private theorem bitsEvalNat_extract_bit (f : Nat → SparseAffine W) (pub priv : Array W) :
    ∀ (m j : Nat), j < m →
      (bitsEvalNat m f pub priv / 2 ^ j) % 2 = gf192BitNat (evalAff (f j) pub priv)
  | 0, _, hj => absurd hj (Nat.not_lt_zero _)
  | m + 1, j, hj => by
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | rfl
    · unfold bitsEvalNat
      have hPow : 2 ^ m = 2 ^ j * 2 ^ (m - j) := by
        rw [← Nat.pow_add, show j + (m - j) = m by omega]
      have hEven : 2 ∣ 2 ^ (m - j) := by
        have hSub : m - j = (m - j - 1) + 1 := by omega
        rw [hSub, Nat.pow_succ]; exact ⟨2 ^ (m - j - 1), Nat.mul_comm _ _⟩
      obtain ⟨q, hq⟩ := hEven
      have hTerm : 2 ^ m * gf192BitNat (evalAff (f m) pub priv) =
          2 ^ j * (2 * (q * gf192BitNat (evalAff (f m) pub priv))) := by
        rw [hPow, hq, Nat.mul_assoc, Nat.mul_assoc]
      rw [hTerm, Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)), Nat.add_mul_mod_self_left]
      exact bitsEvalNat_extract_bit f pub priv m j hlt
    · unfold bitsEvalNat
      have hLo := bitsEvalNat_lt j f pub priv
      rw [Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)),
          Nat.div_eq_of_lt hLo, Nat.zero_add]
      exact Nat.mod_eq_of_lt gf192BitNat_lt_two

private theorem bit_eq_ofBit_of_bitsEvalNat (k : Nat) (f : Nat → SparseAffine W)
    (pub priv : Array W) (val : Nat)
    (hfBits : ∀ j < k, IsGf192Bit (evalAff (f j) pub priv))
    (hfVal : bitsEvalNat k f pub priv = val) :
    ∀ j < k, evalAff (f j) pub priv = ofBit (natBit val j == 1) := by
  intro j hj
  have hExtr : natBit val j = gf192BitNat (evalAff (f j) pub priv) := by
    unfold natBit
    rw [← hfVal]
    exact bitsEvalNat_extract_bit f pub priv k j hj
  rcases hfBits j hj with h0 | h1
  · rw [hExtr, h0]; simp [gf192BitNat, ofBit]
  · rw [hExtr, h1]; simp [gf192BitNat, ofBit]

/-- The amount bits consumed by both the balance rows and the note opening. -/
@[expose] def AmountRep (priv : Array W) (off : Nat) (u : UInt64) : Prop :=
  ∀ i : Fin 64, priv[off + i.val]?.getD gf192Zero = ofBit (u.toBitVec.getLsbD i.val)

private theorem amountRep_of_natBit (priv : Array W) (off : Nat) (u : UInt64)
    (h : ∀ j < 64, priv[off + j]?.getD gf192Zero = ofBit (natBit u.toNat j == 1)) :
    AmountRep priv off u := by
  intro i
  rw [h i i.isLt, Bool.beq_eq_decide_eq]
  exact congrArg ofBit Nat.testBit_eq_decide_div_mod_eq.symm

/-- All four decoded amounts use the original wires, even when the witness
also carries a commitment and membership trace. -/
theorem w2Amounts_sound
    (pub : Array W) (pubDeposit pubWithdraw relayerFee : UInt64) (priv : Array W)
    (hPub20 : pub[20]?.getD gf192Zero = laneWord pubDeposit)
    (hPub21 : pub[21]?.getD gf192Zero = laneWord pubWithdraw)
    (hPub22 : pub[22]?.getD gf192Zero = laneWord relayerFee)
    (hClear : w2JoinSplitCircuit.evalClear gf192RingModel pub priv = true) :
    ∃ a b c d : UInt64, a.toNat + b.toNat + pubDeposit.toNat < 2 ^ 64 ∧
      a.toNat + b.toNat + pubDeposit.toNat = c.toNat + d.toNat + pubWithdraw.toNat + relayerFee.toNat ∧
      AmountRep priv 0 a ∧ AmountRep priv 64 b ∧ AmountRep priv 128 c ∧ AmountRep priv 192 d := by
  have h := w2JoinSplitCircuit_conservation_bounded pub pubDeposit pubWithdraw relayerFee priv
    hPub20 hPub21 hPub22 hClear
  have rows : ∀ g ∈ w2JoinSplitCircuit.rows, rowHolds g pub priv :=
    (ProvableCircuit.evalClear_iff_rows _ _ _ _).mp hClear
  have bits := (boolRangeRows_iff 0 448 pub priv).mp (fun g hg =>
    rows g (by simp [w2JoinSplitCircuit, hg]))
  have rep (off : Nat) (bound : off + 64 ≤ 448) :
      AmountRep priv off (UInt64.ofNat (bitsEvalNat 64 (fun j => affWire (off + j)) pub priv)) := by
    let f := fun j => affWire (off + j)
    apply amountRep_of_natBit
    intro j hj
    rw [← evalAff_wire (off + j) pub]
    exact bit_eq_ofBit_of_bitsEvalNat 64 f pub priv _
      (fun i hi => by simpa only [f, evalAff_wire, Nat.zero_add] using bits (off + i) (by omega))
      (UInt64.toNat_ofNat_of_lt' (bitsEvalNat_lt 64 f pub priv)).symm j hj
  exact ⟨_, _, _, _, h.1, h.2, by simpa only [Nat.zero_add] using rep 0 (by decide),
    rep 64 (by decide), rep 128 (by decide), rep 192 (by decide)⟩

private theorem nonOverflowRipple_complete (last : Nat) (u v : Nat → SparseAffine W) (cOff : Nat)
    (pub priv : Array W) (uVal vVal : Nat)
    (hBound : uVal + vVal < 2 ^ (last + 1))
    (hu : ∀ j < (last + 1), evalAff (u j) pub priv = ofBit (natBit uVal j == 1))
    (hv : ∀ j < (last + 1), evalAff (v j) pub priv = ofBit (natBit vVal j == 1))
    (hc : ∀ j < (last + 1), priv[cOff + j]?.getD gf192Zero =
      ofBit (decide (uVal % 2 ^ (j + 1) + vVal % 2 ^ (j + 1) ≥ 2 ^ (j + 1)))) :
    (∀ g ∈ rippleRows (last + 1) u v cOff, rowHolds g pub priv) ∧
    rowHolds (zeroRow (affWire (cOff + last))) pub priv ∧
    (∀ j < (last + 1), IsGf192Bit (evalAff (rippleSumAff u v cOff j) pub priv)) ∧
    bitsEvalNat (last + 1) (rippleSumAff u v cOff) pub priv = uVal + vVal ∧
    (∀ j < (last + 1), evalAff (rippleSumAff u v cOff j) pub priv =
      ofBit (natBit (uVal + vVal) j == 1)) := by
  have hRows := rippleStepRow_complete_of_vals (last + 1) u v cOff pub priv uVal vVal hu hv hc
  have huBits : ∀ j < (last + 1), IsGf192Bit (evalAff (u j) pub priv) := fun j hj => by
    rw [hu j hj]; exact isGf192Bit_ofBit _
  have hvBits : ∀ j < (last + 1), IsGf192Bit (evalAff (v j) pub priv) := fun j hj => by
    rw [hv j hj]; exact isGf192Bit_ofBit _
  have huLt : uVal < 2 ^ (last + 1) := by omega
  have hvLt : vVal < 2 ^ (last + 1) := by omega
  have hZero : priv[cOff + last]?.getD gf192Zero = gf192Zero := by
    rw [hc last (Nat.lt_succ_self last)]
    change ofBit (decide (uVal % 2 ^ (last + 1) + vVal % 2 ^ (last + 1) ≥ 2 ^ (last + 1))) = gf192Zero
    rw [Nat.mod_eq_of_lt huLt, Nat.mod_eq_of_lt hvLt]
    have hNot : ¬(uVal + vVal ≥ 2 ^ (last + 1)) := by omega
    simp [hNot, ofBit]
  have hZeroRow : rowHolds (zeroRow (affWire (cOff + last))) pub priv := by
    rw [zeroRow_iff, evalAff_wire]; exact hZero
  obtain ⟨_, hSumBits, hRippleEq⟩ := rippleRows_sound (last + 1) u v cOff pub priv hRows huBits hvBits
  have huEval : bitsEvalNat (last + 1) u pub priv = uVal := by
    have hGen : ∀ m ≤ (last + 1), bitsEvalNat m u pub priv =
        (List.range m).foldl (fun acc j => acc + 2 ^ j * natBit uVal j) 0 := by
      intro m hm; induction m with
      | zero => rfl
      | succ m ih =>
        rw [bitsEvalNat, ih (Nat.le_of_succ_le hm), List.range_succ, List.foldl_append,
            List.foldl_cons, List.foldl_nil, hu m hm, gf192BitNat_ofBit]
        have : natBit uVal m < 2 := Nat.mod_lt _ (by decide)
        rcases (show natBit uVal m = 0 ∨ natBit uVal m = 1 by omega) with h | h <;> simp [h]
    rw [hGen (last + 1) (Nat.le_refl (last + 1)), natBits_reconstruct (last + 1) uVal, Nat.mod_eq_of_lt huLt]
  have hvEval : bitsEvalNat (last + 1) v pub priv = vVal := by
    have hGen : ∀ m ≤ (last + 1), bitsEvalNat m v pub priv =
        (List.range m).foldl (fun acc j => acc + 2 ^ j * natBit vVal j) 0 := by
      intro m hm; induction m with
      | zero => rfl
      | succ m ih =>
        rw [bitsEvalNat, ih (Nat.le_of_succ_le hm), List.range_succ, List.foldl_append,
            List.foldl_cons, List.foldl_nil, hv m hm, gf192BitNat_ofBit]
        have : natBit vVal m < 2 := Nat.mod_lt _ (by decide)
        rcases (show natBit vVal m = 0 ∨ natBit vVal m = 1 by omega) with h | h <;> simp [h]
    rw [hGen (last + 1) (Nat.le_refl (last + 1)), natBits_reconstruct (last + 1) vVal, Nat.mod_eq_of_lt hvLt]
  have hCarry : gf192BitNat (evalAff (rippleCarryAff cOff (last + 1)) pub priv) = 0 := by
    change gf192BitNat (evalAff (affWire (cOff + last)) pub priv) = 0
    rw [evalAff_wire, hZero]
    simp [gf192BitNat]
  rw [huEval, hvEval, hCarry, Nat.mul_zero, Nat.add_zero] at hRippleEq
  exact ⟨hRows, hZeroRow, hSumBits, hRippleEq.symm,
    bit_eq_ofBit_of_bitsEvalNat (last + 1) (rippleSumAff u v cOff) pub priv (uVal + vVal) hSumBits hRippleEq.symm⟩

/-- The balance witness remains valid after adding arbitrary private wires.
The four amount representations address the very same 256 wires. -/
theorem w2Amounts_complete
    (pub : Array W) (vIn0 vIn1 vOut0 vOut1 pubDeposit pubWithdraw relayerFee : UInt64) (priv : Array W)
    (hPub20 : pub[20]?.getD gf192Zero = laneWord pubDeposit)
    (hPub21 : pub[21]?.getD gf192Zero = laneWord pubWithdraw)
    (hPub22 : pub[22]?.getD gf192Zero = laneWord relayerFee)
    (hNoOverflow : vIn0.toNat + vIn1.toNat + pubDeposit.toNat < 2 ^ 64)
    (hBalance : vIn0.toNat + vIn1.toNat + pubDeposit.toNat =
      vOut0.toNat + vOut1.toNat + pubWithdraw.toNat + relayerFee.toNat)
    (first : ∀ j < 768, priv[j]?.getD gf192Zero =
      (w2BuildPrivWires vIn0 vIn1 vOut0 vOut1 pubDeposit pubWithdraw relayerFee)[j]?.getD gf192Zero) :
    w2JoinSplitCircuit.evalClear gf192RingModel pub priv = true ∧
    AmountRep priv 0 vIn0 ∧ AmountRep priv 64 vIn1 ∧ AmountRep priv 128 vOut0 ∧ AmountRep priv 192 vOut1 := by
  let sIn1Val := vIn0.toNat + vIn1.toNat
  let sOut1Val := vOut0.toNat + vOut1.toNat
  let sOut2Val := sOut1Val + pubWithdraw.toNat
  let cs : List (Array W) :=
    [natBitsArray 64 vIn0.toNat, natBitsArray 64 vIn1.toNat,
     natBitsArray 64 vOut0.toNat, natBitsArray 64 vOut1.toNat,
     natBitsArray 64 pubDeposit.toNat, natBitsArray 64 pubWithdraw.toNat,
     natBitsArray 64 relayerFee.toNat,
     rippleCarriesArray 64 vIn0.toNat vIn1.toNat,
     rippleCarriesArray 64 sIn1Val pubDeposit.toNat,
     rippleCarriesArray 64 vOut0.toNat vOut1.toNat,
     rippleCarriesArray 64 sOut1Val pubWithdraw.toNat,
     rippleCarriesArray 64 sOut2Val relayerFee.toNat]
  have hPrivEq : w2BuildPrivWires vIn0 vIn1 vOut0 vOut1 pubDeposit pubWithdraw relayerFee =
      cs.foldl (· ++ ·) #[] := by
    simp [cs, w2BuildPrivWires, sIn1Val, sOut1Val, sOut2Val]
  have hAllSz : ∀ c ∈ cs, c.size = 64 := by
    intro c hc
    simp only [cs, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  have hChunk (m : Nat) (hm : m < 12) (j : Nat) (hj : j < 64) :
      priv[64 * m + j]?.getD gf192Zero = (cs[m]'(by simpa [cs] using hm))[j]?.getD gf192Zero := by
    rw [first _ (by omega), hPrivEq]
    have h0 : 64 * m + j = 64 * (0 + m) + j := by omega
    rw [h0]
    exact foldl_chunks_getD 64 cs #[] 0 rfl hAllSz m j (by simpa [cs] using hm) hj
  have hBools : ∀ g ∈ boolRangeRows 0 448, rowHolds g pub priv := by
    rw [boolRangeRows_iff]
    intro j hj
    rw [first _ (by omega), hPrivEq]
    refine (boolRangeRows_iff 0 448 pub _).mp ?_ j hj
    exact foldl_chunks64_boolRange
      [vIn0.toNat, vIn1.toNat, vOut0.toNat, vOut1.toNat,
       pubDeposit.toNat, pubWithdraw.toNat, relayerFee.toNat]
      [rippleCarriesArray 64 vIn0.toNat vIn1.toNat,
       rippleCarriesArray 64 sIn1Val pubDeposit.toNat,
       rippleCarriesArray 64 vOut0.toNat vOut1.toNat,
       rippleCarriesArray 64 sOut1Val pubWithdraw.toNat,
       rippleCarriesArray 64 sOut2Val relayerFee.toNat]
      (by intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl | rfl | rfl | rfl <;> simp) pub
  have hBitChunk (m : Nat) (hm : m < 7) (val : Nat)
      (hElem : cs[m]'(by simpa [cs] using Nat.lt_trans hm (by decide)) = natBitsArray 64 val) :
      ∀ j < 64, priv[64 * m + j]?.getD gf192Zero = ofBit (natBit val j == 1) := fun j hj => by
    rw [hChunk m (Nat.lt_trans hm (by decide)) j hj, hElem, getD_natBitsArray 64 val j hj]
  have hCarryChunk (m : Nat) (hm : m < 12) (uVal vVal : Nat)
      (hElem : cs[m]'(by simpa [cs] using hm) = rippleCarriesArray 64 uVal vVal) :
      ∀ j < 64, priv[64 * m + j]?.getD gf192Zero =
        ofBit (decide (uVal % 2 ^ (j + 1) + vVal % 2 ^ (j + 1) ≥ 2 ^ (j + 1))) := fun j hj => by
    rw [hChunk m hm j hj, hElem, getD_rippleCarriesArray 64 uVal vVal j hj]
  have hW0 := hBitChunk 0 (by decide) vIn0.toNat rfl
  have hW1 := hBitChunk 1 (by decide) vIn1.toNat rfl
  have hW2 := hBitChunk 2 (by decide) vOut0.toNat rfl
  have hW3 := hBitChunk 3 (by decide) vOut1.toNat rfl
  have hW4 := hBitChunk 4 (by decide) pubDeposit.toNat rfl
  have hW5 := hBitChunk 5 (by decide) pubWithdraw.toNat rfl
  have hW6 := hBitChunk 6 (by decide) relayerFee.toNat rfl
  have hC7 := hCarryChunk 7 (by decide) vIn0.toNat vIn1.toNat rfl
  have hC8 := hCarryChunk 8 (by decide) sIn1Val pubDeposit.toNat rfl
  have hC9 := hCarryChunk 9 (by decide) vOut0.toNat vOut1.toNat rfl
  have hC10 := hCarryChunk 10 (by decide) sOut1Val pubWithdraw.toNat rfl
  have hC11 := hCarryChunk 11 (by decide) sOut2Val relayerFee.toNat rfl
  have hPackEq (off : Nat) (u : UInt64)
      (hW : ∀ j < 64, priv[off + j]?.getD gf192Zero = ofBit (natBit u.toNat j == 1)) :
      evalAff (packLaneAff 64 (fun j => affWire (off + j))) pub priv = laneWord u := by
    apply (packLaneAff_eq_laneWord_iff 64 (by decide) (fun j => affWire (off + j)) pub priv u
      (fun j hj => by rw [evalAff_wire, hW j hj]; exact isGf192Bit_ofBit _) u.toNat_lt).mpr
    rw [bitsEvalNat_of_natBit 64 u.toNat off pub priv hW, Nat.mod_eq_of_lt u.toNat_lt]
  have hEqDep : rowHolds (eqRow (packLaneAff 64 (fun j => affWire (256 + j))) (affInput 20)) pub priv := by
    rw [eqRow_iff, evalAff_input, hPub20]; exact hPackEq 256 pubDeposit (by simpa using hW4)
  have hEqWit : rowHolds (eqRow (packLaneAff 64 (fun j => affWire (320 + j))) (affInput 21)) pub priv := by
    rw [eqRow_iff, evalAff_input, hPub21]; exact hPackEq 320 pubWithdraw (by simpa using hW5)
  have hEqFee : rowHolds (eqRow (packLaneAff 64 (fun j => affWire (384 + j))) (affInput 22)) pub priv := by
    rw [eqRow_iff, evalAff_input, hPub22]; exact hPackEq 384 relayerFee (by simpa using hW6)
  obtain ⟨hR1, hZ1, _, _, hSIn1Bit⟩ := nonOverflowRipple_complete 63
    (fun j => affWire j) (fun j => affWire (64 + j)) 448 pub priv vIn0.toNat vIn1.toNat
    (by omega)
    (fun j hj => by rw [evalAff_wire]; simpa using hW0 j hj)
    (fun j hj => by rw [evalAff_wire]; simpa using hW1 j hj)
    (by simpa using hC7)
  obtain ⟨hR2, hZ2, hTotInBits, hTotInVal, _⟩ := nonOverflowRipple_complete 63
    (rippleSumAff (fun j => affWire j) (fun j => affWire (64 + j)) 448)
    (fun j => affWire (256 + j)) 512 pub priv sIn1Val pubDeposit.toNat
    hNoOverflow hSIn1Bit
    (fun j hj => by rw [evalAff_wire]; simpa using hW4 j hj)
    (by simpa using hC8)
  obtain ⟨hR3, hZ3, _, _, hSOut1Bit⟩ := nonOverflowRipple_complete 63
    (fun j => affWire (128 + j)) (fun j => affWire (192 + j)) 576 pub priv vOut0.toNat vOut1.toNat
    (by omega)
    (fun j hj => by rw [evalAff_wire]; simpa using hW2 j hj)
    (fun j hj => by rw [evalAff_wire]; simpa using hW3 j hj)
    (by simpa using hC9)
  obtain ⟨hR4, hZ4, _, _, hSOut2Bit⟩ := nonOverflowRipple_complete 63
    (rippleSumAff (fun j => affWire (128 + j)) (fun j => affWire (192 + j)) 576)
    (fun j => affWire (320 + j)) 640 pub priv sOut1Val pubWithdraw.toNat
    (by omega) hSOut1Bit
    (fun j hj => by rw [evalAff_wire]; simpa using hW5 j hj)
    (by simpa using hC10)
  obtain ⟨hR5, hZ5, hTotOutBits, hTotOutVal, _⟩ := nonOverflowRipple_complete 63
    (rippleSumAff (rippleSumAff (fun j => affWire (128 + j)) (fun j => affWire (192 + j)) 576)
      (fun j => affWire (320 + j)) 640)
    (fun j => affWire (384 + j)) 704 pub priv sOut2Val relayerFee.toNat
    (by omega) hSOut2Bit
    (fun j hj => by rw [evalAff_wire]; simpa using hW6 j hj)
    (by simpa using hC11)
  have hBalRow : rowHolds
      (eqRow (packLaneAff 64 (rippleSumAff (rippleSumAff (fun j => affWire j) (fun j => affWire (64 + j)) 448)
                                (fun j => affWire (256 + j)) 512))
             (packLaneAff 64 (rippleSumAff (rippleSumAff (rippleSumAff (fun j => affWire (128 + j)) (fun j => affWire (192 + j)) 576)
                                (fun j => affWire (320 + j)) 640) (fun j => affWire (384 + j)) 704)))
      pub priv := by
    rw [eqRow_iff, packLaneAff_eval 64 (by decide) _ pub priv hTotInBits,
        packLaneAff_eval 64 (by decide) _ pub priv hTotOutBits, hTotInVal, hTotOutVal]
    dsimp [sIn1Val, sOut1Val, sOut2Val]
    rw [hBalance]
  refine ⟨?_, amountRep_of_natBit priv 0 vIn0 hW0, amountRep_of_natBit priv 64 vIn1 hW1,
    amountRep_of_natBit priv 128 vOut0 hW2, amountRep_of_natBit priv 192 vOut1 hW3⟩
  rw [ProvableCircuit.evalClear_iff_rows]
  intro g hg
  simp only [w2JoinSplitCircuit, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with (((((((((((hB | (rfl | rfl | rfl)) | h1) | rfl) | h2) | rfl) | h3) | rfl) | h4) | rfl) | h5) | rfl) | rfl
  · exact hBools g hB
  · exact hEqDep
  · exact hEqWit
  · exact hEqFee
  · exact hR1 g h1
  · exact hZ1
  · exact hR2 g h2
  · exact hZ2
  · exact hR3 g h3
  · exact hZ3
  · exact hR4 g h4
  · exact hZ4
  · exact hR5 g h5
  · exact hZ5
  · exact hBalRow

/-- **Universal Completeness of `w2JoinSplitCircuit`**:
For EVERY 23-word public JoinSplit header whose slots `20..22` equal
`(laneWord pubDeposit, laneWord pubWithdraw, laneWord relayerFee)` and EVERY
64-bit note tuple `(vIn0, vIn1, vOut0, vOut1)` satisfying non-overflowing `ℕ`
conservation (`vIn0 + vIn1 + pubDeposit < 2^64` and
`vIn0 + vIn1 + pubDeposit = vOut0 + vOut1 + pubWithdraw + relayerFee`),
`w2BuildPrivWires` satisfies `w2JoinSplitCircuit`. -/
theorem w2JoinSplitCircuit_complete
    (pub : Array W) (vIn0 vIn1 vOut0 vOut1 pubDeposit pubWithdraw relayerFee : UInt64)
    (hPub20 : pub[20]?.getD gf192Zero = laneWord pubDeposit)
    (hPub21 : pub[21]?.getD gf192Zero = laneWord pubWithdraw)
    (hPub22 : pub[22]?.getD gf192Zero = laneWord relayerFee)
    (hNoOverflow : vIn0.toNat + vIn1.toNat + pubDeposit.toNat < 2 ^ 64)
    (hBalance : vIn0.toNat + vIn1.toNat + pubDeposit.toNat =
      vOut0.toNat + vOut1.toNat + pubWithdraw.toNat + relayerFee.toNat) :
    w2JoinSplitCircuit.evalClear gf192RingModel pub
      (w2BuildPrivWires vIn0 vIn1 vOut0 vOut1 pubDeposit pubWithdraw relayerFee) = true := by
  exact (w2Amounts_complete pub vIn0 vIn1 vOut0 vOut1 pubDeposit pubWithdraw relayerFee _
    hPub20 hPub21 hPub22 hNoOverflow hBalance (fun _ _ => rfl)).1

/-! ## 8. Workload 3 (`w3Mxfp4Circuit`): Private 32-Weight OCP E2M1 MXFP4 Dot-Product & Quantization -/

/-- Exact 3-product polynomial decoder for OCP MX v1.0 §5.3.3 twice-E2M1 magnitude
`[0, 1, 2, 3, 4, 6, 8, 12]` from 3 Boolean magnitude bits `(b0, b1, b2)`. -/
@[expose] def ocpDecodeRows (b : Nat → SparseAffine W) (dOff : Nat) : List (GateRow W) :=
  [prodRow (b 0) (b 2) dOff,
   prodRow (b 1) (b 2) (dOff + 1),
   prodRow (b 0) (affWire (dOff + 1)) (dOff + 2)]

@[expose] def ocpMagBitAff (b : Nat → SparseAffine W) (dOff : Nat) : Nat → SparseAffine W
  | 0 => affAdd (b 0) (affWire dOff)
  | 1 => affAdd (affAdd (b 1) (affWire (dOff + 1))) (affAdd (affWire dOff) (affWire (dOff + 2)))
  | 2 => affAdd (affAdd (b 2) (affWire (dOff + 1))) (affWire (dOff + 2))
  | _ => affWire (dOff + 1)

private def ocpDecodeNat (n : Nat) : Int :=
  let mag : Int := match n % 8 with
    | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 6 | 6 => 8 | _ => 12
  if n < 8 then mag else -mag

private theorem ocpDecodeTwiceE2M1_eq_nat :
    ∀ nib : Fin 16, ocpDecodeTwiceE2M1 nib = ocpDecodeNat nib.val := by
  decide

theorem ocpDecodeRows_sound (b : Nat → SparseAffine W) (dOff : Nat) (pub priv : Array W)
    (hRows : ∀ g ∈ ocpDecodeRows b dOff, rowHolds g pub priv)
    (hBits : ∀ j < 4, IsGf192Bit (evalAff (b j) pub priv)) :
    (∀ r < 4, IsGf192Bit (evalAff (ocpMagBitAff b dOff r) pub priv)) ∧
      let mag := bitsEvalNat 4 (ocpMagBitAff b dOff) pub priv
      let sign := gf192BitNat (evalAff (b 3) pub priv)
      mag ≤ 12 ∧
      (if sign = 1 then -(Int.ofNat mag) else Int.ofNat mag) =
        ocpDecodeTwiceE2M1 ⟨bitsEvalNat 4 b pub priv, bitsEvalNat_lt 4 b pub priv⟩ := by
  have hP02 : rowHolds (prodRow (b 0) (b 2) dOff) pub priv := hRows _ (by simp [ocpDecodeRows])
  have hP12 : rowHolds (prodRow (b 1) (b 2) (dOff + 1)) pub priv := hRows _ (by simp [ocpDecodeRows])
  have hP012 : rowHolds (prodRow (b 0) (affWire (dOff + 1)) (dOff + 2)) pub priv :=
    hRows _ (by simp [ocpDecodeRows])
  rw [prodRow_iff] at hP02 hP12 hP012
  have hb0 := hBits 0 (by decide)
  have hb1 := hBits 1 (by decide)
  have hb2 := hBits 2 (by decide)
  have hb3 := hBits 3 (by decide)
  rw [ocpDecodeTwiceE2M1_eq_nat]
  dsimp only
  rcases hb0 with e0 | e0 <;> rcases hb1 with e1 | e1 <;>
    rcases hb2 with e2 | e2 <;> rcases hb3 with e3 | e3
  all_goals
    have w0 : priv[dOff]?.getD gf192Zero = _ := hP02
    have w1 : priv[dOff + 1]?.getD gf192Zero = _ := hP12
    have w2 : priv[dOff + 2]?.getD gf192Zero = _ := hP012
    rw [e0, e2] at w0
    rw [e1, e2] at w1
    rw [evalAff_wire, w1, e0] at w2
    refine ⟨?_, ?_⟩
    · intro r hr
      rcases (show r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 by omega) with rfl | rfl | rfl | rfl
      all_goals
        simp [ocpMagBitAff, IsGf192Bit, e0, e1, e2, w0, w1, w2]
    · simp only [bitsEvalNat, ocpMagBitAff, evalAff_add, evalAff_wire, e0, e1, e2, e3, w0, w1, w2,
        gf192_zero_add, gf192_add_zero, gf192_add_self, gf192_zero_mul, gf192_mul_zero, gf192_one_mul,
        gf192BitNat, gf192_zero_ne_one, ↓reduceIte]
      decide

/-- 4-bit by `k`-bit unsigned multiplier (`k ≥ 4`) producing `(k + 4)`-bit unsigned
output via `4 * k` partial-product wires and three non-overflowing ripple adders
of widths `k + 2`, `k + 3`, and `k + 4` (`7 * k + 9` wires total). -/
@[expose] def mulKx4Wires (k : Nat) : Nat := 7 * k + 9

@[expose] def mulKx4Rows (k : Nat) (a : Nat → SparseAffine W) (b : Nat → SparseAffine W)
    (wOff : Nat) : List (GateRow W) :=
  let ppRows := (List.range 4).flatMap fun s =>
    (List.range k).map fun r => prodRow (a r) (b s) (wOff + s * k + r)
  let pp := fun s r => if r < k then affWire (wOff + s * k + r) else affZero
  let sh0 := fun j => pp 0 j
  let sh1 := fun j => match j with | 0 => affZero | j' + 1 => pp 1 j'
  let c1Off := wOff + 4 * k
  let s1 := rippleSumAff sh0 sh1 c1Off
  let sh2 := fun j => match j with | 0 => affZero | 1 => affZero | j' + 2 => pp 2 j'
  let c2Off := c1Off + (k + 2)
  let s2 := rippleSumAff (fun j => if j < k + 2 then s1 j else affZero) sh2 c2Off
  let sh3 := fun j => match j with | 0 => affZero | 1 => affZero | 2 => affZero | j' + 3 => pp 3 j'
  let c3Off := c2Off + (k + 3)
  ppRows ++
  rippleRows (k + 2) sh0 sh1 c1Off ++
  rippleRows (k + 3) (fun j => if j < k + 2 then s1 j else affZero) sh2 c2Off ++
  rippleRows (k + 4) (fun j => if j < k + 3 then s2 j else affZero) sh3 c3Off

@[expose] def mulKx4OutAff (k : Nat) (_a _b : Nat → SparseAffine W) (wOff : Nat) :
    Nat → SparseAffine W :=
  let pp := fun s r => if r < k then affWire (wOff + s * k + r) else affZero
  let sh0 := fun j => pp 0 j
  let sh1 := fun j => match j with | 0 => affZero | j' + 1 => pp 1 j'
  let c1Off := wOff + 4 * k
  let s1 := rippleSumAff sh0 sh1 c1Off
  let sh2 := fun j => match j with | 0 => affZero | 1 => affZero | j' + 2 => pp 2 j'
  let c2Off := c1Off + (k + 2)
  let s2 := rippleSumAff (fun j => if j < k + 2 then s1 j else affZero) sh2 c2Off
  let sh3 := fun j => match j with | 0 => affZero | 1 => affZero | 2 => affZero | j' + 3 => pp 3 j'
  let c3Off := c2Off + (k + 3)
  rippleSumAff (fun j => if j < k + 3 then s2 j else affZero) sh3 c3Off

private theorem bitsEvalNat_pad_zero (k m : Nat) (hkm : k ≤ m)
    (f : Nat → SparseAffine W) (pub priv : Array W) :
    bitsEvalNat m (fun j => if j < k then f j else affZero) pub priv =
      bitsEvalNat k f pub priv := by
  induction m with
  | zero =>
    have : k = 0 := by omega
    subst this; rfl
  | succ m ih =>
    rcases Nat.lt_or_eq_of_le hkm with hlt | rfl
    · conv => lhs; unfold bitsEvalNat
      have hIf : ¬(m < k) := by omega
      simp only [hIf, ↓reduceIte, evalAff_zero, gf192BitNat, gf192_zero_ne_one,
        Nat.mul_zero, Nat.add_zero]
      exact ih (Nat.le_of_lt_succ hlt)
    · apply bitsEvalNat_congr
      intro j hj; simp [hj]

private theorem bitsEvalNat_trunc_eq (k m : Nat) (hkm : k ≤ m)
    (f : Nat → SparseAffine W) (pub priv : Array W)
    (hZero : ∀ j, k ≤ j → f j = affZero) :
    bitsEvalNat m f pub priv = bitsEvalNat k f pub priv := by
  rw [← bitsEvalNat_pad_zero k m hkm f pub priv]
  apply bitsEvalNat_congr
  intro j _
  by_cases hlt : j < k
  · simp only [hlt, ↓reduceIte]
  · simp only [hlt, ↓reduceIte, hZero j (by omega)]

private theorem bitsEvalNat_shift1 (k : Nat) (f : Nat → SparseAffine W) (pub priv : Array W) :
    bitsEvalNat (k + 1) (fun j => match j with | 0 => affZero | j' + 1 => f j') pub priv =
      2 * bitsEvalNat k f pub priv := by
  induction k with
  | zero => simp [bitsEvalNat, gf192BitNat, gf192One_ne_zero.symm]
  | succ k ih =>
    conv => lhs; unfold bitsEvalNat
    rw [ih]
    conv => rhs; unfold bitsEvalNat
    rw [Nat.pow_succ, Nat.mul_add, ← Nat.mul_assoc 2 (2 ^ k) _, Nat.mul_comm 2 (2 ^ k)]

private theorem bitsEvalNat_shift2 (k : Nat) (f : Nat → SparseAffine W) (pub priv : Array W) :
    bitsEvalNat (k + 2) (fun j => match j with | 0 => affZero | 1 => affZero | j' + 2 => f j') pub priv =
      4 * bitsEvalNat k f pub priv := by
  have hEq : (fun j => match j with | 0 => affZero | 1 => affZero | j' + 2 => f j') =
      (fun j => match j with
        | 0 => affZero
        | j' + 1 => (match j' with | 0 => affZero | j'' + 1 => f j'')) := by
    funext j; cases j with | zero => rfl | succ j' => cases j' <;> rfl
  rw [hEq, bitsEvalNat_shift1 (k + 1), bitsEvalNat_shift1 k]; omega

private theorem bitsEvalNat_shift3 (k : Nat) (f : Nat → SparseAffine W) (pub priv : Array W) :
    bitsEvalNat (k + 3)
        (fun j => match j with | 0 => affZero | 1 => affZero | 2 => affZero | j' + 3 => f j')
        pub priv =
      8 * bitsEvalNat k f pub priv := by
  have hEq : (fun j => match j with | 0 => affZero | 1 => affZero | 2 => affZero | j' + 3 => f j') =
      (fun j => match j with
        | 0 => affZero
        | j' + 1 => (match j' with | 0 => affZero | 1 => affZero | j'' + 2 => f j'')) := by
    funext j; cases j with | zero => rfl | succ j' => cases j' with | zero => rfl | succ j'' => cases j'' <;> rfl
  rw [hEq, bitsEvalNat_shift1 (k + 2), bitsEvalNat_shift2 k]; omega

theorem mulKx4Rows_sound (k : Nat) (a b : Nat → SparseAffine W) (wOff : Nat)
    (pub priv : Array W)
    (hRows : ∀ g ∈ mulKx4Rows k a b wOff, rowHolds g pub priv)
    (ha : ∀ r < k, IsGf192Bit (evalAff (a r) pub priv))
    (hb : ∀ s < 4, IsGf192Bit (evalAff (b s) pub priv)) :
    (∀ j < k + 4, IsGf192Bit (evalAff (mulKx4OutAff k a b wOff j) pub priv)) ∧
      bitsEvalNat (k + 4) (mulKx4OutAff k a b wOff) pub priv =
        bitsEvalNat k a pub priv * bitsEvalNat 4 b pub priv := by
  let pp := fun s r => if r < k then affWire (wOff + s * k + r) else affZero
  have hPp : ∀ s < 4,
      (∀ r < k, IsGf192Bit (evalAff (pp s r) pub priv)) ∧
      bitsEvalNat k (pp s) pub priv =
        bitsEvalNat k a pub priv * gf192BitNat (evalAff (b s) pub priv) := by
    intro s hs
    have hEach : ∀ r < k,
        IsGf192Bit (evalAff (pp s r) pub priv) ∧
        gf192BitNat (evalAff (pp s r) pub priv) =
          gf192BitNat (evalAff (a r) pub priv) * gf192BitNat (evalAff (b s) pub priv) := by
      intro r hr
      have hG : rowHolds (prodRow (a r) (b s) (wOff + s * k + r)) pub priv := by
        apply hRows
        simp only [mulKx4Rows, List.mem_append]
        left; left; left
        exact List.mem_flatMap.mpr ⟨s, List.mem_range.mpr hs,
          List.mem_map.mpr ⟨r, List.mem_range.mpr hr, rfl⟩⟩
      rw [prodRow_iff] at hG
      dsimp only [pp]
      simp only [hr, ↓reduceIte, evalAff_wire, hG]
      exact isGf192Bit_mul (ha r hr) (hb s hs)
    refine ⟨fun r hr => (hEach r hr).1, ?_⟩
    have hScale : ∀ m ≤ k,
        bitsEvalNat m (pp s) pub priv =
          bitsEvalNat m a pub priv * gf192BitNat (evalAff (b s) pub priv) := by
      intro m hm
      induction m with
      | zero => simp [bitsEvalNat]
      | succ m ih =>
        rw [bitsEvalNat, bitsEvalNat, ih (Nat.le_of_succ_le hm), (hEach m hm).2,
            Nat.add_mul, Nat.mul_assoc]
    exact hScale k (Nat.le_refl k)
  let sh0 := fun j => pp 0 j
  let sh1 := fun j => match j with | 0 => affZero | j' + 1 => pp 1 j'
  let c1Off := wOff + 4 * k
  let s1 := rippleSumAff sh0 sh1 c1Off
  have hSh0Bits : ∀ j < k + 2, IsGf192Bit (evalAff (sh0 j) pub priv) := by
    intro j _
    by_cases hlt : j < k
    · exact (hPp 0 (by decide)).1 j hlt
    · dsimp only [sh0, pp]; simp only [hlt, ↓reduceIte]; exact Or.inl rfl
  have hSh1Bits : ∀ j < k + 2, IsGf192Bit (evalAff (sh1 j) pub priv) := by
    intro j _; cases j with
    | zero => exact Or.inl rfl
    | succ j' =>
      dsimp only [sh1]
      by_cases hlt : j' < k
      · exact (hPp 1 (by decide)).1 j' hlt
      · dsimp only [pp]; simp only [hlt, ↓reduceIte]; exact Or.inl rfl
  obtain ⟨_, hS1Bits, hEq1⟩ := rippleRows_sound (k + 2) sh0 sh1 c1Off pub priv
    (fun g hg => hRows g (by simp only [mulKx4Rows, List.mem_append]; left; left; right; exact hg))
    hSh0Bits hSh1Bits
  have hPpZero : ∀ s j, k ≤ j → pp s j = affZero := by
    intro s j hj
    dsimp only [pp]
    have hNot : ¬(j < k) := by omega
    simp only [hNot, ↓reduceIte]
  have hSh0Val : bitsEvalNat (k + 2) sh0 pub priv = bitsEvalNat k (pp 0) pub priv :=
    bitsEvalNat_trunc_eq k (k + 2) (by omega) (pp 0) pub priv (hPpZero 0)
  have hSh1Val : bitsEvalNat (k + 2) sh1 pub priv = 2 * bitsEvalNat k (pp 1) pub priv := by
    rw [bitsEvalNat_shift1 (k + 1) (pp 1) pub priv]
    exact congrArg (2 * ·) (bitsEvalNat_trunc_eq k (k + 1) (by omega) (pp 1) pub priv (hPpZero 1))
  have hA_lt := bitsEvalNat_lt k a pub priv
  have hB0_le : gf192BitNat (evalAff (b 0) pub priv) ≤ 1 := by
    have := gf192BitNat_lt_two (w := evalAff (b 0) pub priv); omega
  have hB1_le : gf192BitNat (evalAff (b 1) pub priv) ≤ 1 := by
    have := gf192BitNat_lt_two (w := evalAff (b 1) pub priv); omega
  have hSum1Lt : bitsEvalNat (k + 2) sh0 pub priv + bitsEvalNat (k + 2) sh1 pub priv < 2 ^ (k + 2) := by
    rw [hSh0Val, hSh1Val, (hPp 0 (by decide)).2, (hPp 1 (by decide)).2,
        Nat.pow_succ, Nat.pow_succ]
    have m0 := Nat.mul_le_mul_left (bitsEvalNat k a pub priv) hB0_le
    have m1 := Nat.mul_le_mul_left (bitsEvalNat k a pub priv) hB1_le
    rw [Nat.mul_one] at m0 m1
    omega
  have hC1Zero : gf192BitNat (evalAff (rippleCarryAff c1Off (k + 2)) pub priv) = 0 := by
    rcases (show gf192BitNat (evalAff (rippleCarryAff c1Off (k + 2)) pub priv) = 0 ∨
                 gf192BitNat (evalAff (rippleCarryAff c1Off (k + 2)) pub priv) = 1 by
            have := gf192BitNat_lt_two (w := evalAff (rippleCarryAff c1Off (k + 2)) pub priv); omega) with h0 | h1
    · exact h0
    · rw [h1, Nat.mul_one] at hEq1; omega
  simp only [hC1Zero, Nat.mul_zero, Nat.add_zero] at hEq1
  change _ = bitsEvalNat (k + 2) s1 pub priv at hEq1
  let sh2 := fun j => match j with | 0 => affZero | 1 => affZero | j' + 2 => pp 2 j'
  let c2Off := c1Off + (k + 2)
  let s1Pad := fun j => if j < k + 2 then s1 j else affZero
  let s2 := rippleSumAff s1Pad sh2 c2Off
  have hS1PadBits : ∀ j < k + 3, IsGf192Bit (evalAff (s1Pad j) pub priv) := by
    intro j _
    by_cases hlt : j < k + 2
    · dsimp only [s1Pad]; simp only [hlt, ↓reduceIte]; exact hS1Bits j hlt
    · dsimp only [s1Pad]; simp only [hlt, ↓reduceIte]; exact Or.inl rfl
  have hSh2Bits : ∀ j < k + 3, IsGf192Bit (evalAff (sh2 j) pub priv) := by
    intro j _; cases j with
    | zero => exact Or.inl rfl
    | succ j1 => cases j1 with
      | zero => exact Or.inl rfl
      | succ j2 =>
        dsimp only [sh2]
        by_cases hlt : j2 < k
        · exact (hPp 2 (by decide)).1 j2 hlt
        · dsimp only [pp]; simp only [hlt, ↓reduceIte]; exact Or.inl rfl
  obtain ⟨_, hS2Bits, hEq2⟩ := rippleRows_sound (k + 3) s1Pad sh2 c2Off pub priv
    (fun g hg => hRows g (by simp only [mulKx4Rows, List.mem_append]; left; right; exact hg))
    hS1PadBits hSh2Bits
  have hS1PadVal : bitsEvalNat (k + 3) s1Pad pub priv = bitsEvalNat (k + 2) s1 pub priv :=
    bitsEvalNat_pad_zero (k + 2) (k + 3) (by omega) s1 pub priv
  have hSh2Val : bitsEvalNat (k + 3) sh2 pub priv = 4 * bitsEvalNat k (pp 2) pub priv := by
    rw [bitsEvalNat_shift2 (k + 1) (pp 2) pub priv]
    exact congrArg (4 * ·) (bitsEvalNat_trunc_eq k (k + 1) (by omega) (pp 2) pub priv (hPpZero 2))
  have hB2_le : gf192BitNat (evalAff (b 2) pub priv) ≤ 1 := by
    have := gf192BitNat_lt_two (w := evalAff (b 2) pub priv); omega
  have hSum2Lt : bitsEvalNat (k + 3) s1Pad pub priv + bitsEvalNat (k + 3) sh2 pub priv < 2 ^ (k + 3) := by
    rw [hS1PadVal, ← hEq1, hSh0Val, hSh1Val, hSh2Val,
        (hPp 0 (by decide)).2, (hPp 1 (by decide)).2, (hPp 2 (by decide)).2,
        Nat.pow_succ, Nat.pow_succ, Nat.pow_succ]
    have m0 := Nat.mul_le_mul_left (bitsEvalNat k a pub priv) hB0_le
    have m1 := Nat.mul_le_mul_left (bitsEvalNat k a pub priv) hB1_le
    have m2 := Nat.mul_le_mul_left (bitsEvalNat k a pub priv) hB2_le
    rw [Nat.mul_one] at m0 m1 m2
    omega
  have hC2Zero : gf192BitNat (evalAff (rippleCarryAff c2Off (k + 3)) pub priv) = 0 := by
    rcases (show gf192BitNat (evalAff (rippleCarryAff c2Off (k + 3)) pub priv) = 0 ∨
                 gf192BitNat (evalAff (rippleCarryAff c2Off (k + 3)) pub priv) = 1 by
            have := gf192BitNat_lt_two (w := evalAff (rippleCarryAff c2Off (k + 3)) pub priv); omega) with h0 | h1
    · exact h0
    · rw [h1, Nat.mul_one] at hEq2; omega
  simp only [hC2Zero, Nat.mul_zero, Nat.add_zero] at hEq2
  change _ = bitsEvalNat (k + 3) s2 pub priv at hEq2
  let sh3 := fun j => match j with | 0 => affZero | 1 => affZero | 2 => affZero | j' + 3 => pp 3 j'
  let c3Off := c2Off + (k + 3)
  let s2Pad := fun j => if j < k + 3 then s2 j else affZero
  have hS2PadBits : ∀ j < k + 4, IsGf192Bit (evalAff (s2Pad j) pub priv) := by
    intro j _
    by_cases hlt : j < k + 3
    · dsimp only [s2Pad]; simp only [hlt, ↓reduceIte]; exact hS2Bits j hlt
    · dsimp only [s2Pad]; simp only [hlt, ↓reduceIte]; exact Or.inl rfl
  have hSh3Bits : ∀ j < k + 4, IsGf192Bit (evalAff (sh3 j) pub priv) := by
    intro j _; cases j with
    | zero => exact Or.inl rfl
    | succ j1 => cases j1 with
      | zero => exact Or.inl rfl
      | succ j2 => cases j2 with
        | zero => exact Or.inl rfl
        | succ j3 =>
          dsimp only [sh3]
          by_cases hlt : j3 < k
          · exact (hPp 3 (by decide)).1 j3 hlt
          · dsimp only [pp]; simp only [hlt, ↓reduceIte]; exact Or.inl rfl
  obtain ⟨_, hOutBits, hEq3⟩ := rippleRows_sound (k + 4) s2Pad sh3 c3Off pub priv
    (fun g hg => hRows g (by simp only [mulKx4Rows, List.mem_append]; right; exact hg))
    hS2PadBits hSh3Bits
  have hS2PadVal : bitsEvalNat (k + 4) s2Pad pub priv = bitsEvalNat (k + 3) s2 pub priv :=
    bitsEvalNat_pad_zero (k + 3) (k + 4) (by omega) s2 pub priv
  have hSh3Val : bitsEvalNat (k + 4) sh3 pub priv = 8 * bitsEvalNat k (pp 3) pub priv := by
    rw [bitsEvalNat_shift3 (k + 1) (pp 3) pub priv]
    exact congrArg (8 * ·) (bitsEvalNat_trunc_eq k (k + 1) (by omega) (pp 3) pub priv (hPpZero 3))
  have hB3_le : gf192BitNat (evalAff (b 3) pub priv) ≤ 1 := by
    have := gf192BitNat_lt_two (w := evalAff (b 3) pub priv); omega
  have hSum3Lt : bitsEvalNat (k + 4) s2Pad pub priv + bitsEvalNat (k + 4) sh3 pub priv < 2 ^ (k + 4) := by
    rw [hS2PadVal, ← hEq2, hS1PadVal, ← hEq1, hSh0Val, hSh1Val, hSh2Val, hSh3Val,
        (hPp 0 (by decide)).2, (hPp 1 (by decide)).2, (hPp 2 (by decide)).2, (hPp 3 (by decide)).2,
        Nat.pow_succ, Nat.pow_succ, Nat.pow_succ, Nat.pow_succ]
    have m0 := Nat.mul_le_mul_left (bitsEvalNat k a pub priv) hB0_le
    have m1 := Nat.mul_le_mul_left (bitsEvalNat k a pub priv) hB1_le
    have m2 := Nat.mul_le_mul_left (bitsEvalNat k a pub priv) hB2_le
    have m3 := Nat.mul_le_mul_left (bitsEvalNat k a pub priv) hB3_le
    rw [Nat.mul_one] at m0 m1 m2 m3
    omega
  have hC3Zero : gf192BitNat (evalAff (rippleCarryAff c3Off (k + 4)) pub priv) = 0 := by
    rcases (show gf192BitNat (evalAff (rippleCarryAff c3Off (k + 4)) pub priv) = 0 ∨
                 gf192BitNat (evalAff (rippleCarryAff c3Off (k + 4)) pub priv) = 1 by
            have := gf192BitNat_lt_two (w := evalAff (rippleCarryAff c3Off (k + 4)) pub priv); omega) with h0 | h1
    · exact h0
    · rw [h1, Nat.mul_one] at hEq3; omega
  simp only [hC3Zero, Nat.mul_zero, Nat.add_zero] at hEq3
  refine ⟨hOutBits, ?_⟩
  change bitsEvalNat (k + 4) (rippleSumAff s2Pad sh3 c3Off) pub priv = _
  rw [← hEq3, hS2PadVal, ← hEq2, hS1PadVal, ← hEq1, hSh0Val, hSh1Val, hSh2Val, hSh3Val,
      (hPp 0 (by decide)).2, (hPp 1 (by decide)).2, (hPp 2 (by decide)).2, (hPp 3 (by decide)).2]
  simp only [bitsEvalNat, Nat.zero_add, Nat.pow_zero, Nat.one_mul, Nat.mul_add, Nat.mul_left_comm]

/-- Round-to-even characterization for divisor `8`:
`q = roundEven n 8` iff `n = 8 * q + r` with `|r| < 4 ∨ (|r| = 4 ∧ q % 2 = 0)`. -/
theorem roundEven_eight_iff (n q : Int) :
    roundEven n 8 = q ↔
      let r := n - 8 * q
      r.natAbs < 4 ∨ (r.natAbs = 4 ∧ q % 2 = 0) := by
  unfold roundEven
  dsimp only
  have hMod0 : 0 ≤ n % 8 := Int.emod_nonneg n (by decide)
  have hMod8 : n % 8 < 8 := Int.emod_lt_of_pos n (by decide)
  let q0 := n / 8
  let m := n % 8
  change (if (decide (2 * m > 8) || (2 * m == 8 && (q0 % 2 != 0))) = true then q0 + 1 else q0) = q ↔
    (n - 8 * q).natAbs < 4 ∨ ((n - 8 * q).natAbs = 4 ∧ q % 2 = 0)
  have hN : n = 8 * q0 + m := by dsimp [q0, m]; omega
  rcases (show m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 by omega) with
    hm | hm | hm | hm | hm | hm | hm | hm
  all_goals
    rw [hN, hm]
    by_cases hPar : q0 % 2 = 0 <;> simp [hPar] <;> omega

/-- Per-lane wire footprint for `w3Mxfp4Circuit`:
- `3` wires for `x` OCP E2M1 decode
- `3` wires for `w` OCP E2M1 decode
- `mulKx4Wires 4 = 37` wires for 4x4 magnitude product `mag_x * mag_w`
- `8` wires for sign-split `negBit_r = (sx + sw) * prod_r` (`posBit_r = prod_r + negBit_r`)
Total: `51` wires per lane (`32 * 51 = 1632` wires across 32 lanes). -/
@[expose] def w3LaneWires : Nat := 51

@[expose] def w3LaneBase (i : Nat) : Nat := 256 + i * w3LaneWires

@[expose] def w3XBitAff (i r : Nat) : SparseAffine W := affWire (4 * i + r)
@[expose] def w3WBitAff (i r : Nat) : SparseAffine W := affWire (128 + 4 * i + r)

@[expose] def w3LaneProdAff (i : Nat) : Nat → SparseAffine W :=
  let base := w3LaneBase i
  mulKx4OutAff 4 (ocpMagBitAff (w3XBitAff i) base) (ocpMagBitAff (w3WBitAff i) (base + 3)) (base + 6)

@[expose] def w3LaneNegBitAff (i r : Nat) : SparseAffine W :=
  if r < 8 then affWire (w3LaneBase i + 43 + r) else affZero

@[expose] def w3LanePosBitAff (i r : Nat) : SparseAffine W :=
  if r < 8 then affAdd (w3LaneProdAff i r) (affWire (w3LaneBase i + 43 + r)) else affZero

@[expose] def w3LaneRows (i : Nat) : List (GateRow W) :=
  let base := w3LaneBase i
  let xb := w3XBitAff i
  let wb := w3WBitAff i
  let xm := ocpMagBitAff xb base
  let wm := ocpMagBitAff wb (base + 3)
  let prod := mulKx4OutAff 4 xm wm (base + 6)
  let negSign := affAdd (xb 3) (wb 3)
  ocpDecodeRows xb base ++
  ocpDecodeRows wb (base + 3) ++
  mulKx4Rows 4 xm wm (base + 6) ++
  (List.range 8).map (fun r => prodRow negSign (prod r) (base + 43 + r))

/-- Sequential 16-bit ripple-carry accumulator summing `count` unsigned bit-vectors. -/
@[expose] def sumChainAff (f : Nat → Nat → SparseAffine W) (cBase : Nat) :
    Nat → Nat → SparseAffine W
  | 0, j => f 0 j
  | n + 1, j => rippleSumAff (sumChainAff f cBase n) (f (n + 1)) (cBase + n * 16) j

@[expose] def sumChainRows (f : Nat → Nat → SparseAffine W) (cBase : Nat) :
    Nat → List (GateRow W)
  | 0 => []
  | n + 1 =>
    sumChainRows f cBase n ++
    rippleRows 16 (sumChainAff f cBase n) (f (n + 1)) (cBase + n * 16)

theorem sumChainRows_sound (n : Nat) (f : Nat → Nat → SparseAffine W) (cBase : Nat)
    (pub priv : Array W)
    (hRows : ∀ g ∈ sumChainRows f cBase n, rowHolds g pub priv)
    (hfBits : ∀ i ≤ n, ∀ j < 16, IsGf192Bit (evalAff (f i j) pub priv))
    (hfBound : (List.range (n + 1)).foldl (fun acc i => acc + bitsEvalNat 16 (f i) pub priv) 0 < 2 ^ 16) :
    (∀ j < 16, IsGf192Bit (evalAff (sumChainAff f cBase n j) pub priv)) ∧
    bitsEvalNat 16 (sumChainAff f cBase n) pub priv =
      (List.range (n + 1)).foldl (fun acc i => acc + bitsEvalNat 16 (f i) pub priv) 0 := by
  induction n with
  | zero =>
    refine ⟨hfBits 0 (Nat.le_refl 0), ?_⟩
    simp [sumChainAff]
  | succ n ih =>
    have hPreBound : (List.range (n + 1)).foldl (fun acc i => acc + bitsEvalNat 16 (f i) pub priv) 0 < 2 ^ 16 := by
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil] at hfBound
      omega
    obtain ⟨hPrevBits, hPrevVal⟩ := ih
      (fun g hg => hRows g (by simp [sumChainRows, hg]))
      (fun i hi => hfBits i (Nat.le_succ_of_le hi))
      hPreBound
    obtain ⟨_, hNextBits, hRippleEq⟩ := rippleRows_sound 16
      (sumChainAff f cBase n) (f (n + 1)) (cBase + n * 16) pub priv
      (fun g hg => hRows g (by simp [sumChainRows, hg]))
      hPrevBits
      (hfBits (n + 1) (Nat.le_refl (n + 1)))
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil] at hfBound ⊢
    rw [← hPrevVal] at hfBound
    have hCarryZero : gf192BitNat (evalAff (rippleCarryAff (cBase + n * 16) 16) pub priv) = 0 := by
      omega
    rw [hCarryZero, Nat.mul_zero, Nat.add_zero] at hRippleEq
    exact ⟨hNextBits, hRippleEq.symm.trans (by rw [hPrevVal])⟩

/-- Wire layout of `w3Mxfp4Circuit` (`3216` wires total):
- `0..127`: `xPackLo, xPackHi` bits unpacked from `pubInputs[0], pubInputs[1]`
- `128..255`: private 32-weight OCP E2M1 nibbles (`128` secret bits)
- `256..1887`: `32 * 51 = 1632` lane decode/multiply/sign-split wires
- `1888..2383`: `31 * 16 = 496` positive-sum ripple carries (`posSum`)
- `2384..2879`: `31 * 16 = 496` negative-sum ripple carries (`negSum`)
- `2880..2883`: `scale` (`4` bits unpacked from `pubInputs[2]`)
- `2884..3004`: `mulKx4Wires 16 = 121` wires for `posScaled = posSum * scale` (`20` bits)
- `3005..3125`: `mulKx4Wires 16 = 121` wires for `negScaled = negSum * scale` (`20` bits)
- `3126..3143`: `qBias` (`18` bits unpacked from `pubInputs[3]`, `q = qBias - 65536`)
- `3144..3147`: `remBias` (`4` bits, `r = remBias - 4 ∈ [-4, 4]`)
- `3148..3149`: `2` tie-break wires `z12 = (1 + rb2)*(1 + rb1)`, `z012 = z12*(1 + rb0)`
- `3150..3215`: three 22-bit non-overflowing ripple adders (`3 * 22 = 66` wires -> `3216` total wires)
  verifying `posScaled + 524292 = negScaled + 8 * qBias + remBias`. -/
@[expose] def w3NumWires : Nat := 3216

@[expose] def constBitAff (c j : Nat) : SparseAffine W :=
  if natBit c j == 1 then affOne else affZero

theorem bitsEvalNat_constBitAff (k c : Nat) (hc : c < 2 ^ k) (pub priv : Array W) :
    (∀ j < k, IsGf192Bit (evalAff (constBitAff c j) pub priv)) ∧
      bitsEvalNat k (constBitAff c) pub priv = c := by
  refine ⟨fun j _ => by
    unfold constBitAff
    split
    · exact Or.inr rfl
    · exact Or.inl rfl, ?_⟩
  have hFold : ∀ m ≤ k,
      bitsEvalNat m (constBitAff c) pub priv =
        (List.range m).foldl (fun acc j => acc + 2 ^ j * natBit c j) 0 := by
    intro m hm
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [bitsEvalNat, ih (Nat.le_of_succ_le hm), List.range_succ, List.foldl_append,
          List.foldl_cons, List.foldl_nil]
      unfold constBitAff
      have hMod : natBit c m < 2 := Nat.mod_lt _ (by decide)
      rcases (show natBit c m = 0 ∨ natBit c m = 1 by omega) with h | h <;>
        simp [h, gf192BitNat]
  rw [hFold k (Nat.le_refl k), natBits_reconstruct k c, Nat.mod_eq_of_lt hc]

@[expose] def w3Mxfp4Circuit : ProvableCircuit W where
  numInputs := 4
  rows :=
    let sc := fun j => affWire (2880 + j)
    let posSum := sumChainAff w3LanePosBitAff 1888 31
    let negSum := sumChainAff w3LaneNegBitAff 2384 31
    let posScaled20 := mulKx4OutAff 16 posSum sc 2884
    let negScaled20 := mulKx4OutAff 16 negSum sc 3005
    let posScaled22 := fun j => if j < 20 then posScaled20 j else affZero
    let negScaled22 := fun j => if j < 20 then negScaled20 j else affZero
    let qb := fun j => affWire (3126 + j)
    let qbShift3 := fun j =>
      match j with
      | 0 => affZero | 1 => affZero | 2 => affZero
      | j' + 3 => if j' < 18 then qb j' else affZero
    let rb := fun j => affWire (3144 + j)
    let rb22 := fun j => if j < 4 then rb j else affZero
    let lhs := rippleSumAff posScaled22 (constBitAff 524292) 3150
    let rhs1 := rippleSumAff negScaled22 qbShift3 3172
    let rhs := rippleSumAff rhs1 rb22 3194
    boolRangeRows 0 256 ++
    [eqRow (packLaneAff 64 (fun j => affWire j)) (affInput 0),
     eqRow (packLaneAff 64 (fun j => affWire (64 + j))) (affInput 1)] ++
    (List.range 32).flatMap w3LaneRows ++
    sumChainRows w3LanePosBitAff 1888 31 ++
    sumChainRows w3LaneNegBitAff 2384 31 ++
    boolRangeRows 2880 4 ++
    [eqRow (packLaneAff 4 sc) (affInput 2)] ++
    mulKx4Rows 16 posSum sc 2884 ++
    mulKx4Rows 16 negSum sc 3005 ++
    boolRangeRows 3126 22 ++
    [eqRow (packLaneAff 18 qb) (affInput 3)] ++
    -- `remBias ≤ 8`: `rb 3` cannot coexist with `rb 2`, `rb 1`, or `rb 0`
    [⟨rb 3, rb 2, affZero⟩, ⟨rb 3, rb 1, affZero⟩, ⟨rb 3, rb 0, affZero⟩] ++
    -- Round-to-even tie break: when `rb 2 = rb 1 = rb 0 = 0` (`|r| = 4`), `qb 0 = 0` (`q % 2 = 0`)
    [prodRow (affAdd affOne (rb 2)) (affAdd affOne (rb 1)) 3148,
     prodRow (affWire 3148) (affAdd affOne (rb 0)) 3149,
     ⟨affWire 3149, qb 0, affZero⟩] ++
    rippleRows 22 posScaled22 (constBitAff 524292) 3150 ++ [zeroRow (affWire 3171)] ++
    rippleRows 22 negScaled22 qbShift3 3172 ++ [zeroRow (affWire 3193)] ++
    rippleRows 22 rhs1 rb22 3194 ++ [zeroRow (affWire 3215)] ++
    [eqRow (packLaneAff 22 lhs) (packLaneAff 22 rhs)]

@[expose] def packBlockHalf (b : OcpMxBlock17) (hi : Bool) : UInt64 :=
  let base := if hi then 8 else 0
  (List.finRange 8).foldl (fun acc (k : Fin 8) =>
    acc ||| ((b.payload[base + k.val]'(by
      have := k.isLt; cases hi <;> dsimp [base] <;> omega)).toUInt64 <<< UInt64.ofNat (8 * k.val))) 0

@[expose] def unpackHalfBlock (lo hi : UInt64) : OcpMxBlock17 :=
  ⟨Vector.ofFn fun k : Fin 16 =>
    let word := if k.val < 8 then lo else hi
    let sh := 8 * (k.val % 8)
    UInt8.ofNat ((word.toNat / 2 ^ sh) % 256), 128⟩

@[expose] def w3PubInputs (xLo xHi : UInt64) (scale : Nat) (q : Int) : Array W :=
  let qBias : Nat := (q + 65536).toNat
  #[laneWord xLo, laneWord xHi, laneWord (UInt64.ofNat scale), laneWord (UInt64.ofNat qBias)]

def ocpDecodeWitness (n : Nat) : Array W :=
  let b0 := natBit n 0 == 1
  let b1 := natBit n 1 == 1
  let b2 := natBit n 2 == 1
  #[ofBit (b0 && b2), ofBit (b1 && b2), ofBit (b0 && (b1 && b2))]

def mulKx4Witness (k aVal bVal : Nat) : Array W :=
  let pps := ((List.range 4).flatMap fun s =>
    (List.range k).map fun r => ofBit ((natBit aVal r == 1) && (natBit bVal s == 1))).toArray
  let pp0 := if natBit bVal 0 == 1 then aVal else 0
  let pp1 := if natBit bVal 1 == 1 then 2 * aVal else 0
  let pp2 := if natBit bVal 2 == 1 then 4 * aVal else 0
  let pp3 := if natBit bVal 3 == 1 then 8 * aVal else 0
  pps ++
  rippleCarriesArray (k + 2) pp0 pp1 ++
  rippleCarriesArray (k + 3) (pp0 + pp1) pp2 ++
  rippleCarriesArray (k + 4) (pp0 + pp1 + pp2) pp3

@[expose] def w3LaneTerm (xBlock wBlock : OcpMxBlock17) (i : Fin 32) : Nat × Nat × Array W :=
  let xn := (xBlock.nibble i).val
  let wn := (wBlock.nibble i).val
  let xv := ocpDecodeTwiceE2M1 (xBlock.nibble i)
  let wv := ocpDecodeTwiceE2M1 (wBlock.nibble i)
  let xm := xv.natAbs
  let wm := wv.natAbs
  let prod := xm * wm
  let neg := (natBit xn 3 == 1) != (natBit wn 3 == 1)
  let negVal := if neg then prod else 0
  let posVal := if neg then 0 else prod
  let wires :=
    ocpDecodeWitness xn ++
    ocpDecodeWitness wn ++
    mulKx4Witness 4 xm wm ++
    natBitsArray 8 negVal
  (posVal, negVal, wires)

/-- Carries and running sum after consuming lanes 0 through `n`. -/
@[expose] def sumSteps (v : Nat → Nat) (n : Nat) : Array W × Nat :=
  (List.range n).foldl (fun (acc, s) idx =>
    (acc ++ rippleCarriesArray 16 s (v (idx + 1)), s + v (idx + 1))) (#[], v 0)

@[expose] def w3BuildPrivWires (xBlock wBlock : OcpMxBlock17) (scale : Nat) : Array W :=
  let xLo := packBlockHalf xBlock false
  let xHi := packBlockHalf xBlock true
  let wLo := packBlockHalf wBlock false
  let wHi := packBlockHalf wBlock true
  let laneTerms := Array.ofFn (w3LaneTerm xBlock wBlock)
  let laneWires := laneTerms.foldl (fun acc t => acc ++ t.2.2) #[]
  let posStepCarries := sumSteps (fun i => (laneTerms[i]?.map (·.1)).getD 0) 31
  let negStepCarries := sumSteps (fun i => (laneTerms[i]?.map (·.2.1)).getD 0) 31
  let posSum := posStepCarries.2
  let negSum := negStepCarries.2
  let dot : Int := Int.ofNat posSum - Int.ofNat negSum
  let q : Int := roundEven (dot * Int.ofNat scale) 8
  let r : Int := dot * Int.ofNat scale - 8 * q
  let qBias : Nat := (q + 65536).toNat
  let remBias : Nat := (r + 4).toNat
  let rb0 := natBit remBias 0 == 1
  let rb1 := natBit remBias 1 == 1
  let rb2 := natBit remBias 2 == 1
  let z12 := (!rb2) && (!rb1)
  let z012 := z12 && (!rb0)
  let posScaled := posSum * scale
  let negScaled := negSum * scale
  natBitsArray 64 xLo.toNat ++
  natBitsArray 64 xHi.toNat ++
  natBitsArray 64 wLo.toNat ++
  natBitsArray 64 wHi.toNat ++
  laneWires ++
  posStepCarries.1 ++
  negStepCarries.1 ++
  natBitsArray 4 scale ++
  mulKx4Witness 16 posSum scale ++
  mulKx4Witness 16 negSum scale ++
  natBitsArray 18 qBias ++
  natBitsArray 4 remBias ++
  #[ofBit z12, ofBit z012] ++
  rippleCarriesArray 22 posScaled 524292 ++
  rippleCarriesArray 22 negScaled (8 * qBias) ++
  rippleCarriesArray 22 (negScaled + 8 * qBias) remBias

private theorem foldl_append_const_size {α β : Type} (xs : List α) (f : α → Array β)
    (m : Nat) (hf : ∀ x ∈ xs, (f x).size = m) (init : Array β) :
    (xs.foldl (fun acc x => acc ++ f x) init).size = init.size + xs.length * m := by
  induction xs generalizing init with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons, ih (fun y hy => hf y (List.mem_cons_of_mem x hy))]
    simp only [Array.size_append, hf x (List.mem_cons_self ..), List.length_cons, Nat.add_one_mul]
    omega

private theorem foldl_carries_size (xs : List Nat) (step : Nat → Nat) (init : Array W × Nat) :
    ((xs.foldl (fun (acc, s) idx =>
      (acc ++ rippleCarriesArray 16 s (step idx), s + step idx)) init).1).size =
      init.1.size + xs.length * 16 := by
  induction xs generalizing init with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons, ih]
    simp only [Array.size_append, rippleCarriesArray, Array.size_ofFn, List.length_cons]
    omega

/-- Index a rectangular bank laid out in row-major order by the witness builder. -/
private theorem flatMap_range_bank {α : Type} (n k : Nat) (f : Nat → Nat → α) :
    let bank := (List.range n).flatMap fun s => (List.range k).map (f s)
    bank.length = n * k ∧ ∀ s < n, ∀ r < k, bank[s * k + r]? = some (f s r) := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨hsize, hget⟩ := ih
    simp only [List.range_succ (n := n), List.flatMap_append, List.flatMap_cons,
      List.flatMap_nil, List.append_nil]
    refine ⟨by rw [List.length_append, hsize, List.length_map, List.length_range, Nat.succ_mul], ?_⟩
    intro s hs r hr
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hs) with h | rfl
    · have bound := Nat.mul_le_mul_right k h
      rw [Nat.succ_mul] at bound
      rw [List.getElem?_append_left (by rw [hsize]; omega), hget s h r hr]
    · rw [List.getElem?_append_right (by rw [hsize]; omega), hsize, Nat.add_sub_cancel_left,
        List.getElem?_map, List.getElem?_range hr]
      rfl

private theorem mulKx4Witness_size (k a b : Nat) :
    (mulKx4Witness k a b).size = mulKx4Wires k := by
  have hPps : (((List.range 4).flatMap fun s =>
      (List.range k).map fun r => ofBit ((natBit a r == 1) && (natBit b s == 1))).toArray).size = 4 * k := by
    rw [List.size_toArray]
    exact (flatMap_range_bank 4 k (fun s r => ofBit ((natBit a r == 1) && (natBit b s == 1)))).1
  simp only [mulKx4Witness, Array.size_append, hPps, size_rippleCarriesArray, mulKx4Wires]
  omega

private theorem size_ofFn_foldl_append {n m : Nat} (f : Fin n → Nat × Nat × Array W)
    (hf : ∀ i : Fin n, (f i).2.2.size = m) :
    ((Array.ofFn f).foldl (fun acc t => acc ++ t.2.2) #[]).size = n * m := by
  rw [← Array.foldl_toList, foldl_append_const_size (Array.ofFn f).toList (·.2.2) m]
  · simp
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp (Array.mem_def.mpr hx)
    rw [Array.getElem_ofFn]
    rw [Array.size_ofFn] at hi
    exact hf ⟨i, hi⟩

private theorem sumSteps_succ (v : Nat → Nat) (n : Nat) :
    sumSteps v (n + 1) =
      ((sumSteps v n).1 ++ rippleCarriesArray 16 (sumSteps v n).2 (v (n + 1)),
       (sumSteps v n).2 + v (n + 1)) := by
  unfold sumSteps
  rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

private theorem sumSteps_size (v : Nat → Nat) (n : Nat) :
    (sumSteps v n).1.size = n * 16 := by
  unfold sumSteps
  rw [foldl_carries_size (List.range n) (fun i => v (i + 1)), List.length_range]
  exact Nat.zero_add _

private theorem sumSteps_value (v : Nat → Nat) (n : Nat) :
    (sumSteps v n).2 = (List.range (n + 1)).foldl (fun acc i => acc + v i) 0 := by
  induction n with
  | zero => exact (Nat.zero_add _).symm
  | succ n ih =>
    rw [sumSteps_succ, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact congrArg (· + v (n + 1)) ih

theorem w3BuildPrivWires_size (xBlock wBlock : OcpMxBlock17) (scale : Nat) :
    (w3BuildPrivWires xBlock wBlock scale).size = w3NumWires := by
  unfold w3BuildPrivWires
  extract_lets xLo xHi wLo wHi laneTerms laneWires posStepCarries negStepCarries
    posSum negSum dot q r qBias remBias rb0 rb1 rb2 z12 z012 posScaled negScaled
  have hLaneSz : laneWires.size = 32 * 51 :=
    size_ofFn_foldl_append (m := 51) _ (fun _ => by
      simp [w3LaneTerm, ocpDecodeWitness, mulKx4Witness_size, mulKx4Wires])
  have hPosSz : posStepCarries.1.size = 496 := sumSteps_size _ 31
  have hNegSz : negStepCarries.1.size = 496 := sumSteps_size _ 31
  have hTwoSz : (#[ofBit z12, ofBit z012] : Array W).size = 2 := rfl
  simp only [Array.size_append, size_natBitsArray, size_rippleCarriesArray,
    mulKx4Witness_size, mulKx4Wires, hLaneSz, hPosSz, hNegSz, hTwoSz, w3NumWires]

/-- Extract the 32-element OCP MXFP4 block encoded by 128 Boolean wires starting at `off`. -/
@[expose] def extractMxfpBlock (off : Nat) (pub priv : Array W) : OcpMxBlock17 :=
  ⟨Vector.ofFn fun k : Fin 16 =>
    UInt8.ofNat (bitsEvalNat 8 (fun r => affWire (off + 8 * k.val + r)) pub priv), 128⟩

private theorem extractMxfpBlock_nibble (off : Nat) (pub priv : Array W)
    (_hBits : ∀ j < 128, IsGf192Bit (priv[off + j]?.getD gf192Zero)) (i : Fin 32) :
    ((extractMxfpBlock off pub priv).nibble i).val =
      bitsEvalNat 4 (fun r => affWire (off + 4 * i.val + r)) pub priv := by
  let k := i.val / 2
  have hk : k < 16 := by dsimp [k]; have := i.isLt; omega
  let lo := bitsEvalNat 4 (fun r => affWire (off + 8 * k + r)) pub priv
  let hi := bitsEvalNat 4 (fun r => affWire (off + 8 * k + 4 + r)) pub priv
  have hLoLt : lo < 16 := bitsEvalNat_lt 4 _ pub priv
  have hHiLt : hi < 16 := bitsEvalNat_lt 4 _ pub priv
  have hByteSplit : bitsEvalNat 8 (fun r => affWire (off + 8 * k + r)) pub priv = lo + 16 * hi := by
    dsimp only [lo, hi, bitsEvalNat]
    have a4 : off + 8 * k + 4 + 0 = off + 8 * k + 4 := by omega
    have a5 : off + 8 * k + 4 + 1 = off + 8 * k + 5 := by omega
    have a6 : off + 8 * k + 4 + 2 = off + 8 * k + 6 := by omega
    have a7 : off + 8 * k + 4 + 3 = off + 8 * k + 7 := by omega
    rw [a4, a5, a6, a7]
    omega
  have hMod256 : (lo + 16 * hi) % 256 = lo + 16 * hi :=
    Nat.mod_eq_of_lt (by omega)
  simp only [OcpMxBlock17.nibble, extractMxfpBlock, Vector.getElem_ofFn]
  change (if i.val % 2 = 0 then (UInt8.ofNat (bitsEvalNat 8 (fun r => affWire (off + 8 * k + r)) pub priv)).toNat
          else (UInt8.ofNat (bitsEvalNat 8 (fun r => affWire (off + 8 * k + r)) pub priv)).toNat / 16) % 16 = _
  rw [hByteSplit, UInt8.toNat_ofNat', show (2 ^ 8 : Nat) = 256 from rfl, hMod256]
  by_cases hEven : i.val % 2 = 0
  · simp only [hEven, ↓reduceIte]
    have h4 : 4 * i.val = 8 * k := by dsimp [k]; omega
    have hLoEq : lo = bitsEvalNat 4 (fun r => affWire (off + 4 * i.val + r)) pub priv := by
      dsimp only [lo]; rw [h4]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hLoLt, hLoEq]
  · simp only [hEven, ↓reduceIte]
    have h4 : 4 * i.val = 8 * k + 4 := by dsimp [k]; omega
    have hHiEq : hi = bitsEvalNat 4 (fun r => affWire (off + 4 * i.val + r)) pub priv := by
      dsimp only [hi]; rw [h4]
      apply bitsEvalNat_congr
      intro r _; congr 1
    rw [Nat.add_mul_div_left _ _ (by decide : 0 < 16), Nat.div_eq_of_lt hLoLt,
        Nat.zero_add, Nat.mod_eq_of_lt hHiLt, hHiEq]

private theorem bitsEvalNat_split (a : Nat) :
    ∀ (c : Nat) (b : Nat → SparseAffine W) (pub priv : Array W),
      bitsEvalNat (a + c) b pub priv =
        bitsEvalNat a b pub priv + 2 ^ a * bitsEvalNat c (fun r => b (a + r)) pub priv
  | 0, _, _, _ => by simp [bitsEvalNat]
  | c + 1, b, pub, priv => by
    change bitsEvalNat (a + c) b pub priv + 2 ^ (a + c) * gf192BitNat (evalAff (b (a + c)) pub priv) =
      bitsEvalNat a b pub priv +
        2 ^ a * (bitsEvalNat c (fun r => b (a + r)) pub priv +
          2 ^ c * gf192BitNat (evalAff (b (a + c)) pub priv))
    rw [bitsEvalNat_split a c b pub priv, Nat.pow_add, Nat.mul_add, ← Nat.mul_assoc, Nat.add_assoc]

private theorem bitsEvalNat_byte_slice (m : Nat) (hm : m < 8)
    (b : Nat → SparseAffine W) (pub priv : Array W) :
    (bitsEvalNat 64 b pub priv / 2 ^ (8 * m)) % 256 =
      bitsEvalNat 8 (fun r => b (8 * m + r)) pub priv := by
  have h64 : 64 = 8 * m + (8 + (56 - 8 * m)) := by omega
  have hDecomp : bitsEvalNat 64 b pub priv =
      bitsEvalNat (8 * m) b pub priv +
        2 ^ (8 * m) * (bitsEvalNat 8 (fun r => b (8 * m + r)) pub priv +
          256 * bitsEvalNat (56 - 8 * m) (fun r => b (8 * m + (8 + r))) pub priv) := by
    conv => lhs; rw [h64]
    rw [bitsEvalNat_split (8 * m) (8 + (56 - 8 * m)) b pub priv,
        bitsEvalNat_split 8 (56 - 8 * m) (fun r => b (8 * m + r)) pub priv]
  have hLo : bitsEvalNat (8 * m) b pub priv < 2 ^ (8 * m) := bitsEvalNat_lt _ _ _ _
  have hMid : bitsEvalNat 8 (fun r => b (8 * m + r)) pub priv < 256 := bitsEvalNat_lt 8 _ _ _
  rw [hDecomp, Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)),
      Nat.div_eq_of_lt hLo, Nat.zero_add,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hMid]

private theorem nat_or_mul_two_pow :
    ∀ (n lo hi : Nat), lo < 2 ^ n → (lo ||| (hi * 2 ^ n)) = lo + 2 ^ n * hi
  | 0, lo, hi, h => by
    have h0 : lo = 0 := by omega
    subst h0; simp
  | n + 1, lo, hi, h => by
    have hpow : 2 ^ (n + 1) = 2 ^ n * 2 := Nat.pow_succ _ _
    have hdiv : (lo ||| (hi * 2 ^ (n + 1))) / 2 = (lo / 2) ||| (hi * 2 ^ n) := by
      rw [Nat.or_div_two, hpow, ← Nat.mul_assoc, Nat.mul_div_cancel _ (by decide)]
    have hmod : (lo ||| (hi * 2 ^ (n + 1))) % 2 = lo % 2 := by
      rw [Nat.or_mod_two_pow (n := 1), hpow, Nat.pow_one, ← Nat.mul_assoc, Nat.mul_mod_left,
          Nat.or_zero]
    have ih := nat_or_mul_two_pow n (lo / 2) hi (by rw [hpow] at h; omega)
    have hre := (Nat.div_add_mod (lo ||| (hi * 2 ^ (n + 1))) 2).symm
    have hlo := (Nat.div_add_mod lo 2).symm
    rw [hdiv, ih, hmod] at hre
    have hMul2 : 2 ^ (n + 1) * hi = 2 * (2 ^ n * hi) := by
      rw [hpow, Nat.mul_comm (2 ^ n) 2, Nat.mul_assoc]
    rw [hMul2]; omega

private theorem packStep_toNat (acc : UInt64) (byte : UInt8) (k : Nat)
    (hk : k < 8) (hAcc : acc.toNat < 2 ^ (8 * k)) :
    let next := acc ||| (byte.toUInt64 <<< UInt64.ofNat (8 * k))
    next.toNat = acc.toNat + 2 ^ (8 * k) * byte.toNat ∧
      next.toNat < 2 ^ (8 * (k + 1)) := by
  intro next
  have hShAmt : (UInt64.ofNat (8 * k)).toNat % 64 = 8 * k := by
    rw [UInt64.toNat_ofNat_of_lt' (by omega : 8 * k < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : 8 * k < 64)]
  have hByteLt : byte.toNat < 256 := byte.toNat_lt
  have hPowLe : 256 * 2 ^ (8 * k) ≤ 2 ^ 64 := by
    have hExp : 8 + 8 * k ≤ 64 := by omega
    calc 256 * 2 ^ (8 * k) = 2 ^ 8 * 2 ^ (8 * k) := rfl
      _ = 2 ^ (8 + 8 * k) := (Nat.pow_add 2 8 (8 * k)).symm
      _ ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) hExp
  have hProdLt : byte.toNat * 2 ^ (8 * k) < 2 ^ 64 :=
    Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hByteLt (Nat.pow_pos (by decide))) hPowLe
  have hSh : (byte.toUInt64 <<< UInt64.ofNat (8 * k)).toNat = byte.toNat * 2 ^ (8 * k) := by
    rw [UInt64.toNat_shiftLeft, Nat.shiftLeft_eq, hShAmt, UInt8.toNat_toUInt64]
    exact Nat.mod_eq_of_lt hProdLt
  have hOr : next.toNat = acc.toNat ||| (byte.toNat * 2 ^ (8 * k)) := by
    dsimp only [next]
    change (acc.toBitVec ||| (byte.toUInt64 <<< UInt64.ofNat (8 * k)).toBitVec).toNat = _
    rw [BitVec.toNat_or]
    exact congrArg (acc.toNat ||| ·) hSh
  rw [hOr, nat_or_mul_two_pow (8 * k) acc.toNat byte.toNat hAcc]
  refine ⟨rfl, ?_⟩
  have hNextPow : 2 ^ (8 * (k + 1)) = 256 * 2 ^ (8 * k) := by
    rw [show 8 * (k + 1) = 8 + 8 * k by omega, Nat.pow_add]
  have hByteBound : 2 ^ (8 * k) * byte.toNat ≤ 255 * 2 ^ (8 * k) := by
    rw [Nat.mul_comm (2 ^ (8 * k)) byte.toNat]
    exact Nat.mul_le_mul_right (2 ^ (8 * k)) (by omega)
  rw [hNextPow]; omega

private theorem extract_packed_byte (total lo mid hi k : Nat)
    (hEq : total = lo + 2 ^ (8 * k) * (mid + 256 * hi))
    (hLo : lo < 2 ^ (8 * k)) (hMid : mid < 256) :
    (total / 2 ^ (8 * k)) % 256 = mid := by
  rw [hEq, Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)),
      Nat.div_eq_of_lt hLo, Nat.zero_add,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hMid]

private theorem packBlockHalf_byte (b : OcpMxBlock17) (hi : Bool) (m : Nat) (hm : m < 8) :
    ((packBlockHalf b hi).toNat / 2 ^ (8 * m)) % 256 =
      (b.payload[(if hi then 8 else 0) + m]'(by
        cases hi
        · exact Nat.lt_trans (by simpa using hm) (by decide)
        · simpa using Nat.add_lt_add_left hm 8)).toNat := by
  let base := if hi then 8 else 0
  have hBase : base + 7 < 16 := by
    cases hi
    · exact (by decide : 0 + 7 < 16)
    · exact (by decide : 8 + 7 < 16)
  let b0 := b.payload[base + 0]'(by omega)
  let b1 := b.payload[base + 1]'(by omega)
  let b2 := b.payload[base + 2]'(by omega)
  let b3 := b.payload[base + 3]'(by omega)
  let b4 := b.payload[base + 4]'(by omega)
  let b5 := b.payload[base + 5]'(by omega)
  let b6 := b.payload[base + 6]'(by omega)
  let b7 := b.payload[base + 7]'(by omega)
  have s0 := packStep_toNat 0 b0 0 (by decide) (by decide)
  have s1 := packStep_toNat _ b1 1 (by decide) s0.2
  have s2 := packStep_toNat _ b2 2 (by decide) s1.2
  have s3 := packStep_toNat _ b3 3 (by decide) s2.2
  have s4 := packStep_toNat _ b4 4 (by decide) s3.2
  have s5 := packStep_toNat _ b5 5 (by decide) s4.2
  have s6 := packStep_toNat _ b6 6 (by decide) s5.2
  have s7 := packStep_toNat _ b7 7 (by decide) s6.2
  have hPack : (packBlockHalf b hi).toNat =
      b0.toNat + 256 * b1.toNat + 65536 * b2.toNat + 16777216 * b3.toNat +
      4294967296 * b4.toNat + 1099511627776 * b5.toNat +
      281474976710656 * b6.toNat + 72057594037927936 * b7.toNat := by
    unfold packBlockHalf
    simp only [List.finRange_succ, List.finRange_zero, List.map_cons, List.map_nil,
      List.foldl_cons, List.foldl_nil, Fin.val_zero, Fin.val_succ]
    change ((((((((0 : UInt64) ||| (b0.toUInt64 <<< UInt64.ofNat (8 * 0))) |||
        (b1.toUInt64 <<< UInt64.ofNat (8 * 1))) |||
        (b2.toUInt64 <<< UInt64.ofNat (8 * 2))) |||
        (b3.toUInt64 <<< UInt64.ofNat (8 * 3))) |||
        (b4.toUInt64 <<< UInt64.ofNat (8 * 4))) |||
        (b5.toUInt64 <<< UInt64.ofNat (8 * 5))) |||
        (b6.toUInt64 <<< UInt64.ofNat (8 * 6)) |||
        (b7.toUInt64 <<< UInt64.ofNat (8 * 7))).toNat = _
    rw [s7.1, s6.1, s5.1, s4.1, s3.1, s2.1, s1.1, s0.1]
    have hZ : (0 : UInt64).toNat = 0 := rfl
    have p0 : (2 ^ (8 * 0) : Nat) = 1 := rfl
    have p1 : (2 ^ (8 * 1) : Nat) = 256 := rfl
    have p2 : (2 ^ (8 * 2) : Nat) = 65536 := rfl
    have p3 : (2 ^ (8 * 3) : Nat) = 16777216 := rfl
    have p4 : (2 ^ (8 * 4) : Nat) = 4294967296 := rfl
    have p5 : (2 ^ (8 * 5) : Nat) = 1099511627776 := rfl
    have p6 : (2 ^ (8 * 6) : Nat) = 281474976710656 := rfl
    have p7 : (2 ^ (8 * 7) : Nat) = 72057594037927936 := rfl
    rw [hZ, p0, p1, p2, p3, p4, p5, p6, p7]; omega
  have l0 := b0.toNat_lt; have l1 := b1.toNat_lt; have l2 := b2.toNat_lt; have l3 := b3.toNat_lt
  have l4 := b4.toNat_lt; have l5 := b5.toNat_lt; have l6 := b6.toNat_lt; have l7 := b7.toNat_lt
  rcases (show m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact extract_packed_byte _ 0 b0.toNat
      (b1.toNat + 256 * b2.toNat + 65536 * b3.toNat + 16777216 * b4.toNat +
       4294967296 * b5.toNat + 1099511627776 * b6.toNat + 281474976710656 * b7.toNat)
      0 (by rw [hPack]; show _ = 0 + 1 * _; omega) (by decide) l0
  · exact extract_packed_byte _ b0.toNat b1.toNat
      (b2.toNat + 256 * b3.toNat + 65536 * b4.toNat + 16777216 * b5.toNat +
       4294967296 * b6.toNat + 1099511627776 * b7.toNat)
      1 (by rw [hPack]; show _ = b0.toNat + 256 * _; omega) (by show b0.toNat < 256; exact l0) l1
  · exact extract_packed_byte _ (b0.toNat + 256 * b1.toNat) b2.toNat
      (b3.toNat + 256 * b4.toNat + 65536 * b5.toNat + 16777216 * b6.toNat + 4294967296 * b7.toNat)
      2 (by rw [hPack]; show _ = _ + 65536 * _; omega) (by show _ < 65536; omega) l2
  · exact extract_packed_byte _ (b0.toNat + 256 * b1.toNat + 65536 * b2.toNat) b3.toNat
      (b4.toNat + 256 * b5.toNat + 65536 * b6.toNat + 16777216 * b7.toNat)
      3 (by rw [hPack]; show _ = _ + 16777216 * _; omega) (by show _ < 16777216; omega) l3
  · exact extract_packed_byte _
      (b0.toNat + 256 * b1.toNat + 65536 * b2.toNat + 16777216 * b3.toNat) b4.toNat
      (b5.toNat + 256 * b6.toNat + 65536 * b7.toNat)
      4 (by rw [hPack]; show _ = _ + 4294967296 * _; omega) (by show _ < 4294967296; omega) l4
  · exact extract_packed_byte _
      (b0.toNat + 256 * b1.toNat + 65536 * b2.toNat + 16777216 * b3.toNat + 4294967296 * b4.toNat) b5.toNat
      (b6.toNat + 256 * b7.toNat)
      5 (by rw [hPack]; show _ = _ + 1099511627776 * _; omega) (by show _ < 1099511627776; omega) l5
  · exact extract_packed_byte _
      (b0.toNat + 256 * b1.toNat + 65536 * b2.toNat + 16777216 * b3.toNat +
       4294967296 * b4.toNat + 1099511627776 * b5.toNat) b6.toNat b7.toNat
      6 (by rw [hPack]; show _ = _ + 281474976710656 * _; omega) (by show _ < 281474976710656; omega) l6
  · exact extract_packed_byte _
      (b0.toNat + 256 * b1.toNat + 65536 * b2.toNat + 16777216 * b3.toNat +
       4294967296 * b4.toNat + 1099511627776 * b5.toNat + 281474976710656 * b6.toNat) b7.toNat 0
      7 (by rw [hPack]; show _ = _ + 72057594037927936 * _; omega) (by show _ < 72057594037927936; omega) l7

theorem unpackHalfBlock_packBlockHalf (b : OcpMxBlock17) :
    unpackHalfBlock (packBlockHalf b false) (packBlockHalf b true) =
      { b with scale := 128 } := by
  cases b with
  | mk payload sc =>
    simp only [unpackHalfBlock, OcpMxBlock17.mk.injEq, and_true]
    apply Vector.ext
    intro i hi
    rw [Vector.getElem_ofFn]
    by_cases hLt : i < 8
    · simp only [hLt, ↓reduceIte, Nat.mod_eq_of_lt hLt]
      have hByte := packBlockHalf_byte ⟨payload, sc⟩ false i hLt
      simp only [↓reduceIte, Bool.false_eq_true, Nat.zero_add] at hByte
      rw [hByte, UInt8.ofNat_toNat]
    · have hSub : i - 8 < 8 := by omega
      have hMod : i % 8 = i - 8 := by omega
      simp only [hLt, ↓reduceIte, hMod]
      have hByte := packBlockHalf_byte ⟨payload, sc⟩ true (i - 8) hSub
      simp only [↓reduceIte, show 8 + (i - 8) = i by omega] at hByte
      rw [hByte, UInt8.ofNat_toNat]

private theorem extractMxfpBlock_eq_unpack
    (off : Nat) (pub priv : Array W) (uLo uHi : UInt64)
    (hLoEq : bitsEvalNat 64 (fun j => affWire (off + j)) pub priv = uLo.toNat)
    (hHiEq : bitsEvalNat 64 (fun j => affWire (off + 64 + j)) pub priv = uHi.toNat) :
    extractMxfpBlock off pub priv = unpackHalfBlock uLo uHi := by
  simp only [extractMxfpBlock, unpackHalfBlock, OcpMxBlock17.mk.injEq, and_true]
  apply Vector.ext
  intro i hi
  rw [Vector.getElem_ofFn, Vector.getElem_ofFn]
  dsimp only
  by_cases hLt : i < 8
  · simp only [hLt, ↓reduceIte, Nat.mod_eq_of_lt hLt, ← hLoEq,
      bitsEvalNat_byte_slice i hLt (fun j => affWire (off + j)) pub priv, Nat.add_assoc]
  · have hSub : i - 8 < 8 := by omega
    have hMod : i % 8 = i - 8 := by omega
    simp only [hLt, ↓reduceIte, hMod, ← hHiEq,
      bitsEvalNat_byte_slice (i - 8) hSub (fun j => affWire (off + 64 + j)) pub priv]
    refine congrArg UInt8.ofNat (bitsEvalNat_congr (fun r _ => ?_))
    exact congrArg (fun idx => evalAff (affWire idx) pub priv) (by omega)

private theorem extractMxfpBlock_zero_eq_unpack
    (xLo xHi w2 w3 : W) (uLo uHi : UInt64) (priv : Array W)
    (h0 : xLo = laneWord uLo) (h1 : xHi = laneWord uHi)
    (hRows : ∀ g ∈ w3Mxfp4Circuit.rows, rowHolds g #[xLo, xHi, w2, w3] priv) :
    extractMxfpBlock 0 #[xLo, xHi, w2, w3] priv = unpackHalfBlock uLo uHi := by
  let pub := #[xLo, xHi, w2, w3]
  have hBools256 : ∀ j < 256, IsGf192Bit (priv[j]?.getD gf192Zero) := by
    have hSub : ∀ g ∈ boolRangeRows 0 256, rowHolds g pub priv := fun g hg =>
      hRows g (by simp only [w3Mxfp4Circuit, List.mem_append, hg, true_or])
    simpa [Nat.zero_add] using (boolRangeRows_iff 0 256 pub priv).mp hSub
  have hLoEq : bitsEvalNat 64 (fun j => affWire j) pub priv = uLo.toNat := by
    have hG : rowHolds (eqRow (packLaneAff 64 (fun j => affWire j)) (affInput 0)) pub priv :=
      hRows _ (by simp only [w3Mxfp4Circuit, List.mem_append, List.mem_cons, true_or, or_true])
    rw [eqRow_iff, evalAff_input] at hG
    have hIn0 : pub[0]?.getD gf192Zero = laneWord uLo := h0
    rw [hIn0] at hG
    exact (packLaneAff_eq_laneWord_iff 64 (by decide) (fun j => affWire j) pub priv uLo
      (fun j hj => by simpa using hBools256 j (by omega)) uLo.toNat_lt).mp hG
  have hHiEq : bitsEvalNat 64 (fun j => affWire (64 + j)) pub priv = uHi.toNat := by
    have hG : rowHolds (eqRow (packLaneAff 64 (fun j => affWire (64 + j))) (affInput 1)) pub priv :=
      hRows _ (by simp only [w3Mxfp4Circuit, List.mem_append, List.mem_cons, true_or, or_true])
    rw [eqRow_iff, evalAff_input] at hG
    have hIn1 : pub[1]?.getD gf192Zero = laneWord uHi := h1
    rw [hIn1] at hG
    exact (packLaneAff_eq_laneWord_iff 64 (by decide) (fun j => affWire (64 + j)) pub priv uHi
      (fun j hj => by simpa using hBools256 (64 + j) (by omega)) uHi.toNat_lt).mp hG
  exact extractMxfpBlock_eq_unpack 0 pub priv uLo uHi (by simpa using hLoEq) (by simpa using hHiEq)

/-- Shared conversion from the two unsigned accumulator folds to the signed OCP dot. -/
private theorem dot_of_split (xBlock wBlock : OcpMxBlock17) (pos neg : Nat → Nat)
    (h : ∀ i : Fin 32, Int.ofNat (pos i.val) - Int.ofNat (neg i.val) =
      ocpDecodeTwiceE2M1 (xBlock.nibble i) * ocpDecodeTwiceE2M1 (wBlock.nibble i)) :
    Int.ofNat ((List.range 32).foldl (fun acc i => acc + pos i) 0) -
      Int.ofNat ((List.range 32).foldl (fun acc i => acc + neg i) 0) =
      dot32Unscaled xBlock wBlock := by
  unfold dot32Unscaled
  let termNat : Nat → Int := fun n =>
    if h : n < 32 then
      ocpDecodeTwiceE2M1 (xBlock.nibble ⟨n, h⟩) * ocpDecodeTwiceE2M1 (wBlock.nibble ⟨n, h⟩)
    else 0
  have fin_foldr_add_last : ∀ (g : Nat → Int) (m : Nat),
      Fin.foldr (m + 1) (fun (i : Fin (m + 1)) acc => g i.val + acc) 0 =
        Fin.foldr m (fun (i : Fin m) acc => g i.val + acc) 0 + g m := by
    intro g m
    induction m generalizing g with
    | zero =>
      change g 0 + 0 = 0 + g 0
      omega
    | succ m ih =>
      rw [Fin.foldr_succ]
      simp only [Fin.val_zero, Fin.val_succ]
      rw [ih (fun k => g (k + 1)), Fin.foldr_succ]
      simp only [Fin.val_zero, Fin.val_succ]
      omega
  have int_ofNat_add (a b : Nat) : Int.ofNat (a + b) = Int.ofNat a + Int.ofNat b := rfl
  have hRec : ∀ m (hm : m ≤ 32),
      Int.ofNat ((List.range m).foldl (fun acc i => acc + pos i) 0) -
      Int.ofNat ((List.range m).foldl (fun acc i => acc + neg i) 0) =
        Fin.foldr m (fun (i : Fin m) acc => termNat i.val + acc) 0 := by
    intro m hm
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
          List.foldl_append, List.foldl_cons, List.foldl_nil,
          int_ofNat_add, int_ofNat_add,
          fin_foldr_add_last termNat m, ← ih (Nat.le_of_succ_le hm)]
      have hLtM : m < 32 := hm
      have hTermM : termNat m =
          ocpDecodeTwiceE2M1 (xBlock.nibble ⟨m, hLtM⟩) * ocpDecodeTwiceE2M1 (wBlock.nibble ⟨m, hLtM⟩) := by
        dsimp only [termNat]; rw [dite_eq_left hLtM]
      have hLS := h ⟨m, hLtM⟩
      dsimp only at hLS
      rw [hTermM, ← hLS]
      omega
  have hFunEq : (fun (i : Fin 32) (acc : Int) => termNat i.val + acc) =
      (fun (i : Fin 32) (acc : Int) =>
        ocpDecodeTwiceE2M1 (xBlock.nibble i) * ocpDecodeTwiceE2M1 (wBlock.nibble i) + acc) := by
    funext i acc
    dsimp only [termNat]
    rw [dite_eq_left i.isLt]
  rw [← hFunEq]
  exact hRec 32 (Nat.le_refl 32)

/-- **Universal Soundness of `w3Mxfp4Circuit`**:
Every satisfying witness `priv` for public activation words `(xLo, xHi)`, scale `< 16`,
and public biased quantized output `qBiasWord < 2^18` unpacks `unpackHalfBlock xLo xHi`
on wires `0..127` and extracts a 32-weight OCP E2M1 block `wBlock` on secret wires
`128..255` whose exact integer contraction against the public activation block
`unpackHalfBlock xLo xHi` and round-to-even quantization satisfy
`roundEven (dot32Unscaled (unpackHalfBlock xLo xHi) wBlock * Int.ofNat scale) 8 = Int.ofNat qBiasWord - 65536`. -/
theorem w3Mxfp4Circuit_dot_sound
    (xLo xHi : UInt64) (scale qBiasWord : Nat) (hScale : scale < 16) (hQb : qBiasWord < 2 ^ 18)
    (priv : Array W)
    (hClear : w3Mxfp4Circuit.evalClear gf192RingModel
      #[laneWord xLo, laneWord xHi, laneWord (UInt64.ofNat scale), laneWord (UInt64.ofNat qBiasWord)]
      priv = true) :
    let pub := #[laneWord xLo, laneWord xHi, laneWord (UInt64.ofNat scale), laneWord (UInt64.ofNat qBiasWord)]
    let wBlock := extractMxfpBlock 128 pub priv
    extractMxfpBlock 0 pub priv = unpackHalfBlock xLo xHi ∧
    roundEven (dot32Unscaled (unpackHalfBlock xLo xHi) wBlock * Int.ofNat scale) 8 =
      Int.ofNat qBiasWord - 65536 := by
  intro pub wBlock
  let xBlock := extractMxfpBlock 0 pub priv
  rw [ProvableCircuit.evalClear_iff_rows] at hClear
  have hRows : ∀ g ∈ w3Mxfp4Circuit.rows, rowHolds g pub priv := hClear
  have hXEq : xBlock = unpackHalfBlock xLo xHi :=
    extractMxfpBlock_zero_eq_unpack _ _ _ _ xLo xHi priv rfl rfl hRows
  refine ⟨hXEq, ?_⟩
  rw [← hXEq]
  have hBools256 : ∀ j < 256, IsGf192Bit (priv[j]?.getD gf192Zero) := by
    have hSub : ∀ g ∈ boolRangeRows 0 256, rowHolds g pub priv := fun g hg =>
      hRows g (by simp [w3Mxfp4Circuit, hg])
    simpa [Nat.zero_add] using (boolRangeRows_iff 0 256 pub priv).mp hSub
  have hBoolsSc : ∀ j < 4, IsGf192Bit (priv[2880 + j]?.getD gf192Zero) :=
    (boolRangeRows_iff 2880 4 pub priv).mp (fun g hg => hRows g (by simp [w3Mxfp4Circuit, hg]))
  have hBoolsQr : ∀ j < 22, IsGf192Bit (priv[3126 + j]?.getD gf192Zero) :=
    (boolRangeRows_iff 3126 22 pub priv).mp (fun g hg => hRows g (by simp [w3Mxfp4Circuit, hg]))
  -- Per-lane soundness across all 32 lanes
  have hLaneSound : ∀ i : Fin 32,
      (∀ r < 16, IsGf192Bit (evalAff (w3LanePosBitAff i.val r) pub priv)) ∧
      (∀ r < 16, IsGf192Bit (evalAff (w3LaneNegBitAff i.val r) pub priv)) ∧
      bitsEvalNat 16 (w3LanePosBitAff i.val) pub priv ≤ 144 ∧
      bitsEvalNat 16 (w3LaneNegBitAff i.val) pub priv ≤ 144 ∧
      Int.ofNat (bitsEvalNat 16 (w3LanePosBitAff i.val) pub priv) -
        Int.ofNat (bitsEvalNat 16 (w3LaneNegBitAff i.val) pub priv) =
          ocpDecodeTwiceE2M1 (xBlock.nibble i) * ocpDecodeTwiceE2M1 (wBlock.nibble i) := by
    intro i
    have hLRows : ∀ g ∈ w3LaneRows i.val, rowHolds g pub priv := fun g hg =>
      hRows g (by
        simp only [w3Mxfp4Circuit, List.mem_append]
        iterate 17 left
        right
        exact List.mem_flatMap.mpr ⟨i.val, List.mem_range.mpr i.isLt, hg⟩)
    let base := w3LaneBase i.val
    let xb := w3XBitAff i.val
    let wb := w3WBitAff i.val
    have hXb : ∀ r < 4, IsGf192Bit (evalAff (xb r) pub priv) := fun r hr => by
      simpa [xb, w3XBitAff] using hBools256 (4 * i.val + r) (by omega)
    have hWb : ∀ r < 4, IsGf192Bit (evalAff (wb r) pub priv) := fun r hr => by
      simpa [wb, w3WBitAff] using hBools256 (128 + 4 * i.val + r) (by omega)
    obtain ⟨hXmBits, hXmBound, hXmDec⟩ := ocpDecodeRows_sound xb base pub priv
      (fun g hg => hLRows g (by simp [w3LaneRows, base, xb, hg])) hXb
    obtain ⟨hWmBits, hWmBound, hWmDec⟩ := ocpDecodeRows_sound wb (base + 3) pub priv
      (fun g hg => hLRows g (by simp [w3LaneRows, base, wb, hg])) hWb
    obtain ⟨hProdBits, hProdVal⟩ := mulKx4Rows_sound 4
      (ocpMagBitAff xb base) (ocpMagBitAff wb (base + 3)) (base + 6) pub priv
      (fun g hg => hLRows g (by simp [w3LaneRows, base, xb, wb, hg])) hXmBits hWmBits
    have hSignB : IsGf192Bit (evalAff (affAdd (xb 3) (wb 3)) pub priv) := by
      rw [evalAff_add]; exact (isGf192Bit_add (hXb 3 (by decide)) (hWb 3 (by decide))).1
    have hSignN : gf192BitNat (evalAff (affAdd (xb 3) (wb 3)) pub priv) =
        (gf192BitNat (evalAff (xb 3) pub priv) + gf192BitNat (evalAff (wb 3) pub priv)) % 2 := by
      rw [evalAff_add]; exact (isGf192Bit_add (hXb 3 (by decide)) (hWb 3 (by decide))).2
    have hSplit : ∀ r < 8,
        IsGf192Bit (evalAff (w3LaneNegBitAff i.val r) pub priv) ∧
        IsGf192Bit (evalAff (w3LanePosBitAff i.val r) pub priv) ∧
        evalAff (w3LaneNegBitAff i.val r) pub priv =
          gf192MulExec (evalAff (affAdd (xb 3) (wb 3)) pub priv) (evalAff (w3LaneProdAff i.val r) pub priv) := by
      intro r hr
      have hG : rowHolds (prodRow (affAdd (xb 3) (wb 3)) (w3LaneProdAff i.val r) (base + 43 + r)) pub priv :=
        hLRows _ (by
          simp only [w3LaneRows, List.mem_append]; right
          exact List.mem_map.mpr ⟨r, List.mem_range.mpr hr, rfl⟩)
      rw [prodRow_iff] at hG
      have hNegEv : evalAff (w3LaneNegBitAff i.val r) pub priv = priv[base + 43 + r]?.getD gf192Zero := by
        simp [w3LaneNegBitAff, hr, base]
      have hPosEv : evalAff (w3LanePosBitAff i.val r) pub priv =
          gf192AddExec (evalAff (w3LaneProdAff i.val r) pub priv) (priv[base + 43 + r]?.getD gf192Zero) := by
        simp [w3LanePosBitAff, hr, base]
      have hNb : IsGf192Bit (priv[base + 43 + r]?.getD gf192Zero) := by
        rw [hG]; exact (isGf192Bit_mul hSignB (hProdBits r hr)).1
      refine ⟨by rwa [hNegEv], ?_, hNegEv.trans hG⟩
      rw [hPosEv]; exact (isGf192Bit_add (hProdBits r hr) hNb).1
    have hPosBits16 : ∀ r < 16, IsGf192Bit (evalAff (w3LanePosBitAff i.val r) pub priv) := by
      intro r _; by_cases hr : r < 8
      · exact (hSplit r hr).2.1
      · simp [w3LanePosBitAff, hr]; exact Or.inl rfl
    have hNegBits16 : ∀ r < 16, IsGf192Bit (evalAff (w3LaneNegBitAff i.val r) pub priv) := by
      intro r _; by_cases hr : r < 8
      · exact (hSplit r hr).1
      · simp [w3LaneNegBitAff, hr]; exact Or.inl rfl
    have hPosPad : bitsEvalNat 16 (w3LanePosBitAff i.val) pub priv =
        bitsEvalNat 8 (w3LanePosBitAff i.val) pub priv :=
      bitsEvalNat_trunc_eq 8 16 (by decide) (w3LanePosBitAff i.val) pub priv (fun j hj => by
        have hNot : ¬(j < 8) := by omega
        dsimp only [w3LanePosBitAff]
        simp only [hNot, ↓reduceIte])
    have hNegPad : bitsEvalNat 16 (w3LaneNegBitAff i.val) pub priv =
        bitsEvalNat 8 (w3LaneNegBitAff i.val) pub priv :=
      bitsEvalNat_trunc_eq 8 16 (by decide) (w3LaneNegBitAff i.val) pub priv (fun j hj => by
        have hNot : ¬(j < 8) := by omega
        dsimp only [w3LaneNegBitAff]
        simp only [hNot, ↓reduceIte])
    let mx := bitsEvalNat 4 (ocpMagBitAff xb base) pub priv
    let mw := bitsEvalNat 4 (ocpMagBitAff wb (base + 3)) pub priv
    have hProdLe : bitsEvalNat 8 (w3LaneProdAff i.val) pub priv ≤ 144 := by
      change bitsEvalNat 8 (mulKx4OutAff 4 (ocpMagBitAff xb base) (ocpMagBitAff wb (base + 3)) (base + 6)) pub priv ≤ 144
      rw [hProdVal]
      exact Nat.mul_le_mul hXmBound hWmBound
    have hXNibEq : xBlock.nibble i = ⟨bitsEvalNat 4 xb pub priv, bitsEvalNat_lt 4 xb pub priv⟩ := by
      apply Fin.ext
      dsimp only
      have hNib := extractMxfpBlock_nibble 0 pub priv (fun j hj => by simpa using hBools256 j (by omega)) i
      exact hNib.trans (bitsEvalNat_congr (fun r _ => by simp [xb, w3XBitAff]))
    have hWNibEq : wBlock.nibble i = ⟨bitsEvalNat 4 wb pub priv, bitsEvalNat_lt 4 wb pub priv⟩ := by
      apply Fin.ext
      dsimp only
      have hNib := extractMxfpBlock_nibble 128 pub priv (fun j hj => by simpa using hBools256 (128 + j) (by omega)) i
      exact hNib.trans (bitsEvalNat_congr (fun r _ => by simp [wb, w3WBitAff]))
    rw [← hXNibEq] at hXmDec
    rw [← hWNibEq] at hWmDec
    rcases hSignB with hS0 | hS1
    · -- Same signs (`negSign = 0`): `neg = 0`, `pos = prod`
      have hNegZero : bitsEvalNat 8 (w3LaneNegBitAff i.val) pub priv = 0 := by
        have hCong := bitsEvalNat_congr (k := 8) (b₁ := w3LaneNegBitAff i.val) (b₂ := fun _ => affZero)
          (pub := pub) (priv := priv) (fun r hr => by rw [(hSplit r hr).2.2, hS0, gf192_zero_mul]; rfl)
        rw [hCong]
        have : ∀ m, bitsEvalNat m (fun _ => affZero) pub priv = 0 := by
          intro m; induction m with | zero => rfl | succ m ih => simp [bitsEvalNat, ih, gf192BitNat]
        exact this 8
      have hPosProd : bitsEvalNat 8 (w3LanePosBitAff i.val) pub priv =
          bitsEvalNat 8 (w3LaneProdAff i.val) pub priv := by
        apply bitsEvalNat_congr
        intro r hr
        have hN0 : priv[base + 43 + r]?.getD gf192Zero = gf192Zero := by
          have := (hSplit r hr).2.2
          simp only [w3LaneNegBitAff, hr, ↓reduceIte, evalAff_wire] at this
          rw [this, hS0, gf192_zero_mul]
        simp [w3LanePosBitAff, hr, base, hN0]
      refine ⟨hPosBits16, hNegBits16, by rw [hPosPad, hPosProd]; exact hProdLe,
              by rw [hNegPad, hNegZero]; decide, ?_⟩
      rw [hPosPad, hNegPad, hPosProd, hNegZero]
      change Int.ofNat (bitsEvalNat 8 (mulKx4OutAff 4 (ocpMagBitAff xb base) (ocpMagBitAff wb (base + 3)) (base + 6)) pub priv) - 0 = _
      rw [hProdVal, ← hXmDec, ← hWmDec]
      have hS0Nat : gf192BitNat (evalAff (affAdd (xb 3) (wb 3)) pub priv) = 0 := by
        rw [hS0]; simp [gf192BitNat]
      rw [hS0Nat] at hSignN
      have hb3X := gf192BitNat_lt_two (w := evalAff (xb 3) pub priv)
      have hb3W := gf192BitNat_lt_two (w := evalAff (wb 3) pub priv)
      by_cases hx1 : gf192BitNat (evalAff (xb 3) pub priv) = 1
      · have hw1 : gf192BitNat (evalAff (wb 3) pub priv) = 1 := by omega
        simp [hx1, hw1, Int.neg_mul_neg]
      · have hw0 : gf192BitNat (evalAff (wb 3) pub priv) ≠ 1 := by omega
        simp [hx1, hw0]
    · -- Opposite signs (`negSign = 1`): `neg = prod`, `pos = 0`
      have hNegProd : bitsEvalNat 8 (w3LaneNegBitAff i.val) pub priv =
          bitsEvalNat 8 (w3LaneProdAff i.val) pub priv := by
        apply bitsEvalNat_congr
        intro r hr
        rw [(hSplit r hr).2.2, hS1, gf192_one_mul]
      have hPosZero : bitsEvalNat 8 (w3LanePosBitAff i.val) pub priv = 0 := by
        have hCong := bitsEvalNat_congr (k := 8) (b₁ := w3LanePosBitAff i.val) (b₂ := fun _ => affZero)
          (pub := pub) (priv := priv) (fun r hr => by
            have hN : priv[base + 43 + r]?.getD gf192Zero = evalAff (w3LaneProdAff i.val r) pub priv := by
              have := (hSplit r hr).2.2
              simp only [w3LaneNegBitAff, hr, ↓reduceIte, evalAff_wire] at this
              rw [this, hS1, gf192_one_mul]
            simp [w3LanePosBitAff, hr, base, hN])
        rw [hCong]
        have : ∀ m, bitsEvalNat m (fun _ => affZero) pub priv = 0 := by
          intro m; induction m with | zero => rfl | succ m ih => simp [bitsEvalNat, ih, gf192BitNat]
        exact this 8
      refine ⟨hPosBits16, hNegBits16, by rw [hPosPad, hPosZero]; decide,
              by rw [hNegPad, hNegProd]; exact hProdLe, ?_⟩
      rw [hPosPad, hNegPad, hPosZero, hNegProd]
      change (0 : Int) - Int.ofNat (bitsEvalNat 8 (mulKx4OutAff 4 (ocpMagBitAff xb base) (ocpMagBitAff wb (base + 3)) (base + 6)) pub priv) = _
      rw [hProdVal, ← hXmDec, ← hWmDec]
      have hS1Nat : gf192BitNat (evalAff (affAdd (xb 3) (wb 3)) pub priv) = 1 := by
        rw [hS1]; simp [gf192BitNat]
      rw [hS1Nat] at hSignN
      have hb3X := gf192BitNat_lt_two (w := evalAff (xb 3) pub priv)
      have hb3W := gf192BitNat_lt_two (w := evalAff (wb 3) pub priv)
      by_cases hx1 : gf192BitNat (evalAff (xb 3) pub priv) = 1
      · have hw0 : gf192BitNat (evalAff (wb 3) pub priv) ≠ 1 := by omega
        simp [hx1, hw0, Int.neg_mul]
      · have hw1 : gf192BitNat (evalAff (wb 3) pub priv) = 1 := by omega
        simp [hx1, hw1, Int.mul_neg]
  -- Bound the 32-lane sums by `32 * 144 = 4608 < 65536`
  have hFoldBound : ∀ (f : Nat → Nat) (hf : ∀ i < 32, f i ≤ 144),
      (List.range 32).foldl (fun acc i => acc + f i) 0 ≤ 4608 := by
    intro f hf
    have hGen : ∀ m ≤ 32, (List.range m).foldl (fun acc i => acc + f i) 0 ≤ 144 * m := by
      intro m hm
      induction m with
      | zero => simp
      | succ m ih =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        have h1 := ih (Nat.le_of_succ_le hm)
        have h2 := hf m hm
        omega
    exact Nat.le_trans (hGen 32 (Nat.le_refl 32)) (by decide)
  have hPosSumBound : (List.range 32).foldl (fun acc i => acc + bitsEvalNat 16 (w3LanePosBitAff i) pub priv) 0 ≤ 4608 :=
    hFoldBound _ (fun i hi => (hLaneSound ⟨i, hi⟩).2.2.1)
  have hNegSumBound : (List.range 32).foldl (fun acc i => acc + bitsEvalNat 16 (w3LaneNegBitAff i) pub priv) 0 ≤ 4608 :=
    hFoldBound _ (fun i hi => (hLaneSound ⟨i, hi⟩).2.2.2.1)
  obtain ⟨hPosSumBits, hPosSumVal⟩ := sumChainRows_sound 31 w3LanePosBitAff 1888 pub priv
    (fun g hg => hRows g (by
      simp only [w3Mxfp4Circuit, List.mem_append, hg, true_or, or_true]))
    (fun i hi => (hLaneSound ⟨i, by omega⟩).1)
    (Nat.lt_of_le_of_lt hPosSumBound (by decide))
  obtain ⟨hNegSumBits, hNegSumVal⟩ := sumChainRows_sound 31 w3LaneNegBitAff 2384 pub priv
    (fun g hg => hRows g (by
      simp only [w3Mxfp4Circuit, List.mem_append, hg, true_or, or_true]))
    (fun i hi => (hLaneSound ⟨i, by omega⟩).2.1)
    (Nat.lt_of_le_of_lt hNegSumBound (by decide))
  -- Connect `posSum - negSum` to `dot32Unscaled xBlock wBlock`
  have hDotEq : Int.ofNat (bitsEvalNat 16 (sumChainAff w3LanePosBitAff 1888 31) pub priv) -
      Int.ofNat (bitsEvalNat 16 (sumChainAff w3LaneNegBitAff 2384 31) pub priv) =
      dot32Unscaled xBlock wBlock := by
    rw [hPosSumVal, hNegSumVal]
    exact dot_of_split xBlock wBlock
      (fun i => bitsEvalNat 16 (w3LanePosBitAff i) pub priv)
      (fun i => bitsEvalNat 16 (w3LaneNegBitAff i) pub priv)
      (fun i => (hLaneSound i).2.2.2.2)
  -- Scale and `qBias` unpacking
  let sc := fun j => affWire (2880 + j)
  have hSc64 : scale < 2 ^ 64 := Nat.lt_trans hScale (by decide)
  have hScNat : bitsEvalNat 4 sc pub priv = scale := by
    have hG : rowHolds (eqRow (packLaneAff 4 sc) (affInput 2)) pub priv :=
      hRows _ (by simp only [w3Mxfp4Circuit, sc, List.mem_append, List.mem_cons, true_or, or_true])
    rw [eqRow_iff, evalAff_input] at hG
    have hEq := (packLaneAff_eq_laneWord_iff 4 (by decide) sc pub priv (UInt64.ofNat scale)
      (fun j hj => by simpa [sc] using hBoolsSc j hj)
      (by rw [UInt64.toNat_ofNat_of_lt' hSc64]; exact hScale)).mp hG
    rwa [UInt64.toNat_ofNat_of_lt' hSc64] at hEq
  let qb := fun j => affWire (3126 + j)
  have hQb64 : qBiasWord < 2 ^ 64 := Nat.lt_trans hQb (by decide)
  have hQbNat : bitsEvalNat 18 qb pub priv = qBiasWord := by
    have hG : rowHolds (eqRow (packLaneAff 18 qb) (affInput 3)) pub priv :=
      hRows _ (by simp only [w3Mxfp4Circuit, qb, List.mem_append, List.mem_cons, true_or, or_true])
    rw [eqRow_iff, evalAff_input] at hG
    have hEq := (packLaneAff_eq_laneWord_iff 18 (by decide) qb pub priv (UInt64.ofNat qBiasWord)
      (fun j hj => by simpa [qb] using hBoolsQr j (by omega))
      (by rw [UInt64.toNat_ofNat_of_lt' hQb64]; exact hQb)).mp hG
    rwa [UInt64.toNat_ofNat_of_lt' hQb64] at hEq
  let posSumAff := sumChainAff w3LanePosBitAff 1888 31
  let negSumAff := sumChainAff w3LaneNegBitAff 2384 31
  obtain ⟨hPosScBits, hPosScVal⟩ := mulKx4Rows_sound 16 posSumAff sc 2884 pub priv
    (fun g hg => hRows g (by
      simp only [w3Mxfp4Circuit, posSumAff, sc, List.mem_append, hg, true_or, or_true]))
    hPosSumBits (fun j hj => by simpa [sc] using hBoolsSc j hj)
  obtain ⟨hNegScBits, hNegScVal⟩ := mulKx4Rows_sound 16 negSumAff sc 3005 pub priv
    (fun g hg => hRows g (by
      simp only [w3Mxfp4Circuit, negSumAff, sc, List.mem_append, hg, true_or, or_true]))
    hNegSumBits (fun j hj => by simpa [sc] using hBoolsSc j hj)
  -- Remainder `remBias ≤ 8` and round-to-even tie-break
  let rb := fun j => affWire (3144 + j)
  have hRbBits : ∀ j < 4, IsGf192Bit (evalAff (rb j) pub priv) := fun j hj => by
    have hIdx : 3144 + j = 3126 + (18 + j) := by omega
    simpa only [rb, evalAff_wire, hIdx] using hBoolsQr (18 + j) (by omega)
  have hRem32 : rowHolds ⟨rb 3, rb 2, affZero⟩ pub priv :=
    hRows _ (by simp only [w3Mxfp4Circuit, rb, List.mem_append, List.mem_cons, true_or, or_true])
  have hRem31 : rowHolds ⟨rb 3, rb 1, affZero⟩ pub priv :=
    hRows _ (by simp only [w3Mxfp4Circuit, rb, List.mem_append, List.mem_cons, true_or, or_true])
  have hRem30 : rowHolds ⟨rb 3, rb 0, affZero⟩ pub priv :=
    hRows _ (by simp only [w3Mxfp4Circuit, rb, List.mem_append, List.mem_cons, true_or, or_true])
  have hTie1 : rowHolds (prodRow (affAdd affOne (rb 2)) (affAdd affOne (rb 1)) 3148) pub priv :=
    hRows _ (by simp only [w3Mxfp4Circuit, rb, List.mem_append, List.mem_cons, true_or, or_true])
  have hTie2 : rowHolds (prodRow (affWire 3148) (affAdd affOne (rb 0)) 3149) pub priv :=
    hRows _ (by simp only [w3Mxfp4Circuit, rb, List.mem_append, List.mem_cons, true_or, or_true])
  have hTie3 : rowHolds ⟨affWire 3149, qb 0, affZero⟩ pub priv :=
    hRows _ (by simp only [w3Mxfp4Circuit, qb, List.mem_append, List.mem_cons, true_or, or_true])
  have hRbBoundAndTie :
      let remNat := bitsEvalNat 4 rb pub priv
      remNat ≤ 8 ∧ ((remNat = 0 ∨ remNat = 8) → gf192BitNat (evalAff (qb 0) pub priv) = 0) := by
    unfold rowHolds at hRem32 hRem31 hRem30 hTie3
    rw [prodRow_iff] at hTie1 hTie2
    have b0 := hRbBits 0 (by decide)
    have b1 := hRbBits 1 (by decide)
    have b2 := hRbBits 2 (by decide)
    have b3 := hRbBits 3 (by decide)
    have bq0 : IsGf192Bit (evalAff (qb 0) pub priv) := by simpa [qb] using hBoolsQr 0 (by decide)
    rcases b0 with e0 | e0 <;> rcases b1 with e1 | e1 <;>
      rcases b2 with e2 | e2 <;> rcases b3 with e3 | e3 <;> rcases bq0 with eq0 | eq0
    all_goals
      simp only [evalAff_zero, evalAff_one, evalAff_add, evalAff_wire, e0, e1, e2, e3, eq0,
        gf192_add_zero, gf192_add_self, gf192_zero_mul, gf192_mul_zero,
        gf192_one_mul] at hRem32 hRem31 hRem30 hTie1 hTie2 hTie3
      try rw [hTie1] at hTie2
      try simp only [gf192_zero_mul, gf192_one_mul] at hTie2
      try rw [hTie2] at hTie3
      try simp only [gf192_zero_mul, gf192_one_mul] at hTie3
      first
      | exact False.elim (gf192One_ne_zero hRem32)
      | exact False.elim (gf192One_ne_zero hRem31)
      | exact False.elim (gf192One_ne_zero hRem30)
      | exact False.elim (gf192One_ne_zero hTie3)
      | (simp only [bitsEvalNat, e0, e1, e2, e3, eq0, gf192BitNat, gf192_zero_ne_one, ↓reduceIte]
         exact ⟨by decide, fun _ => by omega⟩)
  -- Final 22-bit equation `posScaled + 524292 = negScaled + 8 * qBiasWord + remBias`
  let posScaled22 := fun j => if j < 20 then mulKx4OutAff 16 posSumAff sc 2884 j else affZero
  let negScaled22 := fun j => if j < 20 then mulKx4OutAff 16 negSumAff sc 3005 j else affZero
  let qbShift3 := fun j =>
    match j with
    | 0 => affZero | 1 => affZero | 2 => affZero
    | j' + 3 => if j' < 18 then qb j' else affZero
  let rb22 := fun j => if j < 4 then rb j else affZero
  have zeroCarryNat {idx : Nat} (hZ : rowHolds (zeroRow (affWire idx)) pub priv) :
      gf192BitNat (evalAff (affWire idx) pub priv) = 0 := by
    rw [zeroRow_iff] at hZ; rw [hZ]; simp [gf192BitNat]
  obtain ⟨hConstBits, hConstVal⟩ := bitsEvalNat_constBitAff 22 524292 (by decide) pub priv
  obtain ⟨_, hLhsBits, hLhsEq⟩ := rippleRows_sound 22 posScaled22 (constBitAff 524292) 3150 pub priv
    (fun g hg => hRows g (by simp only [w3Mxfp4Circuit, posScaled22, posSumAff, sc, List.mem_append, hg, true_or, or_true]))
    (fun j _ => by
      dsimp only [posScaled22]; split
      · next hlt => exact hPosScBits j hlt
      · exact Or.inl rfl)
    hConstBits
  have hc3171 := zeroCarryNat (hRows (zeroRow (affWire 3171))
    (by simp only [w3Mxfp4Circuit, List.mem_append, List.mem_cons, true_or, or_true]))
  have hr3171 : rippleCarryAff 3150 22 = affWire 3171 := rfl
  rw [hr3171, hc3171, Nat.mul_zero, Nat.add_zero] at hLhsEq
  have hQbShiftBits : ∀ j < 22, IsGf192Bit (evalAff (qbShift3 j) pub priv) := by
    intro j _; cases j with
    | zero => exact Or.inl rfl
    | succ j1 => cases j1 with
      | zero => exact Or.inl rfl
      | succ j2 => cases j2 with
        | zero => exact Or.inl rfl
        | succ j3 =>
          dsimp only [qbShift3]; split
          · next hlt => simpa [qb] using hBoolsQr j3 (by omega)
          · exact Or.inl rfl
  obtain ⟨_, hRhs1Bits, hRhs1Eq⟩ := rippleRows_sound 22 negScaled22 qbShift3 3172 pub priv
    (fun g hg => hRows g (by simp only [w3Mxfp4Circuit, negScaled22, negSumAff, sc, qbShift3, qb, List.mem_append, hg, true_or, or_true]))
    (fun j _ => by
      dsimp only [negScaled22]; split
      · next hlt => exact hNegScBits j hlt
      · exact Or.inl rfl)
    hQbShiftBits
  have hc3193 := zeroCarryNat (hRows (zeroRow (affWire 3193))
    (by simp only [w3Mxfp4Circuit, List.mem_append, List.mem_cons, true_or, or_true]))
  have hr3193 : rippleCarryAff 3172 22 = affWire 3193 := rfl
  rw [hr3193, hc3193, Nat.mul_zero, Nat.add_zero] at hRhs1Eq
  let rhs1 := rippleSumAff negScaled22 qbShift3 3172
  obtain ⟨_, hRhsBits, hRhsEq⟩ := rippleRows_sound 22 rhs1 rb22 3194 pub priv
    (fun g hg => hRows g (by simp only [w3Mxfp4Circuit, rhs1, negScaled22, negSumAff, sc, qbShift3, qb, rb22, rb, List.mem_append, hg, true_or, or_true]))
    hRhs1Bits
    (fun j _ => by
      dsimp only [rb22]; split
      · next hlt => exact hRbBits j hlt
      · exact Or.inl rfl)
  have hc3215 := zeroCarryNat (hRows (zeroRow (affWire 3215))
    (by simp only [w3Mxfp4Circuit, List.mem_append, List.mem_cons, true_or, or_true]))
  have hr3215 : rippleCarryAff 3194 22 = affWire 3215 := rfl
  rw [hr3215, hc3215, Nat.mul_zero, Nat.add_zero] at hRhsEq
  let lhs := rippleSumAff posScaled22 (constBitAff 524292) 3150
  let rhs := rippleSumAff rhs1 rb22 3194
  have hFinalRow : rowHolds (eqRow (packLaneAff 22 lhs) (packLaneAff 22 rhs)) pub priv :=
    hRows _ (by simp only [w3Mxfp4Circuit, List.mem_append]; right; simp [lhs, rhs, rhs1, posScaled22, negScaled22, qbShift3, rb22, sc, posSumAff, negSumAff, qb, rb])
  rw [eqRow_iff, packLaneAff_eval 22 (by decide) rhs pub priv hRhsBits] at hFinalRow
  have hLhsEqRhs : bitsEvalNat 22 lhs pub priv = bitsEvalNat 22 rhs pub priv := by
    have hLtR : bitsEvalNat 22 rhs pub priv < 2 ^ 22 := bitsEvalNat_lt 22 rhs pub priv
    have hLt64 : bitsEvalNat 22 rhs pub priv < 2 ^ 64 := Nat.lt_trans hLtR (by decide)
    have hEq := (packLaneAff_eq_laneWord_iff 22 (by decide) lhs pub priv
      (UInt64.ofNat (bitsEvalNat 22 rhs pub priv)) hLhsBits
      (by rw [UInt64.toNat_ofNat_of_lt' hLt64]; exact hLtR)).mp hFinalRow
    rwa [UInt64.toNat_ofNat_of_lt' hLt64] at hEq
  have hPos22Val : bitsEvalNat 22 posScaled22 pub priv =
      bitsEvalNat 16 posSumAff pub priv * scale := by
    rw [bitsEvalNat_pad_zero 20 22 (by decide), hPosScVal, hScNat]
  have hNeg22Val : bitsEvalNat 22 negScaled22 pub priv =
      bitsEvalNat 16 negSumAff pub priv * scale := by
    rw [bitsEvalNat_pad_zero 20 22 (by decide), hNegScVal, hScNat]
  have hQbShiftVal : bitsEvalNat 22 qbShift3 pub priv = 8 * qBiasWord := by
    rw [bitsEvalNat_shift3 19 (fun j' => if j' < 18 then qb j' else affZero) pub priv,
        bitsEvalNat_pad_zero 18 19 (by decide) qb pub priv, hQbNat]
  have hRb22Val : bitsEvalNat 22 rb22 pub priv = bitsEvalNat 4 rb pub priv :=
    bitsEvalNat_pad_zero 4 22 (by decide) rb pub priv
  rw [hPos22Val, hConstVal] at hLhsEq
  rw [hNeg22Val, hQbShiftVal] at hRhs1Eq
  dsimp only [lhs, rhs, rhs1] at hLhsEqRhs hRhsEq
  rw [← hRhs1Eq, hRb22Val] at hRhsEq
  have hBalanceNat : bitsEvalNat 16 posSumAff pub priv * scale + 524292 =
      bitsEvalNat 16 negSumAff pub priv * scale + 8 * qBiasWord + bitsEvalNat 4 rb pub priv := by
    omega
  -- Also extract `(qBiasWord % 2)` from bit 0 of `qb`
  have hQbParity : qBiasWord % 2 = gf192BitNat (evalAff (qb 0) pub priv) := by
    rw [← hQbNat]
    have hSplit1 : ∀ m, 0 < m → bitsEvalNat m qb pub priv % 2 = gf192BitNat (evalAff (qb 0) pub priv) := by
      intro m hm
      induction m with
      | zero => omega
      | succ m ih =>
        cases m with
        | zero =>
          simp only [bitsEvalNat, Nat.zero_add, Nat.pow_zero, Nat.one_mul]
          exact Nat.mod_eq_of_lt gf192BitNat_lt_two
        | succ m' =>
          unfold bitsEvalNat
          have hEven : 2 ∣ 2 ^ (m' + 1) * gf192BitNat (evalAff (qb (m' + 1)) pub priv) := by
            rw [Nat.pow_succ]
            refine ⟨2 ^ m' * gf192BitNat (evalAff (qb (m' + 1)) pub priv), ?_⟩
            rw [← Nat.mul_assoc, Nat.mul_comm _ 2]
          obtain ⟨t, ht⟩ := hEven
          rw [ht, Nat.add_mul_mod_self_left]
          exact ih (Nat.succ_pos m')
    exact hSplit1 18 (by decide)
  apply (roundEven_eight_iff (dot32Unscaled xBlock wBlock * Int.ofNat scale)
    (Int.ofNat qBiasWord - 65536)).mpr
  dsimp only
  have hRemLe := hRbBoundAndTie.1
  have hTieImp := hRbBoundAndTie.2
  have int_ofNat_mul (a b : Nat) : Int.ofNat (a * b) = Int.ofNat a * Int.ofNat b := rfl
  have int_ofNat_cast (a : Nat) : Int.ofNat a = (a : Int) := rfl
  have hDotScaled : dot32Unscaled xBlock wBlock * Int.ofNat scale =
      Int.ofNat (bitsEvalNat 16 posSumAff pub priv * scale) -
      Int.ofNat (bitsEvalNat 16 negSumAff pub priv * scale) := by
    rw [← hDotEq, Int.sub_mul, ← int_ofNat_mul, ← int_ofNat_mul]
  rw [hDotScaled]
  simp only [int_ofNat_cast]
  rcases (show bitsEvalNat 4 rb pub priv = 0 ∨
               (1 ≤ bitsEvalNat 4 rb pub priv ∧ bitsEvalNat 4 rb pub priv ≤ 7) ∨
               bitsEvalNat 4 rb pub priv = 8 by omega) with hR0 | hRMid | hR8
  · right
    have hPar0 := hTieImp (Or.inl hR0)
    omega
  · left
    omega
  · right
    have hPar0 := hTieImp (Or.inr hR8)
    omega

/-! ### Completeness of the MXFP4 witness builder -/

/-- The portion of a witness read by a gadget, in absolute wire coordinates. -/
private def WireAt (priv : Array W) (off : Nat) (xs : Array W) : Prop :=
  ∀ j < xs.size, priv[off + j]?.getD gf192Zero = xs[j]?.getD gf192Zero

private theorem WireAt.split {priv a b : Array W} {off : Nat}
    (h : WireAt priv off (a ++ b)) :
    WireAt priv off a ∧ WireAt priv (off + a.size) b := by
  constructor
  · intro j hj
    rw [h j (by rw [Array.size_append]; omega), Array.getElem?_append_left hj]
  · intro j hj
    rw [Nat.add_assoc, h (a.size + j) (by rw [Array.size_append]; omega),
      Array.getElem?_append_right (by omega), Nat.add_sub_cancel_left]

private theorem WireAt.bits {priv : Array W} {off k n : Nat}
    (h : WireAt priv off (natBitsArray k n)) :
    ∀ j < k, priv[off + j]?.getD gf192Zero = ofBit (natBit n j == 1) :=
  fun j hj => (h j (by simpa using hj)).trans (getD_natBitsArray _ _ j hj)

private theorem WireAt.carries {priv : Array W} {off k a b : Nat}
    (h : WireAt priv off (rippleCarriesArray k a b)) :
    ∀ j < k, priv[off + j]?.getD gf192Zero =
      ofBit (decide (a % 2 ^ (j + 1) + b % 2 ^ (j + 1) ≥ 2 ^ (j + 1))) :=
  fun j hj => (h j (by simpa using hj)).trans (getD_rippleCarriesArray _ _ _ j hj)

private theorem sumChainRows_complete (f : Nat → Nat → SparseAffine W) (cBase : Nat)
    (pub priv : Array W) (v : Nat → Nat) (n : Nat) (hn : n ≤ 31)
    (hv : ∀ i ≤ n, v i ≤ 144)
    (hf : ∀ i ≤ n, ∀ j < 16, evalAff (f i j) pub priv = ofBit (natBit (v i) j == 1))
    (hw : WireAt priv cBase (sumSteps v n).1) :
    (∀ g ∈ sumChainRows f cBase n, rowHolds g pub priv) ∧
    (sumSteps v n).2 ≤ 144 * (n + 1) ∧
    (∀ j < 16, evalAff (sumChainAff f cBase n j) pub priv =
      ofBit (natBit (sumSteps v n).2 j == 1)) := by
  induction n with
  | zero =>
    refine ⟨by simp [sumChainRows], hv 0 (Nat.le_refl _), ?_⟩
    exact hf 0 (Nat.le_refl _)
  | succ n ih =>
    rw [sumSteps_succ] at hw ⊢
    obtain ⟨hprev, hlast⟩ := hw.split
    rw [sumSteps_size] at hlast
    obtain ⟨hr, hb, hs⟩ := ih (by omega)
      (fun i hi => hv i (Nat.le_succ_of_le hi))
      (fun i hi => hf i (Nat.le_succ_of_le hi)) hprev
    have hnext := hv (n + 1) (Nat.le_refl _)
    obtain ⟨ha, _, _, _, hout⟩ := nonOverflowRipple_complete 15 (sumChainAff f cBase n)
      (f (n + 1)) (cBase + n * 16) pub priv (sumSteps v n).2 (v (n + 1)) (by omega)
      hs (hf (n + 1) (Nat.le_refl _)) hlast.carries
    rw [sumChainRows, List.forall_mem_append]
    exact ⟨⟨hr, ha⟩, by dsimp only; omega, hout⟩

private theorem natBit_shift_mul (d n j : Nat) :
    natBit (2 ^ d * n) (j + d) = natBit n j := by
  unfold natBit
  rw [Nat.add_comm j d, Nat.pow_add, Nat.mul_div_mul_left _ _ (Nat.pow_pos (by decide))]

private theorem extend_eval_bits {f : Nat → SparseAffine W} {pub priv : Array W} {n k : Nat}
    (hn : n < 2 ^ k) (hf : ∀ j < k, evalAff (f j) pub priv = ofBit (natBit n j == 1)) :
    ∀ j, evalAff (if j < k then f j else affZero) pub priv = ofBit (natBit n j == 1) := by
  intro j
  by_cases hj : j < k
  · rw [ite_eq_left hj, hf j hj]
  · rw [ite_eq_right hj, evalAff_zero, natBit,
      Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hn (Nat.pow_le_pow_right (by decide) (by omega)))]
    rfl

private theorem mul_ofBit (x y : Bool) :
    gf192MulExec (ofBit x) (ofBit y) = ofBit (x && y) := by
  cases x <;> cases y <;> simp [ofBit]

/-- The partial products and all three adders implement multiplication by a nibble. -/
private theorem mulKx4Rows_complete (k : Nat) (a b : Nat → SparseAffine W) (wOff : Nat)
    (pub priv : Array W) (x y : Nat) (_hk : 4 ≤ k) (hx : x < 2 ^ k) (hy : y < 16)
    (ha : ∀ j < k, evalAff (a j) pub priv = ofBit (natBit x j == 1))
    (hb : ∀ j < 4, evalAff (b j) pub priv = ofBit (natBit y j == 1))
    (hw : WireAt priv wOff (mulKx4Witness k x y)) :
    (∀ g ∈ mulKx4Rows k a b wOff, rowHolds g pub priv) ∧
    (∀ j < k + 4, evalAff (mulKx4OutAff k a b wOff j) pub priv =
      ofBit (natBit (x * y) j == 1)) := by
  let digit := fun s r => ofBit ((natBit x r == 1) && (natBit y s == 1))
  let pps := ((List.range 4).flatMap fun s => (List.range k).map (digit s)).toArray
  let p := fun s => if natBit y s == 1 then 2 ^ s * x else 0
  have hBank := flatMap_range_bank 4 k digit
  have hSize : pps.size = 4 * k := by unfold pps; rw [List.size_toArray]; exact hBank.1
  have hp0 : p 0 = if natBit y 0 == 1 then x else 0 := by simp [p]
  have hw' : WireAt priv wOff (pps ++
      rippleCarriesArray (k + 2) (p 0) (p 1) ++
      rippleCarriesArray (k + 3) (p 0 + p 1) (p 2) ++
      rippleCarriesArray (k + 4) (p 0 + p 1 + p 2) (p 3)) := by
    rw [hp0]
    exact hw
  obtain ⟨hw, hc3⟩ := hw'.split
  obtain ⟨hw, hc2⟩ := hw.split
  obtain ⟨hw, hc1⟩ := hw.split
  simp only [Array.size_append, hSize, size_rippleCarriesArray, ← Nat.add_assoc] at hc1 hc2 hc3
  have hget : ∀ s < 4, ∀ r < k, priv[wOff + s * k + r]?.getD gf192Zero = digit s r := by
    intro s hs r hr
    have bound := Nat.mul_le_mul_right k hs
    rw [Nat.succ_mul] at bound
    rw [Nat.add_assoc, hw _ (by rw [hSize]; omega)]
    unfold pps
    rw [List.getElem?_toArray, hBank.2 s hs r hr]
    rfl
  have hprod : ∀ s < 4, ∀ r < k,
      rowHolds (prodRow (a r) (b s) (wOff + s * k + r)) pub priv := by
    intro s hs r hr
    rw [prodRow_iff, hget s hs r hr, ha r hr, hb s hs, mul_ofBit]
  let pp := fun s r => if r < k then affWire (wOff + s * k + r) else affZero
  have hpp : ∀ s < 4, ∀ r, evalAff (pp s r) pub priv = ofBit (natBit (p s) (r + s) == 1) := by
    intro s hs r
    by_cases hybit : (natBit y s == 1) = true
    · simp only [p, hybit, ↓reduceIte, natBit_shift_mul]
      apply extend_eval_bits (f := fun j => affWire (wOff + s * k + j)) hx _ r
      intro j hj
      simp only [evalAff_wire, hget s hs j hj, digit, hybit, Bool.and_true]
    · simp only [p, hybit, pp]
      split
      · next hr =>
        simp only [evalAff_wire, hget s hs r hr, digit, Bool.eq_false_iff.mpr hybit, Bool.and_false]
        simp [natBit]
      · simp [natBit, ofBit]
  have hlo : ∀ s j, j < s → natBit (p s) j = 0 := by
    intro s j hj
    unfold p natBit
    split
    · have hp : 2 ^ s = 2 ^ j * (2 * 2 ^ (s - j - 1)) := by
        rw [← Nat.pow_succ', ← Nat.pow_add, show j + (s - j - 1 + 1) = s by omega]
      rw [hp, Nat.mul_assoc, Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide)),
        Nat.mul_assoc, Nat.mul_mod_right]
    · simp
  let sh1 := fun j => match j with | 0 => affZero | j' + 1 => pp 1 j'
  let sh2 := fun j => match j with | 0 => affZero | 1 => affZero | j' + 2 => pp 2 j'
  let sh3 := fun j => match j with | 0 => affZero | 1 => affZero | 2 => affZero | j' + 3 => pp 3 j'
  have h1 : ∀ j, evalAff (sh1 j) pub priv = ofBit (natBit (p 1) j == 1) := by
    rintro (_|j)
    · rw [hlo 1 0 (by decide)]; rfl
    · exact hpp 1 (by decide) j
  have h2 : ∀ j, evalAff (sh2 j) pub priv = ofBit (natBit (p 2) j == 1) := by
    rintro (_|_|j)
    · rw [hlo 2 0 (by decide)]; rfl
    · rw [hlo 2 1 (by decide)]; rfl
    · exact hpp 2 (by decide) j
  have h3 : ∀ j, evalAff (sh3 j) pub priv = ofBit (natBit (p 3) j == 1) := by
    rintro (_|_|_|j)
    · rw [hlo 3 0 (by decide)]; rfl
    · rw [hlo 3 1 (by decide)]; rfl
    · rw [hlo 3 2 (by decide)]; rfl
    · exact hpp 3 (by decide) j
  have hlim (s : Nat) : p s ≤ 2 ^ s * x := by unfold p; split <;> omega
  have hp1 : p 0 + p 1 < 2 ^ (k + 2) := by
    rw [Nat.pow_add]
    have := hlim 0
    have := hlim 1
    omega
  have hp2 : p 0 + p 1 + p 2 < 2 ^ (k + 3) := by
    rw [Nat.pow_add] at hp1 ⊢
    have := hlim 2
    omega
  have hp3 : p 0 + p 1 + p 2 + p 3 < 2 ^ (k + 4) := by
    rw [Nat.pow_add] at hp2 ⊢
    have := hlim 3
    omega
  let c1 := wOff + 4 * k
  let c2 := c1 + (k + 2)
  let c3 := c2 + (k + 3)
  let s1 := rippleSumAff (pp 0) sh1 c1
  let s1Pad := fun j => if j < k + 2 then s1 j else affZero
  let s2 := rippleSumAff s1Pad sh2 c2
  let s2Pad := fun j => if j < k + 3 then s2 j else affZero
  obtain ⟨hr1, _, _, _, hs1⟩ := nonOverflowRipple_complete (k + 1) (pp 0) sh1 c1 pub priv
    _ _ hp1 (fun j _ => hpp 0 (by decide) j) (fun j _ => h1 j) hc1.carries
  obtain ⟨hr2, _, _, _, hs2⟩ := nonOverflowRipple_complete (k + 2) s1Pad sh2 c2 pub priv
    _ _ hp2 (fun j _ => extend_eval_bits hp1 hs1 j) (fun j _ => h2 j) hc2.carries
  obtain ⟨hr3, _, _, _, hs3⟩ := nonOverflowRipple_complete (k + 3) s2Pad sh3 c3 pub priv
    _ _ hp3 (fun j _ => extend_eval_bits hp2 hs2 j) (fun j _ => h3 j) hc3.carries
  constructor
  · simp only [mulKx4Rows, List.forall_mem_append, List.forall_mem_flatMap, List.forall_mem_map,
      List.mem_range]
    exact ⟨⟨⟨hprod, hr1⟩, hr2⟩, hr3⟩
  · have hp (s : Nat) : p s = x * (2 ^ s * natBit y s) := by
      have hbit : natBit y s < 2 := Nat.mod_lt _ (by decide)
      rcases (show natBit y s = 0 ∨ natBit y s = 1 by omega) with h | h <;>
        simp [p, h, Nat.mul_comm]
    have hy' := natBits_reconstruct 4 y
    rw [Nat.mod_eq_of_lt hy] at hy'
    simp only [List.range_succ, List.range_zero, List.foldl_append, List.foldl_cons,
      List.foldl_nil, Nat.zero_add] at hy'
    rw [hp 0, hp 1, hp 2, hp 3, ← Nat.mul_add, ← Nat.mul_add, ← Nat.mul_add, hy'] at hs3
    exact hs3

/-- Each nibble of the original bytes, with no permutation or scale-byte dependence. -/
private theorem packedNibble (off : Nat) (pub priv : Array W) (b : OcpMxBlock17)
    (h : WireAt priv off (natBitsArray 64 (packBlockHalf b false).toNat ++
      natBitsArray 64 (packBlockHalf b true).toNat)) (i : Fin 32) :
    (∀ j < 4, IsGf192Bit (evalAff (affWire (off + 4 * i.val + j)) pub priv)) ∧
      bitsEvalNat 4 (fun j => affWire (off + 4 * i.val + j)) pub priv = (b.nibble i).val := by
  obtain ⟨hLo, hHi⟩ := h.split
  rw [size_natBitsArray] at hHi
  have hLo := hLo.bits
  have hHi := hHi.bits
  have hb : ∀ j < 128, IsGf192Bit (priv[off + j]?.getD gf192Zero) := by
    intro j hj
    by_cases hlt : j < 64
    · rw [hLo j hlt]
      exact isGf192Bit_ofBit _
    · rw [show off + j = off + 64 + (j - 64) by omega, hHi _ (by omega)]
      exact isGf192Bit_ofBit _
  have hx := extractMxfpBlock_eq_unpack off pub priv (packBlockHalf b false) (packBlockHalf b true)
    ((bitsEvalNat_of_natBit _ _ _ pub priv hLo).trans (Nat.mod_eq_of_lt (packBlockHalf b false).toNat_lt))
    ((bitsEvalNat_of_natBit _ _ _ pub priv hHi).trans (Nat.mod_eq_of_lt (packBlockHalf b true).toNat_lt))
  rw [unpackHalfBlock_packBlockHalf] at hx
  refine ⟨fun j hj => ?_, ?_⟩
  · rw [evalAff_wire, Nat.add_assoc]
    exact hb _ (by omega)
  · rw [← extractMxfpBlock_nibble off pub priv hb i, hx]
    rfl

private theorem ocpDecodeRows_complete (b : Nat → SparseAffine W) (off : Nat) (pub priv : Array W)
    (n : Fin 16) (hbits : ∀ j < 4, IsGf192Bit (evalAff (b j) pub priv))
    (hval : bitsEvalNat 4 b pub priv = n.val)
    (hdec : WireAt priv off (ocpDecodeWitness n.val)) :
    (∀ g ∈ ocpDecodeRows b off, rowHolds g pub priv) ∧
    (ocpDecodeTwiceE2M1 n).natAbs ≤ 12 ∧
    (∀ j < 4, evalAff (ocpMagBitAff b off j) pub priv =
      ofBit (natBit (ocpDecodeTwiceE2M1 n).natAbs j == 1)) ∧
    evalAff (b 3) pub priv = ofBit (natBit n.val 3 == 1) ∧
    ocpDecodeTwiceE2M1 n =
      (if natBit n.val 3 == 1 then -Int.ofNat (ocpDecodeTwiceE2M1 n).natAbs
       else Int.ofNat (ocpDecodeTwiceE2M1 n).natAbs) := by
  change ∀ j < 3, priv[off + j]?.getD gf192Zero = (ocpDecodeWitness n.val)[j]?.getD gf192Zero at hdec
  have he := bit_eq_ofBit_of_bitsEvalNat 4 b pub priv n.val hbits hval
  have hr : ∀ g ∈ ocpDecodeRows b off, rowHolds g pub priv := by
    simp only [ocpDecodeRows, List.forall_mem_cons, List.not_mem_nil, false_implies,
      implies_true, and_true, prodRow_iff, evalAff_wire, he 0 (by decide), he 1 (by decide),
      he 2 (by decide)]
    refine ⟨?_, ?_, ?_⟩
    · rw [show off = off + 0 from rfl, hdec 0 (by decide)]
      exact (mul_ofBit _ _).symm
    · rw [hdec 1 (by decide)]
      exact (mul_ofBit _ _).symm
    · rw [hdec 2 (by decide), hdec 1 (by decide)]
      exact (mul_ofBit _ _).symm
  obtain ⟨hm, hbound, hsign⟩ := ocpDecodeRows_sound b off pub priv hr hbits
  rw [show (⟨bitsEvalNat 4 b pub priv, bitsEvalNat_lt 4 b pub priv⟩ : Fin 16) = n from Fin.ext hval,
    he 3 (by decide), gf192BitNat_ofBit] at hsign
  have hmag : bitsEvalNat 4 (ocpMagBitAff b off) pub priv = (ocpDecodeTwiceE2M1 n).natAbs := by
    rw [← hsign]
    split <;> simp
  refine ⟨hr, hmag ▸ hbound, bit_eq_ofBit_of_bitsEvalNat _ _ _ _ _ hm hmag, he 3 (by decide), ?_⟩
  rw [← hmag]
  simpa using hsign.symm

private theorem signedSplit (a b : Nat) (x y : Bool) :
    Int.ofNat (if x != y then 0 else a * b) - Int.ofNat (if x != y then a * b else 0) =
      (if x then -Int.ofNat a else Int.ofNat a) * (if y then -Int.ofNat b else Int.ofNat b) := by
  cases x <;> cases y <;> simp [Int.neg_mul, Int.mul_neg]

private theorem w3Lane_complete (x w : OcpMxBlock17) (i : Fin 32) (pub priv : Array W)
    (hx : WireAt priv 0 (natBitsArray 64 (packBlockHalf x false).toNat ++
      natBitsArray 64 (packBlockHalf x true).toNat))
    (hw : WireAt priv 128 (natBitsArray 64 (packBlockHalf w false).toNat ++
      natBitsArray 64 (packBlockHalf w true).toNat))
    (hl : WireAt priv (w3LaneBase i.val) (w3LaneTerm x w i).2.2) :
    let t := w3LaneTerm x w i
    (∀ g ∈ w3LaneRows i.val, rowHolds g pub priv) ∧
    (∀ j < 16, evalAff (w3LanePosBitAff i.val j) pub priv = ofBit (natBit t.1 j == 1)) ∧
    (∀ j < 16, evalAff (w3LaneNegBitAff i.val j) pub priv = ofBit (natBit t.2.1 j == 1)) ∧
    t.1 ≤ 144 ∧ t.2.1 ≤ 144 ∧
    Int.ofNat t.1 - Int.ofNat t.2.1 =
      ocpDecodeTwiceE2M1 (x.nibble i) * ocpDecodeTwiceE2M1 (w.nibble i) := by
  intro t
  let n := x.nibble i
  let m := w.nibble i
  let xm := (ocpDecodeTwiceE2M1 n).natAbs
  let wm := (ocpDecodeTwiceE2M1 m).natAbs
  let sx := natBit n.val 3 == 1
  let sw := natBit m.val 3 == 1
  let sign := sx != sw
  let base := w3LaneBase i.val
  let xb := w3XBitAff i.val
  let wb := w3WBitAff i.val
  have hxBits := packedNibble 0 pub priv x hx i
  simp only [Nat.zero_add] at hxBits
  have hwBits := packedNibble 128 pub priv w hw i
  change WireAt priv base (ocpDecodeWitness n.val ++ ocpDecodeWitness m.val ++
    mulKx4Witness 4 xm wm ++ natBitsArray 8 t.2.1) at hl
  obtain ⟨hdecMul, hneg⟩ := hl.split
  obtain ⟨hdec, hmul⟩ := hdecMul.split
  obtain ⟨hxn, hwn⟩ := hdec.split
  simp only [Array.size_append, mulKx4Witness_size, mulKx4Wires,
    show (ocpDecodeWitness n.val).size = 3 from rfl,
    show (ocpDecodeWitness m.val).size = 3 from rfl] at hneg hmul hwn
  obtain ⟨hxr, hxb, hxm, hxs, hxv⟩ :=
    ocpDecodeRows_complete xb base pub priv n hxBits.1 hxBits.2 hxn
  obtain ⟨hwr, hwb, hwm, hws, hwv⟩ :=
    ocpDecodeRows_complete wb (base + 3) pub priv m hwBits.1 hwBits.2 hwn
  obtain ⟨hmr, hp⟩ := mulKx4Rows_complete 4 (ocpMagBitAff xb base) (ocpMagBitAff wb (base + 3))
    (base + 6) pub priv xm wm (by decide) (Nat.lt_of_le_of_lt hxb (by decide))
    (Nat.lt_of_le_of_lt hwb (by decide)) hxm hwm hmul
  have hb : xm * wm ≤ 144 := Nat.mul_le_mul hxb hwb
  have hposVal : t.1 = if sign then 0 else xm * wm := rfl
  have hnegVal : t.2.1 = if sign then xm * wm else 0 := rfl
  have hposBound : t.1 ≤ 144 := by rw [hposVal]; split <;> omega
  have hnegBound : t.2.1 ≤ 144 := by rw [hnegVal]; split <;> omega
  have hs : evalAff (affAdd (xb 3) (wb 3)) pub priv = ofBit sign := by
    rw [evalAff_add, hxs, hws]
    change gf192AddExec (ofBit sx) (ofBit sw) = ofBit (sx != sw)
    cases sx <;> cases sw <;> simp [ofBit]
  have hN : ∀ j < 8, priv[base + 43 + j]?.getD gf192Zero =
      ofBit (natBit t.2.1 j == 1) := hneg.bits
  have hP : ∀ j < 8, evalAff (w3LaneProdAff i.val j) pub priv =
      ofBit (natBit (xm * wm) j == 1) := hp
  refine ⟨?_, ?_, ?_, hposBound, hnegBound, ?_⟩
  · simp only [w3LaneRows, List.forall_mem_append, List.forall_mem_map, List.mem_range]
    refine ⟨⟨⟨hxr, hwr⟩, hmr⟩, ?_⟩
    intro j hj
    rw [prodRow_iff]
    change priv[base + 43 + j]?.getD gf192Zero =
      gf192MulExec (evalAff (affAdd (xb 3) (wb 3)) pub priv)
        (evalAff (w3LaneProdAff i.val j) pub priv)
    rw [hN j hj, hs, hP j hj, hnegVal]
    cases sign <;> simp [ofBit, natBit]
  · intro j _
    refine extend_eval_bits (k := 8)
      (f := fun r => affAdd (w3LaneProdAff i.val r) (affWire (base + 43 + r)))
      (Nat.lt_of_le_of_lt hposBound (by decide)) ?_ j
    intro r hr
    rw [evalAff_add, evalAff_wire, hP r hr, hN r hr, hposVal, hnegVal]
    cases sign <;> simp [ofBit, natBit]
  · intro j _
    refine extend_eval_bits (k := 8) (f := fun r => affWire (base + 43 + r))
      (Nat.lt_of_le_of_lt hnegBound (by decide)) ?_ j
    intro r hr
    rw [evalAff_wire, hN r hr]
  · rw [hposVal, hnegVal]
    exact (signedSplit xm wm sx sw).trans (congr (congrArg Int.mul hxv.symm) hwv.symm)

private theorem WireAt.chunks {priv : Array W} {off width : Nat} {cs : List (Array W)}
    (h : WireAt priv off (cs.foldl (· ++ ·) #[])) (hs : ∀ c ∈ cs, c.size = width)
    (m : Nat) (hm : m < cs.length) :
    WireAt priv (off + m * width) (cs[m]'hm) := by
  intro j hj
  rw [hs _ (List.getElem_mem hm)] at hj
  have hlen : (cs.foldl (· ++ ·) #[]).size = cs.length * width := by
    simpa only [Array.size_empty, Nat.zero_add, id] using foldl_append_const_size cs id width hs #[]
  have hbound : m * width + j < (cs.foldl (· ++ ·) #[]).size := by
    rw [hlen]
    have hle := Nat.mul_le_mul_right width hm
    rw [Nat.succ_mul] at hle
    omega
  rw [Nat.add_assoc, h _ hbound]
  simpa only [Nat.zero_add, Nat.mul_comm width m] using
    foldl_chunks_getD width cs #[] 0 rfl hs m j hm hj

private theorem w3LaneWireAt (x w : OcpMxBlock17) (priv : Array W)
    (h : WireAt priv 256 ((Array.ofFn (w3LaneTerm x w)).foldl (fun acc t => acc ++ t.2.2) #[]))
    (i : Fin 32) : WireAt priv (w3LaneBase i.val) (w3LaneTerm x w i).2.2 := by
  let cs := (Array.ofFn (w3LaneTerm x w)).toList.map (·.2.2)
  have elem (j : Nat) (hj : j < cs.length) :
      cs[j] = (w3LaneTerm x w ⟨j, by simpa [cs] using hj⟩).2.2 := by
    simp only [cs, List.getElem_map, Array.getElem_toList, Array.getElem_ofFn]
  have hs : ∀ c ∈ cs, c.size = w3LaneWires := by
    intro c hc
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc
    rw [elem j hj]
    simp [w3LaneTerm, ocpDecodeWitness, mulKx4Witness_size, mulKx4Wires, w3LaneWires]
  have hcs : WireAt priv 256 (cs.foldl (· ++ ·) #[]) := by
    rw [← Array.foldl_toList] at h
    simpa only [cs, List.foldl_map] using h
  have hi : i.val < cs.length := by simp [cs]
  have hget := hcs.chunks hs i.val hi
  rw [elem i.val hi] at hget
  exact hget

/-- Read each of the 32 lane banks, forward its two eight-bit outputs to
the positive and negative accumulators, then recombine the exact signed sum. -/
private theorem w3Lanes_complete (x w : OcpMxBlock17) (pub priv : Array W)
    (hX : WireAt priv 0 (natBitsArray 64 (packBlockHalf x false).toNat ++
      natBitsArray 64 (packBlockHalf x true).toNat))
    (hW : WireAt priv 128 (natBitsArray 64 (packBlockHalf w false).toNat ++
      natBitsArray 64 (packBlockHalf w true).toNat))
    (hLane : WireAt priv 256 ((Array.ofFn (w3LaneTerm x w)).foldl (fun acc t => acc ++ t.2.2) #[]))
    (hPos : WireAt priv 1888 (sumSteps
      (fun i => ((Array.ofFn (w3LaneTerm x w))[i]?.map (·.1)).getD 0) 31).1)
    (hNeg : WireAt priv 2384 (sumSteps
      (fun i => ((Array.ofFn (w3LaneTerm x w))[i]?.map (·.2.1)).getD 0) 31).1) :
    let ts := Array.ofFn (w3LaneTerm x w)
    let pos := fun i => (ts[i]?.map (·.1)).getD 0
    let neg := fun i => (ts[i]?.map (·.2.1)).getD 0
    (∀ g ∈ (List.range 32).flatMap w3LaneRows, rowHolds g pub priv) ∧
    (∀ g ∈ sumChainRows w3LanePosBitAff 1888 31, rowHolds g pub priv) ∧
    (∀ g ∈ sumChainRows w3LaneNegBitAff 2384 31, rowHolds g pub priv) ∧
    (sumSteps pos 31).2 ≤ 4608 ∧ (sumSteps neg 31).2 ≤ 4608 ∧
    (∀ j < 16, evalAff (sumChainAff w3LanePosBitAff 1888 31 j) pub priv =
      ofBit (natBit (sumSteps pos 31).2 j == 1)) ∧
    (∀ j < 16, evalAff (sumChainAff w3LaneNegBitAff 2384 31 j) pub priv =
      ofBit (natBit (sumSteps neg 31).2 j == 1)) ∧
    Int.ofNat (sumSteps pos 31).2 - Int.ofNat (sumSteps neg 31).2 = dot32Unscaled x w := by
  intro ts pos neg
  have lane (i : Fin 32) :
      (∀ g ∈ w3LaneRows i.val, rowHolds g pub priv) ∧
      (∀ j < 16, evalAff (w3LanePosBitAff i.val j) pub priv = ofBit (natBit (pos i.val) j == 1)) ∧
      (∀ j < 16, evalAff (w3LaneNegBitAff i.val j) pub priv = ofBit (natBit (neg i.val) j == 1)) ∧
      pos i.val ≤ 144 ∧ neg i.val ≤ 144 ∧
      Int.ofNat (pos i.val) - Int.ofNat (neg i.val) =
        ocpDecodeTwiceE2M1 (x.nibble i) * ocpDecodeTwiceE2M1 (w.nibble i) := by
    simp only [pos, neg, ts, Array.getElem?_ofFn, i.isLt, ↓reduceDIte, Option.map_some, Option.getD_some]
    exact w3Lane_complete x w i pub priv hX hW (w3LaneWireAt x w priv hLane i)
  obtain ⟨hpRows, hp, hpBits⟩ :=
    sumChainRows_complete w3LanePosBitAff 1888 pub priv pos 31 (Nat.le_refl _)
      (fun i hi => (lane ⟨i, by omega⟩).2.2.2.1)
      (fun i hi => (lane ⟨i, by omega⟩).2.1) hPos
  obtain ⟨hnRows, hn, hnBits⟩ :=
    sumChainRows_complete w3LaneNegBitAff 2384 pub priv neg 31 (Nat.le_refl _)
      (fun i hi => (lane ⟨i, by omega⟩).2.2.2.2.1)
      (fun i hi => (lane ⟨i, by omega⟩).2.2.1) hNeg
  refine ⟨?_, hpRows, hnRows, hp, hn, hpBits, hnBits, ?_⟩
  · simp only [List.forall_mem_flatMap, List.mem_range]
    exact fun i hi => (lane ⟨i, hi⟩).1
  · rw [sumSteps_value, sumSteps_value]
    exact dot_of_split x w pos neg (fun i => (lane i).2.2.2.2.2)

private theorem roundBounds (p n : Nat) (q : Int) (qb rb : Nat)
    (hp : p ≤ 69120) (hn : n ≤ 69120)
    (hRound : roundEven (Int.ofNat p - Int.ofNat n) 8 = q)
    (hq : qb = (q + 65536).toNat)
    (hr : rb = (Int.ofNat p - Int.ofNat n - 8 * q + 4).toNat) :
    qb < 2 ^ 18 ∧ rb ≤ 8 ∧ ((rb = 0 ∨ rb = 8) → qb % 2 = 0) ∧
    p + 524292 = n + 8 * qb + rb := by
  have h := (roundEven_eight_iff _ _).mp hRound
  have cast (a : Nat) : Int.ofNat a = (a : Int) := rfl
  simp only [cast] at h hr
  omega

private theorem roundTieBits (rb qb : Nat) (hr : rb ≤ 8) (he : (rb = 0 ∨ rb = 8) → qb % 2 = 0) :
    let b := fun (i : Nat) => natBit rb i == 1
    let q := natBit qb 0 == 1
    gf192MulExec (ofBit (b 3)) (ofBit (b 2)) = gf192Zero ∧
    gf192MulExec (ofBit (b 3)) (ofBit (b 1)) = gf192Zero ∧
    gf192MulExec (ofBit (b 3)) (ofBit (b 0)) = gf192Zero ∧
    gf192MulExec (ofBit ((!b 2 && !b 1) && !b 0)) (ofBit q) = gf192Zero := by
  intro b q
  have zero (x y : Bool) (hz : x = false ∨ y = false) :
      gf192MulExec (ofBit x) (ofBit y) = gf192Zero := by
    rw [mul_ofBit, Bool.and_eq_false_iff.mpr hz]
    rfl
  refine ⟨zero _ _ ?_, zero _ _ ?_, zero _ _ ?_, zero _ _ ?_⟩
  all_goals
    simp only [b, q, natBit, Bool.and_eq_false_iff, Bool.not_eq_false',
      beq_iff_eq, beq_eq_false_iff_ne]
    omega

/-- The last 90 wires witness the biased quotient, the signed remainder and
its two tie tests, and the three non-overflowing additions of the final equation. -/
private theorem w3Round_complete (pub priv : Array W) (pos neg : Nat → SparseAffine W)
    (p n : Nat) (q : Int) (qb rb : Nat) (hp : p ≤ 69120) (hn : n ≤ 69120)
    (hRound : roundEven (Int.ofNat p - Int.ofNat n) 8 = q)
    (hQ : qb = (q + 65536).toNat)
    (hR : rb = (Int.ofNat p - Int.ofNat n - 8 * q + 4).toNat)
    (hHeader : pub[3]?.getD gf192Zero = laneWord (UInt64.ofNat qb))
    (hPos : ∀ j < 20, evalAff (pos j) pub priv = ofBit (natBit p j == 1))
    (hNeg : ∀ j < 20, evalAff (neg j) pub priv = ofBit (natBit n j == 1))
    (hwQ : WireAt priv 3126 (natBitsArray 18 qb))
    (hwR : WireAt priv 3144 (natBitsArray 4 rb))
    (hwZ : let b := fun j => natBit rb j == 1
           let z := !b 2 && !b 1
           WireAt priv 3148 #[ofBit z, ofBit (z && !b 0)])
    (hwL : WireAt priv 3150 (rippleCarriesArray 22 p 524292))
    (hw1 : WireAt priv 3172 (rippleCarriesArray 22 n (8 * qb)))
    (hw2 : WireAt priv 3194 (rippleCarriesArray 22 (n + 8 * qb) rb)) :
    let ps := fun j => if j < 20 then pos j else affZero
    let ns := fun j => if j < 20 then neg j else affZero
    let qBits := fun j => affWire (3126 + j)
    let qShift := fun j =>
      match j with
      | 0 => affZero | 1 => affZero | 2 => affZero
      | j' + 3 => if j' < 18 then qBits j' else affZero
    let rBits := fun j => affWire (3144 + j)
    let rem22 := fun j => if j < 4 then rBits j else affZero
    let lhs := rippleSumAff ps (constBitAff 524292) 3150
    let rhs1 := rippleSumAff ns qShift 3172
    let rhs := rippleSumAff rhs1 rem22 3194
    (∀ g ∈ boolRangeRows 3126 22, rowHolds g pub priv) ∧
    rowHolds (eqRow (packLaneAff 18 qBits) (affInput 3)) pub priv ∧
    rowHolds ⟨rBits 3, rBits 2, affZero⟩ pub priv ∧
    rowHolds ⟨rBits 3, rBits 1, affZero⟩ pub priv ∧
    rowHolds ⟨rBits 3, rBits 0, affZero⟩ pub priv ∧
    rowHolds (prodRow (affAdd affOne (rBits 2)) (affAdd affOne (rBits 1)) 3148) pub priv ∧
    rowHolds (prodRow (affWire 3148) (affAdd affOne (rBits 0)) 3149) pub priv ∧
    rowHolds ⟨affWire 3149, qBits 0, affZero⟩ pub priv ∧
    (∀ g ∈ rippleRows 22 ps (constBitAff 524292) 3150, rowHolds g pub priv) ∧
    rowHolds (zeroRow (affWire 3171)) pub priv ∧
    (∀ g ∈ rippleRows 22 ns qShift 3172, rowHolds g pub priv) ∧
    rowHolds (zeroRow (affWire 3193)) pub priv ∧
    (∀ g ∈ rippleRows 22 rhs1 rem22 3194, rowHolds g pub priv) ∧
    rowHolds (zeroRow (affWire 3215)) pub priv ∧
    rowHolds (eqRow (packLaneAff 22 lhs) (packLaneAff 22 rhs)) pub priv := by
  intro ps ns qBits qShift rBits rem22 lhs rhs1 rhs
  obtain ⟨hqb, hrb, he, hbal⟩ := roundBounds p n q qb rb hp hn hRound hQ hR
  have hq : ∀ j < 18, evalAff (qBits j) pub priv = ofBit (natBit qb j == 1) :=
    fun j hj => (evalAff_wire _ _ _).trans (hwQ.bits j hj)
  have hr : ∀ j < 4, evalAff (rBits j) pub priv = ofBit (natBit rb j == 1) :=
    fun j hj => (evalAff_wire _ _ _).trans (hwR.bits j hj)
  have hbs : ∀ g ∈ boolRangeRows 3126 22, rowHolds g pub priv := by
    apply (boolRangeRows_iff _ _ _ _).mpr
    intro j hj
    by_cases hlt : j < 18
    · rw [hwQ.bits j hlt]
      exact isGf192Bit_ofBit _
    · rw [show 3126 + j = 3144 + (j - 18) by omega, hwR.bits _ (by omega)]
      exact isGf192Bit_ofBit _
  have hpack : rowHolds (eqRow (packLaneAff 18 qBits) (affInput 3)) pub priv := by
    have hqbVal : bitsEvalNat 18 qBits pub priv = qb :=
      (bitsEvalNat_of_natBit _ _ _ pub priv hwQ.bits).trans (Nat.mod_eq_of_lt hqb)
    rw [eqRow_iff, packLaneAff_eval 18 (by decide) qBits pub priv
      (fun j hj => by rw [hq j hj]; exact isGf192Bit_ofBit _), hqbVal, evalAff_input, hHeader]
  let b := fun j => natBit rb j == 1
  let z := !b 2 && !b 1
  have hz : priv[3148]?.getD gf192Zero = ofBit z := hwZ 0 (show 0 < 2 by decide)
  have hz' : priv[3149]?.getD gf192Zero = ofBit (z && !b 0) := hwZ 1 (show 1 < 2 by decide)
  have hnot (x : Bool) : gf192AddExec gf192One (ofBit x) = ofBit (!x) := by
    cases x <;> simp [ofBit]
  obtain ⟨h2, h1, h0, hPar⟩ := roundTieBits rb qb hrb he
  refine ⟨hbs, hpack, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [rowHolds, hr 3 (by decide), hr 2 (by decide), evalAff_zero]
    exact h2
  · simp only [rowHolds, hr 3 (by decide), hr 1 (by decide), evalAff_zero]
    exact h1
  · simp only [rowHolds, hr 3 (by decide), hr 0 (by decide), evalAff_zero]
    exact h0
  · rw [prodRow_iff, hz, evalAff_add, evalAff_add, evalAff_one, hr 2 (by decide),
      hr 1 (by decide), hnot, hnot, mul_ofBit]
  · rw [prodRow_iff, hz', evalAff_wire, hz, evalAff_add, evalAff_one, hr 0 (by decide),
      hnot, mul_ofBit]
  · simp only [rowHolds, hq 0 (by decide), evalAff_wire, hz', evalAff_zero]
    exact hPar
  have hShift : ∀ j < 22, evalAff (qShift j) pub priv = ofBit (natBit (8 * qb) j == 1) := by
    intro j _
    match j with
    | 0 | 1 | 2 =>
      simp only [qShift, evalAff_zero, ofBit]
      rw [ite_eq_right (by simp only [beq_iff_eq, natBit]; omega)]
    | i + 3 =>
      rw [show natBit (8 * qb) (i + 3) = natBit qb i from natBit_shift_mul 3 qb i]
      exact extend_eval_bits hqb hq i
  have hC (j : Nat) (_ : j < 22) :
      evalAff (constBitAff 524292 j) pub priv = ofBit (natBit 524292 j == 1) := by
    unfold constBitAff ofBit
    split <;> rfl
  obtain ⟨hl, hzl, hbl, hvl, _⟩ := nonOverflowRipple_complete 21 ps (constBitAff 524292)
    3150 pub priv p 524292 (by omega) (fun j _ => extend_eval_bits (by omega) hPos j)
    hC hwL.carries
  obtain ⟨hfirst, hzf, _, _, hf⟩ := nonOverflowRipple_complete 21 ns qShift 3172 pub priv n
    (8 * qb) (by omega) (fun j _ => extend_eval_bits (by omega) hNeg j) hShift hw1.carries
  obtain ⟨hsecond, hzs, hbr, hvr, _⟩ := nonOverflowRipple_complete 21 rhs1 rem22 3194 pub priv
    (n + 8 * qb) rb (by omega) hf (fun j _ => extend_eval_bits (by omega) hr j) hw2.carries
  refine ⟨hl, hzl, hfirst, hzf, hsecond, hzs, ?_⟩
  rw [eqRow_iff, packLaneAff_eval 22 (by decide) lhs pub priv hbl,
    packLaneAff_eval 22 (by decide) rhs pub priv hbr]
  exact congrArg (fun v => laneWord (UInt64.ofNat v)) (hvl.trans (hbal.trans hvr.symm))

private theorem WireAt.pack {priv : Array W} {off k n : Nat}
    (h : WireAt priv off (natBitsArray k n)) (pub : Array W) (hk : k ≤ 64) (hn : n < 2 ^ k) :
    evalAff (packLaneAff k (fun j => affWire (off + j))) pub priv =
      laneWord (UInt64.ofNat n) := by
  rw [packLaneAff_eval k hk _ pub priv (fun j hj => by
    rw [evalAff_wire, h.bits j hj]; exact isGf192Bit_ofBit _),
    bitsEvalNat_of_natBit k n off pub priv h.bits, Nat.mod_eq_of_lt hn]

private theorem WireAt.bools {priv : Array W} {off k n : Nat}
    (h : WireAt priv off (natBitsArray k n)) :
    ∀ j < k, IsGf192Bit (priv[off + j]?.getD gf192Zero) := by
  intro j hj
  rw [h.bits j hj]
  exact isGf192Bit_ofBit _

private theorem WireAt.self (priv : Array W) : WireAt priv 0 priv := by
  intro j _
  rw [Nat.zero_add]

private theorem WireAt.join {priv a b : Array W} {off : Nat}
    (ha : WireAt priv off a) (hb : WireAt priv (off + a.size) b) :
    WireAt priv off (a ++ b) := by
  intro j hj
  rw [Array.size_append] at hj
  by_cases h : j < a.size
  · rw [Array.getElem?_append_left h]
    exact ha j h
  · rw [Array.getElem?_append_right (by omega),
      show off + j = off + a.size + (j - a.size) by omega]
    exact hb _ (by omega)

/-- Every pair of packed OCP payloads gives an accepting clear evaluation.
The external four-bit scale applies to the unscaled dot, including at zero. -/
theorem w3Mxfp4Circuit_evalClear_all (x w : OcpMxBlock17) (scale : Nat) (hs : scale < 16) :
    let q := roundEven (dot32Unscaled x w * Int.ofNat scale) 8
    w3Mxfp4Circuit.evalClear gf192RingModel
      (w3PubInputs (packBlockHalf x false) (packBlockHalf x true) scale q)
      (w3BuildPrivWires x w scale) = true := by
  intro q
  let pub := w3PubInputs (packBlockHalf x false) (packBlockHalf x true) scale q
  generalize hw : w3BuildPrivWires x w scale = priv
  have h := WireAt.self priv
  conv at h => arg 3; rw [← hw]; unfold w3BuildPrivWires
  extract_lets xLo xHi wLo wHi laneTerms laneWires posSteps negSteps
    p n dot q' r qb rb rb0 rb1 rb2 z12 z012 ps ns at h
  have hsL : laneWires.size = 32 * 51 :=
    size_ofFn_foldl_append (m := 51) (w3LaneTerm x w) (fun _ => by
      simp [w3LaneTerm, ocpDecodeWitness, mulKx4Witness_size, mulKx4Wires])
  have hsP : posSteps.1.size = 31 * 16 := sumSteps_size _ 31
  have hsN : negSteps.1.size = 31 * 16 := sumSteps_size _ 31
  obtain ⟨h, hw2⟩ := h.split
  obtain ⟨h, hw1⟩ := h.split
  obtain ⟨h, hwL⟩ := h.split
  obtain ⟨h, hwZ⟩ := h.split
  obtain ⟨h, hwR⟩ := h.split
  obtain ⟨h, hwQ⟩ := h.split
  obtain ⟨h, hwN⟩ := h.split
  obtain ⟨h, hwP⟩ := h.split
  obtain ⟨h, hwS⟩ := h.split
  obtain ⟨h, hNeg⟩ := h.split
  obtain ⟨h, hPos⟩ := h.split
  obtain ⟨h, hLane⟩ := h.split
  obtain ⟨h, hWhi⟩ := h.split
  obtain ⟨hX, hWlo⟩ := h.split
  have hTwo : (#[ofBit z12, ofBit z012] : Array W).size = 2 := rfl
  simp only [Array.size_append, size_natBitsArray, size_rippleCarriesArray, mulKx4Witness_size,
    mulKx4Wires, hsL, hsP, hsN, hTwo] at hw2 hw1 hwL hwZ hwR hwQ hwN hwP hwS hNeg hPos hLane hWhi hWlo
  have hW : WireAt priv 128 (natBitsArray 64 wLo.toNat ++ natBitsArray 64 wHi.toNat) :=
    hWlo.join (by rw [size_natBitsArray]; exact hWhi)
  obtain ⟨hlanes, hpr, hnr, hp, hn, hpb, hnb, hdot⟩ :=
    w3Lanes_complete x w pub priv hX hW hLane hPos hNeg
  change p ≤ 4608 at hp
  change n ≤ 4608 at hn
  change dot = dot32Unscaled x w at hdot
  have hscaled : Int.ofNat ps - Int.ofNat ns = dot * Int.ofNat scale := by
    dsimp only [dot, ps, ns]
    rw [Int.sub_mul]
    rfl
  have hq : q' = q := by dsimp only [q', q]; rw [hdot]
  let sc := fun j => affWire (2880 + j)
  have hsc : ∀ j < 4, evalAff (sc j) pub priv = ofBit (natBit scale j == 1) :=
    fun j hj => (evalAff_wire _ _ _).trans (hwS.bits j hj)
  obtain ⟨hmulP, hps⟩ := mulKx4Rows_complete 16 (sumChainAff w3LanePosBitAff 1888 31)
    sc 2884 pub priv p scale (by decide) (Nat.lt_of_le_of_lt hp (by decide)) hs hpb hsc hwP
  obtain ⟨hmulN, hns⟩ := mulKx4Rows_complete 16 (sumChainAff w3LaneNegBitAff 2384 31)
    sc 3005 pub priv n scale (by decide) (Nat.lt_of_le_of_lt hn (by decide)) hs hnb hsc hwN
  have h15 : scale ≤ 15 := Nat.le_of_lt_succ hs
  have hrnd := w3Round_complete pub priv _ _ ps ns q' qb rb
    (Nat.mul_le_mul hp h15) (Nat.mul_le_mul hn h15) (by rw [hscaled]) rfl
    (by rw [hscaled]) (by dsimp only [qb]; rw [hq]; rfl) hps hns hwQ hwR hwZ hwL hw1 hw2
  obtain ⟨hx0, hx1⟩ := hX.split
  rw [size_natBitsArray, Nat.zero_add] at hx1
  have hb : ∀ g ∈ boolRangeRows 0 256, rowHolds g pub priv := by
    apply (boolRangeRows_iff _ _ _ _).mpr
    intro j hj
    by_cases h0 : j < 64
    · exact hx0.bools j h0
    by_cases h1 : j < 128
    · rw [show 0 + j = 64 + (j - 64) by omega]
      exact hx1.bools _ (by omega)
    by_cases h2 : j < 192
    · rw [show 0 + j = 128 + (j - 128) by omega]
      exact hWlo.bools _ (by omega)
    · rw [show 0 + j = 192 + (j - 192) by omega]
      exact hWhi.bools _ (by omega)
  have hxlo : rowHolds (eqRow (packLaneAff 64 (fun j => affWire j)) (affInput 0)) pub priv := by
    rw [eqRow_iff, evalAff_input]
    have hl := hx0.pack pub (by decide) xLo.toNat_lt
    simp only [Nat.zero_add, UInt64.ofNat_toNat] at hl
    exact hl
  have hxhi : rowHolds (eqRow (packLaneAff 64 (fun j => affWire (64+j))) (affInput 1)) pub priv := by
    rw [eqRow_iff, evalAff_input]
    have hh := hx1.pack pub (by decide) xHi.toNat_lt
    rw [UInt64.ofNat_toNat] at hh
    exact hh
  have hscale : rowHolds (eqRow (packLaneAff 4 sc) (affInput 2)) pub priv := by
    rw [eqRow_iff, evalAff_input]
    exact hwS.pack pub (by decide) hs
  rw [ProvableCircuit.evalClear_iff_rows]
  change ∀ g ∈ w3Mxfp4Circuit.rows, rowHolds g pub priv
  simp only [w3Mxfp4Circuit, List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil,
    false_implies, implies_true, and_true, and_assoc]
  exact ⟨hb, hxlo, hxhi, hlanes, hpr, hnr, (boolRangeRows_iff _ _ _ _).mpr hwS.bools,
    hscale, hmulP, hmulN, hrnd⟩

/-- Witness-extraction round-trip for `w3BuildPrivWires`: applying the soundness block extractor
`extractMxfpBlock` at wire offsets `0` and `128` to the honest witness `w3BuildPrivWires x w scale`
recovers the exact 16-byte payloads of `x` and `w` (including `+0` vs `-0` E2M1 nibble codes). -/
theorem extractMxfpBlock_w3BuildPrivWires (x w : OcpMxBlock17) (scale : Nat) (pub : Array W) :
    extractMxfpBlock 0 pub (w3BuildPrivWires x w scale) = { x with scale := 128 } ∧
    extractMxfpBlock 128 pub (w3BuildPrivWires x w scale) = { w with scale := 128 } := by
  generalize hw : w3BuildPrivWires x w scale = priv
  have h := WireAt.self priv
  conv at h => arg 3; rw [← hw]; unfold w3BuildPrivWires
  extract_lets xLo xHi wLo wHi laneTerms laneWires posSteps negSteps
    p n dot q' r qb rb rb0 rb1 rb2 z12 z012 ps ns at h
  obtain ⟨h, _⟩ := h.split; obtain ⟨h, _⟩ := h.split; obtain ⟨h, _⟩ := h.split
  obtain ⟨h, _⟩ := h.split; obtain ⟨h, _⟩ := h.split; obtain ⟨h, _⟩ := h.split
  obtain ⟨h, _⟩ := h.split; obtain ⟨h, _⟩ := h.split; obtain ⟨h, _⟩ := h.split
  obtain ⟨h, _⟩ := h.split; obtain ⟨h, _⟩ := h.split; obtain ⟨h, _⟩ := h.split
  obtain ⟨h, hWhi⟩ := h.split
  obtain ⟨hX, hWlo⟩ := h.split
  simp only [Array.size_append, size_natBitsArray] at hWhi hWlo
  obtain ⟨hx0, hx1⟩ := hX.split
  rw [size_natBitsArray, Nat.zero_add] at hx1
  have hXUnpack := extractMxfpBlock_eq_unpack 0 pub priv xLo xHi
    ((bitsEvalNat_of_natBit 64 xLo.toNat 0 pub priv hx0.bits).trans (Nat.mod_eq_of_lt xLo.toNat_lt))
    ((bitsEvalNat_of_natBit 64 xHi.toNat 64 pub priv (by simpa using hx1.bits)).trans
      (Nat.mod_eq_of_lt xHi.toNat_lt))
  have hWUnpack := extractMxfpBlock_eq_unpack 128 pub priv wLo wHi
    ((bitsEvalNat_of_natBit 64 wLo.toNat 128 pub priv hWlo.bits).trans (Nat.mod_eq_of_lt wLo.toNat_lt))
    ((bitsEvalNat_of_natBit 64 wHi.toNat (128 + 64) pub priv (by simpa using hWhi.bits)).trans
      (Nat.mod_eq_of_lt wHi.toNat_lt))
  dsimp only [xLo, xHi, wLo, wHi] at hXUnpack hWUnpack
  rw [unpackHalfBlock_packBlockHalf] at hXUnpack hWUnpack
  exact ⟨hXUnpack, hWUnpack⟩

end Aurora.Exec.PrivateWorkloads

end
