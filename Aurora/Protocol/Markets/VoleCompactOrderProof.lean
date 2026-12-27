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
# Funded orders on a 128-tick ladder

The statement exposes the collateral per lot and escrow amount. It keeps
the side, limit, lots and demand curve in the witness. The caller supplies
the funding terms to both prover and verifier. Binding these terms to an
escrow note and checking a venue's price ladder are separate relations.

For a public budget E and collateral C let Q be the number of affordable
lots capped at 2^30. Check L ≤ Q and Q*C + R = E by binary addition.
The exact slack of the order is (Q-L)*C + R. This factors the integer
product without treating carryless field multiplication as integer
multiplication. Both adders constrain their last carry to zero.
-/

set_option autoImplicit false
@[expose] public section
namespace Aurora.Protocol.Markets.VoleCompactOrderProof

open Aurora.Exec.FieldsSoA Aurora.Exec.PrivateWorkloads Aurora.Exec.InCircuitJoinSplit
open Aurora.Exec.Circuit384 (gf192InvExec gf192MulExec_inv_right)
open Aurora.Proof.ProvableCircuit Aurora.Proof.VoleInTheHead

structure CompactOrderWitness where
  isSell : Bool
  limitTick : Nat
  lots : Nat
  collateralPerLot : Nat
  escrowAmount : Nat
  deriving Repr

def requiredEscrow (o : CompactOrderWitness) := o.lots * o.collateralPerLot

def Valid (o : CompactOrderWitness) : Prop :=
  o.limitTick < 128 ∧ 1 ≤ o.lots ∧ o.lots ≤ 2^30 ∧
  o.collateralPerLot < 2^32 ∧ o.escrowAmount < 2^62 ∧ requiredEscrow o ≤ o.escrowAmount

def active (sell : Bool) (limit t : Nat) : Bool :=
  if sell then decide (limit ≤ t) else decide (t ≤ limit)

def stepVector (o : CompactOrderWitness) (t : Fin 128) : Nat :=
  if active o.isSell o.limitTick t.val then o.lots else 0

structure Funding where
  collateral : Fin (2^32)
  escrow : Fin (2^62)

def funding (o : CompactOrderWitness) (h : Valid o) : Funding :=
  ⟨⟨o.collateralPerLot,h.2.2.2.1⟩,⟨o.escrowAmount,h.2.2.2.2.1⟩⟩

def Funding.cap (f : Funding) : Nat :=
  if f.collateral.val = 0 then 2^30 else min (2^30) (f.escrow.val / f.collateral.val)

def Funding.reserve (f : Funding) := f.cap * f.collateral.val

theorem Funding.cap_iff (f : Funding) (l : Nat) :
    l ≤ f.cap ↔ l ≤ 2^30 ∧ l * f.collateral.val ≤ f.escrow.val := by
  unfold cap
  split
  · rename_i hz
    simp [hz]
  · rename_i hn
    rw [Nat.le_min, Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hn)]

theorem Funding.bounds (f : Funding) : f.cap ≤ 2^30 ∧ f.reserve ≤ f.escrow.val :=
  (f.cap_iff f.cap).mp (Nat.le_refl _)

def word (n : Nat) : W := Aurora.Exec.laneWord (UInt64.ofNat n)

def Funding.inputs (f : Funding) : Array W := #[word f.collateral.val, word f.escrow.val]

-- Private wire layout. The 62 escrow bits are the sum outputs of the second adder.
def side := 0
def lot := 1
def packed := 32
def inverse := 33
def tick := 34
def flag := 35
def demand := 163
def lotCarry := 291
def spare := 322
def moneyCarry := 384
def collateral := 446
def escrow := 447
def width := 448

def bank (off j : Nat) := affWire (off + j)
def lotBits := bank lot
def spareBits := bank spare
def Funding.bias (f : Funding) := 2^31 - 1 - f.cap
def Funding.escrowBits (f : Funding) := rippleSumAff spareBits (constBitAff f.reserve) moneyCarry

def fundingRows (f : Funding) : Rows :=
  boolRangeRows lot 31 ++ boolRangeRows spare 62 ++
  rippleRows 31 lotBits (constBitAff f.bias) lotCarry ++
  rippleRows 62 spareBits (constBitAff f.reserve) moneyCarry ++
  [zeroRow (affWire (lotCarry + 30)), zeroRow (affWire (moneyCarry + 61)),
   eqRow (packLaneAff 31 lotBits) (affWire packed),
   ⟨affWire packed, affWire inverse, affOne⟩,
   eqRow (affConst (word f.collateral.val)) (affInput 0),
   eqRow (affWire collateral) (affInput 0),
   eqRow (affWire escrow) (affInput 1),
   eqRow (packLaneAff 62 f.escrowBits) (affInput 1)]

/-- Xor with the side bit turns either direction into a decreasing prefix.
For buys its length is limit+1, for sells it is limit. -/
def norm (t : Nat) := affAdd (bank flag t) (affWire side)

def adjacent (t : Nat) : GateRow W :=
  ⟨norm (t+1), affAdd affOne (norm t), affZero⟩

/-- Sum consecutive differences of the labels over the prefix.
This is a linear transition selector, including both endpoint cuts. -/
def transition (label : Nat → W) (n : Nat) : Aff :=
  (List.range n).foldl (fun acc i =>
    affAdd (affScale (gf192AddExec (label (i+1)) (label i)) (norm i)) acc) (affConst (label 0))

private theorem transition_succ (label : Nat → W) (n : Nat) :
    transition label (n+1) = affAdd (affScale (gf192AddExec (label (n+1)) (label n)) (norm n))
      (transition label n) := by
  rw [transition, List.range_succ, List.foldl_append]; rfl

def buyLabel (n : Nat) := word (n - 1)

def tickRow : GateRow W :=
  let buy := transition buyLabel 128
  let sell := transition word 128
  ⟨affWire side, affAdd sell buy, affAdd (affWire tick) buy⟩

def stepRows : Rows :=
  [boolRow side,
   ⟨affAdd affOne (affWire side), affAdd affOne (bank flag 0), affZero⟩,
   ⟨affWire side, affAdd affOne (bank flag 127), affZero⟩, tickRow] ++
  boolRangeRows flag 128 ++ (List.range 127).map adjacent ++
  (List.range 128).map fun t => prodRow (bank flag t) (affWire packed) (demand+t)

def compactOrderCircuit (f : Funding) : ProvableCircuit W :=
  ⟨fundingRows f ++ stepRows, 2⟩

def wires (o : CompactOrderWitness) (f : Funding) : Array W :=
  #[ofBit o.isSell] ++ natBitsArray 31 o.lots ++
  #[word o.lots, gf192InvExec (word o.lots), word o.limitTick] ++
  (Array.ofFn fun t : Fin 128 => ofBit (active o.isSell o.limitTick t.val)) ++
  (Array.ofFn fun t : Fin 128 => word (stepVector o t)) ++
  rippleCarriesArray 31 o.lots f.bias ++
  natBitsArray 62 (f.escrow.val - f.reserve) ++
  rippleCarriesArray 62 (f.escrow.val - f.reserve) f.reserve ++
  #[word o.collateralPerLot, word o.escrowAmount]

theorem wires_size (o : CompactOrderWitness) (f : Funding) : (wires o f).size = width := by
  simp [wires, natBitsArray, rippleCarriesArray, width]

theorem row_count (f : Funding) : (compactOrderCircuit f).rows.length = 581 := by
  simp [compactOrderCircuit, fundingRows, stepRows, boolRangeRows, rippleRows]

def policy : Aurora.Proof.FoldCore.DispatchPolicy :=
  { Example.policy with statementLog2Size := 10 }

def read (w : Array W) (i : Nat) := w[i]?.getD gf192Zero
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

private theorem norm_eval (p w : Array W) (s : Bool) (b : Nat → Bool)
    (hs : read w side = ofBit s) (hb : ∀ i < 128, read w (flag+i) = ofBit (b i))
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
    · rw [Nat.min_eq_right (by omega : n ≤ k), Nat.min_eq_right (by omega : n+1 ≤ k),
        decide_eq_true lt]
      exact (congrArg (fun x => gf192AddExec x _) (mul1 _)).trans (cancel _ _)
    · rw [Nat.min_eq_left (by omega : k ≤ n), Nat.min_eq_left (by omega : k ≤ n+1),
        decide_eq_false lt]
      exact (congrArg (fun x => gf192AddExec x _) (mul0 _)).trans (zeroAdd _)

private theorem tick_iff (p w : Array W) (s : Bool) (k : Nat) (hk : k ≤ 128)
    (hs : read w side = ofBit s)
    (h : ∀ i < 128, evalAff (norm i) p w = ofBit (decide (i < k))) :
    rowHolds tickRow p w ↔ read w tick = word (if s then k else k-1) := by
  simp only [tickRow, rowHolds, evalAff_add, evalAff_wire, ← read_eq, hs,
    transition_eval p w 128 k _ h, Nat.min_eq_left hk]
  cases s <;> simp only [ofBit, Bool.false_eq_true, ↓reduceIte, oneMul, zeroMul, buyLabel]
  · constructor
    · intro e
      rw [← cancel (read w tick) (word (k-1)), ← e, zeroAdd]
    · intro e
      rw [e, addSelf]
  · constructor
    · intro e
      exact (cancel _ _).symm.trans ((congrArg (fun x => gf192AddExec x _) e.symm).trans (cancel _ _))
    · intro e
      rw [e]

private theorem distinct : gf192One ≠ gf192Zero :=
  fun h => (show (1 : UInt64) ≠ 0 by decide) (congrArg GF192Word.w0 h)

private theorem bit_read (x : W) (hx : IsGf192Bit x) : x = ofBit (decide (x = gf192One)) := by
  rcases hx with rfl | rfl <;> simp [ofBit, distinct.symm]

private theorem forbidden (x y : Bool) :
    gf192MulExec (ofBit x) (gf192AddExec gf192One (ofBit y)) = gf192Zero ↔
      (x = true → y = true) := by
  cases x <;> cases y <;> simp [ofBit, distinct]

private theorem cut_exists (b : Nat → Bool) (n : Nat)
    (h : ∀ i, i+1 < n → b (i+1) = true → b i = true) :
    ∃ k ≤ n, ∀ i < n, b i = decide (i < k) := by
  induction n with
  | zero => exact ⟨0, by decide, fun i hi => by omega⟩
  | succ n ih =>
    obtain ⟨k,hk,pre⟩ := ih fun i hi => h i (by omega)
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
        have last := h (n-1) (by omega) (by rw [show n-1+1 = n by omega, e])
        rw [pre _ (by omega), decide_eq_true_eq] at last
        omega
      refine ⟨n+1, Nat.le_refl _, fun i hi => ?_⟩
      rw [decide_eq_true hi]
      by_cases lt : i < n
      · rw [pre i lt, decide_eq_true (by omega)]
      · rwa [show i = n by omega]

private theorem adjacent_iff (p w : Array W) (i : Nat) (x y : Bool)
    (hx : evalAff (norm (i+1)) p w = ofBit x) (hy : evalAff (norm i) p w = ofBit y) :
    rowHolds (adjacent i) p w ↔ (x = true → y = true) := by
  simp only [rowHolds, adjacent, evalAff_add, evalAff_one, evalAff_zero, hx, hy, forbidden]

private theorem step_iff (p w : Array W) :
    Holds p w stepRows ↔
    IsGf192Bit (read w side) ∧
    gf192MulExec (gf192AddExec gf192One (read w side))
      (gf192AddExec gf192One (read w (flag+0))) = gf192Zero ∧
    gf192MulExec (read w side) (gf192AddExec gf192One (read w (flag+127))) = gf192Zero ∧
    rowHolds tickRow p w ∧
    (∀ i < 128, IsGf192Bit (read w (flag+i))) ∧
    (∀ i < 127, rowHolds (adjacent i) p w) ∧
    (∀ i < 128, read w (demand+i) = gf192MulExec (read w (flag+i)) (read w packed)) := by
  simp only [stepRows, List.forall_mem_append, Holds, List.forall_mem_cons, List.not_mem_nil, false_implies,
    implies_true, and_true, boolRangeRows_iff, boolRow_iff, List.forall_mem_map, List.mem_range,
    prodRow_iff, bank, evalAff_wire, read, and_assoc]
  simp only [rowHolds, evalAff_add, evalAff_wire, evalAff_one, evalAff_zero]

def Curve (w : Array W) (s : Bool) (t l : Nat) : Prop :=
  read w side = ofBit s ∧ read w tick = word t ∧
  (∀ i < 128, read w (flag+i) = ofBit (active s t i)) ∧
  ∀ i < 128, read w (demand+i) = word (if active s t i then l else 0)

private theorem signal (s : Bool) (t i : Nat) :
    (active s t i ^^ s) = decide (i < if s then t else t+1) := by
  cases s <;> by_cases e : t ≤ i <;> by_cases h : i < t <;> simp [active, e, h, Nat.lt_succ_iff] <;> omega

private theorem scale_bit (b : Bool) (l : Nat) :
    gf192MulExec (ofBit b) (word l) = word (if b then l else 0) := by
  cases b
  · exact zeroMul _
  · exact oneMul _

private theorem step_complete (p w : Array W) (s : Bool) (t l : Nat)
    (ht : t < 128) (hp : read w packed = word l) (curve : Curve w s t l) : Holds p w stepRows := by
  obtain ⟨hs,hw,hb,hv⟩ := curve
  let k := if s then t else t+1
  have hk : k ≤ 128 := by unfold k; split <;> omega
  have hn (i : Nat) (hi : i < 128) : evalAff (norm i) p w = ofBit (decide (i < k)) := by
    rw [norm_eval p w s (active s t) hs hb i hi, signal]
  apply (step_iff p w).mpr
  refine ⟨hs.symm ▸ isGf192Bit_ofBit s, ?_, ?_, (tick_iff p w s k hk hs hn).mpr ?_,
    fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
  · rw [hs, hb _ (by decide)]
    cases s <;> simp [active, ofBit]
  · rw [hs, hb _ (by decide)]
    cases s <;> simp [active, ofBit, show t ≤ 127 by omega]
  · rw [hw]; cases s <;> simp [k]
  · rw [hb i hi]; exact isGf192Bit_ofBit _
  · apply (adjacent_iff p w i _ _ (hn _ (by omega)) (hn i (by omega))).mpr
    simp only [decide_eq_true_eq]; omega
  · rw [hv i hi, hb i hi, hp, scale_bit]

private theorem step_sound (p w : Array W) (l : Nat) (hp : read w packed = word l)
    (h : Holds p w stepRows) : ∃ s t, t < 128 ∧ Curve w s t l := by
  obtain ⟨hside,left,right,ht,hbits,adj,prod⟩ := (step_iff p w).mp h
  let s := decide (read w side = gf192One)
  let b := fun i => decide (read w (flag+i) = gf192One)
  have hs : read w side = ofBit s := bit_read _ hside
  have hb (i : Nat) (hi : i < 128) : read w (flag+i) = ofBit (b i) := bit_read _ (hbits i hi)
  have hn := norm_eval p w s b hs hb
  obtain ⟨k,hk,cut⟩ := cut_exists (fun i => b i ^^ s) 128 fun i hi =>
    (adjacent_iff p w i _ _ (hn _ hi) (hn i (by omega))).mp (adj i (by omega))
  have prefixEq (i : Nat) (hi : i < 128) : evalAff (norm i) p w = ofBit (decide (i < k)) :=
    (hn i hi).trans (congrArg ofBit (cut i hi))
  rw [hs, hb _ (by decide)] at left right
  let t := if s then k else k-1
  have endpoints : t < 128 ∧ (if s then t else t+1) = k := by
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
  have bits (i : Nat) (hi : i < 128) : read w (flag+i) = ofBit (active s t i) := by
    have eq : (b i ^^ s) = (active s t i ^^ s) := by rw [cut i hi, signal, endpoints.2]
    rw [hb i hi]
    exact congrArg ofBit (by simpa using eq)
  refine ⟨s,t,endpoints.1,hs,(tick_iff p w s k hk hs prefixEq).mp ht,bits,fun i hi => ?_⟩
  rw [prod i hi, bits i hi, hp, scale_bit]

private theorem word_ne {n : Nat} (lo : 1 ≤ n) (hi : n < 2^64) : word n ≠ gf192Zero := by
  intro e
  have h : (UInt64.ofNat n).toNat = 0 := congrArg (fun x => x.w0.toNat) e
  rw [UInt64.toNat_ofNat_of_lt' hi] at h
  omega

private theorem packed_val (w p : Array W) (n off : Nat) (hn : n ≤ 64)
    (hb : ∀ i < n, IsGf192Bit (read w (off+i))) :
    evalAff (packLaneAff n (bank off)) p w = word (bitsEvalNat n (bank off) p w) :=
  packLaneAff_eval n hn _ _ _ fun i hi => by rw [bank, evalAff_wire]; exact hb i hi

private theorem funding_iff (f : Funding) (w : Array W) :
    Holds f.inputs w (fundingRows f) ↔
    (∀ j < 31, IsGf192Bit (read w (lot+j))) ∧
    (∀ j < 62, IsGf192Bit (read w (spare+j))) ∧
    Holds f.inputs w (rippleRows 31 lotBits (constBitAff f.bias) lotCarry) ∧
    Holds f.inputs w (rippleRows 62 spareBits (constBitAff f.reserve) moneyCarry) ∧
    read w (lotCarry+30) = gf192Zero ∧ read w (moneyCarry+61) = gf192Zero ∧
    evalAff (packLaneAff 31 lotBits) f.inputs w = read w packed ∧
    gf192MulExec (read w packed) (read w inverse) = gf192One ∧
    read w collateral = word f.collateral.val ∧ read w escrow = word f.escrow.val ∧
    evalAff (packLaneAff 62 f.escrowBits) f.inputs w = word f.escrow.val := by
  simp only [fundingRows, Holds, List.forall_mem_append, List.forall_mem_cons,
    List.not_mem_nil, false_implies, implies_true, and_true, boolRangeRows_iff,
    zeroRow_iff, eqRow_iff, evalAff_wire, evalAff_input, evalAff_const, read, and_assoc]
  simp only [rowHolds, evalAff_wire, evalAff_one]
  simp [Funding.inputs]

def quantity (f : Funding) (w : Array W) := bitsEvalNat 31 lotBits f.inputs w
def remainder (f : Funding) (w : Array W) := bitsEvalNat 62 spareBits f.inputs w
def slack (f : Funding) (w : Array W) :=
  (f.cap - quantity f w) * f.collateral.val + remainder f w

private theorem adder_sound (p w : Array W) (off c last y : Nat) (hy : y < 2^(last+1))
    (hb : ∀ i < last+1, IsGf192Bit (read w (off+i)))
    (h : Holds p w (rippleRows (last+1) (bank off) (constBitAff y) c))
    (z : read w (c+last) = gf192Zero) :
    let out := rippleSumAff (bank off) (constBitAff y) c
    (∀ i < last+1, IsGf192Bit (evalAff (out i) p w)) ∧
    bitsEvalNat (last+1) (bank off) p w + y = bitsEvalNat (last+1) out p w := by
  obtain ⟨by',vy⟩ := bitsEvalNat_constBitAff (last+1) y hy p w
  obtain ⟨_,bo,eq⟩ := rippleRows_sound _ _ _ _ p w h
    (fun i hi => by rw [bank, evalAff_wire]; exact hb i hi) by'
  rw [vy, rippleCarryAff, evalAff_wire, ← read_eq, z,
    show gf192BitNat gf192Zero = 0 by simp [gf192BitNat, distinct.symm],
    Nat.mul_zero, Nat.add_zero] at eq
  exact ⟨bo,eq⟩

private theorem funding_sound (f : Funding) (w : Array W) (h : Holds f.inputs w (fundingRows f)) :
    1 ≤ quantity f w ∧ quantity f w ≤ f.cap ∧ read w packed = word (quantity f w) ∧
    read w collateral = word f.collateral.val ∧ read w escrow = word f.escrow.val ∧
    quantity f w * f.collateral.val + slack f w = f.escrow.val ∧
    (∀ j < 62, evalAff (f.escrowBits j) f.inputs w = ofBit (natBit f.escrow.val j == 1)) := by
  obtain ⟨bl,br,hl,hr,zl,zr,pack,inv,hc,he,esc⟩ := (funding_iff f w).mp h
  have pv : read w packed = word (quantity f w) :=
    pack.symm.trans (packed_val w f.inputs 31 lot (by decide) bl)
  have pos : 1 ≤ quantity f w := by
    apply Nat.le_of_not_lt
    intro bad
    rw [pv, show quantity f w = 0 by omega] at inv
    exact distinct (inv.symm.trans (zeroMul _))
  have bound := f.bounds
  have el := f.escrow.isLt
  have cap : quantity f w ≤ f.cap := by
    have a := (adder_sound f.inputs w lot lotCarry 30 f.bias
      (by unfold Funding.bias; omega) bl hl zl).2
    have lt := bitsEvalNat_lt 31 (rippleSumAff lotBits (constBitAff f.bias) lotCarry) f.inputs w
    change quantity f w + f.bias = bitsEvalNat 31 (rippleSumAff lotBits _ _) _ _ at a
    unfold Funding.bias at *
    omega
  obtain ⟨bs,eq⟩ := adder_sound f.inputs w spare moneyCarry 61 f.reserve
    (by omega) br hr zr
  have amt : bitsEvalNat 62 f.escrowBits f.inputs w = f.escrow.val := by
    have ht : (UInt64.ofNat f.escrow.val).toNat = f.escrow.val :=
      UInt64.toNat_ofNat_of_lt' (by change f.escrow.val < 2^64; omega)
    exact ((packLaneAff_eq_laneWord_iff 62 (by decide) _ _ _ _ bs
      (by rw [ht]; exact el)).mp esc).trans ht
  change remainder f w + f.reserve = bitsEvalNat 62 f.escrowBits f.inputs w at eq
  refine ⟨pos,cap,pv,hc,he,?_,bit_eq_ofBit_of_bitsEvalNat 62 _ _ _ _ bs amt⟩
  rw [slack, ← Nat.add_assoc, ← Nat.add_mul, Nat.add_sub_of_le cap, Nat.add_comm]
  exact eq.trans amt

private theorem segBits {w : Array W} {off n x : Nat} (h : Segment w off (natBitsArray n x)) :
    ∀ i < n, read w (off+i) = ofBit (natBit x i == 1) := by
  intro i hi
  rw [read_eq, h i (by simp [natBitsArray,hi])]
  simp [natBitsArray, hi]

private theorem adder_complete {w : Array W} (p : Array W) {off c last x y : Nat}
    (h : Segment w off (natBitsArray (last+1) x))
    (hc : Segment w c (rippleCarriesArray (last+1) x y)) (lt : x+y < 2^(last+1)) :
    let out := rippleSumAff (bank off) (constBitAff y) c
    Holds p w (rippleRows (last+1) (bank off) (constBitAff y) c) ∧
    read w (c+last) = gf192Zero ∧
    (∀ i < last+1, IsGf192Bit (evalAff (out i) p w)) ∧
    bitsEvalNat (last+1) out p w = x+y := by
  have hx (i : Nat) (hi : i < last+1) :
      evalAff (bank off i) p w = ofBit (natBit x i == 1) := by
    rw [bank, evalAff_wire]; exact segBits h i hi
  have hy (i : Nat) (_hi : i < last+1) :
      evalAff (constBitAff y i) p w = ofBit (natBit y i == 1) := by
    unfold constBitAff ofBit
    split <;> rfl
  obtain ⟨rows,z,b,v,_⟩ := nonOverflowRipple_complete last _ _ c p w x y lt hx hy
    (fun i hi => by
      rw [hc i (by simp [rippleCarriesArray,hi])]
      simp [rippleCarriesArray, hi])
  rw [zeroRow_iff, evalAff_wire] at z
  exact ⟨rows,z,b,v⟩

private theorem funding_complete (f : Funding) (w : Array W) (l : Nat)
    (pos : 1 ≤ l) (cap : l ≤ f.cap)
    (hl : Segment w lot (natBitsArray 31 l))
    (hp : read w packed = word l) (hi : read w inverse = gf192InvExec (word l))
    (hc : read w collateral = word f.collateral.val) (he : read w escrow = word f.escrow.val)
    (cl : Segment w lotCarry (rippleCarriesArray 31 l f.bias))
    (hr : Segment w spare (natBitsArray 62 (f.escrow.val - f.reserve)))
    (cr : Segment w moneyCarry (rippleCarriesArray 62 (f.escrow.val - f.reserve) f.reserve)) :
    Holds f.inputs w (fundingRows f) := by
  have bound := f.bounds
  have lt := f.escrow.isLt
  have bl (i : Nat) (bi : i < 31) : IsGf192Bit (read w (lot+i)) := by
    rw [segBits hl i bi]; exact isGf192Bit_ofBit _
  have br (i : Nat) (bi : i < 62) : IsGf192Bit (read w (spare+i)) := by
    rw [segBits hr i bi]; exact isGf192Bit_ofBit _
  obtain ⟨rl,zl,_⟩ := adder_complete f.inputs (last := 30) hl cl (by unfold Funding.bias; omega)
  obtain ⟨rr,zr,b,v⟩ := adder_complete f.inputs (last := 61) hr cr (by omega)
  apply (funding_iff f w).mpr
  refine ⟨bl,br,rl,rr,zl,zr,?_,?_,hc,he,?_⟩
  · have e : bitsEvalNat 31 (bank lot) f.inputs w = l :=
      (bitsEvalNat_of_natBit 31 l lot f.inputs w (segBits hl)).trans (Nat.mod_eq_of_lt (by omega))
    rw [lotBits, packed_val w f.inputs 31 lot (by decide) bl, hp, e]
  · rw [hp,hi]; exact gf192MulExec_inv_right _ (word_ne pos (by omega))
  · exact (packLaneAff_eval _ (by decide) _ _ _ b).trans
      (congrArg word (v.trans (Nat.sub_add_cancel bound.2)))

set_option maxRecDepth 4096 in
theorem clear_complete (o : CompactOrderWitness) (h : Valid o) :
    let f := funding o h
    (compactOrderCircuit f).evalClear gf192RingModel f.inputs (wires o f) = true := by
  intro f
  let w := wires o f
  have seg := Segment.refl (wires o f)
  simp only [wires, segment_append, Array.size_append, natBitsArray, rippleCarriesArray,
    Array.size_ofFn, List.size_toArray, List.length_cons, List.length_nil] at seg
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨s,l⟩,a⟩,b⟩,d⟩,cl⟩,r⟩,cr⟩,money⟩ := seg
  have hp : read w packed = word o.lots := (a 0 (by change _ < 3; decide)).trans rfl
  have hi : read w inverse = gf192InvExec (word o.lots) := (a 1 (by change _ < 3; decide)).trans rfl
  have ht : read w tick = word o.limitTick := (a 2 (by change _ < 3; decide)).trans rfl
  apply (ProvableCircuit.evalClear_iff_rows _ _ _ _).mpr
  apply (holds_append f.inputs w (fundingRows f) stepRows).mpr
  have cap : o.lots ≤ f.cap := (f.cap_iff _).mpr ⟨h.2.2.1,h.2.2.2.2.2⟩
  refine ⟨funding_complete f w o.lots h.2.1 cap l hp hi
    ((money 0 (by change _ < 2; decide)).trans rfl)
    ((money 1 (by change _ < 2; decide)).trans rfl) cl r cr,
    step_complete _ _ o.isSell o.limitTick o.lots h.1 hp ⟨(s 0 (by change _ < 1; decide)).trans rfl,
      ht,fun i ih => ?_,fun i ih => ?_⟩⟩
  · exact (b i (by rw [Array.size_ofFn]; exact ih)).trans (by simp [ih])
  · exact (d i (by rw [Array.size_ofFn]; exact ih)).trans (by simp [ih,stepVector])

theorem compactOrderCircuit_complete (o : CompactOrderWitness) (h : Valid o)
    (roots : List (Fin Keccak.seedCard)) (count : roots.length = 26) :
    let f := funding o h
    let c := compactOrderCircuit f
    let w := wires o f
    c.evalClear gf192RingModel f.inputs w = true ∧
    ∃ π, routedProve policy 6 26 c f.inputs w roots = some π ∧
      routedVerify policy 6 26 c f.inputs π = true := by
  intro f c w
  have sat := clear_complete o h
  have route := route_small_hid policy rfl rfl (by decide)
  have adm : admissible policy 6 26 c = true := by
    simp only [admissible, c, row_count, Bool.and_eq_true, decide_eq_true_eq, route.2.2.2]
    exact ⟨⟨⟨⟨⟨route.1,rfl⟩,by decide⟩,by decide⟩,by decide⟩,by decide⟩
  have size : w.size < 10^4 := by rw [show w = wires o f from rfl, wires_size]; decide
  have made : ∃ π, routedProve policy 6 26 c f.inputs w roots = some π := by
    rw [routedProve, ite_eq_left ⟨adm,size,count⟩]
    exact ⟨_,rfl⟩
  obtain ⟨π,hπ⟩ := made
  exact ⟨sat,π,hπ,routedVerify_routedProve _ _ _ _ _ _ _ _ hπ sat⟩

/-- All private values below are reads from the supplied array with exactly
the circuit's zero-extension semantics, including for short arrays. -/
def Extracted (f : Funding) (w : Array W) : Prop :=
  ∃ o : CompactOrderWitness, Valid o ∧ o.collateralPerLot = f.collateral.val ∧
    o.escrowAmount = f.escrow.val ∧ requiredEscrow o + slack f w = o.escrowAmount ∧
    read w collateral = word o.collateralPerLot ∧ read w escrow = word o.escrowAmount ∧
    quantity f w = o.lots ∧ read w packed = word o.lots ∧
    Curve w o.isSell o.limitTick o.lots ∧
    (∀ j < 62, evalAff (f.escrowBits j) f.inputs w = ofBit (natBit o.escrowAmount j == 1)) ∧
    ∀ t : Fin 128, read w (demand+t.val) = word (stepVector o t)

theorem compactOrderCircuit_sound (f : Funding) (w : Array W)
    (ok : (compactOrderCircuit f).evalClear gf192RingModel f.inputs w = true) :
    Extracted f w := by
  obtain ⟨fh,sh⟩ := (holds_append f.inputs w (fundingRows f) stepRows).mp
    ((ProvableCircuit.evalClear_iff_rows _ _ _ _).mp ok)
  obtain ⟨pos,cap,hp,hc,he,eq,bits⟩ := funding_sound f w fh
  obtain ⟨s,t,ht,curve⟩ := step_sound _ _ _ hp sh
  obtain ⟨mx,funded⟩ := (f.cap_iff _).mp cap
  exact ⟨⟨s,t,quantity f w,f.collateral.val,f.escrow.val⟩,
    ⟨ht,pos,mx,f.collateral.isLt,f.escrow.isLt,funded⟩,rfl,rfl,eq,hc,he,rfl,hp,curve,bits,
    fun i => curve.2.2.2 i.val i.isLt⟩

/-- At the configured tier every tree either yields a funded curve, exhibits
an opening collision, or lands on one of the bounded exceptional roots.
The counts are for distinct challenges and distinct leaves respectively. -/
theorem compactOrder_routed_sound (f : Funding) (π : KeccakProof)
    (ok : routedVerify policy 6 26 (compactOrderCircuit f) f.inputs π = true) :
    let C := gf192RingModel
    let P := Keccak.params 6 26
    let c := compactOrderCircuit f
    let fs := Keccak.challenger 6 26
    let χ := fs.batch c f.inputs (π.map (·.commit))
    π.length = 26 ∧ 128 ≤ 26 * (6-1) ∧
    ∀ (k : Nat) (hk : k < π.length) (leaf : List Bool → Fin Keccak.seedCard),
      P.hashAll (committedComs P leaf) = π[k].commit.root →
      let s := sharesOf P leaf
      let d := π[k].commit.delta
      let w := opened C 6 s d
      let i := toIndex 6 (fs.pick c f.inputs (π.map (·.commit)) (π.map (·.response)) k)
      let bad := fun x => batchDefect C f.inputs c x w = C.zero
      let root := fun j => horner C (tagWord j)
        (residual C f.inputs c tagWord 6 s d χ π[k].response) = C.zero
      OpeningCollision P leaf π[k].opening ∨ Extracted f w ∨
        (bad χ ∧ ∀ xs : List W, xs.Nodup → (∀ x ∈ xs, bad x) → xs.length < 581) ∨
        (¬bad χ ∧ root i ∧ ∀ js : List (List Bool), js.Nodup →
          (∀ j ∈ js, j.length = 6) → (∀ j ∈ js, root j) → js.length ≤ 2) := by
  intro C P c fs χ
  obtain ⟨_,_,tier,_,verifyOk⟩ := routedVerify_sound _ _ _ _ _ _ ok
  obtain ⟨shape,trees⟩ := verify_sound C P fs gf192_char2 c f.inputs π verifyOk
  refine ⟨shape.2.2,tier,?_⟩
  intro k hk leaf h s d w i bad root
  by_cases sat : c.evalClear C f.inputs w = true
  · exact .inr (.inl (compactOrderCircuit_sound f w sat))
  have fail := Bool.eq_false_iff.mpr sat
  obtain ⟨batches,leaves⟩ := gf192_bad_counts c f.inputs 6 (by decide) s d fail
  rcases trees k hk leaf h with collision | clear | batch | residualRoot
  · exact .inl collision
  · exact (sat clear).elim
  · refine .inr (.inr (.inl ⟨batch.2,fun xs nd all => ?_⟩))
    rw [← row_count f]; exact batches xs nd all
  · exact .inr (.inr (.inr ⟨residualRoot.1,residualRoot.2,leaves χ _ residualRoot.1⟩))

open Aurora.Exec (ByteWriter writeU64LE writeGF192LE writeDigest384LE)

/-- Fixed-profile encoding. Tree count, depth and correction width are
implicit. Each sibling carries one direction byte and a 128-bit seed. -/
def encodeProof (π : KeccakProof) : Option ByteArray := do
  guard (π.length = 26)
  let mut w : ByteWriter := ⟨ByteArray.emptyWithCapacity (26 * (144 + 24*width + 6*17))⟩
  for t in π do
    guard (t.commit.delta.size = width ∧ t.opening.coPath.length = 6)
    w := writeDigest384LE w t.commit.root
    for v in t.commit.delta do
      w := writeGF192LE w v
    w := writeGF192LE (writeGF192LE w t.response.a) t.response.b
    for (b,seed) in t.opening.coPath do
      w := ⟨w.raw.push (if b then 1 else 0)⟩
      w := (Keccak.seedWords seed).foldl writeU64LE w
    w := writeDigest384LE w t.opening.hidden
  return w.raw

set_option compiler.extract_closed false in
@[noinline] def audit (roots : List (Fin Keccak.seedCard)) : Bool := Id.run do
  let o : CompactOrderWitness := ⟨false,79,123456789,321,50000000000⟩
  let f : Funding := ⟨321,50000000000⟩
  let c := compactOrderCircuit f
  let w := wires o f
  let clear := c.evalClear gf192RingModel f.inputs
  unless clear w && clear (wires { o with isSell := true } f) do return false
  for sell in [false,true] do
    for t in [0,127] do
      unless clear (wires { o with isSell := sell, limitTick := t } f) do return false
  let max : Funding := ⟨⟨2^32-1,by decide⟩,⟨2^62-1,by decide⟩⟩
  let largest : CompactOrderWitness := ⟨true,127,2^30,2^32-1,2^62-1⟩
  let atCap := wires largest max
  let checkMax := (compactOrderCircuit max).evalClear gf192RingModel max.inputs
  unless checkMax atCap && !checkMax (wires {largest with lots := 2^30+1} max) do return false
  for bad in [wires {o with lots := 0} f, wires {o with lots := f.cap+1} f,
      wires {o with collateralPerLot := 322} f, wires {o with escrowAmount := 1} f,
      wires {o with limitTick := 128} f] do
    if clear bad then return false
  for (i,x) in [(tick,word 78),(side,word 2),(flag+10,gf192Zero),(demand+5,gf192Zero),
      (moneyCarry+61,gf192One),(lotCarry+30,gf192One),(inverse,gf192Zero)] do
    if clear (w.mapIdx fun j old => if i == j then x else old) then return false
  let some π := routedProve policy 6 26 c f.inputs w roots | return false
  let some bytes := encodeProof π | return false
  return bytes.size == 285948 && routedVerify policy 6 26 c f.inputs π

end Aurora.Protocol.Markets.VoleCompactOrderProof
end
