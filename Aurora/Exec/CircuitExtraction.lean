module

public import Aurora.Exec.CircuitLog
import all Aurora.Exec.CircuitLog
public import Aurora.Exec.CircuitDynamic
public import Aurora.Exec.AdditiveTaylor
import all Aurora.Exec.AdditiveEvalFast
import all Aurora.Exec.AdditiveTaylor
public import Aurora.Exec.WhirInverse384
public import Aurora.Exec.WhirRepair384
public import Aurora.Exec.WhirStages384
import all Aurora.Exec.FieldsSoA.GF64AndGF192

/-!
# Extracting both committed Stage-0 tables from pre-challenge queries

Stage 0 commits the interleaved 2-table pair `[f_wit, f_mask]` salted per row.
For each of the two tables and each of the sixteen interleaved columns,
interpolate the Boolean values from an aligned coset block. If all four
blocks disagree too often, try correcting the three scalar lanes of each
column. Only the complete 2-table re-encoded rows decide joint agreement.
Every missing leaf or missing path counts as one disagreement.

The extractor sees the log ending at the commitment, before τ, and the
announced root. It never receives a proof, any of the answers after τ,
or the private salt. Salt is absent from the circuit relation.
-/

set_option autoImplicit false
set_option backward.match.sparseCases false
public section

namespace Aurora.Exec.Circuit384
open Aurora.Prelude Aurora.Exec.FieldsSoA Aurora.Exec.KeccakDuplexMerkle
open Aurora.Exec.Scaled (W Tab Payload width remain)
open Aurora.Exec.Scaled384 (inverseCosetBuffer repairCoset commit commitSalted)

/-! ## Fast $O(M \log M)$ shifted-coset polynomial evaluation via `AdditiveEvalFast` -/

/-- Zero-pad a `UInt64` lane to length at least `n`. -/
@[expose] def padLane (n : Nat) (xs : Array UInt64) : Array UInt64 :=
  xs ++ Array.replicate (n - xs.size) 0

/-- Zero-pad all three `SoA3GF192` lanes to length at least `n`. -/
@[expose] def soa3ZeroPad (n : Nat) (a : SoA3GF192) : SoA3GF192 :=
  ⟨padLane n a.l0, padLane n a.l1, padLane n a.l2⟩

private theorem padLane_getD (n : Nat) (xs : Array UInt64) (i : Nat) :
    (padLane n xs).getD i 0 = xs.getD i 0 := by
  unfold padLane
  simp only [Array.getD_eq_getD_getElem?]
  by_cases hi : i < xs.size
  · rw [Array.getElem?_append_left hi]
  · rw [Array.getElem?_append_right (Nat.le_of_not_lt hi),
      Array.getElem?_eq_none (Nat.le_of_not_lt hi)]
    rw [Array.getElem?_replicate]
    split <;> rfl

theorem soa3Get_soa3ZeroPad (n : Nat) (a : SoA3GF192) (i : Nat) :
    soa3Get (soa3ZeroPad n a) i = soa3Get a i := by
  simp only [soa3Get, soa3ZeroPad, padLane_getD]

private theorem soa3Get_zero_of_shape {n : Nat} {a : SoA3GF192}
    (ha : Additive.Linear.Shape a n) {i : Nat} (hi : n ≤ i) :
    soa3Get a i = gf192Zero := by
  simp only [soa3Get, Array.getD_eq_getD_getElem?,
    Array.getElem?_eq_none (ha.1 ▸ hi),
    Array.getElem?_eq_none (ha.2.1 ▸ hi),
    Array.getElem?_eq_none (ha.2.2 ▸ hi), Option.getD_none, gf192Zero]

private theorem cmul_zero (x : W) : Additive.C.mul x gf192Zero = gf192Zero :=
  gf192RingModel.mul_zero x

private theorem cadd_zero (x : W) : Additive.C.add x gf192Zero = x :=
  gf192RingModel.add_zero x

private theorem horner_single (x c : W) : horner gf192RingModel x [c] = c := by
  rw [horner, horner, gf192RingModel.mul_zero, gf192RingModel.add_zero]

private theorem soa3Get_splitColumn (k b : Nat) (a : SoA3GF192) (i : Nat) (hi : i < 2^k) :
    soa3Get (Additive.splitColumn k b a) i = soa3Get a (2 * i + b) := by
  simp only [soa3Get, Additive.splitColumn, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, hi,
    ↓reduceDIte, Option.getD_some]

private theorem soa3Get_splitColumn_out (k b : Nat) (a : SoA3GF192) (i : Nat) (hi : ¬ i < 2^k) :
    soa3Get (Additive.splitColumn k b a) i = gf192Zero := by
  simp only [soa3Get, Additive.splitColumn, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, hi,
    ↓reduceDIte, Option.getD_none, gf192Zero]

private theorem horner_expand_zero (k : Nat) (p : Nat → UInt64) (z : SoA3GF192)
    (hz : ∀ i < 2^k, soa3Get z i = gf192Zero) (x : W) :
    horner gf192RingModel x (Additive.expand k p z) = gf192Zero := by
  induction k generalizing p z x with
  | zero =>
    rw [Additive.expand, hz 0 (by decide), horner_single]
  | succ k ih =>
    rw [Additive.horner_expand_step]
    dsimp only
    have he : ∀ i < 2^k, soa3Get (Additive.splitColumn k 0 z) i = gf192Zero := by
      intro i hi
      rw [soa3Get_splitColumn k 0 z i hi]
      exact hz (2 * i + 0) (by rw [Nat.pow_succ]; omega)
    have ho : ∀ i < 2^k, soa3Get (Additive.splitColumn k 1 z) i = gf192Zero := by
      intro i hi
      rw [soa3Get_splitColumn k 1 z i hi]
      exact hz (2 * i + 1) (by rw [Nat.pow_succ]; omega)
    rw [ih _ _ he, ih _ _ ho, cmul_zero, cadd_zero]

private theorem horner_expand_congr_pad (d k : Nat) (hdk : d ≤ k)
    (p₁ p₂ : Nat → UInt64) (hp : ∀ j < 2^d, p₁ j = p₂ j)
    (a₁ a₂ : SoA3GF192) (ha : ∀ i < 2^d, soa3Get a₁ i = soa3Get a₂ i)
    (hz : ∀ i, 2^d ≤ i → soa3Get a₁ i = gf192Zero) (x : W) :
    horner gf192RingModel x (Additive.expand k p₁ a₁) =
      horner gf192RingModel x (Additive.expand d p₂ a₂) := by
  induction k generalizing d p₁ p₂ a₁ a₂ x with
  | zero =>
    have hd0 : d = 0 := Nat.eq_zero_of_le_zero hdk
    subst hd0
    rw [Additive.expand, Additive.expand, ha 0 (by decide)]
  | succ k ih =>
    cases d with
    | zero =>
      rw [Additive.horner_expand_step]
      dsimp only
      have ho : ∀ i < 2^k, soa3Get (Additive.splitColumn k 1 a₁) i = gf192Zero := by
        intro i hi
        rw [soa3Get_splitColumn k 1 a₁ i hi]
        exact hz (2 * i + 1) (by omega)
      have he0 : ∀ i < 2^0, soa3Get (Additive.splitColumn k 0 a₁) i = soa3Get a₂ i := by
        intro i hi
        have hi0 : i = 0 := by omega
        subst hi0
        rw [soa3Get_splitColumn k 0 a₁ 0 (Nat.pow_pos (by decide))]
        exact ha 0 (by decide)
      have hez : ∀ i, 2^0 ≤ i → soa3Get (Additive.splitColumn k 0 a₁) i = gf192Zero := by
        intro i hi
        by_cases hlt : i < 2^k
        · rw [soa3Get_splitColumn k 0 a₁ i hlt]
          exact hz (2 * i + 0) (by omega)
        · exact soa3Get_splitColumn_out k 0 a₁ i hlt
      let q := Additive.point (Additive.image k p₁)
      rw [horner_expand_zero k _ _ ho, cmul_zero, cadd_zero,
        ih 0 (Nat.zero_le k) q q (fun _ _ => rfl) _ a₂ he0 hez]
      simp only [Additive.expand, horner_single]
    | succ d =>
      have hdk' : d ≤ k := Nat.le_of_succ_le_succ hdk
      have h1 : p₁ 1 = p₂ 1 :=
        hp 1 (Nat.lt_of_lt_of_le (by decide : 1 < 2^1) (Nat.pow_le_pow_right (by decide) (by omega)))
      have hq : ∀ j < 2^d,
          Additive.point (Additive.image k p₁) j = Additive.point (Additive.image d p₂) j := by
        intro j hj
        have hjk : j < 2^k := Nat.lt_of_lt_of_le hj (Nat.pow_le_pow_right (by decide) hdk')
        have h2j : 2 * j < 2^(d + 1) := by rw [Nat.pow_succ]; omega
        simp only [Additive.point, Additive.image, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn,
          hjk, hj, ↓reduceDIte, Option.getD_some, h1, hp (2 * j) h2j]
      have hsplitEq : ∀ (b : Nat), b < 2 → ∀ i < 2^d,
          soa3Get (Additive.splitColumn k b a₁) i = soa3Get (Additive.splitColumn d b a₂) i := by
        intro b hb i hi
        have hik : i < 2^k := Nat.lt_of_lt_of_le hi (Nat.pow_le_pow_right (by decide) hdk')
        have h2i : 2 * i + b < 2^(d + 1) := by rw [Nat.pow_succ]; omega
        rw [soa3Get_splitColumn k b a₁ i hik, soa3Get_splitColumn d b a₂ i hi]
        exact ha (2 * i + b) h2i
      have hsplitZero : ∀ (b : Nat), ∀ i, 2^d ≤ i →
          soa3Get (Additive.splitColumn k b a₁) i = gf192Zero := by
        intro b i hi
        by_cases hik : i < 2^k
        · rw [soa3Get_splitColumn k b a₁ i hik]
          exact hz (2 * i + b) (by rw [Nat.pow_succ]; omega)
        · exact soa3Get_splitColumn_out k b a₁ i hik
      rw [Additive.horner_expand_step, Additive.horner_expand_step]
      dsimp only
      rw [h1,
        ih d hdk' _ _ hq _ _ (hsplitEq 0 (by decide)) (hsplitZero 0),
        ih d hdk' _ _ hq _ _ (hsplitEq 1 (by decide)) (hsplitZero 1)]

/-- Pad a monomial coefficient list with trailing zeros to length `n`. -/
@[expose] def polyPadTo (n : Nat) (p : List W) : List W :=
  p ++ List.replicate (n - p.length) gf192Zero

private theorem polyPadTo_length (n : Nat) (p : List W) (h : p.length ≤ n) :
    (polyPadTo n p).length = n := by
  simp only [polyPadTo, List.length_append, List.length_replicate]
  omega

private theorem horner_replicate_zero (x : W) (m : Nat) :
    horner gf192RingModel x (List.replicate m gf192Zero) = gf192Zero := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.replicate_succ, horner, ih]
    exact (congrArg (gf192RingModel.add gf192Zero) (gf192RingModel.mul_zero x)).trans
      (gf192RingModel.add_zero gf192Zero)

private theorem horner_polyPadTo (n : Nat) (p : List W) (x : W) :
    horner gf192RingModel x (polyPadTo n p) = horner gf192RingModel x p := by
  unfold polyPadTo
  generalize n - p.length = m
  induction p with
  | nil => rw [List.nil_append, horner_replicate_zero]; rfl
  | cons a as ih => rw [List.cons_append, horner, horner, ih]

private theorem rsEval_eq_horner_local (xs : List W) (i : Nat) :
    rsEval xs (UInt64.ofNat i) = horner gf192RingModel (rsPoint i) xs := by
  induction xs with
  | nil => rfl
  | cons v vs ih =>
    have step : rsEval (v :: vs) (UInt64.ofNat i) =
        gf192AddExec v (gf192ScaleGF64Exec (UInt64.ofNat i) (rsEval vs (UInt64.ofNat i))) := by
      simp only [rsEval, rsLane, reducedProductLoop_correct, gf192AddExec, gf192ScaleGF64Exec,
        gf64MulExec, clmul64]
    rw [step, ih, horner, Additive.scale_mul]
    rfl

/-- Packed `SoA3GF192` additive-FFT evaluation across `[0, 2^(e+1))`.
When `p.length ≤ 2^(e - 2)` (the `rate = 2` WHIR extraction regime where `K = M / 4`),
the monomial-to-novel Taylor conversion runs on the `4×` smaller buffer `2^(e - 2)`
before zero-padding the three `UInt64` lanes and invoking `soa3AdditiveEvalFast (e + 1)`. -/
@[expose] def extractEvalSoA (e : Nat) (p : List W) : SoA3GF192 :=
  let d := if 2 ≤ e ∧ p.length ≤ 2^(e - 2) then e - 2 else e
  let novel := Additive.fromMonomial d UInt64.ofNat (polyPadTo (2^d) p)
  soa3AdditiveEvalFast (e + 1) (soa3ZeroPad (2^(e + 1)) novel)

private theorem fromMonomial_shape_local (d : Nat) (xs : List W) :
    Additive.Linear.Shape (Additive.fromMonomial d UInt64.ofNat xs) (2^d) := by
  cases d <;>
    simp only [Additive.fromMonomial, Additive.convert, Additive.interleave] <;>
    exact Additive.Linear.shape_tabulate _ _

theorem extractEvalSoA_shifted_get (e : Nat) (p : List W) (hp : p.length ≤ 2^e)
    (i : Nat) (hi : i < 2^e) :
    soa3Get (extractEvalSoA e p) (2^e + i) =
      rsEval p (Scaled384.Repair.point (2^e) i) := by
  let d := if 2 ≤ e ∧ p.length ≤ 2^(e - 2) then e - 2 else e
  have hde : d ≤ e := by
    dsimp only [d]
    split <;> omega
  have hplen : p.length ≤ 2^d := by
    dsimp only [d]
    split
    · next h => exact h.2
    · exact hp
  let novel := Additive.fromMonomial d UInt64.ofNat (polyPadTo (2^d) p)
  have hIdxLt : 2^e + i < 2^(e + 1) := by rw [Nat.pow_succ]; omega
  change soa3Get (soa3AdditiveEvalFast (e + 1) (soa3ZeroPad (2^(e + 1)) novel)) (2^e + i) = _
  rw [soa3AdditiveEvalFast_eq_horner (e + 1) _ (2^e + i) hIdxLt]
  unfold soa3AdditiveMonomials
  have hNovShape : Additive.Linear.Shape novel (2^d) := fromMonomial_shape_local d _
  rw [horner_expand_congr_pad d (e + 1) (by omega) UInt64.ofNat UInt64.ofNat
        (fun _ _ => rfl) (soa3ZeroPad (2^(e + 1)) novel) novel
        (fun j _ => soa3Get_soa3ZeroPad _ novel j)
        (fun j hj => (soa3Get_soa3ZeroPad _ novel j).trans (soa3Get_zero_of_shape hNovShape hj)),
      Additive.fromMonomial_correct d UInt64.ofNat (polyPadTo (2^d) p)
        (polyPadTo_length (2^d) p hplen),
      horner_polyPadTo,
      ← rsEval_eq_horner_local p (2^e + i)]
  rfl

/-- Tail-recursive zero-allocation mismatch counter between shifted `SoA3GF192` evaluations
`out[m .. 2m)` and received symbols `ys[0 .. m)`. -/
@[expose] def countSoaDiffers (out : SoA3GF192) (ys : Array W) (m : Nat) :
    Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | rem + 1, i, acc =>
    let bad := if decide (soa3Get out (m + i) ≠ ys.getD i gf192Zero) then 1 else 0
    countSoaDiffers out ys m rem (i + 1) (acc + bad)

private theorem countSoaDiffers_eq_filter (out : SoA3GF192) (ys : Array W) (m rem : Nat) :
    ∀ (i acc : Nat),
      countSoaDiffers out ys m rem i acc =
        acc + ((List.range' i rem).filter
          (fun j => decide (soa3Get out (m + j) ≠ ys.getD j gf192Zero))).length := by
  induction rem with
  | zero =>
    intro i acc
    simp [countSoaDiffers]
  | succ rem ih =>
    intro i acc
    rw [countSoaDiffers]
    try dsimp only
    rw [ih, List.range'_succ, List.filter_cons]
    try dsimp only
    by_cases h : soa3Get out (m + i) ≠ ys.getD i gf192Zero
    · simp only [decide_eq_true h, ↓reduceIte, List.length_cons] <;> omega
    · simp only [decide_eq_false h, Bool.false_eq_true, ↓reduceIte] <;> omega

/-- $O(M \log M)$ `AdditiveEvalFast`-backed shifted-coset bounded-distance repair:
evaluates `p` once across all `M = 2^(n + rate)` shifted coset points via `extractEvalSoA`,
replacing both `Repair.near`'s $M$-point Horner sweep and `Repair.block`'s $k$-point Horner sweep. -/
@[expose] def repairCosetFast (n rate : Nat) (ys : Array W) : Array W :=
  if n + rate ≤ 63 ∧ ys.size = 2^(n + rate) then
    let e := n + rate
    let m := 2^e
    let k := 2^n
    let p := Scaled384.Repair.interpolate ys (Scaled384.Repair.samples k ys)
    if p.length == k then
      let out := extractEvalSoA e p
      let errs := countSoaDiffers out ys m m 0 0
      if 2 * errs + k ≤ m then
        Array.ofFn fun i : Fin k => soa3Get out (m + i.val)
      else #[]
    else #[]
  else #[]

theorem repairCosetFast_eq_at (n rate : Nat) (ys : Array W) :
    repairCosetFast n rate ys = repairCoset n rate ys := by
  unfold repairCosetFast repairCoset
  dsimp only
  by_cases hShape : n + rate ≤ 63 ∧ ys.size = 2^(n + rate)
  · simp only [ite_eq_left hShape]
    obtain ⟨_, hSz⟩ := hShape
    generalize Scaled384.Repair.interpolate ys (Scaled384.Repair.samples (2^n) ys) = p
    have hkm : 2^n ≤ 2^(n + rate) := Nat.pow_le_pow_right (by decide) (Nat.le_add_right n rate)
    by_cases hLen : p.length = 2^n
    · have hpLe : p.length ≤ 2^(n + rate) := hLen ▸ hkm
      have hCount : countSoaDiffers (extractEvalSoA (n + rate) p) ys (2^(n + rate)) (2^(n + rate)) 0 0 =
          ((List.range ys.size).filter (Scaled384.Repair.differs ys p)).length := by
        rw [countSoaDiffers_eq_filter, Nat.zero_add, hSz, List.range_eq_range']
        refine congrArg List.length (List.filter_congr fun j hj => ?_)
        have hjLt : j < 2^(n + rate) := by simpa [List.mem_range'] using hj
        simp only [Scaled384.Repair.differs, hSz, extractEvalSoA_shifted_get (n + rate) p hpLe j hjLt]
      have hNear : Scaled384.Repair.near ys (2^n) p =
          decide (2 * countSoaDiffers (extractEvalSoA (n + rate) p) ys (2^(n + rate)) (2^(n + rate)) 0 0
            + 2^n ≤ 2^(n + rate)) := by
        unfold Scaled384.Repair.near
        rw [hCount, hSz]
        simp [hLen]
      have hBeq : (p.length == 2^n) = true := beq_iff_eq.mpr hLen
      rw [hNear, ite_eq_left hBeq]
      by_cases hClose : 2 * countSoaDiffers (extractEvalSoA (n + rate) p) ys (2^(n + rate))
          (2^(n + rate)) 0 0 + 2^n ≤ 2^(n + rate)
      · rw [ite_eq_left hClose, decide_eq_true hClose, ite_eq_left rfl]
        unfold Scaled384.Repair.block
        refine congrArg Array.ofFn (funext fun i => ?_)
        rw [hSz]
        exact extractEvalSoA_shifted_get (n + rate) p hpLe i.val (Nat.lt_of_lt_of_le i.isLt hkm)
      · rw [ite_eq_right hClose, decide_eq_false hClose]
        rfl
    · have hBeq : ¬ (p.length == 2^n) = true := fun h => hLen (beq_iff_eq.mp h)
      have hNearFalse : Scaled384.Repair.near ys (2^n) p = false :=
        decide_eq_false (fun h => hLen h.1)
      rw [ite_eq_right hBeq, hNearFalse]
      rfl
  · simp only [ite_eq_right hShape]

/-- Compiled code for `Scaled384.repairCoset` runs `repairCosetFast`. -/
@[csimp] theorem repairCoset_eq_repairCosetFast : repairCoset = repairCosetFast :=
  funext fun n => funext fun rate => funext fun ys => (repairCosetFast_eq_at n rate ys).symm

namespace Decode

abbrev Observations := Array (Option Payload)

@[expose] def height (m : Nat) : Nat := remain m + 2

/-- Reading a single column of table index `tbl` (`0` for `f_wit`, `1` for `f_mask`)
from a 2-table snapshot. A placeholder at an absent or malformed address is
used only to generate candidates and cannot satisfy the final row check. -/
@[expose] def symbol (rows : Observations) (tbl col i : Nat) : W :=
  match rows.getD i none with
  | some [r₀, r₁] =>
    let r := if tbl = 0 then r₀ else r₁
    r[col]?.getD gf192Zero
  | _ => gf192Zero

@[expose] def interpolate (n : Nat) (rows : Observations) (tbl : Nat) (block : Option Nat)
    (j : Nat) : Scaled.Prepared W :=
  let ys := symbol rows tbl j
  match block with
  | some b => inverseCosetBuffer n 2 b ys
  | none =>
    let values := Array.ofFn fun i : Fin rows.size => ys i.val
    let corrected := repairCoset n 2 values
    inverseCosetBuffer n 2 0 (fun i => corrected.getD i gf192Zero)

/-- Re-interleave columns of one table at the original Boolean indices. -/
@[expose] def candidateOne (m : Nat) (rows : Observations) (tbl : Nat)
    (block : Option Nat) : Array W :=
  let stride := 2^width m
  let cols := Array.ofFn fun j : Fin stride =>
    Scaled384.Inverse.buffer (2^remain m) (interpolate (remain m) rows tbl block j.val).read
  Array.ofFn fun i : Fin (2^m) =>
    let j := i.val % stride
    let k := i.val / stride
    (cols.getD j #[]).getD k gf192Zero

@[expose] def candidate (m : Nat) (rows : Observations) (block : Option Nat) :
    Array W × Array W :=
  (candidateOne m rows 0 block, candidateOne m rows 1 block)

theorem candidateOne_size (m : Nat) (rows : Observations) (tbl : Nat) (block : Option Nat) :
    (candidateOne m rows tbl block).size = 2^m := Array.size_ofFn

theorem candidate_size (m : Nat) (rows : Observations) (block : Option Nat) :
    (candidate m rows block).1.size = 2^m ∧ (candidate m rows block).2.size = 2^m :=
  ⟨Array.size_ofFn, Array.size_ofFn⟩

@[inline, expose] def tab (t : Array W) : Tab := fun i => t[i]?.getD gf192Zero

@[expose] def badRows (m : Nat) (read : Nat → Option Payload) (t : Array W × Array W) : List Nat :=
  let o := commit m 2 [tab t.1, tab t.2]
  (List.range (2^height m)).filter fun i => decide (read i ≠ some (o.row i))

/-- At rate 1/4 the RS minimum distance is at least N - k + 1. Test
2e < N - k + 1 without truncated subtraction, counting 2-table rows jointly. -/
@[expose] def close (m : Nat) (rows : Observations) (t : Array W × Array W) : Bool :=
  decide (2 * (badRows m (fun i => rows.getD i none) t).length + 2^remain m ≤ 2^height m)

@[expose] def choose (m : Nat) (rows : Observations) :
    List (Option Nat) → Option (Array W × Array W)
  | [] => none
  | b :: bs =>
    let t := candidate m rows b
    if close m rows t then some t else choose m rows bs

theorem choose_sound (m : Nat) (rows : Observations) (bs : List (Option Nat))
    (t : Array W × Array W) (ok : choose m rows bs = some t) :
    t.1.size = 2^m ∧ t.2.size = 2^m ∧ close m rows t = true := by
  induction bs with
  | nil => cases ok
  | cons b bs ih =>
    rw [choose] at ok
    dsimp only at ok
    split at ok
    · cases ok
      exact ⟨Array.size_ofFn, Array.size_ofFn, by assumption⟩
    · exact ih ok

/-- Count the bad addresses against the specification of a prefix
lookup rather than the intermediate index. -/
@[expose] def erased (m : Nat) (root : Digest384) (log : PreChallenge384)
    (t : Array W × Array W) :=
  badRows m (log.rowAt root (height m)) t

theorem snapshot_badRows (m : Nat) (root : Digest384) (log : PreChallenge384)
    (t : Array W × Array W) :
    badRows m (fun i => (log.snapshot root (height m)).getD i none) t =
      erased m root log t := by
  unfold erased badRows
  apply List.filter_congr
  intro i hi
  dsimp only
  exact congrArg (fun y => decide (y ≠ some ((commit m 2 [tab t.1, tab t.2]).row i)))
    (PreChallenge384.snapshot_get log root _ _ (List.mem_range.mp hi))

/-- At each shifted evaluation position, column `j` of table `0` or `1` read
from a logged 2-table commitment is the univariate lift of that Boolean subtable. -/
private theorem column_symbol₀ (m : Nat) (rows : Observations) (f₀ f₁ : Tab) (j i : Nat)
    (hj : j < 2^width m) (hi : i < 2^height m)
    (observed : rows.getD i none = some ((commit m 2 [f₀, f₁]).row i)) :
    symbol rows 0 j i = Scaled.mle (Scaled384.cosetPoint (remain m) 2 i)
      (fun a => f₀ (2^width m * a + j)) := by
  rw [symbol, observed]
  simp only [commit, Scaled384.commitSalted, Scaled384.oracleSalted, List.map_cons, List.map_nil,
    ↓reduceIte, Scaled.slices, List.getElem?_map, List.getElem?_range hj, Option.map_some,
    Option.getD_some]
  exact Scaled.encode_eq (remain m) (2+1) (fun a => f₀ (2^width m*a+j)) _
    (Scaled384.coset_index _ _ _ hi).2

private theorem column_symbol₁ (m : Nat) (rows : Observations) (f₀ f₁ : Tab) (j i : Nat)
    (hj : j < 2^width m) (hi : i < 2^height m)
    (observed : rows.getD i none = some ((commit m 2 [f₀, f₁]).row i)) :
    symbol rows 1 j i = Scaled.mle (Scaled384.cosetPoint (remain m) 2 i)
      (fun a => f₁ (2^width m * a + j)) := by
  rw [symbol, observed]
  simp only [commit, Scaled384.commitSalted, Scaled384.oracleSalted, List.map_cons, List.map_nil,
    show ¬ (1 : Nat) = 0 by decide, ↓reduceIte, Scaled.slices, List.getElem?_map,
    List.getElem?_range hj, Option.map_some, Option.getD_some]
  exact Scaled.encode_eq (remain m) (2+1) (fun a => f₁ (2^width m*a+j)) _
    (Scaled384.coset_index _ _ _ hi).2

private theorem candidateOne_of_block (m tbl block : Nat) (hb : block < 4)
    (rows : Observations) (f : Tab)
    (hcol : ∀ j < 2^width m, ∀ i < 2^height m, i < 2^remain m + 2^remain m * block →
      2^remain m * block ≤ i →
      symbol rows tbl j i = Scaled.mle (Scaled384.cosetPoint (remain m) 2 i)
        (fun a => f (2^width m * a + j))) :
    candidateOne m rows tbl (some block) = Array.ofFn (fun i : Fin (2^m) => f i.val) := by
  unfold candidateOne
  dsimp only
  apply Array.ext
  · rw [Array.size_ofFn, Array.size_ofFn]
  intro i hi _
  have jlt : i % 2^width m < 2^width m := Nat.mod_lt _ (Nat.pow_pos (by decide))
  have ilt : i / 2^width m < 2^remain m := by
    apply (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).mpr
    rw [Array.size_ofFn] at hi
    rw [remain, Nat.pow_sub_mul_pow _ (show width m ≤ m from Nat.min_le_right _ _)]
    exact hi
  rw [Array.getElem_ofFn, Array.getElem_ofFn,
    getD_of_lt _ (i % 2^width m) _ (by rw [Array.size_ofFn]; exact jlt),
    Array.getElem_ofFn, Scaled384.Inverse.read_buffer _ _ _ _ ilt]
  let g : Tab := fun a => f (2^width m * a + i % 2^width m)
  have col : ∀ a < 2^remain m,
      symbol rows tbl (i % 2^width m) (a + 2^remain m * block) =
        Scaled.mle (Scaled384.cosetPoint (remain m) 2 (a + 2^remain m * block)) g := by
    intro a ha
    have bound : a + 2^remain m * block < 2^height m := by
      rw [height,Nat.pow_add,Nat.add_comm]
      have step := Nat.add_lt_add_left ha (2^remain m * block)
      rw [← Nat.mul_succ] at step
      exact Nat.lt_of_lt_of_le step (Nat.mul_le_mul_left _ hb)
    exact hcol _ jlt _ bound (Nat.add_lt_add_right ha _) (Nat.le_add_left _ _)
  exact (Scaled384.inverseCoset_of_agreement (remain m) 2 block _ g col _ ilt).trans
    (congrArg f (Nat.div_add_mod _ _))

theorem candidate_of_block (m block : Nat) (hb : block < 4) (rows : Observations) (f₀ f₁ : Tab)
    (observed : ∀ i < 2^remain m, rows.getD (i+2^remain m*block) none =
      some ((commit m 2 [f₀, f₁]).row (i+2^remain m*block))) :
    candidate m rows (some block) =
      (Array.ofFn (fun i : Fin (2^m) => f₀ i.val),
       Array.ofFn (fun i : Fin (2^m) => f₁ i.val)) := by
  have obsAt : ∀ i, i < 2^remain m + 2^remain m * block → 2^remain m * block ≤ i →
      rows.getD i none = some ((commit m 2 [f₀, f₁]).row i) := by
    intro i hhi hlo
    have hsub : i - 2^remain m * block < 2^remain m := by omega
    have heq : (i - 2^remain m * block) + 2^remain m * block = i := Nat.sub_add_cancel hlo
    rw [← heq]
    exact observed _ hsub
  exact Prod.ext
    (candidateOne_of_block m 0 block hb rows f₀ (fun j hj i hi h1 h2 =>
      column_symbol₀ m rows f₀ f₁ j i hj hi (obsAt i h1 h2)))
    (candidateOne_of_block m 1 block hb rows f₁ (fun j hj i hi h1 h2 =>
      column_symbol₁ m rows f₀ f₁ j i hj hi (obsAt i h1 h2)))

theorem candidate_exact (m : Nat) (rows : Observations) (f₀ f₁ : Tab)
    (observed : ∀ i < 2^remain m, rows.getD i none = some ((commit m 2 [f₀, f₁]).row i)) :
    candidate m rows (some 0) =
      (Array.ofFn (fun i : Fin (2^m) => f₀ i.val),
       Array.ofFn (fun i : Fin (2^m) => f₁ i.val)) :=
  candidate_of_block m 0 (by decide) rows f₀ f₁ (fun i hi => by
    rw [Nat.mul_zero,Nat.add_zero]; exact observed i hi)

/-- The first oracle only inspects admitted table offsets. -/
private theorem oracle_ext₂ (m : Nat) (f₀ f₁ g₀ g₁ : Tab)
    (h₀ : ∀ i < 2^m, f₀ i = g₀ i) (h₁ : ∀ i < 2^m, f₁ i = g₁ i)
    (i : Nat) (hi : i < 2^height m) :
    (commit m 2 [f₀, f₁]).row i = (commit m 2 [g₀, g₁]).row i := by
  have oneCol (f g : Tab) (h : ∀ idx < 2^m, f idx = g idx) :
      List.map (fun j => ((Scaled.Lch.cosetPlan (remain m) 2).column
          (fun a => f (2^width m * a + j))).read i) (List.range (2^width m)) =
      List.map (fun j => ((Scaled.Lch.cosetPlan (remain m) 2).column
          (fun a => g (2^width m * a + j))).read i) (List.range (2^width m)) := by
    apply List.map_congr_left
    intro j hj
    have lt := (Scaled384.coset_index _ _ _ hi).2
    change Scaled.encode _ _ (fun a => f (2^width m*a+j)) (Scaled384.cosetIndex (remain m) 2 i) =
      Scaled.encode _ _ (fun a => g (2^width m*a+j)) (Scaled384.cosetIndex (remain m) 2 i)
    rw [Scaled.encode_eq _ _ _ _ lt, Scaled.encode_eq _ _ _ _ lt]
    apply Scaled.mle_congr
    intro a ha
    rw [Scaled.codePoint_length] at ha
    have iv : 2^width m * a + j < 2^width m * (a+1) := by
      rw [Nat.mul_succ]; exact Nat.add_lt_add_left (List.mem_range.mp hj) _
    have cap := Nat.mul_le_mul_left (2^width m) ha
    rw [Nat.mul_comm _ (2^remain m), remain,
      Nat.pow_sub_mul_pow _ (show width m ≤ m from Nat.min_le_right _ _)] at cap
    exact h _ (Nat.lt_of_lt_of_le iv cap)
  simp only [commit, Scaled384.commitSalted, Scaled384.oracleSalted, List.map_cons, List.map_nil,
    Scaled.slices, List.map_map, List.cons.injEq, and_true]
  exact ⟨oneCol f₀ g₀ h₀, oneCol f₁ g₁ h₁⟩

theorem close_exact (m : Nat) (rows : Observations) (f₀ f₁ : Tab)
    (observed : ∀ i < 2^height m, rows.getD i none = some ((commit m 2 [f₀, f₁]).row i)) :
    close m rows (Array.ofFn (fun i : Fin (2^m) => f₀ i.val),
                  Array.ofFn (fun i : Fin (2^m) => f₁ i.val)) = true := by
  let t₀ := Array.ofFn fun i : Fin (2^m) => f₀ i.val
  let t₁ := Array.ofFn fun i : Fin (2^m) => f₁ i.val
  have at₀ : ∀ i < 2^m, f₀ i = tab t₀ i := fun i hi => by
    rw [tab, show t₀ = _ from rfl, Array.getElem?_ofFn, dite_eq_left hi]; rfl
  have at₁ : ∀ i < 2^m, f₁ i = tab t₁ i := fun i hi => by
    rw [tab, show t₁ = _ from rfl, Array.getElem?_ofFn, dite_eq_left hi]; rfl
  have zero : badRows m (fun i => rows.getD i none) (t₀, t₁) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro i hi bad
    have lt := List.mem_range.mp hi
    exact of_decide_eq_true bad
      ((observed i lt).trans (congrArg some (oracle_ext₂ m f₀ f₁ _ _ at₀ at₁ i lt)))
  change close m rows (t₀, t₁) = true
  rw [close,zero,List.length_nil,Nat.mul_zero,Nat.zero_add]
  exact decide_eq_true (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))

private theorem choose_accepts (m : Nat) (rows : Observations) (bs : List (Option Nat)) (b : Nat)
    (mem : some b ∈ bs) (ok : close m rows (candidate m rows (some b)) = true) :
    ∃ t, choose m rows bs = some t := by
  induction bs with
  | nil => cases mem
  | cons x xs ih =>
    rw [choose]
    dsimp only
    split
    · exact ⟨_,rfl⟩
    · rename_i bad
      rcases List.mem_cons.mp mem with rfl | tail
      · exact False.elim (bad ok)
      · exact ih tail

private theorem materialize_tab (m : Nat) (t : Array W) (sz : t.size = 2^m) :
    (Array.ofFn fun i : Fin (2^m) => tab t i.val) = t := by
  apply Array.ext
  · rw [Array.size_ofFn,sz]
  intro i _ hit
  rw [Array.getElem_ofFn,tab, Array.getElem?_eq_getElem hit]
  rfl

end Decode

/-- Extract both Stage-0 tables `(f_wit, f_mask)` on the admitted depth range. -/
@[expose] def extractTables384 (m : Nat) (root : Digest384) (log : PreChallenge384) :
    Option (Array W × Array W) :=
  if 8 ≤ m ∧ m ≤ 22 then
    Decode.choose m (log.snapshot root (Decode.height m)) [some 0,some 1,some 2,some 3,none]
  else none

/-- Project the witness table `f_wit` from the extracted 2-table pair. -/
@[expose] def extractTable384 (m : Nat) (root : Digest384) (log : PreChallenge384) :
    Option (Array W) :=
  (extractTables384 m root log).map Prod.fst

/-- Exact recovery when the frozen log opens every row of the committed
2-table oracle, irrespective of the per-row leaf salts. -/
theorem extractTables384_exact (m : Nat) (f₀ f₁ : Tab) (root : Digest384)
    (log : PreChallenge384) (size : 8 ≤ m ∧ m ≤ 22)
    (obs : ∀ i < 2^Decode.height m,
      log.rowAt root (Decode.height m) i = some ((commit m 2 [f₀, f₁]).row i)) :
    extractTables384 m root log =
      some (Array.ofFn (fun i : Fin (2^m) => f₀ i.val),
            Array.ofFn (fun i : Fin (2^m) => f₁ i.val)) := by
  let rows := log.snapshot root (Decode.height m)
  have observed (i : Nat) (hi : i < 2^Decode.height m) :
      rows.getD i none = some ((commit m 2 [f₀, f₁]).row i) :=
    (log.snapshot_get root _ i hi).trans (obs _ hi)
  have lt : 2^remain m ≤ 2^Decode.height m :=
    Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)
  rw [extractTables384, ite_eq_left size, Decode.choose]
  dsimp only
  rw [Decode.candidate_exact m rows f₀ f₁ (fun i hi => observed i (Nat.lt_of_lt_of_le hi lt)),
    ite_eq_left (Decode.close_exact m rows f₀ f₁ observed)]

theorem extractTables384_agreement (m : Nat) (root : Digest384) (log : PreChallenge384)
    (t : Array W × Array W) (ok : extractTables384 m root log = some t) :
    t.1.size = 2^m ∧ t.2.size = 2^m ∧
      2 * (Decode.erased m root log t).length + 2^remain m ≤ 2^Decode.height m := by
  unfold extractTables384 at ok
  split at ok
  · obtain ⟨sz0,sz1,h⟩ := Decode.choose_sound _ _ _ _ ok
    rw [Decode.close, Decode.snapshot_badRows] at h
    exact ⟨sz0,sz1,of_decide_eq_true h⟩
  · contradiction

theorem extractTables384_aligned (m : Nat) (root : Digest384) (log : PreChallenge384)
    (t : Array W × Array W) (size : 8 ≤ m ∧ m ≤ 22)
    (sz₀ : t.1.size = 2^m) (sz₁ : t.2.size = 2^m) (b : Nat) (hb : b < 4)
    (near : 2 * (Decode.erased m root log t).length + 2^remain m ≤ 2^Decode.height m)
    (clean : ∀ i < 2^remain m, i + 2^remain m * b ∉ Decode.erased m root log t) :
    ∃ u, extractTables384 m root log = some u ∧ u.1.size = 2^m ∧ u.2.size = 2^m ∧
      2 * (Decode.erased m root log u).length + 2^remain m ≤ 2^Decode.height m := by
  let rows := log.snapshot root (Decode.height m)
  have block : Decode.candidate m rows (some b) = t := by
    refine (Decode.candidate_of_block m b hb rows (Decode.tab t.1) (Decode.tab t.2) ?_).trans
      (Prod.ext (Decode.materialize_tab m t.1 sz₀) (Decode.materialize_tab m t.2 sz₁))
    intro i hi
    have pos : i + 2^remain m * b < 2^Decode.height m := by
      rw [Decode.height,Nat.pow_add,Nat.add_comm]
      have step := Nat.add_lt_add_left hi (2^remain m * b)
      rw [← Nat.mul_succ] at step
      exact Nat.lt_of_lt_of_le step (Nat.mul_le_mul_left _ hb)
    rw [show rows = _ from rfl, log.snapshot_get _ _ _ pos]
    apply Decidable.byContradiction
    intro bad
    exact clean i hi (List.mem_filter.mpr ⟨List.mem_range.mpr pos, decide_eq_true bad⟩)
  have check : Decode.close m rows (Decode.candidate m rows (some b)) = true := by
    rw [block, Decode.close, show rows = _ from rfl, Decode.snapshot_badRows]
    exact decide_eq_true near
  have member : some b ∈ [some 0, some 1, some 2, some 3, none] := by
    have listed : ∀ i : Fin 4, some i.val ∈ [some 0, some 1, some 2, some 3, none] := by decide
    exact listed ⟨b,hb⟩
  obtain ⟨u,hu⟩ := Decode.choose_accepts _ _ _ _ member check
  have returned : extractTables384 m root log = some u := by
    rw [extractTables384,ite_eq_left size]; exact hu
  exact ⟨u,returned,extractTables384_agreement _ _ _ _ returned⟩

theorem extractTables384_size (m : Nat) (root : Digest384) (log : PreChallenge384)
    (t : Array W × Array W) (ok : extractTables384 m root log = some t) :
    t.1.size = 2^m ∧ t.2.size = 2^m :=
  ⟨(extractTables384_agreement m root log t ok).1,
   (extractTables384_agreement m root log t ok).2.1⟩

theorem extractTable384_size (m : Nat) (root : Digest384) (log : PreChallenge384) (t : Array W)
    (ok : extractTable384 m root log = some t) : t.size = 2^m := by
  obtain ⟨pair, hp, rfl⟩ := Option.map_eq_some_iff.mp ok
  exact (extractTables384_agreement m root log pair hp).1

/-- A nonsuspect address has a concrete salted row and an authenticated preimage
at exactly this address in the pre-challenge compression log. -/
theorem extractTables384_logged (m : Nat) (root : Digest384) (log : PreChallenge384)
    (t : Array W × Array W) (ok : extractTables384 m root log = some t)
    (i : Nat) (inRange : i < 2^Decode.height m) (good : i ∉ Decode.erased m root log t) :
    let row := (commit m 2 [Decode.tab t.1, Decode.tab t.2]).row i
    2 * (Decode.erased m root log t).length + 2^remain m ≤ 2^Decode.height m ∧
    ∃ salt, (salt, row) ∈ log.rows ∧
    Aurora.Proof.QromDuplex.extractPreChallengeLeaf384 keccakCompress384 log.compressions root
      (heapDirections (Decode.height m) (2^Decode.height m + i)) =
        some (Scaled384.rowHashSalted salt row) := by
  intro row
  refine ⟨(extractTables384_agreement _ _ _ _ ok).2.2, ?_⟩
  apply PreChallenge384.rowAt_sound
  apply Decidable.byContradiction
  intro mismatch
  exact good (List.mem_filter.mpr ⟨List.mem_range.mpr inRange, decide_eq_true mismatch⟩)

/-- The physical salt selected the pad column. The relation checks only
the leading wire vector, so use a fixed salt in the returned witness. -/
@[expose] def witnessOfTable (s : CircuitDynamicStatement) (t : Array W) : CircuitDynamicWitness :=
  ⟨t.extract 0 s.numWires, ⟨0,0,0,0,0,0⟩⟩

@[expose] def extractCircuitWitness384 (s : CircuitDynamicStatement) (root : Digest384)
    (log : PreChallenge384) : Option CircuitDynamicWitness :=
  (extractTable384 s.depth root log).map (witnessOfTable s)

theorem witnessOfTable_size (s : CircuitDynamicStatement) (t : Array W) (sz : t.size = 2^s.depth) :
    (witnessOfTable s t).privWires.size = s.numWires := by
  have h : s.numWires ≤ t.size := by
    rw [sz]
    exact Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) s.capacity
  rw [witnessOfTable, Array.size_extract, Nat.sub_zero, Nat.min_eq_left h]

private theorem slice_wire {α : Type} (t : Array α) (len i : Nat) (hi : i < len) :
    (t.extract 0 len)[i]? = t[i]? := by
  have go (n j : Nat) (a : Array α) (size : a.size = j) (bound : j+n ≤ t.size)
      (agree : ∀ k < j, a[k]? = t[k]?) (lt : i < j+n) :
      (Array.extract.loop t n j a)[i]? = t[i]? := by
    induction n generalizing j a with
    | zero =>
      rw [Array.extract.loop]
      split <;> exact agree i lt
    | succ n ih =>
      have hj : j < t.size := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.zero_lt_succ _)) bound
      rw [Array.extract.loop,dite_eq_left hj]
      apply ih (j+1) (a.push (t.getInternal j hj))
      · rw [Array.size_push, size]
      · rw [Nat.succ_add]; exact bound
      · intro k hk
        have hk' : k < (a.push (t.getInternal j hj)).size := by rw [Array.size_push, size]; exact hk
        rw [Array.getElem?_eq_getElem hk']
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with old | last
        · have inA : k < a.size := size.symm ▸ old
          rw [Array.getElem_push_lt inA, ← Array.getElem?_eq_getElem inA]
          exact agree k old
        · subst k
          rw [Array.getElem?_eq_getElem hj]
          cases size
          rw [Array.getElem_push_eq]
          rfl
      · rw [Nat.succ_add]; exact lt
  rcases Nat.lt_or_ge i t.size with inT | out
  · exact go (min len t.size) 0 (Array.emptyWithCapacity _) rfl
      (by rw [Nat.zero_add]; exact Nat.min_le_right _ _) (fun _ h => False.elim (Nat.not_lt_zero _ h))
      (by rw [Nat.zero_add]; exact Nat.lt_min.mpr ⟨hi,inT⟩)
  · rw [Array.getElem?_eq_none out, Array.getElem?_eq_none]
    rw [Array.size_extract, Nat.sub_zero]
    exact Nat.le_trans (Nat.min_le_right _ _) out

theorem witnessOfTable_get (s : CircuitDynamicStatement) (t : Array W) (i : Nat)
    (hi : i < s.numWires) : (witnessOfTable s t).privWires[i]? = t[i]? :=
  slice_wire t s.numWires i hi

theorem witnessOfTable_wire (s : CircuitDynamicStatement) (t : Array W) (i : Nat)
    (hi : i < s.numWires) :
    (witnessOfTable s t).privWires[i]?.getD gf192Zero = t[i]?.getD gf192Zero := by
  rw [witnessOfTable_get _ _ _ hi]

theorem extractCircuitWitness384_spec (s : CircuitDynamicStatement) (root : Digest384)
    (log : PreChallenge384) (w : CircuitDynamicWitness)
    (ok : extractCircuitWitness384 s root log = some w) :
    ∃ t, extractTables384 s.depth root log = some t ∧
      2 * (Decode.erased s.depth root log t).length + 2^remain s.depth ≤ 2^Decode.height s.depth ∧
      w.privWires.size = s.numWires ∧
      ∀ i < s.numWires, w.privWires[i]? = t.1[i]? := by
  obtain ⟨t₀, ht₀, rfl⟩ := Option.map_eq_some_iff.mp ok
  obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp ht₀
  have h := extractTables384_agreement s.depth root log t ht
  exact ⟨t,ht,h.2.2,witnessOfTable_size _ _ h.1,witnessOfTable_get _ _⟩

namespace PreChallenge384

open Aurora.Proof.QromDuplex
attribute [local instance] decideDigest384

/-- Equality is only required on inputs observed while constructing this
specific tree. A failed replay points to a pair of conflicting calls. -/
private theorem walk_or_collision (t : FlatMerkleTree384) (valid : t.Valid keccakCompress384)
    (h p : Nat) (fit : h ≤ t.height) (lo : 2^h ≤ p) (hi : p < 2^(h+1)) :
    PrefixIndex.walk (PrefixIndex.parents t.calls) t.root (heapDirections h p) = some (t.node p) ∨
      CollisionBetween keccakCompress384 t.calls t.calls := by
  induction h generalizing p with
  | zero =>
    have hp : p = 1 := Nat.le_antisymm (Nat.le_of_lt_succ hi) lo
    rw [hp]
    exact .inl rfl
  | succ h ih =>
    let j := p/2
    have low : 2^h ≤ j := (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
      (by rw [Nat.pow_succ] at lo; exact lo)
    have high : j < 2^(h+1) := (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr
      (by rw [Nat.pow_succ] at hi; exact hi)
    have L : 1 ≤ j := Nat.le_trans Nat.one_le_two_pow low
    have U : j < 2^t.height := Nat.lt_of_lt_of_le high (Nat.pow_le_pow_right (by decide) fit)
    have member : (t.node (2*j), t.node (2*j+1)) ∈ t.calls := by
      apply List.mem_map.mpr
      refine ⟨j, List.mem_reverse.mpr (List.mem_range'_1.mpr ⟨L, ?_⟩), rfl⟩
      rw [Nat.add_sub_of_le Nat.one_le_two_pow]
      exact U
    rcases ih j (Nat.le_of_succ_le fit) low high with success | coll
    · rw [heapDirections, PrefixIndex.walk, success]
      simp only [Option.bind_eq_bind, Option.bind_some, PrefixIndex.parents,
        PrefixIndex.lookup_index _ _ (Nat.zero_lt_succ _)]
      cases q : t.calls.find? (fun e => decide (keccakCompress384 e.1 e.2 = t.node j)) with
      | none =>
        exact False.elim (List.find?_eq_none.mp q _ member (decide_eq_true (valid j L U).symm))
      | some pair =>
        obtain ⟨a,b⟩ := pair
        have found := List.find?_some q
        have eq : keccakCompress384 a b = t.node j := of_decide_eq_true found
        cases matchPair : decide (a = t.node (2*j) ∧ b = t.node (2*j+1)) with
        | false =>
          refine .inr ⟨a,b,_,_,List.mem_of_find?_eq_some q,member,?_,eq.trans (valid j L U)⟩
          cases same : decide (a = t.node (2*j)) with
          | false => exact .inl (of_decide_eq_false same)
          | true => exact .inr fun e => of_decide_eq_false matchPair ⟨of_decide_eq_true same,e⟩
        | true =>
          obtain ⟨ea,eb⟩ := of_decide_eq_true matchPair
          left
          have hp : 2*j + p%2 = p := Nat.div_add_mod _ _
          rcases Nat.mod_two_eq_zero_or_one p with even | odd
          · rw [even,Nat.add_zero] at hp
            rw [even,ea,hp]
            rfl
          · rw [odd] at hp
            rw [odd,eb,hp]
            rfl
    · exact .inr coll

/-- The two conflicting salted leaf inputs, if any, must both occur in the frozen
finite transcript. A global collision in the hash domain is insufficient. -/
@[expose] def Alias (log : PreChallenge384) : Prop :=
  CollisionBetween keccakCompress384 log.compressions log.compressions ∨
    ∃ x ∈ log.rows, ∃ y ∈ log.rows, x ≠ y ∧ saltedRowHash x = saltedRowHash y

private theorem observed_or_alias (h : Nat) (salt : Nat → Digest384) (rows : Nat → Payload)
    (i : Nat) (hi : i < 2^h) :
    let t := buildFlatMerkle384 (Scaled384.rowLeavesSalted h salt rows)
    let log := ofOracle ⟨rows,salt,t⟩
    log.rowAt t.root h i = some (rows i) ∨ log.Alias := by
  intro t log
  let leaves := Scaled384.rowLeavesSalted h salt rows
  have sz : leaves.size = 2^h := Scaled384.rowLeavesSalted_size _ _ _
  have height : t.height = h := buildFlatMerkle384_height _ _ sz
  have mem : (salt i, rows i) ∈ log.rows :=
    List.mem_map.mpr ⟨i,List.mem_range.mpr (by rw [height]; exact hi),rfl⟩
  have limit : 2^h+i < 2^(h+1) := by
    rw [Nat.pow_succ,Nat.mul_two]
    exact Nat.add_lt_add_left hi _
  rcases walk_or_collision t (buildFlatMerkle384_valid _ _ sz) h (2^h+i)
      (Nat.le_of_eq height.symm) (Nat.le_add_right _ _) limit with replayed | coll
  · have lt : i < leaves.size := by rw [sz]; exact hi
    have leaf : t.node (2^h+i) = saltedRowHash (salt i, rows i) :=
      (buildFlatMerkle384_leaf leaves h i sz lt).trans
        ((getD_of_lt leaves i default lt).symm.trans (Scaled384.rowLeavesSalted_get h salt rows i hi))
    rw [leaf,PrefixIndex.walk_eq] at replayed
    unfold rowAt saltedRowAt
    change (extractPreChallengeLeaf384 keccakCompress384 t.calls t.root
      (heapDirections h (2^h+i)) >>= _).map Prod.snd = _ ∨ _
    rw [replayed,Option.bind_eq_bind,Option.bind_some]
    cases hit : log.rows.find? (fun r => decide (saltedRowHash r = saltedRowHash (salt i, rows i))) with
    | none => exact False.elim (List.find?_eq_none.mp hit _ mem (decide_eq_true rfl))
    | some x =>
      cases equal : decide (x = (salt i, rows i)) with
      | true =>
        left
        rw [Option.map_some, of_decide_eq_true equal]
      | false =>
        have found := List.find?_some hit
        exact .inr (.inr ⟨x,List.mem_of_find?_eq_some hit,_,mem,
          of_decide_eq_false equal, of_decide_eq_true found⟩)
  · exact .inr (.inl coll)

end PreChallenge384

/-- On the construction transcript of any supported 2-table salted commitment,
the extractor either returns both exact full tables or the prefix itself contains
two distinct inputs with the same output. -/
theorem extractTables384_ofOracle (m : Nat) (salt : Nat → Digest384) (f₀ f₁ : Tab)
    (size : 8 ≤ m ∧ m ≤ 22) :
    let o := commitSalted m 2 salt [f₀, f₁]
    let log := PreChallenge384.ofOracle o
    extractTables384 m o.tree.root log =
      some (Array.ofFn (fun i : Fin (2^m) => f₀ i.val),
            Array.ofFn (fun i : Fin (2^m) => f₁ i.val)) ∨
      log.Alias := by
  intro o log
  let good := fun i => decide (log.rowAt o.tree.root (Decode.height m) i = some (o.row i))
  cases h : (List.range (2^Decode.height m)).all good with
  | false =>
    obtain ⟨i,hi,bad⟩ := List.all_eq_false.mp h
    right
    exact (PreChallenge384.observed_or_alias (Decode.height m) o.salt o.row i
      (List.mem_range.mp hi)).resolve_left (fun e => bad (decide_eq_true e))
  | true =>
    exact .inl (extractTables384_exact m f₀ f₁ _ _ size
      (fun i hi => of_decide_eq_true (List.all_eq_true.mp h i (List.mem_range.mpr hi))))

/-- On valid input the actual committed wire vector is recovered from its
salted 2-table oracle log, or the log supplies distinct inputs with equal digest. -/
theorem extractCircuitWitness384_honest (s : CircuitDynamicStatement) (w : CircuitDynamicWitness)
    (valid : ValidCircuitWitness s w = true) :
    let log := PreChallenge384.ofOracle
      (commitSalted s.depth 2 (witnessSalts w 0)
        [(witnessBank s w).read, (maskBank s w).read])
    (∃ v, extractCircuitWitness384 s (commitCircuit384 s w) log = some v ∧
      v.privWires = w.privWires ∧ ValidCircuitWitness s v = true) ∨ log.Alias := by
  intro log
  have hp := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp valid).1
  have size : w.privWires.size = s.numWires := of_decide_eq_true hp.2
  have fit : 8 ≤ s.depth ∧ s.depth ≤ 22 :=
    ⟨s.depth_ge_eight, (s.bounds hp.1).2.2⟩
  rcases extractTables384_ofOracle s.depth (witnessSalts w 0)
      (witnessBank s w).read (maskBank s w).read fit with ok | alias
  · let t := Array.ofFn fun i : Fin (2^s.depth) => (witnessBank s w).read i.val
    let v := witnessOfTable s t
    have vs : v.privWires.size = s.numWires := witnessOfTable_size s t Array.size_ofFn
    have eq : v.privWires = w.privWires := by
      apply Array.ext_getElem?
      intro i
      rcases Nat.lt_or_ge i s.numWires with inside | outside
      · have hi : i < 2^s.depth := Nat.lt_of_lt_of_le inside (Nat.le_trans
          (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) s.capacity)
        have h := Array.getElem?_eq_getElem (xs := w.privWires) (i := i) (by rw [size]; exact inside)
        rw [show v = _ from rfl, witnessOfTable_get s t i inside]
        simp only [t, Array.getElem?_ofFn, dite_eq_left hi, witnessBank,
          Scaled.materialize_eq, ite_eq_left inside, h, Option.getD_some]
      · rw [Array.getElem?_eq_none (vs.symm ▸ outside), Array.getElem?_eq_none (size.symm ▸ outside)]
    left
    refine ⟨v,?_,eq,?_⟩
    · dsimp only [log]
      rw [extractCircuitWitness384, extractTable384, commitCircuit384, ok]
      rfl
    · rw [ValidCircuitWitness,eq]
      exact valid
  · exact .inr alias

/-- Edge-case regressions for `repairCosetFast` (and its `@[csimp]` target `repairCoset`):
`0`-degree at `rate = 0` (`d = e = 0` fallback) and `rate = 2` (`d = e - 2 = 0` fast path),
1-error recovery, 2-error and full-coset-error rejection, and bad-shape rejection. -/
theorem repairCosetFast_edge_cases :
    let damaged : Array W := #[gf192Zero, gf192One, gf192One, gf192One]
    let twoErr : Array W := #[gf192Zero, gf192Zero, gf192One, gf192One]
    let fullErr : Array W := #[gf192Zero, gf192One, ⟨2, 0, 0⟩, ⟨3, 0, 0⟩]
    repairCosetFast 0 0 #[gf192One] = #[gf192One] ∧
    repairCosetFast 0 2 damaged = #[gf192One] ∧
    repairCosetFast 0 2 twoErr = #[] ∧
    repairCosetFast 0 2 fullErr = #[] ∧
    repairCosetFast 0 2 #[gf192One, gf192One] = #[] ∧
    repairCosetFast 0 0 #[gf192One] = repairCoset 0 0 #[gf192One] ∧
    repairCosetFast 0 2 fullErr = repairCoset 0 2 fullErr := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, repairCosetFast_eq_at .., repairCosetFast_eq_at ..⟩

end Aurora.Exec.Circuit384
end
