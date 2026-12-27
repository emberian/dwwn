module
/-
Copyright (c) 2026. Released under the GNU Affero General Public License v3.0.
-/
public import Aurora.Proof.SpartanLeaf
public import Aurora.Exec.Horner
import all Aurora.Proof.MosaicHolography
import all Aurora.Proof.JaggedRound
import all Aurora.Proof.TensorCarryKeyWeight
import all Aurora.Exec.JaggedOpening

/-!
# Multiple evaluations of one packed table

Use the terminal inner evaluation as the constant coefficient. The remaining
coefficients are the public slice in increasing address order. One product
sumcheck suffices because all terms share the same left factor G.
-/
set_option autoImplicit false
public section
namespace Aurora.Proof.VirtualSpartanMosaic.Spartan
open Aurora.Prelude Aurora.Exec Aurora.Exec.FieldsSoA
open Aurora.Exec.Scaled (W)
open Aurora.Exec.Circuit384 (gf192_cancel)
open Aurora.Proof.MBP Aurora.Proof.JaggedRound Aurora.Proof.MosaicHolography
open Aurora.Proof.JaggedLayout (cubeSum1 mle_eq_cubeSum1 mul_cubeSum1)
open Aurora.Proof.TensorCarryKeyWeight (bits)
open Aurora.Proof.PresSquares
local notation "F" => gf192RingModel

variable {k : Nat}

@[expose] def portPoints (k : Nat) : Nat → Nat → List (Fin k → W)
  | _, 0 => []
  | i, n+1 => gf192RingModel.ofBoolVec (bits k i) :: portPoints k (i+1) n

theorem portPoints_read (G : Table W k) (i : Nat) (vs : List W) :
    (portPoints k i vs.length).map (mle F G) = vs ↔ ReadBack G i vs := by
  induction vs generalizing i with
  | nil => simp only [List.length_nil, portPoints, List.map_nil, ReadBack]
  | cons v vs ih =>
    rw [List.length_cons, portPoints, List.map_cons, List.cons.injEq, mle_agrees_on_bool,
      ih, ReadBack]

@[expose] def foldWeight (zs : List (Fin k → W)) (γ : W) : Table W k :=
  fun x => horner F γ (zs.map fun z => eqBasis F z x)

@[expose] def foldWeightFast (zs : List (Fin k → W)) (γ : W) (x : Fin k → W) : W :=
  horner F γ (zs.map fun z => evalPointEqFast F z x)

theorem foldWeight_sum (G : Table W k) (zs : List (Fin k → W)) (γ : W) :
    productSum F G (foldWeight zs γ) = horner F γ (zs.map (mle F G)) := by
  induction zs with
  | nil =>
    simp only [productSum, foldWeight, List.map_nil, horner, gf192RingModel.mul_zero]
    clear G
    induction k with
    | zero => rfl
    | succ k ih => rw [cubeSum1, ih, gf192RingModel.add_zero]
  | cons z zs ih =>
    rw [List.map_cons, horner, ← ih, productSum, productSum, mle_eq_cubeSum1, mul_cubeSum1,
      ← cube_add]
    apply congrArg (cubeSum1 F)
    funext x
    simp only [foldWeight, List.map_cons, horner]
    rw [gf192RingModel.left_distrib, gf192RingModel.mul_comm (G x) (eqBasis F z x),
      ← gf192RingModel.mul_assoc, gf192RingModel.mul_comm (G x) γ, gf192RingModel.mul_assoc]

theorem foldWeight_eval (zs : List (Fin k → W)) (γ : W) (x : Fin k → W) :
    foldWeightFast zs γ x = mle F (foldWeight zs γ) x := by
  rw [mle_eq_cubeSum1]
  change _ = productSum F (eqBasis F x) (foldWeight zs γ)
  rw [foldWeight_sum]
  unfold foldWeightFast
  apply congrArg (horner F γ)
  apply List.map_congr_left
  intro z _
  rw [evalPointEqFast_eq_evalPointEq, ← mle_eqBasis_eq_evalPointEq, mle_eq_cubeSum1,
    mle_eq_cubeSum1]
  exact congrArg (cubeSum1 F) (funext fun _ => gf192RingModel.mul_comm _ _)

/-- The polynomial is represented by its coefficients, even if there are
more of them than field elements or several points coincide. -/
theorem fold_cancel_bound (xs ys : List W) (same : xs.length = ys.length)
    (ne : xs ≠ ys) (pool : List W) (nd : pool.Nodup) :
    (pool.filter fun γ => decide (horner F γ xs = horner F γ ys)).length ≤ ys.length - 1 := by
  let hits := pool.filter fun γ => decide (horner F γ xs = horner F γ ys)
  by_cases enough : ys.length ≤ hits.length
  · have len : (hits.take ys.length).length = ys.length := List.length_take_of_le enough
    exfalso
    apply ne
    refine horner_agreement_cancel F (hits.take ys.length) xs ys (same.trans len.symm)
      len.symm ?_ ?_
    · have unique : hits.Nodup := nd.filter _
      refine (List.Pairwise.take unique).imp ?_
      intro r x diff a b eq
      rw [gf192RingModel.mul_comm _ a, gf192RingModel.mul_comm _ b] at eq
      exact gf192_cancel a b _ (JaggedRound.sub_ne F (Ne.symm diff)) eq
    · intro x hx
      exact of_decide_eq_true (List.mem_filter.mp (show x ∈ hits from List.mem_of_mem_take hx)).2
  · change hits.length ≤ _
    omega

/-- This event is charged only when the vector of actual evaluations
differs. The second disjunct identifies a false prefix that becomes
true during a quadratic round. -/
@[expose] def FoldBad (G : Table W k) (zs : List (Fin k → W)) (vs : List W)
    (γ : W) (tr : Transcript W) : Prop :=
  zs.map (mle F G) ≠ vs ∧
    (horner F γ (zs.map (mle F G)) = horner F γ vs ∨
      JaggedOpening.RbrBadEvent G (foldWeight zs γ) (horner F γ vs) tr)

theorem fold_back (G : Table W k) (zs : List (Fin k → W)) (vs : List W)
    (γ : W) (tr : Transcript W)
    (ok : checkProduct F (horner F γ vs) (foldWeightFast zs γ) tr
      (mle F G (point F tr)) = true) :
    zs.map (mle F G) = vs ∨ FoldBad G zs vs γ tr := by
  by_cases same : zs.map (mle F G) = vs
  · exact .inl same
  refine .inr ⟨same, ?_⟩
  rw [← foldWeight_sum]
  by_cases eq : productSum F G (foldWeight zs γ) = horner F γ vs
  · exact .inl eq
  simp only [checkProduct, decide_eq_true_eq, foldWeight_eval] at ok
  refine .inr (JaggedOpening.find_transition _ _ _ [] tr ok.1 ?_ ?_)
  · rw [residual]
    exact eq
  · rw [List.nil_append, residual_final _ _ _ _ ok.1]
    exact ok.2

@[expose] def foldDraws (pool : List W) (k : Nat) :=
  drawPairs pool (coinDraws pool k)

/-- Both the scalar and the adaptive quadratic rounds are counted on the
same tape. There is no nonzero-weight hypothesis on the last coordinate. -/
theorem foldBad_bound (G : Table W k) (zs : List (Fin k → W)) (vs : List W)
    (len : zs.length = vs.length) (send : W → Transcript W → W × W)
    (pool : List W) (nd : pool.Nodup) (test : W × List W → Bool)
    (covers : ∀ t ∈ foldDraws pool k, test t = true →
      FoldBad G zs vs t.1 (play (send t.1) t.2)) :
    let d := foldDraws pool k
    (d.filter test).length * pool.length ≤ (vs.length - 1 + 2*k) * d.length := by
  intro d
  by_cases eq : zs.map (mle F G) = vs
  · rw [List.filter_eq_nil_iff.mpr (fun t m h => (covers t m h).1 eq), List.length_nil,
      Nat.zero_mul]
    exact Nat.zero_le _
  refine drawPairs_bound pool (coinDraws pool k) _ _ _ _ _
    (Nat.mul_le_mul_right _ (fold_cancel_bound _ vs ((List.length_map _).trans len) eq pool nd)) ?_
  intro γ hγ clean
  classical
  let g := productGhost F gf192_cancel G (foldWeight zs γ) (foldWeightFast zs γ)
    (foldWeight_eval zs γ)
  let bad := fun tr => decide (JaggedOpening.RbrBadEvent G (foldWeight zs γ) (horner F γ vs) tr)
  have bound := rbrGhost_flip_tapes_le g (horner F γ vs) (send γ) pool nd bad (by
    intro tr _ yes safe
    obtain ⟨p,msg,x,rest,split,_,dead,live⟩ := of_decide_eq_true yes
    exact dead (safe p (msg,x) rest split live))
  rw [← JaggedRound.two_per_round k]
  refine Nat.le_trans (Nat.mul_le_mul_right pool.length ?_) bound
  rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
  apply List.countP_mono_left
  intro cs mem passed
  have fail := covers (γ,cs) (mem_drawPairs.mpr ⟨hγ,mem⟩) passed
  exact decide_eq_true (fail.2.resolve_left (of_decide_eq_false clean))

/-! ### Prover implementation

On the Boolean cube each public equality polynomial has singleton support.
Build the geometric sequence once and look up at most one coefficient per
row, avoiding a scan of the port list for each of the 2^k rows.
-/
open Aurora.Proof.TensorCarryKeyWeight (basis_on_bits bits_eq_iff_mod_eq)

@[expose] def slicePowers (γ a : W) (m : Nat) :=
  ((List.replicate m ()).scanl (fun b _ => gf192RingModel.mul b γ) a).take m

private theorem address (i : Nat) (hi : i < 2^k) (x : Fin k → Bool) :
    bits k i = x ↔ i = toNatBits x := by
  have back : bits k (toNatBits x) = x := by
    funext j
    rw [portBits]
    exact (JaggedLayout.testBitNat_toNatBits x j.val).trans (dite_eq_left j.isLt)
  have e := bits_eq_iff_mod_eq k i (toNatBits x)
  rwa [back, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt (JaggedLayout.toNatBits_lt_two_pow x)] at e

private theorem slicePowers_eq (γ a : W) (start m : Nat) (fit : start + m ≤ 2^k)
    (x : Fin k → Bool) :
    gf192RingModel.mul a (foldWeight (portPoints k start m) γ x) =
      if start ≤ toNatBits x then
        ((slicePowers γ a m)[toNatBits x - start]?).getD gf192RingModel.zero
      else gf192RingModel.zero := by
  induction m generalizing a start with
  | zero =>
    simp [slicePowers,portPoints,foldWeight,horner,gf192RingModel.mul_zero]
  | succ m ih =>
    have cons : slicePowers γ a (m+1) =
        a :: slicePowers γ (gf192RingModel.mul a γ) m := by
      simp only [slicePowers,List.replicate_succ,List.scanl_cons,List.take_succ_cons]
    rw [portPoints,foldWeight,List.map_cons,horner,basis_on_bits,cons,
      gf192RingModel.left_distrib,← gf192RingModel.mul_assoc]
    have step := ih (gf192RingModel.mul a γ) (start+1) (by omega)
    unfold foldWeight at step
    rw [step]
    by_cases hit : start = toNatBits x
    · rw [ite_eq_left ((address start (by omega) x).mpr hit),
        ite_eq_right (by omega : ¬ start+1 ≤ toNatBits x),
        ite_eq_left (by omega : start ≤ toNatBits x), gf192RingModel.mul_one,
        gf192RingModel.add_zero, hit, Nat.sub_self]
      rfl
    rw [ite_eq_right (fun h => hit ((address start (by omega) x).mp h)),
      gf192RingModel.mul_zero,gf192RingModel.zero_add]
    by_cases lt : start + 1 ≤ toNatBits x
    · rw [ite_eq_left lt, ite_eq_left (Nat.le_of_lt lt),
        show toNatBits x - start = (toNatBits x - (start+1))+1 by omega,
        List.getElem?_cons_succ]
    · rw [ite_eq_right lt,ite_eq_right (by omega : ¬ start ≤ toNatBits x)]

@[expose] def packedWeight (z : Fin k → W) (start : Nat) (powers : Array W) : Table W k :=
  fun x =>
    let i := toNatBits x
    gf192RingModel.add (eqBasis F z x)
      (if start ≤ i then powers.getD (i-start) gf192RingModel.zero else gf192RingModel.zero)

theorem packedWeight_eq (z : Fin k → W) (start m : Nat) (γ : W) (fit : start + m ≤ 2^k) :
    packedWeight z start (slicePowers γ γ m).toArray =
      foldWeight (z :: portPoints k start m) γ := by
  funext x
  have step := slicePowers_eq γ γ start m fit x
  simp only [packedWeight,foldWeight,List.map_cons,horner,Array.getD_eq_getD_getElem?,
    List.getElem?_toArray] at step ⊢
  rw [step]

/-- Keep the powers outside the table closure. For out-of-range inputs
the verifier rejects before drawing γ, so the prover emits no rounds. -/
@[expose] def sendFold (G : Table W k) (z : Fin k → W) (start m : Nat) (seed : Digest384) :=
  if start + m ≤ 2^k then
    let γ := CircuitFS.sample seed
    let powers := (slicePowers γ γ m).toArray
    JaggedOpening.productRounds k seed (Scaled.tabulate (2^k) (mosaicOracleTable G))
      (mosaicOracleTable (packedWeight z start powers))
  else []

theorem sendFold_eq (G : Table W k) (z : Fin k → W) (start m : Nat) (seed : Digest384)
    (fit : start + m ≤ 2^k) :
    sendFold G z start m seed = JaggedOpening.sendRounds
      (honest F G (foldWeight (z :: portPoints k start m) (CircuitFS.sample seed))) k seed [] := by
  simp only [sendFold,fit,↓reduceIte,packedWeight_eq z start m _ fit,
    JaggedOpening.productRounds,JaggedOpening.Active.packed_eq,mosaicOracleTable_cube]

end Aurora.Proof.VirtualSpartanMosaic.Spartan
end
