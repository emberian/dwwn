module
/-
Copyright (c) 2026. Released under the GNU Affero General Public License v3.0.
-/
public import Aurora.Proof.ProvableCircuit
public import Aurora.Proof.MosaicHolography
public import Aurora.Proof.DrawPairs
import all Aurora.Proof.ProvableCircuit

/-!
# Spartan's outer sumcheck for three virtual columns

The commitment fixes the Boolean rows before the verifier draws τ. Only
the prover and the soundness argument use the columns. The receiver sees
a cubic transcript and three claimed evaluations at its terminal point.
-/

set_option autoImplicit false
public section
namespace Aurora.Proof.VirtualSpartanMosaic.Spartan

open Aurora.Prelude Aurora.Proof.MBP Aurora.Proof.ProvableCircuit
open Aurora.Proof.JaggedRound (Table agreement_le)
open Aurora.Proof.JaggedLayout (mle_eq_cubeSum1 cubeSum1)
open Aurora.Proof.MosaicHolography Aurora.Proof.PresSquares
open Aurora.Exec.FieldsSoA (GF192Word gf192RingModel)
open Aurora.Exec.Circuit384 (gf192_cancel)

local notation "W" => GF192Word
local notation "F" => gf192RingModel
variable {n : Nat} (A B C : Table W n)

@[expose] def rows : Prop :=
  ∀ x, gf192RingModel.mul (A x) (B x) = C x

/-- Recursive decision checks only Boolean rows of the committed vectors. -/
instance rowsDecidable : Decidable (rows A B C) := by
  induction n with
  | zero =>
    exact decidable_of_iff (gf192RingModel.mul (A emptyFinVec) (B emptyFinVec) = C emptyFinVec)
      ⟨fun eq x => by rw [show x = emptyFinVec by exact funext fun i => Fin.elim0 i]; exact eq,
       fun ok => ok _⟩
  | succ n ih =>
    let branch (b : Bool) := rows (A ∘ consFin b) (B ∘ consFin b) (C ∘ consFin b)
    letI : Decidable (branch false) := ih _ _ _
    letI : Decidable (branch true) := ih _ _ _
    refine decidable_of_iff (branch false ∧ branch true) ⟨?_, fun ok =>
      ⟨fun y => ok (consFin false y), fun y => ok (consFin true y)⟩⟩
    intro h y
    rw [← consFin_eta y]
    cases headFin y with
    | false => exact h.1 _
    | true => exact h.2 _

variable (τ : Fin n → W)

@[expose] def cols : Columns W n := ⟨eqBasis F τ, A, B, C⟩

@[expose] def check (tr : RoundLog W) (hats : Words W) : Bool :=
  decide (tr.length = n ∧ replay F gf192RingModel.zero tr =
    gf192RingModel.mul (eqAt F τ (atPoint F tr)) (defect F hats))

private theorem total_rows (ok : rows A B C) : total F (cols A B C τ) = gf192RingModel.zero := by
  have hz (m : Nat) :
      cubeSum1 F (fun _ : Fin m → Bool => gf192RingModel.zero) = gf192RingModel.zero := by
    induction m with
    | zero => rfl
    | succ m ih => rw [cubeSum1, ih, gf192RingModel.add_zero]
  simp only [total, cols, CommRingModel.ringSub, ok _, gf192RingModel.add_right_neg,
    gf192RingModel.mul_zero, hz]

private theorem play_honest (f : Columns W n) (p : RoundLog W) (cs : List W)
    (len : p.length + cs.length = n) (live : replay F gf192RingModel.zero p = residual F f p) :
    let tr := playFrom (nextWords F f) p cs
    tr.length = n ∧ replay F gf192RingModel.zero tr = residual F f tr := by
  induction cs generalizing p with
  | nil => rw [playFrom_nil]; exact ⟨len,live⟩
  | cons x cs ih =>
    rw [playFrom_cons]
    refine ih _ ?_ ?_
    · rw [List.length_append, List.length_singleton, Nat.add_right_comm p.length 1]
      exact len
    · have lt : p.length < n := len ▸ Nat.lt_add_of_pos_right (Nat.zero_lt_succ _)
      rw [replay_next, live, true_next F f p lt]

theorem check_complete (ok : rows A B C) (cs : List W) (len : cs.length = n) :
    let tr := play (nextWords F (cols A B C τ)) cs
    check τ tr (atColumns F (cols A B C τ) (atPoint F tr)) = true := by
  intro tr
  obtain ⟨size,live⟩ := play_honest (cols A B C τ) [] cs ((Nat.zero_add _).trans len)
    (by rw [residual, total_rows A B C τ ok]; rfl)
  refine decide_eq_true ⟨size,live.trans ?_⟩
  rw [residual_final F (cols A B C τ) _ size, ← eqAt_exact]
  rfl

@[expose] def live (f : Columns W n) (p : RoundLog W) : Prop :=
  replay F gf192RingModel.zero p = residual F f p

instance (f : Columns W n) : DecidablePred (live f) :=
  fun p => inferInstanceAs (Decidable (replay F gf192RingModel.zero p = residual F f p))

/-- On a false table the initial equality can hold by a separation failure.
Otherwise a successful cubic transcript must have a dead-to-live transition. -/
@[expose] def bad (tr : RoundLog W) : Bool :=
  let f := cols A B C τ
  (decide (¬ rows A B C) && decide (total F f = gf192RingModel.zero)) ||
    decide (¬ NoRbrRoundFlip (live f) tr)

theorem check_sound (tr : RoundLog W) (hats : Words W)
    (ok : check τ tr hats = true)
    (auth : hats = atColumns F (cols A B C τ) (atPoint F tr)) :
    rows A B C ∨ bad A B C τ tr = true := by
  obtain ⟨len,eq⟩ := of_decide_eq_true ok
  have final : live (cols A B C τ) tr := by
    rw [live, residual_final F _ _ len, eq, auth, ← eqAt_exact]
    rfl
  by_cases valid : rows A B C
  · exact .inl valid
  right
  simp only [bad, valid, not_false_eq_true, decide_true, Bool.true_and,
    Bool.or_eq_true, decide_eq_true_eq]
  by_cases h : NoRbrRoundFlip (live (cols A B C τ)) tr
  · have start := live_nil_of_noRbrRoundFlip _ _ h final
    rw [live, residual] at start
    exact .inl start.symm
  · exact .inr h

private theorem flips_bound (f : Columns W n) (send : RoundLog W → Words W)
    (pool : List W) (nd : pool.Nodup) :
    ((coinDraws pool n).filter fun cs => decide (¬ NoRbrRoundFlip (live f) (play send cs))).length *
      pool.length ≤ 3*n * (coinDraws pool n).length := by
  rw [← sumConst 3 n]
  refine noRbrRoundFlip_violation_tapes_le n (fun _ => 3) (live f) send pool
    (fun p => decide (¬ NoRbrRoundFlip (live f) p)) (fun _ _ h => of_decide_eq_true h) ?_
  intro p lt dead test good
  refine agreement_le F gf192_cancel (decode_degree F (replay F gf192RingModel.zero p) (send p))
    (decode_degree F (residual F f p) (nextWords F f p)) ?_ _ (nd.filter _) ?_
  · intro eq
    exact dead ((decode_sum F _ (send p)).symm.trans (by rw [eq, decode_sum]))
  · intro x hx
    rw [true_next F f p lt (send p), ← replay_next]
    exact Decidable.of_not_not (good x (List.mem_filter.mp hx).2)

/-- A nonzero Boolean residual costs at most one separating root per
coordinate. Once τ is fixed, the sender may choose each cubic from the
whole public history, with at most three roots at every false prefix. -/
theorem bad_bound (wrong : ¬ rows A B C) (send : List W → RoundLog W → Words W)
    (pool : List W) (nd : pool.Nodup) :
    let tapes := coinDraws pool n
    let draws := drawPairs tapes tapes
    (draws.filter fun t => bad A B C (tauPoint F t.1) (play (send t.1) t.2)).length *
      pool.length ≤ 4*n * draws.length := by
  intro tapes draws
  let d : Table W n := fun x => gf192RingModel.ringSub (gf192RingModel.mul (A x) (B x)) (C x)
  have collapse (t : List W) :
      total F (cols A B C (tauPoint F t)) = mle F d (tauPoint F t) :=
    (mle_eq_cubeSum1 F _ _).symm
  rw [show 4*n = n + 3*n by omega]
  refine drawPairs_bound tapes tapes (fun t => decide (mle F d (tauPoint F t) = gf192RingModel.zero))
    (fun t => bad A B C (tauPoint F t.1) (play (send t.1) t.2)) pool.length n (3*n) ?_ ?_
  · apply Decidable.of_not_not
    intro failed
    apply wrong
    intro y
    have zero : d y = gf192RingModel.zero := Decidable.of_not_not fun nz =>
      failed (tau_separation_bound F gf192_cancel d ⟨y,nz⟩ pool nd)
    exact (gf192RingModel.neg_unique zero).trans (gf192RingModel.neg_neg _)
  · intro ts _ separated
    simp only [bad, collapse, separated, Bool.and_false, Bool.false_or]
    exact flips_bound _ _ _ nd

/-- The Boolean column X satisfies X² = X. The cubic still has a
nonzero terminal at α = 2. Replacing the output by zero breaks exactly
the high row, which separates at τ = 1 but disappears at τ = 0. -/
theorem one_row_witness :
    let X : Table W 1 := fun x => if x 0 then gf192RingModel.one else gf192RingModel.zero
    let Z : Table W 1 := fun _ => gf192RingModel.zero
    let one := fun _ : Fin 1 => gf192RingModel.one
    let zero := fun _ : Fin 1 => gf192RingModel.zero
    let f := cols X X X one
    let tr := play (nextWords F f) [⟨2,0,0⟩]
    rows X X X ∧ check one tr (atColumns F f (atPoint F tr)) = true ∧
      replay F gf192RingModel.zero tr ≠ gf192RingModel.zero ∧
      ¬ rows X X Z ∧ total F (cols X X Z one) = gf192RingModel.one ∧
      total F (cols X X Z zero) = gf192RingModel.zero := by
  intro X Z one zero f tr
  have good : rows X X X := by
    intro x
    dsimp only [X]
    split
    · exact gf192RingModel.one_mul _
    · exact gf192RingModel.zero_mul _
  have wrong : ¬ rows X X Z := by
    intro h
    have high := h (fun _ => true)
    change gf192RingModel.mul gf192RingModel.one gf192RingModel.one = gf192RingModel.zero at high
    rw [gf192RingModel.one_mul] at high
    exact (gf192_ne_zero_of_w0 (x := gf192RingModel.one) (by decide)) high
  refine ⟨good, check_complete X X X one good _ rfl, gf192_ne_zero_of_w0 ?_, wrong, ?_, ?_⟩
  · decide +kernel
  · simp only [total, cols, X, Z, cubeSum1, eqBasis, one, headFin, consFin,
      CommRingModel.ringSub, CommRingModel.eq1, gf192RingModel.neg_zero, gf192RingModel.add_zero,
      gf192RingModel.zero_mul, gf192RingModel.one_mul,
      gf192RingModel.add_right_neg, gf192RingModel.zero_add]
    exact gf192RingModel.one_mul gf192RingModel.one
  · simp only [total, cols, X, Z, cubeSum1, eqBasis, zero, headFin, consFin,
      CommRingModel.ringSub, CommRingModel.eq1, gf192RingModel.neg_zero, gf192RingModel.add_zero,
      gf192RingModel.zero_mul, gf192RingModel.one_mul]
    exact gf192RingModel.zero_mul gf192RingModel.zero

end Aurora.Proof.VirtualSpartanMosaic.Spartan
end
