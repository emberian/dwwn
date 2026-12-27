module
/-
Copyright (c) 2026. Released under the GNU Affero General Public License v3.0.
-/
public import Aurora.Proof.SpartanStatement
public import Aurora.Proof.SpartanOuter
public import Aurora.Proof.SpartanBatch
public import Aurora.Proof.DrawPairs
public import Aurora.Proof.PresSquares.Sampling

/-!
# Public coins for a Spartan leaf

The strategy fixes the three evaluations before η. The inner sender can
observe η and the outer transcript. Neither sumcheck sender observes its
current challenge. Opening bytes can depend on the completed transcript.
-/

set_option autoImplicit false
public section

namespace Aurora.Proof.VirtualSpartanMosaic.Spartan

open Aurora.Exec.FieldsSoA (GF192Word gf192RingModel)
open Aurora.Exec.Circuit384 (gf192_cancel)
open Aurora.Proof.ProvableCircuit Aurora.Proof.MosaicHolography
open Aurora.Proof.JaggedRound Aurora.Proof.PresSquares

local notation "W" => GF192Word
local notation "F" => gf192RingModel

variable {n : Nat} {L : MosaicSubcubeLayout}

structure LeafStrategy (n : Nat) where
  outer : List W → RoundLog W → Words W
  hats : List W → RoundLog W → Words W
  inner : List W → RoundLog W → W → Transcript W → W × W
  opening : List W → RoundLog W → W → Transcript W → ByteArray
  ports : List W → RoundLog W → W → Transcript W → List ByteArray

abbrev LeafTape := (List W × List W) × W × List W

/-- The inner receiver includes two value-only messages with unused coins. -/
@[expose] def draws (pool : List W) (n ambient : Nat) : List LeafTape :=
  drawPairs (drawPairs (coinDraws pool n) (coinDraws pool n))
    (drawPairs pool (coinDraws pool (n + 1 + (ambient + (n+n+1)))))

@[expose] def tapeLength (n ambient : Nat) := 5*n + ambient + 3

theorem length_draws (pool : List W) (n ambient : Nat) :
    (draws pool n ambient).length = pool.length ^ tapeLength n ambient := by
  simp only [draws, tapeLength, length_drawPairs, coinDraws_card]
  rw [← Nat.pow_add, ← Nat.pow_succ', ← Nat.pow_add]
  congr 1
  omega

@[expose] def playLeaf (strategy : LeafStrategy n) (t : LeafTape) : LeafTrace n :=
  let ts := t.1.1
  let p := play (strategy.outer ts) t.1.2
  let eta := t.2.1
  let q := play (strategy.inner ts p eta) t.2.2
  ⟨tauPoint F ts, p, strategy.hats ts p, eta, q,
    strategy.opening ts p eta q, strategy.ports ts p eta q⟩

/-- Three possible algebraic failures in transcript order. Authentication of
the packed opening and public coordinates is separate. -/
@[expose] def leafBad (s : LeafStatement L n) (tables : Tables W) (M : Matrix W n)
    (r : LeafTrace n) : Prop :=
  let alpha := atPoint F (m := n) r.tr
  let v := evalTriple s.segA s.segB s.segC tables M alpha
  let d := combine s.segA s.segB s.segC r.eta
  bad (derived F s.segA tables M) (derived F s.segB tables M) (derived F s.segC tables M)
      r.tau r.tr = true ∨
    (v ≠ r.hats ∧ mix v r.eta = mix r.hats r.eta) ∨
    ¬ NoRbrRoundFlip ((virtualSpartan_rbrGhost F gf192_cancel d alpha tables M).Live
      (mix r.hats r.eta)) r.inner

private theorem inner_bound (d : VirtualDerivedSegment W L n) (alpha : Fin n → W)
    (tables : Tables W) (M : Matrix W n) (v : W) (send : Transcript W → W × W)
    (pool : List W) (nd : pool.Nodup) (test : List W → Bool)
    (covers : ∀ cs ∈ coinDraws pool (reduceVirtualToMosaicAndHolo F d alpha).N, test cs = true →
      ¬ NoRbrRoundFlip ((virtualSpartan_rbrGhost F gf192_cancel d alpha tables M).Live v)
        (play send cs)) :
    let tapes := coinDraws pool (reduceVirtualToMosaicAndHolo F d alpha).N
    (tapes.filter test).length * pool.length ≤ 2 * (n + L.ambientVars + (n+n)) * tapes.length := by
  intro tapes
  let g := virtualSpartan_rbrGhost F gf192_cancel d alpha tables M
  let viol := fun tr : Transcript W =>
    decide (play send (tr.map Prod.snd) = tr ∧ tr.map Prod.snd ∈ tapes) && test (tr.map Prod.snd)
  have h : ∀ tr, tr.length = (reduceVirtualToMosaicAndHolo F d alpha).N →
      viol tr = true → ¬ NoRbrRoundFlip (g.Live v) tr := by
    intro tr _ hv
    obtain ⟨ok, passing⟩ := Bool.and_eq_true_iff.mp hv
    obtain ⟨replayed, mem⟩ := of_decide_eq_true ok
    exact replayed ▸ covers _ mem passing
  have bound := rbrGhost_flip_tapes_le g v send pool nd viol h
  rw [← virtualSpartan_sumBadCard F gf192_cancel d alpha tables M]
  refine Nat.le_trans (Nat.mul_le_mul_right pool.length ?_) bound
  rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
  apply List.countP_mono_left
  intro cs mem passed
  have coins : (play send cs).map Prod.snd = cs := playFrom_coins send [] cs
  dsimp only [viol]
  rw [coins]
  exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true ⟨rfl,mem⟩,passed⟩

private theorem mix_filter (v h : Words W) (pool : List W) (nd : pool.Nodup) :
    (pool.filter fun eta => decide (v ≠ h ∧ mix v eta = mix h eta)).length ≤ 2 := by
  by_cases eq : v = h
  · rw [List.filter_eq_nil_iff.mpr (by
      intro eta _ h
      exact (of_decide_eq_true h).1 eq)]
    exact Nat.zero_le _
  · refine Nat.le_trans ?_ (mix_bound v h eq pool nd)
    rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
    apply List.countP_mono_left
    exact fun _ _ h => decide_eq_true (of_decide_eq_true h).2

/-- The quadratic allowance is attained. At zero and one the mixed values
agree, even though the last two coordinates of the triples differ. -/
theorem mix_two_roots :
    let z := gf192RingModel.zero
    let o := gf192RingModel.one
    let u : Words W := (z,z,z)
    let v : Words W := (z,o,o)
    let pool := [z,o,(⟨2,0,0⟩ : W)]
    u ≠ v ∧ (pool.filter fun eta => decide (mix u eta = mix v eta)) = [z,o] := by
  intro z o u v pool
  have ne : u ≠ v := by
    intro h
    exact gf192_ne_zero_of_w0 (x := o) (by decide) (congrArg (fun a : Words W => a.2.1) h.symm)
  have hz : mix u z = mix v z := by
    simp only [mix,u,v,z,gf192RingModel.zero_mul]
  have ho : mix u o = mix v o := by
    have twice : gf192RingModel.add o o = z := gf192RingModel.add_left_neg _
    simp only [mix,u,v,o,z,gf192RingModel.one_mul,gf192RingModel.add_zero,gf192RingModel.zero_add]
    exact twice.symm
  have nd : pool.Nodup := by
    unfold pool
    rw [List.nodup_cons, List.mem_cons, List.mem_singleton, not_or,
      List.nodup_cons, List.mem_singleton]
    exact ⟨⟨fun e => (show (0 : UInt64) ≠ 1 by decide) (congrArg GF192Word.w0 e),
      fun e => (show (0 : UInt64) ≠ 2 by decide) (congrArg GF192Word.w0 e)⟩,
      fun e => (show (1 : UInt64) ≠ 2 by decide) (congrArg GF192Word.w0 e),
      by simp⟩
  have count := mix_bound u v ne pool nd
  have e : (pool.filter fun eta => decide (mix u eta = mix v eta)) =
      z :: o :: ([(⟨2,0,0⟩ : W)].filter fun eta => decide (mix u eta = mix v eta)) := by
    unfold pool
    rw [List.filter_cons_of_pos (by exact decide_eq_true hz),
      List.filter_cons_of_pos (by exact decide_eq_true ho)]
  rw [e, List.length_cons, List.length_cons] at count
  rw [e, List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero (Nat.le_of_succ_le_succ
    (Nat.le_of_succ_le_succ count)))]
  exact ⟨ne,rfl⟩

/-- Count any test supported on the algebraic events of a false leaf.
The scalar batch costs two since the mixed claim is quadratic in η. Both
value-only receiver messages cost zero by the exact inner degree sum. -/
theorem leafBad_bound (s : LeafStatement L n) (tables : Tables W) (M : Matrix W n)
    (wrong : ¬ rows (derived F s.segA tables M) (derived F s.segB tables M)
      (derived F s.segC tables M))
    (strategy : LeafStrategy n) (pool : List W) (nd : pool.Nodup) (test : LeafTape → Bool)
    (covers : ∀ t ∈ draws pool n L.ambientVars, test t = true →
      leafBad s tables M (playLeaf strategy t)) :
    let d := draws pool n L.ambientVars
    (d.filter test).length * pool.length ≤
      (4*n + 2 + 2*(n + L.ambientVars + (n+n))) * d.length := by
  intro d
  rw [Nat.add_assoc (4*n) 2]
  let xs := drawPairs (coinDraws pool n) (coinDraws pool n)
  let ys := coinDraws pool (n + 1 + (L.ambientVars + (n+n+1)))
  let first := fun x : List W × List W =>
    bad (derived F s.segA tables M) (derived F s.segB tables M) (derived F s.segC tables M)
      (tauPoint F x.1) (play (strategy.outer x.1) x.2)
  refine drawPairs_bound xs (drawPairs pool ys) first test _ _ _
    (bad_bound _ _ _ wrong strategy.outer pool nd) ?_
  intro x hx separated
  let p := play (strategy.outer x.1) x.2
  let v := evalTriple s.segA s.segB s.segC tables M (atPoint F p)
  let h := strategy.hats x.1 p
  let cancel := fun eta => decide (v ≠ h ∧ mix v eta = mix h eta)
  refine drawPairs_bound pool ys cancel (fun y => test (x,y)) _ _ _
    (Nat.mul_le_mul_right _ (mix_filter v h pool nd)) ?_
  intro eta he distinct
  refine inner_bound (combine s.segA s.segB s.segC eta) (atPoint F p) tables M
    (mix h eta) (strategy.inner x.1 p eta) pool nd (fun cs => test (x,eta,cs)) ?_
  intro cs hc passed
  have mem : (x,eta,cs) ∈ draws pool n L.ambientVars :=
    mem_drawPairs.mpr ⟨hx, mem_drawPairs.mpr ⟨he,hc⟩⟩
  rcases covers _ mem passed with outer | collision | flip
  · exact False.elim (Bool.false_ne_true (separated.symm.trans outer))
  · exact False.elim ((of_decide_eq_false distinct) collision)
  · exact flip

end Aurora.Proof.VirtualSpartanMosaic.Spartan

end
