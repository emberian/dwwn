module

public import Aurora.Exec.WhirSumcheck
public import Aurora.Exec.CircuitFS
import Aurora.Exec.CircuitField

set_option autoImplicit false

public section
namespace Aurora.Exec.Scaled384
open Aurora.Prelude Aurora.Exec.Scaled

/-- Append g₀ then g₂ to the framed transcript before squeezing the next
fold challenge. All six chaining words survive the stage transition. -/
@[expose] def scNext (seed : Digest384) (p : W × W) : Digest384 :=
  CircuitFS.step seed 0x53554348 (limbs p.1 ++ limbs p.2)

@[expose] def runSCFolded : Nat → Nat → Digest384 → Weights → Tab → Rounds × Tab :=
  Sumcheck.runSCFolded scNext CircuitFS.sample

@[expose] def runSC (k m : Nat) (seed : Digest384) (ws : Weights) (f : Tab) : Rounds :=
  (runSCFolded k m seed ws f).1

@[expose] def replaySC : Nat → Digest384 → Weights → W → Rounds →
    Option (Digest384 × Weights × W × List W) :=
  Sumcheck.replaySC scNext CircuitFS.sample

theorem runSC_length (k m : Nat) (seed : Digest384) (ws : Weights) (f : Tab) :
    (runSC k m seed ws f).length = k :=
  Sumcheck.runSC_length scNext CircuitFS.sample k m seed ws f

theorem replaySC_runSCFolded (k m : Nat) (seed : Digest384) (ws : Weights) (f : Tab) :
    ∃ (s : Digest384) (ws' : Weights) (rs : List W), rs.length = k ∧
      (runSCFolded k m seed ws f).2 = rs.foldl (fun g x => bind x g) f ∧
      replaySC k seed ws (total ws f) (runSCFolded k m seed ws f).1 =
        some (s, ws', total ws' (runSCFolded k m seed ws f).2, rs) :=
  Sumcheck.replaySC_runSCFolded scNext CircuitFS.sample k m seed ws f

theorem replaySC_runSC (k m : Nat) (seed : Digest384) (ws : Weights) (f : Tab) :
    ∃ (s : Digest384) (ws' : Weights) (rs : List W), rs.length = k ∧
      replaySC k seed ws (total ws f) (runSC k m seed ws f) =
        some (s, ws', total ws' (rs.foldl (fun g x => bind x g) f), rs) :=
  Sumcheck.replaySC_runSC scNext CircuitFS.sample k m seed ws f

theorem replaySC_lengths {k m : Nat} {seed s : Digest384} {ws ws' : Weights} {claim claim' : W}
    {msgs : Rounds} {rs : List W} (hw : ∀ t ∈ ws, t.2.length = m)
    (h : replaySC k seed ws claim msgs = some (s,ws',claim',rs)) :
    ∀ t ∈ ws', t.2.length = m-k :=
  Sumcheck.replaySC_lengths scNext CircuitFS.sample hw h

/-- On any accepted round sequence the state carried into the oracle
commitment includes every message. The point used to fold the old rows
contains exactly one challenge sampled *after* each corresponding pair. -/
theorem replaySC_trace {k : Nat} {seed s : Digest384} {ws ws' : Weights} {claim claim' : W}
    {msgs : Rounds} {rs : List W}
    (h : replaySC k seed ws claim msgs = some (s,ws',claim',rs)) :
    msgs.length = k ∧ s = msgs.foldl scNext seed ∧
      rs = ((msgs.scanl scNext seed).tail.map CircuitFS.sample) :=
  Sumcheck.replaySC_trace scNext CircuitFS.sample h

theorem replaySC_size {k : Nat} {seed : Digest384} {ws : Weights} {v : W} {msgs : Rounds}
    {out : Digest384 × Weights × W × List W} (run : replaySC k seed ws v msgs = some out) :
    msgs.length = k := by
  obtain ⟨s,w,c,rs⟩ := out
  exact (replaySC_trace run).1

/-- Run-time sparse evaluation, replay and the folded table agree with
the entire chronological transcript, for all inputs and chain values. -/
theorem honest_trace (k m : Nat) (seed : Digest384) (ws : Weights) (f : Tab) :
    let out := runSCFolded k m seed ws f
    let s := out.1.foldl scNext seed
    let rs := (out.1.scanl scNext seed).tail.map CircuitFS.sample
    out.1.length = k ∧ rs.length = k ∧
    out.2 = rs.foldl (fun g x => bind x g) f ∧
    ∃ ws', replaySC k seed ws (Gruen.fastTotal ws f) out.1 =
      some (s, ws', Gruen.fastTotal ws' out.2, rs) := by
  obtain ⟨s,w,rs,n,fold,ok⟩ := replaySC_runSCFolded k m seed ws f
  obtain ⟨len,st,coins⟩ := replaySC_trace ok
  subst s rs
  exact ⟨len,n,fold,w,by rw [Gruen.fastTotal_eq, Gruen.fastTotal_eq]; exact ok⟩

open Aurora.Exec.FieldsSoA

/-- A false claim first becomes true at the challenge squeezed *after*
absorbing the purported coefficients. The two quadratics have different
Boolean sums, yet agree at that challenge. Both the folded oracle and the
receiver state follow the actual prefix of the proof. -/
@[expose] def SumcheckHit : Digest384 → Weights → W → Tab → Rounds → Prop
  | _, _, _, _, [] => False
  | seed, ws, v, f, p :: rest =>
    let s := scNext seed p
    let r := CircuitFS.sample s
    let y := Gruen.eval gf192RingModel v p r
    v ≠ total ws f ∧
      (y = Gruen.eval gf192RingModel (total ws f) (Gruen.message ws f) r ∨
        SumcheckHit s (Gruen.advance r ws) y (Scaled.bind r f) rest)

/-- Successful replay preserves a false claim all the way to the final
folded table unless one of the sampled coins hits a quadratic equality. -/
theorem replay_false_or_hit {k : Nat} {seed s : Digest384} {ws w : Weights} {v x : W}
    {msgs : Rounds} {rs : List W} (f : Tab)
    (he : replaySC k seed ws v msgs = some (s,w,x,rs)) (bad : v ≠ total ws f) :
    x ≠ total w (rs.foldl (fun g r => Scaled.bind r g) f) ∨ SumcheckHit seed ws v f msgs := by
  induction k generalizing seed ws v msgs rs f with
  | zero =>
    cases msgs with
    | cons => cases he
    | nil =>
      simp only [replaySC, Sumcheck.replaySC, Option.some.injEq, Prod.mk.injEq] at he
      rw [← he.2.1, ← he.2.2.1, ← he.2.2.2]
      exact .inl bad
  | succ k ih =>
    cases msgs with
    | nil => cases he
    | cons p rest =>
      let r := CircuitFS.sample (scNext seed p)
      let y := Gruen.eval gf192RingModel v p r
      simp only [replaySC, Sumcheck.replaySC] at he
      obtain ⟨⟨s',w',x',rs'⟩,run,eq⟩ := Option.map_eq_some_iff.mp he
      simp only [Prod.mk.injEq] at eq
      obtain ⟨rfl,rfl,rfl,rfl⟩ := eq
      rw [SumcheckHit]
      by_cases hit : y = total (Gruen.advance r ws) (Scaled.bind r f)
      · exact .inr ⟨bad, .inl (hit.trans (Gruen.eval_message ws f r).symm)⟩
      · exact (ih (Scaled.bind r f) run hit).imp_right (fun h => ⟨bad, .inr h⟩)

open Aurora.Proof.JaggedRound (DegreeAtMost agreement_le)
open Aurora.Proof.FoldCore (reconstructG1 gruen_omit_g1_reconstruct_exact evalCubic_zero evalCubic_one)

private theorem gruen_degree {R : Type} (C : CommRingModel R) (s : R) (p : R × R) :
    DegreeAtMost C 2 (Gruen.eval C s p) := by
  let b := reconstructG1 C s p.1 p.2 C.zero
  refine ⟨p.1, fun x => C.add b (C.mul p.2 x), ⟨b, fun _ => p.2, fun _ _ => rfl,
    fun _ => rfl⟩, ?_⟩
  intro x
  dsimp only [Gruen.eval]
  rw [C.mul_comm x p.2, C.mul_comm x]

private theorem gruen_sum {R : Type} (C : CommRingModel R) (s : R) (p : R × R) :
    C.add (Gruen.eval C s p C.zero) (Gruen.eval C s p C.one) = s := by
  simpa only [Gruen.eval, C.zero_mul, C.one_mul, C.add_zero, evalCubic_zero, evalCubic_one]
    using gruen_omit_g1_reconstruct_exact C s p.1 p.2 C.zero

/-- For the fixed prefix and message at a false round there are at most
two distinct challenges witnessing the equality in `SumcheckHit`. -/
theorem sumcheck_hit_le (ws : Weights) (v : W) (f : Tab) (p : W × W)
    (bad : v ≠ total ws f) (coins : List W) (nd : coins.Nodup) :
    (coins.filter fun r => decide (Gruen.eval gf192RingModel v p r =
      Gruen.eval gf192RingModel (total ws f) (Gruen.message ws f) r)).length ≤ 2 := by
  apply agreement_le gf192RingModel Circuit384.gf192_cancel
    (gruen_degree _ v p) (gruen_degree _ (total ws f) (Gruen.message ws f)) _ _
    (nd.filter _) (fun _ h => of_decide_eq_true (List.mem_filter.mp h).2)
  intro he
  apply bad
  exact (gruen_sum gf192RingModel v p).symm.trans (by rw [he, gruen_sum])

/-- Sharpness in the concrete tower. With false claim 1+Z on the zero
polynomial, the pair (0,1) yields X(X+Z) with roots 0 and Z. The third
challenge 1 distinguishes the claims. Replay uses the actual post-message
sample independently of this three-element test set. -/
private theorem two_hits :
    ∃ (v : W) (ws : Weights) (f : Tab) (p : W × W) (coins : List W),
      v ≠ total ws f ∧ coins.Nodup ∧
      (coins.filter fun r => decide (Gruen.eval gf192RingModel v p r =
        Gruen.eval gf192RingModel (total ws f) (Gruen.message ws f) r)).length = 2 ∧
      let r := CircuitFS.sample (scNext default p)
      Gruen.eval gf192RingModel v p r ≠ total (Gruen.advance r ws) (Scaled.bind r f) ∨
        SumcheckHit default ws v f [p] := by
  let p : W × W := (gf192Zero, gf192One)
  let f : Tab := fun _ => gf192Zero
  let z : W := ⟨0,1,0⟩
  let v : W := gf192AddExec z gf192One
  let coins : List W := [gf192Zero, z, gf192One]
  have bad : v ≠ total [] f := by simp [v, total, gf192Zero, gf192One, z, gf192AddExec]
  have nd : coins.Nodup := by simp [coins, z, gf192Zero, gf192One]
  refine ⟨v, [], f, p, coins, bad, nd, Nat.le_antisymm
    (sumcheck_hit_le [] v f p bad coins nd) ?_, ?_⟩
  · let C := gf192RingModel
    have root (x : W) (hx : x = C.zero ∨ x = z) :
        Gruen.eval C v p x = Gruen.eval C (total [] f) (Gruen.message [] f) x := by
      have hz : reconstructG1 C v p.1 p.2 C.zero = z := by
        change C.add (C.add z C.one) (C.add (C.add C.zero C.zero) (C.add C.one C.zero)) = z
        rw [C.zero_add, C.zero_add, C.add_zero, C.add_assoc,
          show C.add C.one C.one = C.zero from C.add_left_neg C.one, C.add_zero]
      change C.add C.zero (C.mul x (C.add (reconstructG1 C v p.1 p.2 C.zero) (C.mul x C.one))) =
        C.add C.zero (C.mul x (C.add (reconstructG1 C C.zero C.zero C.zero C.zero) (C.mul x C.zero)))
      rw [hz, C.mul_one, C.mul_zero, C.add_zero,
        show reconstructG1 C C.zero C.zero C.zero C.zero = C.zero by
          change C.add C.zero (C.add (C.add C.zero C.zero) (C.add C.zero C.zero)) = C.zero
          simp only [C.zero_add]]
      rcases hx with rfl | rfl
      · rw [C.zero_mul, C.zero_mul]
      · rw [show C.add z z = C.zero from C.add_left_neg z]
    unfold coins
    rw [List.filter_cons, ite_eq_left (decide_eq_true (root gf192Zero (.inl rfl))),
      List.filter_cons, ite_eq_left (decide_eq_true (root z (.inr rfl)))]
    exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))
  · let r := CircuitFS.sample (scNext default p)
    exact replay_false_or_hit (k := 1) (msgs := [p]) (seed := default)
      (s := scNext default p) (rs := [r]) (x := Gruen.eval gf192RingModel v p r)
      (w := Gruen.advance r []) f rfl bad

end Aurora.Exec.Scaled384
