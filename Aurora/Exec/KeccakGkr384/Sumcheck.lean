module
/-
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Exec.CircuitTranscript
public import Aurora.Exec.CircuitField
public import Aurora.Exec.Horner
import all Aurora.Proof.ProvableCircuit

/-!
# One reverse Keccak layer

The public claim is the weighted sum of the round outputs. A cubic sumcheck
reduces it to three evaluations of the affine inputs to χ. The verifier binds
all three evaluations before drawing the scalar for their quadratic combination.
The layer proof contains no challenges. Its endpoint values are unmasked.
-/

set_option autoImplicit false
public section
namespace Aurora.Exec.KeccakGkr384

open Aurora.Prelude Aurora.Exec.FieldsSoA
open Aurora.Exec.Scaled (W)
open Aurora.Exec.Circuit384 (gf192_cancel sendRounds replayRounds nextRound tripleWords)
open Aurora.Proof.ProvableCircuit
open Aurora.Proof.MBP (mle consFin)
open Aurora.Proof.JaggedLayout (mle_eq_cubeSum1 cubeSum1)
open Aurora.Proof.JaggedRound (Table agreement_le mle_bindFirst)

variable {n : Nat}

structure LayerProof where
  messages : List (Words W)
  terminal : Words W
  deriving DecidableEq, Repr, Inhabited

structure LayerResult (n : Nat) where
  point : Fin n → W
  beta : W
  claim : W
  seed : Digest384

@[expose] def combine (b : W) (t : Words W) : W :=
  gf192RingModel.add t.1 (gf192RingModel.add (gf192RingModel.mul b t.2.1)
    (gf192RingModel.mul (gf192RingModel.mul b b) t.2.2))

@[expose] def layerResult (n : Nat) (seed : Digest384) (p : LayerProof) : LayerResult n :=
  let (s, tr) := replayRounds seed p.messages
  let next := CircuitFS.step s 0x4b474b52545249 (tripleWords p.terminal)
  let beta := CircuitFS.sample next
  ⟨atPoint gf192RingModel tr, beta, combine beta p.terminal, next⟩

@[expose] def plainPads : Pads W :=
  ⟨fun _ => (gf192RingModel.zero, gf192RingModel.zero, gf192RingModel.zero),
    (gf192RingModel.zero, gf192RingModel.zero, gf192RingModel.zero)⟩

@[expose] def proveLayer (seed : Digest384) (f : Columns W n) : LayerProof :=
  let ms := sendRounds plainPads n (0, ⟨n,f⟩) seed
  ⟨ms, atColumns gf192RingModel f (atPoint gf192RingModel (replayRounds seed ms).2)⟩

/-- The caller may compute the public weight evaluation from its factorization. -/
@[expose] def verifyLayerAt (n : Nat) (seed : Digest384) (claim : W)
    (p : LayerProof) (weightEval : W) : Bool :=
  decide (p.messages.length = n) &&
    decide (replay gf192RingModel claim (replayRounds seed p.messages).2 =
      gf192RingModel.mul weightEval (defect gf192RingModel p.terminal))

@[expose] def verifyLayer (seed : Digest384) (weight : Table W n)
    (claim : W) (p : LayerProof) : Bool :=
  verifyLayerAt n seed claim p (mle gf192RingModel weight (layerResult n seed p).point)

private theorem emit_plain (i : Nat) (f : Columns W (n+1)) :
    emitColumns gf192RingModel plainPads (i, ⟨n+1,f⟩) = honestWords gf192RingModel f := by
  simp only [emitColumns, plainPads, nextWords, plus, gf192RingModel.add_zero]

private theorem honest_replay (i : Nat) (seed : Digest384) (f : Columns W n) :
    let ms := sendRounds plainPads n (i, ⟨n,f⟩) seed
    let tr := (replayRounds seed ms).2
    replay gf192RingModel (total gf192RingModel f) tr = residual gf192RingModel f tr := by
  induction n generalizing i seed with
  | zero => rfl
  | succ n ih =>
    simp only [sendRounds, emit_plain, stepColumns, replayRounds, residual,
      replay, List.foldl_cons, decode_honest]
    exact ih _ _ _

private theorem replay_length (seed : Digest384) (ms : List (Words W)) :
    (replayRounds seed ms).2.length = ms.length := by
  rw [← List.length_map (f := Prod.fst), Circuit384.replay_messages]

theorem proveLayer_length (seed : Digest384) (f : Columns W n) :
    (proveLayer seed f).messages.length = n :=
  Circuit384.send_length _ _ _ _

theorem proveLayer_complete (seed : Digest384) (f : Columns W n) :
    let p := proveLayer seed f
    let r := layerResult n seed p
    verifyLayer seed f.w (total gf192RingModel f) p = true ∧
    r.claim = combine r.beta (atColumns gf192RingModel f r.point) := by
  intro p r
  have sz := proveLayer_length seed f
  have len : (replayRounds seed p.messages).2.length = n := (replay_length ..).trans sz
  refine ⟨Bool.and_eq_true_iff.mpr ⟨decide_eq_true sz, decide_eq_true ?_⟩, rfl⟩
  exact (honest_replay 0 seed f).trans (residual_final gf192RingModel f _ len)

/-! ## The exact checks that can turn a false claim into a true one -/

/-- The running sum differs at this prefix. After the already fixed message
and one new challenge it agrees with the true residual. -/
@[expose] def CubicFlip (f : Columns W n) (claim : W) (pre : RoundLog W)
    (msg : Words W) (x : W) : Prop :=
  pre.length < n ∧ replay gf192RingModel claim pre ≠ residual gf192RingModel f pre ∧
    replay gf192RingModel claim (pre ++ [(msg,x)]) = residual gf192RingModel f (pre ++ [(msg,x)])

theorem cubicFlip_le (f : Columns W n) (claim : W) (pre : RoundLog W)
    (msg : Words W) (xs : List W) (nd : xs.Nodup)
    (flip : ∀ x ∈ xs, CubicFlip f claim pre msg x) : xs.length ≤ 3 := by
  cases xs with
  | nil => exact Nat.zero_le _
  | cons x xs =>
    obtain ⟨lt, ne, _⟩ := flip x (.head _)
    apply agreement_le gf192RingModel gf192_cancel
      (decode_degree gf192RingModel (replay gf192RingModel claim pre) msg)
      (decode_degree gf192RingModel (residual gf192RingModel f pre) (nextWords gf192RingModel f pre)) _ _ nd
    · intro y hy
      rw [true_next gf192RingModel f pre lt msg, ← replay_next]
      exact (flip y hy).2.2
    · intro e
      exact ne ((decode_sum gf192RingModel _ msg).symm.trans (by rw [e, decode_sum]))

@[expose] def CombineFlip (v actual : Words W) (beta : W) : Prop :=
  v ≠ actual ∧ combine beta v = combine beta actual

/-- The quadratic bound is attained by two distinct terminal triples,
since the second and third coordinates have equal weights at 0 and 1. -/
theorem combineFlip_witness :
    CombineFlip (gf192Zero,gf192One,gf192Zero) (gf192Zero,gf192Zero,gf192One) gf192Zero ∧
    CombineFlip (gf192Zero,gf192One,gf192Zero) (gf192Zero,gf192Zero,gf192One) gf192One := by
  have ne : (gf192Zero,gf192One,gf192Zero) ≠ (gf192Zero,gf192Zero,gf192One) := by
    intro h
    have bad : (1 : UInt64) = 0 := congrArg (fun v : Words W => v.2.1.w0) h
    exact (by decide : (1 : UInt64) ≠ 0) bad
  have same (x : W) (hx : gf192RingModel.mul x x = x) :
      CombineFlip (gf192Zero,gf192One,gf192Zero) (gf192Zero,gf192Zero,gf192One) x := by
    refine ⟨ne,?_⟩
    simp only [combine,hx,gf192RingModel.add_comm (gf192RingModel.mul x gf192One)
      (gf192RingModel.mul x gf192Zero)]
  exact ⟨same _ (gf192RingModel.mul_zero _),same _ (gf192RingModel.mul_one _)⟩

private theorem as_horner (x : W) (v : Words W) :
    horner gf192RingModel x [v.1, v.2.1, v.2.2] = combine x v := by
  rw [horner, horner, horner, horner, gf192RingModel.mul_zero, gf192RingModel.add_zero,
    gf192RingModel.left_distrib, ← gf192RingModel.mul_assoc]
  rfl

theorem combineFlip_le (v actual : Words W) (xs : List W) (nd : xs.Nodup)
    (flip : ∀ x ∈ xs, CombineFlip v actual x) : xs.length ≤ 2 := by
  apply Nat.le_of_not_lt
  intro many
  have count : (xs.take 3).length = 3 := by rw [List.length_take, Nat.min_eq_left many]
  have coeff : [v.1, v.2.1, v.2.2] = [actual.1, actual.2.1, actual.2.2] := by
    refine horner_agreement_cancel gf192RingModel (xs.take 3) _ _ count.symm count.symm
      ((List.Pairwise.take (List.nodup_iff_pairwise_ne.mp nd)).imp ?_) ?_
    · intro r x ne a b he
      have nz : gf192RingModel.ringSub x r ≠ gf192RingModel.zero :=
        fun h => ne ((gf192RingModel.neg_unique h).trans (gf192RingModel.neg_neg r)).symm
      exact gf192_cancel _ _ _ nz
        ((gf192RingModel.mul_comm a _).trans (he.trans (gf192RingModel.mul_comm _ b)))
    · intro x hx
      rw [as_horner, as_horner]
      exact (flip x (List.mem_of_mem_take hx)).2
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos
    (Nat.lt_trans (by decide : 0 < 2) many))
  simp only [List.cons.injEq, and_true] at coeff
  exact (flip x hx).1 (Prod.ext coeff.1 (Prod.ext coeff.2.1 coeff.2.2))

/-- Every event is indexed by the actual replay, including the challenge
following the last three terminal evaluations. -/
@[expose] def LayerBad (seed : Digest384) (f : Columns W n) (claim : W)
    (p : LayerProof) : Prop :=
  let r := layerResult n seed p
  (∃ pre msg x rest, (replayRounds seed p.messages).2 = pre ++ (msg,x) :: rest ∧
    CubicFlip f claim pre msg x) ∨
  CombineFlip p.terminal (atColumns gf192RingModel f r.point) r.beta

private theorem recovered (f : Columns W n) (claim : W) (tr : RoundLog W)
    (len : tr.length = n) (dead : claim ≠ total gf192RingModel f)
    (live : replay gf192RingModel claim tr = residual gf192RingModel f tr) :
    ∃ pre msg x rest, tr = pre ++ (msg,x) :: rest ∧ CubicFlip f claim pre msg x := by
  have aux (pre rest : RoundLog W) (split : tr = pre ++ rest)
      (wrong : replay gf192RingModel claim pre ≠ residual gf192RingModel f pre) :
      ∃ q msg x tail, tr = q ++ (msg,x) :: tail ∧ CubicFlip f claim q msg x := by
    induction rest generalizing pre with
    | nil =>
      rw [List.append_nil] at split
      exact False.elim (wrong (split ▸ live))
    | cons z rest ih =>
      by_cases hit : replay gf192RingModel claim (pre ++ [z]) = residual gf192RingModel f (pre ++ [z])
      · rw [split, List.length_append, List.length_cons] at len
        exact ⟨pre, z.1, z.2, rest, split, by omega, wrong, hit⟩
      · apply ih (pre ++ [z]) _ hit
        rw [List.append_assoc]
        exact split
  exact aux [] tr rfl (by rw [residual]; exact dead)

theorem verifyLayer_sound (seed : Digest384) (f : Columns W n) (claim : W)
    (p : LayerProof) (ok : verifyLayer seed f.w claim p = true)
    (bad : claim ≠ total gf192RingModel f) :
    let r := layerResult n seed p
    LayerBad seed f claim p ∨ r.claim ≠ combine r.beta (atColumns gf192RingModel f r.point) := by
  intro r
  simp only [verifyLayer, verifyLayerAt, Bool.and_eq_true, decide_eq_true_eq] at ok
  by_cases right : p.terminal = atColumns gf192RingModel f r.point
  · have len := (replay_length seed p.messages).trans ok.1
    refine .inl (.inl (recovered f claim _ len bad ?_))
    rw [residual_final gf192RingModel f _ len, ok.2, right]
    rfl
  · by_cases eq : r.claim = combine r.beta (atColumns gf192RingModel f r.point)
    · exact .inl (.inr ⟨right,eq⟩)
    · exact .inr eq

/-- A nonzero claim with a nonconstant χ input and an actual cubic round. -/
theorem layer_witness (seed : Digest384) :
    ∃ f : Columns W 1, total gf192RingModel f = gf192One ∧
      (proveLayer seed f).messages.length = 1 ∧
      verifyLayer seed f.w gf192One (proveLayer seed f) = true := by
  let f : Columns W 1 :=
    ⟨fun _ => gf192RingModel.one, fun y => if y 0 then gf192RingModel.one else gf192RingModel.zero,
      fun _ => gf192RingModel.one, fun _ => gf192RingModel.zero⟩
  have one : total gf192RingModel f = gf192RingModel.one := by
    simp only [total, f, cubeSum1, consFin, Bool.false_eq_true, ↓reduceIte,
      CommRingModel.ringSub, gf192RingModel.mul_one, gf192RingModel.one_mul,
      gf192RingModel.neg_zero, gf192RingModel.add_zero, gf192RingModel.zero_add]
  have accepted := (proveLayer_complete seed f).1
  rw [one] at accepted
  exact ⟨f,one,proveLayer_length seed f,accepted⟩

/-! ## Native array fold

Keep the last three entries when sending the last cubic. This avoids
evaluating the three original tables again at the final point. -/

@[expose] def sendLayerArray : (m : Nat) → Digest384 → ColumnArrays W → LayerProof
  | 0, _, a => ⟨[], (a.l.getD 0 gf192Zero, a.r.getD 0 gf192Zero, a.o.getD 0 gf192Zero)⟩
  | m+1, seed, a =>
    let msg := honestWordsArray gf192RingModel m a
    let next := nextRound seed msg
    let rest := sendLayerArray m next (bindColsArray gf192RingModel m a (CircuitFS.sample next))
    ⟨msg :: rest.messages, rest.terminal⟩

private theorem sendLayerArray_eq (n i : Nat) (seed : Digest384) (a : ColumnArrays W) :
    let f := ColumnArrays.view gf192RingModel n a
    let ms := sendRounds plainPads n (i, ⟨n,f⟩) seed
    sendLayerArray n seed a =
      ⟨ms, atColumns gf192RingModel f (atPoint gf192RingModel (replayRounds seed ms).2)⟩ := by
  induction n generalizing i seed a with
  | zero =>
    simp only [sendLayerArray, sendRounds, atColumns, mle_eq_cubeSum1, cubeSum1,
      Aurora.Proof.MBP.eqBasis, gf192RingModel.one_mul]
    rfl
  | succ n ih =>
    simp only [sendLayerArray, ih (i+1), view_bindColsArray, honestWordsArray_eq, sendRounds,
      emit_plain, stepColumns, replayRounds, atPoint, List.map_cons, tauPoint,
      atColumns, bindCols, mle_bindFirst]

@[expose] def proveLayerArray (seed : Digest384) (f : Columns W n) : LayerProof :=
  sendLayerArray n seed (ColumnArrays.pack f)

@[csimp] theorem proveLayer_csimp : @proveLayer = @proveLayerArray := by
  funext n seed f
  rw [proveLayerArray, sendLayerArray_eq n 0, ColumnArrays.view_pack]
  rfl

end Aurora.Exec.KeccakGkr384
end
