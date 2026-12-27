module

public import Aurora.Exec.KeccakGkr384.Layers
public import Aurora.Exec.KeccakGkr384.Finish
public import Aurora.Exec.KeccakGkr384.Bridge

/-!
# Keccak-f[1600] as a 24-layer reduction to two bit evaluations

The verifier receives a statement digest, the Stage-0 root, a batch
dimension and the transcript. Its result is a pair of obligations on the
same packed table. A successful reduction still requires authentication
of both obligations. This transcript contains unmasked field evaluations.
-/

set_option autoImplicit false
set_option backward.match.sparseCases false
public section
namespace Aurora.Exec.KeccakGkr384
open Aurora.Prelude Aurora.Exec.FieldsSoA
open Aurora.Exec.Scaled (W)
open Aurora.Proof.MBP Aurora.Proof.JaggedLayout Aurora.Proof.ProvableCircuit
open Aurora.Proof.PresSquares (coinDraws)
open Aurora.Proof.JaggedRound (cube_add)
open Aurora.Target.ChainPackage.KeccakSchedule

local notation "F" => gf192RingModel
variable {p : Nat}

/-- One record contains 25 input lanes followed immediately by 25 output
lanes. There is no committed state between the two. -/
abbrev Records (p : Nat) := Cube p → Array W

@[expose] def records (x y : Batch p) : Records p := fun j => pack (x j) (y j)

@[expose] def boundaryBit (t : Records p) (out : Bool) (j : Cube p) (i : Nat) : W :=
  if i < 1600 then packedBit (t j) ((if out then 1600 else 0) + i) else gf192Zero

theorem boundaryBit_exact (x y : Batch p) (out : Bool) (j : Cube p) (i : Nat) :
    boundaryBit (records x y) out j i = stateBit (if out then y j else x j) i := by
  by_cases hi : i < 1600
  · rw [boundaryBit, ite_eq_left hi, records, stateBit, dite_eq_left hi]
    cases out
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add, packedBit_input _ _ _ hi]
      rfl
    · simp only [↓reduceIte, packedBit_output _ _ _ hi]
      rfl
  · rw [boundaryBit, ite_eq_right hi, stateBit_pad _ _ (Nat.le_of_not_lt hi)]

@[expose] def bitEval (t : Records p) (out : Bool) (q : Point p) (u : Point 11) : W :=
  cubeSum1 F fun j => (F).mul (eqBasis F q j) (cubeSum1 F fun i =>
    (F).mul (eqBasis F u i) (boundaryBit t out j (cubeIndex i)))

theorem bitEval_exact (x y : Batch p) (out : Bool) (q : Point p) (u : Point 11) :
    bitEval (records x y) out q u =
      Weights.eval ⟨q,eqBasis F u⟩ (if out then y else x) := by
  cases out <;> simp only [bitEval, boundaryBit_exact, Weights.eval, Bool.false_eq_true, ↓reduceIte]

structure Requests (p : Nat) where
  output : W
  perm : Point p
  bit : Point 11
  input : W
  seed : Digest384

@[expose] def Requests.TrueOn (req : Requests p) (st root : Digest384) (t : Records p) : Prop :=
  let q := outputPoint p st root
  req.output = bitEval t true (instances (n := 11) q) (positions (p := p) q) ∧
  req.input = bitEval t false req.perm req.bit

@[expose] def requests (π : Proof) (c : Claim p) : Requests p :=
  ⟨π.output, c.weights.perm, finishPoint c π.finish, π.finish.terminal.1,
    (layerResult 11 c.seed π.finish).seed⟩

@[expose] def proveKeccakGkr384 (st root : Digest384) (x y : Batch p) : Proof :=
  let v := (outputWeights p st root).eval y
  let run := sendLayers x roundConstants.reverse (initial p st root v)
  ⟨v, run.1, proveLayer run.2.seed (finishColumns run.2 x)⟩

@[expose] def reduceProof (p : Nat) (st root : Digest384) (π : Proof) :
    Option (Requests p) := do
  let c ← checkLayers roundConstants.reverse (initial p st root π.output) π.layers
  if finishCheck c π.finish then some (requests π c) else none

/-- An accepted byte frame returns the exact openings to authenticate. -/
@[expose] def verifyKeccakGkr384 (p : Nat) (st root : Digest384) (bs : ByteArray) :
    Option (Requests p) :=
  (decodeProof p st root bs).bind (reduceProof p st root)

theorem prove_shape (st root : Digest384) (x y : Batch p) :
    (proveKeccakGkr384 st root x y).Shape p := by
  let c := initial p st root ((outputWeights p st root).eval y)
  obtain ⟨len,shape⟩ := send_shape x roundConstants.reverse c
  exact ⟨len.trans (List.length_reverse.trans (by rfl)), shape, proveLayer_length ..⟩

private theorem reduce_iff (st root : Digest384) (π : Proof) (req : Requests p) :
    reduceProof p st root π = some req ↔
      ∃ c, checkLayers roundConstants.reverse (initial p st root π.output) π.layers = some c ∧
        finishCheck c π.finish = true ∧ requests π c = req := by
  unfold reduceProof
  cases e : checkLayers roundConstants.reverse (initial p st root π.output) π.layers with
  | none => simp
  | some c => cases f : finishCheck c π.finish <;> simp [f]

private theorem complete_run (st root : Digest384) (x y : Batch p)
    (ms : List LayerProof) (c : Claim p)
    (ok : checkLayers roundConstants.reverse
      (initial p st root ((outputWeights p st root).eval y)) ms = some c)
    (live : c.Valid x) :
    let π : Proof := ⟨(outputWeights p st root).eval y, ms, proveLayer c.seed (finishColumns c x)⟩
    ∃ req, reduceProof p st root π = some req ∧ req.TrueOn st root (records x y) := by
  intro π
  obtain ⟨checked,opened⟩ := finish_complete c x live
  refine ⟨requests π c, (reduce_iff ..).mpr ⟨c,ok,checked,rfl⟩,?_⟩
  simp only [Requests.TrueOn, requests, bitEval_exact, Bool.false_eq_true, ↓reduceIte]
  exact ⟨rfl,opened⟩

theorem proveKeccakGkr384_complete (st root : Digest384) (x y : Batch p)
    (honest : ∀ j, y j = keccakF1600 (x j)) :
    let π := proveKeccakGkr384 st root x y
    let bs := encodeProof st root π
    bs.size = proofBytes p ∧ ∃ req, verifyKeccakGkr384 p st root bs = some req ∧
      req.TrueOn st root (records x y) := by
  intro π bs
  let v := (outputWeights p st root).eval y
  let c := initial p st root v
  let run := sendLayers x roundConstants.reverse c
  have h : c.Valid (prefixState roundConstants.reverse x) := by
    rw [prefix_full, ← funext honest]
    rfl
  obtain ⟨ok,live⟩ := send_complete x roundConstants.reverse c h
  have shape := prove_shape st root x y
  refine ⟨encodeProof_size p st root π shape, ?_⟩
  unfold verifyKeccakGkr384
  rw [show decodeProof p st root bs = some π from decodeProof_encodeProof p st root π shape,
    Option.bind_some]
  exact complete_run st root x y run.1 run.2 ok live

@[expose] def difference (s t : Batch p) (y : Cube (11+p)) : W :=
  gf192RingModel.add (stateTable s y) (stateTable t y)

private theorem cancel_eq (a b : W) (h : gf192RingModel.add a b = gf192RingModel.zero) : a = b :=
  gf192RingModel.neg_unique h

private theorem difference_live (s t : Batch p) (ne : ∃ j, s j ≠ t j) :
    ∃ y, difference s t y ≠ gf192RingModel.zero := by
  obtain ⟨j,ne⟩ := ne
  by_cases found : ∃ y, difference s t y ≠ gf192RingModel.zero
  · exact found
  exfalso
  apply ne
  apply stateBit_ext
  intro i hi
  obtain ⟨y, rfl⟩ := cubeIndex_surjective (m := 11) i hi
  have h : difference s t (joinPoint j y) = gf192RingModel.zero :=
    Decidable.not_not.mp fun h => found ⟨_,h⟩
  simp only [difference, stateTable, instances_join, positions_join] at h
  exact cancel_eq _ _ h

/-- The two committed output tables differ, but their evaluations at
the output point coincide. -/
@[expose] def OutputFlip (s t : Batch p) (q : Point (11+p)) : Prop :=
  (∃ y, difference s t y ≠ gf192RingModel.zero) ∧
    mle F (difference s t) q = gf192RingModel.zero

theorem output_flip_bound (s t : Batch p) (ne : ∃ j, s j ≠ t j)
    (coins : List W) (nd : coins.Nodup) :
    ((coinDraws coins (11+p)).filter (fun cs =>
      decide (mle F (difference s t) (tauPoint F cs) = gf192RingModel.zero))).length *
        coins.length ≤ (11+p) * (coinDraws coins (11+p)).length :=
  tau_separation_bound F Circuit384.gf192_cancel _ (difference_live s t ne) _ nd

private theorem output_flip (s t : Batch p) (ne : ∃ j, s j ≠ t j) (q : Point (11+p))
    (eq : mle F (stateTable s) q = mle F (stateTable t) q) : OutputFlip s t q := by
  refine ⟨difference_live s t ne,?_⟩
  rw [mle_eq_cubeSum1, mle_eq_cubeSum1] at eq
  simp only [difference, mle_eq_cubeSum1, gf192RingModel.left_distrib, cube_add, eq]
  exact gf192RingModel.add_right_neg _

/-- A failure of the straight-line reduction points into the decoded
transcript. The last case is the eleven-coordinate input reduction. -/
@[expose] def ReductionFlip (st root : Digest384) (bs : ByteArray) (x y : Batch p) : Prop :=
  ∃ π c, decodeProof p st root bs = some π ∧
    checkLayers roundConstants.reverse (initial p st root π.output) π.layers = some c ∧
    finishCheck c π.finish = true ∧
    (OutputFlip y (fun j => keccakF1600 (x j)) (outputPoint p st root) ∨
      RoundFlip x roundConstants.reverse (initial p st root π.output) π.layers ∨
      LayerBad c.seed (finishColumns c x) c.value π.finish)

theorem verifyKeccakGkr384_sound (st root : Digest384) (bs : ByteArray) (x y : Batch p)
    (req : Requests p) (ok : verifyKeccakGkr384 p st root bs = some req)
    (wrong : ∃ j, y j ≠ keccakF1600 (x j)) :
    ¬ req.TrueOn st root (records x y) ∨ ReductionFlip st root bs x y := by
  obtain ⟨π,dec,acc⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨c,run,last,rfl⟩ := (reduce_iff _ _ _ _).mp acc
  by_cases opened : (requests π c).TrueOn st root (records x y)
  · refine .inr ⟨π,c,dec,run,last,?_⟩
    simp only [Requests.TrueOn, requests, bitEval_exact, Bool.false_eq_true, ↓reduceIte] at opened
    by_cases live : (initial p st root π.output).Valid (prefixState roundConstants.reverse x)
    · have eq : π.output = (outputWeights p st root).eval y := opened.1
      rw [prefix_full] at live
      change π.output = (outputWeights p st root).eval (fun j => keccakF1600 (x j)) at live
      rw [output_eval] at eq live
      exact .inl (output_flip _ _ wrong _ (eq.symm.trans live))
    rcases check_sound x _ _ c _ run live with flip | bad
    · exact .inr (.inl flip)
    exact .inr (.inr ((finish_sound c x π.finish last bad).resolve_right fun h => h opened.2))
  · exact .inl opened

theorem verifyKeccakGkr384_binding {q : Nat} {st root st' root' : Digest384}
    {bs : ByteArray} {a : Requests p} {b : Requests q}
    (ok : verifyKeccakGkr384 p st root bs = some a)
    (other : verifyKeccakGkr384 q st' root' bs = some b) :
    p = q ∧ st = st' ∧ root = root' := by
  obtain ⟨_,ha,_⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,hb,_⟩ := Option.bind_eq_some_iff.mp other
  obtain ⟨hp,hs,hr,_⟩ := decodeProof_unique ha hb
  exact ⟨hp,hs,hr⟩

/-- For example the two permutations can have different input states,
and acceptance includes both the decoded input and the decoded output. -/
theorem honest_pair (st root : Digest384) (a b : KState) :
    let x : Batch 1 := fun j => if j 0 then a else b
    let y := fun j => keccakF1600 (x j)
    ∃ bs req, bs.size = proofBytes 1 ∧ verifyKeccakGkr384 1 st root bs = some req ∧
      req.TrueOn st root (records x y) := by
  intro x y
  obtain ⟨sz,req,h,t⟩ := proveKeccakGkr384_complete st root x y (fun _ => rfl)
  exact ⟨_,req,sz,h,t⟩

end Aurora.Exec.KeccakGkr384
end
