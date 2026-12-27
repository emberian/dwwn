module

public import Aurora.Exec.KeccakGkr384.Batch
public import Aurora.Exec.KeccakGkr384.Round
public import Aurora.Exec.KeccakGkr384.Sumcheck
public import Aurora.Exec.KeccakGkr384.FastScatter

/-!
One reverse layer. The output of χ, including the round constant, is
the defect of three affine forms. Their combined opening pulls back
through θ, ρ and π once on the 2048-position cube. The affine constant
is subtracted from the next claim, including the complement in χ.
-/

set_option autoImplicit false
public section
namespace Aurora.Exec.KeccakGkr384
open Aurora.Prelude Aurora.Exec.FieldsSoA
open Aurora.Exec.Scaled (W)
open Aurora.Proof.MBP Aurora.Proof.JaggedLayout Aurora.Proof.ProvableCircuit
open Aurora.Proof.JaggedRound (cube_add)

local notation "F" => gf192RingModel
variable {p n : Nat}

structure Weights (p : Nat) (n : Nat := 11) where
  perm : Point p
  bit : Cube n → W

@[expose] def Weights.table (w : Weights p n) (y : Cube (n+p)) : W :=
  gf192RingModel.mul (eqBasis F w.perm (instances (n := n) y)) (w.bit (positions (p := p) y))

@[expose] def Weights.eval (w : Weights p n) (s : Batch p) : W :=
  cubeSum1 F fun j => gf192RingModel.mul (eqBasis F w.perm j)
    (cubeSum1 F fun i => gf192RingModel.mul (w.bit i) (stateBit (s j) (cubeIndex i)))

@[expose] def stateTable (s : Batch p) (y : Cube (11+p)) : W :=
  stateBit (s (instances (n := 11) y)) (cubeIndex (positions (p := p) y : Cube 11))

theorem Weights.eval_table (w : Weights p) (s : Batch p) :
    w.eval s = cubeSum1 F (fun y => gf192RingModel.mul (w.table y) (stateTable s y)) := by
  simp only [Weights.eval, Weights.table, stateTable, mul_cubeSum1, gf192RingModel.mul_assoc]
  exact (cube_blocks F (fun j i => gf192RingModel.mul (eqBasis F w.perm j)
    (gf192RingModel.mul (w.bit i) (stateBit (s j) (cubeIndex i))))).symm

@[expose] def roundCells (rc : UInt64) (s : Batch p) (y : Cube (n+p)) : Words W :=
  roundEval (s (instances (n := n) y)) rc (cubeIndex (positions (p := p) y : Cube n))

@[expose] def roundColumns (rc : UInt64) (s : Batch p) (w : Weights p n) :
    Columns W (n+p) :=
  let a := roundCells rc s
  ⟨w.table, fun y => (a y).1, fun y => (a y).2.1, fun y => (a y).2.2⟩

private theorem total_triples (w : Cube n → W) (a : Cube n → Words W) :
    total F ⟨w,fun y => (a y).1,fun y => (a y).2.1,fun y => (a y).2.2⟩ =
      cubeSum1 F (fun y => gf192RingModel.mul (w y) (defect F (a y))) := rfl

theorem round_total (rc : UInt64) (s : Batch p) (w : Weights p) :
    total F (roundColumns rc s w) = w.eval (fun j => roundS (s j) rc) := by
  rw [Weights.eval_table, roundColumns, total_triples w.table (roundCells rc s)]
  simp only [roundCells, roundEval_eq, roundRow_exact, stateTable]

private theorem scale_inside (a b c : W) : gf192RingModel.mul a (gf192RingModel.mul b c) = gf192RingModel.mul b (gf192RingModel.mul a c) := by
  rw [← gf192RingModel.mul_assoc, gf192RingModel.mul_comm a, gf192RingModel.mul_assoc]

private theorem combine_mle (a : Cube n → Words W) (q : Point n) (b : W) :
    combine b (mle F (fun y => (a y).1) q, mle F (fun y => (a y).2.1) q,
      mle F (fun y => (a y).2.2) q) = mle F (fun y => combine b (a y)) q := by
  simp only [combine, mle_eq_cubeSum1, mul_cubeSum1, gf192RingModel.left_distrib, cube_add,
    scale_inside (eqBasis F q _) b, scale_inside (eqBasis F q _) (gf192RingModel.mul b b)]

@[expose] def pull (rc : UInt64) (q : Point (n+p)) (b : W) : W × Weights p n :=
  let a := roundTranspose rc (positions (p := p) q) b
  (a.1, ⟨instances (n := n) q, a.2⟩)

private theorem single_pull (rc : UInt64) (s : KState) (u : Point n) (b : W)
    (hn : 1600 ≤ 2^n) :
    mle F (fun i => combine b (roundEval s rc (cubeIndex i))) u =
      gf192RingModel.add (roundTranspose rc u b).1 (cubeSum1 F fun i =>
        gf192RingModel.mul ((roundTranspose rc u b).2 i) (stateBit s (cubeIndex i))) := by
  rw [mle_eq_cubeSum1, roundTranspose_eq]
  simp only [roundEval_eq, combine]
  exact transpose_exact (roundRow rc) u b (stateBit s) fun i hi =>
    stateBit_pad _ i (Nat.le_trans hn hi)

private theorem pull_blocks (rc : UInt64) (s : Batch p) (q : Point (n+p)) (b : W)
    (hn : 1600 ≤ 2^n) :
    let u := positions (p := p) q
    let a := roundTranspose rc u b
    mle F (fun y => combine b (roundEval (s (instances (n := n) y)) rc
      (cubeIndex (positions (p := p) y)))) q =
      gf192RingModel.add a.1 (cubeSum1 F fun j => gf192RingModel.mul
        (eqBasis F (instances (n := n) q) j)
        (cubeSum1 F fun i => gf192RingModel.mul (a.2 i) (stateBit (s j) (cubeIndex i)))) := by
  intro u a
  rw [mle_blocks F q (fun j i => combine b (roundEval (s j) rc (cubeIndex i)))]
  simp only [single_pull rc _ _ b hn, gf192RingModel.left_distrib, cube_add, cube_const]
  <;> rfl

theorem round_pull (hn : 1600 ≤ 2^n) (rc : UInt64) (s : Batch p) (w : Weights p n)
    (q : Point (n+p)) (b : W) :
    combine b (atColumns F (roundColumns rc s w) q) =
      gf192RingModel.add (pull rc q b).1 ((pull rc q b).2.eval s) := by
  rw [atColumns, roundColumns]
  dsimp only
  rw [combine_mle (roundCells rc s)]
  simp only [roundCells, pull, Weights.eval]
  exact pull_blocks (n := n) rc s q b hn

structure Claim (p : Nat) where
  seed : Digest384
  weights : Weights p
  value : W

@[expose] def Claim.Valid (c : Claim p) (s : Batch p) := c.value = c.weights.eval s

@[expose] def Claim.next (c : Claim p) (rc : UInt64) (msg : LayerProof) : Claim p :=
  let r := layerResult (11+p) c.seed msg
  let a := pull (n := 11) (p := p) rc r.point r.beta
  ⟨r.seed,a.2,gf192RingModel.ringSub r.claim a.1⟩

theorem Claim.next_valid (c : Claim p) (rc : UInt64) (s : Batch p) (msg : LayerProof) :
    let r := layerResult (11+p) c.seed msg
    (c.next rc msg).Valid s ↔ r.claim = combine r.beta
      (atColumns F (roundColumns rc s c.weights) r.point) := by
  intro r
  rw [round_pull (n := 11) (p := p) (by decide)]
  let a := pull (n := 11) (p := p) rc r.point r.beta
  change gf192RingModel.add r.claim (gf192RingModel.neg a.1) = a.2.eval s ↔ r.claim = gf192RingModel.add a.1 (a.2.eval s)
  constructor
  · intro h
    rw [← h, gf192RingModel.add_comm r.claim, ← gf192RingModel.add_assoc, gf192RingModel.add_right_neg, gf192RingModel.zero_add]
  · intro h
    rw [h, gf192RingModel.add_comm a.1, gf192RingModel.add_assoc, gf192RingModel.add_right_neg, gf192RingModel.add_zero]

@[expose] def Claim.check (c : Claim p) (msg : LayerProof) : Bool :=
  verifyLayer c.seed c.weights.table c.value msg

@[expose] def Claim.checkFactored (c : Claim p) (msg : LayerProof) : Bool :=
  let q := (layerResult (11+p) c.seed msg).point
  verifyLayerAt (11+p) c.seed c.value msg (gf192RingModel.mul (eqAt F c.weights.perm (instances (n := 11) q))
    (mle F c.weights.bit (positions (p := p) q)))

@[csimp] theorem Claim.check_eq : @Claim.check = @Claim.checkFactored := by
  funext p c msg
  unfold Claim.check Claim.checkFactored verifyLayer Weights.table
  rw [weight_mle]

theorem round_complete (rc : UInt64) (s : Batch p) (c : Claim p)
    (valid : c.Valid (fun j => roundS (s j) rc)) :
    let msg := proveLayer c.seed (roundColumns rc s c.weights)
    c.check msg = true ∧ (c.next rc msg).Valid s := by
  intro msg
  have h := proveLayer_complete c.seed (roundColumns rc s c.weights)
  unfold Claim.Valid at valid
  rw [round_total, ← valid] at h
  exact ⟨h.1,(c.next_valid rc s msg).mpr h.2⟩

theorem round_sound (rc : UInt64) (s : Batch p) (c : Claim p) (msg : LayerProof)
    (ok : c.check msg = true) (bad : ¬ c.Valid (fun j => roundS (s j) rc)) :
    LayerBad c.seed (roundColumns rc s c.weights) c.value msg ∨
      ¬ (c.next rc msg).Valid s := by
  have ne : c.value ≠ total F (roundColumns rc s c.weights) := by
    rw [round_total]
    exact bad
  exact (verifyLayer_sound c.seed (roundColumns rc s c.weights) c.value msg ok ne).imp_right fun h a =>
    h ((c.next_valid rc s msg).mp a)

end Aurora.Exec.KeccakGkr384
end
