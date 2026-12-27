module
/-
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Exec.KeccakGkr384.Reduction

/-!
# Reduce the input claim to a multilinear evaluation

After reversing the last round the position weights are arbitrary. Keep
the permutation point fixed, sum the states at that point, then run one
sumcheck over positions. The two extra terminal columns are fixed public
constants. The remaining terminal value is the evaluation on input bits
that the packed boundary opening must authenticate.
-/

set_option autoImplicit false
public section
namespace Aurora.Exec.KeccakGkr384

open Aurora.Prelude Aurora.Exec.FieldsSoA
open Aurora.Exec.Scaled (W)
open Aurora.Proof.MBP Aurora.Proof.JaggedLayout Aurora.Proof.ProvableCircuit
open Aurora.Proof.JaggedRound (cube_add)

variable {p n : Nat}

private theorem cube_exchange {R : Type} (C : CommRingModel R) (f : Cube n → Cube p → R) :
    cubeSum1 C (fun i => cubeSum1 C (f i)) =
      cubeSum1 C (fun j => cubeSum1 C (fun i => f i j)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have step (g : Cube (n+1) → R) :
        cubeSum1 C g = C.add (cubeSum1 C (fun y => g (consFin false y)))
          (cubeSum1 C (fun y => g (consFin true y))) := rfl
    rw [step, ih (fun i => f (consFin false i)), ih (fun i => f (consFin true i)), ← cube_add]
    rfl

@[expose] def finishBit (s : Batch p) (r : Point p) (i : Cube 11) : W :=
  cubeSum1 gf192RingModel fun j => gf192RingModel.mul (eqBasis gf192RingModel r j)
    (stateBit (s j) (cubeIndex i))

@[expose] def finishColumns (c : Claim p) (s : Batch p) : Columns W 11 :=
  ⟨c.weights.bit, finishBit s c.weights.perm, fun _ => gf192RingModel.one,
    fun _ => gf192RingModel.zero⟩

private theorem weighted_bit_sum (s : Batch p) (r : Point p) (w : Cube 11 → W) :
    cubeSum1 gf192RingModel (fun i => gf192RingModel.mul (w i) (finishBit s r i)) =
      Weights.eval ⟨r,w⟩ s := by
  let C := gf192RingModel
  simp only [finishBit, Weights.eval, mul_cubeSum1]
  rw [cube_exchange C (fun i j => C.mul (w i) (C.mul (eqBasis C r j)
    (stateBit (s j) (cubeIndex i))))]
  apply congrArg (cubeSum1 C)
  funext j
  apply congrArg (cubeSum1 C)
  funext i
  rw [← C.mul_assoc, C.mul_comm (w i), C.mul_assoc]

theorem finish_total (c : Claim p) (s : Batch p) :
    total gf192RingModel (finishColumns c s) = c.weights.eval s := by
  simp only [total, finishColumns, CommRingModel.ringSub, gf192RingModel.mul_one,
    gf192RingModel.neg_zero, gf192RingModel.add_zero]
  exact weighted_bit_sum s c.weights.perm c.weights.bit

theorem finish_eval (c : Claim p) (s : Batch p) (q : Point 11) :
    atColumns gf192RingModel (finishColumns c s) q =
      (Weights.eval ⟨c.weights.perm,eqBasis gf192RingModel q⟩ s,
        gf192RingModel.one, gf192RingModel.zero) := by
  simp only [atColumns, finishColumns, mle_eq_cubeSum1, weighted_bit_sum, cube_const]

@[expose] def finishPoint (c : Claim p) (m : LayerProof) : Point 11 :=
  (layerResult 11 c.seed m).point

@[expose] def finishCheck (c : Claim p) (m : LayerProof) : Bool :=
  verifyLayer c.seed c.weights.bit c.value m &&
    decide (m.terminal.2 = (gf192RingModel.one, gf192RingModel.zero))

theorem finish_complete (c : Claim p) (s : Batch p) (h : c.Valid s) :
    let m := proveLayer c.seed (finishColumns c s)
    finishCheck c m = true ∧
      m.terminal.1 = Weights.eval ⟨c.weights.perm,eqBasis gf192RingModel (finishPoint c m)⟩ s := by
  intro m
  have ok := (proveLayer_complete c.seed (finishColumns c s)).1
  unfold Claim.Valid at h
  rw [finish_total, ← h] at ok
  have e : m.terminal = atColumns gf192RingModel (finishColumns c s) (finishPoint c m) := rfl
  rw [finish_eval] at e
  exact ⟨Bool.and_eq_true_iff.mpr ⟨ok,decide_eq_true (congrArg Prod.snd e)⟩,congrArg Prod.fst e⟩

private theorem terminal_wrong (f : Columns W n) (seed : Digest384) (v : W) (m : LayerProof)
    (ok : verifyLayer seed f.w v m = true) (bad : v ≠ total gf192RingModel f) :
    LayerBad seed f v m ∨
      m.terminal ≠ atColumns gf192RingModel f (layerResult n seed m).point := by
  exact (verifyLayer_sound seed f v m ok bad).imp_right fun wrong e =>
    wrong (congrArg (combine (layerResult n seed m).beta) e)

theorem finish_sound (c : Claim p) (s : Batch p) (m : LayerProof)
    (ok : finishCheck c m = true) (bad : ¬ c.Valid s) :
    LayerBad c.seed (finishColumns c s) c.value m ∨
      m.terminal.1 ≠ Weights.eval ⟨c.weights.perm,eqBasis gf192RingModel (finishPoint c m)⟩ s := by
  simp only [finishCheck, Bool.and_eq_true, decide_eq_true_eq] at ok
  have ne : c.value ≠ total gf192RingModel (finishColumns c s) := by
    rw [finish_total]
    exact bad
  have tr := terminal_wrong (finishColumns c s) c.seed c.value m ok.1 ne
  rw [finish_eval] at tr
  exact tr.imp_right fun wrong h => wrong (Prod.ext h ok.2)

/-- Any batch and any bit weights yield an accepted eleven-message proof. -/
theorem finish_witness (seed : Digest384) (w : Weights p) (s : Batch p) :
    ∃ m : LayerProof, m.messages.length = 11 ∧ finishCheck ⟨seed,w,w.eval s⟩ m = true := by
  let c : Claim p := ⟨seed,w,w.eval s⟩
  exact ⟨proveLayer seed (finishColumns c s), proveLayer_length _ _, (finish_complete c s rfl).1⟩

/-! Cache the permutation weights once for all positions. Each input
bit selects either the weight or zero. -/

@[expose] def finishColumnsCached (c : Claim p) (s : Batch p) : Columns W 11 :=
  let a := ColumnArrays.packOne fun j => (eqBasis gf192RingModel c.weights.perm j, s j)
  let l := fun i : Cube 11 =>
    let k := cubeIndex i
    cubeSum1 gf192RingModel fun j : Cube p =>
      let z := a.getD (toNatBits j) (gf192Zero,zeroKState)
      if (stateBit z.2 k).w0 == 1 then z.1 else gf192Zero
  ⟨c.weights.bit, l, fun _ => gf192RingModel.one, fun _ => gf192RingModel.zero⟩

private theorem select_bit (x : W) (s : KState) (k : Nat) :
    (if (stateBit s k).w0 == 1 then x else gf192Zero) = gf192RingModel.mul x (stateBit s k) := by
  have bit : PrivateWorkloads.IsGf192Bit (stateBit s k) := by
    unfold stateBit
    split
    · exact PrivateWorkloads.isGf192Bit_ofBit _
    · exact .inl rfl
  rcases bit with h | h
  · rw [h]
    exact (gf192RingModel.mul_zero x).symm
  · rw [h]
    exact (gf192RingModel.mul_one x).symm

@[csimp] theorem finishColumns_csimp : @finishColumns = @finishColumnsCached := by
  funext p c s
  simp only [finishColumns, finishColumnsCached, ColumnArrays.packOne,
    Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, toNatBits_lt_two_pow,
    ↓reduceDIte, Option.getD_some, testBitNat_toNatBits, Fin.isLt, select_bit]
  rfl

end Aurora.Exec.KeccakGkr384
end
