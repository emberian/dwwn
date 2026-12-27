module
/-
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Exec.SteinerBatch

set_option autoImplicit false

public section
namespace Aurora.Exec.CatgradMosaicMxfp4

open Aurora.Prelude Aurora.Exec.KeccakDuplexMerkle

/-- A disputed opening at a requested model address. Both paths must
verify at that address, and the collision must occur between their calls. -/
@[expose] def BindingCollision (height : Nat) (leaf : Nat → Hash256)
    (indices : List Nat) (leaves : List Hash256) : Prop :=
  let root := (SteinerBatch.build height leaf).root
  ∃ (i : Nat) (x : Hash256) (p q : List MerkleStep256),
    (i, x) ∈ indices.zip leaves ∧ x ≠ leaf i ∧ i < 2^height ∧
    p.map MerkleStep256.isRight = SteinerBatch.directions i height 0 ∧
    q.map MerkleStep256.isRight = SteinerBatch.directions i height 0 ∧
    verifyMerklePath256 keccakCompress256 x root p = true ∧
    verifyMerklePath256 keccakCompress256 (leaf i) root q = true ∧
    CollisionBetween keccakCompress256
      (merkleInputs MerkleStep256.isRight MerkleStep256.sibling keccakCompress256 x p)
      (merkleInputs MerkleStep256.isRight MerkleStep256.sibling keccakCompress256 (leaf i) q)

/-- Compare each accepted opening with the singleton opening of the
preprocessed model. Only the proof uses the full model. -/
theorem binding_sound (height : Nat) (leaf : Nat → Hash256)
    (indices : List Nat) (leaves : List Hash256) (mp : SteinerMultiproof256)
    (ok : SteinerBatch.check height (SteinerBatch.build height leaf).root
      indices leaves mp = true) :
    (∀ i x, (i, x) ∈ indices.zip leaves → x = leaf i) ∨
      BindingCollision height leaf indices leaves := by
  let same := fun pair : Nat × Hash256 => decide (pair.2 = leaf pair.1)
  cases h : (indices.zip leaves).all same with
  | true =>
    exact .inl fun i x mem => of_decide_eq_true (List.all_eq_true.mp h (i, x) mem)
  | false =>
    obtain ⟨⟨i, x⟩, mem, bad⟩ := List.all_eq_false.mp h
    have ne : x ≠ leaf i := fun e => bad (decide_eq_true e)
    obtain ⟨hi, p, dp, vp⟩ :=
      SteinerBatch.check_authenticates height _ indices leaves mp ok i x mem
    have honest := SteinerBatch.check_pack height leaf [i] (by
      intro j hj
      rw [List.mem_singleton.mp hj]
      exact hi)
    obtain ⟨_, q, dq, vq⟩ :=
      SteinerBatch.check_authenticates height _ [i] _ _ honest i (leaf i) List.mem_cons_self
    have bind := verifyMerklePath_binding_on_paths MerkleStep256.isRight MerkleStep256.sibling
      (· == ·) (fun _ _ : Hash256 => beq_iff_eq) keccakCompress256 x (leaf i)
      (SteinerBatch.build height leaf).root p q (dp.trans dq.symm) vp vq
    exact .inr ⟨i, x, p, q, mem, ne, hi, dp, dq, vp, vq, bind.resolve_left ne⟩

/-- Every valid gather of the committed bank passes, and its disclosed
values cannot witness a disputed opening, including for repeated IDs. -/
theorem binding_complete (height : Nat) (leaf : Nat → Hash256) (indices : List Nat)
    (fit : ∀ i ∈ indices, i < 2^height) :
    SteinerBatch.check height (SteinerBatch.build height leaf).root indices (indices.map leaf)
      (SteinerBatch.pack (SteinerBatch.build height leaf) indices) = true ∧
      ¬ BindingCollision height leaf indices (indices.map leaf) := by
  refine ⟨SteinerBatch.check_pack height leaf indices fit, ?_⟩
  rintro ⟨i, x, _, _, mem, ne, _⟩
  rw [← List.map_prod_left_eq_zip] at mem
  obtain ⟨j, _, eq⟩ := List.mem_map.mp mem
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
  exact ne rfl

/-- `SteinerBatch.check` enforces matching query and leaf list lengths, preventing
vacuous `indices.zip leaves = []` openings on truncated leaf lists. -/
theorem binding_check_shape (height : Nat) (root : Hash256)
    (indices : List Nat) (leaves : List Hash256) (mp : SteinerMultiproof256)
    (ok : SteinerBatch.check height root indices leaves mp = true) :
    mp.height = height ∧ mp.indices = indices.toArray ∧ indices.length = leaves.length := by
  unfold SteinerBatch.check at ok
  simp only [Bool.and_eq_true, beq_iff_eq] at ok
  exact ⟨ok.1.1.1.1, ok.1.1.1.2, ok.1.1.2⟩

/-- Any accepted multiproof opening that alters a single queried leaf value
exhibits an explicit `keccakCompress256` collision on the disputed address paths. -/
theorem binding_tamper_collision (height : Nat) (leaf : Nat → Hash256)
    (indices : List Nat) (leaves : List Hash256) (mp : SteinerMultiproof256)
    (ok : SteinerBatch.check height (SteinerBatch.build height leaf).root
      indices leaves mp = true)
    (tamper : ∃ (i : Nat) (x : Hash256), (i, x) ∈ indices.zip leaves ∧ x ≠ leaf i) :
    BindingCollision height leaf indices leaves := by
  rcases binding_sound height leaf indices leaves mp ok with good | col
  · obtain ⟨i, x, mem, ne⟩ := tamper
    exact False.elim (ne (good i x mem))
  · exact col

end Aurora.Exec.CatgradMosaicMxfp4
end
