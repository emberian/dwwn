module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Target.BoundPortal
public import Aurora.Target.BoundResidues

/-! Source semantics for the stateful receiver. Both leaf checks see the same
two siblings. The first check supplies the old state to the transcript, and
the second supplies all four application words. No hash property is assumed. -/

set_option autoImplicit false
public section
namespace Aurora.Target.ChainPackage.BoundPortal
open Aurora.Prelude Aurora.Target.Receiver Aurora.Target.JauneEvm

theorem product_lt (a b : UInt64) : a.toNat * b.toNat < p251 :=
  Nat.lt_of_le_of_lt
    (Nat.mul_le_mul (Nat.le_of_lt a.toNat_lt) (Nat.le_of_lt b.toNat_lt)) (by decide)

theorem affine_lt (a b r : UInt64) :
    3*a.toNat + 5*b.toNat + r.toNat < p251 := by
  have ha := a.toNat_lt
  have hb := b.toNat_lt
  have hr := r.toNat_lt
  have big : 9 * 2^64 < p251 := by decide
  omega

private theorem sub_test (x y : Nat) (hx : x < p251) (hy : y < p251) :
    (x + (p251 - y)) % p251 = 0 ↔ y = x := by
  constructor
  · intro h
    have he := congrArg (fun z => (z + y) % p251) h
    rw [Nat.mod_add_mod, Nat.add_assoc, Nat.sub_add_cancel (Nat.le_of_lt hy),
        Nat.add_mod_right, Nat.zero_add, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at he
    exact he.symm
  · intro h
    rw [h, Nat.add_sub_of_le (Nat.le_of_lt hx), Nat.mod_self]

private theorem relation_iff (a b c d r : UInt64) :
    (evalVProgAlg p251Alg
      ([a.toNat,b.toNat,c.toNat,d.toNat,r.toNat].map p251Alg.ofConst) relation).2 = true ↔
      c.toNat = a.toNat * b.toNat ∧ d.toNat = 3*a.toNat + 5*b.toNat + r.toNat := by
  have left : 3*a.toNat < p251 := Nat.lt_trans (Nat.mul_lt_mul_of_pos_left
    a.toNat_lt (by decide : 0 < 3)) (by decide)
  have right : 5*b.toNat < p251 := Nat.lt_trans (Nat.mul_lt_mul_of_pos_left
    b.toNat_lt (by decide : 0 < 5)) (by decide)
  have total := affine_lt a b r
  have sum : 3*a.toNat + 5*b.toNat < p251 := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) total
  simp only [evalVProgAlg, relation, List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil,
    evalVOpAlg, algTapeGet, List.cons_append, List.nil_append, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Bool.true_and, p251Alg, Bool.and_eq_true,
    Nat.mod_eq_of_lt (u64_lt_p _), Nat.mod_eq_of_lt (product_lt _ _),
    Nat.mod_eq_of_lt (by decide : 3 < p251), Nat.mod_eq_of_lt (by decide : 5 < p251),
    Nat.mod_eq_of_lt left, Nat.mod_eq_of_lt right, Nat.mod_eq_of_lt sum,
    Nat.mod_eq_of_lt total]
  change decide ((a.toNat * b.toNat + (p251 - c.toNat)) % p251 = 0) = true ∧
      decide ((3*a.toNat + 5*b.toNat + r.toNat + (p251 - d.toNat)) % p251 = 0) = true ↔ _
  rw [decide_eq_true_eq, decide_eq_true_eq]
  exact and_congr (sub_test _ _ (product_lt a b) (u64_lt_p c))
    (sub_test _ _ total (u64_lt_p d))

private theorem resolve_packet (old new root proposed lo hi : Hash256) :
    (resolveBoundInputs UInt64.toNat (fun _ => none)
        (digestLanes root ++ digestLanes proposed)
        (digestLanes old ++ digestLanes lo ++ digestLanes hi ++ digestLanes new) template).map
        Prod.snd =
    if verifyMerklePath256 defaultCompress256 old root [⟨lo,true⟩,⟨hi,false⟩] &&
        verifyMerklePath256 defaultCompress256 new proposed [⟨lo,true⟩,⟨hi,false⟩] then
      some [new.w0.toNat,new.w1.toNat,new.w2.toNat,new.w3.toNat,
        (onChainSponge (digestLanes old ++ [0x4155524f5241]) 0).toNat]
    else none := by
  let path : List MerkleStep256 := [⟨lo,true⟩,⟨hi,false⟩]
  let good := fun (x y : Hash256) => verifyMerklePath256 defaultCompress256 x y path
  let ws := [new.w0.toNat,new.w1.toNat,new.w2.toNat,new.w3.toNat,
    (onChainSponge (digestLanes old ++ [0x4155524f5241]) 0).toNat]
  let pub := digestLanes root ++ digestLanes proposed
  let proof := digestLanes old ++ digestLanes lo ++ digestLanes hi ++ digestLanes new
  have first (t : ShellEvents) :
      stepShell pub proof t (.verifyMerkle256Dyn 0 0 4 [true,false]) =
      ((guard (good old root = true) : Option Unit) >>= fun _ =>
        some { t with leaves := t.leaves.push old }) := by rfl
  have second (t : ShellEvents) :
      stepShell pub proof t (.verifyMerkle256Dyn 12 4 4 [true,false]) =
      ((guard (good new proposed = true) : Option Unit) >>= fun _ =>
        some { t with leaves := t.leaves.push new }) := by rfl
  change (resolveBoundInputs UInt64.toNat (fun _ => none) pub proof template).map
    Prod.snd = (if good old root && good new proposed then some ws else none)
  simp only [resolveBoundInputs, template, rotateReceiver, List.foldlM_cons, first, second]
  cases good old root <;> cases good new proposed <;> rfl

private theorem verdict_map (pub proof : List UInt64) :
    (evalTwoStratumBound UInt64.toNat (fun _ => none) p251Alg pub proof template).accepted =
      match (resolveBoundInputs UInt64.toNat (fun _ => none) pub proof template).map Prod.snd with
      | none => false
      | some words => (evalVProgAlg p251Alg (words.map p251Alg.ofConst) relation).2 := by
  unfold evalTwoStratumBound
  cases resolveBoundInputs UInt64.toNat (fun _ => none) pub proof template <;> rfl

/-- For every leaf pair, path and independently supplied pair of roots, the
source receiver checks both openings and exactly two natural number equations.
A product of two 64-bit words and the tagged affine check both fit below p251. -/
theorem source_iff (old new root proposed lo hi : Hash256) :
    (evalTwoStratumBound UInt64.toNat (fun _ => none) p251Alg
      (digestLanes root ++ digestLanes proposed)
      (digestLanes old ++ digestLanes lo ++ digestLanes hi ++ digestLanes new) template).accepted = true ↔
    verifyMerklePath256 defaultCompress256 old root [⟨lo,true⟩,⟨hi,false⟩] = true ∧
    verifyMerklePath256 defaultCompress256 new proposed [⟨lo,true⟩,⟨hi,false⟩] = true ∧
    new.w2.toNat = new.w0.toNat * new.w1.toNat ∧
    new.w3.toNat = 3*new.w0.toNat + 5*new.w1.toNat +
      (onChainSponge (digestLanes old ++ [0x4155524f5241]) 0).toNat := by
  rw [verdict_map, resolve_packet, ← and_assoc, ← Bool.and_eq_true]
  generalize (verifyMerklePath256 defaultCompress256 old root [⟨lo,true⟩,⟨hi,false⟩] &&
    verifyMerklePath256 defaultCompress256 new proposed [⟨lo,true⟩,⟨hi,false⟩]) = ok
  cases ok with
  | false => exact iff_of_false Bool.false_ne_true fun h => Bool.false_ne_true h.1
  | true =>
    simp only [↓reduceIte, true_and]
    exact relation_iff new.w0 new.w1 new.w2 new.w3 (onChainSponge (digestLanes old ++ [0x4155524f5241]) 0)


/-- Every starting leaf admits an opening with the tagged challenge in the
new leaf's last lane. A nonzero first lane of the old leaf suffices to make
the two leaves distinct when this witness is used in settlement. -/
theorem source_accepts_zero (old lo hi : Hash256) :
    let r := onChainSponge (digestLanes old ++ [0x4155524f5241]) 0
    let new : Hash256 := ⟨0,0,0,r⟩
    let path : List MerkleStep256 := [⟨lo,true⟩,⟨hi,false⟩]
    let root := computeMerkleRoot256 defaultCompress256 old path
    let proposed := computeMerkleRoot256 defaultCompress256 new path
    (evalTwoStratumBound UInt64.toNat (fun _ => none) p251Alg
      (digestLanes root ++ digestLanes proposed)
      (digestLanes old ++ digestLanes lo ++ digestLanes hi ++ digestLanes new) template).accepted = true := by
  intro r new path root proposed
  refine (source_iff old new root proposed lo hi).mpr
    ⟨beq_self_eq_true root, beq_self_eq_true proposed, rfl, ?_⟩
  change r.toNat = 0 + r.toNat
  exact (Nat.zero_add _).symm

end Aurora.Target.ChainPackage.BoundPortal
end
