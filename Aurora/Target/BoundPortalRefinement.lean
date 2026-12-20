module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Target.BoundPortalProofs
public import Aurora.Target.BoundPortalSource
public import Aurora.Target.CancunLimbProof
public import Aurora.Target.CancunPackedPath

/-! The exact serialized transition has the same verdict as the dynamic
two-stratum evaluator, including both Merkle openings and the squeeze. -/

set_option autoImplicit false
set_option maxRecDepth 4096
public section
namespace Aurora.Target.ChainPackage
open Aurora.Core.Syntax Aurora.Prelude Aurora.Mounts.JauneEvmMount
open Aurora.Lift CancunShell

namespace BoundPortal

@[expose] def packet (old new lo hi : Hash256) (epoch : EvmWord) (proposed : Hash256) : Bytes :=
  [packWord old,packWord lo,packWord hi,packWord new,epoch,packWord proposed].flatMap wordToBytes32BE

private theorem readEncoded (xs : List EvmWord) (i : Nat) (x : EvmWord) (hi : xs[i]? = some x) :
    cdValue (xs.flatMap wordToBytes32BE) i = x := by
  suffices ∃ tail, (xs.flatMap wordToBytes32BE).drop (32*i) = wordToBytes32BE x ++ tail by
    obtain ⟨tail,h⟩ := this
    exact cdValue_word _ tail i x h
  induction xs generalizing i with
  | nil => contradiction
  | cons y rest ih =>
    cases i with
    | zero =>
      have hy : y = x := Option.some.inj hi
      subst y
      exact ⟨_,rfl⟩
    | succ i =>
      rw [List.flatMap_cons,Nat.mul_succ,Nat.add_comm,← List.drop_drop]
      rw [show List.drop 32 (wordToBytes32BE y ++ rest.flatMap wordToBytes32BE) =
        rest.flatMap wordToBytes32BE by
          rw [← wordToBytes32BE_length y, List.drop_left]]
      exact ih i hi

private theorem modmul (x y : Nat) (h : x * y < p251) :
    evmMulmod (BitVec.ofNat 256 x) (BitVec.ofNat 256 y) q = BitVec.ofNat 256 (x*y) := by
  by_cases hx : x = 0
  · rw [hx]; simp [evmMulmod]
  by_cases hy : y = 0
  · rw [hy]; simp [evmMulmod]
  have xlt := Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hy)) h)
    p251_lt_word
  have ylt := Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hx)) h)
    p251_lt_word
  rw [evmMulmod, ite_eq_right (by decide : ¬ (q == 0#256) = true)]
  simp only [q,BitVec.toNat_ofNat,Nat.mod_eq_of_lt xlt,Nat.mod_eq_of_lt ylt,
    Nat.mod_eq_of_lt p251_lt_word,Nat.mod_eq_of_lt h]

private theorem modadd (x y : Nat) (h : x + y < p251) :
    evmAddmod (BitVec.ofNat 256 x) (BitVec.ofNat 256 y) q = BitVec.ofNat 256 (x+y) := by
  have xlt : x < 2^256 := Nat.lt_trans (by omega : x < p251) p251_lt_word
  have ylt : y < 2^256 := Nat.lt_trans (by omega : y < p251) p251_lt_word
  rw [evmAddmod, ite_eq_right (by decide : ¬ (q == 0#256) = true)]
  simp only [q,BitVec.toNat_ofNat,Nat.mod_eq_of_lt xlt,Nat.mod_eq_of_lt ylt,
    Nat.mod_eq_of_lt p251_lt_word,Nat.mod_eq_of_lt h]

private theorem equalSmall (x : UInt64) (y : Nat) (h : y < p251) :
    BitVec.ofNat 256 x.toNat = BitVec.ofNat 256 y ↔ x.toNat = y := by
  rw [← BitVec.toNat_inj, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.lt_trans (u64_lt_p x) p251_lt_word),
    Nat.mod_eq_of_lt (Nat.lt_trans h p251_lt_word)]

private theorem equationsPacked (old new : Hash256) (cd : Bytes) (ok : Bool)
    (ho : cdValue cd 0 = packWord old) (hn : cdValue cd 3 = packWord new) :
    equations cd ok = true ↔ ok = true ∧ new.w2.toNat = new.w0.toNat * new.w1.toNat ∧
      new.w3.toNat = 3*new.w0.toNat + 5*new.w1.toNat +
        (onChainSponge (digestLanes old ++ [0x4155524f5241]) 0).toNat := by
  let r := onChainSponge (digestLanes old ++ [0x4155524f5241]) 0
  let x := new.w0.toNat
  let y := new.w1.toNat
  have h := affine_lt new.w0 new.w1 r
  have ha : 3*x + 5*y < p251 := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) h
  have hx : 3*x < p251 := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) ha
  have hy : 5*y < p251 := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) ha
  simp only [equations, ho, hn, limbValue_pack, squeezeValue_pack, productOk, foldOk,
    Bool.and_eq_true, beq_iff_eq, and_assoc]
  change _ ∧ BitVec.ofNat 256 new.w2.toNat =
      evmMulmod (BitVec.ofNat 256 x) (BitVec.ofNat 256 y) q ∧
    BitVec.ofNat 256 new.w3.toNat =
      evmAddmod (evmAddmod (evmMulmod (BitVec.ofNat 256 3) (BitVec.ofNat 256 x) q)
        (evmMulmod (BitVec.ofNat 256 5) (BitVec.ofNat 256 y) q) q)
        (BitVec.ofNat 256 r.toNat) q ↔ _
  rw [modmul x y (product_lt _ _),modmul _ _ hx,modmul _ _ hy,modadd _ _ ha,modadd _ _ h,
    equalSmall _ _ (product_lt _ _),equalSmall _ _ h]

private theorem packet_reads (old new lo hi : Hash256) (epoch : EvmWord) (proposed : Hash256) :
    let cd := packet old new lo hi epoch proposed
    cd.length = 192 ∧ cdValue cd 0 = packWord old ∧ cdValue cd 1 = packWord lo ∧
      cdValue cd 2 = packWord hi ∧ cdValue cd 3 = packWord new ∧ cdValue cd 4 = epoch ∧
      cdValue cd 5 = packWord proposed := by
  dsimp only [packet]
  exact ⟨by simp [wordToBytes32BE_length],
    readEncoded _ _ _ rfl, readEncoded _ _ _ rfl, readEncoded _ _ _ rfl,
    readEncoded _ _ _ rfl, readEncoded _ _ _ rfl, readEncoded _ _ _ rfl⟩

private theorem checkPath (cd : Bytes) (root proposed old new lo hi : Hash256)
    (a : cdValue cd 0 = packWord old) (b : cdValue cd 1 = packWord lo)
    (c : cdValue cd 2 = packWord hi) (d : cdValue cd 3 = packWord new)
    (e : cdValue cd 5 = packWord proposed) :
    ((packWord root == openingRoot cd 0) = true ↔
      verifyMerklePath256 defaultCompress256 old root [⟨lo,true⟩,⟨hi,false⟩] = true) ∧
    ((cdValue cd 5 == openingRoot cd 3) = true ↔
      verifyMerklePath256 defaultCompress256 new proposed [⟨lo,true⟩,⟨hi,false⟩] = true) := by
  simp only [beq_iff_eq, openingRoot, a,b,c,d,e]
  let path : List MerkleStep256 := [⟨lo,true⟩,⟨hi,false⟩]
  exact ⟨eq_comm.trans (packed_path_iff old root path),
    eq_comm.trans (packed_path_iff new proposed path)⟩

/-- Executable source verdict. The current root belongs to storage, and the
proposed root belongs to the signed transaction. Both paths consume the same
two transaction siblings. -/
@[expose] def verifies (old new root proposed lo hi : Hash256) : Bool :=
  (evalTwoStratumBound UInt64.toNat (fun _ => none) p251Alg
    (digestLanes root ++ digestLanes proposed)
    (digestLanes old ++ digestLanes lo ++ digestLanes hi ++ digestLanes new) template).accepted

theorem accepts_packet (st : EvmWord → EvmWord) (old new root proposed lo hi : Hash256)
    (epoch : EvmWord) (caller : BitVec 160) (value : EvmWord)
    (hr : st 0 = packWord root) :
    accepts st (packet old new lo hi epoch proposed) caller value = true ↔
      value = 0 ∧ st 1 = BitVec.ofNat 256 caller.toNat ∧ st 2 = epoch ∧
      1 + epoch ≠ 0 ∧ new ≠ old ∧ verifies old new root proposed lo hi = true := by
  let cd := packet old new lo hi epoch proposed
  have reads := packet_reads old new lo hi epoch proposed
  obtain ⟨len,a,b,c,d,e,f⟩ := reads
  obtain ⟨p₁,p₂⟩ := checkPath cd root proposed old new lo hi a b c d f
  let w := (boundPortalFrame st cd caller value 0).world
  unfold accepts
  change ((value == 0) && equations cd (pathOk w (guardOk w))) = true ↔ _
  rw [Bool.and_eq_true, equationsPacked old new cd _ a d]
  have path : pathOk w (guardOk w) = true ↔
      guardOk w = true ∧
      verifyMerklePath256 defaultCompress256 old root [⟨lo,true⟩,⟨hi,false⟩] = true ∧
      verifyMerklePath256 defaultCompress256 new proposed [⟨lo,true⟩,⟨hi,false⟩] = true := by
    change (guardOk w && (st 0 == openingRoot cd 0) && (cdValue cd 5 == openingRoot cd 3)) = true ↔ _
    rw [Bool.and_eq_true,Bool.and_eq_true, hr, p₁,p₂, and_assoc]
  have head : guardOk w = true ↔ st 1 = BitVec.ofNat 256 caller.toNat ∧ st 2 = epoch ∧
      1 + epoch ≠ 0 ∧ new ≠ old := by
    change ((192#256 == BitVec.ofNat 256 cd.length) &&
      (st 1 == BitVec.ofNat 256 caller.toNat) && (st 2 == cdValue cd 4) &&
      !(1 + cdValue cd 4 == 0#256) && !(cdValue cd 3 == cdValue cd 0)) = true ↔ _
    simp only [cd, len, e, d, a, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff,
      Ne, beq_iff_eq, packWord_inj, and_assoc]
    exact and_iff_right trivial
  rw [path, head, verifies, source_iff, beq_iff_eq]
  simp only [and_assoc]

/-- All bytes of the same signed call used by the source relation and the EVM.
This equivalence also detects failures that would accidentally leave storage
unchanged while returning success. -/
theorem executed_packet_iff (st : EvmWord → EvmWord) (old new root proposed lo hi : Hash256)
    (epoch : EvmWord) (caller : BitVec 160) (value : EvmWord) (gas : Nat)
    (hr : st 0 = packWord root) (hg : 120000 ≤ gas) :
    let cd := packet old new lo hi epoch proposed
    ∃ u status, runCancunFuel 513 (boundPortalFrame st cd caller value gas) = .halted u status ∧
      (status = 0 ↔ value = 0 ∧ st 1 = BitVec.ofNat 256 caller.toNat ∧
        st 2 = epoch ∧ 1 + epoch ≠ 0 ∧ new ≠ old ∧
        verifies old new root proposed lo hi = true) ∧
      (status = 0 → u.world.reverted = false ∧
        u.world.storage = storageSet (storageSet st 0 (packWord proposed)) 2 (1+epoch)) ∧
      (status ≠ 0 → status = 1 ∧ u.world.reverted = true ∧ u.world.storage = st) := by
  intro cd
  have spec := accepts_packet st old new root proposed lo hi epoch caller value hr
  have reads := packet_reads old new lo hi epoch proposed
  have h4 : cdValue cd 4 = epoch := reads.2.2.2.2.2.1
  have h5 : cdValue cd 5 = packWord proposed := reads.2.2.2.2.2.2
  obtain ⟨u,exec,rev,post⟩ := boundPortal_runtime_iff st cd caller value gas hg
  change (accepts st cd caller value = true ↔ _) at spec
  refine ⟨u,_,exec,?_⟩
  rw [← spec]
  cases h : accepts st cd caller value <;> rw [h] at rev post
  · exact ⟨by simp, fun h => by contradiction, fun _ => ⟨rfl,rev,post⟩⟩
  · rw [ite_eq_left rfl,rotate,h4,h5] at post
    exact ⟨by simp, fun _ => ⟨rev,post⟩, fun h => (h rfl).elim⟩

/-- A constructive successful transaction for every path with an old leaf
whose first lane is nonzero. The verifier computes the challenge and both
roots, and returns the same status as the source evaluator. -/
theorem executable_rotation (old lo hi : Hash256) (admin : BitVec 160) (h : old.w0 ≠ 0) :
    let r := onChainSponge (digestLanes old ++ [0x4155524f5241]) 0
    let new : Hash256 := ⟨0,0,0,r⟩
    let path : List MerkleStep256 := [⟨lo,true⟩,⟨hi,false⟩]
    let root := computeMerkleRoot256 defaultCompress256 old path
    let proposed := computeMerkleRoot256 defaultCompress256 new path
    let st := boundPortalStorage (packWord root) admin
    let cd := packet old new lo hi 0 proposed
    ∃ u, runCancunFuel 513 (boundPortalFrame st cd admin 0 120000) = .halted u 0 ∧
      u.world.reverted = false ∧ u.world.storage 0 = packWord proposed ∧
      u.world.storage 1 = BitVec.ofNat 256 admin.toNat ∧ u.world.storage 2 = 1 := by
  intro r new path root proposed st cd
  have ne : new ≠ old := fun eq => h (congrArg Hash256.w0 eq.symm)
  obtain ⟨u,status,exec,ok,commit,_⟩ :=
    executed_packet_iff st old new root proposed lo hi 0 admin 0 120000 rfl (Nat.le_refl _)
  have success := ok.mpr ⟨rfl,rfl,rfl,by decide,ne,source_accepts_zero old lo hi⟩
  rw [success] at exec
  obtain ⟨reverted,post⟩ := commit success
  refine ⟨u,exec,reverted,?_⟩
  rw [post]
  exact ⟨rfl,rfl,rfl⟩

/-- Even if a later root happens to equal a previous one, the exact same
accepted packet cannot immediately rotate again. The epoch changes as an
ordinary natural and the replay reverts without touching any slot. -/
theorem no_replay (st : EvmWord → EvmWord) (cd : Bytes) (caller : BitVec 160)
    (gas : Nat) (hg : 120000 ≤ gas) (ok : accepts st cd caller 0 = true) :
    ∃ first second,
      runCancunFuel 513 (boundPortalFrame st cd caller 0 gas) = .halted first 0 ∧
      (first.world.storage 2).toNat = (st 2).toNat + 1 ∧
      runCancunFuel 513 (boundPortalFrame first.world.storage cd caller 0 gas) = .halted second 1 ∧
      second.world.reverted = true ∧ second.world.storage = first.world.storage := by
  have epoch_match (slots : EvmWord → EvmWord)
      (h : accepts slots cd caller 0 = true) :
      slots 2 = cdValue cd 4 ∧ (1:EvmWord) + cdValue cd 4 ≠ 0 := by
    simp only [accepts, checksOk, equations, pathOk, guardOk, boundPortalFrame, startFrame,
      Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, Ne, beq_iff_eq] at h
    exact ⟨h.2.1.1.1.1.1.1.2,h.2.1.1.1.1.1.2⟩
  obtain ⟨f,exec,_,post⟩ := boundPortal_runtime_iff st cd caller 0 gas hg
  rw [ok, ite_eq_left rfl] at exec post
  have next : f.world.storage 2 = 1 + cdValue cd 4 := by rw [post]; rfl
  obtain ⟨current,bounded⟩ := epoch_match st ok
  have inc : (f.world.storage 2).toNat = (st 2).toNat + 1 := by
    rw [next,current,BitVec.toNat_add,show (1:EvmWord).toNat = 1 by rfl]
    have lim := (cdValue cd 4).isLt
    have nz : (1 + cdValue cd 4).toNat ≠ 0 := by
      intro h
      exact bounded (BitVec.eq_of_toNat_eq h)
    rw [BitVec.toNat_add,show (1:EvmWord).toNat = 1 by rfl] at nz
    omega
  have fail : accepts f.world.storage cd caller 0 = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    rw [(epoch_match _ h).1,current] at inc
    exact Nat.ne_of_lt (Nat.lt_succ_self _) inc
  obtain ⟨s,second,rev,unchanged⟩ := boundPortal_runtime_iff f.world.storage cd caller 0 gas hg
  rw [fail] at second rev unchanged
  exact ⟨f,s,exec,inc,second,rev,unchanged⟩

/-- The full read-only guard is reachable on the emitted image. Even empty
calldata yields normal return from the guard into the rejection branch. -/
theorem reachable_checks :
    let w := (boundPortalFrame (fun _ => 0) [] 0 0 120000).world
    Runs w [] [boolToWord (checksOk w),q] checks 492 11988 ∧
    ∃ u, runCancunFuel 513 ⟨w,120000,0⟩ = .halted u 1 ∧
      u.world.storage = w.storage ∧ u.world.reverted = true := by
  intro w
  refine ⟨runChecks w, ?_⟩
  have fail : accepts (fun _ => 0) [] 0 0 = false := by
    simp only [accepts, checksOk,equations,pathOk,guardOk,boundPortalFrame,startFrame,
      List.length_nil, show (192#256 == BitVec.ofNat 256 0) = false by decide,
      Bool.false_and,Bool.and_false]
  obtain ⟨u,run,rev,post⟩ := boundPortal_runtime_iff (fun _ => 0) [] 0 0 120000 (Nat.le_refl _)
  rw [fail] at run rev post
  exact ⟨u,run,post,rev⟩

end BoundPortal
end Aurora.Target.ChainPackage
end
