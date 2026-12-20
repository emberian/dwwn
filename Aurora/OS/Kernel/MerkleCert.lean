module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.OS.Kernel.CapSpace
public import Aurora.OS.SchedCtx
public import Aurora.Core.ABTAndCAM

public section
namespace Aurora.OS

open Aurora.Core
open Aurora.Core.Umem
open Aurora.Prelude (Hash256)

/-! ## 3. Header-Framed `192 B` (`4 × 48 B`) 4-Level Binary Intra-`CapNode16` Merkle Spine -/

/-- Wire size in bytes of the 4-level binary `Digest384` sibling opening (`4 × 48 B = 192 B`). -/
@[expose] def capNodeMerkle4SiblingWireBytes : Nat := 192

/-- An opening carries a concrete target. The root is a separate trusted input. -/
structure CapNodeMerkle4Cert where
  slotIdx : Fin 16
  guardPrefix : NibPath
  bankId : Nat
  bankGen : Nat
  target : CapTarget
  sib0 : Digest384
  sib1 : Digest384
  sib2 : Digest384
  sib3 : Digest384
  deriving DecidableEq, Repr, Inhabited

abbrev Compress384 := Digest384 → Digest384 → Digest384
abbrev Input384 := Digest384 × Digest384

@[expose] def CollisionAt (H : Compress384) (p q : Input384) : Prop :=
  p ≠ q ∧ H p.1 p.2 = H q.1 q.2

/-- Compression inputs actually visited, in preorder, including the root. -/
structure CapDigestTrace where
  root : Digest384
  inputs : List Input384

namespace CapDigestTrace

@[expose] def raw (x : Digest384) : CapDigestTrace := ⟨x, []⟩

@[expose] def tag (t : UInt64) (w : UInt64 := 0) : CapDigestTrace :=
  raw ⟨t, w, 0, 0, 0, 0⟩

@[expose] def pair (H : Compress384) (x y : CapDigestTrace) : CapDigestTrace :=
  ⟨H x.root y.root, (x.root, y.root) :: (x.inputs ++ y.inputs)⟩

@[expose] def collision (H : Compress384) (x y : CapDigestTrace) : Prop :=
  ∃ p ∈ x.inputs, ∃ q ∈ y.inputs, CollisionAt H p q

instance decidableCollision (H : Compress384) (x y : CapDigestTrace) :
    Decidable (collision H x y) := by
  unfold collision CollisionAt
  infer_instance

theorem collision_closed_witness :
    let H : Compress384 := fun _ _ => default
    let p := ((tag 0).root, (tag 1).root)
    let q := ((tag 1).root, (tag 0).root)
    CollisionAt H p q ∧ collision H (pair H (tag 0) (tag 1)) (pair H (tag 1) (tag 0)) := by
  intro H p q
  have hp : CollisionAt H p q := by
    refine ⟨?_, rfl⟩
    intro h
    have bad : (0 : UInt64) = 1 := congrArg (fun x : Input384 => x.1.w0) h
    exact absurd bad (by decide)
  exact ⟨hp, p, .head _, q, .head _, hp⟩

/-- Local inversion only compares the two calls in the statement. -/
private theorem invert {H : Compress384} {a b c d : CapDigestTrace}
    (eq : (pair H a b).root = (pair H c d).root)
    (safe : ¬collision H (pair H a b) (pair H c d)) :
    (a.root = c.root ∧ ¬collision H a c) ∧ (b.root = d.root ∧ ¬collision H b d) := by
  have h : (a.root, b.root) = (c.root, d.root) := by
    by_cases h : (a.root, b.root) = (c.root, d.root)
    · exact h
    · exact False.elim (safe ⟨_, .head _, _, .head _, h, eq⟩)
  refine ⟨⟨(Prod.mk.inj h).1, ?_⟩, (Prod.mk.inj h).2, ?_⟩
  · rintro ⟨p, hp, q, hq, bad⟩
    exact safe ⟨p, .tail _ (List.mem_append_left _ hp), q, .tail _ (List.mem_append_left _ hq), bad⟩
  · rintro ⟨p, hp, q, hq, bad⟩
    exact safe ⟨p, .tail _ (List.mem_append_right _ hp), q, .tail _ (List.mem_append_right _ hq), bad⟩

/-- Tagged word chain over the core's lossless, length-framed limb codec. -/
@[expose] def words (H : Compress384) : List UInt64 → CapDigestTrace
  | [] => pair H (tag 0) (tag 0)
  | w :: ws => pair H (tag 1 w) (words H ws)

private theorem words_binding {H : Compress384} {xs ys : List UInt64}
    (h : (words H xs).root = (words H ys).root)
    (hc : ¬collision H (words H xs) (words H ys)) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons =>
      simp only [words] at h hc
      have he := congrArg Aurora.Prelude.Digest384.w0 (invert h hc).1.1
      exact absurd he (by decide : (0 : UInt64) ≠ 1)
  | cons x xs ih =>
    cases ys with
    | nil =>
      simp only [words] at h hc
      have he := congrArg Aurora.Prelude.Digest384.w0 (invert h hc).1.1
      exact absurd he (by decide : (1 : UInt64) ≠ 0)
    | cons y ys =>
      simp only [words] at h hc
      obtain ⟨⟨hw, _⟩, ht, ht'⟩ := invert h hc
      have hxy : x = y := congrArg Aurora.Prelude.Digest384.w1 hw
      rw [hxy, ih ht ht']

/-- Empty/cons tags distinguish termination from every next field. -/
@[expose] def fields (H : Compress384) : List Nat → CapDigestTrace
  | [] => pair H (tag 2) (tag 2)
  | x :: xs => pair H (tag 3) (pair H (words H (ABT.encodeNatLimbs x)) (fields H xs))

private theorem fields_binding {H : Compress384} {xs ys : List Nat}
    (h : (fields H xs).root = (fields H ys).root)
    (hc : ¬collision H (fields H xs) (fields H ys)) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons =>
      simp only [fields] at h hc
      have he := congrArg Aurora.Prelude.Digest384.w0 (invert h hc).1.1
      exact absurd he (by decide : (2 : UInt64) ≠ 3)
  | cons x xs ih =>
    cases ys with
    | nil =>
      simp only [fields] at h hc
      have he := congrArg Aurora.Prelude.Digest384.w0 (invert h hc).1.1
      exact absurd he (by decide : (3 : UInt64) ≠ 2)
    | cons y ys =>
      simp only [fields] at h hc
      obtain ⟨_, h', hc'⟩ := invert h hc
      obtain ⟨⟨hx, hx'⟩, ht, ht'⟩ := invert h' hc'
      rw [ABT.encodeNatLimbs_injective (words_binding hx hx'), ih ht ht']

end CapDigestTrace

open CapDigestTrace in
@[expose] def capTargetTrace (H : Compress384) (t : CapTarget) : CapDigestTrace :=
  pair H (tag 4) (fields H t.frame)

@[expose] def capTargetDigest (H : Compress384) (t : CapTarget) : Digest384 :=
  (capTargetTrace H t).root

open CapDigestTrace in
@[expose] def capNodeHeaderTrace (H : Compress384) (g : NibPath) (bank gen : Nat) : CapDigestTrace :=
  pair H (tag 5) (fields H (bank :: gen :: g.map Fin.val))

/-- Single binary Merkle tree reduction layer (`2 * k → k`). -/
@[expose] def pairLayer384 (H : Digest384 → Digest384 → Digest384) {k : Nat}
    (arr : Fin (2 * k) → Digest384) (i : Fin k) : Digest384 :=
  H (arr ⟨2 * i.val, by omega⟩) (arr ⟨2 * i.val + 1, by omega⟩)

/-- 4-level binary Merkle spine root over the 16 `Digest384` slot commitments. -/
@[expose] def capNode16SpineRoot (H : Digest384 → Digest384 → Digest384)
    (slots : Fin 16 → Digest384) : Digest384 :=
  let l1 : Fin 8 → Digest384 := pairLayer384 (k := 8) H slots
  let l2 : Fin 4 → Digest384 := pairLayer384 (k := 4) H l1
  let l3 : Fin 2 → Digest384 := pairLayer384 (k := 2) H l2
  pairLayer384 (k := 1) H l3 ⟨0, by decide⟩
/-- Full node commitment. Only the header and final join are needed to
compare two headers, so we can treat the entire sibling spine as opaque. -/
@[expose] def capNode16RootTrace (H : Compress384) (n : CapNode16) : CapDigestTrace :=
  CapDigestTrace.pair H (capNodeHeaderTrace H n.guardPrefix n.bankId n.bankGen)
    (.raw (capNode16SpineRoot H (fun i => capTargetDigest H (n.slots i))))

@[expose] def capNode16MerkleRoot (H : Compress384) (n : CapNode16) : Digest384 :=
  (capNode16RootTrace H n).root

/-- One binary Merkle step controlled directly by bit `isOdd = idx.testBit k`:
when `isOdd = false` (left child), hashes `H cur sib`; when `isOdd = true` (right child), `H sib cur`. -/
@[expose] def merkleStep384 (H : Digest384 → Digest384 → Digest384)
    (isOdd : Bool) (cur sib : Digest384) : Digest384 :=
  if isOdd then H sib cur else H cur sib

namespace CapDigestTrace

@[expose] def step (H : Compress384) (b : Bool) (cur : CapDigestTrace) (sib : Digest384) :=
  if b then pair H (.raw sib) cur else pair H cur (.raw sib)

private theorem step_root (H : Compress384) (b : Bool) (cur : CapDigestTrace) (sib : Digest384) :
    (step H b cur sib).root = merkleStep384 H b cur.root sib := by cases b <;> rfl

private theorem step_binding {H : Compress384} {b : Bool} {x y : CapDigestTrace} {s t : Digest384}
    (h : (step H b x s).root = (step H b y t).root)
    (hc : ¬collision H (step H b x s) (step H b y t)) :
    x.root = y.root ∧ ¬collision H x y := by
  cases b <;> simp only [step, Bool.false_eq_true, ↓reduceIte] at h hc
  · exact (invert h hc).1
  · exact (invert h hc).2

end CapDigestTrace

open CapDigestTrace in
@[expose] def openingTrace (H : Compress384) (c : CapNodeMerkle4Cert) : CapDigestTrace :=
  let i := c.slotIdx.val
  let a := step H (i.testBit 0) (capTargetTrace H c.target) c.sib0
  let b := step H (i.testBit 1) a c.sib1
  let d := step H (i.testBit 2) b c.sib2
  pair H (capNodeHeaderTrace H c.guardPrefix c.bankId c.bankGen)
    (step H (i.testBit 3) d c.sib3)

@[expose] def verifyCapNodeMerkle4 (H : Compress384) (trustedRoot : Digest384)
    (c : CapNodeMerkle4Cert) : Bool :=
  digest384Eq (openingTrace H c).root trustedRoot

/-- Sibling index helper using bit-testing `n.testBit 0`. -/
@[expose] def sibIndex (n : Nat) : Nat :=
  if n.testBit 0 then n - 1 else n + 1

/-- Extract the header-framed `192 B` 4-level Merkle opening certificate for slot `idx : Fin 16`. -/
@[expose] def extractCapNodeMerkle4 (H : Compress384) (n : CapNode16)
    (idx : Fin 16) : CapNodeMerkle4Cert :=
  let slots := fun i => capTargetDigest H (n.slots i)
  let l1 : Fin 8 → Digest384 := pairLayer384 H slots
  let l2 : Fin 4 → Digest384 := pairLayer384 H l1
  let l3 : Fin 2 → Digest384 := pairLayer384 H l2
  let s0 := slots ⟨sibIndex idx.val, by
    have hLt := idx.isLt
    unfold sibIndex
    rw [Nat.testBit_zero]
    cases hMod : (idx.val % 2 == 1) <;> simp_all <;> omega⟩
  let s1 := l1 ⟨sibIndex (idx.val / 2), by
    have hLt := idx.isLt
    unfold sibIndex
    rw [Nat.testBit_zero]
    cases hMod : ((idx.val / 2) % 2 == 1) <;> simp_all <;> omega⟩
  let s2 := l2 ⟨sibIndex (idx.val / 4), by
    have hLt := idx.isLt
    unfold sibIndex
    rw [Nat.testBit_zero]
    cases hMod : ((idx.val / 4) % 2 == 1) <;> simp_all <;> omega⟩
  let s3 := l3 ⟨sibIndex (idx.val / 8), by
    have hLt := idx.isLt
    unfold sibIndex
    rw [Nat.testBit_zero]
    cases hMod : ((idx.val / 8) % 2 == 1) <;> simp_all <;> omega⟩
  { slotIdx      := idx
    guardPrefix  := n.guardPrefix
    bankId       := n.bankId
    bankGen      := n.bankGen
    target       := n.slots idx
    sib0 := s0, sib1 := s1, sib2 := s2, sib3 := s3 }

private theorem testBit_eq_div_testBit_zero (n k : Nat) :
    n.testBit k = (n / 2 ^ k).testBit 0 := by
  simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.pow_zero, Nat.div_one]

private theorem pairLayer384_step_eq (H : Digest384 → Digest384 → Digest384) {k : Nat}
    (arr : Fin (2 * k) → Digest384) (i : Fin (2 * k))
    (hSib : sibIndex i.val < 2 * k) :
    merkleStep384 H (i.val.testBit 0) (arr i) (arr ⟨sibIndex i.val, hSib⟩) =
      pairLayer384 H arr ⟨i.val / 2, by omega⟩ := by
  unfold merkleStep384 pairLayer384
  by_cases hBit : i.val.testBit 0 = true
  · have hMod : i.val % 2 = 1 := by
      rw [Nat.testBit_zero] at hBit
      simpa [beq_iff_eq] using hBit
    have hSibEq : sibIndex i.val = i.val - 1 := by
      simp [sibIndex, hBit]
    have hEven : 2 * (i.val / 2) = sibIndex i.val := by omega
    have hOdd : 2 * (i.val / 2) + 1 = i.val := by omega
    simp only [hBit, ↓reduceIte]
    congr 1
    · exact congrArg arr (Fin.ext hEven.symm)
    · exact congrArg arr (Fin.ext hOdd.symm)
  · have hBitF : i.val.testBit 0 = false := Bool.eq_false_iff.mpr hBit
    have hMod : i.val % 2 = 0 := by
      rw [Nat.testBit_zero] at hBitF
      have hNe : i.val % 2 ≠ 1 := by simpa [beq_eq_false_iff_ne] using hBitF
      omega
    have hSibEq : sibIndex i.val = i.val + 1 := by
      simp [sibIndex, hBitF]
    have hEven : 2 * (i.val / 2) = i.val := by omega
    have hOdd : 2 * (i.val / 2) + 1 = sibIndex i.val := by omega
    simp only [hBitF, Bool.false_eq_true, ↓reduceIte]
    congr 1
    · exact congrArg arr (Fin.ext hEven.symm)
    · exact congrArg arr (Fin.ext hOdd.symm)

/-- **Header-Framed Intra-`CapNode16` Merkle Completeness (`capNode16MerkleProof_verifies`):**
Proved parametrically via `pairLayer384_step_eq` and `slot.val.testBit 0..3` (zero 16-arm case splits!). -/
theorem capNode16MerkleProof_verifies (H : Compress384) (n : CapNode16) (idx : Fin 16) :
    verifyCapNodeMerkle4 H (capNode16MerkleRoot H n) (extractCapNodeMerkle4 H n idx) = true := by
  unfold verifyCapNodeMerkle4
  rw [digest384Eq_eq_true_iff]
  let slots := fun i => capTargetDigest H (n.slots i)
  dsimp only [extractCapNodeMerkle4, openingTrace, capNode16MerkleRoot, capNode16RootTrace,
    CapDigestTrace.pair, CapDigestTrace.raw, capNode16SpineRoot]
  simp only [CapDigestTrace.step_root]
  change H _ (merkleStep384 H _ (merkleStep384 H _ (merkleStep384 H _
    (merkleStep384 H _ (slots idx) _) _) _) _) = _
  have hb1 : idx.val.testBit 1 = (idx.val / 2).testBit 0 := testBit_eq_div_testBit_zero idx.val 1
  have hb2 : idx.val.testBit 2 = (idx.val / 4).testBit 0 := testBit_eq_div_testBit_zero idx.val 2
  have hb3 : idx.val.testBit 3 = (idx.val / 8).testBit 0 := testBit_eq_div_testBit_zero idx.val 3
  rw [pairLayer384_step_eq (k := 8) H slots idx]
  rw [hb1, pairLayer384_step_eq (k := 4) H (pairLayer384 (k := 8) H slots) ⟨idx.val / 2, by omega⟩]
  have hDiv4 : (idx.val / 2) / 2 = idx.val / 4 := by omega
  have hDiv8 : (idx.val / 4) / 2 = idx.val / 8 := by omega
  have hDiv16 : (idx.val / 8) / 2 = 0 := by have := idx.isLt; omega
  have hFin4 : (⟨(idx.val / 2) / 2, by omega⟩ : Fin 4) = ⟨idx.val / 4, by omega⟩ := Fin.ext hDiv4
  rw [hFin4, hb2, pairLayer384_step_eq (k := 2) H (pairLayer384 (k := 4) H (pairLayer384 (k := 8) H slots)) ⟨idx.val / 4, by omega⟩]
  have hFin8 : (⟨(idx.val / 4) / 2, by omega⟩ : Fin 2) = ⟨idx.val / 8, by omega⟩ := Fin.ext hDiv8
  rw [hFin8, hb3,
    pairLayer384_step_eq (k := 1) H (pairLayer384 (k := 2) H (pairLayer384 (k := 4) H (pairLayer384 (k := 8) H slots))) ⟨idx.val / 8, by omega⟩]
  have hFin0 : (⟨(idx.val / 8) / 2, by omega⟩ : Fin 1) = ⟨0, by decide⟩ := Fin.ext hDiv16
  rw [hFin0]

section
open CapDigestTrace

private theorem header_binding {H : Compress384} {g g' : NibPath} {b b' e e' : Nat}
    (h : (capNodeHeaderTrace H g b e).root = (capNodeHeaderTrace H g' b' e').root)
    (hc : ¬collision H (capNodeHeaderTrace H g b e) (capNodeHeaderTrace H g' b' e')) :
    g = g' ∧ b = b' ∧ e = e' := by
  unfold capNodeHeaderTrace at h hc
  obtain ⟨_, hf, safe⟩ := invert h hc
  obtain ⟨rfl, tail⟩ := List.cons.inj (fields_binding hf safe)
  obtain ⟨rfl, hp⟩ := List.cons.inj tail
  exact ⟨(List.map_inj_right (fun _ _ => Fin.ext)).mp hp, rfl, rfl⟩

theorem capTargetDigest_binding (H : Compress384) (a b : CapTarget)
    (h : capTargetDigest H a = capTargetDigest H b) :
    a = b ∨ collision H (capTargetTrace H a) (capTargetTrace H b) := by
  by_cases bad : collision H (capTargetTrace H a) (capTargetTrace H b)
  · exact .inr bad
  unfold capTargetDigest capTargetTrace at h
  unfold capTargetTrace at bad
  obtain ⟨_, hf, safe⟩ := invert h bad
  exact .inl (CapTarget.frame_injective (fields_binding hf safe))

theorem capNode16_header_spoof_rejected (H : Compress384) (a b : CapNode16)
    (diff : a.guardPrefix ≠ b.guardPrefix ∨ a.bankId ≠ b.bankId ∨ a.bankGen ≠ b.bankGen)
    (eq : capNode16MerkleRoot H a = capNode16MerkleRoot H b) :
    collision H (capNode16RootTrace H a) (capNode16RootTrace H b) := by
  by_cases bad : collision H (capNode16RootTrace H a) (capNode16RootTrace H b)
  · exact bad
  unfold capNode16MerkleRoot capNode16RootTrace at eq
  unfold capNode16RootTrace at bad
  obtain ⟨⟨hh, hc⟩, _⟩ := invert eq bad
  obtain ⟨hg, hb, he⟩ := header_binding hh hc
  exact False.elim (diff.elim (· hg) (fun d => d.elim (· hb) (· he)))

/-- Equality or evidence at one actual pair of calls in the two verified openings. -/
theorem verifyCapNodeMerkle4_binding (H : Compress384) (trustedRoot : Digest384)
    (a b : CapNodeMerkle4Cert) (slot : a.slotIdx = b.slotIdx)
    (ha : verifyCapNodeMerkle4 H trustedRoot a = true)
    (hb : verifyCapNodeMerkle4 H trustedRoot b = true) :
    (a.guardPrefix = b.guardPrefix ∧ a.bankId = b.bankId ∧ a.bankGen = b.bankGen ∧ a.target = b.target) ∨
      collision H (openingTrace H a) (openingTrace H b) := by
  by_cases bad : collision H (openingTrace H a) (openingTrace H b)
  · exact .inr bad
  have eq := ((digest384Eq_eq_true_iff _ _).mp ha).trans ((digest384Eq_eq_true_iff _ _).mp hb).symm
  dsimp only [openingTrace] at eq bad
  rw [slot] at eq bad
  obtain ⟨⟨hh, hc⟩, h3, c3⟩ := invert eq bad
  obtain ⟨hg, hi, he⟩ := header_binding hh hc
  obtain ⟨h2, c2⟩ := step_binding h3 c3
  obtain ⟨h1, c1⟩ := step_binding h2 c2
  obtain ⟨h0, c0⟩ := step_binding h1 c1
  obtain ⟨ht, ct⟩ := step_binding h0 c0
  exact .inl ⟨hg, hi, he, (capTargetDigest_binding H a.target b.target ht).resolve_right ct⟩

theorem capNodeMerkle4_rejects_untrusted_root (H : Compress384) (trusted : Digest384)
    (c : CapNodeMerkle4Cert) (h : (openingTrace H c).root ≠ trusted) :
    verifyCapNodeMerkle4 H trusted c = false := by
  unfold verifyCapNodeMerkle4
  exact Bool.eq_false_iff.mpr (fun e => h ((digest384Eq_eq_true_iff _ _).mp e))

theorem capNodeMerkle4_wrong_root_regression :
    verifyCapNodeMerkle4 (fun _ _ => ⟨0,0,0,0,0,0⟩) ⟨1,0,0,0,0,0⟩
      ⟨0, [], 0, 0, .empty, default, default, default, default⟩ = false := rfl

/-- A collision elsewhere, even under a constant compressor, cannot serve
as evidence for two identical one-call traces. -/
theorem capDigestTrace_rejects_unrelated_collision (H : Compress384) (a b : Digest384) :
    let t := CapDigestTrace.pair H (.raw a) (.raw b)
    ¬ CapDigestTrace.collision H t t := by
  intro t
  rintro ⟨p, hp, q, hq, bad⟩
  have he : p = (a, b) := List.mem_singleton.mp hp
  have hf : q = (a, b) := List.mem_singleton.mp hq
  exact bad.1 (he.trans hf.symm)

theorem collisionAt_rejects_identical_inputs (H : Compress384) (p : Input384) :
    ¬CollisionAt H p p := fun h => h.1 rfl

end

/-! ## 4. Suffix forwarding and admission with the shared sporadic scheduler -/

/-- Queued Yoneda promise-pipelined call awaiting resolution of a `.soonMount` slot. -/
structure PipelinedCall where
  interfaceVk     : Hash256
  tagIdx          : Fin 64
  reqRights       : BitVec 16
  callWcet        : Nat
  isWrite         : Bool
  remainingSuffix : List Nib
  membrane        : MembranePolicy
  seqNo           : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Outcome of capability call admission across local endpoints, remote portals, and Yoneda `.soonMount` queues. -/
inductive CapCallAdmitResult where
  | invokeEndpoint (endpointId : Nat) (remainingSuffix : List Nib)
                   (membrane : MembranePolicy) (nextSc : SchedCtx)
  | forwardRemote  (portalId : Nat) (fullRemotePath : List Nib)
                   (membrane : MembranePolicy) (nextSc : SchedCtx)
  | enqueuedSoon   (slotIdx : Nat) (expectedGen : Nat)
                   (queue : List PipelinedCall) (nextSc : SchedCtx)
  | refused
  deriving DecidableEq, Repr, Inhabited

/-- Exposed word-by-word equality on `Digest256` (`Hash256`) for transparent kernel reduction. -/
@[expose] def digest256Eq (a b : Digest256) : Bool :=
  (a.w0 == b.w0) && (a.w1 == b.w1) && (a.w2 == b.w2) && (a.w3 == b.w3)

theorem digest256Eq_eq_true_iff (a b : Digest256) : digest256Eq a b = true ↔ a = b := by
  cases a; cases b
  simp only [digest256Eq, Bool.and_eq_true, beq_iff_eq, Aurora.Prelude.Hash256.mk.injEq]
  constructor
  · rintro ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩; exact ⟨h0, h1, h2, h3⟩
  · rintro ⟨h0, h1, h2, h3⟩; exact ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩

/-- Suffix-forwarding capability admission gate checking `interfaceVk`, `wcet ≤ headRefill`,
and `membrane.allows`, and pipelining calls targeting `.soonMount` into FIFO promise queues. -/
@[expose] def admitCapCall (banks : SpaceBankTable) (nodes : Nat → Option CapNode16)
    (initMembrane : MembranePolicy) (maxHops rootId : Nat) (path : List Nib)
    (reqVk : Hash256) (tagIdx : Fin 64) (reqRights : BitVec 16)
    (callWcet : Nat) (isWrite : Bool) (now : Nat) (donatedSc : SchedCtx)
    (soonQueues : Nat × Nat → List PipelinedCall) : CapCallAdmitResult :=
  match resolveCap banks nodes initMembrane maxHops rootId path with
  | .endpoint vk epId epWcet remSuffix m _ =>
    let effWcet := Nat.max epWcet callWcet
    if digest256Eq reqVk vk && m.allows tagIdx reqRights effWcet isWrite then
      match consumeWcet donatedSc now effWcet with
      | some sc' => .invokeEndpoint epId remSuffix m sc'
      | none => .refused
    else
      .refused
  | .remote portalId remotePrefix vk remSuffix m _ =>
    if digest256Eq reqVk vk && m.allows tagIdx reqRights callWcet isWrite then
      match consumeWcet donatedSc now callWcet with
      | some sc' => .forwardRemote portalId (remotePrefix ++ remSuffix) m sc'
      | none => .refused
    else
      .refused
  | .soonPipelined slotIdx expGen vk remSuffix m _ =>
    if digest256Eq reqVk vk && m.allows tagIdx reqRights callWcet isWrite then
      match consumeWcet donatedSc now callWcet with
      | some sc' =>
        let q := soonQueues (slotIdx, expGen)
        let entry : PipelinedCall :=
          { interfaceVk     := vk
            tagIdx          := tagIdx
            reqRights       := reqRights
            callWcet        := callWcet
            isWrite         := isWrite
            remainingSuffix := remSuffix
            membrane        := m
            seqNo           := q.length }
        .enqueuedSoon slotIdx expGen (q ++ [entry]) sc'
      | none => .refused
    else
      .refused
  | .passiveData _ _ _ | .revokedBank _ | .revokedEpoch | .guardMismatch | .notFound | .hopLimitExceeded =>
    .refused

/-- **Yoneda Promise Pipelining Membrane & FIFO Order Preservation
(`soonMount_pipelining_preserves_membrane_and_order`):**
Two consecutive calls routed through a `.mountStub` (with `outerMem`) into a `.soonMount`
(with `innerMem`) forward their distinct suffixes, preserve FIFO arrival ordering (`e1.seqNo < e2.seqNo`),
and satisfy BOTH `outerMem.allows` and `innerMem.allows` by transitive membrane attenuation. -/
theorem soonMount_pipelining_preserves_membrane_and_order
    (banks : SpaceBankTable) (nodes : Nat → Option CapNode16)
    (initMem outerMem innerMem : MembranePolicy)
    (hops rootId childBank childGen subRoot slotIdx expGen : Nat)
    (outerEpoch innerEpoch : DerivedCapEpoch)
    (vk : Hash256) (idxOuter idxInner : Nib) (suf₁ suf₂ : List Nib)
    (rootNode childNode : CapNode16)
    (tag₁ tag₂ : Fin 64) (rights₁ rights₂ : BitVec 16)
    (wcet₁ wcet₂ now : Nat) (isW₁ isW₂ : Bool)
    (sc₀ sc₁ sc₂ : SchedCtx) (q₀ : List PipelinedCall)
    (hRoot : nodes rootId = some rootNode)
    (hChild : nodes subRoot = some childNode)
    (hRootLive : isBankGenerationLive banks rootNode.bankId rootNode.bankGen = true)
    (hChildBankLive : isBankGenerationLive banks childBank childGen = true)
    (hChildNodeLive : isBankGenerationLive banks childNode.bankId childNode.bankGen = true)
    (hRootGuard : rootNode.guardPrefix = [])
    (hChildGuard : childNode.guardPrefix = [])
    (hOuter : isEpochCapLive banks.epochs outerEpoch = true)
    (hInner : isEpochCapLive banks.epochs innerEpoch = true)
    (hStub : rootNode.slots idxOuter = .mountStub childBank childGen subRoot outerMem outerEpoch)
    (hSoon : childNode.slots idxInner = .soonMount slotIdx expGen vk innerMem innerEpoch)
    (hAllow₁ : (MembranePolicy.compose (MembranePolicy.compose initMem outerMem) innerMem).allows
        tag₁ rights₁ wcet₁ isW₁ = true)
    (hAllow₂ : (MembranePolicy.compose (MembranePolicy.compose initMem outerMem) innerMem).allows
        tag₂ rights₂ wcet₂ isW₂ = true)
    (hSc₁ : consumeWcet sc₀ now wcet₁ = some sc₁)
    (hSc₂ : consumeWcet sc₁ now wcet₂ = some sc₂) :
    let mEff := MembranePolicy.compose (MembranePolicy.compose initMem outerMem) innerMem
    let queues₀ : Nat × Nat → List PipelinedCall := fun _ => q₀
    let r₁ := admitCapCall banks nodes initMem (hops + 2) rootId (idxOuter :: idxInner :: suf₁)
        vk tag₁ rights₁ wcet₁ isW₁ now sc₀ queues₀
    match r₁ with
    | .enqueuedSoon s₁ g₁ q₁ scMid =>
      let queues₁ : Nat × Nat → List PipelinedCall := fun s => if s == (s₁, g₁) then q₁ else queues₀ s
      let r₂ := admitCapCall banks nodes initMem (hops + 2) rootId (idxOuter :: idxInner :: suf₂)
          vk tag₂ rights₂ wcet₂ isW₂ now scMid queues₁
      match r₂ with
      | .enqueuedSoon s₂ g₂ q₂ _ =>
        s₁ = slotIdx ∧ s₂ = slotIdx ∧ g₁ = expGen ∧ g₂ = expGen ∧
        q₂ = q₀ ++ [⟨vk, tag₁, rights₁, wcet₁, isW₁, suf₁, mEff, q₀.length⟩,
                    ⟨vk, tag₂, rights₂, wcet₂, isW₂, suf₂, mEff, q₀.length + 1⟩] ∧
        outerMem.allows tag₁ rights₁ wcet₁ isW₁ = true ∧
        innerMem.allows tag₁ rights₁ wcet₁ isW₁ = true ∧
        outerMem.allows tag₂ rights₂ wcet₂ isW₂ = true ∧
        innerMem.allows tag₂ rights₂ wcet₂ isW₂ = true
      | _ => False
    | _ => False := by
  have hRes : ∀ suf,
      resolveCap banks nodes initMem (hops + 2) rootId (idxOuter :: idxInner :: suf) =
      .soonPipelined slotIdx expGen vk suf
        (MembranePolicy.compose (MembranePolicy.compose initMem outerMem) innerMem) innerEpoch := by
    intro suf
    simp [resolveCap, resolveCapAux, hRoot, hRootLive, hRootGuard, stripGuardNibs, hStub,
      hChildBankLive, hChild, hChildNodeLive, hChildGuard, hSoon, hOuter, hInner]
  have hAtt₁ := MembranePolicy.compose_attenuates (MembranePolicy.compose initMem outerMem) innerMem
    tag₁ rights₁ wcet₁ isW₁ hAllow₁
  have hAtt₁Outer := (MembranePolicy.compose_attenuates initMem outerMem
    tag₁ rights₁ wcet₁ isW₁ hAtt₁.1).2
  have hAtt₂ := MembranePolicy.compose_attenuates (MembranePolicy.compose initMem outerMem) innerMem
    tag₂ rights₂ wcet₂ isW₂ hAllow₂
  have hAtt₂Outer := (MembranePolicy.compose_attenuates initMem outerMem
    tag₂ rights₂ wcet₂ isW₂ hAtt₂.1).2
  dsimp only
  have self : digest256Eq vk vk = true := (digest256Eq_eq_true_iff _ _).mpr rfl
  simp only [admitCapCall, hRes suf₁, self, hAllow₁, Bool.and_self, ↓reduceIte, hSc₁]
  simp only [hRes suf₂, self, beq_self_eq_true, hAllow₂, Bool.and_self, ↓reduceIte, hSc₂,
    List.length_append, List.length_singleton, List.append_assoc, List.cons_append, List.nil_append]
  exact ⟨trivial, trivial, trivial, trivial, trivial, hAtt₁Outer, hAtt₁.2, hAtt₂Outer, hAtt₂.2⟩

theorem admitCapCall_rejects_incompatible_remote (banks : SpaceBankTable)
    (nodes : Nat → Option CapNode16) (init policy : MembranePolicy)
    (hops id portal : Nat) (path pre rest : NibPath) (epoch : DerivedCapEpoch)
    (vk req : Hash256) (tag : Fin 64) (rights : BitVec 16)
    (wcet now : Nat) (write : Bool) (sc : SchedCtx) (queues : Nat × Nat → List PipelinedCall)
    (h : resolveCap banks nodes init hops id path = .remote portal pre vk rest policy epoch)
    (hne : req ≠ vk) :
    admitCapCall banks nodes init hops id path req tag rights wcet write now sc queues = .refused := by
  have mismatch : digest256Eq req vk = false :=
    Bool.eq_false_iff.mpr (fun eq => hne ((digest256Eq_eq_true_iff _ _).mp eq))
  simp only [admitCapCall, h, mismatch, Bool.false_and,
    Bool.false_eq_true, ↓reduceIte]

namespace CapChecks

@[expose] def budget : SchedCtx := ⟨5, 10, 2, [⟨5, 0⟩], 0⟩

theorem admitCapCall_rejects_wrong_remote_vk_and_revoked_epoch :
    let call := fun table key => admitCapCall table nodes policy 1 0 [2, 4, 5] key
      0 0 1 false 0 budget (fun _ => [])
    call banks ⟨1, 2, 3, 5⟩ = .refused ∧
    call { banks with epochs := revokeEpochSlot banks.epochs 0 } vk = .refused ∧
    (match call banks vk with
     | .forwardRemote 7 [3, 4, 5] _ _ => true
     | _ => false) = true := by decide +kernel

theorem admitCapCall_stale_queue_not_replayed :
    let stale : PipelinedCall := ⟨vk, 0, 0, 1, false, [0], policy, 0⟩
    let q := fun key : Nat × Nat => if key = (9, 1) then [stale] else []
    (match admitCapCall banks nodes policy 1 0 [0, 4] vk 0 0 1 false 0 budget q with
     | .enqueuedSoon 9 2 [entry] _ => entry.seqNo == 0 && entry.remainingSuffix == [4]
     | _ => false) = true := by decide +kernel

end CapChecks

end Aurora.OS
end
