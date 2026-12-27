module
/-
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Exec.CatgradMosaicMxfp4.Binding
public import Aurora.Exec.CatgradMosaicMxfp4.Packing
public import Aurora.Exec.PrivateWorkloads

set_option autoImplicit false
public section
namespace Aurora.Exec.CatgradMosaicMxfp4

open Aurora.Prelude Aurora.Exec.FieldsSoA Aurora.Exec.PrivateWorkloads
open Aurora.Exec.KeccakDuplexMerkle Aurora.Proof.ProvableCircuit
open Aurora.Proof.MBP Aurora.Proof.JaggedLayout Aurora.Proof.MosaicHolography
open Aurora.Proof.OcpMxfp4AndTopK Aurora.Proof.SableMoeBlock

/-- One routed token. Seeds are cotangents at the pre-rounding outputs.
The externally supplied scores and block count fix the model shape. -/
structure Request where
  scores : Array Int
  mask : Array Bool
  pivot : Nat
  k : Nat
  tile : Nat
  xs : Array OcpMxBlock17
  seed : Nat → Int

/-- Row-major storage. The verifier reads only the requested addresses. -/
abbrev Bank := Nat → OcpMxBlock17

@[expose] def Request.ids (r : Request) := selected r.scores.size r.mask

@[expose] def weights (r : Request) (b : Bank) (i : Nat) :=
  Array.ofFn fun j : Fin r.xs.size => b (i * r.xs.size + j.val)

@[expose] def blockWord (b : OcpMxBlock17) : GF192Word :=
  ⟨packBlockHalf b false, packBlockHalf b true, b.scale.toUInt64⟩

@[expose] def readBlock (w : GF192Word) : OcpMxBlock17 :=
  { unpackHalfBlock w.w0 w.w1 with scale := w.w2.toUInt8 }

theorem readBlock_word (b : OcpMxBlock17) : readBlock (blockWord b) = b := by
  simp only [readBlock, blockWord, unpackHalfBlock_packBlockHalf]
  have cast : ∀ x : UInt8, x.toUInt64.toUInt8 = x := by decide
  rw [cast]

/-- `blockWord` is injective on `OcpMxBlock17`: it binds all 16 payload bytes (`+0` and `-0` E2M1
codes differ) and the whole `E8M0` scale byte. -/
theorem blockWord_injective (a b : OcpMxBlock17) :
    blockWord a = blockWord b ↔ a = b :=
  ⟨fun h => (readBlock_word a).symm.trans ((congrArg readBlock h).trans (readBlock_word b)),
   congrArg blockWord⟩

/-- Three limbs store a field element. The fourth distinguishes trace,
model and padding leaves. -/
@[expose] def wordLeaf (tag : UInt64) (w : GF192Word) : Hash256 :=
  ⟨w.w0, w.w1, w.w2, tag⟩

theorem wordLeaf_injective (t₁ t₂ : UInt64) (w₁ w₂ : GF192Word) :
    wordLeaf t₁ w₁ = wordLeaf t₂ w₂ ↔ t₁ = t₂ ∧ w₁ = w₂ := by
  rcases w₁ with ⟨a0, a1, a2⟩
  rcases w₂ with ⟨b0, b1, b2⟩
  simp only [wordLeaf, Hash256.mk.injEq, GF192Word.mk.injEq]
  exact ⟨fun ⟨h0, h1, h2, ht⟩ => ⟨ht, h0, h1, h2⟩,
         fun ⟨ht, h0, h1, h2⟩ => ⟨h0, h1, h2, ht⟩⟩

@[expose] def modelLeaf (r : Request) (b : Bank) (a : Nat) : Hash256 :=
  if a < r.scores.size * r.xs.size then wordLeaf 1 (blockWord (b a))
  else wordLeaf 0 gf192Zero

@[expose] def height (r : Request) := circuitDepth (r.scores.size * r.xs.size)

@[expose] def modelTree (r : Request) (b : Bank) :=
  SteinerBatch.build (height r) (modelLeaf r b)

@[expose] def addresses (r : Request) : List Nat :=
  r.ids.flatMap fun i => (List.range r.xs.size).map (i.val * r.xs.size + ·)

private theorem address_lt (r : Request) (i : Fin r.scores.size) (j : Fin r.xs.size) :
    i.val * r.xs.size + j.val < r.scores.size * r.xs.size := by
  have h := Nat.mul_le_mul_right r.xs.size i.isLt
  rw [Nat.succ_mul] at h
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.isLt _) h

theorem addresses_fit (r : Request) : ∀ a ∈ addresses r, a < 2 ^ height r := by
  intro a ha
  obtain ⟨i, _, hm⟩ := List.mem_flatMap.mp ha
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hm
  exact Nat.lt_of_lt_of_le (address_lt r i ⟨j, List.mem_range.mp hj⟩) (circuitDepth_fits _)

@[expose] def modelBits (r : Request) := circuitDepth (max r.scores.size r.xs.size)

@[expose] def modelMatrix (r : Request) (b : Bank)
    (x y : Fin (modelBits r) → Bool) : GF192Word :=
  if toNatBits x < r.scores.size ∧ toNatBits y < r.xs.size then
    blockWord (b (toNatBits x * r.xs.size + toNatBits y))
  else gf192Zero

@[expose] def addressBits (n a : Nat) : Fin n → Bool := fun j => testBitNat a j.val

theorem addressBits_read {n a : Nat} (fit : a < 2^n) :
    toNatBits (addressBits n a) = a := by
  obtain ⟨y, hy⟩ := cubeIndex_surjective a fit
  have eq : addressBits n a = y := by
    funext i
    rw [addressBits, ← hy, cubeIndex, testBitNat_toNatBits, dite_eq_left i.isLt]
  rw [eq]
  exact hy

/-- The structure claim is addressed by the original expert and block,
independently of the expert's compact slot. -/
@[expose] def weightClaim (r : Request) (root : Hash256) (b : Bank)
    (i : Fin r.scores.size) (j : Fin r.xs.size) : HoloStructureClaim GF192Word (modelBits r) :=
  ⟨root, gf192RingModel.ofBoolVec (addressBits _ i.val),
    gf192RingModel.ofBoolVec (addressBits _ j.val), blockWord (b (i.val * r.xs.size + j.val))⟩

@[expose] def checkModel (r : Request) (root : Hash256) (b : Bank)
    (mp : SteinerMultiproof256) : Bool :=
  SteinerBatch.check (height r) root (addresses r) ((addresses r).map (modelLeaf r b)) mp

@[expose] def ModelCollision (r : Request) (model b : Bank) : Prop :=
  BindingCollision (height r) (modelLeaf r model) (addresses r) ((addresses r).map (modelLeaf r b))

structure Authenticated (r : Request) (model b : Bank) : Prop where
  same : ∀ i ∈ r.ids, weights r b i.val = weights r model i.val
  holds : ∀ i ∈ r.ids, ∀ j : Fin r.xs.size,
    let cl := weightClaim r (modelTree r model).root b i j
    cl.vk = (modelTree r model).root ∧ cl.Holds gf192RingModel (modelMatrix r model) ∧
      cl.gamma = blockWord ((weights r b i.val)[j.val]'(by rw [weights, Array.size_ofFn]; exact j.isLt))

/-- At Boolean addresses the decider is a Merkle multiproof. It need not
evaluate the whole model MLE. A discrepancy gives two verifying paths
with an explicit collision at the disputed model address. -/
theorem checkModel_sound (r : Request) (model b : Bank) (mp : SteinerMultiproof256)
    (ok : checkModel r (modelTree r model).root b mp = true) :
    Authenticated r model b ∨ ModelCollision r model b := by
  rcases binding_sound _ (modelLeaf r model) _ _ mp ok with good | col
  · left
    have agree (i : Fin r.scores.size) (hi : i ∈ r.ids) (j : Fin r.xs.size) :
        b (i.val * r.xs.size + j.val) = model (i.val * r.xs.size + j.val) := by
      let a := i.val * r.xs.size + j.val
      have mem : a ∈ addresses r := List.mem_flatMap.mpr
        ⟨i, hi, List.mem_map.mpr ⟨j.val, List.mem_range.mpr j.isLt, rfl⟩⟩
      have eq := good a (modelLeaf r b a) (by
        rw [← List.map_prod_left_eq_zip]
        exact List.mem_map_of_mem mem)
      have lt : a < r.scores.size * r.xs.size := address_lt r i j
      simp only [modelLeaf, lt, ↓reduceIte] at eq
      have words := congrArg (fun h : Hash256 => readBlock ⟨h.w0, h.w1, h.w2⟩) eq
      change readBlock (blockWord (b a)) = readBlock (blockWord (model a)) at words
      rwa [readBlock_word, readBlock_word] at words
    constructor
    · intro i hi
      exact congrArg Array.ofFn (funext (agree i hi))
    · intro i hi j
      refine ⟨rfl, ?_, ?_⟩
      · have fi : i.val < 2 ^ modelBits r := Nat.lt_of_lt_of_le i.isLt
          (Nat.le_trans (Nat.le_max_left ..) (circuitDepth_fits _))
        have fj : j.val < 2 ^ modelBits r := Nat.lt_of_lt_of_le j.isLt
          (Nat.le_trans (Nat.le_max_right ..) (circuitDepth_fits _))
        simp only [HoloStructureClaim.Holds, weightClaim, mle2_agrees_on_bool,
          modelMatrix, addressBits_read fi, addressBits_read fj, i.isLt, j.isLt,
          and_self, ↓reduceIte, agree i hi j]
      · simp only [weightClaim, weights, Array.getElem_ofFn]
  · exact .inr col

/-- Domain separation (`tag = 1` vs `tag = 0`) guarantees no in-bounds model block
(even an all-zero payload with `scale = 0`) can collide with an out-of-bounds padding leaf,
and in-bounds `modelLeaf` values determine the exact 17-byte `OcpMxBlock17`. -/
theorem modelLeaf_domain_and_injective (r : Request) (b₁ b₂ : Bank) :
    (∀ a pad, a < r.scores.size * r.xs.size → r.scores.size * r.xs.size ≤ pad →
      modelLeaf r b₁ a ≠ modelLeaf r b₂ pad) ∧
    (∀ a, a < r.scores.size * r.xs.size →
      (modelLeaf r b₁ a = modelLeaf r b₂ a ↔ b₁ a = b₂ a)) := by
  refine ⟨?_, ?_⟩
  · intro a pad ha hpad hEq
    have hNot : ¬ (pad < r.scores.size * r.xs.size) := by omega
    simp only [modelLeaf, ha, hNot, ↓reduceIte, wordLeaf_injective] at hEq
    exact (show (1 : UInt64) ≠ 0 by decide) hEq.1
  · intro a ha
    simp only [modelLeaf, ha, ↓reduceIte, wordLeaf_injective, true_and, blockWord_injective]

/-- `checkModel` depends only on the active expert addresses `addresses r`:
mutating unselected expert blocks in `b` does not affect `checkModel`. -/
theorem checkModel_active_only (r : Request) (root : Hash256) (b₁ b₂ : Bank)
    (mp : SteinerMultiproof256)
    (same : ∀ i ∈ r.ids, weights r b₁ i.val = weights r b₂ i.val) :
    checkModel r root b₁ mp = checkModel r root b₂ mp := by
  unfold checkModel
  refine congrArg (fun ls => SteinerBatch.check (height r) root (addresses r) ls mp) ?_
  apply List.map_congr_left
  intro a ha
  obtain ⟨i, hi, hm⟩ := List.mem_flatMap.mp ha
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hm
  have hjLt : j < r.xs.size := List.mem_range.mp hj
  have hBlk : b₁ (i.val * r.xs.size + j) = b₂ (i.val * r.xs.size + j) := by
    have hArr := congrArg (fun arr : Array OcpMxBlock17 => arr[j]?) (same i hi)
    simpa [weights, hjLt] using hArr
  have hLt := address_lt r i ⟨j, hjLt⟩
  simp [modelLeaf, hLt, hBlk]

/-- Completeness of `checkModel`: any bank `b` agreeing with `model` on the active experts
passes `checkModel` with the canonical `SteinerBatch.pack` multiproof and has no `ModelCollision`. -/
theorem checkModel_complete (r : Request) (model b : Bank)
    (same : ∀ i ∈ r.ids, weights r b i.val = weights r model i.val) :
    checkModel r (modelTree r model).root b
      (SteinerBatch.pack (modelTree r model) (addresses r)) = true ∧
    ¬ ModelCollision r model b := by
  have hLeaves : (addresses r).map (modelLeaf r b) = (addresses r).map (modelLeaf r model) := by
    apply List.map_congr_left
    intro a ha
    obtain ⟨i, hi, hm⟩ := List.mem_flatMap.mp ha
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hm
    have hjLt : j < r.xs.size := List.mem_range.mp hj
    have hBlk : b (i.val * r.xs.size + j) = model (i.val * r.xs.size + j) := by
      have hArr := congrArg (fun arr : Array OcpMxBlock17 => arr[j]?) (same i hi)
      simpa [weights, hjLt] using hArr
    simp [modelLeaf, address_lt r i ⟨j, hjLt⟩, hBlk]
  unfold checkModel ModelCollision modelTree
  rw [hLeaves]
  exact binding_complete (height r) (modelLeaf r model) (addresses r) (addresses_fit r)

/-- Tamper rejection of `checkModel`: if `checkModel` accepts a bank `b` that differs from `model`
on any active expert block (payload nibble or scale byte), `ModelCollision r model b` holds. -/
theorem checkModel_tamper_collision (r : Request) (model b : Bank) (mp : SteinerMultiproof256)
    (ok : checkModel r (modelTree r model).root b mp = true)
    (tamper : ∃ i ∈ r.ids, weights r b i.val ≠ weights r model i.val) :
    ModelCollision r model b := by
  rcases checkModel_sound r model b mp ok with auth | col
  · obtain ⟨i, hi, ne⟩ := tamper
    exact False.elim (ne (auth.same i hi))
  · exact col

end Aurora.Exec.CatgradMosaicMxfp4
end
