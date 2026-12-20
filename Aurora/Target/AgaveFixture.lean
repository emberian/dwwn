module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Target.AgaveAuthorization
public import Aurora.Target.AgaveVOp

/-! A closed Agave v1 fixture. Prove aligned reads symbolically so that the
kernel never constructs or traverses a 31,280-byte buffer. -/

set_option autoImplicit false
public section
namespace Aurora.Target.ChainPackage
open Aurora.Mounts.SvmMount

/-- Pack a fixed-length input by aligned byte offsets. Materialize a word
at a time, exposing every byte to the ordinary mounted read path. -/
private def image (words : Nat → UInt64) (n : Nat) : ByteArray :=
  ⟨Array.ofFn fun i : Fin n =>
    (storeLE64 (zeroBytes 8) 0 (words (i.val - i.val % 8)) 8).get! (i.val % 8)⟩

private theorem image_size (words : Nat → UInt64) (n : Nat) : (image words n).size = n :=
  Array.size_ofFn

private theorem image_load (words : Nat → UInt64) (n x : Nat) (ha : x % 8 = 0)
    (hx : x + 8 ≤ n) : loadLE64 (image words n) x 8 = words x := by
  let block := storeLE64 (zeroBytes 8) 0 (words x) 8
  have bytes : ∀ k, k < 8*1 → (image words n).get! (x+k) = block.get! (0+k) := by
    intro k hk
    have h : x+k < (image words n).data.size := by
      change x+k < (image words n).size
      rw [image_size]
      omega
    change (image words n).data[x+k]! = _
    rw [getElem!_pos (image words n).data (x+k) h]
    have mod : (x+k) % 8 = k := by omega
    simp only [image, Array.getElem_ofFn, mod, Nat.add_sub_cancel, Nat.zero_add, block]
  have first := (words_iff_get! _ _ x 0 1).mpr bytes 0 (by decide)
  change loadLE64 (image words n) x 8 = loadLE64 block 0 8 at first
  exact first.trans (loadLE64_storeLE64_same _ _ _ (by simp [zeroBytes, ByteArray.size]))

/-- An aligned parameter fixture with three distinct keys, rent-epoch
sentinels, and an arithmetic statement on all four proposed root limbs. -/
private def sampleWord : Nat → UInt64
  | 0 => 3
  | 8 => 0x100ff
  | 16 => 11
  | 48 | 31248 => 13
  | 80 | 10528 | 20864 => 10000000
  | 88 | 31128 => 112
  | 96 | 31136 => 1
  | 104 | 31144 => 2
  | 112 | 31152 => 3
  | 120 | 31160 => 4
  | 128 => 5
  | 136 => 9
  | 144 | 10464 => 31
  | 176 | 20800 => 37
  | 10448 | 20784 | 31120 => 0xffffffffffffffff
  | 10456 => 0x1ff
  | 20792 => 0xff
  | 31168 => 8
  | 31176 => 13
  | 31184 => 80
  | 31192 => 80
  | 31200 => 6
  | 31208 => 10
  | 31216 => 7
  | 31224 => 11
  | 31232 => 77
  | 31240 => 76
  | _ => 0

def agaveFixture : ByteArray := image sampleWord 31280

theorem agaveFixture_full : 31280 ≤ agaveFixture.size :=
  Nat.le_of_eq (image_size sampleWord 31280).symm

theorem agaveFixture_authorized : vaultAuthorized agaveFixture = true := by
  apply (vaultAuthorized_iff _ agaveFixture_full).mpr
  have keys (x y : Nat) (hx : x + 32 ≤ 31280) (hy : y + 32 ≤ 31280) :
      agaveFixture.extract x (x+32) = agaveFixture.extract y (y+32) ↔ _ :=
    (words4_iff_bytes32 agaveFixture x y (Nat.le_trans hx agaveFixture_full)
      (Nat.le_trans hy agaveFixture_full)).symm
  rw [keys 48 31248 (by decide) (by decide), keys 144 10464 (by decide) (by decide),
      keys 176 20800 (by decide) (by decide), keys 96 31136 (by decide) (by decide)]
  simp (disch := decide) only [agaveFixture, image_load]
  decide

theorem agaveFixture_tied :
    agaveFixture.extract 96 128 = agaveFixture.extract 31136 31168 ∧
    (loadLE64 agaveFixture 31200 8).toNat = (loadLE64 agaveFixture 128 8).toNat + 1 ∧
    (loadLE64 agaveFixture 31208 8).toNat = (loadLE64 agaveFixture 136 8).toNat + 1 :=
  (vaultAuthorized_bindings agaveFixture agaveFixture_full agaveFixture_authorized).2.2.2

theorem agaveFixture_words :
    vaultInputWords agaveFixture = [1,2,3,4,8,13,80,80,6,10,7,11,77,76] := by
  simp (disch := decide) only [vaultInputWords, VaultLive.readWordsFrom, agaveFixture, List.range_succ, List.range_zero,
    List.map_cons, List.map_nil, List.cons_append, List.nil_append, image_load]
  rfl

/-- The serializer made every checked field available, even beyond
an early rejection. -/
theorem agaveFixture_readable :
    AgaveBuffer agaveFixture ∧
    checksReadable agaveFixture (vaultHeaders ++ vaultSignature ++ vaultBindings) := by
  refine ⟨agaveBuffer_full _ agaveFixture_full, checksReadable_full _ _ ?_⟩
  have bound : ∀ g ∈ vaultHeaders ++ vaultSignature ++ vaultBindings, g.need ≤ 31280 := by decide
  exact fun g hg => Nat.le_trans (bound g hg) agaveFixture_full

/-- A wrapped cursor passes the modular difference test but must not authorize. -/
theorem agaveFixture_reject_wrapped_cursor :
    let last := storeLE64 agaveFixture 136 0xffffffffffffffff 8
    let bad := storeLE64 last 31208 0 8
    (loadLE64 bad 31208 8 - loadLE64 bad 136 8 = 1) ∧ vaultAuthorized bad = false := by
  intro last bad
  have full := agaveFixture_full
  have hLast : last.size = agaveFixture.size := size_storeLE64 _ _ _ _
  have hBad : bad.size = agaveFixture.size := (size_storeLE64 ..).trans hLast
  have hOld : loadLE64 bad 136 8 = 0xffffffffffffffff := by
    exact (loadLE64_storeLE64_other last 31208 136 0 (by decide)).trans
      (loadLE64_storeLE64_same _ _ _ (by omega))
  have hNew : loadLE64 bad 31208 8 = 0 :=
    loadLE64_storeLE64_same last _ _ (by omega)
  constructor
  · rw [hOld, hNew]
    decide
  · rw [Bool.eq_false_iff]
    intro h
    have step := (vaultAuthorized_bindings bad (by omega) h).2.2.2.2.2
    rw [hOld, hNew] at step
    exact (by decide : ¬ (0 : UInt64).toNat = (0xffffffffffffffff : UInt64).toNat + 1) step

end Aurora.Target.ChainPackage
end
