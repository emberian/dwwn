module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Target.AgaveHashBlock
public import Aurora.Target.AgaveBonsaiMetadata
public import Aurora.Protocol.DreggFi.VaultAndBdlop

/-! The executed seven-node Merkle expression and the public Bonsai vault
commitment agree at every admissible account and instruction position in
the contiguous ABI. Addresses are never narrowed to 16-bit displacements. -/

set_option autoImplicit false
public section
namespace Aurora.Target.ChainPackage
open Aurora.Prelude Aurora.Target.SbpfV3 Aurora.Mounts.SvmMount
open Aurora.Protocol.DreggFiSpine Aurora.Exec.KeccakDuplexMerkle

namespace Bonsai

/-- Recover the data fields used by the protocol. The first two words are
the initialization flag and the PDA bump, outside the private vault opening. -/
@[expose] def opening (b : ByteArray) (x : Nat) : BonsaiVault where
  vaultId := loadLE64 b (x+16) 8
  custody := ⟨read32 b (x+48), read32 b (x+80), read32 b (x+112)⟩
  mandateDigest := read32 b (x+144)
  portfolioDigest := read32 b (x+176)
  mmrCursor := loadLE64 b (x+24) 8
  spentWindowBitmap := loadLE64 b (x+32) 8
  tachyonEpoch := loadLE64 b (x+40) 8
  salt := read32 b (x+208)

/-- The counter guards precede this block. The branch for the current
opening never reads instruction bytes. -/
@[expose] def statement (next : Bool) (b : ByteArray) (x ix : Nat) : BonsaiVault :=
  let v := opening b x
  if next then {v with
    portfolioDigest := read32 b (ix+64), mmrCursor := v.mmrCursor + 1,
    tachyonEpoch := v.tachyonEpoch + 1}
  else v

private structure Ready (b : ByteArray) (x ix : Nat) (r : Regs) (s : ByteArray) : Prop where
  stack : s.size = 4096
  frame : r 10 = stackRegionStart + 4096
  data : r 8 = inputRegionStart + UInt64.ofNat x
  packet : r 7 = inputRegionStart + UInt64.ofNat ix
  valid : x + 240 ≤ b.size
  bound : b.size < 2^32

variable {b s t : ByteArray} {x ix : Nat} {r u : Regs}

private theorem Ready.advance (a : Ready b x ix r s) (reg : Preserves r u)
    (size : t.size = 4096) : Ready b x ix u t :=
  ⟨size, (reg _ (by decide)).trans a.frame, (reg _ (by decide)).trans a.data,
    (reg _ (by decide)).trans a.packet, a.valid, a.bound⟩

private theorem Ready.field (a : Ready b x ix r s) (off : Nat) (h : off ≤ 208) :
    Reads (.r8,off) (read32 b (x+off)) b r s :=
  Reads.input _ _ _ _ x off (by decide) a.data (by omega)
    (by have := a.valid; omega) a.bound

private theorem Ready.portfolio (a : Ready b x ix r s) (next : Bool)
    (packet : next = true → ix + 96 ≤ b.size) :
    Reads (if next then (.r7,64) else (.r8,176))
      (if next then read32 b (ix+64) else read32 b (x+176)) b r s := by
  cases next with
  | false => exact a.field 176 (by decide)
  | true =>
    exact Reads.input _ _ _ .r7 ix 64 (by decide) a.packet (by decide) (packet rfl) a.bound

private theorem Ready.localRead (a : Ready b x ix r s) (depth : Nat) (lo : 32 ≤ depth)
    (hi : depth ≤ 352) {v : Hash256} (h : read32 s (4096-depth) = v) :
    Reads (localPtr depth) v b r s :=
  Reads.stack r b s depth lo hi a.frame h

private theorem before_table (s : ByteArray) (at' : Nat) (x : Hash256)
    (h : at'+32 ≤ 4000) (i : Nat) (hi : 4000 ≤ i) :
    (put32 s at' x).get! i = s.get! i := by
  simp (disch := omega) only [put32, storeLE64, get_storeLE_other]

private theorem finish (H : Hash256 → Hash256 → Hash256) (next : Bool) (b : ByteArray) (x ix : Nat) :
    let keys := H (H ⟨0x424f4e534149,1,0,0⟩ (read32 b (x+48)))
      (H (read32 b (x+80)) (read32 b (x+112)))
    let state := H (metadataWords next b x) (read32 b (x+208))
    let portfolio := if next then read32 b (ix+64) else read32 b (x+176)
    H (H keys state) (H (read32 b (x+144)) portfolio) =
      commitBonsaiVault H (statement next b x ix) := by
  cases next <;> rfl

/-- Every node follows the selected register and displacement in the emitted
code. The seven checked calls cost 7·151 CU and execute 7·34 instructions. -/
private theorem tree (next : Bool) (start : Ready b x ix r s)
    (ht : read32 s 3744 = ⟨0x424f4e534149,1,0,0⟩) (hm : read32 s 3776 = metadataWords next b x)
    (packet : next = true → ix + 96 ≤ b.size) :
    ∃ u t, Executes ((nodes next).flatMap node) 238 1057 b r s u t ∧
      Preserves r u ∧ u 0 = 0 ∧ t.size = 4096 ∧
      read32 t 3968 = commitBonsaiVault defaultCompress256 (statement next b x ix) ∧
      ∀ i, 4000 ≤ i → i < 4096 → t.get! i = s.get! i := by
  obtain ⟨r₁,s₁,run₁,n₁⟩ := node_block 160 (by decide) (by decide)
    (start.localRead 352 (by decide) (by decide) ht) (start.field 48 (by decide)) start.frame start.stack
  have a₁ := start.advance n₁.same n₁.size
  obtain ⟨r₂,s₂,run₂,n₂⟩ := node_block 192 (by decide) (by decide)
    (a₁.field 80 (by decide)) (a₁.field 112 (by decide)) a₁.frame a₁.stack
  have a₂ := a₁.advance n₂.same n₂.size
  have d₁ := (n₂.keep 160 (by decide) (by decide) (by decide)).trans n₁.digest
  obtain ⟨r₃,s₃,run₃,n₃⟩ := node_block 224 (by decide) (by decide)
    (a₂.localRead 160 (by decide) (by decide) d₁) (a₂.localRead 192 (by decide) (by decide) n₂.digest)
    a₂.frame a₂.stack
  have a₃ := a₂.advance n₃.same n₃.size
  have md := (n₃.keep 320 (by decide) (by decide) (by decide)).trans
    ((n₂.keep 320 (by decide) (by decide) (by decide)).trans
      ((n₁.keep 320 (by decide) (by decide) (by decide)).trans hm))
  obtain ⟨r₄,s₄,run₄,n₄⟩ := node_block 256 (by decide) (by decide)
    (a₃.localRead 320 (by decide) (by decide) md) (a₃.field 208 (by decide)) a₃.frame a₃.stack
  have a₄ := a₃.advance n₄.same n₄.size
  have keys := (n₄.keep 224 (by decide) (by decide) (by decide)).trans n₃.digest
  obtain ⟨r₅,s₅,run₅,n₅⟩ := node_block 288 (by decide) (by decide)
    (a₄.localRead 224 (by decide) (by decide) keys) (a₄.localRead 256 (by decide) (by decide) n₄.digest)
    a₄.frame a₄.stack
  have a₅ := a₄.advance n₅.same n₅.size
  obtain ⟨r₆,s₆,run₆,n₆⟩ := node_block 320 (by decide) (by decide)
    (a₅.field 144 (by decide)) (a₅.portfolio next packet) a₅.frame a₅.stack
  have a₆ := a₅.advance n₆.same n₆.size
  have body := (n₆.keep 288 (by decide) (by decide) (by decide)).trans n₅.digest
  obtain ⟨r₇,s₇,run₇,n₇⟩ := node_block 128 (by decide) (by decide)
    (a₆.localRead 288 (by decide) (by decide) body) (a₆.localRead 320 (by decide) (by decide) n₆.digest)
    a₆.frame a₆.stack
  have run := run₁.append (run₂.append (run₃.append (run₄.append (run₅.append (run₆.append run₇)))))
  have kept := n₁.same.trans (n₂.same.trans (n₃.same.trans
    (n₄.same.trans (n₅.same.trans (n₆.same.trans n₇.same)))))
  refine ⟨r₇,s₇,?_,kept,n₇.status,n₇.size,n₇.digest.trans (finish _ next b x ix),?_⟩
  · simp only [nodes, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    exact run
  · intro i lo hi
    rw [n₇.table i lo hi, n₆.table i lo hi, n₅.table i lo hi, n₄.table i lo hi,
      n₃.table i lo hi, n₂.table i lo hi, n₁.table i lo hi]

end Bonsai
open Bonsai

/-- Complete mounted execution of the current opening (257 steps, 1,076 CU)
and successor opening (259 steps, 1,078 CU). Preserve the full input and
every byte above the output including all saved account pointers. The cursor
and instruction offsets may be anywhere in the four-GiB input region. -/
theorem bonsaiCode_executes (next : Bool) (b s : ByteArray) (r : Regs) (x ix : Nat)
    (hs : s.size = 4096) (hm : b.size < 2^32)
    (h10 : r 10 = stackRegionStart + 4096)
    (h8 : r 8 = inputRegionStart + UInt64.ofNat x)
    (h7 : r 7 = inputRegionStart + UInt64.ofNat ix)
    (hx : x + 240 ≤ b.size) (hp : next = true → ix + 96 ≤ b.size) :
    ∃ u t, Executes (bonsaiCode next) (if next then 259 else 257) (if next then 1078 else 1076)
      b r s u t ∧ Preserves r u ∧ u 0 = 0 ∧ t.size = 4096 ∧
      t.extract 3968 4000 = hash256ToBytes (commitBonsaiVault defaultCompress256
        (statement next b x ix)) ∧
      ∀ i, 4000 ≤ i → i < 4096 → t.get! i = s.get! i := by
  obtain ⟨v, run, same⟩ := metadata_block_exact next r b s x hs h8 h10 (by omega) hm
  let tagWord : Hash256 := ⟨0x424f4e534149,1,0,0⟩
  let stack := put32 (put32 s 3744 tagWord) 3776 (metadataWords next b x)
  have start : Ready b x ix r s := ⟨hs,h10,h8,h7,hx,hm⟩
  have size : stack.size = 4096 := by unfold stack; rw [size_put32,size_put32,hs]
  have ht : read32 stack 3744 = tagWord := by
    unfold stack
    rw [read32_put32_other _ _ _ _ (by decide), read32_put32 _ _ _ (by omega)]
  have data : read32 stack 3776 = metadataWords next b x :=
    read32_put32 _ _ _ (by rw [size_put32]; omega)
  obtain ⟨u,t,exec,keep,h0,sz,digest,table⟩ := tree next (start.advance same size) ht data hp
  refine ⟨u,t,?_,Preserves.trans same keep,h0,sz,?_,?_⟩
  · have both := run.append exec
    rw [show (if next then 21 else 19) + 238 = (if next then 259 else 257) by cases next <;> rfl,
      show (if next then 21 else 19) + 1057 = (if next then 1078 else 1076) by cases next <;> rfl] at both
    exact both
  · exact (read32_extract t 3968 (by omega)).trans (congrArg hash256ToBytes digest)
  · intro i lo hi
    rw [table i lo hi]
    unfold stack
    rw [before_table _ _ _ (by decide) _ lo, before_table _ _ _ (by decide) _ lo]

namespace Bonsai
/-- A fully mapped successor block with its packet beyond the signed offset
limit. The first account begins at the ABI v1 position. -/
private theorem ready_successor :
    let b := zeroBytes 83040
    let s := zeroBytes 4096
    let r : Regs := fun i => if i = 10 then stackRegionStart + 4096
      else if i = 7 then inputRegionStart + 82944 else inputRegionStart + 96
    Ready b 96 82944 r s ∧ ∃ u t, Executes (bonsaiCode true) 259 1078 b r s u t ∧
      Preserves r u ∧ u 0 = 0 ∧ t.size = 4096 ∧
      t.extract 3968 4000 = hash256ToBytes (commitBonsaiVault defaultCompress256
        (statement true b 96 82944)) := by
  intro b s r
  have size : b.size = 83040 := Array.size_replicate
  have ready : Ready b 96 82944 r s :=
    ⟨Array.size_replicate, rfl, rfl, rfl, by rw [size]; decide, by rw [size]; decide⟩
  obtain ⟨u,t,exec,save,h0,hs,hroot,_⟩ := bonsaiCode_executes true b s r 96 82944
    ready.stack ready.bound ready.frame ready.data ready.packet ready.valid (fun _ => by rw [size]; decide)
  exact ⟨ready,u,t,exec,save,h0,hs,hroot⟩

end Bonsai

end Aurora.Target.ChainPackage
end
