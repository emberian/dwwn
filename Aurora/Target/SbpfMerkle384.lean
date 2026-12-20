module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Target.SteinerSchedule
public import Aurora.Target.AgaveAprofHash
public import Aurora.Target.AgaveCursor
public import Aurora.Target.SbpfTranscript
public import Aurora.Target.SbpfShellPacket
public import Aurora.Target.SbpfV3Verify

/-!
# Solana FlatMerkle384

Compile a public query schedule and trusted root. Each invocation supplies
the queried leaf digests followed by the Steiner auxiliaries in consumption
order, each six little-endian words. The executable reads every digest
through the loader's instruction pointer. It needs no witness values or
host-side path checks at compile time.

The Keccak-f permutation occupies words 0..78 at the low end of the stack.
Words 79..120 hold up to seven live digests, leaving the top 3,128 bytes free.
The body expects r7 at the instruction length and preserves r6..r10.
-/

set_option autoImplicit false
public section
namespace Aurora.Target.ChainPackage
open Aurora.Prelude Aurora.Exec Aurora.Target.SbpfV3 Aurora.Mounts.SvmMount

namespace SbpfSteiner

/-- A digest computation writes to slot `base`, using `width` consecutive
slots including its output. Threading the continuation through both operands
keeps emission linear even for a long unbalanced path. -/
structure Block where
  width : Nat
  reads : Nat
  bound : Nat
  emit : Nat → List SbpfInsn → List SbpfInsn

@[expose] def slot (i : Nat) := keccakFStack (79 + 6*i)

/-- Adjust the full pointer before issuing six fixed-displacement loads.
No account length is represented by a signed instruction offset. -/
@[expose] def read (j : Nat) : Block where
  width := 1
  reads := 1
  bound := j+1
  emit base k :=
    .mov64Reg .r2 .r7 :: .add64Imm .r2 (UInt32.ofNat (8 + 48*j)) ::
      ((List.range 6).flatMap fun i =>
        let off := UInt16.ofNat (8*i)
        [.ldxdw .r1 .r2 off, .stxdw .r10 .r1 (slot base + off)]) ++ k

/-- The larger operand goes first to bound live slots. Even when the right
operand executes first, the two child digests enter Keccak in tree order.
`join384` copies both children before overwriting the first live slot. -/
@[expose] def join (l r : Block) : Block where
  width := if r.width ≤ l.width then max l.width (r.width+1) else max r.width (l.width+1)
  reads := l.reads + r.reads
  bound := max l.bound r.bound
  emit base k :=
    let d := slot base
    let e := slot (base+1)
    if r.width ≤ l.width then l.emit base (r.emit (base+1) (Aprof.join384 d d e ++ k))
    else r.emit base (l.emit (base+1) (Aprof.join384 d e d ++ k))

/-- Every compared limb uses the full 64-bit expected value. -/
@[expose] def checkRoot (root : Digest384) : List SbpfInsn :=
  (SteinerSchedule.six root).zipIdx.flatMap fun (w,i) =>
    .ldxdw .r1 .r10 (slot 0 + UInt16.ofNat (8*i)) :: SbpfShell.requireWord w

/-- An exact length check runs before the first read of a digest. On
success the continuation owns the computed root at slot 0. -/
@[expose] def guarded (count : Nat) (b : Block) (root : Digest384) : List SbpfInsn :=
  .ldxdw .r1 .r7 0 :: (SbpfShell.requireEq .r1 (UInt32.ofNat (48*count)) ++
    b.emit 0 (checkRoot root))

@[expose] def assemble (count : Nat) (b : Block) (root : Digest384) : List SbpfInsn :=
  agaveCursor 0 ++ guarded count b root ++ [.mov32Imm .r0 0, .exit]

/-- Keccak-f is the only loop. Count each of its 24 rounds. A binary
tree over n input digests takes n-1 compressions. -/
@[expose] def cuBound (n : Nat) : Nat :=
  9 + 4 + 14*n + (55 + keccakFCu)*(n-1) + 60 + 2

theorem slot_bound (s i : Nat) (hs : s < 61) (hi : i < 6) :
    (slot s + UInt16.ofNat (8*i)).toNat = 61440 + 8*(79 + 6*s+i) ∧
    8*79 ≤ 8*(79 + 6*s+i) ∧ 8*(79 + 6*s+i) + 8 ≤ 4096 - 536 := by
  rw [slot, keccakFStack, UInt16.toNat_add, UInt16.toNat_ofNat', UInt16.toNat_ofNat']
  omega

theorem join_slots (l r : Block) :
    (join l r).width ≤ max l.width r.width + 1 ∧
    (join l r).width = (if l.width = r.width then l.width + 1 else max l.width r.width) := by
  simp only [join]
  split <;> split <;> omega

theorem join_bytes (a b d : UInt16) :
    (Aprof.join384 d a b).length = 55 + keccakFCode.length := by
  simp only [Aprof.join384, List.length_append, Aprof.saveWords_length,
    List.length_map, List.length_range, emitLoadImm64, List.length_cons, List.length_nil]
  omega

theorem budget_edge :
    cuBound 116 ≤ 1400000 ∧ 1400000 < cuBound 117 := by decide +kernel

/-- Larger-first evaluation needs logarithmically many scratch digests.
Doubling the scratch threshold requires two children of equal width. -/
theorem generated_pressure {vs : List Digest384} {b : Block} {digest : Digest384}
    (g : SteinerSchedule.Generates join read vs b digest) :
    2 ^ b.width ≤ 2 * b.reads := by
  induction g with
  | input i => exact Nat.le_refl 2
  | @combine l r x y _ _ hl hr =>
    rw [(join_slots l r).2]
    change _ ≤ 2 * (l.reads + r.reads)
    split
    · rename_i eq
      rw [Nat.pow_succ, eq]
      rw [eq] at hl
      omega
    · rcases Nat.le_total l.width r.width with le | le
      · rw [Nat.max_eq_right le]; omega
      · rw [Nat.max_eq_left le]; omega

/-- Every accepted program needs at most seven 48-byte digest slots,
including skew paths through a 64-level heap. -/
theorem pressure_bound {vs : List Digest384} {b : Block} {digest : Digest384}
    (g : SteinerSchedule.Generates join read vs b digest)
    (fit : b.reads ≤ 116) : b.width ≤ 7 := by
  have cost := generated_pressure g
  by_cases h : b.width ≤ 7
  · exact h
  have le := Nat.pow_le_pow_right (by decide : 0 < 2) (show 8 ≤ b.width by omega)
  omega

/-- The only possible writes are 64-bit stores relative to r10. Keep all
stores in the first 968 bytes of the frame, including Keccak scratch. -/
@[expose] def localStore : SbpfInsn → Bool
  | .stxdw d _ off => decide (d = .r10 ∧ 61440 ≤ off.toNat ∧ off.toNat ≤ 62400)
  | _ => true

theorem localStore_iff (i : SbpfInsn) :
    localStore i = true ↔
      match i with
      | .stxdw d _ off => d = .r10 ∧ 61440 ≤ off.toNat ∧ off.toNat ≤ 62400
      | _ => True := by
  cases i <;> simp [localStore]

end SbpfSteiner

open SbpfSteiner in
/-- Public configuration only. No opened leaf, sibling, host-supplied
acceptance bit or partial hash enters compilation. -/
@[expose] def compileSbpfMerkle384 (height : Nat) (indices : Array Nat) (root : Digest384) :
    Option (List SbpfInsn) := do
  guard (height ≤ 64 && 0 < indices.size && indices.size ≤ 116 &&
    Steiner384.ordered (2^height) 0 indices.toList)
  let frontier := SteinerSchedule.compile join read height indices
  let [(1,b)] := frontier.1 | none
  let count := frontier.2
  guard (b.bound ≤ count && count ≤ 116 && cuBound count ≤ 1400000)
  let code := assemble count b root
  guard (code.all localStore && checkSbpfV3With (fun _ => false) code)
  return code

/-- Serialize the supplied words unchanged. The executable checks the
length against its schedule, then recomputes the root on the VM. -/
@[expose] def encodeSbpfMerkle384 (leaves : Array Digest384) (mp : SteinerMultiproof384) :
    List UInt64 :=
  (leaves.toList ++ mp.auxHashes.toList).flatMap SteinerSchedule.six

theorem SbpfSteiner.digest_length (vs : List Digest384) :
    (vs.flatMap SteinerSchedule.six).length = 6 * vs.length := by
  induction vs with
  | nil => rfl
  | cons d vs ih =>
    rw [List.flatMap_cons, List.length_append, ih, List.length_cons, Nat.mul_succ, Nat.add_comm]
    rfl

theorem encodeSbpfMerkle384_size (leaves : Array Digest384) (mp : SteinerMultiproof384) :
    (sbpfPacketBytes (encodeSbpfMerkle384 leaves mp)).size =
      48 * (leaves.size + mp.auxHashes.size) := by
  rw [sbpfPacketBytes_size, encodeSbpfMerkle384, SbpfSteiner.digest_length, List.length_append,
    Array.length_toList, Array.length_toList, ← Nat.mul_assoc]

namespace SbpfSteiner

/-- Relation between the linear code size and the number of proof digests.
Each intermediate hash is emitted once, including the parent of two adjacent
queried leaves. The larger-first order only affects stack pressure. -/
theorem generated_size {vs : List Digest384} {b : Block} {digest : Digest384}
    (g : SteinerSchedule.Generates join read vs b digest) :
    0 < b.reads ∧ b.width ≤ b.reads ∧
    ∀ s k, (b.emit s k).length =
      14*b.reads + (55 + keccakFCode.length)*(b.reads-1) + k.length := by
  induction g with
  | input i =>
    refine ⟨Nat.zero_lt_succ 0, Nat.le_refl 1, ?_⟩
    intro s k
    have len : ((List.range 6).flatMap fun i =>
          let off := UInt16.ofNat (8*i)
          [SbpfInsn.ldxdw .r1 .r2 off, .stxdw .r10 .r1 (slot s + off)]).length = 12 := rfl
    simp only [read, List.length_append, List.length_cons, len, Nat.sub_self,
      Nat.mul_zero, Nat.add_zero, Nat.mul_one]
  | @combine l r x y _ _ ihl ihr =>
    obtain ⟨pl, wl, el⟩ := ihl
    obtain ⟨pr, wr, er⟩ := ihr
    have count : (join l r).reads = l.reads + r.reads := rfl
    refine ⟨by rw [count]; omega, ?_, ?_⟩
    · rw [(join_slots l r).2, count]
      split <;> omega
    intro s k
    have sum : l.reads+r.reads-1 = (l.reads-1)+(r.reads-1)+1 := by omega
    simp only [join, sum, Nat.mul_succ, Nat.mul_add]
    split <;> simp only [el, er, List.length_append, join_bytes] <;> omega

theorem assembled_size {vs : List Digest384} {b : Block} {digest : Digest384}
    (g : SteinerSchedule.Generates join read vs b digest)
    (root : Digest384) (count : Nat) :
    (assemble count b root).length =
      75 + 14*b.reads + (55 + keccakFCode.length)*(b.reads-1) := by
  have cur : (agaveCursor 0).length = 9 := rfl
  have check : (checkRoot root).length = 60 := rfl
  rw [assemble, List.length_append, List.length_append, cur, guarded, List.length_cons,
    List.length_append, (generated_size g).2.2, check]
  have guardLen (v) : (SbpfShell.requireEq .r1 v).length = 3 := rfl
  rw [guardLen]
  simp only [List.length_cons, List.length_nil]
  omega




/-- Useful for callers splicing the code into a checked build. The disassembly
passes the v3 verifier even with an empty syscall registry. -/
theorem compiled_shape (height : Nat) (indices : Array Nat) (root : Digest384)
    (code : List SbpfInsn) (compiled : compileSbpfMerkle384 height indices root = some code) :
    ∃ b, SteinerSchedule.compile join read height indices = ([(1,b)], b.reads) ∧
      height ≤ 64 ∧ 0 < indices.size ∧ Steiner384.ordered (2^height) 0 indices.toList = true ∧
      b.bound ≤ b.reads ∧ b.reads ≤ 116 ∧ cuBound b.reads ≤ 1400000 ∧
      code = assemble b.reads b root ∧ code.all localStore = true ∧
      checkSbpfV3With (fun _ => false) code = true := by
  unfold compileSbpfMerkle384 at compiled
  simp only [guard, Option.bind_eq_bind, pure, Pure.pure] at compiled
  split at compiled
  · rename_i shape
    simp only [Bool.and_eq_true, decide_eq_true_eq] at shape
    simp only [Option.bind_some] at compiled
    split at compiled
    · rename_i b first
      let count := (SteinerSchedule.compile join read height indices).2
      have plan : SteinerSchedule.compile join read height indices = ([(1,b)], count) :=
        Prod.ext first rfl
      simp [Option.bind_eq_some_iff, Bool.and_eq_true] at compiled
      obtain ⟨⟨bound, cap, budget⟩, ⟨stores, check⟩, rfl⟩ := compiled
      have countEq := SteinerSchedule.compile_cost join read Block.reads 1
        (fun _ => rfl) (fun _ _ => rfl) height indices b count plan
      rw [Nat.one_mul] at countEq
      unfold count at countEq plan
      rw [← countEq] at plan bound cap budget stores check ⊢
      exact ⟨b, plan, shape.1.1.1, shape.1.1.2, shape.2, bound, cap, budget, rfl, List.all_eq_true.mpr stores, check⟩
    · contradiction
  · contradiction

end SbpfSteiner

open SbpfSteiner in
/-- A compiled program consists of the public schedule and the complete
root comparison. Interpreting this very schedule with the source digests
gives the source verifier, including exact rejection of extra or missing
auxiliaries. Static validation covers every instruction of the loaded image. -/
theorem compileSbpfMerkle384_checked (mp : SteinerMultiproof384)
    (root : Digest384) (leaves : Array Digest384) (code : List SbpfInsn)
    (compiled : compileSbpfMerkle384 mp.height mp.indices root = some code)
    (sz : leaves.size = mp.indices.size) :
    ∃ b digest img,
      code = assemble b.reads b root ∧ b.width ≤ 61 ∧ cuBound b.reads ≤ 1400000 ∧
      code.length = 75 + 14*b.reads + (55 + keccakFCode.length)*(b.reads-1) ∧
      loadStrictSbpfV3 (emitStrictSbpfV3Elf [] code) = some img ∧
      img.entryPc = 0 ∧ img.words = code.map encodeInsnWord ∧
      checkSbpfV3Text (fun _ => false) img.words = true ∧
      SteinerSchedule.Generates join read (leaves.toList ++ mp.auxHashes.toList) b digest ∧
      (verifySteiner384SinglePass defaultCompress384 root leaves mp = true ↔
        (sbpfPacketBytes (encodeSbpfMerkle384 leaves mp)).size = 48*b.reads ∧ digest = root) := by
  obtain ⟨b, plan, height, ne, ordered, _, cap, budget, rfl, _, check⟩ :=
    compiled_shape _ _ root code compiled
  obtain ⟨img, loaded, pc, bytes, valid⟩ := checked_elf_reloads check
  obtain ⟨digest, gen, accepted⟩ :=
    SteinerSchedule.compile_sound join read root leaves mp b b.reads plan ne ordered height sz
  have width := pressure_bound gen cap
  refine ⟨b, digest, img, rfl, Nat.le_trans width (by decide), budget, assembled_size gen root _,
    loaded, pc, bytes, valid, gen, ?_⟩
  rw [accepted, encodeSbpfMerkle384_size]
  exact and_congr (by omega) Iff.rfl


/-- A paired opening exercises both live slots and needs no auxiliary
digest. The same compression is emitted once for the common parent. -/
theorem sbpf384_pair_witness :
    let b := SbpfSteiner.join (SbpfSteiner.read 0) (SbpfSteiner.read 1)
    let l : Digest384 := ⟨1,2,3,4,5,6⟩
    let r : Digest384 := ⟨7,8,9,10,11,0xffffffffffffffff⟩
    SteinerSchedule.Generates SbpfSteiner.join SbpfSteiner.read [l,r] b (defaultCompress384 l r) ∧
    b.width = 2 ∧ (b.emit 0 []).length = 28 + (55 + keccakFCode.length) := by
  intro b l r
  have h : SteinerSchedule.Generates SbpfSteiner.join SbpfSteiner.read [l,r] b
      (defaultCompress384 l r) := .combine (.input 0) (.input 1)
  have count : b.reads = 2 := rfl
  refine ⟨h,rfl,?_⟩
  rw [(SbpfSteiner.generated_size h).2.2, count, show 2-1 = 1 by rfl, Nat.mul_one]
  rw [List.length_nil, Nat.add_zero]

/-- The same public indices and expected root as the Cancun gate. The
rightmost queried leaf uses a left auxiliary sibling, while leaves 0 and 1
share their internal node. -/
@[expose] def demoSbpfMerkle384Input : List UInt64 :=
  let tree := SteinerSchedule.demoTree384
  let mp := packSteiner384 tree #[0,1,3]
  encodeSbpfMerkle384 (mp.indices.map fun i => tree.node (4+i)) mp

@[expose] def demoSbpfMerkle384 : Option (List SbpfInsn) :=
  compileSbpfMerkle384 2 #[0,1,3] SteinerSchedule.demoTree384.root

@[expose] def sbpfMerkle384Artifact : Option (ByteArray × ByteArray) := do
  let code ← demoSbpfMerkle384
  return (emitStrictSbpfV3Elf [] code, sbpfPacketBytes demoSbpfMerkle384Input)

@[expose] def sbpfMerkle384Checks : List (String × Bool) := Id.run do
  let root := SteinerSchedule.demoTree384.root
  let some code := demoSbpfMerkle384 | return [("sbpf-merkle384-compile", false)]
  let ws := demoSbpfMerkle384Input
  let call := runBoundSbpfPacket code
  let flip := fun (i : Nat) => ws.set i (ws.getD i 0 ^^^ 0x8000000000000000)
  return [
    ("sbpf-merkle384", call ws == some true),
    ("sbpf-merkle384-high-limb", call (flip 17) == some false),
    ("sbpf-merkle384-aux", call (flip 23) == some false),
    ("sbpf-merkle384-length", call ws.tail == some false && call (ws.concat 0) == some false),
    ("sbpf-merkle384-indices", (compileSbpfMerkle384 2 #[0,0] root).isNone &&
      (compileSbpfMerkle384 2 #[1,0] root).isNone &&
      (compileSbpfMerkle384 2 #[4] root).isNone && (compileSbpfMerkle384 2 #[] root).isNone)]

end Aurora.Target.ChainPackage
end
