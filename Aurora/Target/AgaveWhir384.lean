module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Target.AgaveAprofHash
public import Aurora.Target.AgaveGf192
public import Aurora.Target.AgaveVaultAbi
public import Aurora.Target.SbpfStrictElf

/-!
# On-chain Scaled384 terminal opening

A single terminal group with two variables, rate exponent three and four
queries fits one signed transaction. The account owner and two signatures
authorize initialization. Root, evaluation point, claim and authority stay
pinned for the lifetime of that account. Acceptance consumes the opening.

The proof is the existing Circuit384.Wire.stageWords encoding. It contains
two Gruen pairs, a child root, an OOD response, four rows, four indices, a
sibling count and four sibling hashes. Only the low bit of each position
is free because each query occupies a disjoint pair. The verifier derives
that bit from the duplex before replaying the Steiner frontier.
-/

set_option autoImplicit false
public section
namespace Aurora.Target.ChainPackage
open Aurora.Target.SbpfV3
open VaultAbi (account copyWords sameWords setWord eqImm eqByte success)

namespace Whir384

/-- Public data is six root limbs, two GF192 coordinates and the expected
evaluation, all at increasing little-endian word offsets. -/
abbrev publicWords := 15
abbrev proofWords := 2*6 + 6 + 3 + 4*4*3 + 4*6 + 4 + 1 + 4*6
abbrev stateBytes := 8 + 8*publicWords + 32
abbrev initBytes := 8 + 8*publicWords
abbrev verifyBytes := 8 + 8*proofWords
abbrev domain : UInt64 := 0x5641554c54

/-- The first scratch word is at -2560, after the permutation and field
arithmetic work areas. All offsets in this namespace count u64 words. -/
@[expose] def w (i : Nat) : UInt16 := UInt16.ofNat (65536 - 2560 + 8*i)

abbrev root := 0
abbrev x := 6
abbrev y := 9
abbrev claim := 12
abbrev proof := 16
abbrev childRoot := proof + 12
abbrev ood := childRoot + 6
abbrev rows := ood + 3
abbrev salts := rows + 48
abbrev indices := salts + 24
abbrev siblings := indices + 5
abbrev seed := proof + proofWords
abbrev r0Seed := seed + 6
abbrev r1Seed := r0Seed + 6
abbrev draw := r1Seed + 6
abbrev querySeed := draw + 6
abbrev sampled := querySeed + 6
abbrev leaves := sampled + 6
abbrev tmp := leaves + 24
abbrev arg := tmp + 3
abbrev u := arg + 3
abbrev v := u + 3
abbrev weight := v + 3

theorem layout :
    siblings + 4*6 = proof + proofWords ∧
    proofWords = 122 ∧ stateBytes = 160 ∧ initBytes = 128 ∧ verifyBytes = 984 ∧
    2560 - 8*(weight + 3) ≥ 16 := by decide

/-- All staged inputs, chaining digests and field temporaries use this
word interval. Its last byte precedes the call descriptor slab at −1024. -/
theorem w_signed (i : Nat) (hi : i < weight+3) :
    (w i).toNat = 65536 - 2560 + 8*i ∧
    65536 - 2560 ≤ (w i).toNat ∧ (w i).toNat + 8 ≤ 65536 - 856 := by
  have lim : weight+3 = 213 := rfl
  rw [w, UInt16.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  omega

/-- Both direct instruction loads and loads in the extended vault are
well inside the positive half of a signed instruction displacement. -/
theorem source_bounds (i j : Nat) (hi : i < publicWords) (hj : j < proofWords) :
    96 + i*8 + 8 ≤ 216 ∧ 16 + j*8 + 8 ≤ 8 + verifyBytes ∧
    2560 + i*8 + 8 ≤ 2680 ∧ 2680 + j*8 + 8 ≤ 3656 ∧ 3656 < 32768 := by
  change i < 15 at hi
  change j < 122 at hj
  change _ ∧ _ ≤ 992 ∧ _ ∧ _ ∧ _
  omega

theorem end_words :
    (w (weight+2)).toNat + 8 ≤ 65536 - 856 ∧
    2560 + 14*8 + 8 ≤ 2680 ∧ 2680 + 121*8 + 8 ≤ 3656 :=
  ⟨(w_signed _ (Nat.lt_succ_self (weight+2))).2.2,
   (source_bounds 14 121 (by decide) (by decide)).2.2.1,
   (source_bounds 14 121 (by decide) (by decide)).2.2.2.1⟩

@[expose] def equal (a b n : Nat) : List SbpfInsn :=
  .mov32Imm .r0 1 :: sameWords .r10 (w a).toNat .r10 (w b).toNat n

@[expose] def fieldAdd (dst a b : Nat) := gfAddCode (w dst) (w a) (w b)
@[expose] def fieldMul (dst a b : Nat) := gfMulCode (w dst) (w a) (w b)

/-- CircuitFS.step, preserving six chaining words through every challenge. -/
@[expose] def step (dst prev : Nat) (label : UInt64)
    (ws : List (List SbpfInsn)) : List SbpfInsn :=
  Aprof.fragHash 17 6 false
    ([emitLoadImm64 .r1 .r2 0x324653525541, emitLoadImm64 .r1 .r2 label,
      [.mov32Imm .r1 (UInt32.ofNat ws.length)]] ++ Aprof.stackWords (w prev) 6 ++ ws)
    (w dst) 6

@[expose] def transcript : List SbpfInsn :=
  step seed root domain (Aprof.stackWords (w x) 9) ++
  step r0Seed seed 0x53554348 (Aprof.stackWords (w proof) 6) ++
  step r1Seed r0Seed 0x53554348 (Aprof.stackWords (w (proof+6)) 6) ++
  step draw r1Seed 0x4f4f44 (Aprof.stackWords (w childRoot) 6) ++
  step querySeed draw 0x594f4f44 (Aprof.stackWords (w ood) 3)

@[expose] def checkIndex (i : Nat) : List SbpfInsn :=
  step sampled querySeed 0x515259 [[.mov32Imm .r1 (UInt32.ofNat i)]] ++
  [.mov32Imm .r0 1, .ldxdw .r1 .r10 (w sampled), .mov32Imm .r2 1, .and64 .r1 .r2,
   .add64Imm .r1 (UInt32.ofNat (2*i)), .ldxdw .r2 .r10 (w (indices+i)),
   .xor64 .r1 .r2, .jeqImm .r1 0 1, .exit]

@[expose] def rowHashSaltedCode (dst salt row fields : Nat) : List SbpfInsn :=
  Aprof.fragHash 13 0x100 true
    ([.mov32Imm .r1 0x57485233] :: (Aprof.stackWords (w salt) 6 ++ Aprof.stackWords (w row) (3*fields)))
    (w dst) 6

@[expose] def rowHash (dst row fields : Nat) : List SbpfInsn :=
  Aprof.fragHash 13 0x100 true
    ([.mov32Imm .r1 0x57485232] :: Aprof.stackWords (w row) (3*fields)) (w dst) 6

/-- Invoke the shared internal hash on the corresponding scratch words. -/
@[expose] def parent (dst left right : Nat) : List SbpfInsn :=
  Aprof.join384 (w dst) (w left) (w right)

/-- The row, salt and sibling are consumed once. Swap the two local copies when
the selected index is odd, then compress without a data-dependent hash count. -/
@[expose] def pair (i : Nat) : List SbpfInsn :=
  let leaf := leaves + 6*i
  let aux := siblings + 6*i
  let swap : List SbpfInsn := (List.range 6).flatMap fun j =>
    [.ldxdw .r1 .r10 (w (leaf+j)), .ldxdw .r2 .r10 (w (aux+j)),
     .stxdw .r10 .r2 (w (leaf+j)), .stxdw .r10 .r1 (w (aux+j))]
  rowHashSaltedCode leaf (salts+6*i) (rows+12*i) 4 ++
  [.ldxdw .r1 .r10 (w (indices+i)), .mov32Imm .r2 1, .and64 .r1 .r2,
    .jeqImm .r1 0 (UInt16.ofNat swap.length)] ++ swap ++ parent leaf leaf aux

@[expose] def authenticate : List SbpfInsn :=
  [.mov32Imm .r0 1, .ldxdw .r1 .r10 (w (indices+4)), .jeqImm .r1 4 1, .exit] ++
  (List.range 4).flatMap checkIndex ++ (List.range 4).flatMap pair ++
  parent leaves leaves (leaves+6) ++ parent (leaves+12) (leaves+12) (leaves+18) ++
  parent leaves leaves (leaves+12) ++ equal leaves root 6 ++
  rowHash sampled ood 1 ++ equal sampled childRoot 6

/-- Characteristic two gives g₁ = claim + g₂. The running claim is updated
only in scratch. The equality polynomial multiplies by 1 + coordinate + r. -/
@[expose] def gruen (p coord challenge : Nat) (first : Bool) : List SbpfInsn :=
  fieldMul tmp challenge (p+3) ++ fieldAdd tmp tmp (p+3) ++ fieldAdd tmp tmp claim ++
  fieldMul tmp tmp challenge ++ fieldAdd claim p tmp ++
  fieldAdd arg coord challenge ++
  [.ldxdw .r1 .r10 (w arg), .mov32Imm .r2 1, .xor64 .r1 .r2, .stxdw .r10 .r1 (w arg)] ++
  if first then Aprof.saveWords (w weight) (w arg) 3 else fieldMul weight weight arg

@[expose] def mix (dst a b r : Nat) : List SbpfInsn :=
  fieldAdd tmp a b ++ fieldMul tmp tmp r ++ fieldAdd dst a tmp

@[expose] def checkRow (i : Nat) : List SbpfInsn :=
  let a := rows+12*i
  mix u a (a+3) r0Seed ++ mix v (a+6) (a+9) r0Seed ++
  mix u u v r1Seed ++ equal u ood 3

@[expose] def terminal : List SbpfInsn :=
  gruen proof x r0Seed true ++ gruen (proof+6) y r1Seed false ++
  fieldMul tmp weight ood ++ equal claim tmp 3 ++
  (List.range 4).flatMap checkRow

end Whir384

open Whir384 in
/-- Reusable verifier splice. Bases must be in r6..r9 and offsets must fit
signed loads through the last byte of each mapped range. The caller pins
120 public bytes and supplies exactly 976 proof bytes. Inputs remain read-only.
Valid proofs fall through, failures exit with status one. Scratch lies in
[r10-4096,r10-1048), preserving all four callee-saved registers. -/
@[expose] def verifyAgaveWhir384 (publicBase : SbpfReg) (publicOff : Nat)
    (proofBase : SbpfReg) (proofOff : Nat) : List SbpfInsn :=
  let stable := fun (r : SbpfReg) => (r == .r6 || r == .r7 || r == .r8 || r == .r9)
  if stable publicBase && stable proofBase &&
      decide (publicOff + 8*publicWords ≤ 32768 ∧ proofOff + 8*proofWords ≤ 32768) then
    copyWords .r10 (w root).toNat publicBase publicOff publicWords ++
    copyWords .r10 (w proof).toNat proofBase proofOff proofWords ++
    transcript ++ authenticate ++ terminal
  else [.mov32Imm .r0 1, .exit]

theorem verifyAgaveWhir384_rejects_wrap (a b : SbpfReg) (s t : Nat)
    (bad : 32768 < s + 8*Whir384.publicWords ∨ 32768 < t + 8*Whir384.proofWords) :
    verifyAgaveWhir384 a s b t = [.mov32Imm .r0 1, .exit] := by
  unfold verifyAgaveWhir384
  dsimp only
  rw [ite_eq_right]
  intro h
  have both := of_decide_eq_true (Bool.and_eq_true_iff.mp h).2
  omega

namespace Whir384

/-- r6 is the state header, r7 the instruction length, r9 the authority
header. Both pointers saved by the cursor remain valid across hashing. -/
@[expose] def pinAccount : List SbpfInsn :=
  eqImm .r7 8 0 ++ eqByte .r6 1 1 ++ sameWords .r6 40 .r7 (8+initBytes) 4 ++
  ((List.range (stateBytes/8)).flatMap fun i => eqImm .r6 (88+8*i) 0) ++
  copyWords .r6 96 .r7 16 publicWords ++ copyWords .r6 216 .r9 8 4 ++
  setWord .r6 88 1 ++ success

@[expose] def verify : List SbpfInsn :=
  [.jeqImm .r1 (UInt32.ofNat verifyBytes) 1, .exit] ++ eqImm .r7 8 1 ++ eqImm .r6 88 1 ++
  sameWords .r6 40 .r7 (8+verifyBytes) 4 ++ sameWords .r6 216 .r9 8 4 ++
  verifyAgaveWhir384 .r6 96 .r7 16 ++ setWord .r6 88 2 ++ success

@[expose] def entry : List SbpfInsn :=
  agaveCursor 2 ++ [account .r6 0, account .r9 1] ++
  eqByte .r6 2 1 ++ eqByte .r6 3 0 ++ eqImm .r6 80 (UInt32.ofNat stateBytes) ++
  eqByte .r9 1 1 ++
  [.ldxdw .r1 .r7 0, .jneImm .r1 (UInt32.ofNat initBytes) (UInt16.ofNat pinAccount.length)] ++
  pinAccount ++ verify

end Whir384

@[expose] def agaveWhir384Program : List SbpfInsn := Whir384.entry

@[expose] def agaveWhir384Elf : ByteArray :=
  emitStrictSbpfV3Elf [] agaveWhir384Program

end Aurora.Target.ChainPackage
end
