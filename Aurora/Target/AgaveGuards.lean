module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Target.AgaveRun
public import Aurora.Target.AgavePredicateCore

/-! Fixed-size, non-duplicate Agave v1 accounts. The header checks precede
every dependent address calculation. All predicates run before the first store. -/

set_option autoImplicit false
public section
namespace Aurora.Target.ChainPackage
open Aurora.Mounts.SvmMount Aurora.Target.SbpfV3

/-- Tests on 64-bit fields of the serialized parameter buffer. The low bytes of
the aligned marker word hold the duplicate index and the signer/writable flags. -/
inductive VaultCheck where
  | word (off : UInt16) (value : UInt32)
  | masked (off : UInt16) (mask value : UInt32)
  | difference (a b : UInt16) (delta : UInt32)
  | nonzero (off : UInt16)
  deriving DecidableEq, Repr

namespace VaultCheck

@[expose] def test (b : ByteArray) : VaultCheck → Bool
  | .word o v => loadLE64 b o.toNat 8 == sx32 v
  | .masked o m v => (loadLE64 b o.toNat 8 &&& m.toUInt64) == sx32 v
  | .difference x y d => loadLE64 b x.toNat 8 - loadLE64 b y.toNat 8 == sx32 d
  | .nonzero o => !(loadLE64 b o.toNat 8 == 0)

/-- Address bound for a test, independent of its outcome. -/
@[expose] def need : VaultCheck → Nat
  | .word o _ | .masked o _ _ | .nonzero o => o.toNat + 8
  | .difference x y _ => max x.toNat y.toNat + 8

@[expose] def emit : VaultCheck → List SbpfInsn
  | .word o v => [.ldxdw .r1 .r6 o, .jeqImm .r1 v 1, .exit]
  | .masked o m v =>
    [.ldxdw .r1 .r6 o, .mov32Imm .r2 m, .and64 .r1 .r2, .jeqImm .r1 v 1, .exit]
  | .difference x y d =>
    [.ldxdw .r1 .r6 x, .ldxdw .r2 .r6 y, .sub64 .r1 .r2, .jeqImm .r1 d 1, .exit]
  | .nonzero o =>
    [.ldxdw .r1 .r6 o, .mov32Imm .r2 0, .jeqImm .r1 0 1, .jeqImm .r2 0 1, .exit]

end VaultCheck

/-- `r6` holds the starting address for all input loads. The splice resets
all registers affected by the authorization guards before entering the body. -/
@[expose] def startPredicate (r : Regs) : Regs :=
  setRegFn (setRegFn (setRegFn r 1 0) 2 0) 0 1

@[expose] def preparePredicate : List SbpfInsn :=
  [.mov32Imm .r1 0, .mov32Imm .r2 0, .mov32Imm .r0 1]

@[expose] def prepareStatus (err : UInt32) : List SbpfInsn :=
  [.mov32Imm .r0 err, .mov32Imm .r2 32, .lsh64 .r0 .r2]

/-- Each group fails with a single Agave built-in error number. -/
@[expose] def emitChecks (err : UInt32) (gs : List VaultCheck) : List SbpfInsn :=
  prepareStatus err ++ gs.flatMap VaultCheck.emit

/-- Short buffers are allowed to fail early. We require accessible bytes only
through the first failing check. Successfully serialized input has a trailing
32-byte program id. -/
@[expose] def checksReadable (b : ByteArray) : List VaultCheck → Prop
  | [] => True
  | g :: gs => g.need ≤ b.size ∧ (g.test b = true → checksReadable b gs)

theorem checksReadable_full (b : ByteArray) (gs : List VaultCheck)
    (h : ∀ g ∈ gs, g.need ≤ b.size) : checksReadable b gs := by
  induction gs with
  | nil => trivial
  | cons g gs ih => exact ⟨h g (.head _), fun _ => ih fun x hx => h x (.tail _ hx)⟩

variable {r : Regs} {b stack : ByteArray} {tail : List SbpfInsn} {out : UInt64 × ByteArray}

theorem returns_moveBase
    (k : Returns tail (setRegFn r 6 (r 1)) b stack out) :
    Returns (.mov64Reg .r6 .r1 :: tail) r b stack out :=
  returns_alu _ .w64 .mov 6 (.reg 1) _ rfl rfl k

private theorem returns_sub
    (k : Returns tail (setRegFn r 1 (r 1 - r 2)) b stack out) :
    Returns (.sub64 .r1 .r2 :: tail) r b stack out :=
  returns_alu _ .w64 .sub 1 (.reg 2) _ rfl rfl k

private theorem returns_and
    (k : Returns tail (setRegFn r 1 (r 1 &&& r 2)) b stack out) :
    Returns (.and64 .r1 .r2 :: tail) r b stack out :=
  returns_alu _ .w64 .and 1 (.reg 2) _ rfl rfl k

private theorem returns_shift
    (k : Returns tail (setRegFn r 0 (r 0 <<< (r 2 % 64))) b stack out) :
    Returns (.lsh64 .r0 .r2 :: tail) r b stack out :=
  returns_alu _ .w64 .lsh 0 (.reg 2) _ rfl rfl k

private theorem reset_reg (r : Regs) (d : SvmReg) (v : UInt64)
    (h : d = 0 ∨ d = 1 ∨ d = 2) :
    startPredicate (setRegFn r d v) = startPredicate r := by
  funext j
  by_cases hj : j = d
  · subst j
    rcases h with h|h|h <;> subst d <;> rfl
  · simp only [startPredicate, setRegFn, decide_eq_true_eq, hj, ↓reduceIte]

private theorem reset1 (r : Regs) (v : UInt64) :
    startPredicate (setRegFn r 1 v) = startPredicate r := reset_reg _ _ _ (.inr (.inl rfl))
private theorem reset2 (r : Regs) (v : UInt64) :
    startPredicate (setRegFn r 2 v) = startPredicate r := reset_reg _ _ _ (.inr (.inr rfl))

private theorem returns_test (v : UInt32)
    (k : (r 1 == sx32 v) = true → Returns tail r b stack out)
    (bad : (r 1 == sx32 v) ≠ true → out = (r 0, b)) :
    Returns (.jeqImm .r1 v 1 :: .exit :: tail) r b stack out := by
  apply returns_jeq_one
  split <;> rename_i h
  · exact k h
  · rw [bad h]
    exact returns_exit

private theorem returns_check (g : VaultCheck)
    (h6 : r 6 = inputRegionStart) (small : g.need ≤ 32768) (hb : g.need ≤ b.size)
    (k : ∀ r', r' 6 = inputRegionStart → r' 0 = r 0 → startPredicate r' = startPredicate r →
      g.test b = true → Returns tail r' b stack out)
    (bad : g.test b ≠ true → out = (r 0, b)) :
    Returns (g.emit ++ tail) r b stack out := by
  have m1 : SbpfReg.r1.mounted = 1 := rfl
  have m2 : SbpfReg.r2.mounted = 2 := rfl
  cases g <;> simp only [VaultCheck.need] at small hb
  case word o v =>
    apply returns_load .r1 o h6 (by omega) hb
    apply returns_test
    · exact k _ h6 rfl (reset1 _ _)
    · exact bad
  case masked o m v =>
    apply returns_load .r1 o h6 (by omega) hb
    apply returns_mov32
    apply returns_and
    apply returns_test
    · refine k _ h6 rfl ?_
      simp only [m1, m2, reset1, reset2]
    · exact bad
  case difference x y d =>
    apply returns_load .r1 x h6 (by omega) (by omega)
    refine returns_load .r2 y ?_ (by omega) (by omega) ?_
    · exact h6
    apply returns_sub
    apply returns_test
    · refine k _ h6 rfl ?_
      simp only [m1, m2, reset1, reset2]
    · exact bad
  case nonzero o =>
    apply returns_load .r1 o h6 (by omega) hb
    apply returns_mov32
    apply returns_jeq_one
    change Returns (if loadLE64 b o.toNat 8 == 0 then .exit :: tail
      else .jeqImm .r2 0 1 :: .exit :: tail) _ _ _ _
    split <;> rename_i h
    · rw [bad (by simp [VaultCheck.test, h])]
      exact returns_exit
    · apply returns_jeq_one
      rw [ite_eq_left (by rfl)]
      refine k _ h6 rfl ?_ ?_
      · simp only [m1, m2, reset1, reset2]
      · simp only [VaultCheck.test, Bool.not_eq_true', Bool.eq_false_iff]
        exact h

private theorem returns_checks (gs : List VaultCheck)
    (h6 : r 6 = inputRegionStart) (small : ∀ g ∈ gs, g.need ≤ 32768)
    (hb : checksReadable b gs)
    (k : ∀ r', r' 6 = inputRegionStart → startPredicate r' = startPredicate r →
      gs.all (VaultCheck.test b) = true → Returns tail r' b stack out)
    (bad : gs.all (VaultCheck.test b) ≠ true → out = (r 0, b)) :
    Returns (gs.flatMap VaultCheck.emit ++ tail) r b stack out := by
  induction gs generalizing r with
  | nil => exact k r h6 rfl rfl
  | cons g gs ih =>
    rw [List.flatMap_cons, List.append_assoc]
    rw [checksReadable] at hb
    simp only [List.all_cons, Ne, Bool.and_eq_true] at k bad
    refine returns_check g h6 (small _ (.head _)) hb.1 ?_ (fun h => bad fun p => h p.1)
    intro u hu hu0 he hg
    refine ih hu (fun x hx => small x (.tail _ hx)) (hb.2 hg) ?_ ?_
    · exact fun v hv he' hs => k v hv (he'.trans he) ⟨hg,hs⟩
    · intro h
      rw [hu0]
      exact bad fun p => h p.2

theorem returns_group (err : UInt32) (gs : List VaultCheck)
    (h6 : r 6 = inputRegionStart) (small : ∀ g ∈ gs, g.need ≤ 32768)
    (hb : checksReadable b gs)
    (k : ∀ r', r' 6 = inputRegionStart → startPredicate r' = startPredicate r →
      gs.all (VaultCheck.test b) = true → Returns tail r' b stack out)
    (bad : gs.all (VaultCheck.test b) ≠ true → out = (err.toUInt64 <<< 32, b)) :
    Returns (emitChecks err gs ++ tail) r b stack out := by
  rw [emitChecks, List.append_assoc]
  apply returns_mov32
  apply returns_mov32
  apply returns_shift
  refine returns_checks gs ?_ small hb ?_ bad
  · exact h6
  · intro u hu he
    have h0 : SbpfReg.r0.mounted = 0 := rfl
    have h2 : SbpfReg.r2.mounted = 2 := rfl
    simp only [h0, h2, reset_reg _ 0 _ (.inl rfl), reset2] at he
    exact k u hu he

theorem returns_prepare
    (k : Returns tail (startPredicate r) b stack out) :
    Returns (preparePredicate ++ tail) r b stack out := by
  apply returns_mov32
  apply returns_mov32
  apply returns_mov32
  exact k

/-- Fixed layout. A vault is 112 bytes (root, epoch, cursor, authority, peer).
Aligned account records add 88 header bytes, 10 KiB of growth space and rent
epoch. The other two accounts must have zero data bytes. The instruction is
old root, new root, new epoch, new cursor and four proof limbs. -/
@[expose] def vaultHeaders : List VaultCheck :=
  [.word 0 3, .masked 8 0xff 0xff, .masked 8 0xffff0000 0x10000, .word 88 112,
   .masked 10456 0xff 0xff, .word 10536 0, .masked 20792 0xff 0xff, .word 20872 0,
   .word 31128 112]

@[expose] def vaultSignature : List VaultCheck := [.masked 10456 0xff00 0x100]

@[expose] def sameKey (x y : UInt16) : List VaultCheck :=
  [.difference x y 0, .difference (x+8) (y+8) 0, .difference (x+16) (y+16) 0,
   .difference (x+24) (y+24) 0]

/-- Owner matches the trailing program id, both keys match the stored keys,
and the instruction opens the current root. Each counter advances by exactly
one. The nonzero checks exclude wraparound at UInt64.max. -/
@[expose] def vaultBindings : List VaultCheck :=
  sameKey 48 31248 ++ sameKey 144 10464 ++ sameKey 176 20800 ++ sameKey 96 31136 ++
  [.difference 31200 128 1, .nonzero 31200, .difference 31208 136 1, .nonzero 31208]

@[expose] def vaultAuthorized (b : ByteArray) : Bool :=
  vaultHeaders.all (VaultCheck.test b) && vaultSignature.all (VaultCheck.test b) &&
    vaultBindings.all (VaultCheck.test b)

@[expose] def vaultGuards : List SbpfInsn :=
  emitChecks 4 vaultHeaders ++ emitChecks 8 vaultSignature ++ emitChecks 4 vaultBindings

/-- At every checked length and duplicate marker the serializer must have
supplied the preceding fields. A malformed header can fail before the full
layout exists. No assumption is made on owner, signer, keys, roots or proof. -/
@[expose] def AgaveBuffer (b : ByteArray) : Prop :=
  checksReadable b vaultHeaders ∧
  (vaultHeaders.all (VaultCheck.test b) = true → 31280 ≤ b.size)

theorem agaveBuffer_full (b : ByteArray) (h : 31280 ≤ b.size) : AgaveBuffer b := by
  refine ⟨checksReadable_full _ _ ?_, fun _ => h⟩
  have ha : ∀ g ∈ vaultHeaders, g.need ≤ 31280 := by decide
  exact fun g hg => Nat.le_trans (ha g hg) h

end Aurora.Target.ChainPackage
end
