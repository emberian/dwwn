module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Target.AgaveKeyChecks
public import Aurora.Target.AgaveLiveSteps

/-! Execute the concrete Token-2022 policy and the seven stored-key
comparisons after the account walk. Even the last account can have a
full-width address. Only displacements within each record are short. -/

set_option autoImplicit false
public section
namespace Aurora.Target.ChainPackage.Custody
open Aurora.Prelude Aurora.Mounts.SvmMount Aurora.Target.SbpfV3
open VaultAbi AgaveCursor Bonsai

/-- Saved input, trailer, state data, and frame registers, with the two
current record pointers kept distinct from the comparison temporaries. -/
structure At (state ix : Nat) (four five : UInt64) (r : Regs) : Prop where
  status : r 0 = agaveStatusInvalidAccountData
  left   : r 4 = four
  right  : r 5 = five
  input  : r 6 = inputRegionStart
  packet : r 7 = addr ix
  data   : r 8 = addr state
  frame  : r 10 = stackRegionStart + 4096

/-- The last possible read is inside the aligned serializer's growth
reservation even for accounts with no data. There are no constraints on
key, length, signer or token bytes here. -/
structure Window (b s : ByteArray) (a : Nat → Nat) : Prop where
  room : ∀ i, i < 8 → a i + 488 ≤ b.size
  bound : b.size < 2^32
  size : 4096 ≤ s.size
  saved : ∀ i, i < 8 → loadLE64 s (frameOff i) 8 = addr (a i)

variable {b s : ByteArray} {a : Nat → Nat} {state ix : Nat} {x y : UInt64}
  {i d n : Nat}

theorem at_guarded : Guarded (At state ix x y) := by
  refine ⟨?_, fun _ h => h.status⟩
  intro r h j hj v
  rcases hj with rfl|rfl <;> exact ⟨h.status,h.left,h.right,h.input,h.packet,h.data,h.frame⟩

theorem Window.record {r : Regs} {tail : Code} {out : UInt64 × ByteArray}
    (w : Window b s a) (i : Nat) (hi : i < 8) (d : SbpfReg)
    (hf : r 10 = stackRegionStart + 4096)
    (k : Returns tail (setRegFn r d.mounted (addr (a i))) b s out) :
    Returns (account d i :: tail) r b s out := by
  refine returns_step ?_ k
  intro t pc cu
  obtain ⟨lo,up,e⟩ := slot_bounds i (by omega)
  have tr := vault_stack_translate b s _ false lo up w.size
  rw [e] at tr
  have cfg : ({text := t} : SvmProgram).memCfg = {} := rfl
  rw [svmV3RefStepAt, VaultPredicate.decoded_eq, account, VaultPredicate.decoded]
  simp only [svmV3RefExec, vaultState, Nat.succ_sub_one, Nat.succ_le_succ_iff, Nat.zero_le,
    decide_true, ↓reduceIte, cfg, show SbpfReg.r10.mounted = 10 by rfl,
    hf, SvmMemSz.bytes, tr, vault_stack_load, w.saved i hi, UInt64.ofNat_add]
  rfl

theorem Window.at4 (w : Window b s a) (i : Nat) (hi : i < 8) :
    Guards b s (At state ix x y) (At state ix (addr (a i)) y) [account .r4 i] True := by
  intro r h tail out k _
  exact w.record i hi .r4 h.frame
    (k _ ⟨h.status,rfl,h.right,h.input,h.packet,h.data,h.frame⟩ trivial)

theorem Window.at5 (w : Window b s a) (i : Nat) (hi : i < 8) :
    Guards b s (At state ix x y) (At state ix x (addr (a i))) [account .r5 i] True := by
  intro r h tail out k _
  exact w.record i hi .r5 h.frame
    (k _ ⟨h.status,h.left,rfl,h.input,h.packet,h.data,h.frame⟩ trivial)

theorem Window.r4 (w : Window b s a) (i d n : Nat) (hi : i < 8) (len : d+n ≤ 488) :
    Access b (At state ix (addr (a i)) y) .r4 (a i) d n :=
  ⟨fun _ h => h.left, by omega, Nat.le_trans (Nat.add_le_add_left len _) (w.room i hi), w.bound⟩

theorem Window.r5 (w : Window b s a) (i d n : Nat) (hi : i < 8) (len : d+n ≤ 488) :
    Access b (At state ix x (addr (a i))) .r5 (a i) d n :=
  ⟨fun _ h => h.right, by omega, Nat.le_trans (Nat.add_le_add_left len _) (w.room i hi), w.bound⟩

theorem Window.r8 (w : Window b s a) (d n : Nat) (len : d+n ≤ 400) :
    Access b (At (a 0+88) ix x y) .r8 (a 0+88) d n :=
  ⟨fun _ h => h.data, by omega, by have := w.room 0 (by decide); omega, w.bound⟩

/-- Every byte of the static program ID is used, including high bits in
the 32-bit immediate halves. -/
private theorem constant (v : UInt64) (base : Access b (At state ix x y) .r5 i d 8) :
    Guards b s (At state ix x y) (At state ix x y)
      (emitLoadImm64 .r1 .r2 v ++ [.ldxdw .r2 .r5 (off d), .xor64 .r1 .r2, .jeqImm .r1 0 1, .exit])
      (v = loadLE64 b (i+d) 8) := by
  intro r h tail out k f
  obtain ⟨u,t,e,hv⟩ := VaultLive.Transfer.imm b s r v
  have hu : At state ix x y u :=
    ⟨e.trans h.status, (t.same 4 (by decide)).trans h.left, (t.same 5 (by decide)).trans h.right,
      (t.same 6 (by decide)).trans h.input, (t.same 7 (by decide)).trans h.packet,
      (t.same 8 (by decide)).trans h.data, (t.same 10 (by decide)).trans h.frame⟩
  let z := loadLE64 b (i+d) 8
  have hz := at_guarded.stable u hu 2 (.inr rfl) z
  have hx := at_guarded.stable _ hz 1 (.inl rfl) (u 1 ^^^ z)
  rw [List.append_assoc]
  refine t.run _ _ (readWord .r2 base hu (xorWord ?_))
  refine compareSkip 0 hx.status ?_ ?_
  · intro eq
    exact k _ hx (hv.symm.trans ((xor_zero _ z).mp eq))
  · intro hn
    exact f fun eq => hn ((xor_zero _ z).mpr (hv.trans eq))

/-- Actual four-limb public key of the Token-2022 program. -/
@[expose] def tokenId : Hash256 :=
  ⟨16037166466943343878,15766377600162546200,2814109315776649910,18197816669093084670⟩

private theorem program (w : Window b s a) :
    Guards b s (At state ix x y) (At state ix x (addr (a 7)))
      ([account .r5 7] ++ eqByte .r5 3 1 ++
      (token2022.zipIdx.flatMap fun (v,i) =>
        emitLoadImm64 .r1 .r2 v ++ [.ldxdw .r2 .r5 (off (8 + i*8)), .xor64 .r1 .r2,
          .jeqImm .r1 0 1, .exit]))
      (loadLE64 b (a 7+3) 1 = 1 ∧ tokenId = read32 b (a 7+8)) := by
  rw [List.append_assoc, tokenId, read32, Hash256.mk.injEq]
  refine (w.at5 7 (by decide)).before ((byteGuard 1 at_guarded
    (w.r5 7 3 1 (by decide) (by decide))).seq ?_)
  exact (constant _ (w.r5 7 8 8 (by decide) (by decide))).seq
    ((constant _ (w.r5 7 16 8 (by decide) (by decide))).seq
      ((constant _ (w.r5 7 24 8 (by decide) (by decide))).seq
        (constant _ (w.r5 7 32 8 (by decide) (by decide)))))

private theorem checkTokenAccount (w : Window b s a) (j len : Nat) (hj : j < 8) :
    Guards b s (At state ix x (addr (a 7))) (At state ix (addr (a j)) (addr (a 7)))
      (tokenAccount j len)
      (loadLE64 b (a j+80) 8 = sx32 (UInt32.ofNat len) ∧
       read32 b (a j+40) = read32 b (a 7+8)) := by
  rw [tokenAccount, List.append_assoc]
  exact (w.at4 j hj).before
    ((wordGuard _ at_guarded (w.r4 _ _ _ hj (by decide))).seq
      (key_eq at_guarded (w.r4 _ _ _ hj (by decide)) (w.r5 _ _ _ (by decide) (by decide))))

/-- These conditions concern accounts 1 through 7, before any authority is
taken from the state. Each comparison uses four complete little-endian limbs,
including the three unaligned SPL signer keys. -/
@[expose] def TokenPolicy (b : ByteArray) (a : Nat → Nat) : Prop :=
  loadLE64 b (a 7+3) 1 = 1 ∧ tokenId = read32 b (a 7+8) ∧
  loadLE64 b (a 3+80) 8 = 165 ∧ read32 b (a 3+40) = read32 b (a 7+8) ∧
  loadLE64 b (a 4+80) 8 = 82 ∧ read32 b (a 4+40) = read32 b (a 7+8) ∧
  loadLE64 b (a 5+80) 8 = 165 ∧ read32 b (a 5+40) = read32 b (a 7+8) ∧
  loadLE64 b (a 6+80) 8 = 355 ∧ read32 b (a 6+40) = read32 b (a 7+8) ∧
  loadLE64 b (a 6+88) 1 = 2 ∧ loadLE64 b (a 6+89) 1 = 3 ∧ loadLE64 b (a 6+90) 1 = 1 ∧
  read32 b (a 6+91) ≠ read32 b (a 6+123) ∧
  read32 b (a 6+91) ≠ read32 b (a 6+155) ∧
  read32 b (a 6+123) ≠ read32 b (a 6+155) ∧
  read32 b (a 6+91) = read32 b (a 2+8) ∧
  read32 b (a 6+123) = read32 b (a 1+8) ∧
  read32 b (a 6+8) = read32 b (a 3+120) ∧ loadLE64 b (a 3+196) 1 = 1 ∧
  read32 b (a 6+155) = read32 b (a 5+120) ∧ loadLE64 b (a 5+196) 1 = 1 ∧
  read32 b (a 4+8) = read32 b (a 5+88) ∧ loadLE64 b (a 4+133) 1 = 1 ∧
  read32 b (a 4+8) = read32 b (a 3+88)

private theorem role (w : Window b s a) (j l m z : Nat)
    (hj : j < 8) (hl : l < 8) (hm : m+32 ≤ 488) (hz : z+32 ≤ 488) :
    Guards b s (At state ix (addr (a j)) y) (At state ix (addr (a j)) (addr (a l)))
      ([account .r5 l] ++ sameWords .r4 m .r5 z 4)
      (read32 b (a j+m) = read32 b (a l+z)) :=
  (w.at5 l hl).before (key_eq at_guarded (w.r4 j _ _ hj hm) (w.r5 l _ _ hl hz))

private theorem more {P Q R : Test} {x y z : Code} {A B : Prop}
    (a : Guards b s P Q x A) (next : Guards b s Q R (y ++ z) B) :
    Guards b s P R (x ++ y ++ z) (A ∧ B) := by
  rw [List.append_assoc]
  exact a.seq next

theorem tokenPolicy_guards (w : Window b s a) :
    Guards b s (At state ix x y) (At state ix (addr (a 4)) (addr (a 3)))
      tokenPolicy (TokenPolicy b a) := by
  have prog := program (state := state) (ix := ix) (x := x) (y := y) w
  have accounts := (((prog.seq (checkTokenAccount w 3 165 (by decide))).seq
    (checkTokenAccount w 4 82 (by decide))).seq (checkTokenAccount w 5 165 (by decide))).seq
    (checkTokenAccount w 6 355 (by decide))
  have mh := ((accounts.seq (byteGuard 2 at_guarded (w.r4 6 88 1 (by decide) (by decide)))).seq
    (byteGuard 3 at_guarded (w.r4 6 89 1 (by decide) (by decide)))).seq
    (byteGuard 1 at_guarded (w.r4 6 90 1 (by decide) (by decide)))
  have p := w.r4 (state := state) (ix := ix) (y := addr (a 7)) 6 91 32 (by decide) (by decide)
  have o := w.r4 (state := state) (ix := ix) (y := addr (a 7)) 6 123 32 (by decide) (by decide)
  have k := w.r4 (state := state) (ix := ix) (y := addr (a 7)) 6 155 32 (by decide) (by decide)
  have ms := ((mh.seq (key_ne at_guarded p o)).seq (key_ne at_guarded p k)).seq
    (key_ne at_guarded o k)
  have keys := more (more ms (role w 6 2 91 8 (by decide) (by decide) (by decide) (by decide)))
    (role w 6 1 123 8 (by decide) (by decide) (by decide) (by decide))
  have source := (more keys (role w 6 3 8 120 (by decide) (by decide) (by decide) (by decide))).seq
    (byteGuard 1 at_guarded (w.r5 3 196 1 (by decide) (by decide)))
  have dest := (more source (role w 6 5 155 120 (by decide) (by decide) (by decide) (by decide))).seq
    (byteGuard 1 at_guarded (w.r5 5 196 1 (by decide) (by decide)))
  have mint := more dest ((w.at4 4 (by decide)).before
    (key_eq at_guarded (w.r4 4 8 32 (by decide) (by decide)) (w.r5 5 88 32 (by decide) (by decide))))
  have ready := more (mint.seq (byteGuard 1 at_guarded (w.r4 4 133 1 (by decide) (by decide))))
    (role w 4 3 8 88 (by decide) (by decide) (by decide) (by decide))
  simp only [and_assoc] at ready
  exact ready

/-- Exact byte equations pinned in the state. The recovery key lives in
the third signer slot, independent of the signer used by the transaction. -/
@[expose] def Pinned (b : ByteArray) (a : Nat → Nat) : Prop :=
  read32 b (a 0+88+80) = read32 b (a 1+8) ∧ read32 b (a 0+88+48) = read32 b (a 2+8) ∧
  read32 b (a 0+88+272) = read32 b (a 3+8) ∧ read32 b (a 0+88+304) = read32 b (a 4+8) ∧
  read32 b (a 0+88+336) = read32 b (a 5+8) ∧ read32 b (a 0+88+368) = read32 b (a 6+8) ∧
  read32 b (a 0+88+112) = read32 b (a 6+155)

private theorem stored (w : Window b s a) (j d z : Nat) (hj : j < 8)
    (hd : d+32 ≤ 400) (hz : z+32 ≤ 488) :
    Guards b s (At (a 0+88) ix x y) (At (a 0+88) ix (addr (a j)) y)
      ([account .r4 j] ++ sameWords .r8 d .r4 z 4)
      (read32 b (a 0+88+d) = read32 b (a j+z)) :=
  (w.at4 j hj).before (key_eq at_guarded (w.r8 _ _ hd) (w.r4 _ _ _ hj hz))

theorem recorded_keys_guards (w : Window b s a) :
    Guards b s (At (a 0+88) ix x y) (At (a 0+88) ix (addr (a 6)) y)
      verifyAccountState (loadLE64 b (a 0+88) 8 = 1 ∧ Pinned b a) := by
  have start := wordGuard (s := s) 1 at_guarded
    (w.r8 (ix := ix) (x := x) (y := y) 0 8 (by decide))
  have keys := start.seq <| (stored w 1 80 8 (by decide) (by decide) (by decide)).seq <|
    (stored w 2 48 8 (by decide) (by decide) (by decide)).seq <|
    (stored w 3 272 8 (by decide) (by decide) (by decide)).seq <|
    (stored w 4 304 8 (by decide) (by decide) (by decide)).seq <|
    (stored w 5 336 8 (by decide) (by decide) (by decide)).seq <|
    (stored w 6 368 8 (by decide) (by decide) (by decide)).seq
    (stored w 6 112 155 (by decide) (by decide) (by decide))
  exact keys

end Aurora.Target.ChainPackage.Custody
end
