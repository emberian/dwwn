module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Target.AgaveSettlement
public import Aurora.Target.AgaveHashBytes
public import Aurora.Target.AgaveCursorProof

/-! Read-only guard composition over the actual instruction words. The continuation
is entered only on success. A rejected guard exits at the caller's error status
with all input bytes unchanged, even if the continuation itself writes data. -/

set_option autoImplicit false
public section
namespace Aurora.Target.ChainPackage.Custody
open Aurora.Prelude Aurora.Mounts.SvmMount Aurora.Target.SbpfV3
open VaultAbi AgaveCursor Bonsai

abbrev Test := Regs → Prop

/-- An assertion on registers 1 and 2 is not a stable calling convention for
comparison code. These are exactly the two temporary registers. -/
@[expose] def Stable (P : Test) : Prop :=
  ∀ r, P r → ∀ i : SvmReg, i = 1 ∨ i = 2 → ∀ v, P (setRegFn r i v)

@[expose] def Guards (b s : ByteArray) (pre post : Test) (code : Code) (ok : Prop) : Prop :=
  ∀ r, pre r → ∀ tail out,
    (∀ u, post u → ok → Returns tail u b s out) →
    (¬ok → out = (agaveStatusInvalidAccountData,b)) →
    Returns (code ++ tail) r b s out

variable {b s : ByteArray} {P Q R : Test} {x y : Code} {A B : Prop}
  {r : Regs} {tail : Code} {out : UInt64 × ByteArray}

theorem Guards.seq (a : Guards b s P Q x A) (z : Guards b s Q R y B) :
    Guards b s P R (x ++ y) (A ∧ B) := by
  intro r hr tail out k fail
  rw [List.append_assoc]
  refine a r hr _ _ ?_ (fun hn => fail fun h => hn h.1)
  intro u hu ha
  exact z u hu _ _ (fun v hv hb => k v hv ⟨ha,hb⟩) (fun hn => fail fun h => hn h.2)

theorem Guards.before (a : Guards b s P Q x True) (z : Guards b s Q R y B) :
    Guards b s P R (x ++ y) B := by
  simpa only [true_and] using a.seq z

/-- Register requirements of a guard. No constraints on temporary values. -/
structure Guarded (P : Test) : Prop where
  stable : Stable P
  err : ∀ r, P r → r 0 = agaveStatusInvalidAccountData

/-- The address is a full-width saved pointer. Only the field displacement
must fit a signed load. -/
@[expose] def Access (b : ByteArray) (P : Test) (reg : SbpfReg)
    (p d len : Nat) : Prop :=
  (∀ r, P r → r reg.mounted = addr p) ∧ d+len ≤ 32768 ∧
  p + (d+len) ≤ b.size ∧ b.size < 2^32

theorem Access.plus {reg : SbpfReg} {p d n : Nat} (h : Access b P reg p d n)
    (i k : Nat) (hi : i+k ≤ n) : Access b P reg p (d+i) k := by
  obtain ⟨ptr,limit,bounds,space⟩ := h
  exact ⟨ptr, by omega, by omega, space⟩

theorem read {src : SbpfReg} {p d : Nat} (width : SvmMemSz) (dst : SvmReg)
    (i : SbpfInsn) (dec : VaultPredicate.decoded i = .load width dst src.mounted (off d))
    (base : Access b P src p d width.bytes) (hr : P r) (hw : 0 < width.bytes)
    (k : Returns tail (setRegFn r dst (loadLE64 b (p+d) width.bytes)) b s out) :
    Returns (i :: tail) r b s out := by
  refine returns_step ?_ k
  intro t pc cu
  obtain ⟨ptr,limit,bounds,space⟩ := base
  have ofs : (off d).toNat = d := UInt16.toNat_ofNat_of_lt' (by change d < 2^16; omega)
  have add : r src.mounted + sx16 (off d) = addr (p+d) := by
    have small : sx16 (off d) = UInt64.ofNat d := by
      rw [← UInt64.toNat_inj, sx16_nonnegative _ (by omega), ofs,
        UInt64.toNat_ofNat_of_lt' (by change d < 2^64; omega)]
    rw [ptr _ hr, small, addr_add]
  rw [svmV3RefStepAt, VaultPredicate.decoded_eq, dec]
  have cfg : ({text := t} : SvmProgram).memCfg = {} := rfl
  have mapped := AgaveCursor.translate b s (p+d) width.bytes (by omega) (by omega)
  simp only [svmV3RefExec, vaultState, Nat.succ_sub_one, Nat.succ_le_succ_iff, Nat.zero_le,
    decide_true, ↓reduceIte, cfg, add, mapped, UInt64.ofNat_add]
  rfl

theorem readWord {src : SbpfReg} {p d : Nat} (dst : SbpfReg)
    (base : Access b P src p d 8) (hr : P r)
    (k : Returns tail (setRegFn r dst.mounted (loadLE64 b (p+d) 8)) b s out) :
    Returns (.ldxdw dst src (off d) :: tail) r b s out :=
  read .q _ _ rfl base hr (by decide) k

theorem compareSkip (v : UInt32) (e : r 0 = agaveStatusInvalidAccountData)
    (k : r 1 = sx32 v → Returns tail r b s out)
    (f : r 1 ≠ sx32 v → out = (agaveStatusInvalidAccountData,b)) :
    Returns (.jeqImm .r1 v 1 :: .exit :: tail) r b s out := by
  apply returns_jeq_one
  split <;> rename_i h
  · exact k (beq_iff_eq.mp h)
  · rw [f fun eq => h (beq_iff_eq.mpr eq), ← e]
    exact returns_exit

theorem byteGuard {src : SbpfReg} {p d : Nat} (v : UInt32) (g : Guarded P)
    (base : Access b P src p d 1) :
    Guards b s P P (eqByte src d v) (loadLE64 b (p+d) 1 = sx32 v) := by
  intro r hr tail out k f
  refine read .b 1 _ rfl base hr (by decide) ?_
  have keep := g.stable r hr 1 (.inl rfl) (loadLE64 b (p+d) 1)
  exact compareSkip v (g.err _ keep) (k _ keep) f

theorem wordGuard {src : SbpfReg} {p d : Nat} (v : UInt32) (g : Guarded P)
    (base : Access b P src p d 8) :
    Guards b s P P (eqImm src d v) (loadLE64 b (p+d) 8 = sx32 v) := by
  intro r hr tail out k f
  refine readWord .r1 base hr ?_
  have keep := g.stable r hr 1 (.inl rfl) (loadLE64 b (p+d) 8)
  exact compareSkip v (g.err _ keep) (k _ keep) f

theorem xorWord (k : Returns tail (setRegFn r 1 (r 1 ^^^ r 2)) b s out) :
    Returns (.xor64 .r1 .r2 :: tail) r b s out := by
  refine returns_step ?_ k
  intro t pc cu
  rw [svmV3RefStepAt, VaultPredicate.decoded_eq, VaultPredicate.decoded]
  simp only [svmV3RefExec, vaultState, Nat.succ_sub_one, Nat.succ_le_succ_iff, Nat.zero_le,
    decide_true, ↓reduceIte, UInt64.ofNat_add]
  rfl

theorem xor_zero (a z : UInt64) : svmAluVal .v3 .w64 .xor false a z = 0 ↔ a = z := by
  change (a ^^^ z) = 0 ↔ _
  rw [← UInt64.toBitVec_inj, UInt64.toBitVec_xor, show (0 : UInt64).toBitVec = 0#64 by rfl,
    BitVec.xor_eq_zero_iff, UInt64.toBitVec_inj]

private theorem same {a z : SbpfReg} {p q d e : Nat}
    (g : Guarded P) (l : Access b P a p d 8) (u : Access b P z q e 8) :
    Guards b s P P
      [.ldxdw .r1 a (off d), .ldxdw .r2 z (off e), .xor64 .r1 .r2, .jeqImm .r1 0 1, .exit]
      (loadLE64 b (p+d) 8 = loadLE64 b (q+e) 8) := by
  intro r hr tail out k f
  let x := loadLE64 b (p+d) 8
  let y := loadLE64 b (q+e) 8
  have h1 := g.stable r hr 1 (.inl rfl) x
  have h2 := g.stable _ h1 2 (.inr rfl) y
  have h3 := g.stable _ h2 1 (.inl rfl) (x ^^^ y)
  refine readWord .r1 l hr (readWord .r2 u h1 (xorWord ?_))
  refine compareSkip 0 (g.err _ h3) ?_ ?_
  · exact fun eq => k _ h3 ((xor_zero x y).mp eq)
  · exact fun hn => f (fun eq => hn ((xor_zero x y).mpr eq))

theorem key_eq {a z : SbpfReg} {p q d e : Nat}
    (g : Guarded P) (l : Access b P a p d 32) (u : Access b P z q e 32) :
    Guards b s P P (sameWords a d z e 4)
      (read32 b (p+d) = read32 b (q+e)) := by
  have one (i : Nat) (h : i+8 ≤ 32) := same (s := s) g (l.plus i 8 h) (u.plus i 8 h)
  have four := (one 0 (by decide)).seq ((one 8 (by decide)).seq
    ((one 16 (by decide)).seq (one 24 (by decide))))
  simp only [← Nat.add_assoc] at four
  rw [read32, read32, Hash256.mk.injEq]
  exact four

/-- Both branches land at the actual instruction index, charging one CU
even when the first unequal pair skips the remaining limbs. -/
theorem branchSkip (i : SbpfInsn) (c : SvmCond) (src : SvmOperand) (rest : Code) (n : UInt16)
    (hd : VaultPredicate.decoded i = .jmp .w64 c 1 src n)
    (len : (sx16 n).toNat = rest.length)
    (k : svmCondEval64 c (r 1) (src.evalSx r) = true → Returns tail r b s out)
    (next : svmCondEval64 c (r 1) (src.evalSx r) ≠ true → Returns (rest ++ tail) r b s out) :
    Returns (i :: (rest ++ tail)) r b s out := by
  intro t pc cu hp hc he
  simp only [List.length_cons, List.length_append] at hp hc
  cases cu with
  | zero => omega
  | succ cu =>
    have hf : t[(UInt64.ofNat pc).toNat]? = some (encodeInsnWord i) := by
      rw [UInt64.toNat_ofNat_of_lt' (by change pc < 2^64; omega)]
      exact he 0 _ rfl
    have hj : UInt64.ofNat (svmJumpTarget (UInt64.ofNat pc).toNat n) =
        UInt64.ofNat (pc+1+rest.length) := by
      rw [svmJumpTarget, UInt64.ofNat_toNat, UInt64.ofNat_toNat,
        show pc + 1 + rest.length = pc + rest.length + 1 by omega,
        UInt64.ofNat_add, UInt64.ofNat_add, ← len, UInt64.ofNat_toNat]
      rfl
    have step : svmV3Machine.step (vaultState t pc (cu+1) r b s) =
        .next (vaultState t (if svmCondEval64 c (r 1) (src.evalSx r) then pc+1+rest.length else pc+1) cu r b s) := by
      change svmV3RefStep _ = _
      rw [VaultPredicate.step_encoded _ i rfl hf, hd]
      have e (take : Bool) :
          (if take then UInt64.ofNat (svmJumpTarget (UInt64.ofNat pc).toNat n)
            else UInt64.ofNat pc + 1) =
          UInt64.ofNat (if take then pc+1+rest.length else pc+1) := by
        rw [hj]
        cases take <;> simp only [Bool.false_eq_true, ↓reduceIte, UInt64.ofNat_add] <;> rfl
      exact congrArg (fun q => Aurora.Lift.IsaStepOutcome.next
        ({vaultState t pc cu r b s with pc := q})) (e (svmCondEval64 c (r 1) (src.evalSx r)))
    have ht : EncodedAt t (pc+1) (rest ++ tail) := by
      intro j i h
      rw [Nat.add_assoc, Nat.add_comm 1]
      exact he (j+1) i h
    rw [runVault,step]
    by_cases ne : svmCondEval64 c (r 1) (src.evalSx r) = true
    · rw [ite_eq_left ne]
      refine k ne _ _ _ (by omega) (by omega) ?_
      intro j i h
      rw [Nat.add_assoc]
      apply ht
      rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
      exact h
    · rw [ite_eq_right ne]
      exact next ne _ _ _ (by rw [List.length_append]; omega) (by rw [List.length_append]; omega) ht

private theorem different {a z : SbpfReg} {p q d e : Nat}
    (g : Guarded P) (l : Access b P a p d 8) (u : Access b P z q e 8)
    (n : UInt16) (len : (sx16 n).toNat = x.length) (rest : Guards b s P P x A) :
    Guards b s P P
      (.ldxdw .r1 a (off d) :: .ldxdw .r2 z (off e) :: .jneReg .r1 .r2 n :: x)
      (loadLE64 b (p+d) 8 ≠ loadLE64 b (q+e) 8 ∨ A) := by
  intro r hr tail out k f
  have h1 := g.stable r hr 1 (.inl rfl) (loadLE64 b (p+d) 8)
  have h2 := g.stable _ h1 2 (.inr rfl) (loadLE64 b (q+e) 8)
  refine readWord .r1 l hr (readWord .r2 u h1 ?_)
  refine branchSkip _ .ne (.reg 2) x n rfl len (fun ne => k _ h2 (.inl (bne_iff_ne.mp ne))) ?_
  intro bne
  have eq : loadLE64 b (p+d) 8 = loadLE64 b (q+e) 8 :=
    Decidable.not_not.mp (fun diff => bne (bne_iff_ne.mpr diff))
  exact rest _ h2 tail out (fun v hv hs => k v hv (.inr hs))
    (fun neg => f fun yes => yes.elim (fun ne => ne eq) neg)

theorem key_ne {a z : SbpfReg} {p q d e : Nat}
    (g : Guarded P) (l : Access b P a p d 32) (u : Access b P z q e 32) :
    Guards b s P P (distinctKeys a d z e)
      (read32 b (p+d) ≠ read32 b (q+e)) := by
  have fail : Guards b s P P [.exit] False := by
    intro r hr tail out _ k
    rw [k (fun h => h), ← g.err r hr]
    exact returns_exit
  have last := different g (l.plus 24 8 (by decide)) (u.plus 24 8 (by decide)) 1 rfl fail
  have third := different g (l.plus 16 8 (by decide)) (u.plus 16 8 (by decide)) 4 rfl last
  have second := different g (l.plus 8 8 (by decide)) (u.plus 8 8 (by decide)) 7 rfl third
  have first := different g (l.plus 0 8 (by decide)) (u.plus 0 8 (by decide)) 10 rfl second
  simp only [← Nat.add_assoc, or_false] at first
  have ne (a b c d : Prop) [Decidable a] [Decidable b] [Decidable c] :
      ¬(a ∧ b ∧ c ∧ d) ↔ ¬a ∨ ¬b ∨ ¬c ∨ ¬d := by
    by_cases ha : a <;> by_cases hb : b <;> by_cases hc : c <;> simp [ha,hb,hc]
  rw [Ne, read32, read32, Hash256.mk.injEq, ne]
  exact first

end Aurora.Target.ChainPackage.Custody
end
