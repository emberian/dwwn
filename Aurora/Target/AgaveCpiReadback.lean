module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Target.AgaveTokenCpiProof

/-! Read the mounted C request by its ABI byte offsets. The one-byte
TransferChecked tag is the last byte of an aligned store. All u64 amount
bits survive the write. Only the authority and PDA are requested as signers. -/

set_option autoImplicit false
set_option maxRecDepth 2048

public section
namespace Aurora.Target.ChainPackage.TokenCpi
open Aurora.Lift Aurora.Mounts.SvmMount Aurora.Target.SbpfV3 AgaveCursor

variable {b st : ByteArray} {r : Bank} {ix : Nat} {a : Nat → Nat}
    {tail : List SbpfInsn} {Q : UInt32 → Bank → ByteArray → Prop}

/-- Read a word relative to the start of the C ABI slab. -/
@[expose] def read (s : ByteArray) (i : Nat) := loadLE64 s (3072 + i) 8

@[simp] private theorem put_size (s : ByteArray) (i : Nat) (v : UInt64) :
    (put s i v).size = s.size := size_storeLE64 s _ _ _

private theorem other (s : ByteArray) (w i : Nat) (v : UInt64)
    (hd : w+8 ≤ i ∨ i+8 ≤ w) : read (put s w v) i = read s i :=
  loadLE64_storeLE64_other _ _ _ _ (by omega)

private theorem same (s : ByteArray) (w : Nat) (v : UInt64)
    (hs : 4096 ≤ s.size) (hw : w+8 ≤ 544) : read (put s w v) w = v :=
  loadLE64_storeLE64_same _ _ _ (by omega)

/-- The two row slices are disjoint and ordered by row number. -/
@[expose] def disjoint (i n : Nat) : Prop :=
  (i+8 ≤ 40+16*n ∨ 40+16*n+16 ≤ i) ∧ (i+8 ≤ 136+56*n ∨ 136+56*n+56 ≤ i)

private theorem fields_kept (b s : ByteArray) (j pos i : Nat) (f : UInt32)
    (hd : disjoint i j) :
    read (writeFields b s j pos f) i = read s i := by
  unfold disjoint at hd
  simp (disch := omega) only [writeFields, infos, metas, other]

private theorem table_kept (a : Nat → Nat) (b s : ByteArray) (rows : List ((Nat × UInt32) × Nat))
    (i : Nat) (hd : ∀ row ∈ rows, disjoint i row.2) :
    read (writeTable a b s rows) i = read s i := by
  induction rows generalizing s with
  | nil => rfl
  | cons row rows ih =>
    obtain ⟨⟨j,f⟩,n⟩ := row
    simp only [writeTable, List.foldl_cons] at ih ⊢
    rw [ih _ (fun v hv => hd v (.tail _ hv)), fields_kept _ _ _ _ _ _ (hd _ (.head _))]

private theorem table_size (a : Nat → Nat) (b s : ByteArray) (rows : List ((Nat × UInt32) × Nat)) :
    (writeTable a b s rows).size = s.size := by
  induction rows generalizing s with
  | nil => rfl
  | cons row rows ih =>
    obtain ⟨⟨j,f⟩,n⟩ := row
    simp only [writeTable, List.foldl_cons] at ih ⊢
    rw [ih]
    simp only [writeFields, put_size]

private theorem suffix_kept (s : ByteArray) (a : Nat → Nat) (i : Nat) (hi : i+8 ≤ 496) :
    read (writeSigner (writeSeeds a s)) i = read s i := by
  simp (disch := omega) only [writeSigner, writeSeeds, other]

private theorem row_kept (a : Nat → Nat) (b s : ByteArray) (i : Nat)
    (hi : i + 8 ≤ 40 ∨ 472 ≤ i) :
    read (writeTable a b s transferRoles.zipIdx) i = read s i := by
  apply table_kept
  intro row hr
  have small : ∀ r ∈ transferRoles.zipIdx, r.2 < 6 := by decide
  have := small row hr
  unfold disjoint
  omega

/-- Look up all nine fields of a row with the exact relative offsets
of SolAccountMeta and SolAccountInfo. -/
@[expose] def Role (b st : ByteArray) (i pos : Nat) (f : UInt32) : Prop :=
  let m := 40 + 16 * i
  let n := 136 + 56 * i
  read st m = addr pos + 8 ∧ read st (m + 8) = f.toUInt64 ∧
  read st n = addr pos + 8 ∧ read st (n + 8) = addr pos + 72 ∧
  read st (n + 16) = loadLE64 b (pos+80) 8 ∧ read st (n + 24) = addr pos + 88 ∧
  read st (n + 32) = addr pos + 40 ∧ read st (n + 40) = 0xffffffffffffffff ∧
  read st (n + 48) = loadLE64 b pos 4 >>> 8

private theorem fields_read (b s : ByteArray) (i pos : Nat) (f : UInt32)
    (hi : i < 6) (hs : 4096 ≤ s.size) : Role b (writeFields b s i pos f) i pos f := by
  simp (disch := first | omega | simp only [put_size, hs]) only
    [Role, writeFields, infos, metas, other, same, and_self]

private theorem table_read (a : Nat → Nat) (b s : ByteArray) (rows : List ((Nat × UInt32) × Nat))
    (i j : Nat) (f : UInt32) (hi : i < 6) (hs : 4096 ≤ s.size)
    (mem : ((j, f), i) ∈ rows) (small : ∀ r ∈ rows, r.2 < 6)
    (uniq : (rows.map Prod.snd).Nodup) :
    Role b (writeTable a b s rows) i (a j) f := by
  induction rows generalizing s with
  | nil => contradiction
  | cons row rows ih =>
    obtain ⟨⟨k,flags⟩,n⟩ := row
    rw [List.map_cons, List.nodup_cons] at uniq
    have eq : writeTable a b s (((k,flags),n)::rows) =
        writeTable a b (writeFields b s n (a k) flags) rows := by simp only [writeTable, List.foldl_cons]
    rw [eq]
    have hr : ∀ r ∈ rows, r.2 < 6 := fun r h => small r (.tail _ h)
    rcases List.mem_cons.mp mem with h | h
    · cases h
      have diff : ∀ r ∈ rows, r.2 ≠ i := by
        intro r hm he
        exact uniq.1 (List.mem_map.mpr ⟨r, hm, he⟩)
      have keep (o : Nat)
          (h : (40+16*i ≤ o ∧ o+8 ≤ 40+16*i+16) ∨
               (136+56*i ≤ o ∧ o+8 ≤ 136+56*i+56)) (s' : ByteArray) :
          read (writeTable a b s' rows) o = read s' o := by
        apply table_kept
        intro r hd
        have := hr _ hd
        have := diff _ hd
        unfold disjoint
        omega
      simp (disch := omega) only [Role, keep]
      exact fields_read b s i (a j) f hi hs
    · exact ih _ (by simp only [writeFields, put_size]; exact hs) h hr uniq.2

theorem cpiFrame_roles (a : Nat → Nat) (ix : Nat) (b s : ByteArray)
    (hs : 4096 ≤ s.size) (i j : Nat) (f : UInt32)
    (mem : ((j,f),i) ∈ transferRoles.zipIdx) :
    Role b (cpiFrame a ix b s) i (a j) f := by
  have small : ∀ r ∈ transferRoles.zipIdx, r.2 < 6 := by decide
  have hi : i < 6 := small _ mem
  simp (disch := omega) only [Role, cpiFrame, suffix_kept]
  exact table_read _ _ _ _ i j f hi (by simp only [writeHeader, writePacket, put_size]; exact hs)
    mem small (by decide)

theorem cpiFrame_header (a : Nat → Nat) (ix : Nat) (b s : ByteArray)
    (hs : 4096 ≤ s.size) :
    let t := cpiFrame a ix b s
    read t 0 = addr (a 7) + 8 ∧ read t 8 = ptr 40 ∧ read t 16 = 6 ∧
      read t 24 = ptr 479 ∧ read t 32 = 10 := by
  simp (disch := first | decide | simp only [put_size, hs]) only
    [cpiFrame, suffix_kept, row_kept, writeHeader, writePacket, same, other, and_self]

theorem cpiFrame_packet (a : Nat → Nat) (ix : Nat) (b s : ByteArray)
    (hs : 4096 ≤ s.size) :
    let t := cpiFrame a ix b s
    read t 472 = 0x0c00000000000000 ∧ read t 480 = loadLE64 b (ix+16) 8 ∧
      read t 488 = loadLE64 b (ix+24) 8 := by
  simp (disch := first | decide | simp only [put_size, hs]) only
    [cpiFrame, suffix_kept, row_kept, writeHeader, writePacket, other, same, and_self]

theorem cpiFrame_pda (a : Nat → Nat) (ix : Nat) (b s : ByteArray)
    (hs : 4096 ≤ s.size) :
    let t := cpiFrame a ix b s
    read t 496 = addr (a 0) + 8 ∧ read t 504 = 32 ∧
    read t 512 = addr (a 0) + 88 + 8 ∧ read t 520 = 1 ∧
    read t 528 = ptr 496 ∧ read t 536 = 2 := by
  simp (disch := first | decide | simp only [put_size, table_size, writeHeader, writePacket, hs]) only
    [cpiFrame, writeSigner, writeSeeds, other, same, and_self]

end Aurora.Target.ChainPackage.TokenCpi
end
