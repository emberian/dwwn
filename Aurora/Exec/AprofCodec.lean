module

public import Aurora.Exec.ProverInterface

set_option autoImplicit false
set_option backward.match.sparseCases false

public section

namespace Aurora.Exec

/-- APRF v1. Each section has a tag and a little-endian 16-bit byte count. -/
structure AprofBundle where
  header : List UInt8
  statementDigest : List UInt8
  commitmentRoot : List UInt8
  sumcheckRound : List UInt8
  sealCMask : List UInt8
  pcsOpening : List UInt8
  receiverTail : List UInt8
  fits : 26 + header.length + statementDigest.length + commitmentRoot.length + sumcheckRound.length + sealCMask.length + pcsOpening.length + receiverTail.length < aproofMaxBytes

@[expose] def aprofFrame (tag : UInt8) (xs rest : List UInt8) : List UInt8 :=
  tag :: UInt8.ofNat xs.length :: UInt8.ofNat (xs.length / 256) :: (xs ++ rest)

@[expose] def readAprofFrame (tag : UInt8) : List UInt8 → Option (List UInt8 × List UInt8)
  | t :: lo :: hi :: xs =>
    let n := lo.toNat + 256 * hi.toNat
    if t = tag ∧ n ≤ xs.length then some (xs.take n, xs.drop n) else none
  | _ => none

private theorem frame_roundtrip (t : UInt8) (xs rest : List UInt8) (h : xs.length < 65536) :
    readAprofFrame t (aprofFrame t xs rest) = some (xs, rest) := by
  have e : (UInt8.ofNat xs.length).toNat + 256 * (UInt8.ofNat (xs.length / 256)).toNat =
      xs.length := by
    have hi : xs.length / 256 < 256 := (Nat.div_lt_iff_lt_mul (by decide : 0 < 256)).mpr h
    rw [UInt8.toNat_ofNat', UInt8.toNat_ofNat_of_lt' hi]
    exact Nat.mod_add_div xs.length 256
  simp only [aprofFrame, readAprofFrame, e, List.length_append, Nat.le_add_right,
    and_self, ↓reduceIte, List.take_left, List.drop_left]

private theorem frame_wrong (t u : UInt8) (xs rest : List UInt8) (h : u ≠ t) :
    readAprofFrame t (aprofFrame u xs rest) = none := by
  simp only [aprofFrame, readAprofFrame, h, false_and, ↓reduceIte]

/-- Modular addition by 128 flips exactly bit 7 of an 8-bit tag. -/
@[expose] def frameTag (bad : Option ExecProofSection) (sec : ExecProofSection) (n : UInt8) : UInt8 :=
  if bad = some sec then n + 128 else n

@[expose] def encodeFrames (bad : Option ExecProofSection) (b : AprofBundle) : ByteArray :=
  ⟨(65 :: 80 :: 82 :: 70 :: 1 :: (
    aprofFrame (frameTag bad .header 1) b.header <|
    aprofFrame (frameTag bad .statementDigest 2) b.statementDigest <|
    aprofFrame (frameTag bad .commitmentRoot 3) b.commitmentRoot <|
    aprofFrame (frameTag bad .sumcheckRound 4) b.sumcheckRound <|
    aprofFrame (frameTag bad .sealCMask 5) b.sealCMask <|
    aprofFrame (frameTag bad .pcsOpening 6) b.pcsOpening <|
    aprofFrame (frameTag bad .receiverTail 7) b.receiverTail [])).toArray⟩

@[expose] def encodeAprof := encodeFrames none

@[expose] def parseAprof : List UInt8 → Option AprofBundle
  | 65 :: 80 :: 82 :: 70 :: 1 :: rest => do
    let (x0, rest) ← readAprofFrame 1 rest
    let (x1, rest) ← readAprofFrame 2 rest
    let (x2, rest) ← readAprofFrame 3 rest
    let (x3, rest) ← readAprofFrame 4 rest
    let (x4, rest) ← readAprofFrame 5 rest
    let (x5, rest) ← readAprofFrame 6 rest
    let (x6, rest) ← readAprofFrame 7 rest
    if !rest.isEmpty then none
    else if h : 26 + x0.length + x1.length + x2.length + x3.length + x4.length + x5.length + x6.length < aproofMaxBytes then
      some ⟨x0, x1, x2, x3, x4, x5, x6, h⟩
    else none
  | _ => none

@[expose] def decodeAprof (raw : ByteArray) := parseAprof raw.data.toList

theorem encodeAprof_size (b : AprofBundle) : (encodeAprof b).size < aproofMaxBytes := by
  have h := b.fits
  simp only [encodeAprof, encodeFrames, ByteArray.size, List.size_toArray, aprofFrame,
    List.length_cons, List.length_append, List.length_nil]
  simp only [Nat.add_succ, Nat.succ_add, Nat.add_zero]
  simp only [Nat.add_assoc] at h
  rw [Nat.add_comm 26] at h
  exact h

private theorem splitLength {n m : Nat} (h : n + m < 65536) :
    n < 65536 ∧ m < 65536 :=
  ⟨Nat.lt_of_add_right_lt h, Nat.lt_of_add_left_lt h⟩

/-- Consume one frame before considering which section was changed. The
continuation sees the untouched suffix, so later checks do not revisit it. -/
private theorem bind_frame (bad : Option ExecProofSection) (sec : ExecProofSection)
    (t : UInt8) (xs : List UInt8) (fits : xs.length < 65536) (flip : t + 128 ≠ t)
    (rest : List UInt8) (k : List UInt8 × List UInt8 → Option AprofBundle) :
    (readAprofFrame t (aprofFrame (frameTag bad sec t) xs rest) >>= k) =
      if bad = some sec then none else k (xs, rest) := by
  unfold frameTag
  split
  · rw [frame_wrong _ _ _ _ flip]
    rfl
  · rw [frame_roundtrip _ _ _ fits]
    rfl

private theorem decode_frames (b : AprofBundle) (bad : Option ExecProofSection) :
    decodeAprof (encodeFrames bad b) = if bad.isSome then none else some b := by
  rcases b with ⟨x0, x1, x2, x3, x4, x5, x6, fit⟩
  have cap : 26 + x0.length + x1.length + x2.length + x3.length + x4.length + x5.length +
      x6.length < 65536 := Nat.lt_trans fit (by decide)
  obtain ⟨cap, h6⟩ := splitLength cap
  obtain ⟨cap, h5⟩ := splitLength cap
  obtain ⟨cap, h4⟩ := splitLength cap
  obtain ⟨cap, h3⟩ := splitLength cap
  obtain ⟨cap, h2⟩ := splitLength cap
  obtain ⟨cap, h1⟩ := splitLength cap
  obtain ⟨_, h0⟩ := splitLength cap
  simp only [decodeAprof, encodeFrames, List.toList_toArray, parseAprof]
  rw [bind_frame bad .header 1 x0 h0 (by decide),
      bind_frame bad .statementDigest 2 x1 h1 (by decide),
      bind_frame bad .commitmentRoot 3 x2 h2 (by decide),
      bind_frame bad .sumcheckRound 4 x3 h3 (by decide),
      bind_frame bad .sealCMask 5 x4 h4 (by decide),
      bind_frame bad .pcsOpening 6 x5 h5 (by decide),
      bind_frame bad .receiverTail 7 x6 h6 (by decide)]
  simp only [List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte, fit, ↓reduceDIte]
  cases bad with
  | none => rfl
  | some sec => cases sec <;> rfl

theorem decodeAprof_encodeAprof (b : AprofBundle) :
    decodeAprof (encodeAprof b) = some b := decode_frames b none

/-- Toggle the high bit of the selected frame tag on a canonical proof. -/
@[expose] def tamperSection (raw : ByteArray) (sec : ExecProofSection) : ByteArray :=
  match decodeAprof raw with
  | none => raw
  | some b => encodeFrames (some sec) b

theorem decode_tamper (b : AprofBundle) (sec : ExecProofSection) :
    decodeAprof (tamperSection (encodeAprof b) sec) = none := by
  simp only [tamperSection, decodeAprof_encodeAprof, decode_frames]
  rfl

theorem tamper_mutates (b : AprofBundle) (sec : ExecProofSection) :
    tamperSection (encodeAprof b) sec ≠ encodeAprof b := by
  intro he
  have h := decode_tamper b sec
  rw [he, decodeAprof_encodeAprof] at h
  cases h

end Aurora.Exec

end
