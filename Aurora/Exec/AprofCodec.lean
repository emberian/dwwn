module

public import Aurora.Exec.ProverInterface

set_option autoImplicit false
set_option maxHeartbeats 1000000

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
    if t == tag && n ≤ xs.length then some (xs.take n, xs.drop n) else none
  | _ => none

private theorem frame_roundtrip (t : UInt8) (xs rest : List UInt8) (h : xs.length < 65536) :
    readAprofFrame t (aprofFrame t xs rest) = some (xs, rest) := by
  have e : (UInt8.ofNat xs.length).toNat + 256 * (UInt8.ofNat (xs.length / 256)).toNat =
      xs.length := by
    rw [UInt8.toNat_ofNat', UInt8.toNat_ofNat']
    omega
  simp only [aprofFrame, readAprofFrame, e]
  simp

private theorem frame_wrong (t u : UInt8) (xs rest : List UInt8) (h : u ≠ t) :
    readAprofFrame t (aprofFrame u xs rest) = none := by
  simp [aprofFrame, readAprofFrame, h]

@[expose] def frameTag (bad : Option ExecProofSection) (sec : ExecProofSection) (n : UInt8) : UInt8 :=
  if bad = some sec then n ^^^ 128 else n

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
  omega

private theorem decode_frames (b : AprofBundle) (bad : Option ExecProofSection) :
    decodeAprof (encodeFrames bad b) = if bad.isSome then none else some b := by
  rcases b with ⟨x0, x1, x2, x3, x4, x5, x6, fit⟩
  have cap := fit
  unfold aproofMaxBytes at cap
  have h0 : x0.length < 65536 := by omega
  have h1 : x1.length < 65536 := by omega
  have h2 : x2.length < 65536 := by omega
  have h3 : x3.length < 65536 := by omega
  have h4 : x4.length < 65536 := by omega
  have h5 : x5.length < 65536 := by omega
  have h6 : x6.length < 65536 := by omega
  simp only [decodeAprof, encodeFrames, List.toList_toArray, parseAprof]
  cases bad with
  | none =>
    simp only [frameTag, reduceCtorEq, ↓reduceIte, frame_roundtrip 1 x0 _ h0,
      frame_roundtrip 2 x1 _ h1,
      frame_roundtrip 3 x2 _ h2,
      frame_roundtrip 4 x3 _ h3,
      frame_roundtrip 5 x4 _ h4,
      frame_roundtrip 6 x5 _ h5,
      frame_roundtrip 7 x6 _ h6,
      Option.bind_eq_bind, Option.bind_some, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true,
      fit, ↓reduceDIte, Option.isSome_none]
  | some sec =>
    cases sec <;> simp [frameTag, frame_roundtrip 1 x0 _ h0,
      frame_roundtrip 2 x1 _ h1,
      frame_roundtrip 3 x2 _ h2,
      frame_roundtrip 4 x3 _ h3,
      frame_roundtrip 5 x4 _ h4,
      frame_roundtrip 6 x5 _ h5,
      frame_roundtrip 7 x6 _ h6,
      frame_wrong 1 129 x0 _ (by decide),
      frame_wrong 2 130 x1 _ (by decide),
      frame_wrong 3 131 x2 _ (by decide),
      frame_wrong 4 132 x3 _ (by decide),
      frame_wrong 5 133 x4 _ (by decide),
      frame_wrong 6 134 x5 _ (by decide),
      frame_wrong 7 135 x6 _ (by decide)]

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
