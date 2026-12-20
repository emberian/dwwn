/- SPDX-License-Identifier: AGPL-3.0 -/
import Aurora.Proof.OcpMxfp4AndTopK
import Aurora.Proof.OcpStableTopK

open Aurora.Proof.OcpMxfp4AndTopK

/- Emit the input bytes and every observable result. The C99 verifier recomputes
   independently, including on rows where BF16 rounding could hide mistakes. -/
private abbrev Pair := OcpMxBlock17 × OcpMxBlock17

private def packed (b e : Nat) : OcpMxBlock17 :=
  ⟨Vector.replicate 16 b.toUInt8, e.toUInt8⟩

private def maximal (x w : Nat) (neg : Bool := false) : Pair :=
  (packed 0x77 x, packed (if neg then 0xff else 0x77) w)

/-- A single ±2^e contribution to the integer numerator. -/
private def unitTerm (e : Nat) (neg : Bool := false) : Pair :=
  let single (b scale : Nat) : OcpMxBlock17 :=
    ⟨Vector.ofFn fun i => if i.val == 0 then b.toUInt8 else 0, scale.toUInt8⟩
  (single 1 (e / 2), single (if neg then 9 else 1) (e - e / 2))

private def blocks (a : Array OcpMxBlock17) : IO Unit := do
  IO.println a.size
  for b in a do
    IO.println s!"{b.scale} {String.intercalate " " (b.payload.toList.map toString)}"

private def emit (tag : String) (xs ws : Array OcpMxBlock17) : IO Unit := do
  IO.println tag
  blocks xs
  blocks ws
  for x in xs, w in ws do IO.println (dot32Unscaled x w)
  match exactDyadicDot xs ws with
  | none => IO.println "0"
  | some v =>
    if v.natAbs >>> 576 != 0 then throw (IO.userError "exact numerator exceeds nine limbs")
    IO.println s!"1 {if v < 0 then 1 else 0}"
    for i in [:9] do IO.println (v.natAbs >>> (64 * i)).toUInt64
    IO.println (roundDyadicToBf16Rne v)
  match fastDotSpan44 xs ws with
  | none => IO.println "0"
  | some (a, e) => IO.println s!"1 {a} {e}"
  match dotWithFallback xs ws with
  | none => IO.println "-1"
  | some b => IO.println b

private def test (tag : String) (pairs : Array Pair) : IO Unit :=
  emit tag (pairs.map Prod.fst) (pairs.map Prod.snd)

/-- Independent rank by counting strictly better scores and earlier equal IDs. -/
private def tinyRank (s : Array Int) (i : Nat) : Nat :=
  (List.range s.size).countP fun j => s[j]! > s[i]! || (s[j]! == s[i]! && j < i)

private def smallRouters : IO Unit := do
  let mut checked := 0
  for n in [0:5] do
    for a in [0:3^n] do
      let s := Array.ofFn (fun i : Fin n => Int.ofNat ((a / 3^i.val) % 3) - 1)
      for k in [0:n+2] do
        let rankMask := Array.ofFn fun i : Fin n => tinyRank s i.val < k && k ≤ n
        unless stableTopK s k == rankMask do throw <| IO.userError s!"bad reference s={s} k={k}"
        for p in [0:n+1] do
          for m in [0:2^n] do
            let mask := Array.ofFn fun i : Fin n => m.testBit i.val
            let expected := k > 0 && k ≤ n && p < n && tinyRank s p + 1 == k && mask == rankMask
            unless checkTopK s mask p k == expected do
              throw <| IO.userError s!"bad check s={s} mask={mask} k={k} p={p}"
            checked := checked + 1
  IO.println checked

private def router (n k : Nat) : IO Unit := do
  let scores := Array.replicate n (-7 : Int)
  let mask := Array.ofFn fun i : Fin n => decide (i.val < k)
  let extra := mask.set! k true
  let swap := extra.set! (k - 1) false
  unless stableTopK scores k == mask && checkTopK scores mask (k - 1) k &&
      !checkTopK scores mask (k - 2) k && !checkTopK scores extra (k - 1) k &&
      !checkTopK scores mask.pop (k - 1) k && !checkTopK scores (mask.push false) (k - 1) k &&
      !checkTopK scores swap k k && !checkTopK scores mask (k - 1) (k + 1) do
    throw (IO.userError s!"stable top-k failed at {n} → {k}")
  IO.println s!"{n} {k}"

/-- With all gates nonzero, selected IDs 0–7 give (1−2+⋯+7−8) × 4608. -/
private def sparseMoe : IO Unit := do
  let scores := Array.replicate 256 (0 : Int)
  let run := fun mask p =>
    checkedMoeSum Aurora.Proof.MBP.intRingModel scores mask p 8
      (fun i => (i.val : Int) + 1)
      (fun i =>
        let (x, w) := maximal 0 0 (i.val % 2 == 1)
        dot32Unscaled x w)
  let mask := stableTopK scores 8
  let some value := run mask 7 | throw (IO.userError "rejected canonical tie")
  unless (run ((mask.set! 7 false).set! 8 true) 8).isNone do
    throw (IO.userError "accepted a noncanonical tie")
  IO.println value

def main : IO Unit := do
  sparseMoe
  smallRouters
  router 256 8
  router 32768 512
  for i in [:16] do IO.println (ocpDecodeTwiceE2M1 ⟨i % 16, Nat.mod_lt _ (by decide)⟩)
  for i in [:256] do IO.println ((ocpDecodeE8M0? i.toUInt8).getD 999)
  let sequential : OcpMxBlock17 :=
    ⟨Vector.ofFn fun i => (i.val + 16 * (15 - i.val)).toUInt8, 0⟩
  for b in [sequential, packed 0xf0 0] do
    for i in [:32] do IO.println (b.nibble ⟨i % 32, Nat.mod_lt _ (by decide)⟩).val
  for i in [:16] do
    for j in [:16] do
      test "nibbles" #[(packed (17 * i) 127, packed (17 * j) 127)]
  for x in [:256] do
    for w in [:256] do
      test "positive" #[maximal x w]
      test "negative" #[maximal x w true]
  test "empty" #[]
  emit "shortX" #[] #[packed 0 0]
  emit "shortW" #[packed 0 0] #[]
  test "lateNaN" #[unitTerm 1, (packed 0 1, packed 0 255)]
  test "zeroSpan" #[(packed 0x88 254, packed 0x77 254), unitTerm 0, (packed 0 0, packed 0x88 0)]
  test "mixed" #[maximal 127 127, maximal 128 127]
  for e in [:509] do
    -- All 509 possible spans, with both anchors and shifted addends nonzero.
    test "span" #[unitTerm 0, maximal (e / 2) (e - e / 2) (e % 2 == 1)]
  for neg in [false, true] do
    let xs := (Array.replicate 63 (maximal 22 22 neg)).push (maximal 0 0 neg)
    test "limit64" xs
    test "limit65" (xs.push (maximal 0 0 neg))
    test "bound8192" (Array.replicate 8192 (maximal 254 254 neg))
    -- Force a carry through seven full low words, then cancel the high term.
    let ones := Array.ofFn fun i : Fin 508 => unitTerm i.val neg
    let high := unitTerm 508 (!neg)
    test "carry" (ones ++ #[unitTerm 0 neg, high])
    test "borrow" #[unitTerm 508 neg, unitTerm 0 (!neg)]
  -- Cross-word borrows and alternating signs under extreme cancellation.
  let cancel := #[maximal 254 254, maximal 254 254 true]
  test "cancel" cancel
  test "residual" (cancel.push (unitTerm 0))
  let tie := cancel ++ #[unitTerm 256, unitTerm 248]
  test "halfway" tie
  test "decisive" (tie.push (unitTerm 0))
  for neg in [false, true] do
    for terms in [#[unitTerm 122 neg], #[unitTerm 123 neg, unitTerm 122 neg],
                  #[unitTerm 130 neg, unitTerm 122 (!neg)],
                  #[unitTerm 256 neg, unitTerm 249 neg, unitTerm 248 neg],
                  #[unitTerm 257 neg, unitTerm 248 (!neg)],
                  #[unitTerm 384 neg, unitTerm 375 (!neg)]] do
      for delta in [#[], #[unitTerm 0], #[unitTerm 0 true]] do
        test "rne" (cancel ++ terms ++ delta)
  -- Deterministic mixed packed bytes with independently varied low/high nibbles.
  for k in [:256] do
    let mk (s : Nat) : OcpMxBlock17 :=
      ⟨Vector.ofFn fun i => (s + (i.val + 3) * (s * 37 + 19)).toUInt8, (s % 255).toUInt8⟩
    test "lanes" #[(mk k, mk (k * 11 + 63)), (mk (k + 3), mk (k * 11 + 67))]
  IO.println "end"
