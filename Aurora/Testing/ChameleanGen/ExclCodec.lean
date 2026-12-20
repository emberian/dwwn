module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Testing.ChameleanGen.Json
import all Aurora.Testing.ChameleanGen.Json
public import Aurora.Core.BunchedUmem.ViewPcm

/-! Differential encoding of the exact leaves used in ownership checks. -/
public section
namespace Aurora.Testing.ChameleanGen.ExclCodec
open Aurora.Core.Umem

def decodeBytes (v : JsonVal) : Option ByteArray := do
  let xs ← v.asArr?
  let bs ← xs.mapM (fun x => do let n ← x.asNat?; pure (UInt8.ofNat (n % 256)))
  pure (ByteArray.mk bs.toArray)

def encodeBytes (b : ByteArray) : JsonVal :=
  .jArr (b.toList.map (fun u => .jInt (Int.ofNat u.toNat)))

def decodeExclKind (v : JsonVal) : Option ExclKind := do
  let tag ← (← v.getField? "kind").asStr?
  match tag with
  | "anchoredCell" =>
    let d ← decodeBytes (← v.getField? "digest")
    pure (.anchoredCell d)
  | "rwTwistPage" =>
    let lw ← (← v.getField? "logWords").asNat?
    pure (.rwTwistPage lw)
  | "soonSlot" =>
    let s ← (← v.getField? "slotIdx").asNat?
    let g ← (← v.getField? "gen").asNat?
    pure (.soonSlot s g)
  | "inFlightLease" =>
    let b ← (← v.getField? "bufIdx").asNat?
    let g ← (← v.getField? "gen").asNat?
    pure (.inFlightLease b g)
  | "parkedSlot" =>
    let s ← (← v.getField? "slotIdx").asNat?
    let g ← (← v.getField? "gen").asNat?
    pure (.parkedSlot s g)
  | "padTicket" => pure (.padTicket (← (← v.getField? "nonce").asNat?))
  | "retiredPad" => pure (.retiredPad (← (← v.getField? "nonce").asNat?))
  | "reuseCredit" =>
    let w ← (← v.getField? "wordArity").asNat?
    pure (.reuseCredit w)
  | _ => none

def encodeExclKind : ExclKind → JsonVal
  | .anchoredCell d => .jObj [("kind", .jStr "anchoredCell"), ("digest", encodeBytes d)]
  | .rwTwistPage lw => .jObj [("kind", .jStr "rwTwistPage"), ("logWords", .jInt (Int.ofNat lw))]
  | .soonSlot s g => .jObj [("kind", .jStr "soonSlot"), ("slotIdx", .jInt (Int.ofNat s)), ("gen", .jInt (Int.ofNat g))]
  | .inFlightLease b g => .jObj [("kind", .jStr "inFlightLease"), ("bufIdx", .jInt (Int.ofNat b)), ("gen", .jInt (Int.ofNat g))]
  | .parkedSlot s g => .jObj [("kind", .jStr "parkedSlot"), ("slotIdx", .jInt (Int.ofNat s)), ("gen", .jInt (Int.ofNat g))]
  | .padTicket n => .jObj [("kind", .jStr "padTicket"), ("nonce", .jInt (Int.ofNat n))]
  | .retiredPad n => .jObj [("kind", .jStr "retiredPad"), ("nonce", .jInt (Int.ofNat n))]
  | .reuseCredit w => .jObj [("kind", .jStr "reuseCredit"), ("wordArity", .jInt (Int.ofNat w))]

theorem protocol_roundtrip (i n : Nat) :
    decodeExclKind (encodeExclKind (.parkedSlot i n)) = some (.parkedSlot i n) ∧
    decodeExclKind (encodeExclKind (.padTicket n)) = some (.padTicket n) ∧
    decodeExclKind (encodeExclKind (.retiredPad n)) = some (.retiredPad n) :=
  ⟨rfl, rfl, rfl⟩

end Aurora.Testing.ChameleanGen.ExclCodec
