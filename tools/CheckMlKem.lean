/-
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/
import Aurora.Protocol.Custody.AuthmeshDecision

/-!
Run `lake env lean --run tools/CheckMlKem.lean < mlkem.kat.txt` on the
NIST ACVP vectors in the pqtlsn cryptography test directory. Compare both
the shared secret and the SHA3-256 digest of the ciphertext. Also require
the accepted and rejected encapsulation key checks to run. The four KEM
policies consume these vectors as registered seat challenges and verify
a complete invocation through the replay state transition.
-/

open Aurora.Protocol.CustodyAndSettlement.MlKem
open Aurora.Exec.KeccakDuplexMerkle

private def hex (s : String) : IO Bytes := do
  unless s.length % 2 = 0 && s.toList.all Char.isHexDigit do
    throw (IO.userError "expected even-length hexadecimal input")
  let digits := s.toList.toArray.map fun c =>
    if c.isDigit then c.toNat - '0'.toNat else c.toLower.toNat - 'a'.toNat + 10
  return (List.range (s.length / 2)).map fun i =>
    UInt8.ofNat (16 * digits[2*i]! + digits[2*i+1]!)

open Aurora.Prelude (Hash256 defaultCompress256)
open Aurora.Protocol.CustodyAndSettlement

private structure Kat where
  ek : Bytes
  coins : Hash256
  secret : Bytes
  ct : Bytes

private def flipHash (x : Hash256) : Hash256 := { x with w0 := x.w0 ^^^ 1 }

private def flipByte : Bytes → Bytes
  | [] => []
  | x :: xs => (x ^^^ 1) :: xs

private def share (gate : Hash256) (i : Nat) (k : Kat) : AuthmeshShare :=
  let party := UInt64.ofNat i
  let seed : Hash256 × Hash256 := (⟨1,2,3,4⟩, ⟨5,6,7,party⟩)
  let digest := deriveExpectedKemShare defaultCompress256 gate party seed
  { witness := ⟨party,seed,digest,true⟩, ek := k.ek, ciphertext := k.ct
    response := AuthmeshShare.confirm k.secret gate digest }

/-- Every positive request uses a freshly computed invocation gate and
confirmation from the ACVP secret. Directory entries are pinned before
changing any fields in the negative cases. -/
private def checkProfile (p : AuthmeshProfile) (seats : List Kat) : IO Unit := do
  let g : AuthmeshGrant := ⟨2,7,.bushel 71,15,0,100,10⟩
  let f : AuthmeshFrame := ⟨g,7,⟨71,42⟩,1,9,⟨1,2,3,4⟩,5⟩
  let c : AuthmeshCall := ⟨{g with scope := .named f.target, mask := 2},6⟩
  let gate := p.gate f c
  let row := share gate
  let some first := seats[0]? | throw (IO.userError "missing ACVP test case")
  let a := row 0 first
  let (root, submitted) : Hash256 × List AuthmeshShare ← match p, seats with
    | .cuckooRbe 1, [_, b] =>
      let sibling := (row 1 b).pin
      pure (defaultCompress256 a.pin sibling, [{a with path := [⟨sibling,true⟩]}])
    | .thresholdWitnessKem 2 3, [_,_,z] => pure (a.pin, [a, row 2 z])
    | _, _ => pure (a.pin, seats.mapIdx row)
  let d : AuthmeshDirectory := {
    size := seats.length
    db := fun i => (row i.val seats[i.val]).row
    pad := fun i j => i.val + j.val == 1
    coins := fun i => seats[i.val].coins
    treeRoot := root }
  let accepts := fun frame shares =>
    verifyAuthmeshDecision frame c (.kem p d) (.shares shares)
  let some (next, key) := consumeAuthmesh f c (.kem p d) (.shares submitted)
    | throw (IO.userError s!"{p.label} valid request rejected")
  if next.last != c.nonce || verifyAuthmeshDecision next c key (.shares submitted) then
    throw (IO.userError s!"{p.label} replay")
  let s :: rest := submitted | throw (IO.userError "no shares")
  let bad (label : String) (xs : List AuthmeshShare) : IO Unit := do
    if accepts f xs then throw (IO.userError s!"{p.label} accepted {label}")
  if accepts {f with challenge := flipHash f.challenge} submitted then
    throw (IO.userError s!"{p.label} accepted another challenge")
  if p = .stealthKem then
    let wide := {c with child := {c.child with scope := .any}}
    let proof := AuthmeshEvidence.shares [share (p.gate f wide) 0 first]
    unless authmeshCheck f wide (.kem p d) proof && !verifyAuthmeshDecision f wide (.kem p d) proof do
      throw (IO.userError "scope escalation was not independently rejected")
  bad "insufficient shares" rest
  bad "duplicate seat" [s,s]
  bad "corrupt digest" ({s with witness := {s.witness with
    shareDigest := flipHash s.witness.shareDigest}} :: rest)
  bad "missing enrollment witness" ({s with witness := {s.witness with wfProofOk := false}} :: rest)
  bad "wrong public key" ({s with ek := flipByte s.ek} :: rest)
  bad "corrupt ciphertext" ({s with ciphertext := flipByte s.ciphertext} :: rest)
  let wrong := AuthmeshShare.confirm (flipByte first.secret) gate s.witness.shareDigest
  bad "wrong shared secret" ({s with response := wrong} :: rest)
  match s.path with
  | [] => pure ()
  | step :: path => bad "wrong path" ({s with path := {step with sibling := flipHash step.sibling} :: path} :: rest)
  IO.println s!"{p.label} accepted valid request and rejected replay and malformed shares"

def main : IO Unit := do
  let input ← IO.getStdin
  let mut casesSeen : Array Kat := #[]
  let mut valid := 0
  let mut invalid := 0
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    match (line.trimAscii.toString.splitOn " ").filter (· != "") with
    | ["encap", "1024", tc, ek, coins, hc, k] =>
      let ekBytes ← hex ek
      let m ← hex coins
      let some (secret, ct) := encaps1024 ekBytes m
        | throw (IO.userError s!"encapsulation {tc} rejected")
      unless secret == (← hex k) && ct.length == 1568 &&
          (hash256ToBytes (sha3_256Bytes ct.toByteArray)).toList == (← hex hc) do
        throw (IO.userError s!"encapsulation {tc} mismatch")
      for bad in [encaps1024 (ekBytes.drop 1) m, encaps1024 (0 :: ekBytes) m,
                  encaps1024 ekBytes (m.drop 1), encaps1024 ekBytes (0 :: m)] do
        unless bad.isNone do throw (IO.userError s!"encapsulation {tc} accepted malformed size")
      casesSeen := casesSeen.push ⟨ekBytes, hash256OfBytes m.toByteArray, ← hex k, ct⟩
    | ["ekcheck", "1024", tc, ok, ek] =>
      let actual := encaps1024 (← hex ek) (List.replicate 32 0)
      unless (ok == "0" || ok == "1") && actual.isSome == (ok == "1") do
        throw (IO.userError s!"encapsulation key check {tc} mismatch")
      if actual.isSome then valid := valid + 1 else invalid := invalid + 1
    | "encap" :: "1024" :: _ | "ekcheck" :: "1024" :: _ =>
      throw (IO.userError "malformed ML-KEM-1024 test case")
    | _ => pure ()
  let encap := casesSeen.size
  unless encap > 0 && valid > 0 && invalid > 0 do
    throw (IO.userError "missing encapsulation or key-check test cases")
  IO.println s!"ML-KEM-1024 passed {encap} encapsulations, {4*encap} size checks, {valid} valid and {invalid} invalid keys"

  let a :: b :: c :: d :: _ := casesSeen.toList
    | throw (IO.userError "need four encapsulation cases for the Authmesh profiles")
  checkProfile .stealthKem [a]
  checkProfile (.multiRecipientKem 2) [b,c]
  checkProfile (.thresholdWitnessKem 2 3) [d,a,b]
  checkProfile (.cuckooRbe 1) [c,d]
