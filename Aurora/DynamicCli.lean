import Aurora.Exec.CircuitInstance
import Aurora.Exec.CircuitVerifier
import Aurora.Target.BoundReceiver
import Aurora.Exec.ByteCursor
import Lean.Data.Json.Parser
import Lean.Data.Json.Printer

set_option autoImplicit false

/-! CLI-only input formats. The library receiver consumes a typed statement and APRF bytes. -/

namespace Aurora.DynamicCli

open Aurora.Exec
open Lean (Json)

/-- Keep memory bounded even when the file size is unknown or the source gives short reads. -/
def readBounded (path : String) (limit : Nat) : IO ByteArray :=
  IO.FS.withFile path .read fun h => do
    let mut bs := ByteArray.empty
    repeat
      let chunk ← h.read (min 8192 (limit + 1 - bs.size)).toUSize
      if chunk.isEmpty then break
      bs := bs ++ chunk
      if bs.size > limit then throw (IO.userError s!"{path} exceeds {limit} bytes")
    return bs

private def jsonDocument (bs : ByteArray) (depth : Nat) (maxDigits := 20) : Except String Json := do
  let some s := String.fromUTF8? bs | throw "expected UTF-8 JSON"
  -- Numeric fields always contain decimal integers. Bound the cost of
  -- constructing the parser's arbitrary precision intermediate values.
  let mut digits := 0
  for c in s do
    if c.isDigit then
      digits := digits + 1
      if digits > maxDigits then throw "integer exceeds the format limit"
    else
      if digits > 0 && (c == '.' || c == 'e' || c == 'E') then
        throw "expected an unsigned decimal integer"
      digits := 0
  Std.Internal.Parsec.String.Parser.run (do
    Std.Internal.Parsec.String.ws
    let j ← Lean.Json.Parser.anyCore depth
    Std.Internal.Parsec.eof
    return j) s

private def jsonWord (j : Json) : Except String UInt64 := do
  let n ← j.getNat?
  unless n < 2^64 do throw "word exceeds UInt64"
  return n.toUInt64

/-- Dynamic flags are unique key/value pairs in any order. -/
def options (allowed : List String) : List String → Option (List (String × String))
  | [] => some []
  | key :: value :: rest => do
    guard (allowed.contains key && !value.isEmpty && !value.startsWith "--")
    let opts ← options allowed rest
    guard (opts.lookup key).isNone
    return (key, value) :: opts
  | [_] => none

/-! Circuit statements carry their own rows and public input vector. Both
formats construct the same typed instance. Binary decoding advances one
cursor and checks untrusted dimensions before allocating any payload. -/

open Aurora.Prelude Aurora.Core.Syntax Aurora.Exec.FieldsSoA Aurora.Exec.Circuit384
open Aurora.Proof.ProvableCircuit

private def maxCircuitWords := CircuitDynamicStatement.transportWords
private def maxBank := CircuitDynamicStatement.transportBank
/-- Word programs of the compiler keep their own, smaller limit. -/
private def maxProgramWords := 65536
private def maxProgramCells := 4096

private abbrev Reader := StateT ByteCursor (Except String)

private def readField {α : Type} (read : ByteCursor → Option (α × ByteCursor)) : Reader α :=
  fun c => match read c with
    | some pair => .ok pair
    | none => .error "truncated circuit input"

private def nextWord : Reader UInt64 := readField readU64LE
private def nextScalar : Reader GF192Word := readField readGF192LE

private def nextCount (maxSize : Nat) : Reader Nat := do
  let n := (← nextWord).toNat
  if n > maxSize then throw "circuit input count exceeds the format limit"
  return n

private def nextArray {α : Type} (n : Nat) (item : Reader α) : Reader (Array α) := do
  let mut out := Array.emptyWithCapacity n
  for _ in [:n] do out := out.push (← item)
  return out

private def nextHash : Reader Hash256 := do
  return ⟨← nextWord, ← nextWord, ← nextWord, ← nextWord⟩

private def nextShell : Reader ShellOp := do
  match (← nextWord) with
  | 1 => return .checkBoundary .committedCell (← nextHash) (← nextHash)
  | 3 => return .checkBoundary .authenticatedInput (← nextHash) (← nextHash)
  | 4 => return .checkBoundary .virtualWire (← nextHash) (← nextHash)
  | 5 => return .checkBoundary .sharedNode (← nextHash) (← nextHash)
  | 2 =>
    let leaf ← nextHash
    let root ← nextHash
    let steps ← nextArray (← nextCount 64) (do
      let sib ← nextHash
      return MerkleStep256.mk sib ((← nextCount 1) == 1))
    return .verifyMerkle256 leaf root steps.toList
  | _ => throw "unsupported circuit shell opcode"

private def nextAffine : Reader (SparseAffine GF192Word) := do
  let offset ← nextScalar
  let inputs ← nextCount (maxCircuitWords / 4)
  let wires ← nextCount (maxCircuitWords / 4)
  let term : Reader (Nat × GF192Word) := do return ((← nextWord).toNat, ← nextScalar)
  let a ← nextArray inputs term
  let b ← nextArray wires term
  return ⟨offset, a.toList, b.toList⟩

private def nextStatement : Reader CircuitDynamicStatement := do
  unless (← nextWord) == 0x33534D54525541 do throw "bad circuit statement magic"
  let n ← nextCount maxBank
  let p ← nextCount maxBank
  let r ← nextCount maxBank
  let h ← nextCount (maxCircuitWords / 9)
  let k ← nextCount shippedLogQueries
  let pub ← nextArray p nextScalar
  let shell ← nextArray h nextShell
  let rows ← nextArray r (do return GateRow.mk (← nextAffine) (← nextAffine) (← nextAffine))
  return { circuit := ⟨rows.toList, p⟩, pubInputs := pub, numWires := n, shell := shell.toList,
           logQueries := k }

private def nextWitness : Reader CircuitDynamicWitness := do
  unless (← nextWord) == 0x32544957525541 do throw "bad circuit witness magic"
  let wires ← nextArray (← nextCount maxBank) nextScalar
  return { privWires := wires, hidingSalt := ← readField readDigest384LE }

private def binaryInput {α : Type} (read : Reader α) (bs : ByteArray) : Except String α := do
  let (a, c) ← read.run ⟨bs,0⟩
  unless c.byteOff == bs.size do throw "trailing data after circuit input"
  return a

private def checkFields (j : Json) (keys : List String) : Except String Unit := do
  for (k, _) in (← j.getObj?) do
    unless keys.contains k do throw s!"unexpected field {k}"

private def fieldArray (j : Json) (k : String) (limit : Nat) (optional := false) :
    Except String (Array Json) := do
  if optional && !(← j.getObj?).contains k then return #[]
  let xs ← (← j.getObjVal? k).getArr?
  if xs.size > limit then throw s!"too many elements in {k}"
  return xs

private def jsonScalar (j : Json) : Except String GF192Word := do
  let #[x,y,z] ← j.getArr? | throw "expected three UInt64 scalar limbs"
  return ⟨← jsonWord x, ← jsonWord y, ← jsonWord z⟩

private def jsonHash (j : Json) : Except String Hash256 := do
  let #[x,y,z,w] ← j.getArr? | throw "expected four UInt64 hash limbs"
  return ⟨← jsonWord x, ← jsonWord y, ← jsonWord z, ← jsonWord w⟩

private def jsonShell (j : Json) : Except String ShellOp := do
  let obj ← j.getObj?
  unless obj.size == 1 do throw "expected a single shell operation"
  if let some arg := obj.get? "checkBoundary" then
    let #[expected,actual] ← arg.getArr? | throw "expected two boundary hashes"
    return .checkBoundary .committedCell (← jsonHash expected) (← jsonHash actual)
  if let some arg := obj.get? "checkAuthenticatedInput" then
    let #[expected,actual] ← arg.getArr? | throw "expected two boundary hashes"
    return .checkBoundary .authenticatedInput (← jsonHash expected) (← jsonHash actual)
  if let some arg := obj.get? "verifyMerkle256" then
    let #[leaf,root,path] ← arg.getArr? | throw "expected a leaf, root and path"
    let steps ← path.getArr?
    if steps.size > 64 then throw "Merkle path exceeds 64 steps"
    let parsed ← steps.mapM fun step => do
      let #[sib,bit] ← step.getArr? | throw "expected a sibling hash and direction"
      return MerkleStep256.mk (← jsonHash sib) (← bit.getBool?)
    return .verifyMerkle256 (← jsonHash leaf) (← jsonHash root) parsed.toList
  throw "unsupported circuit shell operation"

private def jsonAffine (j : Json) : Except String (SparseAffine GF192Word) := do
  checkFields j ["offset","inputs","wires"]
  let offset ← match (← j.getObj?).get? "offset" with
    | some x => jsonScalar x
    | none => pure gf192Zero
  let terms (key : String) := do
    let entries ← fieldArray j key (maxCircuitWords / 4) true
    let ts ← entries.mapM fun t => do
      let #[idx,coeff] ← t.getArr? | throw "expected an index and scalar coefficient"
      return ((← jsonWord idx).toNat, ← jsonScalar coeff)
    return ts.toList
  return ⟨offset, ← terms "inputs", ← terms "wires"⟩

private def jsonStatement (j : Json) : Except String CircuitDynamicStatement := do
  checkFields j ["numWires","pubInputs","rows","shell","logQueries"]
  let n := (← jsonWord (← j.getObjVal? "numWires")).toNat
  if n > maxBank then throw "too many circuit wires"
  -- Omitted means the shipped 256-query profile. Two selects the four-query test profile.
  let k ← match (← j.getObj?).get? "logQueries" with
    | some x => pure (← jsonWord x).toNat
    | none => pure shippedLogQueries
  if k > shippedLogQueries then throw "logQueries exceeds the shipped profile"
  let pub ← (← fieldArray j "pubInputs" maxBank).mapM jsonScalar
  let ops ← (← fieldArray j "shell" (maxCircuitWords / 9) true).mapM jsonShell
  let rows ← (← fieldArray j "rows" maxBank).mapM fun g => do
    checkFields g ["left","right","out"]
    return GateRow.mk (← jsonAffine (← g.getObjVal? "left"))
      (← jsonAffine (← g.getObjVal? "right")) (← jsonAffine (← g.getObjVal? "out"))
  return { circuit := ⟨rows.toList,pub.size⟩, pubInputs := pub, numWires := n, shell := ops.toList,
           logQueries := k }

private def jsonWitness (j : Json) : Except String CircuitDynamicWitness := do
  checkFields j ["privWires","hidingSalt"]
  let wires ← (← fieldArray j "privWires" maxBank).mapM jsonScalar
  let #[a,b,c,d,e,f] ← (← fieldArray j "hidingSalt" 6).mapM jsonWord
    | throw "expected six UInt64 salt limbs"
  return { privWires := wires, hidingSalt := ⟨a,b,c,d,e,f⟩ }

/-- A statement below the shipped query profile is refused unless the caller
asks for the test profile by name. The profile is part of the statement
digest, so a proof cannot be moved between profiles. -/
def readCircuitStatement (path : String) (allowTest := false) : IO CircuitDynamicStatement := do
  let s ← if path.endsWith ".json" then do
      let bs ← readBounded path (32 * 1024 * 1024)
      IO.ofExcept ((jsonDocument bs 8).bind jsonStatement)
    else do
      IO.ofExcept (binaryInput nextStatement (← readBounded path (8 * maxCircuitWords)))
  unless s.streamLength ≤ maxCircuitWords && s.admitted do throw (IO.userError "invalid circuit dimensions, wire index, shell or profile")
  unless s.shipped || allowTest do
    throw (IO.userError s!"statement asks for 2^{s.logQueries} queries per stage, below the shipped 256; pass --test-profile to accept it")
  return s

def readCircuitWitness (path : String) : IO CircuitDynamicWitness := do
  if path.endsWith ".json" then
    let bs ← readBounded path (2 * 1024 * 1024)
    IO.ofExcept ((jsonDocument bs 3).bind jsonWitness)
  else
    IO.ofExcept (binaryInput nextWitness (← readBounded path (8 * (8 + 3 * maxBank))))

def emitCircuitStatement (path : String) (s : CircuitDynamicStatement) : IO Unit := do
  let words := s.words
  let buf := ByteArray.emptyWithCapacity (8 * words.length)
  IO.FS.writeBinFile path (words.foldl writeU64LE ⟨buf⟩).raw

/-! The compiler consumes the proof CLI's circuit format or an explicitly
scoped word program. A bound program carries its source table and shell.
Opening data and the public vector are supplied when the artifact runs. -/

open Aurora.Target.Receiver Aurora.Target.ChainPackage

structure CompileStatement where
  arity : Nat
  maxDeg : Nat := 2
  width : Nat := 6
  ops : List (VOp UInt64) := []
  bound : Option (BoundTwoStratumProg UInt64) := none
  gfOps : Option (List (VOp GF2_192)) := none
  modulusP : Option Nat := none
  guardedLoop : Option (Nat × UInt64 × UInt64) := none

private def indexOfJson (x : Json) : Except String Nat :=
  (jsonWord x).map UInt64.toNat

private def jsonVOp (j : Json) : Except String (VOp UInt64) := do
  match ← j.getArr? with
  | #[.str "loadInput", i] => return .loadInput (← indexOfJson i)
  | #[.str "loadConst", k] => return .loadConst (← jsonWord k)
  | #[.str "addWires", i, k] => return .addWires (← indexOfJson i) (← indexOfJson k)
  | #[.str "subWires", i, k] => return .subWires (← indexOfJson i) (← indexOfJson k)
  | #[.str "mulWires", i, k] => return .mulWires (← indexOfJson i) (← indexOfJson k)
  | #[.str "negWire", i] => return .negWire (← indexOfJson i)
  | #[.str "scaleWire", k, i] => return .scaleWire (← jsonWord k) (← indexOfJson i)
  | #[.str "assertZero", i] => return .assertZero (← indexOfJson i)
  | _ => throw "expected a VOp with the declared number of operands"

private def jsonLimb (x : Json) : Except String (Fin 4) := do
  let i ← x.getNat?
  if hi : i < 4 then return ⟨i,hi⟩
  throw "limb index must be in 0..3"

private def jsonSource (j : Json) : Except String BoundInputSource := do
  match ← j.getArr? with
  | #[.str "authenticatedCalldata", i] => return .authenticatedCalldata (← indexOfJson i)
  | #[.str "squeezedChallenge", i] => return .squeezedChallenge (← indexOfJson i)
  | #[.str "squeezedChallengeLimb", i, k] =>
    return .squeezedChallengeLimb (← indexOfJson i) (← jsonLimb k)
  | #[.str "verifiedMerkleLeaf", i, k] =>
    return .verifiedMerkleLeaf (← indexOfJson i) (← jsonLimb k)
  | _ => throw "expected a bound input source"

private def jsonDynShell (j : Json) : Except String DynShellOp := do
  match ← j.getArr? with
  | #[.str "absorbPublicSlice", i, n] =>
    return .absorbPublicSlice (← indexOfJson i) (← indexOfJson n)
  | #[.str "absorbProofSlice", i, n] =>
    return .absorbProofSlice (← indexOfJson i) (← indexOfJson n)
  | #[.str "squeezeChallenge256", tag] => return .squeezeChallenge256 (← jsonWord tag)
  | #[.str "verifyMerkle256Dyn", leaf, root, siblings, dirs] =>
    let steps ← dirs.getArr?
    if steps.size > 64 then throw "Merkle path exceeds 64 steps"
    return .verifyMerkle256Dyn (← indexOfJson leaf) (← indexOfJson root)
      (← indexOfJson siblings) (← steps.mapM Lean.Json.getBool?).toList
  | _ => throw "expected a dynamic shell operation"

private def jsonProgram (j : Json) : Except String CompileStatement := do
  let obj ← j.getObj?
  let arity ← indexOfJson (← j.getObjVal? "arity")
  if arity > maxProgramCells then throw "too many verifier inputs"
  let maxDeg := (← (obj.get? "maxDeg").mapM indexOfJson).getD 2
  let width := (← (obj.get? "width").mapM indexOfJson).getD 6
  let modulusP ← (obj.get? "modulusP").mapM fun v => do
    let p ← v.getNat?
    unless 1 < p && p < 2^256 do throw "modulus must lie in [2, 2^256)"
    return p
  let common := ["arity", "maxDeg", "width", "modulusP"]
  let base : CompileStatement := {arity, maxDeg, width, modulusP}
  if let some arg := obj.get? "guardedLoop" then
    checkFields j ("guardedLoop" :: common)
    unless arity == 3 do throw "guardedLoop expects [input, selector, claim]"
    let #[n,yes,no] ← arg.getArr? | throw "expected [iterations, yes, no]"
    let steps ← indexOfJson n
    if steps > maxProgramWords then throw "too many loop iterations"
    return {base with guardedLoop := some (steps, ← jsonWord yes, ← jsonWord no)}
  let fields := ["pubWords", "proofWords", "shell", "sources"]
  checkFields j ("ops" :: common ++ fields)
  let ops := (← (← fieldArray j "ops" maxProgramWords).mapM jsonVOp).toList
  unless checkVProgWellScoped arity ops do throw "undefined wire or undeclared input"
  unless fields.any obj.contains do return {base with ops}
  let pubWords ← indexOfJson (← j.getObjVal? "pubWords")
  let proofWords ← indexOfJson (← j.getObjVal? "proofWords")
  if pubWords + proofWords > maxProgramWords then throw "too many shell words"
  let sources := (← (← fieldArray j "sources" maxProgramCells).mapM jsonSource).toList
  let dynShell := (← (← fieldArray j "shell" maxProgramCells).mapM jsonDynShell).toList
  -- Bound the expanded transcript before either emitter allocates its
  -- per-word producers. Reusing one slice many times still consumes budget.
  let mut absorbed := 0
  let mut hashed := 0
  for op in dynShell do
    match op with
    | .absorbPublicSlice _ k | .absorbProofSlice _ k => absorbed := absorbed + k
    | .squeezeChallenge256 _ =>
      hashed := hashed + absorbed + 1
      absorbed := absorbed + 5
    | .verifyMerkle256Dyn .. => pure ()
    if absorbed > maxProgramWords || hashed > maxProgramWords then
      throw "expanded transcript exceeds the compiler word limit"
  unless sources.length == arity do throw "arity must match the source count"
  let p : BoundTwoStratumProg UInt64 := { prog := ⟨[], [], ops⟩, sources, pubWords, proofWords, dynShell }
  unless checkDynShell p do throw "invalid shell slice, opening or source index"
  return {base with ops, bound := some p}

private def compileCircuitInput (s : CircuitDynamicStatement) : Except String CompileStatement := do
  unless s.streamLength ≤ maxCircuitWords && s.admitted do throw "invalid circuit dimensions, wire index or shell"
  let ops := emitRows s.pubInputs 0 s.circuit.rows
  unless checkVProgWellScoped s.numWires ops do throw "invalid circuit lowering"
  return {arity := s.numWires, gfOps := some ops}

/-- Accept either a `--dynamic-stmt` document or a word/shell program. Parse
the whole document once, including all declared dimensions, before emitting. -/
def readCompileStatement (path : String) : IO CompileStatement := do
  if path.endsWith ".json" then
    let j ← IO.ofExcept (jsonDocument (← readBounded path (4 * 1024 * 1024)) 8 78)
    if (← IO.ofExcept j.getObj?).contains "numWires" then
      return ← IO.ofExcept ((jsonStatement j).bind compileCircuitInput)
    return ← IO.ofExcept (jsonProgram j)
  let bs ← readBounded path (8 * maxCircuitWords)
  IO.ofExcept ((binaryInput nextStatement bs).bind compileCircuitInput)

end Aurora.DynamicCli
