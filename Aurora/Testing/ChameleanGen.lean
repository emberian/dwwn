module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.ModesAndGrades
public import Aurora.Core.BunchedUmem
public import Aurora.Core.CostModel
public import Aurora.Core.Syntax
public import Aurora.Meta.Stage
public import Aurora.Proof.MBP
public import Aurora.Proof.FoldCore
public import Aurora.Choreo.Core
public import Aurora.OS.Kernel
public import Aurora.OS.SoonvarAndMembrane
public import Aurora.Hardware.TimelineSilicon
public import Aul4.KernelSpec

/-!
# `Aurora.Testing.ChameleanGen` — Constrained Inductive-Relation PBT (`aurora-pbt`) & Differential Driver

Constructive, zero-`Classical.choice` property-based testing engine and JSON-line differential
driver for Aurora & `aul4` (Lean `v4.37.1`):

1. **Deterministic `SplitMix64` PRNG + Fisher–Yates Permuter + Structural Counterexample Shrinker**;
2. **Constrained Inductive-Relation Generators (`100%` valid by construction, `0%` discard exhaustion)**:
   - `genSplitViewPair` / `genSplitViewTriple`: 16-ary `UmemView` triples satisfying `SplitView`
     (`roSensory` overlap, `exclLeaf` disjointness, nested `capNode` fixed guards);
   - `genReadOnceMbp`: Fisher–Yates variable-permuted Read-Once `MBP Int (k+k) w` + non-Boolean `Int` points;
   - `genTwoStageWalkArena`: `Sv39 × Sv39x4` guest page-table arenas satisfying `NoFenceIn` and
     `StoresDisjointFromPtes` (plus companion unrestricted-store generator for falsification);
   - `genAffProg` & `genSealCTriple`: well-typed `AffProg` staging computations and `SealC` blinded triples;
3. **Executable Property Suite + 3 Planted-Conjecture Kill & Shrink Checks**:
   - CLI: `aurora-pbt [--samples N] [--seed S] [--json PATH]`
   - OS vectors: `aurora-pbt --os-vectors [--samples N] [--seed S]` (TSV stdout).
   - Differential driver: `aurora-pbt --diffo-driver` (JSON-line stdin/stdout over real `Aurora.*`/`Aul4.*` symbols).
-/

public section

namespace Aurora.Testing.ChameleanGen

open Aurora.Core
open Aurora.Core.Umem
open Aurora.Core.CostModel
open Aurora.Core.Syntax
open Aurora.Meta.Stage
open Aurora.Proof.MBP
open Aurora.Proof.FoldCore
open Aurora.Choreo
open Aurora.OS
open Aul4

/-! ## 1. Pure Zero-Dependency Arbitrary-Precision JSON Codec -/

inductive JsonVal where
  | jNull
  | jBool (b : Bool)
  | jInt  (n : Int)
  | jStr  (s : String)
  | jArr  (xs : List JsonVal)
  | jObj  (kvs : List (String × JsonVal))
  deriving Repr, Inhabited

private def hexDigit (n : Nat) : Char :=
  match n % 16 with
  | 0 => '0' | 1 => '1' | 2 => '2' | 3 => '3'
  | 4 => '4' | 5 => '5' | 6 => '6' | 7 => '7'
  | 8 => '8' | 9 => '9' | 10 => 'a' | 11 => 'b'
  | 12 => 'c' | 13 => 'd' | 14 => 'e' | _ => 'f'

private def escapeJsonChar (c : Char) : String :=
  match c with
  | '"'  => "\\\""
  | '\\' => "\\\\"
  | '\n' => "\\n"
  | '\r' => "\\r"
  | '\t' => "\\t"
  | _ =>
    let code := c.toNat
    if code < 32 then
      let h1 := hexDigit (code / 16)
      let h0 := hexDigit (code % 16)
      s!"\\u00{h1}{h0}"
    else
      String.singleton c

def escapeJsonStr (s : String) : String :=
  let body := s.toList.foldl (fun acc c => acc ++ escapeJsonChar c) ""
  "\"" ++ body ++ "\""

def renderJsonFuel : Nat → JsonVal → String
  | 0, _ => "null"
  | _ + 1, .jNull => "null"
  | _ + 1, .jBool true => "true"
  | _ + 1, .jBool false => "false"
  | _ + 1, .jInt n => toString n
  | _ + 1, .jStr s => escapeJsonStr s
  | fuel + 1, .jArr xs => "[" ++ ",".intercalate (xs.map (renderJsonFuel fuel)) ++ "]"
  | fuel + 1, .jObj kvs =>
    let parts := kvs.map fun p => escapeJsonStr p.1 ++ ":" ++ renderJsonFuel fuel p.2
    "{" ++ ",".intercalate parts ++ "}"

def JsonVal.render (v : JsonVal) : String :=
  renderJsonFuel 256 v

private def isSpace (c : Char) : Bool :=
  c == ' ' || c == '\t' || c == '\n' || c == '\r'

private def skipWs : List Char → List Char
  | [] => []
  | c :: cs => if isSpace c then skipWs cs else c :: cs

private def isDigit (c : Char) : Bool :=
  '0' ≤ c && c ≤ '9'

private def hexVal (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then some (10 + c.toNat - 'a'.toNat)
  else if 'A' ≤ c && c ≤ 'F' then some (10 + c.toNat - 'A'.toNat)
  else none

private def parseJsonStrAux : Nat → List Char → List Char → Option (String × List Char)
  | 0, _, _ => none
  | _ + 1, [], _ => none
  | _ + 1, '"' :: rest, acc => some (String.ofList acc.reverse, rest)
  | fuel + 1, '\\' :: esc :: rest, acc =>
    match esc with
    | '"'  => parseJsonStrAux fuel rest ('"' :: acc)
    | '\\' => parseJsonStrAux fuel rest ('\\' :: acc)
    | '/'  => parseJsonStrAux fuel rest ('/' :: acc)
    | 'n'  => parseJsonStrAux fuel rest ('\n' :: acc)
    | 'r'  => parseJsonStrAux fuel rest ('\r' :: acc)
    | 't'  => parseJsonStrAux fuel rest ('\t' :: acc)
    | 'b'  => parseJsonStrAux fuel rest (Char.ofNat 8 :: acc)
    | 'f'  => parseJsonStrAux fuel rest (Char.ofNat 12 :: acc)
    | 'u'  =>
      match rest with
      | a :: b :: c :: d :: tl =>
        match hexVal a, hexVal b, hexVal c, hexVal d with
        | some va, some vb, some vc, some vd =>
          let code := va * 4096 + vb * 256 + vc * 16 + vd
          parseJsonStrAux fuel tl (Char.ofNat code :: acc)
        | _, _, _, _ => none
      | _ => none
    | _ => none
  | fuel + 1, c :: rest, acc => parseJsonStrAux fuel rest (c :: acc)

private def parseNatDigits : List Char → Nat → Bool → Option (Nat × List Char)
  | [], acc, true => some (acc, [])
  | [], _, false => none
  | c :: cs, acc, seen =>
    if isDigit c then
      parseNatDigits cs (acc * 10 + (c.toNat - '0'.toNat)) true
    else if seen then
      some (acc, c :: cs)
    else
      none

private def parseJsonInt (cs : List Char) : Option (Int × List Char) :=
  match cs with
  | '-' :: rest =>
    match parseNatDigits rest 0 false with
    | some (n, tl) => some (-(Int.ofNat n), tl)
    | none => none
  | _ =>
    match parseNatDigits cs 0 false with
    | some (n, tl) => some (Int.ofNat n, tl)
    | none => none

private def parseJsonFuel : Nat → List Char → Option (JsonVal × List Char)
  | 0, _ => none
  | fuel + 1, cs =>
    match skipWs cs with
    | [] => none
    | 'n' :: 'u' :: 'l' :: 'l' :: rest => some (.jNull, rest)
    | 't' :: 'r' :: 'u' :: 'e' :: rest => some (.jBool true, rest)
    | 'f' :: 'a' :: 'l' :: 's' :: 'e' :: rest => some (.jBool false, rest)
    | '"' :: rest =>
      match parseJsonStrAux (rest.length + 1) rest [] with
      | some (s, tl) => some (.jStr s, tl)
      | none => none
    | '[' :: rest => parseJsonArr fuel (skipWs rest) []
    | '{' :: rest => parseJsonObj fuel (skipWs rest) []
    | c :: rest =>
      if c == '-' || isDigit c then
        match parseJsonInt (c :: rest) with
        | some (n, tl) => some (.jInt n, tl)
        | none => none
      else
        none
where
  parseJsonArr : Nat → List Char → List JsonVal → Option (JsonVal × List Char)
    | 0, _, _ => none
    | _, ']' :: rest, acc => some (.jArr acc.reverse, rest)
    | fuel + 1, cs, acc =>
      match parseJsonFuel fuel cs with
      | none => none
      | some (v, tl) =>
        match skipWs tl with
        | ',' :: more => parseJsonArr fuel (skipWs more) (v :: acc)
        | ']' :: more => some (.jArr (v :: acc).reverse, more)
        | _ => none
  parseJsonObj : Nat → List Char → List (String × JsonVal) → Option (JsonVal × List Char)
    | 0, _, _ => none
    | _, '}' :: rest, acc => some (.jObj acc.reverse, rest)
    | fuel + 1, '"' :: rest, acc =>
      match parseJsonStrAux (rest.length + 1) rest [] with
      | none => none
      | some (k, tl1) =>
        match skipWs tl1 with
        | ':' :: tl2 =>
          match parseJsonFuel fuel (skipWs tl2) with
          | none => none
          | some (v, tl3) =>
            match skipWs tl3 with
            | ',' :: more => parseJsonObj fuel (skipWs more) ((k, v) :: acc)
            | '}' :: more => some (.jObj ((k, v) :: acc).reverse, more)
            | _ => none
        | _ => none
    | _, _, _ => none

def parseJson (s : String) : Option JsonVal :=
  let cs := s.toList
  let fuel := cs.length * 4 + 32
  match parseJsonFuel fuel cs with
  | some (v, rest) =>
    match skipWs rest with
    | [] => some v
    | _ => none
  | none => none

private def JsonVal.getField? (key : String) : JsonVal → Option JsonVal
  | .jObj kvs =>
    match kvs.find? (fun p => p.1 == key) with
    | some (_, v) => some v
    | none => none
  | _ => none

private def JsonVal.asStr? : JsonVal → Option String
  | .jStr s => some s
  | _ => none

private def JsonVal.asBool? : JsonVal → Option Bool
  | .jBool b => some b
  | _ => none

private def JsonVal.asInt? : JsonVal → Option Int
  | .jInt n => some n
  | .jStr s =>
    match parseJsonInt s.toList with
    | some (n, []) => some n
    | _ => none
  | _ => none

private def JsonVal.asNat? (v : JsonVal) : Option Nat :=
  match v.asInt? with
  | some n => if 0 ≤ n then some n.toNat else none
  | none => none

private def JsonVal.asArr? : JsonVal → Option (List JsonVal)
  | .jArr xs => some xs
  | _ => none

private def JsonVal.asUInt64? (v : JsonVal) : Option UInt64 :=
  match v.asNat? with
  | some n => some (UInt64.ofNat n)
  | none => none

/-! ## 2. Deterministic `SplitMix64` PRNG, `Gen`, Fisher–Yates Shuffle, & Structural Shrinker -/

structure Rng where
  state : UInt64
  deriving DecidableEq, Repr

namespace Rng

def xorNib (a b : Nat) : Nat :=
  let b0 := if (a % 2) != (b % 2) then 1 else 0
  let b1 := if ((a / 2) % 2) != ((b / 2) % 2) then 2 else 0
  let b2 := if ((a / 4) % 2) != ((b / 4) % 2) then 4 else 0
  let b3 := if ((a / 8) % 2) != ((b / 8) % 2) then 8 else 0
  b0 + b1 + b2 + b3

def xorNat16 : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | k + 1, a, b => xorNib (a % 16) (b % 16) + 16 * xorNat16 k (a / 16) (b / 16)

def xorU64 (a b : UInt64) : UInt64 :=
  UInt64.ofNat (xorNat16 16 a.toNat b.toNat)

def shrU64 (a : UInt64) (s : Nat) : UInt64 :=
  UInt64.ofNat (a.toNat / (Nat.pow 2 s))

def nextU64 (r : Rng) : UInt64 × Rng :=
  let s := r.state + 0x9e3779b97f4a7c15
  let z1 := (xorU64 s (shrU64 s 30)) * 0xbf58476d1ce4e5b9
  let z2 := (xorU64 z1 (shrU64 z1 27)) * 0x94d049bb133111eb
  (xorU64 z2 (shrU64 z2 31), { state := s })

def nextNat (bound : Nat) (r : Rng) : Nat × Rng :=
  if bound == 0 then
    (0, r)
  else
    let (w, r') := r.nextU64
    (w.toNat % bound, r')

def nextBool (r : Rng) : Bool × Rng :=
  let (w, r') := r.nextU64
  (w.toNat % 2 == 1, r')

def nextIntRange (lo hi : Int) (r : Rng) : Int × Rng :=
  if hi ≤ lo then (lo, r)
  else
    let span := (hi - lo + 1).toNat
    let (off, r') := r.nextNat span
    (lo + Int.ofNat off, r')

private def shuffleArrAux {α : Type} [Inhabited α] : Nat → Array α → Rng → Array α × Rng
  | 0, arr, r => (arr, r)
  | i + 1, arr, r =>
    let (j, r') := r.nextNat (i + 1)
    let arr' :=
      if h1 : i < arr.size then
        if h2 : j < arr.size then
          let vi := arr[i]
          let vj := arr[j]
          (arr.set i vj h1).set j vi (by simpa using h2)
        else arr
      else arr
    shuffleArrAux i arr' r'

/-- True Fisher–Yates uniform permutation on `List α`. -/
def shuffle {α : Type} [Inhabited α] (xs : List α) (r : Rng) : List α × Rng :=
  let arr := xs.toArray
  if arr.size ≤ 1 then
    (xs, r)
  else
    let (arr', r') := shuffleArrAux (arr.size - 1) arr r
    (arr'.toList, r')

end Rng

abbrev Gen (α : Type) := Rng → α × Rng

@[expose] def genPure {α : Type} (x : α) : Gen α := fun r => (x, r)

@[expose] def genBind {α β : Type} (ga : Gen α) (f : α → Gen β) : Gen β :=
  fun r =>
    let (a, r1) := ga r
    f a r1

@[expose] def genList {α : Type} : Nat → Gen α → Gen (List α)
  | 0, _ => genPure []
  | n + 1, g =>
    genBind g fun x =>
      genBind (genList n g) fun xs =>
        genPure (x :: xs)

/-- Generic greedy structural counterexample shrinker with explicit step budget (`0 Classical.choice`). -/
@[expose] def shrinkLoop {α : Type} (isFailing : α → Bool) (candidates : α → List α) :
    Nat → α → Nat → α × Nat
  | 0, cur, steps => (cur, steps)
  | fuel + 1, cur, steps =>
    match (candidates cur).find? isFailing with
    | some smaller => shrinkLoop isFailing candidates fuel smaller (steps + 1)
    | none => (cur, steps)

/-! ## 3. Constructive Structural Equality & Helpers for `UmemView` -/

private def allFin16 (f : Fin 16 → Bool) : Bool :=
  !anyFin (fun i => !f i)

private def bytesEq (a b : ByteArray) : Bool :=
  a.data.toList == b.data.toList

private def exclKindEq : ExclKind → ExclKind → Bool
  | .anchoredCell d1, .anchoredCell d2 => bytesEq d1 d2
  | .rwTwistPage a, .rwTwistPage b => a == b
  | .soonSlot s1 g1, .soonSlot s2 g2 => s1 == s2 && g1 == g2
  | .inFlightLease b1 g1, .inFlightLease b2 g2 => b1 == b2 && g1 == g2
  | .reuseCredit w1, .reuseCredit w2 => w1 == w2
  | _, _ => false

def viewEq : UmemView → UmemView → Bool
  | .hole, .hole => true
  | .roSensory d1, .roSensory d2 => bytesEq d1 d2
  | .exclLeaf k1, .exclLeaf k2 => exclKindEq k1 k2
  | .capNode gb1 gl1 b1 s1, .capNode gb2 gl2 b2 s2 =>
    gb1 == gb2 && gl1 == gl2 && b1 == b2 &&
    allFin16 (fun i => viewEq (s1 i) (s2 i))
  | _, _ => false

def optViewEq : Option UmemView → Option UmemView → Bool
  | none, none => true
  | some a, some b => viewEq a b
  | _, _ => false

private def byteArrayOfNat (n : Nat) : ByteArray :=
  ByteArray.mk #[UInt8.ofNat (n % 256), UInt8.ofNat ((n / 256) % 256)]

private def genDigest : Gen ByteArray := fun r =>
  let (tag, r') := r.nextNat 8
  (byteArrayOfNat (0x100 + tag), r')

private def genExclKind : Gen ExclKind := fun r =>
  let (k, r1) := r.nextNat 5
  match k with
  | 0 =>
    let (d, r2) := genDigest r1
    (.anchoredCell d, r2)
  | 1 =>
    let (lw, r2) := r1.nextNat 16
    (.rwTwistPage lw, r2)
  | 2 =>
    let (s, r2) := r1.nextNat 32
    let (g, r3) := r2.nextNat 8
    (.soonSlot s g, r3)
  | 3 =>
    let (b, r2) := r1.nextNat 32
    let (g, r3) := r2.nextNat 8
    (.inFlightLease b g, r3)
  | _ =>
    let (w, r2) := r1.nextNat 16
    (.reuseCredit (w + 1), r2)

private def arrayToSlots (arr : Array UmemView) : Fin 16 → UmemView :=
  fun i => if h : i.val < arr.size then arr[i.val] else .hole

/-! ## 4. Constrained Inductive-Relation Generator 1: `genSplitViewPair` & `genSplitViewTriple` -/

private def genSplitViewLeaf (r : Rng) : (UmemView × UmemView × UmemView) × Rng :=
  let (choice, r1) := r.nextNat 6
  match choice with
  | 0 => ((.hole, .hole, .hole), r1)
  | 1 =>
    let (d, r2) := genDigest r1
    ((.roSensory d, .roSensory d, .roSensory d), r2)
  | 2 =>
    let (d, r2) := genDigest r1
    ((.roSensory d, .hole, .roSensory d), r2)
  | 3 =>
    let (d, r2) := genDigest r1
    ((.hole, .roSensory d, .roSensory d), r2)
  | 4 =>
    let (k, r2) := genExclKind r1
    ((.exclLeaf k, .hole, .exclLeaf k), r2)
  | _ =>
    let (k, r2) := genExclKind r1
    ((.hole, .exclLeaf k, .exclLeaf k), r2)

/-- Recursively generate `(v1, v2, vMerged)` triples satisfying `viewOp v1 v2 = some vMerged`
by construction (`100%` valid, `0%` discard exhaustion), covering `.hole`, `.roSensory` overlap,
`.exclLeaf` exclusivity, and nested 16-ary `.capNode` fixed guards! -/
def genSplitViewPair : Nat → Rng → (UmemView × UmemView × UmemView) × Rng
  | 0, r => genSplitViewLeaf r
  | depth + 1, r =>
    let (kind, r1) := r.nextNat 10
    if kind < 4 then
      genSplitViewLeaf r1
    else
      let (gb, r2) := r1.nextNat 16
      let (gl, r3) := r2.nextNat 4
      let (bank, r4) := r3.nextNat 8
      let (activeCount, r5) := r4.nextNat 4
      let (activeIdxs, r6) := genList (activeCount + 1) (fun rr => rr.nextNat 16) r5
      let (arr1, arr2, arrM, r8) :=
        (List.range 16).foldl
          (fun (acc : Array UmemView × Array UmemView × Array UmemView × Rng) slot =>
            let (a1, a2, am, rr) := acc
            if activeIdxs.contains slot then
              let ((v1, v2, vm), rr') := genSplitViewPair depth rr
              (a1.push v1, a2.push v2, am.push vm, rr')
            else
              (a1.push .hole, a2.push .hole, am.push .hole, rr))
          (#[], #[], #[], r6)
      let c1 := UmemView.capNode gb gl bank (arrayToSlots arr1)
      let c2 := UmemView.capNode gb gl bank (arrayToSlots arr2)
      let cM := UmemView.capNode gb gl bank (arrayToSlots arrM)
      if kind == 4 then
        ((cM, .hole, cM), r8)
      else if kind == 5 then
        ((.hole, cM, cM), r8)
      else
        ((c1, c2, cM), r8)

private def genSplitViewTripleLeaf (r : Rng) : (UmemView × UmemView × UmemView) × Rng :=
  let (choice, r1) := r.nextNat 8
  match choice with
  | 0 => ((.hole, .hole, .hole), r1)
  | 1 =>
    let (d, r2) := genDigest r1
    ((.roSensory d, .roSensory d, .roSensory d), r2)
  | 2 =>
    let (k, r2) := genExclKind r1
    ((.exclLeaf k, .hole, .hole), r2)
  | 3 =>
    let (k, r2) := genExclKind r1
    ((.hole, .exclLeaf k, .hole), r2)
  | 4 =>
    let (k, r2) := genExclKind r1
    ((.hole, .hole, .exclLeaf k), r2)
  | 5 =>
    let (d, r2) := genDigest r1
    ((.roSensory d, .hole, .roSensory d), r2)
  | 6 =>
    let (k1, r2) := genExclKind r1
    let (k2, r3) := genExclKind r2
    ((.exclLeaf k1, .exclLeaf k2, .hole), r3)
  | _ =>
    let (d1, r2) := genDigest r1
    let (d2, r3) := genDigest r2
    ((.roSensory d1, .roSensory d2, .roSensory d1), r3)

/-- Recursively generate 3-way compatible `(a, b, c)` triples for `viewOp_assoc` testing
(plus occasional incompatible pairs so both `some` and `none` branches are covered). -/
def genSplitViewTriple : Nat → Rng → (UmemView × UmemView × UmemView) × Rng
  | 0, r => genSplitViewTripleLeaf r
  | depth + 1, r =>
    let (kind, r1) := r.nextNat 8
    if kind < 4 then
      genSplitViewTripleLeaf r1
    else
      let (gb, r2) := r1.nextNat 8
      let (gl, r3) := r2.nextNat 4
      let (bank, r4) := r3.nextNat 4
      let (activeIdxs, r5) := genList 3 (fun rr => rr.nextNat 16) r4
      let (arr1, arr2, arr3, r6) :=
        (List.range 16).foldl
          (fun (acc : Array UmemView × Array UmemView × Array UmemView × Rng) slot =>
            let (a1, a2, a3, rr) := acc
            if activeIdxs.contains slot then
              let ((v1, v2, v3), rr') := genSplitViewTriple depth rr
              (a1.push v1, a2.push v2, a3.push v3, rr')
            else
              (a1.push .hole, a2.push .hole, a3.push .hole, rr))
          (#[], #[], #[], r5)
      ((.capNode gb gl bank (arrayToSlots arr1),
        .capNode gb gl bank (arrayToSlots arr2),
        .capNode gb gl bank (arrayToSlots arr3)), r6)

/-! ## 5. Constrained Inductive-Relation Generator 2: `genReadOnceMbp` -/

private def arrayToVec {w : Nat} (arr : Array Int) : Fin w → Int :=
  fun i => if h : i.val < arr.size then arr[i.val] else 0

private def arrayToMat {w : Nat} (arr : Array Int) : Fin w → Fin w → Int :=
  fun r c =>
    let idx := r.val * w + c.val
    if h : idx < arr.size then arr[idx] else 0

private def genIntArray (len : Nat) (lo hi : Int) : Gen (Array Int) := fun r =>
  let rec go (rem : Nat) (acc : Array Int) (rr : Rng) : Array Int × Rng :=
    match rem with
    | 0 => (acc, rr)
    | k + 1 =>
      let (v, rr') := rr.nextIntRange lo hi
      go k (acc.push v) rr'
  go len #[] r

private def genScheduleLayers {n w : Nat} : List (Fin n) → Rng → List (Layer Int n w) × Rng
  | [], r => ([], r)
  | [i], r =>
    let (dropLast, r1) := r.nextNat 5
    if dropLast == 0 then
      ([], r1)
    else
      let (m0, r2) := genIntArray (w * w) (-2) 2 r1
      let (m1, r3) := genIntArray (w * w) (-2) 2 r2
      let mat : Bool → Fin w → Fin w → Int := fun b =>
        if b then arrayToMat m1 else arrayToMat m0
      ([.unary i mat], r3)
  | i :: j :: rest, r =>
    let (usePair, r1) := r.nextBool
    if usePair then
      let (m00, r2) := genIntArray (w * w) (-2) 2 r1
      let (m01, r3) := genIntArray (w * w) (-2) 2 r2
      let (m10, r4) := genIntArray (w * w) (-2) 2 r3
      let (m11, r5) := genIntArray (w * w) (-2) 2 r4
      let mat : Bool → Bool → Fin w → Fin w → Int := fun a b =>
        match a, b with
        | false, false => arrayToMat m00
        | false, true  => arrayToMat m01
        | true,  false => arrayToMat m10
        | true,  true  => arrayToMat m11
      let (tl, r6) := genScheduleLayers rest r5
      (.pair i j mat :: tl, r6)
    else
      let (m0, r2) := genIntArray (w * w) (-2) 2 r1
      let (m1, r3) := genIntArray (w * w) (-2) 2 r2
      let mat : Bool → Fin w → Fin w → Int := fun b =>
        if b then arrayToMat m1 else arrayToMat m0
      let (tl, r4) := genScheduleLayers (j :: rest) r3
      (.unary i mat :: tl, r4)

/-- Generates a Fisher–Yates variable-permuted Read-Once `MBP Int (k + k) w` (`isReadOnce = true`
by construction, `0%` discard rate) paired with non-Boolean evaluation points `(r, s)`. -/
def genReadOnceMbp (k w : Nat) [NeZero (k + k)] :
    Gen (MBP Int (k + k) w × (Fin k → Int) × (Fin k → Int)) := fun rng =>
  let coords := finRange (k + k)
  let (perm, r1) := rng.shuffle coords
  let (layers, r2) := genScheduleLayers perm r1
  let (uArr, r3) := genIntArray w (-3) 3 r2
  let (vArr, r4) := genIntArray w (-3) 3 r3
  let (rArr, r5) := genIntArray k (-5) 5 r4
  let (sArr, r6) := genIntArray k (-5) 5 r5
  let mbp : MBP Int (k + k) w :=
    { u := arrayToVec uArr, layers := layers, v := arrayToVec vArr }
  (⟨mbp, arrayToVec rArr, arrayToVec sArr⟩, r6)

/-! ## 6. Constrained Inductive-Relation Generator 3: `genTwoStageWalkArena` -/

structure TwoStageCase where
  vsRoot      : Nat
  gRoot       : Nat
  memEntries  : List (Nat × UInt64)
  pteAddrs    : List Nat
  dataAddrs   : List Nat
  ops         : List RegionOp
  deriving DecidableEq, Repr

@[expose] def memOfEntries (entries : List (Nat × UInt64)) : PhysMem :=
  fun addr =>
    match entries.find? (fun p => p.1 == addr) with
    | some (_, v) => v
    | none => 0

private def mkPtrPte (ppn : Nat) : UInt64 :=
  DecodedPte.encode { valid := true, permR := false, permW := false, permX := false, ppn := ppn }

private def mkLeafPte (ppn : Nat) (r w x : Bool) : UInt64 :=
  DecodedPte.encode { valid := true, permR := r, permW := w, permX := x, ppn := ppn }

/-- Generates valid `Sv39 × Sv39x4` two-stage guest page-table arenas + instruction regions.
- When `disjointStores = true`, guarantees `NoFenceIn ops` and `StoresDisjointFromPtes` (`100%` valid!).
- When `disjointStores = false`, maps a guest VPN to the active VS L0 page table and permits
  PTE-overwriting stores to exercise counterexample discovery & shrinking! -/
def genTwoStageWalkArena (disjointStores : Bool) : Gen TwoStageCase := fun rng =>
  -- Choose distinct base page numbers in L0 range [0x10..0x7f]
  let (baseOff, r1) := rng.nextNat 16
  let gRootPpn  := 0x10 + baseOff
  let gL1Ppn    := 0x20 + baseOff
  let gL0Ppn    := 0x30 + baseOff
  let vsRootPpn := 0x40 + baseOff
  let vsL1Ppn   := 0x50 + baseOff
  let vsL0Ppn   := 0x60 + baseOff
  let data0Ppn  := 0x70 + baseOff
  let data1Ppn  := 0x80 + baseOff
  let data2Ppn  := 0x90 + baseOff
  let gRoot     := gRootPpn * 4096
  let gL1       := gL1Ppn * 4096
  let gL0       := gL0Ppn * 4096
  let vsRoot    := vsRootPpn * 4096
  let vsL1      := vsL1Ppn * 4096
  let vsL0      := vsL0Ppn * 4096
  let data0Base := data0Ppn * 4096
  let data1Base := data1Ppn * 4096
  let data2Base := data2Ppn * 4096
  -- Random VPNs in 0..7 (distinct!)
  let (vpn0, r2) := r1.nextNat 4
  let vpn1 := vpn0 + 4
  let vpn2 := vpn0 + 8
  let vpnPte := vpn0 + 12
  -- Random initial data words (ensuring data0 != data1 for crisp falsification!)
  let (w0, r3) := r2.nextU64
  let (w1Raw, r4) := r3.nextU64
  let w1 := if w1Raw == w0 then w0 + 0x1111 else w1Raw
  let (w2, r5) := r4.nextU64
  let (ro2, r6) := r5.nextBool
  let pteEntries : List (Nat × UInt64) :=
    [ (gRoot, mkPtrPte gL1Ppn)
    , (gL1,   mkPtrPte gL0Ppn)
    , (gL0 + vsRootPpn * 8, mkLeafPte vsRootPpn true true false)
    , (gL0 + vsL1Ppn   * 8, mkLeafPte vsL1Ppn   true true false)
    , (gL0 + vsL0Ppn   * 8, mkLeafPte vsL0Ppn   true true false)
    , (gL0 + data0Ppn  * 8, mkLeafPte data0Ppn  true true false)
    , (gL0 + data1Ppn  * 8, mkLeafPte data1Ppn  true true false)
    , (gL0 + data2Ppn  * 8, mkLeafPte data2Ppn  true true false)
    , (vsRoot, mkPtrPte vsL1Ppn)
    , (vsL1,   mkPtrPte vsL0Ppn)
    , (vsL0 + vpn0 * 8, mkLeafPte data0Ppn true true false)
    , (vsL0 + vpn1 * 8, mkLeafPte data1Ppn true true false)
    , (vsL0 + vpn2 * 8, mkLeafPte data2Ppn true (!ro2) false)
    ] ++ (if disjointStores then [] else [(vsL0 + vpnPte * 8, mkLeafPte vsL0Ppn true true false)])
  let dataEntries : List (Nat × UInt64) :=
    [ (data0Base + 0,  w0)
    , (data0Base + 8,  Rng.xorU64 w0 0x55aa)
    , (data1Base + 0,  w1)
    , (data1Base + 8,  Rng.xorU64 w1 0x55aa)
    , (data2Base + 0,  w2)
    , (data2Base + 8,  Rng.xorU64 w2 0x55aa)
    ]
  let pteAddrs := pteEntries.map Prod.fst
  let dataAddrs := dataEntries.map Prod.fst
  let (opCount, r7) := r6.nextNat 5
  let genOp : Gen RegionOp := fun rr =>
    let (kind, rr1) := rr.nextNat (if disjointStores then 5 else 7)
    let (offIdx, rr2) := rr1.nextNat 2
    let off := offIdx * 8
    match kind with
    | 0 => (.load (vpn0 * 4096 + off), rr2)
    | 1 => (.load (vpn1 * 4096 + off), rr2)
    | 2 =>
      let (val, rr3) := rr2.nextU64
      (.store (vpn0 * 4096 + off) val, rr3)
    | 3 =>
      let (val, rr3) := rr2.nextU64
      (.store (vpn1 * 4096 + off) val, rr3)
    | 4 =>
      let (tag, rr3) := rr2.nextNat 16
      (.aluStep tag, rr3)
    | 5 =>
      -- Unrestricted PTE-overwriting store: remap vpn0 -> data1Ppn!
      let remapPte := mkLeafPte data1Ppn true true false
      (.store (vpnPte * 4096 + vpn0 * 8) remapPte, rr2)
    | _ => (.load (vpn2 * 4096 + off), rr2)
  let (opsRaw, r8) := genList (opCount + 2) genOp r7
  let ops :=
    if disjointStores then opsRaw
    else
      -- Guarantee at least occasional PTE overwrite followed by load on vpn0 in falsification mode
      let (inject, _) := r8.nextNat 3
      if inject == 0 then
        let remapPte := mkLeafPte data1Ppn true true false
        opsRaw ++ [.store (vpnPte * 4096 + vpn0 * 8) remapPte, .load (vpn0 * 4096)]
      else
        opsRaw
  ({ vsRoot := vsRoot
     gRoot := gRoot
     memEntries := pteEntries ++ dataEntries
     pteAddrs := pteAddrs
     dataAddrs := dataAddrs
     ops := ops }, r8)

/-- Compare `execHoistedTlb` and `execFullTwoStageWalk` on loaded words AND all data physical addresses. -/
def twoStageOutcomesMatch (tc : TwoStageCase) : Bool :=
  let mem0 := memOfEntries tc.memEntries
  let lut := buildHoistedTlbLut sv39Spec sv39x4Spec tc.vsRoot tc.gRoot mem0 tc.ops
  let hOut := execHoistedTlb sv39Spec lut mem0 [] tc.ops
  let fOut := execFullTwoStageWalk sv39Spec sv39x4Spec tc.vsRoot tc.gRoot mem0 [] tc.ops
  match hOut, fOut with
  | none, none => true
  | some (hMem, hLoads), some (fMem, fLoads) =>
    hLoads == fLoads &&
    tc.dataAddrs.all (fun a => hMem a == fMem a)
  | _, _ => false

/-- Structural shrink candidates for `TwoStageCase`: delete individual operations from `ops`. -/
private def dropAt {α : Type} : Nat → List α → List α
  | _, [] => []
  | 0, _ :: xs => xs
  | i + 1, x :: xs => x :: dropAt i xs

def shrinkTwoStageCase (tc : TwoStageCase) : List TwoStageCase :=
  (List.range tc.ops.length).map fun idx => { tc with ops := dropAt idx tc.ops }

/-! ## 7. Constrained Inductive-Relation Generator 4: `genAffProg` & `genSealCTriple` -/

private def genAffLeaf (n : Nat) (hn : 0 < n) (r : Rng) : AffProg Int n × Rng :=
  let (isAtom, r1) := r.nextBool
  if isAtom then
    let (idx, r2) := r1.nextNat n
    (.atom ⟨idx % n, Nat.mod_lt idx hn⟩, r2)
  else
    let (c, r2) := r1.nextIntRange (-9) 9
    (.lit c, r2)

/-- Generate a well-typed Mode-`M_s` `AffProg Int n` of bounded AST depth (`100%` valid by construction!). -/
def genAffProg (n : Nat) (hn : 0 < n) : Nat → Rng → AffProg Int n × Rng
  | 0, r => genAffLeaf n hn r
  | depth + 1, r =>
    let (kind, r1) := r.nextNat 6
    match kind with
    | 0 => genAffLeaf n hn r1
    | 1 =>
      let (a, r2) := genAffProg n hn depth r1
      let (b, r3) := genAffProg n hn depth r2
      (.add a b, r3)
    | 2 =>
      let (a, r2) := genAffProg n hn depth r1
      let (b, r3) := genAffProg n hn depth r2
      (.sub a b, r3)
    | 3 =>
      let (k, r2) := r1.nextIntRange (-7) 7
      let (a, r3) := genAffProg n hn depth r2
      (.scale k a, r3)
    | 4 =>
      let (tag, r2) := r1.nextU64
      let (a, r3) := genAffProg n hn depth r2
      let (b, r4) := genAffProg n hn depth r3
      (.mulCommit tag a b, r4)
    | _ =>
      let (a, r2) := genAffProg n hn depth r1
      let (b, r3) := genAffProg n hn depth r2
      (.add a b, r3)

structure SealCCase where
  a  : Int
  b  : Int
  c  : Int
  ra : Int
  rb : Int
  rc : Int
  deriving DecidableEq, Repr

def genSealCTriple : Gen SealCCase := fun r =>
  let (a, r1) := r.nextIntRange (-50) 50
  let (b, r2) := r1.nextIntRange (-50) 50
  let (valid, r3) := r2.nextBool
  let (delta, r4) := r3.nextIntRange 1 15
  let c := if valid then a * b else a * b + delta
  let (ra, r5) := r4.nextIntRange (-100) 100
  let (rb, r6) := r5.nextIntRange (-100) 100
  let (rc, r7) := r6.nextIntRange (-100) 100
  ({ a := a, b := b, c := c, ra := ra, rb := rb, rc := rc }, r7)

private def genFIPGrade : Gen FIPGrade := fun r =>
  let (k, r1) := r.nextNat 6
  let g :=
    match k with
    | 0 => FIPGrade.zero
    | 1 => FIPGrade.uniq
    | 2 => FIPGrade.lin
    | 3 => FIPGrade.linExact
    | 4 => FIPGrade.omega
    | _ => FIPGrade.bot
  (g, r1)

private def fipGradeStr : FIPGrade → String
  | .zero     => ".zero"
  | .uniq     => ".uniq"
  | .lin      => ".lin"
  | .linExact => ".linExact"
  | .omega    => ".omega"
  | .bot      => ".bot"

/-- Acyclic shrink candidates on `FIPGrade` (rank: `zero < uniq < omega < lin < linExact < bot`)
so every associativity counterexample shrinks canonically to `(.omega, .uniq, .omega)`. -/
private def shrinkFIPGrade : FIPGrade → List FIPGrade
  | .zero     => []
  | .uniq     => [.zero]
  | .omega    => [.zero, .uniq]
  | .lin      => [.zero, .uniq, .omega]
  | .linExact => [.zero, .uniq, .omega, .lin]
  | .bot      => [.zero, .uniq, .omega, .lin, .linExact]

private def shrinkIntTowardZero (x : Int) : List Int :=
  if x == 0 then []
  else if x > 0 then
    let half := x / 2
    if half == x - 1 then [0, x - 1] else [0, half, x - 1]
  else
    let pos := -x
    let half := pos / 2
    if half == pos - 1 then [0, pos, x + 1] else [0, pos, -half, x + 1]

/-! ## 8. Property Suite Runner & 3 Planted-Conjecture Kill + Shrink Checks -/

structure PropertyResult where
  name          : String
  targetDecl    : String
  samples       : Nat
  passed        : Nat
  discards      : Nat
  ok            : Bool
  durationUs    : Nat
  counterexample : Option String
  deriving Repr

structure PlantedResult where
  id                : String
  conjecture        : String
  refuted           : Bool
  samplesToRefute   : Nat
  shrinkSteps       : Nat
  durationUs        : Nat
  minimalCounterex  : String
  deriving Repr

private def runLoop (n : Nat) (r0 : Rng) (step : Rng → Bool × Bool × Option String × Rng) :
    Nat × Nat × Bool × Option String × Rng :=
  let rec go (rem passed discards : Nat) (r : Rng) : Nat × Nat × Bool × Option String × Rng :=
    match rem with
    | 0 => (passed, discards, true, none, r)
    | k + 1 =>
      let (isDiscard, ok, cex, r') := step r
      if isDiscard then
        go k passed (discards + 1) r'
      else if ok then
        go k (passed + 1) discards r'
      else
        (passed, discards, false, cex, r')
  go n 0 0 r0

/-- Positive Property 1: `SplitView` PCM laws + `pcmCore` idempotency (0% discard constrained generator). -/
private def propSplitViewPcm (samples : Nat) (rng : Rng) : IO (PropertyResult × Rng) := do
  let t0 ← IO.monoNanosNow
  let (passed, discards, ok, cex, rng') := runLoop samples rng fun r =>
    let ((v1, v2, vM), r1) := genSplitViewPair 2 r
    let ((a, b, c), r2) := genSplitViewTriple 2 r1
    let mergeOk := optViewEq (viewOp v1 v2) (some vM)
    let commOk  := optViewEq (viewOp v1 v2) (viewOp v2 v1)
    let assocL  := (viewOp a b).bind (fun ab => viewOp ab c)
    let assocR  := (viewOp b c).bind (fun bc => viewOp a bc)
    let assocOk := optViewEq assocL assocR
    let coreIdem := viewEq (pcmCore (pcmCore vM)) (pcmCore vM)
    let selfCore := optViewEq (viewOp vM (pcmCore vM)) (some vM)
    let allOk := mergeOk && commOk && assocOk && coreIdem && selfCore
    (false, allOk, if allOk then none else some "SplitView PCM law violated", r2)
  let t1 ← IO.monoNanosNow
  pure ({ name := "splitview_pcm_laws"
          targetDecl := "Aurora.Core.Umem.viewOp"
          samples := samples, passed := passed, discards := discards, ok := ok
          durationUs := (t1 - t0) / 1000, counterexample := cex }, rng')

/-- Positive Property 2: Read-Once Scheduled MBP `evalMleFast2 == mle2` over random variable schedules. -/
private def propMbpReadOnceMle (samples : Nat) (rng : Rng) : IO (PropertyResult × Rng) := do
  let t0 ← IO.monoNanosNow
  let (passed, discards, ok, cex, rng') := runLoop samples rng fun r =>
    let (wChoice, r1) := r.nextNat 3
    let (okSample, r2) :=
      match wChoice with
      | 0 =>
        let ((M, rv, sv), rr) := genReadOnceMbp 2 1 r1
        let ro := vecNodupB (layersVars M.layers)
        let fast := evalMleFast2 intRingModel M rv sv
        let exact := mle2 intRingModel (evalBool2 intRingModel M) rv sv
        (ro && fast == exact, rr)
      | 1 =>
        let ((M, rv, sv), rr) := genReadOnceMbp 2 2 r1
        let ro := vecNodupB (layersVars M.layers)
        let fast := evalMleFast2 intRingModel M rv sv
        let exact := mle2 intRingModel (evalBool2 intRingModel M) rv sv
        (ro && fast == exact, rr)
      | _ =>
        let ((M, rv, sv), rr) := genReadOnceMbp 2 3 r1
        let ro := vecNodupB (layersVars M.layers)
        let fast := evalMleFast2 intRingModel M rv sv
        let exact := mle2 intRingModel (evalBool2 intRingModel M) rv sv
        (ro && fast == exact, rr)
    (false, okSample, if okSample then none else some "evalMleFast2 != mle2", r2)
  let t1 ← IO.monoNanosNow
  pure ({ name := "mbp_readonce_mle_equiv"
          targetDecl := "Aurora.Proof.MBP.evalMleFast2"
          samples := samples, passed := passed, discards := discards, ok := ok
          durationUs := (t1 - t0) / 1000, counterexample := cex }, rng')

/-- Positive Property 3: `Aul4` hoisted two-stage `Sv39 × Sv39x4` TLB equals full 15-read walk on disjoint stores. -/
private def propHoistedTwoStageTlb (samples : Nat) (rng : Rng) : IO (PropertyResult × Rng) := do
  let t0 ← IO.monoNanosNow
  let (passed, discards, ok, cex, rng') := runLoop samples rng fun r =>
    let (tc, r1) := genTwoStageWalkArena true r
    let noFence := tc.ops.all (fun op => !op.isFence)
    let matched := twoStageOutcomesMatch tc
    let allOk := noFence && matched
    (false, allOk, if allOk then none else some s!"Hoisted TLB mismatch on ops={repr tc.ops}", r1)
  let t1 ← IO.monoNanosNow
  pure ({ name := "aul4_hoisted_twostage_tlb_equiv"
          targetDecl := "Aul4.hoisted_twostage_tlb_sound"
          samples := samples, passed := passed, discards := discards, ok := ok
          durationUs := (t1 - t0) / 1000, counterexample := cex }, rng')

/-- Positive Property 4: `SealC` blinded product iff + `AffProg` Mode-`M_s` staging soundness. -/
private def propSealCAndStaging (samples : Nat) (rng : Rng) : IO (PropertyResult × Rng) := do
  let t0 ← IO.monoNanosNow
  let (passed, discards, ok, cex, rng') := runLoop samples rng fun r =>
    let (sc, r1) := genSealCTriple r
    let aHat := sc.a + sc.ra
    let bHat := sc.b + sc.rb
    let cHat := sc.c + sc.rc
    let rCross := sealCCrossMask intRingModel sc.a sc.b sc.ra sc.rb sc.rc
    let blindedEq := (aHat * bHat - cHat) == rCross
    let plainEq := (sc.a * sc.b) == sc.c
    let sealOk := blindedEq == plainEq
    let (prog, r2) := genAffProg 4 (by decide) 3 r1
    let (envArr, r3) := genIntArray 4 (-8) 8 r2
    let env : Nat → Int := fun i => if h : i < envArr.size then envArr[i] else 0
    let slab := stageAffProg intRingModel prog
    let stageOk := evalStagedSlab intRingModel env slab == evalAffProg intRingModel env prog
      && slab.spills.length == mulCount prog
    let allOk := sealOk && stageOk
    (false, allOk, if allOk then none else some "SealC or AffProg staging mismatch", r3)
  let t1 ← IO.monoNanosNow
  pure ({ name := "sealc_blinded_product_iff"
          targetDecl := "Aurora.Proof.FoldCore.sealC_blinded_product_iff"
          samples := samples, passed := passed, discards := discards, ok := ok
          durationUs := (t1 - t0) / 1000, counterexample := cex }, rng')

/-- Positive Property 5: `Gruen g1` unique reconstruction & exact sum `g(0) + g(1) = s`. -/
private def propGruenG1Unique (samples : Nat) (rng : Rng) : IO (PropertyResult × Rng) := do
  let t0 ← IO.monoNanosNow
  let (passed, discards, ok, cex, rng') := runLoop samples rng fun r =>
    let (g0, r1) := r.nextIntRange (-200) 200
    let (g1, r2) := r1.nextIntRange (-200) 200
    let (g2, r3) := r2.nextIntRange (-200) 200
    let (g3, r4) := r3.nextIntRange (-200) 200
    let s := evalCubic intRingModel g0 g1 g2 g3 0 + evalCubic intRingModel g0 g1 g2 g3 1
    let g1Rec := reconstructG1 intRingModel s g0 g2 g3
    let sumRec := evalCubic intRingModel g0 g1Rec g2 g3 0 + evalCubic intRingModel g0 g1Rec g2 g3 1
    let allOk := g1Rec == g1 && sumRec == s
    (false, allOk, if allOk then none else some s!"Gruen g1 mismatch: expected {g1}, got {g1Rec}", r4)
  let t1 ← IO.monoNanosNow
  pure ({ name := "gruen_g1_unique_reconstruction"
          targetDecl := "Aurora.Proof.FoldCore.gruen_reconstructG1_unique"
          samples := samples, passed := passed, discards := discards, ok := ok
          durationUs := (t1 - t0) / 1000, counterexample := cex }, rng')

/-- Positive Property 6: `SkewRig` `closure_lock`, `exact_closure_lock`, `mul_skew_assoc`, & `add_comm`. -/
private def propSkewRigClosureLock (samples : Nat) (rng : Rng) : IO (PropertyResult × Rng) := do
  let t0 ← IO.monoNanosNow
  let (passed, discards, ok, cex, rng') := runLoop samples rng fun r =>
    let (q, r1) := genFIPGrade r
    let (a, r2) := genFIPGrade r1
    let (b, r3) := genFIPGrade r2
    let lockUniq := (q.mul .uniq == .bot) == (q == .omega || q == .bot)
    let lockLinE := (q.mul .linExact == .bot) == (q == .omega || q == .bot)
    let lhs := (q.mul a).mul b
    let rhs := q.mul (a.mul b)
    let skewAssoc := (lhs == .bot) || FIPGrade.subB rhs lhs
    let addComm := q.add a == a.add q
    let addAssoc := (q.add a).add b == q.add (a.add b)
    let allOk := lockUniq && lockLinE && skewAssoc && addComm && addAssoc
    (false, allOk, if allOk then none else some s!"SkewRig law failed at ({fipGradeStr q}, {fipGradeStr a}, {fipGradeStr b})", r3)
  let t1 ← IO.monoNanosNow
  pure ({ name := "skewrig_closure_lock"
          targetDecl := "Aurora.Core.FIPGrade.closure_lock"
          samples := samples, passed := passed, discards := discards, ok := ok
          durationUs := (t1 - t0) / 1000, counterexample := cex }, rng')

/-- Planted False Conjecture F1: `execHoistedTlb == execFullTwoStageWalk` without `StoresDisjointFromPtes`. -/
private def runPlantedF1 (rng : Rng) : IO (PlantedResult × Rng) := do
  let t0 ← IO.monoNanosNow
  let rec findFail (rem idx : Nat) (r : Rng) : Option (TwoStageCase × Nat) × Rng :=
    match rem with
    | 0 => (none, r)
    | k + 1 =>
      let (tc, r1) := genTwoStageWalkArena false r
      if !twoStageOutcomesMatch tc then
        (some (tc, idx + 1), r1)
      else
        findFail k (idx + 1) r1
  let (found, rng') := findFail 500 0 rng
  let res ←
    match found with
    | none =>
      let t1 ← IO.monoNanosNow
      pure { id := "F1_unguarded_hoisted_tlb"
             conjecture := "execHoistedTlb == execFullTwoStageWalk without StoresDisjointFromPtes"
             refuted := false, samplesToRefute := 500, shrinkSteps := 0
             durationUs := (t1 - t0) / 1000, minimalCounterex := "none" }
    | some (cex0, tries) =>
      let (minCex, steps) := shrinkLoop (fun tc => !twoStageOutcomesMatch tc) shrinkTwoStageCase 64 cex0 0
      let t1 ← IO.monoNanosNow
      let opsDesc := ", ".intercalate (minCex.ops.map fun op =>
        match op with
        | .store va val => s!"store(vaddr=0x{String.ofList (Nat.toDigits 16 va)}, val=0x{String.ofList (Nat.toDigits 16 val.toNat)})"
        | .load va => s!"load(vaddr=0x{String.ofList (Nat.toDigits 16 va)})"
        | .aluStep t => s!"aluStep({t})"
        | .sfenceVma => "sfenceVma"
        | .hfenceVvma => "hfenceVvma"
        | .hfenceGvma => "hfenceGvma")
      pure { id := "F1_unguarded_hoisted_tlb"
             conjecture := "execHoistedTlb == execFullTwoStageWalk without StoresDisjointFromPtes"
             refuted := true, samplesToRefute := tries, shrinkSteps := steps
             durationUs := (t1 - t0) / 1000
             minimalCounterex := s!"ops[{minCex.ops.length}]=[{opsDesc}]" }
  pure (res, rng')

/-- Planted False Conjecture F2: `SkewRig` multiplication associativity `(a * b) * c == a * (b * c)`. -/
private def runPlantedF2 (rng : Rng) : IO (PlantedResult × Rng) := do
  let t0 ← IO.monoNanosNow
  let isFailing (t : FIPGrade × FIPGrade × FIPGrade) : Bool :=
    (t.1.mul t.2.1).mul t.2.2 != t.1.mul (t.2.1.mul t.2.2)
  let cands (t : FIPGrade × FIPGrade × FIPGrade) : List (FIPGrade × FIPGrade × FIPGrade) :=
    (shrinkFIPGrade t.1).map (fun a' => (a', t.2.1, t.2.2)) ++
    (shrinkFIPGrade t.2.1).map (fun b' => (t.1, b', t.2.2)) ++
    (shrinkFIPGrade t.2.2).map (fun c' => (t.1, t.2.1, c'))
  let rec findFail (rem idx : Nat) (r : Rng) : Option ((FIPGrade × FIPGrade × FIPGrade) × Nat) × Rng :=
    match rem with
    | 0 => (none, r)
    | k + 1 =>
      let (a, r1) := genFIPGrade r
      let (b, r2) := genFIPGrade r1
      let (c, r3) := genFIPGrade r2
      if isFailing (a, b, c) then
        (some ((a, b, c), idx + 1), r3)
      else
        findFail k (idx + 1) r3
  let (found, rng') := findFail 500 0 rng
  let res ←
    match found with
    | none =>
      let t1 ← IO.monoNanosNow
      pure { id := "F2_skewrig_mul_assoc"
             conjecture := "(a * b) * c == a * (b * c) for all a b c : FIPGrade"
             refuted := false, samplesToRefute := 500, shrinkSteps := 0
             durationUs := (t1 - t0) / 1000, minimalCounterex := "none" }
    | some (cex0, tries) =>
      let (minCex, steps) := shrinkLoop isFailing cands 32 cex0 0
      let t1 ← IO.monoNanosNow
      pure { id := "F2_skewrig_mul_assoc"
             conjecture := "(a * b) * c == a * (b * c) for all a b c : FIPGrade"
             refuted := true, samplesToRefute := tries, shrinkSteps := steps
             durationUs := (t1 - t0) / 1000
             minimalCounterex := s!"({fipGradeStr minCex.1}, {fipGradeStr minCex.2.1}, {fipGradeStr minCex.2.2})" }
  pure (res, rng')

/-- Planted False Conjecture F3: `SealC` pad reuse across 2 products hides witness difference. -/
structure PadReuseCase where
  a1 : Int
  b1 : Int
  a2 : Int
  b2 : Int
  ra : Int
  rb : Int
  rc : Int
  deriving DecidableEq, Repr

private def runPlantedF3 (rng : Rng) : IO (PlantedResult × Rng) := do
  let t0 ← IO.monoNanosNow
  -- Under reused pad (ra, rb, rc), blinded openings leak exact difference (a1 - a2) whenever a1 != a2.
  let leaksWitnessDiff (p : PadReuseCase) : Bool :=
    let aHat1 := p.a1 + p.ra
    let aHat2 := p.a2 + p.ra
    let c1 := p.a1 * p.b1
    let c2 := p.a2 * p.b2
    let rCross1 := sealCCrossMask intRingModel p.a1 p.b1 p.ra p.rb p.rc
    let rCross2 := sealCCrossMask intRingModel p.a2 p.b2 p.ra p.rb p.rc
    let ok1 := (aHat1 * (p.b1 + p.rb) - (c1 + p.rc)) == rCross1
    let ok2 := (aHat2 * (p.b2 + p.rb) - (c2 + p.rc)) == rCross2
    ok1 && ok2 && (p.a1 != p.a2) && ((aHat1 - aHat2) == (p.a1 - p.a2))
  let cands (p : PadReuseCase) : List PadReuseCase :=
    (shrinkIntTowardZero p.ra).map (fun v => { p with ra := v }) ++
    (shrinkIntTowardZero p.rb).map (fun v => { p with rb := v }) ++
    (shrinkIntTowardZero p.rc).map (fun v => { p with rc := v }) ++
    (shrinkIntTowardZero p.b1).map (fun v => { p with b1 := v }) ++
    (shrinkIntTowardZero p.b2).map (fun v => { p with b2 := v }) ++
    (shrinkIntTowardZero p.a1).map (fun v => { p with a1 := v }) ++
    (shrinkIntTowardZero p.a2).map (fun v => { p with a2 := v })
  let rec findFail (rem idx : Nat) (r : Rng) : Option (PadReuseCase × Nat) × Rng :=
    match rem with
    | 0 => (none, r)
    | k + 1 =>
      let (a1, r1) := r.nextIntRange (-40) 40
      let (b1, r2) := r1.nextIntRange (-40) 40
      let (a2, r3) := r2.nextIntRange (-40) 40
      let (b2, r4) := r3.nextIntRange (-40) 40
      let (ra, r5) := r4.nextIntRange (-50) 50
      let (rb, r6) := r5.nextIntRange (-50) 50
      let (rc, r7) := r6.nextIntRange (-50) 50
      let cand : PadReuseCase := { a1 := a1, b1 := b1, a2 := a2, b2 := b2, ra := ra, rb := rb, rc := rc }
      if leaksWitnessDiff cand then
        (some (cand, idx + 1), r7)
      else
        findFail k (idx + 1) r7
  let (found, rng') := findFail 500 0 rng
  let res ←
    match found with
    | none =>
      let t1 ← IO.monoNanosNow
      pure { id := "F3_sealc_pad_reuse_leak"
             conjecture := "Reusing SealC blinding pad (ra, rb, rc) across 2 products hides a1 - a2"
             refuted := false, samplesToRefute := 500, shrinkSteps := 0
             durationUs := (t1 - t0) / 1000, minimalCounterex := "none" }
    | some (cex0, tries) =>
      let (minCex, steps) := shrinkLoop leaksWitnessDiff cands 128 cex0 0
      let t1 ← IO.monoNanosNow
      let leakedDiff := (minCex.a1 + minCex.ra) - (minCex.a2 + minCex.ra)
      pure { id := "F3_sealc_pad_reuse_leak"
             conjecture := "Reusing SealC blinding pad (ra, rb, rc) across 2 products hides a1 - a2"
             refuted := true, samplesToRefute := tries, shrinkSteps := steps
             durationUs := (t1 - t0) / 1000
             minimalCounterex := s!"(a1={minCex.a1}, b1={minCex.b1}, a2={minCex.a2}, b2={minCex.b2}, ra={minCex.ra}, leaked_diff={leakedDiff})" }
  pure (res, rng')

/-! ## 9. Differential Driver (`--diffo-driver`) Codecs Over Real `Aurora.*` & `Aul4.*` Targets -/

private def decodeBytes (v : JsonVal) : Option ByteArray := do
  let xs ← v.asArr?
  let bs ← xs.mapM (fun x => do let n ← x.asNat?; pure (UInt8.ofNat (n % 256)))
  pure (ByteArray.mk bs.toArray)

private def encodeBytes (b : ByteArray) : JsonVal :=
  .jArr (b.toList.map (fun u => .jInt (Int.ofNat u.toNat)))

private def decodeExclKind (v : JsonVal) : Option ExclKind := do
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
  | "reuseCredit" =>
    let w ← (← v.getField? "wordArity").asNat?
    pure (.reuseCredit w)
  | _ => none

private def encodeExclKind : ExclKind → JsonVal
  | .anchoredCell d => .jObj [("kind", .jStr "anchoredCell"), ("digest", encodeBytes d)]
  | .rwTwistPage lw => .jObj [("kind", .jStr "rwTwistPage"), ("logWords", .jInt (Int.ofNat lw))]
  | .soonSlot s g => .jObj [("kind", .jStr "soonSlot"), ("slotIdx", .jInt (Int.ofNat s)), ("gen", .jInt (Int.ofNat g))]
  | .inFlightLease b g => .jObj [("kind", .jStr "inFlightLease"), ("bufIdx", .jInt (Int.ofNat b)), ("gen", .jInt (Int.ofNat g))]
  | .reuseCredit w => .jObj [("kind", .jStr "reuseCredit"), ("wordArity", .jInt (Int.ofNat w))]

private def decodeUmemViewFuel : Nat → JsonVal → Option UmemView
  | 0, _ => none
  | fuel + 1, v => do
    let tag ← (← v.getField? "tag").asStr?
    match tag with
    | "hole" => pure .hole
    | "roSensory" =>
      let d ← decodeBytes (← v.getField? "digest")
      pure (.roSensory d)
    | "exclLeaf" =>
      let k ← decodeExclKind (← v.getField? "excl")
      pure (.exclLeaf k)
    | "capNode" =>
      let gb ← (← v.getField? "guardBits").asNat?
      let gl ← (← v.getField? "guardLen").asNat?
      let bank ← (← v.getField? "bank").asNat?
      let slotVals ← (← v.getField? "slots").asArr?
      if slotVals.length != 16 then none
      else
        let decoded ← slotVals.mapM (decodeUmemViewFuel fuel)
        pure (.capNode gb gl bank (arrayToSlots decoded.toArray))
    | _ => none

private def encodeUmemViewFuel : Nat → UmemView → JsonVal
  | 0, _ => .jObj [("tag", .jStr "hole")]
  | _ + 1, .hole => .jObj [("tag", .jStr "hole")]
  | _ + 1, .roSensory d => .jObj [("tag", .jStr "roSensory"), ("digest", encodeBytes d)]
  | _ + 1, .exclLeaf k => .jObj [("tag", .jStr "exclLeaf"), ("excl", encodeExclKind k)]
  | fuel + 1, .capNode gb gl bank slots =>
    let xs := (finRange 16).map (fun i => encodeUmemViewFuel fuel (slots i))
    .jObj [("tag", .jStr "capNode"),
           ("guardBits", .jInt (Int.ofNat gb)),
           ("guardLen", .jInt (Int.ofNat gl)),
           ("bank", .jInt (Int.ofNat bank)),
           ("slots", .jArr xs)]

private def decodeCostExprFuel : Nat → JsonVal → Option CostExpr
  | 0, _ => none
  | fuel + 1, v => do
    let op ← (← v.getField? "op").asStr?
    match op with
    | "const" =>
      let n ← (← v.getField? "v").asNat?
      pure (.const n)
    | "param" =>
      let name ← (← v.getField? "name").asStr?
      pure (.param name)
    | "add" =>
      let a ← decodeCostExprFuel fuel (← v.getField? "a")
      let b ← decodeCostExprFuel fuel (← v.getField? "b")
      pure (.add a b)
    | "mul" =>
      let a ← decodeCostExprFuel fuel (← v.getField? "a")
      let b ← decodeCostExprFuel fuel (← v.getField? "b")
      pure (.mul a b)
    | "sub" =>
      let a ← decodeCostExprFuel fuel (← v.getField? "a")
      let b ← decodeCostExprFuel fuel (← v.getField? "b")
      pure (.sub a b)
    | "divCeil" =>
      let a ← decodeCostExprFuel fuel (← v.getField? "a")
      let b ← decodeCostExprFuel fuel (← v.getField? "b")
      pure (.divCeil a b)
    | "pow2" =>
      let e ← decodeCostExprFuel fuel (← v.getField? "e")
      pure (.pow2 e)
    | "log2Ceil" =>
      let a ← decodeCostExprFuel fuel (← v.getField? "a")
      pure (.log2Ceil a)
    | "max" =>
      let a ← decodeCostExprFuel fuel (← v.getField? "a")
      let b ← decodeCostExprFuel fuel (← v.getField? "b")
      pure (.max a b)
    | "ifLt" =>
      let lhs ← decodeCostExprFuel fuel (← v.getField? "lhs")
      let rhs ← decodeCostExprFuel fuel (← v.getField? "rhs")
      let t ← decodeCostExprFuel fuel (← v.getField? "then")
      let e ← decodeCostExprFuel fuel (← v.getField? "else")
      pure (.ifLt lhs rhs t e)
    | _ => none

private def decodeNib (v : JsonVal) : Option (Fin 16) := do
  let n ← v.asNat?
  if h : n < 16 then some ⟨n, h⟩ else none

private def decodeCapTarget (v : JsonVal) : Option CapTarget := do
  let tag ← (← v.getField? "tag").asStr?
  match tag with
  | "empty" => pure .empty
  | "dataLeaf" =>
    match v.getField? "roDigest" with
    | some .jNull | none => pure (.dataLeaf (.rwTwistPage ⟨0, 0, 0, 0, 0, 0⟩))
    | some dv =>
      let u ← dv.asUInt64?
      pure (.dataLeaf (.roShoutPage ⟨u, 0, 0, 0, 0, 0⟩))
  | "subNode" =>
    let nid ← (← v.getField? "nodeId").asNat?
    pure (.subNode nid)
  | "mountStub" =>
    let cb ← (← v.getField? "childBankId").asNat?
    let sr ← (← v.getField? "subRootNodeId").asNat?
    pure (.mountStub cb sr (MembranePolicy.permissive 1000000))
  | "cellEndpoint" =>
    let aid ← (← v.getField? "actorId").asNat?
    let vk ← (← v.getField? "interfaceVk").asUInt64?
    let wcet ← (← v.getField? "wcet").asNat?
    pure (.cellEndpoint ⟨vk, 0, 0, 0⟩ aid wcet (MembranePolicy.permissive wcet))
  | "remoteMount" =>
    let pid ← (← v.getField? "portalId").asNat?
    let rpArr ← (← v.getField? "remotePrefix").asArr?
    let rp ← rpArr.mapM decodeNib
    pure (.remoteMount pid rp (MembranePolicy.permissive 1000000))
  | "soonMount" =>
    let s ← (← v.getField? "slotIdx").asNat?
    let g ← (← v.getField? "expectedGen").asNat?
    pure (.soonMount s g ⟨0, 0, 0, 0⟩ (MembranePolicy.permissive 1000000))
  | _ => none

private def decodeCapNode (v : JsonVal) : Option (Nat × CapNode16) := do
  let nid ← (← v.getField? "id").asNat?
  let bankId ← (← v.getField? "bankId").asNat?
  let gpArr ← (← v.getField? "guardPrefix").asArr?
  let gp ← gpArr.mapM decodeNib
  let slotsArr ← (← v.getField? "slots").asArr?
  if slotsArr.length != 16 then none
  else
    let targets ← slotsArr.mapM decodeCapTarget
    let arr := targets.toArray
    let slotFn : Fin 16 → CapTarget := fun i => if h : i.val < arr.size then arr[i.val] else .empty
    pure (nid, { guardPrefix := gp, bankId := bankId, slots := slotFn })

private def encodeCapResolveResult : CapResolveResult → JsonVal
  | .endpoint vk epId wcet _ _ =>
    .jObj [("tag", .jStr "endpoint"),
           ("actorId", .jInt (Int.ofNat epId)),
           ("interfaceVk", .jStr (toString vk.w0.toNat)),
           ("wcet", .jInt (Int.ofNat wcet))]
  | .remote portalId _ _ =>
    .jObj [("tag", .jStr "remote"),
           ("portalId", .jInt (Int.ofNat portalId))]
  | .soonPipelined s g _ _ _ =>
    .jObj [("tag", .jStr "soon"),
           ("slotIdx", .jInt (Int.ofNat s)),
           ("expectedGen", .jInt (Int.ofNat g))]
  | .passiveData leaf _ _ =>
    let dv :=
      match leaf with
      | .roShoutPage dig => .jStr (toString dig.w0.toNat)
      | _ => .jNull
    .jObj [("tag", .jStr "passiveData"), ("roDigest", dv)]
  | .revokedBank b => .jObj [("tag", .jStr "revokedBank"), ("bankId", .jInt (Int.ofNat b))]
  | .guardMismatch => .jObj [("tag", .jStr "guardMismatch")]
  | .notFound => .jObj [("tag", .jStr "notFound")]
  | .hopLimitExceeded => .jObj [("tag", .jStr "hopLimitExceeded")]

private def decodeRegionOp (v : JsonVal) : Option RegionOp := do
  let tag ← (← v.getField? "op").asStr?
  match tag with
  | "load" =>
    let va ← (← v.getField? "vaddr").asNat?
    pure (.load va)
  | "store" =>
    let va ← (← v.getField? "vaddr").asNat?
    let val ← (← v.getField? "val").asUInt64?
    pure (.store va val)
  | "aluStep" =>
    let t ← (← v.getField? "tag").asNat?
    pure (.aluStep t)
  | "sfenceVma" => pure .sfenceVma
  | "hfenceVvma" => pure .hfenceVvma
  | "hfenceGvma" => pure .hfenceGvma
  | _ => none

private def handleMbpMle (req : JsonVal) : JsonVal :=
  match (do
    let k ← (← req.getField? "k").asNat?
    let w ← (← req.getField? "w").asNat?
    let uVals ← (← req.getField? "u").asArr?
    let vVals ← (← req.getField? "v").asArr?
    let rVals ← (← req.getField? "r").asArr?
    let sVals ← (← req.getField? "s").asArr?
    let layerVals ← (← req.getField? "layers").asArr?
    let uInts ← uVals.mapM JsonVal.asInt?
    let vInts ← vVals.mapM JsonVal.asInt?
    let rInts ← rVals.mapM JsonVal.asInt?
    let sInts ← sVals.mapM JsonVal.asInt?
    if uInts.length != w || vInts.length != w || rInts.length != k || sInts.length != k then
      none
    else
      let decodeMat (mVal : JsonVal) : Option (Array Int) := do
        let xs ← mVal.asArr?
        let ints ← xs.mapM JsonVal.asInt?
        if ints.length != w * w then none else some ints.toArray
      let decodeLayer (lv : JsonVal) : Option (Layer Int (k + k) w) := do
        let kind ← (← lv.getField? "kind").asStr?
        match kind with
        | "unary" =>
          let idx ← (← lv.getField? "idx").asNat?
          if h : idx < k + k then
            let m0 ← decodeMat (← lv.getField? "m0")
            let m1 ← decodeMat (← lv.getField? "m1")
            pure (.unary ⟨idx, h⟩ (fun b => if b then arrayToMat m1 else arrayToMat m0))
          else none
        | "pair" =>
          let i1 ← (← lv.getField? "idx1").asNat?
          let i2 ← (← lv.getField? "idx2").asNat?
          if h1 : i1 < k + k then
            if h2 : i2 < k + k then
              let m00 ← decodeMat (← lv.getField? "m00")
              let m01 ← decodeMat (← lv.getField? "m01")
              let m10 ← decodeMat (← lv.getField? "m10")
              let m11 ← decodeMat (← lv.getField? "m11")
              pure (.pair ⟨i1, h1⟩ ⟨i2, h2⟩ (fun a b =>
                match a, b with
                | false, false => arrayToMat m00
                | false, true  => arrayToMat m01
                | true,  false => arrayToMat m10
                | true,  true  => arrayToMat m11))
            else none
          else none
        | _ => none
      let layers ← layerVals.mapM decodeLayer
      let M : MBP Int (k + k) w :=
        { u := arrayToVec uInts.toArray, layers := layers, v := arrayToVec vInts.toArray }
      if !vecNodupB (layersVars M.layers) then
        some (.jObj [("status", .jStr "refusal"), ("reason", .jStr "not_read_once")])
      else
        let rv : Fin k → Int := arrayToVec rInts.toArray
        let sv : Fin k → Int := arrayToVec sInts.toArray
        let fastVal := evalMleFast2 intRingModel M rv sv
        let exactVal := mle2 intRingModel (evalBool2 intRingModel M) rv sv
        some (.jObj [("status", .jStr "ok"),
                     ("target", .jStr "Aurora.Proof.MBP.evalMleFast2"),
                     ("result", .jObj [("fast", .jStr (toString fastVal)),
                                       ("exact", .jStr (toString exactVal))])])
  ) with
  | some resp => resp
  | none => .jObj [("status", .jStr "refusal"), ("reason", .jStr "invalid_mbp_input")]

private def handleWalkTwoStage (req : JsonVal) : JsonVal :=
  match (do
    let vsRoot ← (← req.getField? "vsRoot").asNat?
    let gRoot ← (← req.getField? "gRoot").asNat?
    let vaddr ← (← req.getField? "vaddr").asNat?
    let memArr ← (← req.getField? "mem").asArr?
    let memEntries ← memArr.mapM fun pair => do
      let xs ← pair.asArr?
      match xs with
      | [aV, vV] =>
        let a ← aV.asNat?
        let val ← vV.asUInt64?
        pure (a, val)
      | _ => none
    let mem0 := memOfEntries memEntries
    let vpn := vaddr / (2 ^ sv39Spec.pageOffsetBits)
    let trace := walkTwoStagePageTrace sv39Spec sv39x4Spec vsRoot gRoot mem0 vpn
    let transJson :=
      match walkTwoStage sv39Spec sv39x4Spec vsRoot gRoot mem0 vaddr with
      | none => .jNull
      | some (paddr, pt) =>
        .jObj [("paddr", .jStr (toString paddr)),
               ("physPageBase", .jStr (toString pt.physPageBase)),
               ("permR", .jBool pt.permR),
               ("permW", .jBool pt.permW),
               ("permX", .jBool pt.permX)]
    let readsJson := .jArr (trace.2.map (fun a => .jStr (toString a)))
    let opsLoadsJson ←
      match req.getField? "ops" with
      | none | some .jNull => pure .jNull
      | some opsVal =>
        let opsArr ← opsVal.asArr?
        let ops ← opsArr.mapM decodeRegionOp
        match execFullTwoStageWalk sv39Spec sv39x4Spec vsRoot gRoot mem0 [] ops with
        | none => pure (.jStr "fault")
        | some (_, loads) => pure (.jArr (loads.map (fun w => .jStr (toString w.toNat))))
    pure (.jObj [("status", .jStr "ok"),
                 ("target", .jStr "Aul4.walkTwoStage"),
                 ("result", .jObj [("translation", transJson),
                                   ("pteReads", readsJson),
                                   ("execLoads", opsLoadsJson)])])
  ) with
  | some resp => resp
  | none => .jObj [("status", .jStr "refusal"), ("reason", .jStr "invalid_walk_input")]

private def handleDiffoRequest (line : String) : JsonVal :=
  match parseJson line with
  | none => .jObj [("status", .jStr "error"), ("reason", .jStr "json_parse_error")]
  | some req =>
    match (req.getField? "op").bind JsonVal.asStr? with
    | some "ping" =>
      .jObj [("status", .jStr "ok"),
             ("driver", .jStr "aurora-pbt-lean"),
             ("leanVersion", .jStr "4.37.1"),
             ("targets", .jArr [
               .jStr "Aurora.Core.Umem.viewOp",
               .jStr "Aurora.Proof.MBP.evalMleFast2",
               .jStr "Aul4.walkTwoStage",
               .jStr "Aurora.Core.CostModel.CostExpr.eval",
               .jStr "Aurora.Choreo.RatBound.add",
               .jStr "Aurora.OS.resolveCap"
             ])]
    | some "echo" =>
      match req.getField? "value" with
      | some v => .jObj [("status", .jStr "ok"), ("value", v)]
      | none => .jObj [("status", .jStr "error"), ("reason", .jStr "missing_value")]
    | some "view_op" =>
      match (do
        let a ← decodeUmemViewFuel 16 (← req.getField? "a")
        let b ← decodeUmemViewFuel 16 (← req.getField? "b")
        let res := viewOp a b
        let coreA := pcmCore a
        let resJson := match res with | none => .jNull | some m => encodeUmemViewFuel 16 m
        pure (.jObj [("status", .jStr "ok"),
                     ("target", .jStr "Aurora.Core.Umem.viewOp"),
                     ("result", resJson),
                     ("coreA", encodeUmemViewFuel 16 coreA)])) with
      | some resp => resp
      | none => .jObj [("status", .jStr "refusal"), ("reason", .jStr "invalid_umem_input")]
    | some "mbp_mle" => handleMbpMle req
    | some "walk_two_stage" => handleWalkTwoStage req
    | some "cost_eval" =>
      match (do
        let expr ← decodeCostExprFuel 64 (← req.getField? "expr")
        let envArr ← (← req.getField? "env").asArr?
        let envPairs ← envArr.mapM fun pair => do
          let xs ← pair.asArr?
          match xs with
          | [kV, vV] =>
            let k ← kV.asStr?
            let val ← vV.asNat?
            pure (k, val)
          | _ => none
        let envFn : String → Nat := fun name =>
          match envPairs.find? (fun p => p.1 == name) with
          | some (_, val) => val
          | none => 0
        let out := CostExpr.eval envFn expr
        pure (.jObj [("status", .jStr "ok"),
                     ("target", .jStr "Aurora.Core.CostModel.CostExpr.eval"),
                     ("result", .jStr (toString out))])) with
      | some resp => resp
      | none => .jObj [("status", .jStr "refusal"), ("reason", .jStr "invalid_cost_input")]
    | some "rat_bound" =>
      match (do
        let action ← (← req.getField? "action").asStr?
        let aArr ← (← req.getField? "a").asArr?
        match aArr with
        | [anV, adV] =>
          let an ← anV.asNat?
          let ad ← adV.asNat?
          if hAd : 0 < ad then
            let ra : RatBound := ⟨an, ad, hAd⟩
            match action with
            | "add" =>
              let bArr ← (← req.getField? "b").asArr?
              match bArr with
              | [bnV, bdV] =>
                let bn ← bnV.asNat?
                let bd ← bdV.asNat?
                if hBd : 0 < bd then
                  let rb : RatBound := ⟨bn, bd, hBd⟩
                  let s := RatBound.add ra rb
                  pure (.jObj [("status", .jStr "ok"),
                               ("target", .jStr "Aurora.Choreo.RatBound.add"),
                               ("result", .jObj [("num", .jStr (toString s.num)),
                                                 ("den", .jStr (toString s.den))])])
                else
                  pure (.jObj [("status", .jStr "refusal"), ("reason", .jStr "zero_denominator")])
              | _ => none
            | "scale" =>
              let k ← (← req.getField? "k").asNat?
              let s := RatBound.scaleNat k ra
              pure (.jObj [("status", .jStr "ok"),
                           ("target", .jStr "Aurora.Choreo.RatBound.scaleNat"),
                           ("result", .jObj [("num", .jStr (toString s.num)),
                                             ("den", .jStr (toString s.den))])])
            | "le" =>
              let bArr ← (← req.getField? "b").asArr?
              match bArr with
              | [bnV, bdV] =>
                let bn ← bnV.asNat?
                let bd ← bdV.asNat?
                if hBd : 0 < bd then
                  let rb : RatBound := ⟨bn, bd, hBd⟩
                  let ok : Bool := decide (ra.le rb)
                  pure (.jObj [("status", .jStr "ok"),
                               ("target", .jStr "Aurora.Choreo.RatBound.le"),
                               ("result", .jBool ok)])
                else
                  pure (.jObj [("status", .jStr "refusal"), ("reason", .jStr "zero_denominator")])
              | _ => none
            | _ => none
          else
            pure (.jObj [("status", .jStr "refusal"), ("reason", .jStr "zero_denominator")])
        | _ => none) with
      | some resp => resp
      | none => .jObj [("status", .jStr "refusal"), ("reason", .jStr "invalid_rat_input")]
    | some "resolve_cap" =>
      match (do
        let maxHops ← (← req.getField? "maxHops").asNat?
        let rootId ← (← req.getField? "rootId").asNat?
        let bankArr ← (← req.getField? "bankAlive").asArr?
        let banks ← bankArr.mapM fun pair => do
          let xs ← pair.asArr?
          match xs with
          | [idV, bV] =>
            let bid ← idV.asNat?
            let alive ← bV.asBool?
            pure (bid, alive)
          | _ => none
        let nodesArr ← (← req.getField? "nodes").asArr?
        let nodesList ← nodesArr.mapM decodeCapNode
        let nibArr ← (← req.getField? "nibbles").asArr?
        let nibbles ← nibArr.mapM decodeNib
        let bankTable : SpaceBankTable :=
          { maxDepth := 4
            entries := fun bid =>
              match banks.find? (fun p => p.1 == bid) with
              | some (_, al) => some { parentBank := none, alive := al, quotaBytesRem := 0, quotaNodesRem := 0, depth := 0 }
              | none => none }
        let nodeFn : Nat → Option CapNode16 := fun nid =>
          match nodesList.find? (fun p => p.1 == nid) with
          | some (_, nd) => some nd
          | none => none
        let res := resolveCap bankTable nodeFn (MembranePolicy.permissive 1000000) maxHops rootId nibbles
        pure (.jObj [("status", .jStr "ok"),
                     ("target", .jStr "Aurora.OS.resolveCap"),
                     ("result", encodeCapResolveResult res)])) with
      | some resp => resp
      | none => .jObj [("status", .jStr "refusal"), ("reason", .jStr "invalid_cap_input")]
    | _ => .jObj [("status", .jStr "error"), ("reason", .jStr "unknown_op")]

private def runDiffoDriver : IO UInt32 := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  let mut keepGoing := true
  while keepGoing do
    let line ← stdin.getLine
    if line.isEmpty then
      keepGoing := false
    else
      let trimmed := line.trimAscii.toString
      if !trimmed.isEmpty then
        let resp := handleDiffoRequest trimmed
        stdout.putStrLn resp.render
        stdout.flush
  pure 0

/-! ## Wave 3. PATRICIA, epochs, public nullifiers, architectural walks and PAST -/

namespace Wave3

open Aurora.OS.Soonvar Aurora.Hardware

private def bit (b : Bool) : Nat := if b then 1 else 0
private def limbBase : Nat := 2^64
private def nibble (v : Nat) : Fin 16 := ⟨v % 16, Nat.mod_lt _ (by decide)⟩

private def patricia (x y : Nat) : Bool :=
  let common := guardBitsToNibs x (y % 8)
  let i := nibble y
  let j := nibble (y + 1)
  let k := nibble (y + 2)
  let a := common ++ [i, k]
  let b := common ++ [j, i]
  let left := UmemView.exclLeaf (.soonSlot x 1)
  let right := UmemView.exclLeaf (.soonSlot y 2)
  let node := fun (g : NibPath) (leaf : UmemView) =>
    UmemView.capNode (nibsToGuardBits g) g.length 7 (fun n => if n == k then leaf else .hole)
  let u := node a left
  let v := node b right
  let short := node common left
  let m := patriciaViewOp u v
  let mp := patriciaViewOp short v
  let routes := fun (r : Option UmemView) (g : NibPath) (leaf : UmemView) =>
    optViewEq (r.bind (resolveGuardedView (g ++ [k]))) (some leaf)
  lcpNibs a b == (common, [i, k], [j, i]) &&
    optViewEq m (patriciaViewOp v u) && routes m a left && routes m b right &&
    (m.bind (resolveGuardedView (common ++ [k]))).isNone &&
    optViewEq mp (patriciaViewOp v short) && routes mp common left && routes mp b right &&
    (patriciaViewOp u u).isNone

/-- Three parent edges, a sibling and distinct generations. A back edge, a
    dangling parent and a stale parent exercise separate rejection paths. -/
private def epochTree (g shape : Nat) : EpochArena :=
  let p := if shape == 1 then 3 else if shape == 2 then 5 else 1
  let slots : Array EpochSlot := #[
    ⟨0, none, g⟩, ⟨1, some (0, g), g+1⟩,
    ⟨2, some (p, g+p+bit (shape == 3)), g+2⟩,
    ⟨3, some (2, g+2), g+3⟩, ⟨1, some (0, g), g+4⟩]
  ⟨fun i => slots[i]?⟩

private def upward (a : EpochArena) : Bool :=
  (List.range 5).all fun i =>
    match a.slots i with
    | none => false
    | some s =>
      match s.parentSlot with
      | none => true
      | some (p, _) => ((a.slots p).map (fun t => decide (t.depth < s.depth))).getD false

private def epoch (x y : Nat) : Bool :=
  let g := x % (limbBase - 5)
  let a := epochTree g 0
  let bad := epochTree g 1
  let target := y % 5
  let b := revokeEpochSlot a target
  upward a && upward b && !upward bad && !isEpochCapLive bad ⟨3, g+3⟩ &&
    (List.range 5).all fun i =>
      let cap : DerivedCapEpoch := ⟨i, g+i⟩
      let killed := target == 0 || target == i || (decide (target < i) && i != 4)
      isEpochCapLive a cap && (isEpochCapLive b cap == !killed) &&
        (b.slots i).map EpochSlot.curGen == some (g+i+bit (i == target))

private def nullifiers (x y : Nat) : Bool :=
  let a := x * 2^192 + y * 2^96
  let b := a + 1 + x
  let c := b + 1 + y
  let d := c + 1
  isStrictlySorted [a,b,c,d] &&
    mergeSortedNullifiers [a,c] [b,d] == some [a,b,c,d] &&
    (mergeSortedNullifiers [a,c] [b,c,d]).isNone &&
    (mergeSortedNullifiers [b,d] [a,b,c]).isNone

private def sv39 (x y : Nat) : Bool :=
  let low := x % 2^38
  let high := limbBase - 2^38 + low
  let invalid := UInt64.ofNat (low + (y % (2^26 - 2) + 1) * 2^38)
  let run := fun (va flags : Nat) (user sumBit store : Bool) =>
    (walkSv39Arch 0 (fun _ => UInt64.ofNat flags) (UInt64.ofNat va) user sumBit store).1.isSome
  isCanonicalSv39Vaddr (UInt64.ofNat low) && isCanonicalSv39Vaddr (UInt64.ofNat high) &&
    walkSv39Arch 0 (fun _ => 0xd7) invalid true false true == (none, []) &&
    run low 0xd7 true false true && run high 0xc7 false false true &&
    !run low 0xc7 true false true && !run low 0xd7 false false false &&
    run low 0xd7 false true false && !run low 0x97 true false false &&
    !run low 0x57 true false true && run low 0x57 true false false &&
    !run low 0xdd true false true && !run high 0xd6 true false false

private def past (x y : Nat) : Bool :=
  let a := BitVec.ofNat 64 x
  let b := BitVec.ofNat 64 y
  evalBitBrick8x8 false a b == x*y && evalBitBrick8x8 true a b == clmul64 x y

private def properties (samples : Nat) (rng : Rng) : IO (List PropertyResult) := do
  let tests : List (String × String × (Nat → Nat → Bool)) := [
    ("patricia_lcp_comm", "Aurora.Core.Umem.patriciaViewOp", patricia),
    ("epoch_revocation_upward", "Aurora.OS.revokeEpochSlot", epoch),
    ("mode_b_nullifiers", "Aurora.OS.Soonvar.mergeSortedNullifiers", nullifiers),
    ("sv39_canonical_adu", "Aul4.walkSv39Arch", sv39),
    ("past_8x8_integer_gf2", "Aurora.Hardware.evalBitBrick8x8", past)]
  let mut results := #[]
  let mut r := rng
  for (name, target, test) in tests do
    let start ← IO.monoNanosNow
    let (passed, discards, ok, cex, next) := runLoop samples r fun s =>
      let (x, s1) := s.nextU64
      let (y, s2) := s1.nextU64
      let good := test x.toNat y.toNat
      (false, good, if good then none else some s!"x={x}, y={y}", s2)
    let stop ← IO.monoNanosNow
    results := results.push (⟨name, target, samples, passed, discards, ok,
                              (stop - start) / 1000, cex⟩ : PropertyResult)
    r := next
  return results.toList

/-- TSV words are unsigned decimal, with a literal '=' field separating inputs
    from observations. Wide words use least-significant limb first. -/
private def emit (tag : String) (args obs : List Nat) : IO Unit :=
  IO.println (String.intercalate "\t" ([tag] ++ args.map toString ++ ["="] ++ obs.map toString))

private def perms (p : PageTranslation) : Nat :=
  2 * bit p.permR + 4 * bit p.permW + 8 * bit p.permX

/-- Run the architectural VS walker over guest memory obtained through the
    architectural G walker. Expand each VS read into actual host PTE reads.
    Only successful accesses get their address and intersected permissions
    from walkTwoStage. G is user privilege, including implicit VS PTE loads. -/
private def observeWalk (mem : PhysMem) (va : UInt64) (vsRoot gRoot : Nat)
    (user sumBit store : Bool) : List Nat :=
  let gWalk := fun (addr : Nat) (wr : Bool) =>
    walkSv39ArchLevels mem (addr / 4096) true false wr sv39x4Spec.levelBits gRoot
  let fetch := fun (addr : Nat) =>
    let (pt, reads) := gWalk addr false
    match pt with
    | some p =>
      if p.permR then
        let hpa := p.physPageBase + addr % 4096
        (mem hpa, reads ++ [hpa])
      else (0, reads)
    | none => (0, reads)
  let (guest, vsReads) := walkSv39Arch vsRoot (fun a => (fetch a).1) va user sumBit store
  let trace := vsReads.flatMap fun a => (fetch a).2
  let fault := [bit (isCanonicalSv39Vaddr va), 0, 0, 0]
  match guest with
  | none => fault ++ trace
  | some v =>
    let (host, lastReads) := gWalk v.physPageBase store
    -- A cached load must not authorize stores that would fault on D.
    let canStore := (walkSv39Arch vsRoot (fun a => (fetch a).1) va user sumBit true).1.isSome &&
      (gWalk v.physPageBase true).1.isSome
    let result := match host, walkTwoStage sv39Spec sv39x4Spec vsRoot gRoot mem va.toNat with
      | some _, some (pa, p) =>
        if (if store then p.permW else p.permR || p.permX) then
          [1, 1, pa, perms p, bit canStore]
        else fault
      | _, _ => fault
    result ++ trace ++ lastReads

/-- Non-identity mappings in a high Sv39x4 root slot. Shapes 1..4 exercise
    aligned and misaligned superpages at either stage. -/
private def walkRow (va vsFlags gFlags tableFlags shape : Nat) (user sumBit store : Bool) : IO Unit :=
  let gRoot := 0x10000
  let bank := 0x600 * 2^18
  let vsRoot := (bank + 64) * 4096
  let vpn := va / 4096
  let pte := fun (ppn flags : Nat) => UInt64.ofNat (ppn * 1024 + flags)
  let top := shape == 1 || shape == 2
  let largeG := shape == 3 || shape == 4
  let dataPage := if largeG then 2 * 2^18 + 112 else bank + 112
  let entries : List (Nat × UInt64) := [
    (gRoot + 0x600 * 8, mkPtrPte 32), (32*4096, mkPtrPte 48),
    (48*4096 + 64*8, pte 320 tableFlags), (48*4096 + 80*8, pte 336 tableFlags),
    (48*4096 + 96*8, pte 352 tableFlags), (48*4096 + 112*8, pte 368 gFlags),
    (gRoot + 8, pte (2^19) gFlags), (gRoot + 16, pte (2^20 + bit (shape == 4)) gFlags),
    (320*4096 + vpn / 2^18 % 512 * 8,
      if top then pte (2^18 + bit (shape == 2)) vsFlags else mkPtrPte (bank + 80)),
    (336*4096 + vpn / 512 % 512 * 8, mkPtrPte (bank + 96)),
    (352*4096 + vpn % 512 * 8, pte dataPage vsFlags)]
  emit "walk" ([va, vsRoot, gRoot, bit user, bit sumBit, bit store, entries.length] ++
    entries.flatMap (fun (a, w) => [a, w.toNat]))
    (observeWalk (memOfEntries entries) (UInt64.ofNat va) vsRoot gRoot user sumBit store)

private def epochRow (g target shape : Nat) : IO Unit := do
  let a := epochTree g shape
  let b := revokeEpochSlot a target
  let ids := List.range 5
  let live := fun (t : EpochArena) => ids.map fun i => bit (isEpochCapLive t ⟨i, g+i⟩)
  emit "epoch" [g,target,shape] (live a ++ live b ++ ids.map fun i =>
    ((b.slots i).map EpochSlot.curGen).getD 0)

private def leaseRow (fence : Bool) (state gen op cap : Nat) : IO Unit := do
  let s : GenLeaseSlot := ⟨fence, match state with
    | 0 => .idle gen | 1 => .inFlight gen | _ => .canceling gen⟩
  let next := match op with
    | 0 => s.acquire.map Prod.fst
    | 1 => s.complete cap
    | 2 => s.cancel cap
    | _ => s.reap cap
  let t := next.getD s
  let code := match t.state with
    | .idle _ => 0 | .inFlight _ => 1 | .canceling _ => 2
  emit "lease" [bit fence,state,gen,op,cap]
    [bit (s.complete cap).isSome, bit next.isSome, code, t.curGen]

private def mergeRow (xs ys : List Nat) : IO Unit := do
  let limbs := fun (n : Nat) => (List.range 4).map fun i => n / limbBase^i % limbBase
  let merged := if isStrictlySorted xs && isStrictlySorted ys
                then mergeSortedNullifiers xs ys else none
  emit "merge" ([xs.length, ys.length] ++ (xs ++ ys).flatMap limbs)
    (bit merged.isSome :: (merged.getD []).flatMap limbs)

private def ipcRow (kind n budget x y : Nat) : IO Unit := do
  let waiters := [x, y].take n
  let queue := match kind with
    | 0 => EndpointQueueState.idle
    | 1 => .sendQueue waiters
    | _ => .recvQueue waiters
  let badge := x ^^^ y
  let sender := x / 3
  let id := y / 5
  let ep : EndpointObj := ⟨9, BitVec.ofNat 64 badge, queue⟩
  let msg := [UInt64.ofNat y, UInt64.ofNat x]
  let call := ipcFastpathRendezvous ep sender msg budget id
  let next := (call.map (fun o => o.nextEndpoint)).getD ep
  let (tag, ws) := match next.queue with
    | .idle => (0, []) | .sendQueue w => (1, w) | .recvQueue w => (2, w)
  let capState := fun (c : ReplyCap) => [bit (c.grade == .linExact), bit c.consumed]
  let delivered := match call with
    | none => []
    | some o =>
      let c := o.replyCap
      let reply := match consumeReplyCap c msg.reverse with
        | none => [0]
        | some (rc, target, words) =>
          [1, target] ++ capState rc ++ [bit (consumeReplyCap rc msg).isSome] ++ words.map UInt64.toNat
      [o.receiver, o.deliveredBadge.toNat, o.cyclesCharged, c.replyId, c.caller, c.callee] ++
        capState c ++ o.deliveredMsg.map UInt64.toNat ++ reply
  emit "ipc" [kind,n,budget,badge,sender,id,x,y,y,x]
    ([bit call.isSome, tag, ws.length, ws.headD 0] ++ delivered)

private def pastRow (x y : Nat) : IO Unit := do
  let a := BitVec.ofNat 64 x
  let b := BitVec.ofNat 64 y
  let z := evalBitBrick8x8 true a b
  emit "past" [x,y] [evalBitBrick8x8 false a b % limbBase, z % limbBase, z / limbBase]

private def notifyRow (x y : Nat) : IO Unit := do
  let nt := notifySignal ⟨0,BitVec.ofNat 64 x,none,[]⟩ (BitVec.ofNat 64 y)
  emit "notify" [x,y] [nt.badge.toNat]

private def vectors (samples : Nat) (seed : UInt64) : IO UInt32 := do
  let maxWord := limbBase - 1
  let page : PageTranslation := ⟨0x12345000,true,false,true⟩
  let tlb : DirectTlbArray := ⟨7, #[some page, none, some ⟨0x45678000,true,true,false⟩]⟩
  for vpn in [0,6,7,8,9,10,maxWord] do
    let result := match tlb.lookup vpn with
      | none => [0] | some none => [1] | some (some p) => [2,p.physPageBase,perms p]
    emit "tlb" [tlb.baseVpn,vpn] result
  for va in [0,2^38-1,2^38,2^62,limbBase-2^38-1,limbBase-2^38,maxWord] do
    walkRow va 0xdf 0xdf 0x53 0 true false true
  for flags in [0xde,0xdd,0x95,0x97,0x57,0xd7,0xc7,0x59,0x53,1,0] do
    for wr in [false,true] do
      walkRow 0x3456789abc flags 0xdf 0x53 0 true false wr
      walkRow 0x3456789abc 0xdf flags 0x53 0 true false wr
      walkRow 0x3456789abc 0xdf 0xdf flags 0 true false wr
  for shape in [0,1,2,3,4] do
    walkRow 0x3344556677 0xd7 0xd7 0x53 shape true false true
    walkRow 0x3344556677 0xc7 0xdf 0x53 shape false false false
  walkRow 37 0xd7 0xd7 0x53 0 false false false
  walkRow 37 0xd7 0xd7 0x53 0 false true false
  walkRow 37 0x59 0x53 0x53 0 true false false
  for shape in [0,1,2,3] do
    for target in List.range 6 do epochRow (2^60+7) target shape
  for fence in [false,true] do
    for state in List.range 3 do
      for op in List.range 4 do
        for cap in [11,2^60+11] do leaseRow fence state (2^60+11) op cap
  let last := 2^256 - 1
  mergeRow [] []
  mergeRow [0,last] []
  mergeRow [last-1] [last]
  mergeRow [0,last] [last-1,last]
  -- Precondition guards for duplicate and descending inputs within one batch.
  mergeRow [2,2] []
  mergeRow [0] [4,3]
  for i in [64,128,192,255] do
    mergeRow [2^i-1,2^i+1] [2^i]
    mergeRow [0,2^i] [1,2^i]
  notifyRow 0x8000000000000001 3
  notifyRow maxWord maxWord
  for kind in [0,1,2] do
    for n in (if kind == 0 then [0] else [0,1,2]) do
      for budget in [95,96,97] do ipcRow kind n budget maxWord 42
  for x in [0,1,2^56,2^63,maxWord] do
    for y in [0,1,128,2^63,maxWord] do pastRow x y
  let mut r : Rng := ⟨seed⟩
  for _ in List.range samples do
    let (u, r1) := r.nextU64
    let (v, r2) := r1.nextU64
    r := r2
    let x := u.toNat
    let y := v.toNat
    let va := x % 2^38 + (if y % 2 == 0 then 0 else limbBase - 2^38)
    walkRow va (if x % 4 == 0 then 0xdf else y % 256) 0xdf 0x53 0
      (x.testBit 5) (x.testBit 6) (x.testBit 7)
    epochRow (x % (limbBase-5)) (y % 5) 0
    leaseRow (x.testBit 5) 1 (x % maxWord) 2 (x % maxWord)
    ipcRow 2 (x % 2 + 1) (94 + y % 6) x y
    notifyRow x y
    let z := x * 2^192 + y * 2^64
    mergeRow [z,z+2] [z+1,z+2+bit (x.testBit 8)]
    pastRow x y
  return 0

end Wave3

/-! ## 10. Report Serialization & CLI Entry Point (`aurora-pbt`) -/

private def propResultToJson (p : PropertyResult) : JsonVal :=
  .jObj [
    ("name", .jStr p.name),
    ("targetDecl", .jStr p.targetDecl),
    ("samples", .jInt (Int.ofNat p.samples)),
    ("passed", .jInt (Int.ofNat p.passed)),
    ("discards", .jInt (Int.ofNat p.discards)),
    ("discardRatePct", .jInt (if p.samples == 0 then 0 else Int.ofNat ((p.discards * 100) / p.samples))),
    ("ok", .jBool p.ok),
    ("durationUs", .jInt (Int.ofNat p.durationUs)),
    ("counterexample", match p.counterexample with | none => .jNull | some s => .jStr s)
  ]

private def plantedResultToJson (p : PlantedResult) : JsonVal :=
  .jObj [
    ("id", .jStr p.id),
    ("conjecture", .jStr p.conjecture),
    ("refuted", .jBool p.refuted),
    ("samplesToRefute", .jInt (Int.ofNat p.samplesToRefute)),
    ("shrinkSteps", .jInt (Int.ofNat p.shrinkSteps)),
    ("durationUs", .jInt (Int.ofNat p.durationUs)),
    ("minimalCounterexample", .jStr p.minimalCounterex)
  ]

private structure CliOpts where
  samples     : Nat := 1000
  seed        : UInt64 := 0x517cc1b727220a95
  jsonOut     : Option String := none
  diffoDriver : Bool := false
  osVectors   : Bool := false

private def parseNatArg (s : String) : Option Nat :=
  match parseNatDigits s.toList 0 false with
  | some (n, []) => some n
  | _ => none

private def parseCliArgs : List String → CliOpts → Except String CliOpts
  | [], opts => .ok opts
  | "--os-vectors" :: rest, opts => parseCliArgs rest { opts with osVectors := true }
  | "--diffo-driver" :: rest, opts => parseCliArgs rest { opts with diffoDriver := true }
  | "--samples" :: nStr :: rest, opts =>
    match parseNatArg nStr with
    | some n => parseCliArgs rest { opts with samples := n }
    | none => .error s!"invalid --samples value: {nStr}"
  | "--seed" :: sStr :: rest, opts =>
    match parseNatArg sStr with
    | some n => parseCliArgs rest { opts with seed := UInt64.ofNat n }
    | none => .error s!"invalid --seed value: {sStr}"
  | "--json" :: path :: rest, opts => parseCliArgs rest { opts with jsonOut := some path }
  | flag :: _, _ => .error s!"unknown argument: {flag}"

def main (args : List String) : IO UInt32 := do
  match parseCliArgs args {} with
  | .error msg =>
    IO.eprintln s!"aurora-pbt error: {msg}"
    IO.eprintln "usage: aurora-pbt [--samples N] [--seed S] [--json PATH] [--diffo-driver | --os-vectors]"
    pure 2
  | .ok opts =>
    if opts.diffoDriver then
      runDiffoDriver
    else if opts.osVectors then
      Wave3.vectors opts.samples opts.seed
    else
      let tStart ← IO.monoNanosNow
      let r0 : Rng := { state := opts.seed }
      let (p1, r1) ← propSplitViewPcm opts.samples r0
      let (p2, r2) ← propMbpReadOnceMle opts.samples r1
      let (p3, r3) ← propHoistedTwoStageTlb opts.samples r2
      let (p4, r4) ← propSealCAndStaging opts.samples r3
      let (p5, r5) ← propGruenG1Unique opts.samples r4
      let (p6, r6) ← propSkewRigClosureLock opts.samples r5
      let (f1, r7) ← runPlantedF1 r6
      let (f2, r8) ← runPlantedF2 r7
      let (f3, r9) ← runPlantedF3 r8
      let wave3 ← Wave3.properties opts.samples r9
      let tEnd ← IO.monoNanosNow
      let totalUs := (tEnd - tStart) / 1000
      let props := [p1, p2, p3, p4, p5, p6] ++ wave3
      let planted := [f1, f2, f3]
      let allPropsOk := props.all (fun p => p.ok && p.discards == 0)
      let allPlantedKilled := planted.all (fun f => f.refuted)
      let allOk := allPropsOk && allPlantedKilled
      IO.println s!"=== Aurora Constrained Inductive-Relation PBT (aurora-pbt, seed={opts.seed.toNat}, samples={opts.samples}) ==="
      for p in props do
        let tag := if p.ok && p.discards == 0 then "PASS" else "FAIL"
        IO.println s!"  [{tag}] {p.name} ({p.passed}/{p.samples}, discards={p.discards}, {p.durationUs} us)"
      IO.println "--- Planted False Conjecture Kill & Shrink Checks ---"
      for f in planted do
        let tag := if f.refuted then "KILLED" else "MISSED"
        IO.println s!"  [{tag}] {f.id} (tries={f.samplesToRefute}, shrinks={f.shrinkSteps}, {f.durationUs} us) -> {f.minimalCounterex}"
      IO.println s!"Total wall time: {totalUs} us | Status: {if allOk then "ALL_GREEN" else "FAILED"}"
      match opts.jsonOut with
      | none => pure ()
      | some outPath =>
        let fp : System.FilePath := System.FilePath.mk outPath
        match fp.parent with
        | some dir => IO.FS.createDirAll dir
        | none => pure ()
        let reportJson : JsonVal := .jObj [
          ("tool", .jStr "aurora-pbt"),
          ("leanVersion", .jStr "4.37.1"),
          ("seed", .jStr (toString opts.seed.toNat)),
          ("samplesPerProperty", .jInt (Int.ofNat opts.samples)),
          ("totalSamples", .jInt (Int.ofNat (opts.samples * props.length))),
          ("totalDiscards", .jInt (Int.ofNat (props.foldl (fun acc p => acc + p.discards) 0))),
          ("totalDurationUs", .jInt (Int.ofNat totalUs)),
          ("allPropertiesPassed", .jBool allPropsOk),
          ("allPlantedRefuted", .jBool allPlantedKilled),
          ("ok", .jBool allOk),
          ("properties", .jArr (props.map propResultToJson)),
          ("plantedConjectures", .jArr (planted.map plantedResultToJson))
        ]
        IO.FS.writeFile fp (reportJson.render ++ "\n")
      pure (if allOk then 0 else 1)

end Aurora.Testing.ChameleanGen

/-- Executable entry point exported to Lake. -/
def main (args : List String) : IO UInt32 := Aurora.Testing.ChameleanGen.main args

end
