module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.ModesAndGrades
public import Aurora.Core.BunchedUmem
public import Aurora.Core.Syntax
public import Aurora.Meta.Stage
public import Aurora.Proof.MBP
public import Aul4.KernelSpec

public section

namespace Aurora.Testing.ChameleanGen

open Aurora.Core
open Aurora.Core.Umem
open Aurora.Core.Syntax
open Aurora.Meta.Stage
open Aurora.Proof.MBP
open Aul4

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

def viewEq : UmemView → UmemView → Bool
  | .hole, .hole => true
  | .roSensory d1, .roSensory d2 => bytesEq d1 d2
  | .exclLeaf k1, .exclLeaf k2 => decide (k1 = k2)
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
  let (k, r1) := r.nextNat 8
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
  | 5 =>
    let (s, r2) := r1.nextNat 32
    let (g, r3) := r2.nextNat 8
    (.parkedSlot s g, r3)
  | 6 =>
    let (n, r2) := r1.nextNat 64
    (.padTicket n, r2)
  | 7 =>
    let (n, r2) := r1.nextNat 64
    (.retiredPad n, r2)
  | _ =>
    let (w, r2) := r1.nextNat 16
    (.reuseCredit (w + 1), r2)

def arrayToSlots (arr : Array UmemView) : Fin 16 → UmemView :=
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

def arrayToVec {w : Nat} (arr : Array Int) : Fin w → Int :=
  fun i => if h : i.val < arr.size then arr[i.val] else 0

def arrayToMat {w : Nat} (arr : Array Int) : Fin w → Fin w → Int :=
  fun r c =>
    let idx := r.val * w + c.val
    if h : idx < arr.size then arr[idx] else 0

def genIntArray (len : Nat) (lo hi : Int) : Gen (Array Int) := fun r =>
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

def mkPtrPte (ppn : Nat) : UInt64 :=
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
  -- A four-page x4 root must also fit below the L1 arena.
  let gRootPpn  := 0x10 + 4 * (baseOff % 4)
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
def twoStageOutcomesMatch (tc : TwoStageCase) (requireSuccess : Bool := false) : Bool :=
  let mem0 := memOfEntries tc.memEntries
  let lut := buildHoistedTlbLut sv39Spec sv39x4Spec tc.vsRoot tc.gRoot mem0 tc.ops
  let hOut := execHoistedTlb sv39Spec lut mem0 [] tc.ops
  let fOut := execFullTwoStageWalk sv39Spec sv39x4Spec tc.vsRoot tc.gRoot mem0 [] tc.ops
  match hOut, fOut with
  | none, none => !requireSuccess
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

end Aurora.Testing.ChameleanGen

end
