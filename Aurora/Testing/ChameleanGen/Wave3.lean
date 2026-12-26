module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Testing.ChameleanGen.Properties
public import Aul4.KernelSpec
public import Aurora.Exec.FastNttAndFft
public import Aurora.OS.Kernel
public import Aurora.OS.SoonvarAndMembrane
public import Aurora.Hardware.TimelineSilicon
import Aurora.Core.DependentTyping.CoDepTelescope

public section

namespace Aurora.Testing.ChameleanGen

open Aurora.Core
open Aurora.Core.Umem
open Aurora.Core.Syntax
open Aurora.OS
open Aul4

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
    -- A stale parent generation precedes the current one. A future
    -- generation would become current when the parent is revoked.
    ⟨2, some (p, g+p-bit (shape == 3)), g+2⟩,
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
    !run low 0xdd true false true && !run high 0xd6 true false false &&
    !run low (0xd7 + 2^(54 + y % 10)) true false true &&
    walkSv39Arch (x % 4095 + 1) (fun _ => 0xd7) (UInt64.ofNat low) true false true == (none, [])

/-- Check both ways that a notification can be consumed and the priority
of an explicit waiter over a blocked endpoint receiver. -/
private def notifications (x y : Nat) : Bool :=
  let a := BitVec.ofNat 64 (x ||| 1)
  let b := BitVec.ofNat 64 y
  let queued := (notifyWait (notifyWait {} 11).next 22).next
  let wake := notifySignal queued a
  let latched := notifySignal (notifySignal {} a).next b
  let consumed := notifyWait latched.next 33
  let twice := notifyWait consumed.next 33
  let bound := { queued with boundTcb := some 44, boundBlocked := true }
  let first := notifySignal bound b
  let second := notifySignal first.next b
  let endpoint := notifySignal second.next a
  wake.awakened == some (11,a) && wake.next.waitQueue == [22] && wake.next.badge == 0 &&
    latched.awakened.isNone && consumed.awakened == some (33,a ||| b) &&
    consumed.next.badge == 0 && twice.awakened.isNone && twice.next.waitQueue == [33] &&
    first.awakened == some (11,b) && second.awakened == some (22,b) &&
    endpoint.awakened == some (44,a) && !endpoint.next.boundBlocked &&
    (notifySignal endpoint.next b).next.badge == b

/-! Random kernel scripts, biased toward pointers that resolve. -/

open Aurora.Core.Umem (Nib) in
private def sys (t : ThreadId) (call : Aul4.Syscall) : KernelEvent := .syscall t call

private def pick {α : Type} [Inhabited α] (xs : Array α) (r : Rng) : α × Rng :=
  let (x, r) := r.nextU64
  (xs[x.toNat % xs.size]!, r)

private def pointers : Array (List Nib) :=
  #[[0], [0], [1], [1], [2], [4], [5], [6], [7], [7], [8, 0], [9], [10], [11], [12],
    [3, 7, 3, 2], [3, 7, 3, 4, 0], [5, 0], [5, 0], [5, 1], [3], []]

/-- A pointer that is likely to resolve for the thread, or any pointer. -/
private def pointer (t : ThreadId) (r : Rng) : List Nib × Rng :=
  let (own, r) := r.nextU64
  if own.toNat % 3 = 0 then pick pointers r
  else pick (if t = 4 then #[[5, 0], [5, 1]] else if t = 2 then #[[0], [0], [1], [2]]
    else #[[0], [1], [7], [9], [10]]) r

private def randomEvent (r : Rng) : KernelEvent × Rng :=
  let (t, r) := pick #[1, 1, 1, 2, 2, 2, 3, 4, 4, 5, 5, 6, 6, 0] r
  let (p, r) := pointer t r
  let (x, r) := r.nextU64
  let (op, r) := r.nextU64
  let (d, r) := r.nextU64
  let msg := [x, x + 1, x ^^^ d, 0, d, 5, 6, 7].take (d.toNat % 9)
  let dest : Nib := ⟨9 + d.toNat % 7, by omega⟩
  let slot : Nib := ⟨d.toNat % 16, Nat.mod_lt _ (by decide)⟩
  let kind := #[ObjKind.endpoint, .notification, .cnode, .untyped].getD (x.toNat % 5) .untyped
  let event := match op.toNat % 32 with
    | 0 | 1 | 2 | 3 => sys t (.send p msg)
    | 4 | 5 | 6 | 7 | 8 | 9 => sys t (.recv p)
    | 10 | 11 | 12 => sys t (.call p msg)
    | 13 | 14 => sys t (.reply msg)
    | 15 | 16 | 17 => sys t (.replyRecv p msg)
    | 18 | 19 | 20 => sys t (.signal p)
    | 21 | 22 => sys t (.wait p)
    | 23 | 24 => sys 1 (.retype (if x.toNat % 3 = 0 then p else [2]) kind (d.toNat % 512) dest)
    | 25 | 26 => sys t (.mint p dest x.toBitVec (BitVec.ofNat 16 d.toNat ||| rightGrant))
    | 27 => sys t (.revoke slot)
    | 28 => .vmExit 5 ⟨x, d, op, 23⟩
    | 29 => .useFpu t
    | _ => .tick (d.toNat % 700)
  (event, r)

private def randomScript (r : Rng) : Nat × List KernelEvent × Rng := Id.run do
  let (v, r) := r.nextU64
  let mut rng := r
  let mut events := #[]
  for _ in List.range 24 do
    let (e, next) := randomEvent rng
    rng := next
    events := events.push e
  return (if v.toNat % 4 = 0 then v.toNat / 4 % 16 else 0, events.toList, rng)

private def traceScript (x y : Nat) : Nat × List KernelEvent :=
  let (variant, events, _) := randomScript ⟨UInt64.ofNat (x ^^^ (y * 3 + 1))⟩
  (variant, events)

private def rootGuard (s : KernelState) (t : ThreadId) : List Nib :=
  ((s.tcbs t).bind fun c => s.cnodes c.cspaceRoot).elim [] (·.guardPrefix)

/-- Random runs keep three consequences of the kernel theorems: a scheduling
context never exceeds its budget in the window opening at the run's start, a
revoked derivation epoch never resolves again, and refusals change nothing. -/
private def kernelTrace (x y : Nat) : Bool := Id.run do
  let (variant, events) := traceScript x y
  let s0 := KernelScript.bootState variant
  let mut s := s0
  let mut dead : List DerivedCapEpoch := []
  for e in events do
    let before := s
    let (next, r) := kernelStep s e
    s := next
    match e, r with
    | .syscall t (.revoke slot), .done =>
      match before.lookupCap t (rootGuard before t ++ [slot]) with
      | some cap => if cap.vk != kernelVk .untyped then dead := cap.epoch :: dead
      | none => return false
    | _, .error _ =>
      if KernelScript.dumpState before != KernelScript.dumpState s ||
          KernelScript.dumpAuthority before != KernelScript.dumpAuthority s then return false
    | _, _ => pure ()
    for t in [1, 2, 4, 5] do
      let prefixNibs := rootGuard s t
      for i in List.finRange 16 do
        if let some got := s.lookupCap t (prefixNibs ++ [i]) then
          if dead.contains got.epoch then return false
  return [40, 41, 42].all fun sc =>
    match s0.scheds sc with
    | none => false
    | some so => windowWcet 0 so.sc.schedule.periodT (chargesOf s0 sc events) ≤
        so.sc.schedule.budgetB

-- Seed 20261226, sample 55. Thread 2 replies, then tries to receive on
-- its notification slot. Keep all 24 events independent of the suite RNG.
private def replyRecvRegression : Nat × Nat := (707941845580336742, 6110372210010833684)

-- The interpreter cannot invoke the native RNG during module elaboration.
-- Run the same fixed trace before either hosted entry point consumes a seed.
private def checkReplyRecv : IO Unit := do
  unless kernelTrace replyRecvRegression.1 replyRecvRegression.2 do
    throw (IO.userError "reply/receive regression failed (seed 20261226, sample 55)")

private def past (x y : Nat) : Bool :=
  let a := BitVec.ofNat 64 x
  let b := BitVec.ofNat 64 y
  evalBitBrick8x8 false a b == x*y && evalBitBrick8x8 true a b == clmul64 x y

open Aurora.Exec.FieldsSoA in
/-- Compare every slot with a natural-number oracle, including an independent
bit reversal. Test both inverse directions and the wrap from degree n to 0. -/
private def ntt (x y : Nat) : Bool :=
  let k := x % 5
  let n := 2^k
  let idxs := List.range n
  let row := fun (s t : Nat) => Array.ofFn fun i : Fin n =>
    UInt64.ofNat ((s + t * i.val + i.val^2) % fp61Mod)
  let a := row x y
  let b := row y x
  let w := (Radix2.root k).val
  let slots := fp61NttFast k a
  let prod := fp61CyclicMulFast k a b
  slots.size == n && prod.size == n && fp61InttFast k slots == a &&
    fp61NttFast k (fp61InttFast k b) == b && idxs.all fun i =>
      let rev := (List.range k).foldl (fun r j => 2*r + (i / 2^j) % 2) 0
      let z := w^rev % fp61Mod
      let value := a.foldr (fun c acc => (c.toNat + z*acc) % fp61Mod) 0
      let coeff := idxs.foldl (fun acc j =>
        acc + (a.getD j 0).toNat * (b.getD ((i+n-j)%n) 0).toNat) 0
      (slots.getD i 0).toNat == value && (prod.getD i 0).toNat == coeff % fp61Mod

open Aurora.Exec.FieldsSoA in
private def additiveRs (x y : Nat) : Bool :=
  let k := x % 4
  let lane := fun (s t : Nat) => Array.ofFn fun i : Fin (2^k) => UInt64.ofNat (s + i.val*t)
  let a : SoA3GF192 := ⟨lane x y, lane y x, lane (x ^^^ y) (x+y)⟩
  decide (soa3EncodeRsMonomialFast k a = soa3EncodeRsMonomial a)

open Aurora.Core.DependentTyping Aurora.Core.DependentTyping.CoDepTelescope in
/-- The positive cut chooses its producer even when the consumer offers a
different tag. Check the returned syntax against a closed receipt built
directly from the original word, independently of ABT substitution. -/
private def pageTransfer (word generation : Nat) : Bool :=
  let g := BitVec.ofNat 64 generation
  let state : MachineState := { Spatial.ipcInitial with
    regs := fun i => if i == 1 then 1 else g
    mem := fun _ _ => BitVec.ofNat 64 word }
  let w : PageLease := ⟨state, 0, 0, rfl, 0⟩
  let r := readPage w
  let t := transferTicket w rfl
  let ask := fun n => CmdD.cut (.mu (.done n)) .unitPos .pos (.muTilde (.done (1-n)))
  let run := fun n => CoDepTelescope.execute 1 (ask n) receipt (pageClient w)
  let expected := fun (n : Nat) =>
    let T := mkCoThunkTy mkWord64Ty
    let arg := mkCoThunk (mkMuTilde mkWord64Ty (mkKCmdHalt (Judge.mkPrimLit n.toUInt64)))
    mkPair .zero (mkEq T arg arg) T (mkRefl T arg) arg
  match run 0 ⟨.read, r⟩, run 1 ⟨.transfer, t⟩ with
  | some (before, a), some (after, b) =>
    before == GenLeaseSlot.mk true (.inFlight g.toNat) &&
    after == GenLeaseSlot.mk true (.canceling g.toNat) &&
    a == expected word && b == expected generation &&
    (after.complete g.toNat).isNone && (after.reap (g.toNat + 1)).isNone &&
    (run 1 ⟨.read, r⟩).isNone && (run 0 ⟨.transfer, t⟩).isNone &&
    (run 2 ⟨.read, r⟩).isNone && (freeze 0 (ask 0)).isNone
  | _, _ => false

def properties (samples : Nat) (rng : Rng) : IO (List PropertyResult) := do
  checkReplyRecv
  let tests : List (String × String × (Nat → Nat → Bool)) := [
    ("patricia_lcp_comm", "Aurora.Core.Umem.patriciaViewOp", patricia),
    ("epoch_revocation_upward", "Aurora.OS.revokeEpochSlot", epoch),
    ("mode_b_nullifiers", "Aurora.OS.Soonvar.mergeSortedNullifiers", nullifiers),
    ("sv39_canonical_adu", "Aul4.walkSv39Arch", sv39),
    ("aul4_kernel_trace", "Aul4.kernelStep", kernelTrace),
    ("aul4_notification_consumption", "Aul4.notifyWait", notifications),
    ("past_8x8_integer_gf2", "Aurora.Hardware.evalBitBrick8x8", past),
    ("fp61_ntt_cyclic", "Aurora.Exec.FieldsSoA.fp61CyclicMulFast", ntt),
    ("gf192_additive_rs", "Aurora.Exec.FieldsSoA.soa3EncodeRsMonomialFast", additiveRs),
    ("codependent_page_transfer", "Aurora.Core.DependentTyping.CoDepTelescope.execute", pageTransfer)]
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

/-- Use the compiled two-stage walker for both translation and the exact
    trace. Compare write authority on any cached fill with a fresh store. -/
private def observeWalk (mem : PhysMem) (va vsRoot gRoot : Nat)
    (vs g : RadixWalkSpec) : List Nat :=
  let reads := (walkTwoStagePageTrace vs g vsRoot gRoot mem (va / 4096)).2
  let ok := bit (isCanonicalSv39Vaddr (UInt64.ofNat va))
  match walkTwoStage vs g vsRoot gRoot mem va with
  | none => [ok,0,0,0] ++ reads
  | some (pa, p) =>
    let canStore := (walkTwoStage {vs with access := .store} g vsRoot gRoot mem va).isSome
    [ok,1,pa,perms p,bit canStore] ++ reads

/-- Non-identity mappings in a high Sv39x4 root slot. Shapes 1..4 exercise
    superpages at either stage, 5 overflows the GPA, 6 has a reserved pointer,
    and 7..8 cover aligned and misaligned 2 MiB VS leaves. -/
private def walkRow (va vsFlags gFlags tableFlags shape : Nat) (user sumBit : Bool)
    (access : PageAccess) (mxr gMxr : Bool := false)
    (vsBias : Nat := 0) (gRoot : Nat := 0x10000) (pointerMask : Nat := 0) : IO Unit :=
  let vs := {sv39Spec with isUserMode := user, sumBit, access, mxr}
  let g := {sv39x4Spec with mxr := gMxr}
  let op := match access with | .load => 2 | .store => 4 | .fetch => 8
  let bank := 0x600 * 2^18
  let vsRoot := (bank + 64) * 4096 + vsBias
  let vpn := va / 4096
  let pte := fun (ppn flags : Nat) => UInt64.ofNat (ppn * 1024 + flags)
  let top := shape == 1 || shape == 2
  let largeG := shape == 3 || shape == 4
  let dataPage := if largeG then 2 * 2^18 + 112 else bank + 112 + bit (shape == 5) * 2^29
  let entries : List (Nat × UInt64) := [
    ((gRoot + 0x600 * 8) % limbBase, pte 32 (1 + pointerMask)), (32*4096, mkPtrPte 48),
    (48*4096 + 64*8, pte 320 tableFlags), (48*4096 + 80*8, pte 336 tableFlags),
    (48*4096 + 96*8, pte 352 tableFlags), (48*4096 + 112*8, pte 368 gFlags),
    ((gRoot + 8) % limbBase, pte (2^19) gFlags),
    ((gRoot + 16) % limbBase, pte (2^20 + bit (shape == 4)) gFlags),
    (320*4096 + vpn / 2^18 % 512 * 8,
      if top then pte (2^18 + bit (shape == 2)) vsFlags else mkPtrPte (bank + 80)),
    (336*4096 + vpn / 512 % 512 * 8,
      if shape >= 7 then pte (2^18 + bit (shape == 8)) vsFlags
      else pte (bank + 96) (if shape == 6 then 0x41 else 1)),
    (352*4096 + vpn % 512 * 8, pte dataPage vsFlags)]
  emit "walk" ([va, vsRoot, gRoot, bit user, bit sumBit, op, bit mxr, bit gMxr, entries.length] ++
    entries.flatMap (fun (a, w) => [a, w.toNat]))
    (observeWalk (memOfEntries entries) va vsRoot gRoot vs g)

private def epochRow (g target shape : Nat) : IO Unit := do
  let a := epochTree g shape
  let b := revokeEpochSlot a target
  let ids := List.range 5
  let live := fun (t : EpochArena) => ids.map fun i => bit (isEpochCapLive t ⟨i, g+i⟩)
  emit "epoch" [g,target,shape] ([bit (a.slots target).isSome] ++ live a ++ live b ++ ids.map fun i =>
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

private def pastRow (x y : Nat) : IO Unit := do
  let a := BitVec.ofNat 64 x
  let b := BitVec.ofNat 64 y
  let z := evalBitBrick8x8 true a b
  emit "past" [x,y] [evalBitBrick8x8 false a b % limbBase, z % limbBase, z / limbBase]

/-- Each row starts idle. A binding is absent (0), runnable (1) or blocked
on an endpoint (2). Record the state, full queue, binding and delivery after
every signal (0,badge) and wait (1,tid), including delivery of a zero word. -/
private def notifyRow (binding : Nat) (ops : List (Nat × Nat)) : IO Unit := do
  let mut nt : NotificationObj := {
    boundTcb := if binding == 0 then none else some 44
    boundBlocked := binding == 2 }
  let mut obs : List Nat := []
  for (op,arg) in ops do
    let result := if op == 0 then notifySignal nt (BitVec.ofNat 64 arg) else notifyWait nt arg
    nt := result.next
    let phase := match nt.state with
      | .idle => 0 | .waiting .. => 1 | .active .. => 2
    let event := match result.awakened with
      | none => [0,0,0] | some (tid,word) => [1,tid,word.toNat]
    obs := obs ++ [phase,nt.badge.toNat,nt.waitQueue.length] ++ nt.waitQueue ++
      [bit nt.boundTcb.isSome + bit nt.boundBlocked] ++ event
  emit "notify" ([binding,ops.length] ++ ops.flatMap fun p => [p.1,p.2]) obs

def vectors (samples : Nat) (seed : UInt64) : IO UInt32 := do
  checkReplyRecv
  let maxWord := limbBase - 1
  let page : PageTranslation := ⟨0x12345000,true,false,true⟩
  let tlb : DirectTlbArray := ⟨7, #[some page, none, some ⟨0x45678000,true,true,false⟩]⟩
  for vpn in [0,6,7,8,9,10,maxWord] do
    let result := match tlb.lookup vpn with
      | none => [0] | some none => [1] | some (some p) => [2,p.physPageBase,perms p]
    emit "tlb" [tlb.baseVpn,vpn] result
  for va in [0,2^38-1,2^38,2^62,limbBase-2^38-1,limbBase-2^38,maxWord] do
    walkRow va 0xdf 0xdf 0x53 0 true false .store
  for flags in [0xde,0xdd,0x95,0x97,0x57,0xd7,0xc7,0x59,0x53,1,0] do
    for op in [PageAccess.load,.store,.fetch] do
      walkRow 0x3456789abc flags 0xdf 0x53 0 true false op
      walkRow 0x3456789abc 0xdf flags 0x53 0 true false op
      walkRow 0x3456789abc 0xdf 0xdf flags 0 true false op
  -- Reject a bad root before the first read. The last aligned x4 table
  -- still fits. For a root eight bytes below the limit the slot would wrap.
  for bias in [1,8,4095] do
    walkRow (2^30) 0xd7 0xd7 0x53 0 true false .load (vsBias := bias)
  for gRoot in [0x11000,0x13fff,limbBase-16384,limbBase-8,maxWord] do
    walkRow (2^30) 0xd7 0xd7 0x53 0 true false .load (gRoot := gRoot)
  for i in List.range 10 do
    let mask := 2^(54+i)
    walkRow 8 0xd7 0xd7 0x53 0 true false .load (pointerMask := mask)
    walkRow 8 (0xd7 + mask) 0xd7 0x53 0 true false .load
    walkRow 8 0xd7 (0xd7 + mask) 0x53 0 true false .load
    walkRow 8 0xd7 0xd7 (0x53 + mask) 0 true false .load
  for shape in List.range 9 do
    walkRow 0x3344556677 0xd7 0xd7 0x53 shape true false .store
    walkRow 0x3344556677 0xc7 0xdf 0x53 shape false false .load
  for sumBit in [false,true] do
    walkRow 37 0xdf 0xdf 0x53 0 false sumBit .load
    walkRow 37 0xdf 0xdf 0x53 0 false sumBit .fetch
  for mxr in [false,true] do
    walkRow 37 0x59 0x53 0x53 0 true false .load mxr
    walkRow 37 0x53 0x59 0x53 0 true false .load false mxr
    walkRow 37 0x53 0x53 0x59 0 true false .load false mxr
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
  notifyRow 0 [(0,0x8000000000000001),(0,3),(1,11),(1,11),(0,7)]
  notifyRow 0 [(0,0),(1,0),(1,22),(1,33),(0,0),(0,maxWord),(0,17),(1,11)]
  notifyRow 1 [(0,maxWord),(0,maxWord),(1,44),(1,44),(0,1)]
  notifyRow 2 [(0,7),(0,3),(1,11),(1,22)]
  notifyRow 2 [(1,11),(1,22),(0,4),(0,5),(0,6),(0,7),(1,33)]
  notifyRow 2 [(0,0),(0,3),(1,0)]
  let (variant, events) := traceScript replyRecvRegression.1 replyRecvRegression.2
  KernelScript.row (emit "kernel") variant events
  for (variant, events) in KernelScript.directed do
    KernelScript.row (emit "kernel") variant events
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
      (x.testBit 5) (x.testBit 6) (if x.testBit 7 then .store else .load) (x.testBit 8)
    epochRow (x % (limbBase-5)) (y % 5) 0
    leaseRow (x.testBit 5) 1 (x % maxWord) (1 + y % 2) (x % maxWord)
    let ops := (List.range 10).map fun i =>
      if x.testBit i then (1,i) else (0,if y.testBit i then x else y)
    notifyRow (x % 3) ops
    let (variant, events, next) := randomScript r
    r := next
    KernelScript.row (emit "kernel") variant events
    let z := x * 2^192 + y * 2^64
    mergeRow [z,z+2] [z+1,z+2+bit (x.testBit 8)]
    pastRow x y
  return 0

end Wave3

end Aurora.Testing.ChameleanGen

end
