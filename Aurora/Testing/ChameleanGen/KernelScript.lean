module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Testing.ChameleanGen.Properties
public import Aul4.KernelSpec

/-!
# Kernel scripts for the C99 differential test

A script is a boot variant and a list of kernel events. `row` runs it through
`Aul4.kernelStep` and prints the events, then every result and the state after
every event. The C runner builds the same boot state, replays the events
through the system-call entry points of `c99/aul4_os_fastpath.c` and must print
the same words. The state is dumped before the first event as well, so the two
boot states are compared by every row.

Not covered: `platform`, `walk` and `armPte` events, and the hart handoff on
call and reply, which the C kernel does not have.
-/

public section

namespace Aurora.Testing.ChameleanGen.KernelScript

open Aul4 Aurora.OS
open Aurora.Core.Umem (Nib)

private def endpoint (obj slot : Nat) (rights : BitVec 16) (wcet : Nat := 2 ^ 32) (gen : Nat := 0) :
    CapTarget :=
  .cellEndpoint (kernelVk .endpoint) obj 0 ⟨BitVec.allOnes 64, rights, wcet, false⟩ ⟨slot, gen⟩

private def notification (obj slot : Nat) (rights : BitVec 16) : CapTarget :=
  bootCap .notification obj rights slot

private def nodeOf (slots : List (Nat × CapTarget)) (guardPrefix : List Nib := [])
    (bankGen : Nat := 0) : CapNode16 :=
  { guardPrefix, bankId := 0, bankGen, slots := fun i => (slots.lookup i.val).getD .empty }

private def all : BitVec 16 := rightSend ||| rightRecv ||| rightGrant

/-- Thread 1's root node: usable capabilities, one with a tight cost bound (4),
a stale generation (5), a receive-only capability (6), a guarded subnode (3)
whose slot 4 leads back here, and a subnode in a dead bank generation (8). -/
private def clientNode : CapNode16 := nodeOf [
  (0, endpoint 20 0 (rightSend ||| rightGrant)),
  (1, notification 30 1 (rightSend ||| rightGrant)),
  (2, bootCap .untyped 1 (rightManage ||| rightGrant) 2),
  (3, .subNode 13 ⟨5, 0⟩),
  (4, endpoint 21 6 rightSend (wcet := 88)),
  (5, endpoint 20 7 all (gen := 1)),
  (6, endpoint 20 8 rightRecv),
  (7, endpoint 21 9 all),
  (8, .subNode 14 ⟨10, 0⟩)]

private def nodes : List (Nat × CapNode16) := [
  (10, clientNode),
  (11, nodeOf [(0, endpoint 20 3 rightRecv), (1, notification 30 4 rightRecv),
    (2, endpoint 21 13 (rightSend ||| rightRecv))]),
  (12, nodeOf []),
  (13, nodeOf [(2, endpoint 20 11 rightSend), (4, .subNode 10 ⟨12, 0⟩)] (guardPrefix := [7, 3])),
  (14, nodeOf [(0, endpoint 20 0 rightSend)] (bankGen := 1)),
  (15, nodeOf [(0, endpoint 21 14 rightRecv), (1, notification 30 15 (rightSend ||| rightRecv))]
    (guardPrefix := [5])),
  (16, nodeOf [(0, endpoint 20 17 all), (1, notification 30 18 (rightSend ||| rightRecv)),
    (3, endpoint 20 16 rightSend)])]

private def threads : List (Nat × Tcb) := [
  (1, { cspaceRoot := 10, passive := false, curSc := some 40 }),
  (2, { cspaceRoot := 11, passive := true, boundNtfn := some 30 }),
  (3, { cspaceRoot := 12, passive := false, curSc := some 41 }),
  (4, { cspaceRoot := 15, passive := true }),
  (5, { cspaceRoot := 16, passive := false, curSc := some 42, faultHandler := [3] }),
  (6, { cspaceRoot := 10, passive := false })]

private def sched (id owner budget period maxRefills : Nat) (refills : List Replenishment) :
    Nat × SchedObj :=
  (id, ⟨⟨id, ⟨budget, period, maxRefills, refills, 0⟩, owner, [], .linExact⟩, []⟩)

private def badges : List (Nat × BitVec 64) :=
  [(0, 42), (1, 4), (6, 0x55), (11, 9), (13, 21), (15, 8), (16, 77), (18, 0x8000000000000001)]

/-- Two clients, two passive servers, a guest, and a sixth thread that shares the
first client's capability space and has no scheduling context. `variant` bit 0 starts inside
the guest, bits 1 and 2 turn the hypervisor and FPU features off, and bit 3
makes another thread the resident guest. -/
def bootState (variant : Nat) : KernelState :=
  { tcbs := fun i => threads.lookup i
    eps := fun i => if i = 20 ∨ i = 21 then some .idle else none
    ntfns := fun i => if i = 30 then some { ntfnId := 30, boundTcb := some 2 } else none
    scheds := fun i => [sched 40 1 400 1000 3 [⟨300, 0⟩, ⟨100, 50⟩], sched 41 3 1000 10000 4 [⟨1000, 0⟩],
      sched 42 5 200 500 2 [⟨200, 0⟩]].lookup i
    cnodes := fun i => nodes.lookup i
    root := ⟨1, 0x1000, 0x2000, 0x1000, []⟩
    alloc := []
    banks := { bootBanks with epochs := ⟨fun i =>
      if i = 11 then some ⟨1, some (0, 0), 0⟩ else if i < 19 then some ⟨0, none, 0⟩ else none⟩ }
    badges := fun i => (badges.lookup i).getD 0
    replies := fun _ => none
    nextReply := 0
    nextObj := 100
    nextEpoch := 19
    now := 0
    mem := fun _ => 0
    spaces := fun _ _ => none
    features := ⟨!variant.testBit 1, true, !variant.testBit 2, false, false⟩
    context := { inVS := variant.testBit 0, guest := 5, satp := 0x111, hgatp := 0x222
                 vmmSatp := 0x333
                 vs := ⟨.vcpu, some (if variant.testBit 3 then 1 else 5), fun _ => 0,
                   fun _ _ => 0, 0⟩ } }

private def bit (b : Bool) : Nat := if b then 1 else 0

private def sized (ws : List UInt64) : List Nat := ws.length :: ws.map UInt64.toNat

private def path (p : List Nib) : List Nat := p.length :: p.map Fin.val

private def kindTag : ObjKind → Nat
  | .endpoint => 1 | .notification => 2 | .cnode => 3 | .untyped => 4

/-- The word form of an event read by the C runner. -/
def encode : KernelEvent → List Nat
  | .syscall t call =>
    match call with
    | .send p msg => [0, t] ++ path p ++ sized msg
    | .recv p => [1, t] ++ path p
    | .call p msg => [2, t] ++ path p ++ sized msg
    | .reply msg => [3, t] ++ sized msg
    | .replyRecv p msg => [4, t] ++ path p ++ sized msg
    | .signal p => [5, t] ++ path p
    | .wait p => [6, t] ++ path p
    | .retype p kind size dest => [7, t] ++ path p ++ [kindTag kind, size, dest.val]
    | .mint p dest badge rights => [8, t] ++ path p ++ [dest.val, badge.toNat, rights.toNat]
    | .revoke slot => [9, t, slot.val]
  | .vmExit t trap => [10, t] ++ trap.words.map UInt64.toNat
  | .useFpu t => [11, t]
  | .tick dt => [12, dt]
  | .platform _ | .walk .. | .armPte _ => []

private def errorTag : SysError → Nat
  | .noThread => 0 | .notRunnable => 1 | .invalidCap => 2 | .denied => 3 | .noSchedCtx => 4
  | .noRendezvous => 5 | .noCaller => 6 | .slotOccupied => 7 | .noMemory => 8
  | .derivationDepth => 9 | .busy => 10

private def dumpResult : SysResult → List Nat
  | .done => [0]
  | .blocked => [1]
  | .delivered t b msg => [2, t, b.toNat] ++ sized msg
  | .received b msg => [3, b.toNat] ++ sized msg
  | .replied t msg => [4, t] ++ sized msg
  | .retyped obj => [5, obj]
  | .error e => [6, errorTag e]
  | .platform _ | .translated _ => []

private def queue (ts : List ThreadId) : List Nat := ts.length :: ts

/-- Threads, queues, scheduling contexts with their donors, and the guest. -/
def dumpState (s : KernelState) : List Nat :=
  let thread := fun t =>
    match s.tcbs t with
    | none => []
    | some c =>
      let (wait, on) := match c.wait with
        | .ready => (0, 0) | .recv e => (1, e) | .send e => (2, e)
        | .ntfn n => (3, n) | .reply sc => (4, sc)
      [wait, on, c.curSc.getD 0, c.badge.toNat] ++ sized c.regs ++
        (match c.wait with
         | .send _ => c.outBadge.toNat :: sized c.outbox
         | _ => [])
  let object := fun i =>
    (match s.eps i with
     | none => []
     | some q =>
       let tag := match q with | .idle => 0 | .sendQueue _ => 1 | .recvQueue _ => 2
       [i, tag] ++ queue q.waiters) ++
    (match s.ntfns i with
     | none => []
     | some n => [i, n.badge.toNat] ++ queue n.waitQueue)
  let context := fun i =>
    match s.scheds i with
    | none => []
    | some so =>
      so.sc.owner :: (so.replyStack.zip so.sc.donors).flatMap (fun (id, d) => [id + 1, d]) ++ [0] ++
        so.sc.schedule.refills.length ::
          so.sc.schedule.refills.flatMap (fun r => [r.amount, r.eligibleAt])
  let vm := s.context
  [1, 2, 3, 4, 5, 6].flatMap thread ++
    ((List.range s.nextObj).drop 20).flatMap object ++
    [40, 41, 42].flatMap context ++
    [bit vm.inVS, bit vm.guestRoots.isSome, vm.satp.toNat, vm.hgatp.toNat,
     vm.fp.residentOwner.getD 0, s.now]

private def kindOf (vk : Aurora.Prelude.Hash256) : Nat :=
  (([ObjKind.endpoint, .notification, .cnode, .untyped].find? fun k => kernelVk k = vk).map
    kindTag).getD 9

/-- Every stored capability, the allocation table and the derivation arena. -/
def dumpAuthority (s : KernelState) : List Nat :=
  let slots := fun (n : CapNode16) => (List.finRange 16).flatMap fun i =>
    match n.slots i with
    | .cellEndpoint vk obj _ m e =>
      [i.val + 1, kindOf vk, obj, m.attenuateRights.toNat, e.slotIdx, e.mintedGen]
    | .subNode id e => [i.val + 1, 0, id, 0, e.slotIdx, e.mintedGen]
    | _ => []
  let object := fun i =>
    (match s.cnodes i with
     | none => []
     | some n => i :: slots n ++ [0]) ++
    (match s.alloc.find? (·.childId == i) with
     | none => []
     | some c => [i, c.parentId, c.range.base, c.range.size, bit c.isUntyped])
  let derivation := fun i =>
    match s.banks.epochs.slots i with
    | none => []
    | some e => [e.depth.val, e.curGen, (s.badges i).toNat]
  ((List.range s.nextObj).drop 10).flatMap object ++ [s.root.watermark, s.nextObj, s.nextEpoch] ++
    (List.range s.nextEpoch).flatMap derivation

def observe (variant : Nat) (events : List KernelEvent) : List Nat := Id.run do
  let mut s := bootState variant
  let mut out := #[dumpState s, dumpAuthority s]
  for e in events do
    let (next, r) := kernelStep s e
    s := next
    out := out ++ #[dumpResult r, dumpState s]
  return (out.push (dumpAuthority s)).toList.flatten

private def sys (t : ThreadId) (call : Syscall) : KernelEvent := .syscall t call

/-- Scripts that reach each refusal and each branch by name. -/
def directed : List (Nat × List KernelEvent) := [
  -- Pointers that fail at each stage of the lookup, then two that resolve.
  (0, [sys 0 (.send [0] []), sys 3 (.send [0] [7]), sys 1 (.send [] [1]), sys 1 (.send [9] [1]),
    sys 1 (.send [0, 0] [1]), sys 1 (.send [1] [1]), sys 1 (.send [5] [1]), sys 1 (.send [6] [1]),
    sys 1 (.send [8, 0] [1]), sys 1 (.send [3] [1]), sys 1 (.send [3, 7, 4, 2] [1]),
    sys 1 (.send [3, 3, 7, 2] [1]), sys 1 (.send [3, 7, 3] [1]), sys 1 (.send [3, 7, 3, 9] [1]),
    sys 1 (.signal [0]), sys 1 (.recv [0]), sys 1 (.wait [1]),
    sys 2 (.recv [0]), sys 1 (.send [3, 7, 3, 2] [5]),
    sys 2 (.recv [0]), sys 1 (.send [3, 7, 3, 4, 3, 7, 3, 2] [6])]),
  -- Sixteen nodes are the most one lookup visits.
  (0, [sys 2 (.recv [0]),
    sys 1 (.send ((List.replicate 8 [3, 7, 3, 4]).flatten ++ [0]) [1]),
    sys 1 (.send ((List.replicate 7 [3, 7, 3, 4]).flatten ++ [3, 7, 3, 2]) [1])]),
  -- Nested calls, a denied native call from the guest side, and spent replies.
  (0, [sys 1 (.reply []), sys 3 (.reply []), sys 2 (.reply []), sys 1 (.call [0] [1]),
    sys 2 (.recv [0]), sys 4 (.recv [5, 0]), sys 1 (.call [0] [1, 2]), sys 1 (.send [0] []),
    sys 2 (.call [2] [3]), sys 2 (.reply [9]), sys 4 (.reply [4, 5]), sys 4 (.reply [6]),
    sys 2 (.replyRecv [0] [8]), sys 1 (.call [0] []), sys 2 (.replyRecv [9] [1]),
    sys 2 (.replyRecv [0] [1])]),
  -- The cost bound of a capability, then the budget and its replenishment.
  (0, [sys 4 (.recv [5, 0]), sys 1 (.call [4] [1, 2]), sys 1 (.call [4] [1]), sys 4 (.reply []),
    sys 4 (.recv [5, 0]), sys 1 (.call [7] [1, 2, 3, 4, 5, 6, 7, 8]), sys 4 (.replyRecv [5, 0] []),
    sys 1 (.call [7] []), .tick 50, sys 1 (.call [7] [1]), sys 4 (.replyRecv [5, 0] []),
    sys 1 (.call [7] []), .tick 949, sys 1 (.call [7] [1]), .tick 1, sys 1 (.call [7] [1]),
    sys 4 (.replyRecv [5, 0] [2]), .tick 1000, sys 1 (.call [7] [1, 2, 3])]),
  -- A budget of 200 admits exactly two calls of 100 only at the boundary.
  (0, [sys 2 (.recv [0]), sys 5 (.call [0] [1, 2, 3, 4, 5]), sys 2 (.replyRecv [0] []),
    sys 5 (.call [0] [1, 2, 3, 4, 5]), sys 2 (.reply []), sys 2 (.recv [0]), sys 1 (.call [0] [])]),
  -- A receiver that still holds a donated context is busy; an active one is no server.
  (0, [sys 2 (.recv [0]), sys 1 (.call [0] []), sys 2 (.recv [0]), sys 5 (.call [0] []),
    sys 5 (.send [0] [3]), sys 5 (.recv [0]), sys 3 (.call [0] [])]),
  (0, [sys 5 (.recv [0]), sys 1 (.call [0] []), sys 1 (.send [0] [1, 2])]),
  -- Send queues, FIFO order, and a call against a send queue.
  (0, [sys 1 (.send [0] [1, 2, 3]), sys 5 (.send [0] [4]), sys 3 (.send [0] []),
    sys 2 (.recv [0]), sys 1 (.call [0] []), sys 2 (.recv [0]), sys 2 (.recv [0]),
    sys 1 (.send [0] [9])]),
  -- The bound notification: latched before a receive, waking one, and leaving
  -- the other receivers queued in order.
  (0, [sys 1 (.signal [1]), sys 4 (.signal [5, 1]), sys 2 (.recv [0]), sys 2 (.recv [0]),
    sys 5 (.recv [0]), sys 1 (.recv [6]), sys 4 (.signal [5, 1]), sys 2 (.recv [0]),
    sys 5 (.send [0] []), sys 4 (.signal [5, 1]), sys 4 (.send [5, 0] [])]),
  (0, [sys 5 (.recv [0]), sys 2 (.recv [0]), sys 1 (.recv [6]), sys 4 (.signal [5, 1]),
    sys 2 (.recv [0]), sys 4 (.signal [5, 1]), sys 2 (.wait [1]), sys 4 (.signal [5, 1]),
    sys 4 (.signal [5, 1]), sys 4 (.wait [5, 1]), sys 4 (.wait [5, 1]), sys 5 (.signal [1])]),
  (0, [sys 5 (.recv [0]), sys 2 (.recv [0]), sys 4 (.signal [5, 1]), sys 1 (.recv [6]),
    sys 3 (.recv [0]), sys 5 (.signal [1])]),
  -- Waiters before the bound receiver, and accumulation with a repeated bit.
  (0, [sys 2 (.recv [0]), sys 4 (.wait [5, 1]), sys 5 (.wait [1]), sys 1 (.signal [1]),
    sys 1 (.signal [1]), sys 1 (.signal [1]), sys 1 (.signal [1]), sys 4 (.signal [5, 1]),
    sys 1 (.signal [1]), sys 5 (.signal [1]), sys 5 (.wait [1])]),
  -- Minting: attenuation, badge fixed once, depth, occupied slot, no grant.
  (0, [sys 1 (.mint [7] 9 5 1), sys 1 (.mint [9] 10 6 15), sys 1 (.mint [7] 10 7 4),
    sys 1 (.mint [10] 11 8 7), sys 1 (.mint [7] 12 0 7), sys 1 (.mint [12] 13 9 7),
    sys 1 (.mint [13] 14 1 7), sys 1 (.mint [14] 15 1 7), sys 1 (.mint [7] 9 1 1),
    sys 1 (.mint [0] 15 99 3), sys 1 (.mint [15] 11 0 1), sys 1 (.mint [4] 11 0 1),
    sys 4 (.recv [5, 0]), sys 1 (.send [13] [1]), sys 4 (.recv [5, 0]), sys 1 (.send [9] [2])]),
  -- Revocation: descendants and co-holders die, the revoked slot goes on.
  (0, [sys 1 (.mint [7] 9 5 7), sys 1 (.mint [9] 10 0 7), sys 1 (.mint [0] 11 0 7),
    sys 1 (.revoke 9), sys 4 (.recv [5, 0]), sys 1 (.send [10] [1]), sys 1 (.send [9] [2]),
    sys 1 (.mint [9] 12 0 7), sys 1 (.revoke 7), sys 1 (.send [12] []), sys 1 (.send [9] []),
    sys 1 (.revoke 9), sys 1 (.revoke 0), sys 2 (.recv [0]), sys 1 (.send [3, 7, 3, 2] [3]),
    sys 1 (.send [11] [3]), sys 1 (.send [0] [4]), sys 1 (.revoke 13), sys 1 (.revoke 3),
    sys 1 (.revoke 5), sys 4 (.revoke 1), sys 4 (.signal [5, 1])]),
  -- Every kind of object, a nested region, and running out of it.
  (0, [sys 1 (.retype [2] .untyped 256 9), sys 1 (.retype [9] .endpoint 0 10),
    sys 1 (.retype [9] .notification 0 11), sys 1 (.retype [9] .untyped 128 12),
    sys 1 (.retype [12] .endpoint 0 13), sys 1 (.retype [12] .cnode 0 14),
    sys 1 (.retype [9] .endpoint 0 14), sys 1 (.retype [2] .cnode 0 14),
    sys 1 (.retype [2] .cnode 0 15), sys 1 (.retype [2] .untyped 0 15),
    sys 1 (.retype [0] .endpoint 0 15), sys 1 (.retype [2] .untyped 2817 15),
    sys 1 (.retype [2] .untyped 2816 15), sys 1 (.send [14, 0] []), sys 1 (.signal [11]),
    sys 1 (.wait [11])]),
  -- Revoking a region deletes below it only, wakes the sleepers, frees memory.
  (0, [sys 1 (.retype [2] .untyped 256 9), sys 1 (.retype [9] .endpoint 0 10),
    sys 1 (.retype [9] .notification 0 11), sys 1 (.retype [2] .endpoint 0 12),
    sys 1 (.retype [9] .untyped 64 13), sys 1 (.retype [13] .endpoint 0 14),
    sys 6 (.wait [11]), sys 1 (.revoke 9), sys 6 (.recv [10]), sys 6 (.recv [12]),
    sys 1 (.revoke 9), sys 1 (.revoke 2), sys 6 (.send [0] [1]), sys 6 (.call [0] [])]),
  (0, [sys 1 (.retype [2] .endpoint 0 9), sys 6 (.send [9] [1]), sys 1 (.send [9] [2]),
    sys 5 (.recv [0]), sys 6 (.recv [9])]),
  (0, [sys 1 (.retype [2] .endpoint 0 9), sys 6 (.send [9] [1]), sys 1 (.revoke 2),
    sys 6 (.call [7] [])]),
  (0, [sys 1 (.retype [2] .untyped 256 9), sys 1 (.retype [9] .endpoint 0 10),
    sys 1 (.retype [9] .notification 0 11), sys 1 (.retype [2] .endpoint 0 12),
    sys 1 (.retype [9] .untyped 64 13), sys 1 (.retype [13] .endpoint 0 14),
    sys 1 (.revoke 9), sys 1 (.send [10] []), sys 1 (.signal [11]), sys 1 (.retype [13] .endpoint 0 15),
    sys 1 (.retype [9] .untyped 256 15), sys 1 (.revoke 2), sys 1 (.retype [9] .endpoint 0 15),
    sys 1 (.send [12] []), sys 1 (.revoke 2)]),
  (0, [sys 1 (.mint [2] 9 0 4), sys 1 (.revoke 9), sys 1 (.retype [9] .endpoint 0 10),
    sys 1 (.mint [2] 11 0 8), sys 1 (.retype [11] .endpoint 0 10), sys 1 (.revoke 11),
    sys 1 (.retype [2] .untyped 4096 12)]),
  -- A region filled to its last byte, an empty size, and a capability of the
  -- wrong kind that carries every right.
  (0, [sys 1 (.retype [2] .untyped 256 9), sys 1 (.retype [9] .endpoint 0 10),
    sys 1 (.retype [9] .untyped 193 11), sys 1 (.retype [9] .untyped 0 11),
    sys 1 (.retype [10] .endpoint 0 11), sys 1 (.retype [9] .untyped 192 11),
    sys 1 (.retype [9] .untyped 1 12)]),
  -- A deleted capability node.
  (0, [sys 1 (.retype [2] .untyped 2048 9), sys 1 (.retype [9] .cnode 0 10), sys 1 (.revoke 9),
    sys 1 (.send [10, 0] []), sys 1 (.revoke 10)]),
  -- A passive thread that is sending, not receiving, is not a server.
  (0, [sys 2 (.send [2] [4]), sys 1 (.call [7] [1]), sys 4 (.recv [5, 0])]),
  -- A reply to another thread leaves the parked guest parked.
  (1, [sys 2 (.recv [0]), sys 4 (.recv [5, 0]), .vmExit 5 ⟨1, 2, 3, 4⟩, sys 1 (.call [7] [1]),
    sys 4 (.reply [2]), sys 2 (.reply [])]),
  -- The guest: trap, resume on the reply, FPU ownership, and each refusal.
  (1, [sys 2 (.recv [0]), sys 1 (.call [0] []), .vmExit 1 ⟨1, 2, 3, 4⟩, .vmExit 0 ⟨1, 2, 3, 4⟩,
    .vmExit 5 ⟨1, 2, 3, 4⟩, .vmExit 5 ⟨1, 2, 3, 4⟩, .useFpu 5, .useFpu 2, sys 2 (.replyRecv [0] [9]),
    .vmExit 5 ⟨5, 6, 7, 8⟩, sys 2 (.reply [])]),
  (1, [.vmExit 5 ⟨1, 2, 3, 4⟩, sys 5 (.recv [0]), .vmExit 5 ⟨1, 2, 3, 4⟩]),
  (0, [sys 2 (.recv [0]), .vmExit 5 ⟨1, 2, 3, 4⟩, .useFpu 1, .useFpu 0, .useFpu 2]),
  (3, [sys 2 (.recv [0]), .vmExit 5 ⟨1, 2, 3, 4⟩]),
  (4, [.useFpu 1]),
  (9, [sys 2 (.recv [0]), .vmExit 5 ⟨1, 2, 3, 4⟩])]

def row (emit : List Nat → List Nat → IO Unit) (variant : Nat) (events : List KernelEvent) :
    IO Unit :=
  emit (variant :: events.flatMap encode) (observe variant events)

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

def random (r : Rng) : Nat × List KernelEvent × Rng := Id.run do
  let (v, r) := r.nextU64
  let mut rng := r
  let mut events := #[]
  for _ in List.range 24 do
    let (e, next) := randomEvent rng
    rng := next
    events := events.push e
  return (if v.toNat % 4 = 0 then v.toNat / 4 % 16 else 0, events.toList, rng)

end Aurora.Testing.ChameleanGen.KernelScript
end
