module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aul4.Kernel.Syscall
public import Aul4.Translation.Sv39ArchAndFixtures

/-!
# A boot configuration

Three threads. Thread 1 is a client holding send capabilities to one endpoint
and one notification and the boot untyped region. Thread 2 is a passive server
waiting on that endpoint, bound to the notification. Thread 3 runs on its own
scheduling context and holds no capability at all.
-/

public section
namespace Aul4

open Aurora.Core.Umem (Nib)
open Aurora.OS (CapNode16 CapTarget SpaceBankTable MembranePolicy DerivedCapEpoch EpochArena)

@[expose] def bootBanks : SpaceBankTable :=
  { maxDepth := 4
    entries := fun i =>
      if i = 1 then some { parentBank := none, alive := true, quotaBytesRem := 0,
                           quotaNodesRem := 0, depth := 0 }
      else none
    epochs := ⟨fun i => if i < 5 then some ⟨0, none, 0⟩ else none⟩ }

@[expose] def bootCap (kind : ObjKind) (obj : ObjId) (rights : BitVec 16) (slot : Nat) :
    CapTarget :=
  .cellEndpoint (kernelVk kind) obj 0 ⟨BitVec.allOnes 64, rights, 2 ^ 32, false⟩ ⟨slot, 0⟩

@[expose] def bootClientNode : CapNode16 :=
  { guardPrefix := [], bankId := 1, bankGen := 0
    slots := fun i =>
      if i = 0 then bootCap .endpoint 20 (rightSend ||| rightGrant) 0
      else if i = 1 then bootCap .notification 30 (rightSend ||| rightGrant) 1
      else if i = 2 then bootCap .untyped 1 (rightManage ||| rightGrant) 2
      else .empty }

@[expose] def bootServerNode : CapNode16 :=
  { guardPrefix := [], bankId := 1, bankGen := 0
    slots := fun i =>
      if i = 0 then bootCap .endpoint 20 rightRecv 3
      else if i = 1 then bootCap .notification 30 rightRecv 4
      else .empty }

@[expose] def bootSched (id : Nat) (owner : ThreadId) : SchedObj :=
  ⟨⟨id, ⟨1000, 10000, 4, [⟨1000, 0⟩], 0⟩, owner, [], .linExact⟩, []⟩

@[expose] def bootKernel : KernelState :=
  { tcbs := fun i =>
      if i = 1 then some { cspaceRoot := 10, passive := false, curSc := some 40 }
      else if i = 2 then some { cspaceRoot := 11, passive := true, wait := .recv 20,
                                boundNtfn := some 30 }
      else if i = 3 then some { cspaceRoot := 12, passive := false, curSc := some 41 }
      else none
    eps := fun i => if i = 20 then some (.recvQueue [2]) else none
    ntfns := fun i => if i = 30 then some { ntfnId := 30, boundTcb := some 2 } else none
    scheds := fun i =>
      if i = 40 then some (bootSched 40 1)
      else if i = 41 then some (bootSched 41 3)
      else none
    cnodes := fun i =>
      if i = 10 then some bootClientNode
      else if i = 11 then some bootServerNode
      else if i = 12 then some { guardPrefix := [], bankId := 1, bankGen := 0,
                                 slots := fun _ => .empty }
      else none
    root := ⟨1, 0x100000, 0x140000, 0x100000, []⟩
    alloc := []
    banks := bootBanks
    badges := fun i => if i = 0 then 42 else if i = 1 then 4 else 0
    replies := fun _ => none
    nextReply := 0
    nextObj := 100
    nextEpoch := 5
    now := 0
    mem := sampleTwoStageMem
    spaces := fun asid vmid => if asid = 0 ∧ vmid = 0 then some (0x20000, 0x10000) else none }

end Aul4
end
