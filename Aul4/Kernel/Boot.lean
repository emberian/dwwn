module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aul4.Kernel.Invariant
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

/-- Bank 0 owns the boot capability nodes and is never revoked. Bank 1 is the
boot untyped region; objects carved from it belong to it. -/
@[expose] def bootBanks : SpaceBankTable :=
  { maxDepth := 4
    entries := fun i =>
      if i = 0 ∨ i = 1 then some { parentBank := none, alive := true, quotaBytesRem := 0,
                                   quotaNodesRem := 0, depth := 0 }
      else none
    epochs := ⟨fun i => if i < 5 then some ⟨0, none, 0⟩ else none⟩ }

@[expose] def bootCap (kind : ObjKind) (obj : ObjId) (rights : BitVec 16) (slot : Nat) :
    CapTarget :=
  .cellEndpoint (kernelVk kind) obj 0 ⟨BitVec.allOnes 64, rights, 2 ^ 32, false⟩ ⟨slot, 0⟩

@[expose] def bootClientNode : CapNode16 :=
  { guardPrefix := [], bankId := 0, bankGen := 0
    slots := fun i =>
      if i = 0 then bootCap .endpoint 20 (rightSend ||| rightGrant) 0
      else if i = 1 then bootCap .notification 30 (rightSend ||| rightGrant) 1
      else if i = 2 then bootCap .untyped 1 (rightManage ||| rightGrant) 2
      else .empty }

@[expose] def bootServerNode : CapNode16 :=
  { guardPrefix := [], bankId := 0, bankGen := 0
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
      else if i = 12 then some { guardPrefix := [], bankId := 0, bankGen := 0,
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

/-- The boot configuration satisfies the whole-kernel invariant, so the
invariant is not vacuous and every run from boot keeps it. -/
theorem bootKernel_invariant : KernelInvariant bootKernel := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨⟨Nat.le_refl _, by decide, (fun _ h => by cases h), List.Pairwise.nil⟩, rfl,
      (fun _ h => by cases h), (fun _ h => by cases h), .nil, .nil, fun _ h => by cases h⟩
  · intro slot e p g hs hp
    have hs' : (if slot < 5 then some (⟨0, none, 0⟩ : Aurora.OS.EpochSlot) else none) = some e := hs
    split at hs'
    · cases hs'
      cases hp
    · cases hs'
  · intro n node i e hn he
    show (if e.slotIdx < 5 then some (⟨0, none, 0⟩ : Aurora.OS.EpochSlot) else none).isSome = true
    suffices lt : e.slotIdx < 5 by rw [ite_eq_left lt]; rfl
    have hn' : (if n = 10 then some bootClientNode
        else if n = 11 then some bootServerNode
        else if n = 12 then some { guardPrefix := [], bankId := 0, bankGen := 0,
                                   slots := fun _ => .empty }
        else none) = some node := hn
    split at hn'
    · cases hn'
      have he' : capEpoch (if i = 0 then bootCap .endpoint 20 (rightSend ||| rightGrant) 0
          else if i = 1 then bootCap .notification 30 (rightSend ||| rightGrant) 1
          else if i = 2 then bootCap .untyped 1 (rightManage ||| rightGrant) 2
          else .empty) = some e := he
      split at he'
      · have h2 : some (⟨0, 0⟩ : DerivedCapEpoch) = some e := he'
        cases h2
        decide
      · split at he'
        · have h2 : some (⟨1, 0⟩ : DerivedCapEpoch) = some e := he'
          cases h2
          decide
        · split at he'
          · have h2 : some (⟨2, 0⟩ : DerivedCapEpoch) = some e := he'
            cases h2
            decide
          · cases he'
    · split at hn'
      · cases hn'
        have he' : capEpoch (if i = 0 then bootCap .endpoint 20 rightRecv 3
            else if i = 1 then bootCap .notification 30 rightRecv 4
            else .empty) = some e := he
        split at he'
        · have h2 : some (⟨3, 0⟩ : DerivedCapEpoch) = some e := he'
          cases h2
          decide
        · split at he'
          · have h2 : some (⟨4, 0⟩ : DerivedCapEpoch) = some e := he'
            cases h2
            decide
          · cases he'
      · split at hn'
        · cases hn'
          cases he
        · cases hn'
  · intro e q h
    have h' : (if e = 20 then some (EndpointQueueState.recvQueue [2]) else none) = some q := h
    split at h'
    · rename_i eq
      cases h'
      rw [eq]
      refine ⟨(fun bad => by cases bad), by decide, ?_, (fun x hx => by cases hx)⟩
      intro x hx
      have hx' : x ∈ [2] := hx
      rw [List.mem_singleton.mp hx']
      rfl
    · cases h'
  · intro n o h
    have h' : (if n = 30 then some ({ ntfnId := 30, boundTcb := some 2 } : NotificationObj)
        else none) = some o := h
    split at h'
    · cases h'
      exact ⟨List.nodup_nil, fun x hx => by cases hx⟩
    · cases h'
  · intro sc so h
    have h' : (if sc = 40 then some (bootSched 40 1)
        else if sc = 41 then some (bootSched 41 3) else none) = some so := h
    split at h'
    · rename_i eq
      cases h'
      rw [eq]
      exact ⟨⟨rfl, ⟨by decide, by decide, by decide, by decide⟩, by decide, .base rfl⟩, rfl,
        (fun d hd => by cases hd), (fun id hid => by cases hid)⟩
    · split at h'
      · rename_i eq
        cases h'
        rw [eq]
        exact ⟨⟨rfl, ⟨by decide, by decide, by decide, by decide⟩, by decide, .base rfl⟩, rfl,
          (fun d hd => by cases hd), (fun id hid => by cases hid)⟩
      · cases h'
  · intro a b sa sb _ ha _ id hid
    have ha' : (if a = 40 then some (bootSched 40 1)
        else if a = 41 then some (bootSched 41 3) else none) = some sa := ha
    split at ha'
    · cases ha'
      cases hid
    · split at ha'
      · cases ha'
        cases hid
      · cases ha'
  · exact fun _ _ => rfl
  · intro i j ne t h
    change none = some t ∨ t ∈ ([] : List ThreadId) at h
    simp at h

end Aul4
end
