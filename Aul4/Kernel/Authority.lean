module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aul4.Kernel.Preservation

/-!
# Authority

What a thread can do is bounded by what its own capability space resolves.

* `lookup_failure_unchanged`: a call whose lookup fails returns the state it
  was given. `empty_cspace_powerless` applies it to a thread with no capability.
* `send_without_capability`, `call_without_capability`: a thread with no send
  capability to an endpoint cannot change that endpoint, whatever pointer and
  message it supplies.
* `no_capability_amplification`: every capability stored after a system call was
  already there, or was minted from one the caller resolves with the grant right
  (same object, membrane no more permissive), or is the original capability to
  an object carved from an untyped region the caller holds with the manage
  right, or is the caller's own revoked slot at its next generation.
* `revoke_ends_derived`: after revoking a capability, no lookup by any thread
  returns that derivation epoch or one minted below it.
* `revoke_ends_derived_run`: the same after any further run of the kernel, and
  for capabilities minted during that run.
* `revoke_untyped_iff`, `translate_outside_untyped`: the reclamation gate, and
  the separation of mapped pages from kernel objects.
* `revoke_untyped_deletes`: after revoking a region, every object carved below
  it is gone from the stores and from the allocation table.
-/

public section
namespace Aul4

open Aurora.Core.Umem (Nib)
open Aurora.OS (CapNode16 CapTarget CapResolveResult SpaceBankTable SpaceBankEntry MembranePolicy
  DerivedCapEpoch EpochArena EpochSlot)
open Aurora.Prelude (Hash256)

/-! ### Lookup failure -/

/-- The capability lookup a system call begins with finds nothing usable. -/
@[expose] def lookupFails (s : KernelState) (t : ThreadId) (tcb : Tcb) : Syscall → Prop
  | .send cptr _ => s.lookupObj t cptr .endpoint rightSend = none
  | .recv cptr => s.lookupObj t cptr .endpoint rightRecv = none
  | .call cptr _ => s.lookupObj t cptr .endpoint rightSend = none
  | .reply _ => False
  | .replyRecv _ _ => False
  | .signal cptr => s.lookupObj t cptr .notification rightSend = none
  | .wait cptr => s.lookupObj t cptr .notification rightRecv = none
  | .retype untyped _ _ _ => s.lookupObj t untyped .untyped rightManage = none
  | .mint src _ _ _ => s.lookupCap t src = none
  | .revoke slot => ∀ node, s.cnodes tcb.cspaceRoot = some node →
      s.lookupCap t (node.guardPrefix ++ [slot]) = none

/-- **Lookup failure is an error with the state unchanged.** -/
theorem lookup_failure_unchanged {s : KernelState} {t : ThreadId} {tcb : Tcb} (call : Syscall)
    (h : lookupFails s t tcb call) : sysDispatch s t tcb call = (s, .error .invalidCap) := by
  cases call with
  | send cptr msg =>
    have h' : s.lookupObj t cptr .endpoint rightSend = none := h
    show sysSend s t cptr msg = _
    unfold sysSend
    rw [h']
  | recv cptr =>
    have h' : s.lookupObj t cptr .endpoint rightRecv = none := h
    show sysRecv s t tcb cptr = _
    unfold sysRecv
    rw [h']
  | call cptr msg =>
    have h' : s.lookupObj t cptr .endpoint rightSend = none := h
    show sysCall s t tcb false cptr msg = _
    unfold sysCall
    rw [h']
  | reply msg => exact absurd h id
  | replyRecv cptr msg => exact absurd h id
  | signal cptr =>
    have h' : s.lookupObj t cptr .notification rightSend = none := h
    show sysSignal s t cptr = _
    unfold sysSignal
    rw [h']
  | wait cptr =>
    have h' : s.lookupObj t cptr .notification rightRecv = none := h
    show sysWait s t cptr = _
    unfold sysWait
    rw [h']
  | retype untyped kind size dest =>
    have h' : s.lookupObj t untyped .untyped rightManage = none := h
    show sysRetype s t tcb untyped kind size dest = _
    unfold sysRetype
    rw [h']
  | mint src dest badge rights =>
    have h' : s.lookupCap t src = none := h
    show sysMint s t tcb src dest badge rights = _
    unfold sysMint
    rw [h']
  | revoke slot =>
    have h' : ∀ node, s.cnodes tcb.cspaceRoot = some node →
        s.lookupCap t (node.guardPrefix ++ [slot]) = none := h
    show sysRevoke s t tcb slot = _
    unfold sysRevoke
    split
    · rfl
    · rename_i node hnode
      rw [h' node hnode]

/-- An empty root node resolves no pointer. -/
theorem lookupCap_empty {s : KernelState} {t : ThreadId} {tcb : Tcb} {node : CapNode16}
    (ht : s.tcbs t = some tcb) (hn : s.cnodes tcb.cspaceRoot = some node)
    (empty : ∀ i, node.slots i = .empty) (cptr : List Nib) : s.lookupCap t cptr = none := by
  have res : ∀ vk id w rest m e, Aurora.OS.resolveCap s.banks s.cnodes rootMembrane cspaceHops
      tcb.cspaceRoot cptr ≠ .endpoint vk id w rest m e := by
    intro vk id w rest m e
    unfold Aurora.OS.resolveCap cspaceHops Aurora.OS.resolveCapAux
    rw [hn]
    dsimp only
    split
    · intro h; cases h
    · split
      · intro h; cases h
      · intro h; cases h
      · rw [empty]
        intro h; cases h
  unfold KernelState.lookupCap
  rw [ht]
  dsimp only
  split
  · rename_i h
    exact absurd h (res _ _ _ _ _ _)
  · rfl

/-- **Nothing to name, nothing done.** A thread whose root node is empty gets
`invalidCap` and an unchanged state from every system call that names an
object, whatever pointers it guesses. Only the two reply calls name none. -/
theorem empty_cspace_powerless {s : KernelState} {t : ThreadId} {tcb : Tcb} {node : CapNode16}
    (ht : s.tcbs t = some tcb) (hn : s.cnodes tcb.cspaceRoot = some node)
    (empty : ∀ i, node.slots i = .empty) (call : Syscall)
    (names : ∀ cptr msg, call ≠ .reply msg ∧ call ≠ .replyRecv cptr msg) :
    sysDispatch s t tcb call = (s, .error .invalidCap) := by
  have cap := lookupCap_empty ht hn empty
  have obj : ∀ cptr kind need, s.lookupObj t cptr kind need = none := by
    intro cptr kind need
    unfold KernelState.lookupObj
    rw [cap]
  apply lookup_failure_unchanged
  cases call with
  | reply msg => exact absurd rfl (names [] msg).1
  | replyRecv cptr msg => exact absurd rfl (names cptr msg).2
  | mint src _ _ _ => exact cap src
  | revoke slot => exact fun _ _ => cap _
  | _ => exact obj _ _ _

/-! ### A thread without a capability to an endpoint cannot change it -/

theorem sysSend_confined (s : KernelState) (t : ThreadId) (e : ObjId)
    (noCap : ∀ cptr cap, s.lookupObj t cptr .endpoint rightSend = some cap → cap.obj ≠ e)
    (cptr : List Nib) (msg : List UInt64) : (sysSend s t cptr msg).1.eps e = s.eps e := by
  unfold sysSend
  split
  · rfl
  · rename_i cap hcap
    have ne : e ≠ cap.obj := Ne.symm (noCap cptr cap hcap)
    split
    · rfl
    · split
      · exact upd_other _ _ _ _ ne
      · exact upd_other _ _ _ _ ne

theorem sysCall_confined (s : KernelState) (t : ThreadId) (tcb : Tcb) (exit : Bool) (e : ObjId)
    (noCap : ∀ cptr cap, s.lookupObj t cptr .endpoint rightSend = some cap → cap.obj ≠ e)
    (cptr : List Nib) (msg : List UInt64) :
    (sysCall s t tcb exit cptr msg).1.eps e = s.eps e := by
  unfold sysCall
  split
  · rfl
  · rename_i cap hcap
    have ne : e ≠ cap.obj := Ne.symm (noCap cptr cap hcap)
    repeat' (first | rfl | exact upd_other _ _ _ _ ne | split)

/-- **Send needs a capability.** If no capability pointer resolves, in thread
`t`'s own capability space, to a send capability for endpoint `e`, then a Send
by `t` with any pointer and any message leaves endpoint `e` exactly as it was. -/
theorem send_without_capability (s : KernelState) (t : ThreadId) (e : ObjId)
    (noCap : ∀ cptr cap, s.lookupObj t cptr .endpoint rightSend = some cap → cap.obj ≠ e)
    (cptr : List Nib) (msg : List UInt64) :
    (kernelStep s (.syscall t (.send cptr msg))).1.eps e = s.eps e := by
  rw [kernelStep]
  split
  · rfl
  · split
    · exact sysSend_confined s t e noCap cptr msg
    · rfl

/-- The same for Call. -/
theorem call_without_capability (s : KernelState) (t : ThreadId) (e : ObjId)
    (noCap : ∀ cptr cap, s.lookupObj t cptr .endpoint rightSend = some cap → cap.obj ≠ e)
    (cptr : List Nib) (msg : List UInt64) :
    (kernelStep s (.syscall t (.call cptr msg))).1.eps e = s.eps e := by
  rw [kernelStep]
  split
  · rfl
  · split
    · exact sysCall_confined s t _ false e noCap cptr msg
    · rfl

/-! ### No capability amplification -/

theorem sysSend_cnodes (s : KernelState) (t : ThreadId) (cptr : List Nib) (msg : List UInt64) :
    (sysSend s t cptr msg).1.cnodes = s.cnodes := by
  unfold sysSend
  repeat' (first | rfl | split)

theorem sysRecv_cnodes (s : KernelState) (t : ThreadId) (tcb : Tcb) (cptr : List Nib) :
    (sysRecv s t tcb cptr).1.cnodes = s.cnodes := by
  unfold sysRecv
  repeat' (first | rfl | split)

theorem sysCall_cnodes (s : KernelState) (t : ThreadId) (tcb : Tcb) (exit : Bool)
    (cptr : List Nib) (msg : List UInt64) : (sysCall s t tcb exit cptr msg).1.cnodes = s.cnodes := by
  unfold sysCall
  repeat' (first | rfl | split)

theorem sysReply_cnodes (s : KernelState) (t : ThreadId) (tcb : Tcb) (msg : List UInt64) :
    (sysReply s t tcb msg).1.cnodes = s.cnodes := by
  unfold sysReply
  repeat' (first | rfl | split)

theorem sysSignal_cnodes (s : KernelState) (t : ThreadId) (cptr : List Nib) :
    (sysSignal s t cptr).1.cnodes = s.cnodes := by
  unfold sysSignal
  dsimp only
  repeat' (first | rfl | split)

theorem sysWait_cnodes (s : KernelState) (t : ThreadId) (cptr : List Nib) :
    (sysWait s t cptr).1.cnodes = s.cnodes := by
  unfold sysWait
  repeat' (first | rfl | split)

/-- How a capability can come to be stored in slot `i` of node `n` after a
system call by thread `t`. -/
inductive CapOrigin (s : KernelState) (t : ThreadId) (n : ObjId) (i : Nib) (c : CapTarget) : Prop where
  | kept (node : CapNode16) (h : s.cnodes n = some node) (same : c = node.slots i)
  | empty (h : c = .empty)
  | minted (src : List Nib) (cap : ResolvedCap) (found : s.lookupCap t src = some cap)
      (grant : grants cap.membrane rightGrant = true)
      (w : Nat) (m : MembranePolicy) (e : DerivedCapEpoch)
      (shape : c = .cellEndpoint cap.vk cap.obj w m e)
      (weaker : ∀ tag rights wcet isWrite, m.allows tag rights wcet isWrite = true →
        cap.membrane.allows tag rights wcet isWrite = true)
  | retyped (untyped : List Nib) (cap : ResolvedCap)
      (held : s.lookupObj t untyped .untyped rightManage = some cap)
      (kind : ObjKind) (e : DerivedCapEpoch) (shape : c = originalCap kind s.nextObj e)
  | rearmed (node : CapNode16) (h : s.cnodes n = some node) (vk : Hash256) (id w : Nat)
      (m : MembranePolicy) (e : DerivedCapEpoch)
      (old : node.slots i = .cellEndpoint vk id w m e)
      (shape : c = .cellEndpoint vk id w m ⟨e.slotIdx, e.mintedGen + 1⟩)

/-- **No capability amplification.** The adversary is one thread choosing the
system call and all of its arguments. Whatever it chooses, each capability
stored anywhere afterwards has one of the five origins of `CapOrigin`. -/
theorem no_capability_amplification (s : KernelState) (t : ThreadId) (tcb : Tcb)
    (call : Syscall) (n : ObjId) (node' : CapNode16) (i : Nib)
    (h : (sysDispatch s t tcb call).1.cnodes n = some node') :
    CapOrigin s t n i (node'.slots i) := by
  cases call with
  | send cptr msg =>
    have h' : (sysSend s t cptr msg).1.cnodes n = some node' := h
    rw [sysSend_cnodes] at h'
    exact .kept node' h' rfl
  | recv cptr =>
    have h' : (sysRecv s t tcb cptr).1.cnodes n = some node' := h
    rw [sysRecv_cnodes] at h'
    exact .kept node' h' rfl
  | call cptr msg =>
    have h' : (sysCall s t tcb false cptr msg).1.cnodes n = some node' := h
    rw [sysCall_cnodes] at h'
    exact .kept node' h' rfl
  | reply msg =>
    have h' : (sysReply s t tcb msg).1.cnodes n = some node' := h
    rw [sysReply_cnodes] at h'
    exact .kept node' h' rfl
  | signal cptr =>
    have h' : (sysSignal s t cptr).1.cnodes n = some node' := h
    rw [sysSignal_cnodes] at h'
    exact .kept node' h' rfl
  | wait cptr =>
    have h' : (sysWait s t cptr).1.cnodes n = some node' := h
    rw [sysWait_cnodes] at h'
    exact .kept node' h' rfl
  | replyRecv cptr msg =>
    have same : (sysDispatch s t tcb (.replyRecv cptr msg)).1.cnodes = s.cnodes := by
      have h1 := sysReply_cnodes s t tcb msg
      rw [sysDispatch]
      generalize sysReply s t tcb msg = res at h1 ⊢
      rcases res with ⟨s1, r⟩
      cases r with
      | replied caller words =>
        dsimp only
        split
        · split
          · exact (sysRecv_cnodes _ _ _ _).trans h1
          · exact h1
        · exact h1
      | done => exact h1
      | blocked => exact h1
      | delivered _ _ _ => exact h1
      | received _ _ => exact h1
      | retyped _ => exact h1
      | platform _ => exact h1
      | translated _ => exact h1
      | error _ => exact h1
    rw [same] at h
    exact .kept node' h rfl
  | retype untyped kind size dest =>
    have h' : (sysRetype s t tcb untyped kind size dest).1.cnodes n = some node' := h
    unfold sysRetype at h'
    split at h'
    · exact .kept node' h' rfl
    · rename_i cap hcap
      split at h'
      · exact .kept node' h' rfl
      · rename_i node hnode
        split at h'
        · split at h'
          · exact .kept node' h' rfl
          · have hn' : (if kind = .cnode then
                upd (upd s.cnodes tcb.cspaceRoot
                    (setSlot node dest (originalCap kind s.nextObj ⟨s.nextEpoch, 0⟩)))
                  s.nextObj ⟨[], cap.obj, s.bankGen cap.obj, fun _ => .empty⟩
              else upd s.cnodes tcb.cspaceRoot
                (setSlot node dest (originalCap kind s.nextObj ⟨s.nextEpoch, 0⟩))) n =
                some node' := h'
            have atRoot : n = tcb.cspaceRoot →
                node' = setSlot node dest (originalCap kind s.nextObj ⟨s.nextEpoch, 0⟩) →
                CapOrigin s t n i (node'.slots i) := by
              intro isRoot shape
              rw [shape]
              show CapOrigin s t n i (if i = dest then originalCap kind s.nextObj ⟨s.nextEpoch, 0⟩
                else node.slots i)
              by_cases e1 : i = dest
              · rw [ite_eq_left e1]
                exact .retyped untyped cap hcap kind _ rfl
              · rw [ite_eq_right e1]
                exact .kept node (isRoot ▸ hnode) rfl
            split at hn'
            · rcases upd_cases hn' with ⟨_, isNew⟩ | ⟨_, rest⟩
              · rw [isNew]
                exact .empty rfl
              · rcases upd_cases rest with ⟨isRoot, shape⟩ | ⟨_, old⟩
                · exact atRoot isRoot shape
                · exact .kept node' old rfl
            · rcases upd_cases hn' with ⟨isRoot, shape⟩ | ⟨_, old⟩
              · exact atRoot isRoot shape
              · exact .kept node' old rfl
        · exact .kept node' h' rfl
  | mint src dest badge rights =>
    have h' : (sysMint s t tcb src dest badge rights).1.cnodes n = some node' := h
    unfold sysMint at h'
    split at h'
    · exact .kept node' h' rfl
    · rename_i cap hcap
      split at h'
      · exact .kept node' h' rfl
      · rename_i node hnode
        split at h'
        · rename_i grant
          split at h'
          · split at h'
            · exact .kept node' h' rfl
            · rename_i arena child _
              have hn' : upd s.cnodes tcb.cspaceRoot (setSlot node dest
                  (.cellEndpoint cap.vk cap.obj 0
                    (cap.membrane.compose
                      ⟨BitVec.allOnes 64, rights, cap.membrane.maxCallWcet, false⟩) child)) n =
                  some node' := h'
              rcases upd_cases hn' with ⟨isRoot, shape⟩ | ⟨_, old⟩
              · rw [shape]
                show CapOrigin s t n i (if i = dest then
                  CapTarget.cellEndpoint cap.vk cap.obj 0
                    (cap.membrane.compose
                      ⟨BitVec.allOnes 64, rights, cap.membrane.maxCallWcet, false⟩) child
                  else node.slots i)
                by_cases e1 : i = dest
                · rw [ite_eq_left e1]
                  exact .minted src cap hcap grant 0 _ child rfl (fun tag r w iw allow =>
                    (MembranePolicy.compose_attenuates cap.membrane _ tag r w iw allow).1)
                · rw [ite_eq_right e1]
                  exact .kept node (isRoot ▸ hnode) rfl
              · exact .kept node' old rfl
          · exact .kept node' h' rfl
        · exact .kept node' h' rfl
  | revoke slot =>
    have h' : (sysRevoke s t tcb slot).1.cnodes n = some node' := h
    unfold sysRevoke at h'
    split at h'
    · exact .kept node' h' rfl
    · rename_i node hnode
      split at h'
      · exact .kept node' h' rfl
      · split at h'
        · split at h'
          · split at h'
            · exact .kept node' h' rfl
            · have hn' : (if n ∈ doomed s.alloc _ then none else s.cnodes n) = some node' := h'
              split at hn'
              · cases hn'
              · exact .kept node' hn' rfl
          · exact .kept node' h' rfl
        · split at h'
          · rename_i vk id w m e hslot
            split at h'
            · have hn' : upd s.cnodes tcb.cspaceRoot (setSlot node slot
                  (.cellEndpoint vk id w m ⟨e.slotIdx, e.mintedGen + 1⟩)) n = some node' := h'
              rcases upd_cases hn' with ⟨isRoot, shape⟩ | ⟨_, old⟩
              · rw [shape]
                show CapOrigin s t n i (if i = slot then
                  CapTarget.cellEndpoint vk id w m ⟨e.slotIdx, e.mintedGen + 1⟩
                  else node.slots i)
                by_cases e1 : i = slot
                · rw [ite_eq_left e1]
                  exact .rearmed node (isRoot ▸ hnode) vk id w m e (e1 ▸ hslot) rfl
                · rw [ite_eq_right e1]
                  exact .kept node (isRoot ▸ hnode) rfl
              · exact .kept node' old rfl
            · exact .kept node' h' rfl
          · exact .kept node' h' rfl

/-! ### Revocation -/

/-- Every capability a lookup returns is live in the derivation arena. -/
theorem KernelState.lookupCap_live {s : KernelState} {x : ThreadId} {cptr : List Nib}
    {got : ResolvedCap} (h : s.lookupCap x cptr = some got) :
    Aurora.OS.isEpochCapLive s.banks.epochs got.epoch = true := by
  unfold KernelState.lookupCap at h
  split at h
  · cases h
  · split at h
    · rename_i vk id w m e hres
      cases h
      exact Aurora.OS.resolveCapAux_endpoint_live _ _ _ _ _ _ hres
    · cases h

/-- **Capability revocation.** When `revoke` acts on a slot holding a capability
with derivation epoch `e` that is not an untyped capability, then afterwards no
lookup, by any thread through any pointer, returns a capability carrying `e` or
an epoch minted below `e`. The hypotheses are the step's own guards. -/
theorem revoke_ends_derived {s : KernelState} {t : ThreadId} {tcb : Tcb} {slot : Nib}
    {node : CapNode16} {cap : ResolvedCap} {vk : Hash256} {id w : Nat} {m : MembranePolicy}
    {e : DerivedCapEpoch}
    (hnode : s.cnodes tcb.cspaceRoot = some node)
    (hcap : s.lookupCap t (node.guardPrefix ++ [slot]) = some cap)
    (notUntyped : cap.vk ≠ kernelVk .untyped)
    (hslot : node.slots slot = .cellEndpoint vk id w m e)
    (live : Aurora.OS.isEpochCapLive s.banks.epochs e = true)
    (x : ThreadId) (cptr : List Nib) (got : ResolvedCap)
    (found : (sysRevoke s t tcb slot).1.lookupCap x cptr = some got) :
    got.epoch ≠ e ∧
      ¬ Aurora.OS.EpochParentPath s.banks.epochs got.epoch.slotIdx got.epoch.mintedGen
          e.slotIdx e.mintedGen := by
  have gotLive := KernelState.lookupCap_live found
  have arena : (sysRevoke s t tcb slot).1.banks.epochs =
      Aurora.OS.revokeEpochSlot s.banks.epochs e.slotIdx := by
    unfold sysRevoke
    rw [hnode]
    dsimp only
    rw [hcap]
    dsimp only
    rw [ite_eq_right notUntyped, hslot]
    dsimp only
    rw [ite_eq_left live]
  rw [arena] at gotLive
  obtain ⟨et, hTarget, hGen⟩ := Aurora.OS.isEpochCapLive_slot live
  obtain ⟨direct, below⟩ :=
    Aurora.OS.epochArena_revoke_o1_sound s.banks.epochs e.slotIdx e.mintedGen et hTarget hGen
  constructor
  · intro eq
    rw [eq] at gotLive
    rw [direct] at gotLive
    cases gotLive
  · intro path
    have dead := below got.epoch.slotIdx got.epoch.mintedGen path
    rw [dead] at gotLive
    cases gotLive

theorem sysDispatch_arena (s : KernelState) (t : ThreadId) (tcb : Tcb) (call : Syscall) :
    Aurora.OS.EpochArenaExtends s.banks.epochs (sysDispatch s t tcb call).1.banks.epochs := by
  have recv : ∀ (s : KernelState) (tcb : Tcb) (cptr : List Nib),
      (sysRecv s t tcb cptr).1.banks = s.banks := by
    intro s tcb cptr
    unfold sysRecv
    repeat' (first | rfl | split)
  have reply : ∀ msg, (sysReply s t tcb msg).1.banks = s.banks := by
    intro msg
    unfold sysReply
    repeat' (first | rfl | split)
  have same : ∀ s' : KernelState, s'.banks = s.banks →
      Aurora.OS.EpochArenaExtends s.banks.epochs s'.banks.epochs := by
    intro s' h
    rw [h]
    exact .refl _
  cases call with
  | send cptr msg =>
    apply same
    show (sysSend s t cptr msg).1.banks = _
    unfold sysSend
    repeat' (first | rfl | split)
  | recv cptr => exact same _ (recv s tcb cptr)
  | call cptr msg =>
    apply same
    show (sysCall s t tcb false cptr msg).1.banks = _
    unfold sysCall
    repeat' (first | rfl | split)
  | reply msg => exact same _ (reply msg)
  | replyRecv cptr msg =>
    apply same
    have h1 := reply msg
    rw [sysDispatch]
    generalize sysReply s t tcb msg = res at h1 ⊢
    rcases res with ⟨s1, r⟩
    cases r <;> try exact h1
    dsimp only
    split
    · split
      · exact (recv _ _ _).trans h1
      · exact h1
    · exact h1
  | signal cptr =>
    apply same
    show (sysSignal s t cptr).1.banks = _
    unfold sysSignal
    dsimp only
    repeat' (first | rfl | split)
  | wait cptr =>
    apply same
    show (sysWait s t cptr).1.banks = _
    unfold sysWait
    repeat' (first | rfl | split)
  | retype untyped kind size dest =>
    show Aurora.OS.EpochArenaExtends _ (sysRetype s t tcb untyped kind size dest).1.banks.epochs
    unfold sysRetype
    repeat' (first | exact .refl _ | exact Aurora.OS.mintRootEpoch_extends _ _ | split)
  | mint src dest badge rights =>
    show Aurora.OS.EpochArenaExtends _ (sysMint s t tcb src dest badge rights).1.banks.epochs
    unfold sysMint
    split
    · exact .refl _
    · split
      · exact .refl _
      · split
        · split
          · split
            · exact .refl _
            · rename_i minted
              exact Aurora.OS.mintDerivedCap_extends minted
          · exact .refl _
        · exact .refl _
  | revoke slot =>
    show Aurora.OS.EpochArenaExtends _ (sysRevoke s t tcb slot).1.banks.epochs
    unfold sysRevoke
    repeat' (first | exact .refl _ | exact Aurora.OS.revokeEpochSlot_extends _ _ | split)

/-- No kernel event rewrites a derivation slot's parent or lowers its generation. -/
theorem kernelStep_arena (s : KernelState) (e : KernelEvent) :
    Aurora.OS.EpochArenaExtends s.banks.epochs (kernelStep s e).1.banks.epochs := by
  cases e with
  | syscall t call =>
    rw [kernelStep]
    split
    · exact .refl _
    · split
      · exact sysDispatch_arena _ _ _ _
      · exact .refl _
  | vmExit t trap =>
    rw [kernelStep]
    unfold sysCall
    repeat' (first | exact .refl _ | split)
  | useFpu t =>
    rw [kernelStep]
    split <;> exact .refl _
  | tick dt => exact .refl _
  | platform a =>
    rw [kernelStep]
    split
    · split <;> exact .refl _
    · exact .refl _
  | walk t va access hart =>
    rw [kernelStep]
    repeat' (first | exact .refl _ | split)
  | armPte op =>
    rw [kernelStep]
    split <;> exact .refl _

theorem kernelRun_arena (s : KernelState) (es : List KernelEvent) :
    Aurora.OS.EpochArenaExtends s.banks.epochs (kernelRun s es).1.banks.epochs := by
  induction es generalizing s with
  | nil => exact .refl _
  | cons e es ih =>
    rw [kernelRun]
    exact (kernelStep_arena s e).trans (ih _)

/-- **Revocation lasts.** Thread `t` revokes a slot holding a capability with
derivation epoch `e` that is not an untyped capability. The adversary then
chooses every later event: any system calls by any threads, `t` included, guest
traps, ticks and platform actions, in any number. In the state it reaches, no
thread through any pointer resolves a capability that carries `e`, or one whose
derivation chain there passes through `e`. The chain is read in the final
state, so capabilities minted during the run are covered. -/
theorem revoke_ends_derived_run {s : KernelState} {t : ThreadId} {tcb : Tcb} {slot : Nib}
    {node : CapNode16} {cap : ResolvedCap} {vk : Hash256} {id w : Nat} {m : MembranePolicy}
    {e : DerivedCapEpoch}
    (hnode : s.cnodes tcb.cspaceRoot = some node)
    (hcap : s.lookupCap t (node.guardPrefix ++ [slot]) = some cap)
    (notUntyped : cap.vk ≠ kernelVk .untyped)
    (hslot : node.slots slot = .cellEndpoint vk id w m e)
    (live : Aurora.OS.isEpochCapLive s.banks.epochs e = true)
    (events : List KernelEvent) (x : ThreadId) (cptr : List Nib) (got : ResolvedCap)
    (found : (kernelRun (sysRevoke s t tcb slot).1 events).1.lookupCap x cptr = some got) :
    got.epoch ≠ e ∧
      ¬ Aurora.OS.EpochParentPath (kernelRun (sysRevoke s t tcb slot).1 events).1.banks.epochs
          got.epoch.slotIdx got.epoch.mintedGen e.slotIdx e.mintedGen := by
  have arena : (sysRevoke s t tcb slot).1.banks.epochs =
      Aurora.OS.revokeEpochSlot s.banks.epochs e.slotIdx := by
    unfold sysRevoke
    rw [hnode]
    dsimp only
    rw [hcap]
    dsimp only
    rw [ite_eq_right notUntyped, hslot]
    dsimp only
    rw [ite_eq_left live]
  obtain ⟨et, hTarget, hGen⟩ := Aurora.OS.isEpochCapLive_slot live
  have bumped : (sysRevoke s t tcb slot).1.banks.epochs.slots e.slotIdx =
      some { et with curGen := et.curGen + 1 } := by
    rw [arena]
    simp [Aurora.OS.revokeEpochSlot, hTarget]
  exact Aurora.OS.epochArena_dead_forever (kernelRun_arena _ events) bumped
    (hGen ▸ Nat.lt_succ_self _) (KernelState.lookupCap_live found)

/-- **Region revocation.** When `revoke` acts on an untyped capability, every
object carved below that region is gone from the object stores, and the
allocation table keeps exactly the entries whose path avoids the region. -/
theorem revoke_untyped_deletes {s : KernelState} {t : ThreadId} {tcb : Tcb} {slot : Nib}
    {node : CapNode16} {cap : ResolvedCap} {platform : PlatformState}
    (hnode : s.cnodes tcb.cspaceRoot = some node)
    (hcap : s.lookupCap t (node.guardPrefix ++ [slot]) = some cap)
    (isUntyped : cap.vk = kernelVk .untyped)
    (manage : grants cap.membrane rightManage = true)
    (gate : platformRevoke s.features s.platform = some platform) :
    (∀ d, d ∈ doomed s.alloc cap.obj →
      (sysRevoke s t tcb slot).1.eps d = none ∧ (sysRevoke s t tcb slot).1.ntfns d = none ∧
        (sysRevoke s t tcb slot).1.cnodes d = none) ∧
    (∀ c, c ∈ (sysRevoke s t tcb slot).1.alloc ↔ c ∈ s.alloc ∧ cap.obj ∉ c.path) := by
  have run : sysRevoke s t tcb slot =
      ({ s with
          root := (revokeRegion s.root s.alloc cap.obj).1
          alloc := (revokeRegion s.root s.alloc cap.obj).2
          platform := platform
          eps := fun i => if i ∈ doomed s.alloc cap.obj then none else s.eps i
          ntfns := fun i => if i ∈ doomed s.alloc cap.obj then none else s.ntfns i
          cnodes := fun i => if i ∈ doomed s.alloc cap.obj then none else s.cnodes i
          tcbs := fun i =>
            if i ∈ (doomed s.alloc cap.obj).flatMap fun i =>
                ((s.eps i).map (·.waiters)).getD [] ++ ((s.ntfns i).map (·.waitQueue)).getD []
            then (s.tcbs i).map (fun c => { c with wait := .ready })
            else s.tcbs i
          banks := Aurora.OS.reuseBank (Aurora.OS.revokeBank s.banks cap.obj) cap.obj },
        .done) := by
    unfold sysRevoke
    rw [hnode]
    dsimp only
    rw [hcap]
    dsimp only
    rw [ite_eq_left isUntyped, ite_eq_left manage, gate]
  rw [run]
  refine ⟨fun d hd => ⟨ite_eq_left hd, ite_eq_left hd, ite_eq_left hd⟩, fun c => ?_⟩
  exact revokeRegion_mem _ _ _ c

/-- **The reclamation gate.** Revoking a region succeeds exactly when every
running hart has acknowledged the published invalidation and every device
stream has drained. There is no other successful path through the call. -/
theorem revoke_untyped_iff {s : KernelState} {t : ThreadId} {tcb : Tcb} {slot : Nib}
    {node : CapNode16} {cap : ResolvedCap}
    (hnode : s.cnodes tcb.cspaceRoot = some node)
    (hcap : s.lookupCap t (node.guardPrefix ++ [slot]) = some cap)
    (isUntyped : cap.vk = kernelVk .untyped)
    (manage : grants cap.membrane rightManage = true) :
    (sysRevoke s t tcb slot).2 = .done ↔
      (s.features.smp = true → s.platform.smp.pending = true ∧
        ∀ h, (s.platform.smp.hart h).current = none ∨
          (s.platform.smp.hart h).seen = s.platform.smp.generation) ∧
      (s.features.iommu = true → ∀ i, (s.platform.iommu.port i).lease.isReleased = true) := by
  rw [← platformRevoke_iff]
  unfold sysRevoke
  rw [hnode]
  dsimp only
  rw [hcap]
  dsimp only
  rw [ite_eq_left isUntyped, ite_eq_left manage]
  cases platformRevoke s.features s.platform with
  | none => exact ⟨(fun h => by cases h), (fun h => by cases h)⟩
  | some p => exact ⟨fun _ => rfl, fun _ => rfl⟩

/-- **No mapping reaches a kernel object.** Whatever the page tables say, a
translation for any thread lands on a page outside the boot untyped region,
from which every kernel object is carved, before and after any revocation. -/
theorem translate_outside_untyped {s : KernelState} {tcb : Tcb} {va : Nat} {access : PageAccess}
    {pa : Nat} {pt : PageTranslation} (hit : s.translate tcb va access = some (pa, pt)) :
    pt.physPageBase + 4096 ≤ s.root.baseAddr ∨ s.root.limitAddr ≤ pt.physPageBase := by
  unfold KernelState.translate at hit
  split at hit
  · cases hit
  · exact of_decide_eq_true (Option.filter_eq_some_iff.mp hit).2

end Aul4
end
