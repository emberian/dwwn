module

public import Aurora.Core.SpatialPadCheck
public import Aurora.Core.SpatialIpc

/-! A checked interruptible IPC transfer over the spatial VC compiler. -/
public section
namespace Aurora.Core.Spatial
open Syntax Umem ArenaDecoder

@[expose] def ipcAllow (c : CapVal) := c.bankId == 0 && decide (u8And c.rightsBits 3 = 3)

@[expose] def dmaStop (s : MachineState) :=
  { s with regs := fun i => if i == 1 then 2 else s.regs i }

@[expose] def ipcDelivered (s : MachineState) :=
  { s with
    meter := s.meter - 2
    mem := fun sp a => if sp == 0 && decide (a.toNat = BitVec.toNat 8#64) then s.mem 0 0 else s.mem sp a }

@[expose] def ipcInterrupted (s : MachineState) := { s with meter := s.meter - 1 }

@[expose] def ipcReadObs : Obs := { StepObs.empty with memAccesses := [⟨0,0,8,false⟩] }
@[expose] def ipcCopyObs : Obs :=
  { StepObs.empty with memAccesses := [⟨0,0,8,false⟩,⟨0,8,8,true⟩] }

/-- Full result and observation, including the receiver write, the exact
charge, all other memory, and the lease status on each branch. -/
@[expose] def IpcSpec (c : CapVal) (g : BitVec 64) (irq : Bool)
    (s : MachineState) (z : Outcome (BitVec 64)) (obs : Obs) : Prop :=
  if ipcAllow c then
    if s.regs 0 = g ∧ s.regs 1 = 1 then
      if irq then z = .ok 2 (dmaStop (ipcInterrupted s)) ∧ obs = ipcReadObs
      else z = .ok 1 (dmaStop (ipcDelivered s)) ∧ obs = ipcCopyObs
    else z = .ok 0 s ∧ obs = .empty
  else z = .trapped .capFault s ∧ obs = .empty

@[expose] def ipcQueued (g : Nat) :=
  layout (.exclLeaf (.soonSlot 0 g)) (.exclLeaf (.rwTwistPage 0)) .hole

@[expose] def ipcParked (g : Nat) :=
  layout (.exclLeaf (.parkedSlot 0 g)) (.exclLeaf (.rwTwistPage 0)) .hole

@[expose] def ipcEntry (g : Nat) :=
  replaceLeaf (slotPath 0) (.soonSlot 0 g) (ipcTotal g)

theorem ipc_queued_split (g : Nat) : viewOp (ipcQueued g) ipcFrame = some (ipcEntry g) := by
  have h := replace_split (p := slotPath 0) (old := .inFlightLease 0 g)
    (k := .soonSlot 0 g) (ipc_split g) rfl
  unfold ipcOwn at h
  rw [replace_layout] at h
  exact h

theorem ipc_queued_realized (s : MachineState) (g : Nat) (hg : (s.regs 0).toNat = g)
    (hs : s.regs 1 = 1) : concreteUmemHeapModel.realizes s (ipcEntry g) :=
  replace_models (p := slotPath 0) (old := .inFlightLease 0 g) (w := ipcTotal g)
    rfl _ (.soon 0 g hg hs) (fun q _ => ipc_realized s g hg hs q)

/-- Failed checks preserve the caller's ownership. A successful check moves
the slot into DMA escrow on both delivery and interruption. -/
@[expose] def ipcResultOwn (c : CapVal) (g : BitVec 64) (s : MachineState) (w : UmemView) :=
  if ipcAllow c then
    if s.regs 0 = g ∧ s.regs 1 = 1 then ipcOwn g.toNat else w
  else w

@[expose] def ipcContract (g : BitVec 64) : Contract concreteUmemHeapModel ipcScope where
  pre φ δ s w :=
    ∃ c irq, φ = ipcEnv c g irq ∧ δ = .nil ∧
      (ipcAllow c = true ∧ s.regs 0 = g ∧ s.regs 1 = 1 →
        w = ipcQueued g.toNat ∧ 2 ≤ s.meter)
  post φ _ s w z obs w' :=
    match (show PhiEnv IpcInputs from φ) with
    | .cons c (.cons gen (.cons irq .nil)) =>
      w' = ipcResultOwn c gen s w ∧ IpcSpec c gen irq s z obs
  live := by
    let c : CapVal := ⟨0,0,3,0,0⟩
    let s := { ipcInitial with regs := fun i => if i == 0 then g else ipcInitial.regs i }
    refine ⟨ipcEnv c g false,.nil,s,ipcQueued g.toNat,ipcFrame,ipcEntry g.toNat,
      ⟨c,false,rfl,rfl,fun _ => ⟨rfl,Nat.le_refl _⟩⟩,?_,ipc_queued_split _,ipc_queued_realized s _ rfl rfl⟩
    intro h
    have e := ipcFrame_nonempty
    rw [h] at e
    cases e

/-! Symbolic execution rules for proving the generated clauses one
constructor at a time. Keep the rest of the program opaque. -/
abbrev Ready {Φ : List (Ty stdAlgSig × SecrecyLabel)} {a : Ty stdAlgSig}
    (t : Term stdAlgSig Φ [] 0 0 a .pub) (φ : PhiEnv Φ)
    (s : MachineState) (w : UmemView) (Q : Post a.denote) :=
  Holds (compile t).vcs ⟨(φ,.nil),s,w,Q⟩

section
variable {Γ : List (Ty stdAlgSig × SecrecyLabel)}
  {x y : Ty stdAlgSig} {φ : PhiEnv Γ} {s : MachineState} {w : UmemView} {Q : Post y.denote}

theorem Ready.ret {e : Expr stdAlgSig Γ [] y .pub}
    (h : Q (.ok (evalExpr φ .nil e) s) .empty w) :
    Ready (.ret (Nat.le_refl _) e) φ s w Q := by
  rw [Ready, compile, pureResult, holds_single]
  exact h

theorem Ready.bind {t : Term stdAlgSig Γ [] 0 0 x .pub}
    {k : Term stdAlgSig ((x,.pub)::Γ) [] 0 0 y .pub}
    {after : UmemView} (safe : t.isIfcSafe = true)
    (flow : (compile t).next (φ,.nil) s w = after)
    (first : Ready t φ s w (joinPost (I := Unit) ⟨(),s,w,Q⟩ after))
    (next : ∀ a st os, evalSem φ .nil s t = (.ok a st,os) →
      Ready k (.cons a φ) st after (fun o more => Q o (os.append more))) :
    Ready (.letPhi .nil t k) φ s w Q := by
  simp only [Ready, compile, ite_eq_left safe, Recipe.transport, bindAt_iff]
  simp only [substitute, holds_subst, splitDeltaEnv, flow]
  constructor
  · exact first
  · dsimp only [tailObligation,runTerm,splitDeltaEnv]
    cases e : evalSem φ .nil s t with
    | mk z os =>
      cases z with
      | trapped => exact True.intro
      | ok a st => exact next a st os e

theorem Ready.mux {t u : Term stdAlgSig Γ [] 0 0 y .pub} {guard : Expr stdAlgSig Γ [] .bool .pub}
    (yes : evalExpr φ .nil guard = true → Ready t φ s w (fun o os => Q o (StepObs.empty.append os)))
    (no : evalExpr φ .nil guard ≠ true → Ready u φ s w (fun o os => Q o (StepObs.empty.append os))) :
    Ready (.gammaMux .nil guard t u) φ s w Q := by
  unfold Ready
  rw [compile]
  simp only [branch, holds_append, holds_guard]
  exact ⟨yes,no⟩

theorem Ready.register {Q' : Post Bool} {r : Nat} {e : Expr stdAlgSig Γ [⟨.word 64,.zero,.pub⟩] (.word 64) .pub}
    (h : ∀ b : Bool, Q' (.ok b s) .empty w) :
    Ready (registerMatches r e) φ s w Q' := by
  unfold Ready registerMatches
  simp only [compile, substitute, holds_subst, pureResult, holds_single]
  exact h _

end

private theorem load_ok (s : MachineState) (hm : 2 ≤ s.meter)
    (φ : PhiEnv LiveInputs) (Q : Post (BitVec 64))
    (g : Nat)
    (h : Q (.ok (s.mem 0 0) (ipcInterrupted s)) ipcReadObs (ipcOwn g)) :
    Ready ipcLoad φ s (ipcOwn g) Q := by
  unfold Ready ipcLoad
  simp only [compile, advance, holds_append, holds_single, holds_guard, pureResult]
  have hn : (s.meter == 0) ≠ true := fun he => by have := beq_iff_eq.mp he; omega
  exact ⟨⟨fun he => (hn he).elim, fun _ => ⟨ipc_read _,
    unchanged_heap (s := s) (t := ipcInterrupted s) _ rfl rfl rfl⟩⟩,fun _ => h⟩

private theorem store_ok (s : MachineState) (hm : 2 ≤ s.meter)
    (φ : PhiEnv LiveInputs) (Q : Post (BitVec 64))
    (h : Q (.ok 1 (ipcDelivered s)) { StepObs.empty with memAccesses := [⟨0,8,8,true⟩] }
      (ipcOwn (s.regs 0).toNat)) :
    Ready ipcStore (.cons (s.mem 0 0) φ) (ipcInterrupted s) (ipcOwn (s.regs 0).toNat) Q := by
  unfold Ready ipcStore
  simp only [compile, advance, holds_append, holds_single, holds_guard, pureResult]
  have hn : ((s.meter - 1) == 0) ≠ true := fun he => by have := beq_iff_eq.mp he; omega
  refine ⟨⟨fun he => (hn he).elim,fun _ => ⟨ipc_write _,?_⟩⟩,fun _ => ?_⟩
  · refine store_evolves (s := ipcInterrupted s) (t := ipcDelivered s)
      (ipc_write (s.regs 0).toNat) ?_ rfl rfl
    intro sp a
    by_cases ha : sp = 0 ∧ a = 8#64
    · exact .inl ha
    · right
      simp only [ipcDelivered,ipcInterrupted,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,
        BitVec.toNat_inj,ha,↓reduceIte]
  · dsimp only [splitDeltaEnv, evalExpr, lookupPhi, ByteWidth.maskWord64]
    exact h

private theorem close_ok (s : MachineState) (φ : PhiEnv LoadedInputs)
    (g : Nat) (v : BitVec 64) (Q : Post (BitVec 64))
    (h : Q (.ok v (dmaStop s)) .empty (ipcOwn g)) :
    Ready ipcDrain (.cons v φ) s (ipcOwn g) Q := by
  unfold Ready ipcDrain
  simp only [compile, Recipe.transport, advance, holds_append, holds_single, holds_guard, pureResult]
  refine ⟨⟨fun he => ?_,fun _ => ⟨True.intro,?_⟩⟩,fun _ => h⟩
  · cases he
  · intro f z split r
    refine ⟨z,split,?_⟩
    apply ipc_update (t := dmaStop s) split r (fun _ _ => .inr rfl) _ (.inr rfl) rfl
    intro i
    by_cases hi : i = 1
    · exact .inl hi
    · right
      simp only [dmaStop,beq_iff_eq,hi,↓reduceIte]

private theorem load_eval (s : MachineState) (hm : 2 ≤ s.meter) (φ : PhiEnv LiveInputs) :
    evalSem φ .nil s ipcLoad = (.ok (s.mem 0 0) (ipcInterrupted s),ipcReadObs) := by
  have hn : (s.meter == 0) ≠ true := fun he => by have := beq_iff_eq.mp he; omega
  rw [ipcLoad,evalSem,ite_eq_right hn]
  rfl

private theorem store_eval (s : MachineState) (hm : 2 ≤ s.meter) (φ : PhiEnv LiveInputs) :
    evalSem (.cons (ty := IpcResult) (sec := .pub) (s.mem 0 0) φ) .nil (ipcInterrupted s) ipcStore =
      (.ok 1#64 (ipcDelivered s), { StepObs.empty with memAccesses := [⟨0,8,8,true⟩] }) := by
  have hn : ((ipcInterrupted s).meter == 0) ≠ true := fun he => by
    have : s.meter - 1 = 0 := beq_iff_eq.mp he
    omega
  rw [ipcStore,evalSem,ite_eq_right hn]
  rfl

theorem live_ok (s : MachineState) (hm : 2 ≤ s.meter)
    (c : CapVal) (g : BitVec 64) (irq line : Bool) (Q : Post (BitVec 64))
    (h : if irq then Q (.ok 2 (dmaStop (ipcInterrupted s))) ipcReadObs (ipcOwn (s.regs 0).toNat)
         else Q (.ok 1 (dmaStop (ipcDelivered s))) ipcCopyObs (ipcOwn (s.regs 0).toNat)) :
    Ready ipcLive (.cons irq (.cons true (.cons true (ipcEnv c g line)))) s (ipcOwn (s.regs 0).toNat) Q := by
  unfold ipcLive
  apply Ready.bind (after := ipcOwn (s.regs 0).toNat)
  · rfl
  · simp only [ipcLoad, compile, advance, pureResult, ite_self]
  · apply load_ok s hm
    rfl
  · intro a t os e
    rw [load_eval s hm] at e
    cases e
    apply Ready.bind (after := ipcOwn (s.regs 0).toNat)
    · rfl
    · cases irq
      · have hn : ((s.meter - 1) == 0) ≠ true := fun he => by have := beq_iff_eq.mp he; omega
        simp only [ipcDecision, ipcStore, compile, branch, advance, pureResult, ipcInterrupted,
          evalExpr, Bool.false_eq_true, hn, ↓reduceIte]
        rfl
      · rfl
    · unfold ipcDecision
      apply Ready.mux
      · intro _
        apply Ready.ret
        rfl
      · intro _
        apply store_ok s hm
        rfl
    · intro b t os e
      cases irq with
      | true =>
        change (show Outcome (BitVec 64) × Obs from (.ok 2 (ipcInterrupted s),.empty)) =
          (.ok b t,os) at e
        cases e
        apply close_ok
        exact h
      | false =>
        rw [ipcDecision,evalSem] at e
        dsimp only [splitDeltaEnv,ipcEnv,evalExpr,lookupPhi,Bool.false_eq_true,↓reduceIte] at e
        rw [store_eval s hm] at e
        cases e
        apply close_ok
        exact h

private theorem sameWord (x y : BitVec 64) : (x ^^^ y).ult 1 = true ↔ x = y := by
  rw [BitVec.ult_eq_decide, decide_eq_true_eq]
  constructor
  · intro h
    apply BitVec.xor_eq_zero_iff.mp
    apply BitVec.eq_of_toNat_eq
    change (x ^^^ y).toNat < 1 at h
    change (x ^^^ y).toNat = 0
    omega
  · rintro rfl
    rw [BitVec.xor_self]
    decide

private theorem ready_gate {k : Term stdAlgSig IpcInputs [] 0 0 IpcResult .pub}
    (c : CapVal) (g : BitVec 64) (irq : Bool) (s : MachineState) (w : UmemView)
    (Q : Post (BitVec 64))
    (no : ipcAllow c ≠ true → Q (.trapped .capFault s) .empty w)
    (yes : ipcAllow c = true → Ready k (ipcEnv c g irq) s w Q) :
    Ready (.specCapCheck 0 3 .nil (.phiVar (.here rfl) .nil) k) (ipcEnv c g irq) s w Q := by
  unfold Ready
  rw [compile]
  simp only [gate,holds_append,holds_single,holds_guard]
  exact ⟨no,yes⟩

private theorem take_next (n : Nat) (φ : PhiEnv CheckedInputs) (s : MachineState) :
    (compile (ipcTake n)).next (φ,.nil) s (ipcQueued n) = ipcOwn n := by
  change replaceLeaf (slotPath 0) (.inFlightLease 0 n)
    (replaceLeaf (slotPath 0) (.parkedSlot 0 n) (ipcQueued n)) = ipcOwn n
  unfold ipcQueued
  rw [replace_layout, replace_layout]
  rfl

private theorem take_ok (n : Nat) (s : MachineState) (c : CapVal)
    (g : BitVec 64) (irq : Bool) (Q : Post Bool)
    (h : Q (.ok irq s) .empty (ipcOwn n)) :
    Ready (ipcTake n) (.cons true (.cons true (ipcEnv c g irq))) s (ipcQueued n) Q := by
  unfold ipcTake
  apply Ready.bind (after := ipcParked n)
  · rfl
  · exact replace_layout (.parkedSlot 0 n) (.soonSlot 0 n) (.exclLeaf (.rwTwistPage 0)) .hole
  · unfold Ready ipcSuspendTerm
    simp only [compile, withSlot, pureResult, holds_append, holds_single]
    refine ⟨rfl,?_⟩
    intro v hv
    cases List.mem_singleton.mp hv
    exact replace_layout (.parkedSlot 0 n) (.soonSlot 0 n) (.exclLeaf (.rwTwistPage 0)) .hole
  · intro a st os e
    rw [ipcSuspendTerm,evalSem] at e
    cases e
    unfold Ready ipcFill ipcRedeem
    simp only [compile, substitute, gate, withSlot, pureResult, holds_append, holds_guard,
      holds_single, holds_subst]
    refine ⟨fun denied => (denied rfl).elim, fun _ => ⟨rfl,?_⟩⟩
    change Q (.ok irq s) .empty (replaceLeaf (slotPath 0) (.inFlightLease 0 n) (ipcParked n))
    unfold ipcParked
    rw [replace_layout]
    exact h

/-- Rewinding the machine alone cannot authorize a second park. This is
already rejected by the first generated resource clause, before the load. -/
theorem ipc_take_replay_rejected (old n : Nat) (φ : PhiEnv CheckedInputs)
    (s : MachineState) (Q : Post Bool) :
    ¬ Ready (ipcTake n) φ s (ipcOwn old) Q := by
  intro h
  have bad := h _ (.head _)
  change UmemView.exclLeaf (.inFlightLease 0 old) = .exclLeaf (.soonSlot 0 n) at bad
  cases bad

theorem ipc_vcs (g : BitVec 64) :
    ∀ v ∈ emit ipcScope (interruptibleIpcTransferTerm g.toNat) (ipcContract g), SpatialVC.HoldsProp v := by
  apply emit_valid.mpr
  rintro _ _ s w ⟨c,irq,rfl,rfl,good⟩
  change Ready (interruptibleIpcTransferTerm g.toNat) (ipcEnv c g irq) s w
    (fun z os w' => w' = ipcResultOwn c g s w ∧ IpcSpec c g irq s z os)
  unfold interruptibleIpcTransferTerm
  apply ready_gate
  · intro no
    refine ⟨by rw [ipcResultOwn,ite_eq_right no],?_⟩
    rw [IpcSpec, ite_eq_right no]
    exact ⟨rfl,rfl⟩
  intro ok
  apply Ready.bind (after := w)
  · rfl
  · rfl
  · apply Ready.register
    exact fun _ => rfl
  intro b st os e
  change (show Outcome Bool × Obs from (.ok ((evalBvBin .bitXor (s.regs 0) g).ult 1) s,.empty)) =
    (.ok b st,os) at e
  rw [evalBvBin_bitXor, bvXor] at e
  cases e
  apply Ready.mux
  · intro hg
    change (s.regs 0 ^^^ g).ult 1 = true at hg
    rw [hg]
    have gen := (sameWord _ _).mp hg
    apply Ready.bind (after := w)
    · rfl
    · rfl
    · apply Ready.register
      exact fun _ => rfl
    intro b st os e
    change (show Outcome Bool × Obs from (.ok ((evalBvBin .bitXor (s.regs 1) 1).ult 1) s,.empty)) =
      (.ok b st,os) at e
    rw [evalBvBin_bitXor, bvXor] at e
    cases e
    apply Ready.mux
    · intro hs
      change (s.regs 1 ^^^ 1).ult 1 = true at hs
      rw [hs]
      have status := (sameWord _ _).mp hs
      obtain ⟨rfl,hm⟩ := good ⟨ok,gen,status⟩
      apply Ready.bind (after := ipcOwn g.toNat)
      · rfl
      · exact take_next _ _ _
      · apply take_ok
        rfl
      intro line st os e
      change (show Outcome Bool × Obs from (.ok irq s,.empty)) = (.ok line st,os) at e
      cases e
      subst g
      apply live_ok s hm c _ irq irq
      cases irq <;> simp only [IpcSpec, ipcResultOwn, ok, status, and_self, ↓reduceIte, Bool.false_eq_true] <;>
        exact ⟨True.intro,True.intro,rfl⟩
    · intro hs
      have stale : ¬ (s.regs 0 = g ∧ s.regs 1 = 1) :=
        fun eq => hs ((sameWord _ _).mpr eq.2)
      apply Ready.ret
      refine ⟨by rw [ipcResultOwn,ite_eq_left ok,ite_eq_right stale],?_⟩
      change IpcSpec c g irq s (.ok 0 s) .empty
      rw [IpcSpec,ite_eq_left ok,ite_eq_right stale]
      exact ⟨rfl,rfl⟩
  · intro hg
    have stale : ¬ (s.regs 0 = g ∧ s.regs 1 = 1) :=
      fun eq => hg ((sameWord _ _).mpr eq.1)
    apply Ready.ret
    refine ⟨by rw [ipcResultOwn,ite_eq_left ok,ite_eq_right stale],?_⟩
    change IpcSpec c g irq s (.ok 0 s) .empty
    rw [IpcSpec,ite_eq_left ok,ite_eq_right stale]
    exact ⟨rfl,rfl⟩

@[expose] def ipcRun (c : CapVal) (g : BitVec 64) (irq : Bool) (s : MachineState) :
    Outcome (BitVec 64) × Obs :=
  evalSem (ipcEnv c g irq) .nil s (interruptibleIpcTransferTerm g.toNat)

/-- The same emitted clauses apply to every environment. Keep the caller's
frame fixed while recombining it with the resulting ownership. -/
theorem ipc_frame (c : CapVal) (g : BitVec 64) (irq : Bool) (s : MachineState)
    {w f z : UmemView}
    (hp : ipcAllow c = true ∧ s.regs 0 = g ∧ s.regs 1 = 1 →
        w = ipcQueued g.toNat ∧ 2 ≤ s.meter)
    (split : viewOp w f = some z) (hr : concreteUmemHeapModel.realizes s z) :
    let run := ipcRun c g irq s
    IpcSpec c g irq s run.1 run.2 ∧
      concreteUmemHeapModel.intact f s (resultState run.1) ∧
      ∃ z', viewOp (ipcResultOwn c g s w) f = some z' ∧
        concreteUmemHeapModel.realizes (resultState run.1) z' := by
  have h := vcgen_sound ipcScope (interruptibleIpcTransferTerm g.toNat) (ipcContract g) (ipc_vcs g)
    (ipcEnv c g irq) .nil s w ⟨c,irq,rfl,rfl,hp⟩
  obtain ⟨x,z',hx,hr',hi,he,hq⟩ := h f z split hr
  change x = ipcResultOwn c g s w at he
  subst x
  exact ⟨hq,hi,z',hx,hr'⟩

private theorem allow_ok (c : CapVal) (bank : c.bankId = 0) (rights : u8And c.rightsBits 3 = 3) :
    ipcAllow c = true :=
  by rw [ipcAllow,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq]; exact ⟨bank,rights⟩

theorem ipc_success (c : CapVal) (g : BitVec 64) (s : MachineState)
    (hg : s.regs 0 = g) (hs : s.regs 1 = 1) (hm : 2 ≤ s.meter)
    (bank : c.bankId = 0) (rights : u8And c.rightsBits 3 = 3)
    {f z : UmemView} (split : viewOp (ipcQueued g.toNat) f = some z)
    (hr : concreteUmemHeapModel.realizes s z) :
    let run := ipcRun c g false s
    let t := resultState run.1
    run = (.ok 1 (dmaStop (ipcDelivered s)),ipcCopyObs) ∧
    t.mem 0 8 = s.mem 0 0 ∧ t.meter = s.meter - 2 ∧
    concreteUmemHeapModel.intact f s t ∧
    ∃ z', viewOp (ipcOwn g.toNat) f = some z' ∧ concreteUmemHeapModel.realizes t z' := by
  obtain ⟨post,hi,hr'⟩ := ipc_frame c g false s (fun _ => ⟨rfl,hm⟩) split hr
  rw [ipcResultOwn,ite_eq_left (allow_ok c bank rights),ite_eq_left ⟨hg,hs⟩] at hr'
  rw [IpcSpec,ite_eq_left (allow_ok c bank rights),ite_eq_left ⟨hg,hs⟩,
    ite_eq_right (by decide : false ≠ true)] at post
  exact ⟨Prod.ext post.1 post.2,by rw [post.1]; rfl,
    by rw [post.1]; rfl,hi,hr'⟩

theorem ipc_interrupt (c : CapVal) (g : BitVec 64) (s : MachineState)
    (hg : s.regs 0 = g) (hs : s.regs 1 = 1) (hm : 2 ≤ s.meter)
    (bank : c.bankId = 0) (rights : u8And c.rightsBits 3 = 3)
    {f z : UmemView} (split : viewOp (ipcQueued g.toNat) f = some z)
    (hr : concreteUmemHeapModel.realizes s z) :
    let run := ipcRun c g true s
    let t := resultState run.1
    run = (.ok 2 (dmaStop (ipcInterrupted s)),ipcReadObs) ∧
    t.mem = s.mem ∧ t.meter = s.meter - 1 ∧
    concreteUmemHeapModel.intact f s t ∧
    ∃ z', viewOp (ipcOwn g.toNat) f = some z' ∧ concreteUmemHeapModel.realizes t z' := by
  obtain ⟨post,hi,hr'⟩ := ipc_frame c g true s (fun _ => ⟨rfl,hm⟩) split hr
  rw [ipcResultOwn,ite_eq_left (allow_ok c bank rights),ite_eq_left ⟨hg,hs⟩] at hr'
  rw [IpcSpec,ite_eq_left (allow_ok c bank rights),ite_eq_left ⟨hg,hs⟩,
    ite_eq_left (rfl : true = true)] at post
  exact ⟨Prod.ext post.1 post.2,by rw [post.1]; rfl,
    by rw [post.1]; rfl,hi,hr'⟩

/-- A refused bank or generation cannot consume a queued or parked ticket.
The caller can retain its entire view, including arbitrary unrelated cells. -/
theorem ipc_refusal_wp (c : CapVal) (g : BitVec 64) (irq : Bool) (s : MachineState)
    (no : ¬ (ipcAllow c = true ∧ s.regs 0 = g ∧ s.regs 1 = 1)) (w : UmemView) :
    LocalWP concreteUmemHeapModel (ipcRun c g irq)
      (fun z os w' => w' = w ∧ IpcSpec c g irq s z os) s w := by
  have checked := vcgen_sound ipcScope (interruptibleIpcTransferTerm g.toNat) (ipcContract g)
    (ipc_vcs g) (ipcEnv c g irq) .nil s w ⟨c,irq,rfl,rfl,fun yes => (no yes).elim⟩
  have same : ipcResultOwn c g s w = w := by
    unfold ipcResultOwn
    split
    · rename_i yes
      exact ite_eq_right (fun live => no ⟨yes,live⟩)
    · rfl
  change LocalWP concreteUmemHeapModel (ipcRun c g irq)
    (fun z os w' => w' = ipcResultOwn c g s w ∧ IpcSpec c g irq s z os) s w at checked
  rw [same] at checked
  exact checked

/-- No meter reserve, lease, or access to either buffer is needed to
reject a capability. Even an invalid caller frame cannot be damaged. -/
theorem ipc_bank_mismatch (c : CapVal) (g : BitVec 64) (irq : Bool)
    (s : MachineState) (bank : c.bankId ≠ 0) :
    let run := ipcRun c g irq s
    run = (.trapped .capFault s,.empty) ∧
    (resultState run.1).mem = s.mem ∧ (resultState run.1).meter = s.meter ∧
    (∀ f, concreteUmemHeapModel.intact f s (resultState run.1)) ∧
    ∀ w, LocalWP concreteUmemHeapModel (ipcRun c g irq)
      (fun z os w' => w' = w ∧ IpcSpec c g irq s z os) s w := by
  have denied : ipcAllow c ≠ true := by
    intro h
    rw [ipcAllow,Bool.and_eq_true,beq_iff_eq] at h
    exact bank h.1
  have empty : concreteUmemHeapModel.realizes s .hole := fun p => .empty p
  have post := (ipc_frame c g irq s (fun ok => (denied ok.1).elim)
    (viewOp_hole_right .hole) empty).1
  rw [IpcSpec,ite_eq_right denied] at post
  dsimp only
  have eq : ipcRun c g irq s = (.trapped .capFault s,.empty) := Prod.ext post.1 post.2
  rw [eq]
  exact ⟨rfl,rfl,rfl,(fun f => concrete_intact_refl f s),ipc_refusal_wp c g irq s (fun h => denied h.1)⟩

/-- Replaying a stale generation or a draining permit cannot perform
the payload load, even with an empty meter and an empty caller view. -/
theorem ipc_stale_generation (c : CapVal) (g : BitVec 64) (irq : Bool) (s : MachineState)
    (stale : ¬ (s.regs 0 = g ∧ s.regs 1 = 1))
    (bank : c.bankId = 0) (rights : u8And c.rightsBits 3 = 3) :
    ipcRun c g irq s = (.ok 0 s,.empty) ∧
    ∀ w, LocalWP concreteUmemHeapModel (ipcRun c g irq)
      (fun z os w' => w' = w ∧ IpcSpec c g irq s z os) s w := by
  have empty : concreteUmemHeapModel.realizes s .hole := fun p => .empty p
  have post := (ipc_frame c g irq s (fun ok => (stale ok.2).elim)
    (viewOp_hole_right .hole) empty).1
  rw [IpcSpec,ite_eq_left (allow_ok c bank rights),ite_eq_right stale] at post
  exact ⟨Prod.ext post.1 post.2,ipc_refusal_wp c g irq s (fun h => stale h.2)⟩

theorem ipc_interrupt_no_retry (c : CapVal) (g : BitVec 64) (s : MachineState)
    (hg : s.regs 0 = g) (hs : s.regs 1 = 1) (hm : 2 ≤ s.meter)
    (bank : c.bankId = 0) (rights : u8And c.rightsBits 3 = 3) :
    let t := resultState (ipcRun c g true s).1
    ipcRun c g false t = (.ok 0 t,.empty) := by
  refine (ipc_stale_generation _ _ _ _ ?_ bank rights).1
  rw [(ipc_interrupt c g s hg hs hm bank rights (ipc_queued_split _)
    (ipc_queued_realized s _ (congrArg BitVec.toNat hg) hs)).1]
  exact fun h => (by decide : (2 : BitVec 64) ≠ 1) h.2

theorem ipc_interrupt_lease (c : CapVal) (g : BitVec 64) (s : MachineState)
    (hg : s.regs 0 = g) (hs : s.regs 1 = 1) (hm : 2 ≤ s.meter)
    (bank : c.bankId = 0) (rights : u8And c.rightsBits 3 = 3) :
    let t := resultState (evalSem (ipcEnv c g true) .nil s (interruptibleIpcTransferTerm g.toNat)).1
    leaseAt t 0 true = ⟨true,.canceling g.toNat⟩ := by
  change leaseAt (resultState (ipcRun c g true s).1) 0 true = _
  rw [(ipc_interrupt c g s hg hs hm bank rights (ipc_queued_split _)
    (ipc_queued_realized s _ (congrArg BitVec.toNat hg) hs)).1]
  subst g
  rfl

theorem ipc_success_lease (c : CapVal) (g : BitVec 64) (s : MachineState)
    (hg : s.regs 0 = g) (hs : s.regs 1 = 1) (hm : 2 ≤ s.meter)
    (bank : c.bankId = 0) (rights : u8And c.rightsBits 3 = 3) :
    let t := resultState (evalSem (ipcEnv c g false) .nil s (interruptibleIpcTransferTerm g.toNat)).1
    leaseAt t 0 true = ⟨true,.canceling g.toNat⟩ := by
  change leaseAt (resultState (ipcRun c g false s).1) 0 true = _
  rw [(ipc_success c g s hg hs hm bank rights (ipc_queued_split _)
    (ipc_queued_realized s _ (congrArg BitVec.toNat hg) hs)).1]
  subst g
  rfl

/-- One physically backed instance of all three client-side permissions. -/
theorem ipc_ready_witness :
    let φ := ipcEnv ⟨0,0,3,0,0⟩ 0 false
    CanRead (ipcOwn 0) 0 0 .b8 ∧ CanWrite (ipcOwn 0) 0 8 .b8 ∧
    Ready (interruptibleIpcTransferTerm 0) φ ipcInitial (ipcQueued 0)
      ((ipcContract 0).post φ .nil ipcInitial (ipcQueued 0)) :=
  ⟨ipc_read 0,ipc_write 0,emit_valid.mp (ipc_vcs 0) _ _ _ _
    ⟨⟨0,0,3,0,0⟩,false,rfl,rfl,fun _ => ⟨rfl,Nat.le_refl 2⟩⟩⟩

/-- A diamond contributes both branch lists and exactly one copy of the
shared tail. This identity holds for arbitrary nested diamonds and every
split, including in open terms. -/
theorem gamma_join_kinds {S : AlgSig} {Φ : List (Ty S × SecrecyLabel)}
    {Δ Δ₁ Δ₂ Δ₃ Δ₁₂ : List (BindEntry S)}
    {p m n : Nat} {x y : Ty S} {label sec : SecrecyLabel}
    (sp : SplitCtx Δ₁₂ Δ₃ Δ) (test : SplitCtx Δ₁ Δ₂ Δ₁₂)
    (guard : Expr S Φ Δ₁ .bool label)
    (yes no : Term S Φ Δ₂ p m x .pub)
    (tail : Term S ((x,.pub)::Φ) Δ₃ m n y sec) :
    (compile (.letPhi sp (.gammaMux test guard yes no) tail)).vcs.map Clause.kind =
      (compile yes (SecrecyLabel.pub.join label)).vcs.map Clause.kind ++
      (compile no (SecrecyLabel.pub.join label)).vcs.map Clause.kind ++
      (compile tail (if (Term.gammaMux test guard yes no).isIfcSafe then .pub else .hid)).vcs.map Clause.kind := by
  simp only [compile,Recipe.transport,bindAt,substitute,branch,pull,List.map_append,List.map_map]
  rfl

/-- An actual emitted fault clause is discharged for a contract with a
populated, physically backed entry. -/
theorem ipc_contract_checked :
    (ipcContract 0).pre (ipcEnv ⟨0,0,3,0,0⟩ 0 false) .nil ipcInitial (ipcQueued 0) ∧
    ∃ v ∈ emit ipcScope (interruptibleIpcTransferTerm 0) (ipcContract 0),
      v.kind = .trap ∧ SpatialVC.HoldsProp v := by
  refine ⟨⟨⟨0,0,3,0,0⟩,false,rfl,rfl,fun _ => ⟨rfl,Nat.le_refl _⟩⟩,?_⟩
  have mem : VCKind.trap ∈
      (emit ipcScope (interruptibleIpcTransferTerm 0) (ipcContract 0)).map Clause.kind := by
    rw [emit, interruptibleIpcTransferTerm, compile]
    simp only [gate, single, pull, List.cons_append, List.map_cons]
    exact .head _
  obtain ⟨v,hv,kind⟩ := List.mem_map.mp mem
  exact ⟨v,hv,kind,ipc_vcs 0 v hv⟩

/-- The input to this check can be any candidate transfer result. -/
@[expose] def ipcPadMatches (s : MachineState) (code : BitVec 64) (t : MachineState) (os : Obs) : Bool :=
  code == 1 && decide (os = ipcCopyObs) && t.mem 0 8 == s.mem 0 0 &&
    t.mem 0 8 != s.mem 0 8 && padPairCheck (s.mem 0 8) (t.mem 0 8)

theorem ipc_pad_matches_iff (s : MachineState) (code : BitVec 64) (t : MachineState) (os : Obs) :
    ipcPadMatches s code t os = true ↔
    (((code = 1 ∧ os = ipcCopyObs) ∧ t.mem 0 8 = s.mem 0 0) ∧
      t.mem 0 8 ≠ s.mem 0 8) ∧ padPairCheck (s.mem 0 8) (t.mem 0 8) = true := by
  simp only [ipcPadMatches,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,bne_iff_ne]

/-- Run the IPC transfer on arbitrary capability, generation, IRQ and state,
returning `false` on any trap or failed pad-retirement check. -/
@[expose] def ipcPadCheckRun (c : CapVal) (g : BitVec 64) (irq : Bool) (s : MachineState) : Bool :=
  match ipcRun c g irq s with
  | (.ok code t,os) => ipcPadMatches s code t os
  | _ => false

theorem ipc_pad_check_run_iff (c : CapVal) (g : BitVec 64) (irq : Bool) (s : MachineState) :
    ipcPadCheckRun c g irq s = true ↔
      ∃ code t os, ipcRun c g irq s = (.ok code t, os) ∧
        (((code = 1 ∧ os = ipcCopyObs) ∧ t.mem 0 8 = s.mem 0 0) ∧
          t.mem 0 8 ≠ s.mem 0 8) ∧ padPairCheck (s.mem 0 8) (t.mem 0 8) = true := by
  unfold ipcPadCheckRun
  cases h : ipcRun c g irq s with
  | mk out os =>
    cases out with
    | trapped reason t =>
      simp only [Bool.false_eq_true, false_iff, not_exists]
      rintro code t' os' ⟨heq, _⟩
      cases heq
    | ok code t =>
      simp only [ipc_pad_matches_iff]
      constructor
      · intro hm
        exact ⟨code, t, os, rfl, hm⟩
      · rintro ⟨code', t', os', heq, hm⟩
        cases heq
        exact hm

/-- A capability bank mismatch traps before memory access and fails the pad check. -/
theorem ipc_pad_check_run_trap_false (c : CapVal) (g : BitVec 64) (irq : Bool)
    (s : MachineState) (bank : c.bankId ≠ 0) :
    ipcPadCheckRun c g irq s = false := by
  unfold ipcPadCheckRun
  rw [(ipc_bank_mismatch c g irq s bank).1]

/-- An interrupted transfer returns code 2 without copying and fails the pad check. -/
theorem ipc_pad_check_run_interrupt_false (c : CapVal) (g : BitVec 64) (s : MachineState)
    (hg : s.regs 0 = g) (hs : s.regs 1 = 1) (hm : 2 ≤ s.meter)
    (bank : c.bankId = 0) (rights : u8And c.rightsBits 3 = 3) :
    ipcPadCheckRun c g true s = false := by
  unfold ipcPadCheckRun
  rw [(ipc_interrupt c g s hg hs hm bank rights (ipc_queued_split _)
    (ipc_queued_realized s _ (congrArg BitVec.toNat hg) hs)).1]
  rfl

/-- Commit the previous receiver word and its replacement under two
independent nonce tickets. Check that the copy actually ran before
checking either commitment. The pad fixture starts a fresh transcript. -/
@[expose] def ipcPadCheck : Bool :=
  ipcPadCheckRun ⟨0,0,3,0,0⟩ 0 false ipcInitial

theorem ipc_pad_checked : ipcPadCheck = true := by
  have copied := ipc_success ⟨0,0,3,0,0⟩ 0 ipcInitial rfl rfl (by decide) rfl rfl
    (ipc_queued_split _) (ipc_queued_realized _ _ rfl rfl)
  rw [ipcPadCheck, ipcPadCheckRun, copied.1]
  exact (ipc_pad_matches_iff ipcInitial 1 (dmaStop (ipcDelivered ipcInitial)) ipcCopyObs).mpr
    ⟨⟨⟨⟨rfl,rfl⟩,rfl⟩,ipc_initial_live.2.2.2.2.1⟩,hidden_shift_checked 50 42⟩

end Aurora.Core.Spatial
