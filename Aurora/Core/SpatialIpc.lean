module

public import Aurora.Core.ArenaDecoder.Contract
public import Aurora.Meta.FrameWeakening

/-! The typed, generation-specialized IPC program and its admission checks. -/
public section
namespace Aurora.Core.Spatial
open Syntax ArenaDecoder

/-! ## Checked interruptible transfer

The three persistent inputs are a bank capability, the request generation
and an interrupt line parked before the payload read. The two tests read
the authoritative lease registers. Code 0 refuses stale or closed leases,
1 reports a copy and 2 reports cancellation. Both live branches must join
at the same drain request, which keeps the buffer reserved.
-/

abbrev IpcInputs : List (Ty stdAlgSig × SecrecyLabel) :=
  [(.cap,.pub), (.word 64,.pub), (.bool,.pub)]

abbrev IpcResult := Ty.word (Sig := stdAlgSig) 64

@[expose] def ipcEnv (c : CapVal) (g : BitVec 64) (irq : Bool) : PhiEnv IpcInputs :=
  .cons c (.cons g (.cons irq .nil))

/-- Compare the register against a persistent word without narrowing. -/
@[expose] def registerMatches {Φ : List (Ty stdAlgSig × SecrecyLabel)}
    (r : Nat) (expected : Expr stdAlgSig Φ [⟨.word 64,.zero,.pub⟩] (.word 64) .pub) :
    Term stdAlgSig Φ [] 0 0 .bool .pub :=
  .readReg r .lin ⟨by decide, by decide⟩
    (.ret (Nat.le_refl _)
      (.bvUlt
        (.cons (g₁ := .lin) (g₂ := .zero) (by decide) rfl .nil)
        (.bvBin .bitXor
          (.cons (g₁ := .lin) (g₂ := .zero) (by decide) rfl .nil)
          (.deltaVar (.here rfl rfl .nil)) expected)
        (.litWord 1#64 (.cons rfl .nil))))

abbrev CheckedInputs : List (Ty stdAlgSig × SecrecyLabel) :=
  (.bool,.pub) :: (.bool,.pub) :: IpcInputs

/-- The live continuation takes the interrupt bit returned by the filled ticket. -/
abbrev LiveInputs : List (Ty stdAlgSig × SecrecyLabel) :=
  (.bool,.pub) :: CheckedInputs

abbrev LoadedInputs : List (Ty stdAlgSig × SecrecyLabel) :=
  (IpcResult,.pub) :: LiveInputs

@[expose] def ipcLoad : Term stdAlgSig LiveInputs [] 0 0 IpcResult .pub :=
  .memLoad 0 .b8 .lin ⟨by decide, by decide⟩ .nil (.litAddr 0 .nil)
    (.ret (Nat.le_refl _) (.deltaVar (.here rfl rfl .nil)))

@[expose] def ipcStore : Term stdAlgSig LoadedInputs [] 0 0 IpcResult .pub :=
  .memStore 0 .b8 .nil .nil (.litAddr 8 .nil) (.phiVar (.here rfl) .nil)
    (.ret (Nat.le_refl _) (.litWord 1#64 .nil))

@[expose] def ipcDecision : Term stdAlgSig LoadedInputs [] 0 0 IpcResult .pub :=
  .gammaMux (secCond := .pub) .nil
    (.phiVar (.there (.here rfl)) .nil)
    (.ret (Nat.le_refl _) (.litWord 2#64 .nil)) ipcStore

@[expose] def ipcDrain :
    Term stdAlgSig ((IpcResult,.pub)::LoadedInputs) [] 0 0 IpcResult .pub :=
  .parCommit .nil .nil (.cons 1 .nil (.litWord 2#64 .nil) (.nil .nil))
    none (fun _ => .nil) (.ret (Nat.le_refl _) (.phiVar (.here rfl) .nil))

@[expose] def ipcLive : Term stdAlgSig LiveInputs [] 0 0 IpcResult .pub :=
  .letPhi .nil ipcLoad (.letPhi .nil ipcDecision ipcDrain)

/-- The first transaction returns a cancellation latch bound to the current
generation. The scheduler keeps this ticket until an acknowledgement arrives. -/
@[expose] def ipcSuspendTerm (generation : Nat) :
    Term stdAlgSig CheckedInputs [] 0 0 (.coCut .bool .unit) .pub :=
  .parkCut 0 generation 0 .unit (some ()) none (Nat.le_refl _)
    (.phiVar (.there (.there (.there (.there (.here rfl))))) .nil)

abbrev IpcTicket := PendingCutVal Bool Unit
abbrev IpcDemand : List (BindEntry stdAlgSig) := [⟨.coCut .bool .unit,.linExact,.pub⟩]

/-- Consume exactly one parked ticket. In a split transfer the later IRQ
can force cancellation even if the earlier latch was clear. The synchronous
transfer has no later input and simply returns the latch. -/
@[expose] def ipcRedeem {Φ : List (Ty stdAlgSig × SecrecyLabel)} (arrival : Option Bool) :
    Term stdAlgSig Φ IpcDemand 0 0 .bool .pub :=
  .fillCut .lin .omega (by decide) (by decide)
    (.cons (g₁ := .linExact) (g₂ := .zero) (by decide) rfl .nil)
    (.cons (g₁ := .zero) (g₂ := .zero) (by decide) rfl .nil)
    (.deltaVar (.here rfl rfl .nil)) (.litUnit (.cons rfl .nil))
    (match arrival with
    | none => .ret (Nat.le_refl _) (.deltaVar (.here rfl rfl (.cons rfl (.cons rfl .nil))))
    | some irq =>
      .gammaMux (secCond := .pub)
        (.cons (g₁ := .lin) (g₂ := .zero) (by decide) rfl
          (.cons (g₁ := .zero) (g₂ := .zero) (by decide) rfl
            (.cons (g₁ := .zero) (g₂ := .zero) (by decide) rfl .nil)))
        (.deltaVar (.here rfl rfl (.cons rfl (.cons rfl .nil))))
        (.ret (Nat.le_refl _) (.litBool true (.cons rfl (.cons rfl (.cons rfl .nil)))))
        (.ret (Nat.le_refl _) (.litBool irq (.cons rfl (.cons rfl (.cons rfl .nil))))))

/-- At the second transaction the ticket is the sole exact input. Its
erased slot cannot be read by the load, store or drain continuation. -/
@[expose] def ipcResumeTerm (irq : Bool) :
    Term stdAlgSig CheckedInputs IpcDemand 0 0 IpcResult .pub :=
  .letPhi (.cons (g₁ := .linExact) (g₂ := .zero) (by decide) rfl .nil)
    (ipcRedeem (some irq)) (Aurora.Meta.ContextualDeLaM.frameTerm IpcDemand ipcLive)

@[expose] def ipcFill :
    Term stdAlgSig ((.coCut .bool .unit,.pub)::CheckedInputs) [] 0 0 .bool .pub :=
  .letNeed (a := .coCut .bool .unit) (secA := .pub) .linExact ⟨by decide, rfl⟩ .nil
    (.phiVar (.here rfl) .nil) (ipcRedeem none)

/-- The synchronous fast path fuses suspension with an immediate fill. -/
@[expose] def ipcTake (generation : Nat) : Term stdAlgSig CheckedInputs [] 0 0 .bool .pub :=
  .letPhi .nil (ipcSuspendTerm generation) ipcFill

@[expose] def interruptibleIpcTransferTerm (generation : Nat) :
    Term stdAlgSig IpcInputs [] 0 0 IpcResult .pub :=
  .specCapCheck 0 3 .nil (.phiVar (.here rfl) .nil)
    (.letPhi .nil (registerMatches 0 (.phiVar (.there (.here rfl)) (.cons rfl .nil)))
      (.gammaMux (secCond := .pub) .nil (.phiVar (.here rfl) .nil)
        (.letPhi .nil (registerMatches 1 (.litWord 1#64 (.cons rfl .nil)))
          (.gammaMux (secCond := .pub) .nil (.phiVar (.here rfl) .nil)
            (.letPhi .nil (ipcTake generation) ipcLive) (.ret (Nat.le_refl _) (.litWord 0#64 .nil))))
        (.ret (Nat.le_refl _) (.litWord 0#64 .nil))))

theorem ipc_exact_bindings (generation : Nat) : (interruptibleIpcTransferTerm generation).exactBindings = true := rfl

abbrev ipcScope : Scope stdAlgSig := ⟨IpcInputs,[],0,0,IpcResult,.pub⟩

theorem ipc_admit (g : Nat) : Admit ipcScope (interruptibleIpcTransferTerm g) :=
  ⟨rfl, ipc_exact_bindings g, rfl⟩

end Aurora.Core.Spatial
