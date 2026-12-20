module
public import Aurora.Core.ExactBindings

/-! # Machine scope and the exported arena boundary -/

public section
namespace Aurora.Core.ArenaDecoder
open Aurora.Core.ABT Aurora.Core.Syntax

structure Scope (S : AlgSig) where
  phi : List (Ty S × SecrecyLabel)
  delta : List (BindEntry S)
  phaseIn : Nat
  phaseOut : Nat
  result : Ty S
  label : SecrecyLabel
  deriving DecidableEq

abbrev Body {S : AlgSig} (j : Scope S) :=
  Term S j.phi j.delta j.phaseIn j.phaseOut j.result j.label

abbrev RefIn (a : HomoiconicArena) := Fin a.nodes.size

@[expose] def SameRun {S : AlgSig} {j : Scope S} (x y : Body j) : Prop :=
  ∀ (φ : PhiEnv j.phi) (δ : DeltaEnv j.delta) (s : MachineState),
    evalSem φ δ s x = evalSem φ δ s y

structure Decoder (S : AlgSig)
    (Rep : (a : HomoiconicArena) → RefIn a → (j : Scope S) → Body j → Prop)
    (Admit : (j : Scope S) → Body j → Prop) where
  read : (a : HomoiconicArena) → RefIn a → (j : Scope S) → Option (Body j)
  exactRead : ∀ a h j t, read a h j = some t →
    a.Valid ∧ Rep a h j t ∧ Admit j t
  totalOnImage : ∀ a h j t, a.Valid → Rep a h j t → Admit j t →
    ∃ u, read a h j = some u ∧ SameRun (j := j) t u
  coherent : ∀ a h j t u, a.Valid → Rep a h j t → Rep a h j u →
    Admit j t → Admit j u → SameRun (j := j) t u

variable {Sig : AlgSig}

/-- The intrinsic language permits larger phase jumps. The standard
wire protocol reserves precisely one phase per challenge. -/
@[expose] def unitSqueezes {Φ D p q a s} : Term Sig Φ D p q a s → Bool
  | .ret .. | .parkCut .. => true
  | .squeezeChallenge (pIn := i) (pMid := m) _ _ _ k => m == i + 1 && unitSqueezes k
  | .letPhi _ x k | .gammaMux _ _ x k | .thetaLoop _ _ _ x k
  | .caseSum _ _ _ _ _ _ x k =>
    unitSqueezes x && unitSqueezes k
  | .letNeed _ _ _ _ k | .letPair _ _ _ _ _ _ k | .shiftCommit _ _ _ _ _ _ k
  | .readReg _ _ _ k | .readPc _ _ k | .memLoad _ _ _ _ _ _ k
  | .memStore _ _ _ _ _ _ k | .specCapCheck _ _ _ _ k | .parCommit _ _ _ _ _ k
  | .bridgeCut _ _ _ _ _ _ _ _ k | .fillCut _ _ _ _ _ _ _ _ k => unitSqueezes k

/-- Check supplies at their introduction. A split can leave an erased
zero demand for an exact ticket on the other side of the split. -/
@[expose] def Admit (j : Scope Sig) (t : Body j) : Prop :=
  t.isIfcSafe = true ∧ t.exactBindings = true ∧ unitSqueezes t = true

@[expose] def checkAdmit (j : Scope Sig) (t : Body j) : Bool :=
  t.isIfcSafe && t.exactBindings && unitSqueezes t

@[simp] theorem checkAdmit_iff (j : Scope Sig) (t : Body j) :
    checkAdmit j t = true ↔ Admit j t := by
  simp only [checkAdmit, Bool.and_eq_true, Admit, and_assoc]

instance (j : Scope Sig) (t : Body j) : Decidable (Admit j t) :=
  decidable_of_iff _ (checkAdmit_iff j t)

theorem Admit.ticket {j : Scope Sig} {t : Body j} (ok : Admit j t)
    (e : BindEntry Sig) (mem : e ∈ j.delta) (exactTy : e.ty.mustBeExact = true) :
    e.grade = .linExact :=
  t.exactBindings_delta_supply ok.2.1 e mem exactTy

namespace Examples

/-- A sum containing a pending cut needs exact supply even if the selected
alternative happens to be a Boolean. Both arms return their own payload. -/
@[expose] def swapScope : Scope stdAlgSig :=
  ⟨[], [⟨.sum (.coCut (.word 64) .bool) .bool,.linExact,.hid⟩],
    0, 0, .sum .bool (.coCut (.word 64) .bool), .hid⟩

@[expose] def swapTicket : Body swapScope :=
  .caseSum (a₁ := .coCut (.word 64) .bool) (a₂ := .bool) (secP := .hid)
    .linExact .lin (by decide) (by decide)
    (.cons (g₁ := .linExact) (g₂ := .zero) (by decide) rfl .nil)
    (.deltaVar (.here rfl rfl .nil))
    (.ret (Nat.le_refl 0) (.inr (.deltaVar (.here rfl rfl (.cons rfl .nil)))))
    (.ret (Nat.le_refl 0) (.inl (.deltaVar (.here rfl rfl (.cons rfl .nil)))))

theorem swapTicket_admit : Admit swapScope swapTicket := ⟨rfl,rfl,rfl⟩

theorem swapTicket_run (v : Sum (PendingCutVal (BitVec 64) Bool) Bool) (st : MachineState) :
    let out : Sum Bool (PendingCutVal (BitVec 64) Bool) :=
      match v with | .inl t => .inr t | .inr b => .inl b
    evalSem .nil (.cons (e := ⟨.sum (.coCut (.word 64) .bool) .bool,.linExact,.hid⟩) v .nil)
      st swapTicket = (.ok out st, {StepObs.empty with secretDepBranch := true}) := by
  cases v <;> rfl

end Examples

end Aurora.Core.ArenaDecoder
end
