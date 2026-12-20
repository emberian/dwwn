module
public import Aurora.Core.ArenaDecoder.MachineExamples

public section
namespace Aurora.Core.ArenaDecoder.Examples
open Aurora.Core.Syntax

@[expose] def ticket : Ty stdAlgSig := .coCut (.word 64) .bool
@[expose] def parkScope : Scope stdAlgSig := ⟨[], [], 0, 0, ticket, .pub⟩
@[expose] def pairScope : Scope stdAlgSig := ⟨[], [], 0, 0, .prod (.word 64) .bool, .pub⟩
@[expose] def fillScope (g : FIPGrade) : Scope stdAlgSig :=
  {pairScope with delta := [⟨ticket,g,.pub⟩]}

@[expose] def park : Body parkScope :=
  .parkCut 7 2 3 .bool (some true) (some [1]) (Nat.le_refl 0) (.litWord 42#64 .nil)

theorem park_admit : Admit parkScope park := ⟨rfl,rfl,rfl⟩

/-- The runtime ticket retains all three identifiers, the typed demand
and the additional word comparison independently of any later fill. -/
theorem park_run (st : MachineState) :
    evalSem .nil .nil st park =
      (.ok (⟨7,2,42#64,3,some true,some [1],none⟩ : PendingCutVal (BitVec 64) Bool) st,
       StepObs.empty) := rfl

/-- Index zero is the positive word, index one the negative Boolean.
The third slot is the erased demand for the consumed ticket. -/
@[expose] def fillAt (Φ : ArenaPhi) (g : FIPGrade) (take : FIPGrade.SubFIP .lin g) (plug : Bool) :
    Term stdAlgSig Φ [⟨ticket,g,.pub⟩] 0 0 (.prod (.word 64) .bool) .pub :=
  .fillCut (posA := .word 64) (negB := .bool) .linExact .linExact (by decide) (by decide)
    (.cons (g₁ := .lin) (g₂ := .zero) (by decide) take .nil)
    (.cons (g₁ := .zero) (g₂ := .zero) (by decide) rfl .nil)
    (.deltaVar (.here rfl rfl .nil)) (.litBool plug (.cons rfl .nil))
    (.ret (Nat.le_refl 0)
      (.pair (.cons (g₁ := .linExact) (g₂ := .zero) (by decide) rfl
        (.cons (g₁ := .zero) (g₂ := .linExact) (by decide) rfl
          (.cons (g₁ := .zero) (g₂ := .zero) (by decide) rfl .nil)))
        (.deltaVar (.here rfl rfl (.cons rfl (.cons rfl .nil))))
        (.deltaVar (.there rfl (.here rfl rfl (.cons rfl .nil))))))

@[expose] def fill : Body (fillScope .linExact) := fillAt [] .linExact rfl true

theorem fill_admit : Admit (fillScope .linExact) fill := ⟨rfl,rfl,rfl⟩

/-- Exercise the open continuation with a caller-supplied ticket.
The typed and word demands both require the Boolean true. -/
theorem fill_run (st : MachineState) (word : BitVec 64) :
    let pc : PendingCutVal (BitVec 64) Bool := ⟨7,2,word,3,some true,some [1],none⟩
    evalSem .nil (.cons (e := ⟨ticket,.linExact,.pub⟩) pc .nil) st fill =
      (.ok (word,true) st, StepObs.empty) := rfl

theorem fill_uniq_rejected : ¬ Admit (fillScope .uniq) (fillAt [] .uniq rfl true) := by
  intro h
  exact Bool.noConfusion h.2.1

theorem fill_omega_rejected : ¬ Admit (fillScope .omega) (fillAt [] .omega rfl true) := by
  intro h
  exact Bool.noConfusion h.2.1

/-- Transfer the freshly parked result from Φ to an exact Δ slot. -/
@[expose] def parkFill (plug : Bool) : Body pairScope :=
  .letPhi (pMid := 0) (a := ticket) .nil park
    (.letNeed (a := ticket) (secA := .pub) .linExact ⟨by decide,rfl⟩ .nil
      (.phiVar (.here rfl) .nil) (fillAt _ .linExact rfl plug))

theorem parkFill_admit (plug : Bool) : Admit pairScope (parkFill plug) := ⟨rfl,rfl,rfl⟩

theorem parkFill_run (st : MachineState) :
    evalSem .nil .nil st (parkFill true) = (.ok (42#64,true) st, StepObs.empty) ∧
    evalSem .nil .nil st (parkFill false) = (.trapped .cutDemandMismatch st, StepObs.empty) :=
  ⟨rfl,rfl⟩

@[expose] def bridgeScope : Scope stdAlgSig :=
  ⟨[], [], 0, 1, .prod (.alg StdRegime.gf2_64) (.alg StdRegime.intRing), .pub⟩

/-- Use both bit embeddings exactly once and mix the challenge into
the first component at the advanced phase. -/
@[expose] def bridgeSqueeze : Body bridgeScope :=
  .bridgeCut (w := 8) (secB := .pub) StdRegime.gf2_64 StdRegime.intRing
    .linExact .linExact (by decide) (by decide) .nil (.litWord 37#8 .nil)
    (.squeezeChallenge (pMid := 1) StdRegime.gf2_64 (by decide) ⟨.gf2_64,rfl⟩
      (.ret (Nat.le_refl 1)
        (.pair (.cons (g₁ := .linExact) (g₂ := .zero) (by decide) rfl
            (.cons (g₁ := .zero) (g₂ := .linExact) (by decide) rfl .nil))
          (.algBin .add
            (.cons (g₁ := .linExact) (g₂ := .zero) (by decide) rfl
              (.cons (g₁ := .zero) (g₂ := .zero) (by decide) rfl .nil))
            (.deltaVar (.here rfl rfl (.cons rfl .nil)))
            (.phiVar (.here rfl) (.cons rfl (.cons rfl .nil))))
          (.deltaVar (.there rfl (.here rfl rfl .nil))))))

theorem bridgeSqueeze_admit : Admit bridgeScope bridgeSqueeze := ⟨rfl,rfl,rfl⟩

/-- The core permits a larger jump, but the standard wire advances once. -/
@[expose] def jumpScope : Scope stdAlgSig := ⟨[], [], 0, 2, .alg StdRegime.gf2, .pub⟩

@[expose] def doubleJump : Body jumpScope :=
  .squeezeChallenge (pMid := 2) StdRegime.gf2 (by decide) ⟨.gf2,rfl⟩
    (.ret (Nat.le_refl 2) (.phiVar (.here rfl) .nil))

theorem doubleJump_rejected : ¬ Admit jumpScope doubleJump := by
  intro h
  exact Bool.noConfusion h.2.2

end Aurora.Core.ArenaDecoder.Examples
end
