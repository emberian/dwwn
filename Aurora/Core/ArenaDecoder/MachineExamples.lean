module
public import Aurora.Core.ArenaDecoder.Contract

/-! # Programs exercising the arena export boundary

The examples use the same machine evaluator for legal programs and
trapping programs. A failed runtime demand is distinct from rejection
of a reusable ticket at the static boundary.
-/

public section
namespace Aurora.Core.ArenaDecoder.Examples
open Aurora.Core.Syntax

@[expose] def publicWord : Scope stdAlgSig := ⟨[], [], 0, 0, .word 64, .pub⟩

@[expose] def load : Body publicWord :=
  .memLoad 4 .b8 .lin (by decide) .nil (.litAddr 9#64 .nil)
    (.ret (Nat.le_refl 0) (.deltaVar (.here rfl rfl .nil)))

theorem load_admit : Admit publicWord load := ⟨rfl,rfl,rfl⟩

theorem load_run (st : MachineState) :
    evalSem .nil .nil {st with meter := 1} load =
      (.ok (st.mem 4 9#64) {st with meter := 0},
       {StepObs.empty with memAccesses := [⟨4,9#64,8,false⟩]}) := rfl

@[expose] def readAdd : Body publicWord :=
  .readReg 5 .lin (by decide)
    (.ret (Nat.le_refl 0) (.bvBin .add
      (.cons (g₁ := .lin) (g₂ := .zero) (by decide) rfl .nil)
      (.deltaVar (.here rfl rfl .nil)) (.litWord 7#64 (.cons rfl .nil))))

theorem readAdd_admit : Admit publicWord readAdd := ⟨rfl,rfl,rfl⟩

theorem readAdd_run (st : MachineState) :
    evalSem .nil .nil st readAdd = (.ok (st.regs 5 + 7#64) st, StepObs.empty) := rfl

@[expose] def choiceScope (s : SecrecyLabel) : Scope stdAlgSig :=
  ⟨[(.bool,.hid)], [], 0, 0, .bool, s⟩

/-- The same hidden guard is safe only when both returns stay hidden. -/
@[expose] def choose (s : SecrecyLabel) : Body (choiceScope s) :=
  .gammaMux (secCond := .hid) .nil (.phiVar (.here rfl) .nil)
    (.ret (Nat.le_refl 0) (.litBool true .nil))
    (.ret (Nat.le_refl 0) (.litBool false .nil))

theorem choose_hidden_admit : Admit (choiceScope .hid) (choose .hid) := ⟨rfl,rfl,rfl⟩

theorem choose_public_rejected : ¬ Admit (choiceScope .pub) (choose .pub) := by
  intro h
  exact Bool.noConfusion h.1

theorem choose_hidden_run (secret : Bool) (st : MachineState) :
    evalSem (.cons (ty := .bool) (sec := .hid) secret .nil) .nil st (choose .hid) =
      (.ok secret st, {StepObs.empty with secretDepBranch := true}) := by
  cases secret <;> rfl

@[expose] def commitScope : Scope stdAlgSig := ⟨[(.word 64,.pub)], [], 3, 3, .word 64, .pub⟩

@[expose] def commit (holder : CommitHolder) (tag : UInt64) : Body commitScope :=
  .shiftCommit (a := .word 64) (secA := .pub) holder tag .lin (by decide) .nil
    (.phiVar (.here rfl) .nil)
    (.ret (Nat.le_refl 3) (.readCommitted (.deltaVar (.here rfl rfl .nil))))

theorem commit_admit (holder : CommitHolder) (tag : UInt64) :
    Admit commitScope (commit holder tag) := ⟨rfl,rfl,rfl⟩

theorem commit_run (tag : UInt64) (value : BitVec 64) (st : MachineState) :
    let words := tag :: UInt64.ofNat (3 + st.phaseOffset) ::
      (Ty.word (Sig := stdAlgSig) 64).encodeWords value
    evalSem (.cons (ty := .word 64) (sec := .pub) value .nil) .nil st (commit .localProver tag) =
      (.ok value {st with transcript := st.transcript ++ words},
       {StepObs.empty with transcriptCount := words.length}) := rfl

end Aurora.Core.ArenaDecoder.Examples
end
