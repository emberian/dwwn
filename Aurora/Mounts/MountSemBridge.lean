module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Link.SemanticType.Core

/-!
# Staged ISA blocks

Stage a static image into (PC, decoded instruction) pairs. The checker revalidates
each pair in the *current* valuation, including after stores and mode switches.
A program can therefore use unified memory without a global code-immutability
axiom. Successful runs contain only clean observations. The linker additionally
requires equality of the entire traces, including addresses and cycle counts.
-/

set_option autoImplicit false
public section
namespace Aurora.Mounts.MountSemBridge

open Aurora.Core.Umem Aurora.Lift Aurora.Link

variable {M : Machine} {Sig : MachineSig}

/-- Fallthrough staging accounts for instructions occupying multiple words.
The returned PC is the first address outside the block. -/
@[expose] def lowerIsaSteps {Addr Op : Type} (img : StaticImage Addr Op)
    (advance : Addr → Op → Addr) :
    Nat → Addr → Option (List (Addr × Op) × Addr)
  | 0, pc => some ([], pc)
  | n + 1, pc => do
    let op ← img.lookup pc
    let (rest, stop) ← lowerIsaSteps img advance n (advance pc op)
    return ((pc, op) :: rest, stop)

theorem lowerIsaSteps_length {Addr Op : Type} (img : StaticImage Addr Op)
    (advance : Addr → Op → Addr) (n : Nat) (pc : Addr)
    (ops : List (Addr × Op)) (stop : Addr)
    (h : lowerIsaSteps img advance n pc = some (ops, stop)) :
    ops.length = n := by
  induction n generalizing pc ops with
  | zero =>
    obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj h)
    rfl
  | succ n ih =>
    rw [lowerIsaSteps] at h
    cases hf : img.lookup pc with
    | none => rw [hf] at h; cases h
    | some op =>
      rw [hf] at h
      dsimp only [Bind.bind, Option.bind] at h
      cases ht : lowerIsaSteps img advance n (advance pc op) with
      | none => rw [ht] at h; cases h
      | some pair =>
        obtain ⟨tail, endPc⟩ := pair
        rw [ht] at h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
        exact congrArg Nat.succ (ih _ _ ht)

/-- `Table.sound` supplies transition refinement. This extra law permits the
checker to fetch from a valuation, without reconstructing hidden state.
A validator may reject stale code, but every accepted operation must be
the one fetched by the reference machine. -/
@[expose] def TableRefinesRef (T : Table M Sig) (fetch : Sig.Val → Option M.Op) : Prop :=
  ∀ s op, fetch (T.enc s) = some op → M.fetch s = some op

variable [DecidableEq M.Op]

/-- One traversal of the staged instructions. Wrong PC, stale code, unsafe
observations and non-`next` outcomes all reject the certificate. -/
@[expose] def runStepList (T : Table M Sig) (fetch : Sig.Val → Option M.Op) :
    List (Sig.Addr × M.Op) → Sig.Val → Option (Sig.Val × List (IsaStepObs Sig.Addr))
  | [], v => some (v, [])
  | (pc, op) :: rest, v =>
    if Sig.addrEq v.pc pc && decide (fetch v = some op) then
      let out := evalStepRegion (T.sem op) v
      if out.2.isClean then
        match out.1 with
        | .next u =>
          match runStepList T fetch rest u with
          | some (w, tr) => some (w, out.2 :: tr)
          | none => none
        | _ => none
      else none
    else none

/-- A local proof rule for clients with symbolic register values. -/
theorem runStepList_cons (T : Table M Sig) (fetch : Sig.Val → Option M.Op)
    {v mid w : Sig.Val} {pc : Sig.Addr} {op : M.Op} {rest : List (Sig.Addr × M.Op)}
    {obs : IsaStepObs Sig.Addr} {tr : List (IsaStepObs Sig.Addr)}
    (hp : v.pc = pc) (hf : fetch v = some op)
    (he : evalStepRegion (T.sem op) v = (.next mid, obs))
    (hc : obs.isClean = true) (ht : runStepList T fetch rest mid = some (w, tr)) :
    runStepList T fetch ((pc, op) :: rest) v = some (w, obs :: tr) := by
  rw [runStepList, (Sig.addrEq_iff _ _).mpr hp, decide_eq_true hf]
  simp only [Bool.true_and, ↓reduceIte, he, hc, ht]

omit [DecidableEq M.Op] in
/-- Erasure of a traced execution recovers the uninstrumented reference run. -/
theorem forgetTracedSteps (T : Table M Sig) (n : Nat) (s t : M.State)
    (tr : List (IsaStepObs Sig.Addr)) (h : runTracedSteps T n s = some (t, tr)) :
    runMachineSteps M n s = some t := by
  induction n generalizing s tr with
  | zero =>
    exact congrArg some (Prod.mk.inj (Option.some.inj h)).1
  | succ n ih =>
    rw [runTracedSteps] at h
    cases hf : M.fetch s <;> rw [hf] at h
    · cases h
    dsimp only at h
    cases hs : M.step s <;> rw [hs] at h
    case next mid =>
      dsimp only at h
      cases hr : runTracedSteps T n mid with
      | none => rw [hr] at h; cases h
      | some pair =>
        obtain ⟨u, tail⟩ := pair
        rw [hr] at h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
        rw [runMachineSteps, hs]
        exact ih mid tail hr
    all_goals cases h

/-- Simulation by a single list induction. No sequence of named machine
states or assumptions about successful reference execution is required. -/
theorem runTracedSteps_straightLine_of_stepList
    (T : Table M Sig) (fetch : Sig.Val → Option M.Op) (hf : TableRefinesRef T fetch)
    (ops : List (Sig.Addr × M.Op)) (s : M.State) (v : Sig.Val) (tr : List (IsaStepObs Sig.Addr))
    (h : runStepList T fetch ops (T.enc s) = some (v, tr)) :
    ∃ t, runTracedSteps T ops.length s = some (t, tr) ∧
      T.enc t = v ∧ AllObsClean tr = true ∧ tr.length = ops.length := by
  induction ops generalizing s tr with
  | nil =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact ⟨s, rfl, rfl, rfl, rfl⟩
  | cons row rest ih =>
    obtain ⟨pc, op⟩ := row
    rw [runStepList] at h
    split at h
    · rename_i hguard
      rw [Bool.and_eq_true] at hguard
      have hfetch : M.fetch s = some op :=
        hf s op (of_decide_eq_true hguard.2)
      dsimp only at h
      split at h
      · rename_i clean
        have hs := T.sound s op hfetch
        rw [← hs] at h
        cases hm : M.step s <;> rw [hm] at h
        case next mid =>
          dsimp only [IsaStepOutcome.mapState] at h
          cases ht : runStepList T fetch rest (T.enc mid) with
          | none => rw [ht] at h; cases h
          | some pair =>
            obtain ⟨w, tail⟩ := pair
            rw [ht] at h
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
            obtain ⟨t, hr, he, hc, hl⟩ := ih mid tail ht
            refine ⟨t, ?_, he, ?_, congrArg Nat.succ hl⟩
            · rw [List.length_cons, runTracedSteps, hfetch]
              dsimp only
              rw [hm]
              dsimp only
              rw [hr]
            · rw [AllObsClean, List.all_cons, Bool.and_eq_true]
              exact ⟨clean, hc⟩
        all_goals cases h
      · cases h
    · cases h

/-- Transfer a sequence of checked loop cuts to a single machine execution.
Each cut rechecks its entry PC and code in the state left by the last cut. -/
theorem runTracedSteps_of_stepList_cuts
    (T : Table M Sig) (fetch : Sig.Val → Option M.Op) (hf : TableRefinesRef T fetch)
    (ops : List (Sig.Addr × M.Op)) (n : Nat) (s : M.State)
    (v : Sig.Val) (tr : List (IsaStepObs Sig.Addr))
    (h : runTableCuts (runStepList T fetch ops) n (T.enc s) = some (v, tr)) :
    ∃ t, runTracedSteps T (ops.length * n) s = some (t, tr) ∧
      T.enc t = v ∧ AllObsClean tr = true := by
  induction n generalizing s tr with
  | zero =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact ⟨s, rfl, rfl, rfl⟩
  | succ n ih =>
    rw [runTableCuts] at h
    cases hcut : runStepList T fetch ops (T.enc s) with
    | none => rw [hcut] at h; cases h
    | some pair =>
      obtain ⟨mid, head⟩ := pair
      rw [hcut] at h
      obtain ⟨u, ru, rfl, cu, _⟩ :=
        runTracedSteps_straightLine_of_stepList T fetch hf ops s mid head hcut
      dsimp only at h
      cases hr : runTableCuts (runStepList T fetch ops) n (T.enc u) with
      | none => rw [hr] at h; cases h
      | some pair =>
        obtain ⟨w, tail⟩ := pair
        rw [hr] at h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
        obtain ⟨t, rt, he, ct⟩ := ih u tail hr
        rw [Nat.mul_succ, Nat.add_comm]
        exact ⟨t, runTracedSteps_append T _ _ s u t head tail ru rt, he,
          allObsClean_append_pub head tail cu ct⟩

/-- Assumptions available when verifying the staged code on two inputs. -/
@[expose] def BlockPre (cc : CallingConv Sig) (entry : Sig.Addr)
    (Φ : Prop) (τ : SemTypeSpec Sig.Val) (Δ frame total : UmemView) (v w : Sig.Val) : Prop :=
  Φ ∧ SplitView total Δ frame ∧ v.pc = entry ∧ w.pc = entry ∧ τ.ViewRel Δ v w ∧
  ∀ r, r ∈ cc.calleeSaved → v.regs r = w.regs r

/-- Postcondition on valuations. Both runs keep the caller's frame, but
the callee may change its own view. -/
@[expose] def BlockPost (cc : CallingConv Sig) (exit : Sig.Addr)
    (σ : SemTypeSpec Sig.Val) (frame : UmemView) (v w a b : Sig.Val) : Prop :=
  ∃ Δ' total', a.pc = exit ∧ b.pc = exit ∧ SplitView total' Δ' frame ∧
    cc.frameRel frame v a ∧ cc.frameRel frame w b ∧ σ.ViewRel Δ' a b ∧
    (∀ r, r ∈ cc.calleeSaved → a.regs r = v.regs r ∧ b.regs r = w.regs r) ∧
    (∀ r, r ∈ cc.scratchZero → a.regs r = Sig.zeroWord ∧ b.regs r = Sig.zeroWord)

/-- A relational Hoare triple over the executable table alone. The schedule
may depend on public inputs. No concrete machine run appears in the premises. -/
@[expose] def StagedBlockSpec (T : Table M Sig) (fetch : Sig.Val → Option M.Op)
    (ops : List (Sig.Addr × M.Op)) (cc : CallingConv Sig) (entry exit : Sig.Addr)
    (Φ : Prop) (τ σ : SemTypeSpec Sig.Val) (B : WcetBudget) : Prop :=
  τ.secrecy.le σ.secrecy = true ∧ ops.length ≤ B.maxSteps ∧
  ∀ Δ frame total v w, BlockPre cc entry Φ τ Δ frame total v w →
    ∃ a b tr, runStepList T fetch ops v = some (a, tr) ∧
      runStepList T fetch ops w = some (b, tr) ∧
      totalObsAccesses tr ≤ B.maxMemAccesses ∧ totalObsCommits tr ≤ B.maxCoins ∧
      BlockPost cc exit σ frame v w a b

/-- Lift a checked relational table program to semantic function membership. -/
theorem stagedIsaBlock_inhabitsSemFn
    (T : Table M Sig) (fetch : Sig.Val → Option M.Op) (hf : TableRefinesRef T fetch)
    (ops : List (Sig.Addr × M.Op)) {cc : CallingConv Sig} {entry exit : Sig.Addr}
    {Φ : Prop} {τ σ : SemTypeSpec Sig.Val} {B : WcetBudget}
    (spec : StagedBlockSpec T fetch ops cc entry exit Φ τ σ B) :
    InhabitsSemFn T cc entry exit Φ τ σ B := by
  obtain ⟨flow, bound, check⟩ := spec
  refine ⟨flow, ?_⟩
  intro s t Δ frame total hΦ split ps pt rel saved
  obtain ⟨a, b, tr, hl, hr, access, coins, Δ', total', post⟩ :=
    check Δ frame total (T.enc s) (T.enc t) ⟨hΦ, split, ps, pt, rel, saved⟩
  obtain ⟨s', rs, rfl, clean, _⟩ :=
    runTracedSteps_straightLine_of_stepList T fetch hf ops s a tr hl
  obtain ⟨t', rt, rfl, _, _⟩ :=
    runTracedSteps_straightLine_of_stepList T fetch hf ops t b tr hr
  exact ⟨ops.length, s', t', tr, Δ', total', rs, rt, bound, access, coins, clean, post⟩

end Aurora.Mounts.MountSemBridge
end
