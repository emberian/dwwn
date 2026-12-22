module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/
public import Aurora.OS.Soonvar.LVarSemantics

/-!
# Pools of tasks over many LVars

`LVarSemantics` schedules two operations on one cell. Here a store holds one
cell per location, each over its own lattice, and a pool is a tree of tasks.
A task is a resumption: its next operation may depend on every earlier reply,
and a continuation may split into two tasks. The scheduler is a relation, so
every statement below quantifies over all interleavings.

* `lvar_pool_deterministic`. With puts and threshold reads only, any two
  complete runs end in the same store and the same pool, or both fault.
* `lvar_pool_quasi_deterministic`. With `freeze` and `freezeAt` added, two
  complete runs agree or one of them faults, provided no read uses a frozen
  threshold and no continuation inspects the value a seal returned.
* Three closed pools show that neither premise can be dropped, and that
  `freezeAfter` on a fixed handler snapshot is not quasi-deterministic either.
-/

public section
namespace Aurora.OS.Soonvar

/-! ## Complete runs of a transition system that can fault -/

/-- A run to the end. `some c` is a configuration with no step and no fault,
which includes a pool blocked forever. `none` is the error configuration. -/
inductive CompleteRun {C : Type} (Step : C → C → Prop) (Faults : C → Prop) :
    C → Option C → Prop where
  | stuck {c : C} : (∀ d, ¬Step c d) → ¬Faults c → CompleteRun Step Faults c (some c)
  | fault {c : C} : Faults c → CompleteRun Step Faults c none
  | step {c d : C} {o : Option C} :
      Step c d → CompleteRun Step Faults d o → CompleteRun Step Faults c o

/-- Two different steps rejoin in one step each, or both successors fault. A
pending fault survives every step of the others. -/
structure FaultingDiamond {C : Type} (Step : C → C → Prop) (Faults : C → Prop)
    (Inv : C → Prop) : Prop where
  inv_step : ∀ {c d : C}, Inv c → Step c d → Inv d
  diamond : ∀ {c c₁ c₂ : C}, Inv c → Step c c₁ → Step c c₂ →
    c₁ = c₂ ∨ (∃ e, Step c₁ e ∧ Step c₂ e) ∨ (Faults c₁ ∧ Faults c₂)
  fault_persists : ∀ {c d : C}, Inv c → Faults c → Step c d → Faults d

section Abstract
variable {C : Type} {Step : C → C → Prop} {Faults : C → Prop} {Inv : C → Prop}

theorem CompleteRun.fault_absorbs (h : FaultingDiamond Step Faults Inv) {c : C} {o : Option C}
    (run : CompleteRun Step Faults c o) : Inv c → Faults c → o = none := by
  induction run with
  | stuck _ ok => intro _ bad; exact absurd bad ok
  | fault _ => intro _ _; rfl
  | step s _ ih => intro inv bad; exact ih (h.inv_step inv s) (h.fault_persists inv bad s)

/-- Every successor of a configuration has a complete run to the same outcome. -/
theorem CompleteRun.after_step (h : FaultingDiamond Step Faults Inv) {c : C} {o : Option C}
    (run : CompleteRun Step Faults c o) :
    ∀ {d : C}, Inv c → Step c d → CompleteRun Step Faults d o := by
  induction run with
  | stuck none _ => intro d _ s; exact absurd s (none d)
  | fault bad => intro d inv s; exact .fault (h.fault_persists inv bad s)
  | step s rest ih =>
    intro d inv sd
    rcases h.diamond inv s sd with same | ⟨e, s₁, s₂⟩ | ⟨f₁, f₂⟩
    · subst same; exact rest
    · exact .step s₂ (ih (h.inv_step inv s) s₁)
    · have gone := CompleteRun.fault_absorbs h rest (h.inv_step inv s) f₁
      subst gone
      exact .fault f₂

/-- All complete runs from one configuration have the same outcome. -/
theorem CompleteRun.deterministic (h : FaultingDiamond Step Faults Inv) {c : C} {o₂ : Option C}
    (r₂ : CompleteRun Step Faults c o₂) :
    ∀ {o₁ : Option C}, Inv c → CompleteRun Step Faults c o₁ → o₁ = o₂ := by
  induction r₂ with
  | stuck none ok =>
    intro o₁ _ r₁
    cases r₁ with
    | stuck _ _ => rfl
    | fault bad => exact absurd bad ok
    | step s _ => exact absurd s (none _)
  | fault bad => intro o₁ inv r₁; exact CompleteRun.fault_absorbs h r₁ inv bad
  | step s _ ih => intro o₁ inv r₁; exact ih (h.inv_step inv s) (CompleteRun.after_step h r₁ inv s)

end Abstract

/-! ## Stores, tasks and the scheduler relation -/

/-- One lattice per location. -/
structure LVarFamily (ι : Type) where
  L : ι → Type
  decEq : ∀ i, DecidableEq (L i)
  lat : ∀ i, LVarLattice (L i)

instance LVarFamily.instDecidableEq {ι : Type} (F : LVarFamily ι) (i : ι) :
    DecidableEq (F.L i) := F.decEq i

/-- The same lattice at every location. -/
abbrev LVarFamily.const (ι : Type) (L : Type) [d : DecidableEq L] (lat : LVarLattice L) :
    LVarFamily ι := ⟨fun _ => L, fun _ => d, fun _ => lat⟩

abbrev LVarFamily.Cell {ι : Type} (F : LVarFamily ι) (i : ι) : Type := SoonvarState (F.L i)

abbrev LVarFamily.Reply {ι : Type} (F : LVarFamily ι) (i : ι) : Type :=
  Option (LVarThreshold (F.L i))

abbrev LVarStore {ι : Type} (F : LVarFamily ι) : Type := (i : ι) → F.Cell i

@[expose] def LVarStore.set {ι : Type} [DecidableEq ι] {F : LVarFamily ι} (σ : LVarStore F)
    (i : ι) (c : F.Cell i) : LVarStore F :=
  fun j => if h : j = i then h ▸ c else σ j

section Store
variable {ι : Type} [DecidableEq ι] {F : LVarFamily ι}

theorem LVarStore.set_same (σ : LVarStore F) (i : ι) (c : F.Cell i) : σ.set i c i = c := by
  simp [LVarStore.set]

theorem LVarStore.set_other (σ : LVarStore F) (i : ι) (c : F.Cell i) {j : ι} (h : j ≠ i) :
    σ.set i c j = σ j := by
  simp [LVarStore.set, h]

theorem LVarStore.set_set (σ : LVarStore F) (i : ι) (a b : F.Cell i) :
    (σ.set i a).set i b = σ.set i b := by
  funext j
  by_cases h : j = i
  · subst h; rw [LVarStore.set_same, LVarStore.set_same]
  · rw [LVarStore.set_other _ _ _ h, LVarStore.set_other _ _ _ h, LVarStore.set_other _ _ _ h]

theorem LVarStore.set_comm (σ : LVarStore F) {i j : ι} (a : F.Cell i) (b : F.Cell j)
    (h : i ≠ j) : (σ.set i a).set j b = (σ.set j b).set i a := by
  funext k
  by_cases hj : k = j
  · subst hj
    rw [LVarStore.set_same, LVarStore.set_other _ _ _ (fun e => h e.symm), LVarStore.set_same]
  · by_cases hi : k = i
    · subst hi
      rw [LVarStore.set_other _ _ _ hj, LVarStore.set_same, LVarStore.set_same]
    · rw [LVarStore.set_other _ _ _ hj, LVarStore.set_other _ _ _ hi,
        LVarStore.set_other _ _ _ hi, LVarStore.set_other _ _ _ hj]

end Store

/-- A pool of tasks. `op` runs one operation at one location and continues
with its reply. `par` holds two tasks, so a continuation that returns `par`
forks. The `done` leaves of the final tree are the tasks' results. -/
inductive LVarProc {ι : Type} (F : LVarFamily ι) (R : Type) : Type where
  | done (result : R)
  | op (i : ι) (o : LVarOp (F.L i)) (k : F.Reply i → LVarProc F R)
  | par (left right : LVarProc F R)

/-- What one operation does to one cell. `none` blocks. -/
abbrev CellSem {ι : Type} (F : LVarFamily ι) : Type :=
  (i : ι) → F.Cell i → LVarOp (F.L i) → Option (Except LVarFault (F.Cell i × F.Reply i))

@[expose] def lvarCellSem {ι : Type} (F : LVarFamily ι) : CellSem F :=
  fun i st o => stepLVar (F.lat i) st o

/-- One task takes one step. Which task is not determined. -/
inductive PoolStep {ι : Type} [DecidableEq ι] {F : LVarFamily ι} {R : Type} (sem : CellSem F) :
    LVarStore F → LVarProc F R → LVarStore F → LVarProc F R → Prop where
  | op {σ : LVarStore F} {i : ι} {o : LVarOp (F.L i)} {k : F.Reply i → LVarProc F R}
      {cell : F.Cell i} {v : F.Reply i} :
      sem i (σ i) o = some (.ok (cell, v)) → PoolStep sem σ (.op i o k) (σ.set i cell) (k v)
  | parL {σ σ' : LVarStore F} {l l' r : LVarProc F R} :
      PoolStep sem σ l σ' l' → PoolStep sem σ (.par l r) σ' (.par l' r)
  | parR {σ σ' : LVarStore F} {l r r' : LVarProc F R} :
      PoolStep sem σ r σ' r' → PoolStep sem σ (.par l r) σ' (.par l r')

/-- Some task's next operation faults. -/
inductive PoolFaults {ι : Type} [DecidableEq ι] {F : LVarFamily ι} {R : Type} (sem : CellSem F) :
    LVarStore F → LVarProc F R → Prop where
  | op {σ : LVarStore F} {i : ι} {o : LVarOp (F.L i)} {k : F.Reply i → LVarProc F R}
      {e : LVarFault} : sem i (σ i) o = some (.error e) → PoolFaults sem σ (.op i o k)
  | parL {σ : LVarStore F} {l r : LVarProc F R} :
      PoolFaults sem σ l → PoolFaults sem σ (.par l r)
  | parR {σ : LVarStore F} {l r : LVarProc F R} :
      PoolFaults sem σ r → PoolFaults sem σ (.par l r)

/-- Complete runs of a pool under every schedule. -/
abbrev PoolRuns {ι : Type} [DecidableEq ι] {F : LVarFamily ι} {R : Type} (sem : CellSem F)
    (σ : LVarStore F) (P : LVarProc F R) (o : Option (LVarStore F × LVarProc F R)) : Prop :=
  CompleteRun (fun c d => PoolStep sem c.1 c.2 d.1 d.2) (fun c => PoolFaults sem c.1 c.2) (σ, P) o

/-- A condition on every operation a pool can reach, with its continuation. -/
abbrev OpGood {ι : Type} (F : LVarFamily ι) (R : Type) : Type :=
  (i : ι) → LVarOp (F.L i) → (F.Reply i → LVarProc F R) → Prop

inductive LVarProc.All {ι : Type} {F : LVarFamily ι} {R : Type} (good : OpGood F R) :
    LVarProc F R → Prop where
  | done (r : R) : LVarProc.All good (.done r)
  | op {i : ι} {o : LVarOp (F.L i)} {k : F.Reply i → LVarProc F R} :
      good i o k → (∀ v, LVarProc.All good (k v)) → LVarProc.All good (.op i o k)
  | par {l r : LVarProc F R} :
      LVarProc.All good l → LVarProc.All good r → LVarProc.All good (.par l r)

/-- What the pool theorem needs from two operations on one cell. The
continuations appear because a reply may change when the order does, as long
as the task continues the same way. -/
structure CellConfluence {ι : Type} {F : LVarFamily ι} {R : Type} (sem : CellSem F)
    (inv : (i : ι) → F.Cell i → Prop) (good : OpGood F R) : Prop where
  inv_step : ∀ {i : ι} {st s : F.Cell i} {o : LVarOp (F.L i)} {k : F.Reply i → LVarProc F R}
    {v : F.Reply i}, inv i st → good i o k → sem i st o = some (.ok (s, v)) → inv i s
  diamond : ∀ {i : ι} {st s t : F.Cell i} {a b : LVarOp (F.L i)}
    {ka kb : F.Reply i → LVarProc F R} {va vb : F.Reply i},
    inv i st → good i a ka → good i b kb →
    sem i st a = some (.ok (s, va)) → sem i st b = some (.ok (t, vb)) →
    (∃ u va' vb', sem i s b = some (.ok (u, vb')) ∧ sem i t a = some (.ok (u, va')) ∧
      kb vb' = kb vb ∧ ka va' = ka va) ∨
    ((∃ e, sem i s b = some (.error e)) ∧ ∃ e, sem i t a = some (.error e))
  fault_persists : ∀ {i : ι} {st t : F.Cell i} {a b : LVarOp (F.L i)}
    {ka kb : F.Reply i → LVarProc F R} {vb : F.Reply i} {e : LVarFault},
    inv i st → good i a ka → good i b kb →
    sem i st a = some (.error e) → sem i st b = some (.ok (t, vb)) →
    ∃ e', sem i t a = some (.error e')

section Lift
variable {ι : Type} [DecidableEq ι] {F : LVarFamily ι} {R : Type} {sem : CellSem F}
  {inv : (i : ι) → F.Cell i → Prop} {good : OpGood F R}

omit [DecidableEq ι] in
theorem LVarProc.All.left {l r : LVarProc F R} (h : LVarProc.All good (.par l r)) :
    LVarProc.All good l := by
  cases h; assumption

omit [DecidableEq ι] in
theorem LVarProc.All.right {l r : LVarProc F R} (h : LVarProc.All good (.par l r)) :
    LVarProc.All good r := by
  cases h; assumption

omit [DecidableEq ι] in
theorem LVarProc.All.head {i : ι} {o : LVarOp (F.L i)} {k : F.Reply i → LVarProc F R}
    (h : LVarProc.All good (.op i o k)) : good i o k := by
  cases h; assumption

omit [DecidableEq ι] in
theorem LVarProc.All.tail {i : ι} {o : LVarOp (F.L i)} {k : F.Reply i → LVarProc F R}
    (h : LVarProc.All good (.op i o k)) (v : F.Reply i) : LVarProc.All good (k v) := by
  cases h with
  | op _ rest => exact rest v

/-- One enabled operation against a step of a different task. -/
private theorem leaf_cross (hc : CellConfluence sem inv good) {i : ι} {a : LVarOp (F.L i)}
    {ka : F.Reply i → LVarProc F R} {ca : F.Cell i} {va : F.Reply i} (ga : good i a ka)
    {σ σ₂ : LVarStore F} {r r' : LVarProc F R} (hr : PoolStep sem σ r σ₂ r') :
    (∀ j, inv j (σ j)) → sem i (σ i) a = some (.ok (ca, va)) → LVarProc.All good r →
    (∃ σ₃, PoolStep sem (σ.set i ca) r σ₃ r' ∧ PoolStep sem σ₂ (.op i a ka) σ₃ (ka va)) ∨
    (PoolFaults sem (σ.set i ca) r ∧ PoolFaults sem σ₂ (.op i a ka)) := by
  induction hr with
  | @op j b kb cb vb hb =>
    intro hσ ha gr
    by_cases hij : i = j
    · subst hij
      rcases hc.diamond (hσ i) ga gr.head ha hb with
        ⟨u, va', vb', hsb, hta, ekb, eka⟩ | ⟨⟨e₁, f₁⟩, ⟨e₂, f₂⟩⟩
      · have s₁ : PoolStep sem (σ.set i ca) (.op i b kb) ((σ.set i ca).set i u) (kb vb') :=
          .op (by rw [LVarStore.set_same]; exact hsb)
        have s₂ : PoolStep sem (σ.set i cb) (.op i a ka) ((σ.set i cb).set i u) (ka va') :=
          .op (by rw [LVarStore.set_same]; exact hta)
        rw [LVarStore.set_set, ekb] at s₁
        rw [LVarStore.set_set, eka] at s₂
        exact .inl ⟨_, s₁, s₂⟩
      · exact .inr ⟨.op (e := e₁) (by rw [LVarStore.set_same]; exact f₁),
          .op (e := e₂) (by rw [LVarStore.set_same]; exact f₂)⟩
    · have s₁ : PoolStep sem (σ.set i ca) (.op j b kb) ((σ.set i ca).set j cb) (kb vb) :=
        .op (by rw [LVarStore.set_other _ _ _ (fun e => hij e.symm)]; exact hb)
      have s₂ : PoolStep sem (σ.set j cb) (.op i a ka) ((σ.set j cb).set i ca) (ka va) :=
        .op (by rw [LVarStore.set_other _ _ _ hij]; exact ha)
      rw [← LVarStore.set_comm σ ca cb hij] at s₂
      exact .inl ⟨_, s₁, s₂⟩
  | parL _ ih =>
    intro hσ ha gr
    rcases ih hσ ha gr.left with ⟨σ₃, s₁, s₂⟩ | ⟨f₁, f₂⟩
    · exact .inl ⟨σ₃, .parL s₁, s₂⟩
    · exact .inr ⟨.parL f₁, f₂⟩
  | parR _ ih =>
    intro hσ ha gr
    rcases ih hσ ha gr.right with ⟨σ₃, s₁, s₂⟩ | ⟨f₁, f₂⟩
    · exact .inl ⟨σ₃, .parR s₁, s₂⟩
    · exact .inr ⟨.parR f₁, f₂⟩

/-- Steps of two different tasks, from one store. -/
private theorem step_cross (hc : CellConfluence sem inv good) {σ σ₁ : LVarStore F}
    {l l' : LVarProc F R} (hl : PoolStep sem σ l σ₁ l') :
    ∀ {r r' : LVarProc F R} {σ₂ : LVarStore F}, (∀ j, inv j (σ j)) → LVarProc.All good l →
    PoolStep sem σ r σ₂ r' → LVarProc.All good r →
    (∃ σ₃, PoolStep sem σ₁ r σ₃ r' ∧ PoolStep sem σ₂ l σ₃ l') ∨
    (PoolFaults sem σ₁ r ∧ PoolFaults sem σ₂ l) := by
  induction hl with
  | op ha => intro r r' σ₂ hσ gl hr gr; exact leaf_cross hc gl.head hr hσ ha gr
  | parL _ ih =>
    intro r r' σ₂ hσ gl hr gr
    rcases ih hσ gl.left hr gr with ⟨σ₃, s₁, s₂⟩ | ⟨f₁, f₂⟩
    · exact .inl ⟨σ₃, s₁, .parL s₂⟩
    · exact .inr ⟨f₁, .parL f₂⟩
  | parR _ ih =>
    intro r r' σ₂ hσ gl hr gr
    rcases ih hσ gl.right hr gr with ⟨σ₃, s₁, s₂⟩ | ⟨f₁, f₂⟩
    · exact .inl ⟨σ₃, s₁, .parR s₂⟩
    · exact .inr ⟨f₁, .parR f₂⟩

private theorem leaf_fault_cross (hc : CellConfluence sem inv good) {i : ι} {a : LVarOp (F.L i)}
    {ka : F.Reply i → LVarProc F R} {e : LVarFault} (ga : good i a ka)
    {σ σ₂ : LVarStore F} {r r' : LVarProc F R} (hr : PoolStep sem σ r σ₂ r') :
    (∀ j, inv j (σ j)) → sem i (σ i) a = some (.error e) → LVarProc.All good r →
    PoolFaults sem σ₂ (.op i a ka) := by
  induction hr with
  | @op j b kb cb vb hb =>
    intro hσ ha gr
    by_cases hij : i = j
    · subst hij
      obtain ⟨e', f⟩ := hc.fault_persists (hσ i) ga gr.head ha hb
      exact .op (e := e') (by rw [LVarStore.set_same]; exact f)
    · exact .op (e := e) (by rw [LVarStore.set_other _ _ _ hij]; exact ha)
  | parL _ ih => intro hσ ha gr; exact ih hσ ha gr.left
  | parR _ ih => intro hσ ha gr; exact ih hσ ha gr.right

/-- A pending fault in one task survives a step of another. -/
private theorem fault_cross (hc : CellConfluence sem inv good) {σ : LVarStore F}
    {l : LVarProc F R} (hf : PoolFaults sem σ l) :
    ∀ {r r' : LVarProc F R} {σ₂ : LVarStore F}, (∀ j, inv j (σ j)) → LVarProc.All good l →
    PoolStep sem σ r σ₂ r' → LVarProc.All good r → PoolFaults sem σ₂ l := by
  induction hf with
  | op ha => intro r r' σ₂ hσ gl hr gr; exact leaf_fault_cross hc gl.head hr hσ ha gr
  | parL _ ih => intro r r' σ₂ hσ gl hr gr; exact .parL (ih hσ gl.left hr gr)
  | parR _ ih => intro r r' σ₂ hσ gl hr gr; exact .parR (ih hσ gl.right hr gr)

theorem PoolStep.diamond (hc : CellConfluence sem inv good) {σ σ₁ : LVarStore F}
    {P P₁ : LVarProc F R} (h₁ : PoolStep sem σ P σ₁ P₁) :
    ∀ {σ₂ : LVarStore F} {P₂ : LVarProc F R}, (∀ j, inv j (σ j)) → LVarProc.All good P →
    PoolStep sem σ P σ₂ P₂ →
    (σ₁ = σ₂ ∧ P₁ = P₂) ∨ (∃ σ₃ P₃, PoolStep sem σ₁ P₁ σ₃ P₃ ∧ PoolStep sem σ₂ P₂ σ₃ P₃) ∨
    (PoolFaults sem σ₁ P₁ ∧ PoolFaults sem σ₂ P₂) := by
  induction h₁ with
  | op ha =>
    intro σ₂ P₂ _ _ h₂
    cases h₂ with
    | op hb =>
      have same := Prod.mk.inj (Except.ok.inj (Option.some.inj (ha.symm.trans hb)))
      rw [same.1, same.2]
      exact .inl ⟨rfl, rfl⟩
  | parL hl ih =>
    intro σ₂ P₂ hσ g h₂
    cases h₂ with
    | parL hl₂ =>
      rcases ih hσ g.left hl₂ with ⟨e₁, e₂⟩ | ⟨σ₃, P₃, s₁, s₂⟩ | ⟨f₁, f₂⟩
      · exact .inl ⟨e₁, by rw [e₂]⟩
      · exact .inr (.inl ⟨σ₃, _, .parL s₁, .parL s₂⟩)
      · exact .inr (.inr ⟨.parL f₁, .parL f₂⟩)
    | parR hr₂ =>
      rcases step_cross hc hl hσ g.left hr₂ g.right with ⟨σ₃, s₁, s₂⟩ | ⟨f₁, f₂⟩
      · exact .inr (.inl ⟨σ₃, _, .parR s₁, .parL s₂⟩)
      · exact .inr (.inr ⟨.parR f₁, .parL f₂⟩)
  | parR hr ih =>
    intro σ₂ P₂ hσ g h₂
    cases h₂ with
    | parL hl₂ =>
      rcases step_cross hc hl₂ hσ g.left hr g.right with ⟨σ₃, s₁, s₂⟩ | ⟨f₁, f₂⟩
      · exact .inr (.inl ⟨σ₃, _, .parL s₂, .parR s₁⟩)
      · exact .inr (.inr ⟨.parL f₂, .parR f₁⟩)
    | parR hr₂ =>
      rcases ih hσ g.right hr₂ with ⟨e₁, e₂⟩ | ⟨σ₃, P₃, s₁, s₂⟩ | ⟨f₁, f₂⟩
      · exact .inl ⟨e₁, by rw [e₂]⟩
      · exact .inr (.inl ⟨σ₃, _, .parR s₁, .parR s₂⟩)
      · exact .inr (.inr ⟨.parR f₁, .parR f₂⟩)

theorem PoolFaults.persists (hc : CellConfluence sem inv good) {σ : LVarStore F}
    {P : LVarProc F R} (hf : PoolFaults sem σ P) :
    ∀ {σ' : LVarStore F} {P' : LVarProc F R}, (∀ j, inv j (σ j)) → LVarProc.All good P →
    PoolStep sem σ P σ' P' → PoolFaults sem σ' P' := by
  induction hf with
  | op ha =>
    intro σ' P' _ _ hs
    cases hs with
    | op hb =>
      have clash := ha.symm.trans hb
      simp only [Option.some.injEq, reduceCtorEq] at clash
  | parL hf ih =>
    intro σ' P' hσ g hs
    cases hs with
    | parL hl => exact .parL (ih hσ g.left hl)
    | parR hr => exact .parL (fault_cross hc hf hσ g.left hr g.right)
  | parR hf ih =>
    intro σ' P' hσ g hs
    cases hs with
    | parL hl => exact .parR (fault_cross hc hf hσ g.right hl g.left)
    | parR hr => exact .parR (ih hσ g.right hr)

theorem PoolStep.inv_store
    (step_inv : ∀ {i : ι} {st s : F.Cell i} {o : LVarOp (F.L i)}
      {k : F.Reply i → LVarProc F R} {v : F.Reply i},
      inv i st → good i o k → sem i st o = some (.ok (s, v)) → inv i s)
    {σ σ' : LVarStore F} {P P' : LVarProc F R} (h : PoolStep sem σ P σ' P') :
    (∀ j, inv j (σ j)) → LVarProc.All good P → ∀ j, inv j (σ' j) := by
  induction h with
  | @op i o k cell v ha =>
    intro hσ g j
    by_cases hj : j = i
    · subst hj
      rw [LVarStore.set_same]
      exact step_inv (hσ j) g.head ha
    · rw [LVarStore.set_other _ _ _ hj]
      exact hσ j
  | parL _ ih => intro hσ g; exact ih hσ g.left
  | parR _ ih => intro hσ g; exact ih hσ g.right

theorem PoolStep.all_good {σ σ' : LVarStore F} {P P' : LVarProc F R}
    (h : PoolStep sem σ P σ' P') : LVarProc.All good P → LVarProc.All good P' := by
  induction h with
  | op _ => intro g; exact g.tail _
  | parL _ ih => intro g; exact .par (ih g.left) g.right
  | parR _ ih => intro g; exact .par g.left (ih g.right)

theorem pool_faultingDiamond (hc : CellConfluence sem inv good) :
    FaultingDiamond (fun c d : LVarStore F × LVarProc F R => PoolStep sem c.1 c.2 d.1 d.2)
      (fun c => PoolFaults sem c.1 c.2)
      (fun c => (∀ j, inv j (c.1 j)) ∧ LVarProc.All good c.2) where
  inv_step := fun ⟨hσ, g⟩ s =>
    ⟨PoolStep.inv_store hc.inv_step s hσ g, PoolStep.all_good s g⟩
  diamond := fun ⟨hσ, g⟩ s₁ s₂ => by
    rcases PoolStep.diamond hc s₁ hσ g s₂ with ⟨e₁, e₂⟩ | ⟨σ₃, P₃, a, b⟩ | f
    · exact .inl (Prod.ext e₁ e₂)
    · exact .inr (.inl ⟨(σ₃, P₃), a, b⟩)
    · exact .inr (.inr f)
  fault_persists := fun ⟨hσ, g⟩ f s => PoolFaults.persists hc f hσ g s

/-- Any two complete runs of a pool have the same outcome, for every cell
semantics whose operations commute in the sense of `CellConfluence`. -/
theorem pool_runs_agree (hc : CellConfluence sem inv good) {σ : LVarStore F}
    {P : LVarProc F R} {o₁ o₂ : Option (LVarStore F × LVarProc F R)}
    (hσ : ∀ j, inv j (σ j)) (g : LVarProc.All good P)
    (r₁ : PoolRuns sem σ P o₁) (r₂ : PoolRuns sem σ P o₂) : o₁ = o₂ :=
  CompleteRun.deterministic (pool_faultingDiamond hc) r₂ ⟨hσ, g⟩ r₁

/-- A pool is enabled when some task can step or fault. -/
@[expose] def PoolEnabled (sem : CellSem F) (σ : LVarStore F) (P : LVarProc F R) : Prop :=
  (∃ σ' P', PoolStep sem σ P σ' P') ∨ PoolFaults sem σ P

private theorem poolEnabled_leaf {σ : LVarStore F} {i : ι} {o : LVarOp (F.L i)}
    {k : F.Reply i → LVarProc F R} (h : (sem i (σ i) o).isSome = true) :
    PoolEnabled sem σ (.op i o k) := by
  cases hv : sem i (σ i) o with
  | none => rw [hv] at h; simp only [Option.isSome, Bool.false_eq_true] at h
  | some x =>
    cases x with
    | error e => exact .inr (.op hv)
    | ok cv => exact .inl ⟨_, _, .op (cell := cv.1) (v := cv.2) hv⟩

private theorem poolEnabled_parL {σ : LVarStore F} {l r : LVarProc F R}
    (h : PoolEnabled sem σ l) : PoolEnabled sem σ (.par l r) := by
  rcases h with ⟨σ', l', s⟩ | f
  · exact .inl ⟨σ', _, .parL s⟩
  · exact .inr (.parL f)

private theorem poolEnabled_parR {σ : LVarStore F} {l r : LVarProc F R}
    (h : PoolEnabled sem σ r) : PoolEnabled sem σ (.par l r) := by
  rcases h with ⟨σ', r', s⟩ | f
  · exact .inl ⟨σ', _, .parR s⟩
  · exact .inr (.parR f)

/-- If each operation one semantics enables is enabled in the other, so is
each pool. -/
theorem PoolEnabled.mono {sem₂ : CellSem F}
    (en : ∀ {i : ι} {st : F.Cell i} {o : LVarOp (F.L i)} {k : F.Reply i → LVarProc F R},
      inv i st → good i o k → (sem i st o).isSome = true → (sem₂ i st o).isSome = true)
    {σ : LVarStore F} {P : LVarProc F R} (hσ : ∀ j, inv j (σ j)) (g : LVarProc.All good P)
    (h : PoolEnabled sem σ P) : PoolEnabled sem₂ σ P := by
  induction g with
  | done r =>
    rcases h with ⟨_, _, s⟩ | f
    · cases s
    · cases f
  | @op i o k gk _ _ =>
    refine poolEnabled_leaf (en (hσ i) gk ?_)
    rcases h with ⟨_, _, s⟩ | f
    · cases s with
      | op hs => exact (congrArg Option.isSome hs).trans rfl
    · cases f with
      | op hs => exact (congrArg Option.isSome hs).trans rfl
  | par _ _ ihl ihr =>
    rcases h with ⟨_, _, s⟩ | f
    · cases s with
      | parL sl => exact poolEnabled_parL (ihl (.inl ⟨_, _, sl⟩))
      | parR sr => exact poolEnabled_parR (ihr (.inl ⟨_, _, sr⟩))
    · cases f with
      | parL fl => exact poolEnabled_parL (ihl (.inr fl))
      | parR fr => exact poolEnabled_parR (ihr (.inr fr))

/-- If each successful operation of one semantics is the same operation of
the other, each pool step transfers. -/
theorem PoolStep.mono {sem₂ : CellSem F}
    (sim : ∀ {i : ι} {st s : F.Cell i} {o : LVarOp (F.L i)} {k : F.Reply i → LVarProc F R}
      {v : F.Reply i}, inv i st → good i o k → sem i st o = some (.ok (s, v)) →
      sem₂ i st o = some (.ok (s, v)))
    {σ σ' : LVarStore F} {P P' : LVarProc F R} (h : PoolStep sem σ P σ' P') :
    (∀ j, inv j (σ j)) → LVarProc.All good P → PoolStep sem₂ σ P σ' P' := by
  induction h with
  | op ha => intro hσ g; exact .op (sim (hσ _) g.head ha)
  | parL _ ih => intro hσ g; exact .parL (ih hσ g.left)
  | parR _ ih => intro hσ g; exact .parR (ih hσ g.right)

end Lift

/-! ## Puts and threshold reads: determinism -/

section PutGet
variable {L : Type} [DecidableEq L] (lat : LVarLattice L)

theorem stepLVar_get (st : SoonvarState L) (ts : ThresholdSet L) :
    stepLVar lat st (.get ts) = (getThreshold lat st ts).map fun p => .ok (st, some p) := by
  have upd : updateLVar lat st (.get ts) = .ok st := by
    show Except.ok (ε := LVarFault) { st with frozen := st.frozen || false } = .ok st
    rw [Bool.or_false]
  unfold stepLVar
  rw [upd]
  cases h : getThreshold lat st ts <;> simp only [observeLVar, h, Option.map]

theorem stepLVar_put (st : SoonvarState L) (d : L) :
    stepLVar lat st (.put d) = some ((narrowLVar lat st d).map fun s => (s, none)) := by
  have upd : updateLVar lat st (.put d) = narrowLVar lat st d := by
    show ((narrowLVar lat st d).bind fun s =>
      Except.ok { s with frozen := s.frozen || false }) = narrowLVar lat st d
    cases narrowLVar lat st d with
    | error e => rfl
    | ok s =>
      show Except.ok (ε := LVarFault) { s with frozen := s.frozen || false } = .ok s
      rw [Bool.or_false]
  unfold stepLVar
  rw [upd]
  cases narrowLVar lat st d <;> rfl

omit [DecidableEq L] in
private theorem nonsealing_cases (op : LVarOp L) (h : op.seals = false) :
    (∃ d, op = .put d) ∨ (∃ ts, op = .get ts) := by
  cases op with
  | put d => exact .inl ⟨d, rfl⟩
  | get ts => exact .inr ⟨ts, rfl⟩
  | freeze => exact Bool.noConfusion h
  | freezeAt d => exact Bool.noConfusion h
  | freezeAfter pool => exact Bool.noConfusion h

private theorem get_never_faults (st : SoonvarState L) (ts : ThresholdSet L) (e : LVarFault)
    (h : stepLVar lat st (.get ts) = some (.error e)) : False := by
  rw [stepLVar_get] at h
  cases hg : getThreshold lat st ts with
  | none => rw [hg] at h; simp only [Option.map, reduceCtorEq] at h
  | some p => rw [hg] at h; simp only [Option.map, Option.some.injEq, reduceCtorEq] at h

private theorem get_keeps_store (st s : SoonvarState L) (ts : ThresholdSet L)
    (v : Option (LVarThreshold L)) (h : stepLVar lat st (.get ts) = some (.ok (s, v))) :
    s = st := by
  rw [stepLVar_get] at h
  cases hg : getThreshold lat st ts with
  | none => rw [hg] at h; simp only [Option.map, reduceCtorEq] at h
  | some p =>
    rw [hg] at h
    exact (Prod.mk.inj (Except.ok.inj (Option.some.inj h))).1.symm

private theorem put_ok (st s : SoonvarState L) (d : L) (v : Option (LVarThreshold L))
    (h : stepLVar lat st (.put d) = some (.ok (s, v))) : narrowLVar lat st d = .ok s := by
  rw [stepLVar_put] at h
  cases hn : narrowLVar lat st d with
  | error e => rw [hn] at h; simp only [Except.map, Option.some.injEq, reduceCtorEq] at h
  | ok s' =>
    rw [hn] at h
    rw [(Prod.mk.inj (Except.ok.inj (Option.some.inj h))).1]

private theorem put_error (st : SoonvarState L) (d : L) (e : LVarFault)
    (h : stepLVar lat st (.put d) = some (.error e)) : narrowLVar lat st d = .error e := by
  rw [stepLVar_put] at h
  cases hn : narrowLVar lat st d with
  | ok s => rw [hn] at h; simp only [Except.map, Option.some.injEq, reduceCtorEq] at h
  | error e' =>
    rw [hn] at h
    rw [Except.error.inj (Option.some.inj h)]

private theorem put_of_error (st : SoonvarState L) (d : L) (e : LVarFault)
    (h : narrowLVar lat st d = .error e) : stepLVar lat st (.put d) = some (.error e) := by
  simp only [stepLVar_put, h, Except.map]

/-- Without a seal, a fault after one order is a fault after the other. -/
private theorem putget_fault_sym (st s t : SoonvarState L) (a b : LVarOp L)
    (va vb : Option (LVarThreshold L)) (e : LVarFault)
    (sa : a.seals = false) (sb : b.seals = false)
    (ha : stepLVar lat st a = some (.ok (s, va))) (hb : stepLVar lat st b = some (.ok (t, vb)))
    (he : stepLVar lat s b = some (.error e)) : ∃ e', stepLVar lat t a = some (.error e') := by
  rcases nonsealing_cases b sb with ⟨y, rfl⟩ | ⟨ts, rfl⟩
  · rcases nonsealing_cases a sa with ⟨x, rfl⟩ | ⟨ts, rfl⟩
    · have hx := put_ok lat st s x va ha
      have hy := put_ok lat st t y vb hb
      have hsy := put_error lat s y e he
      have comm := narrowLVar_comm lat st x y
      rw [hx, hy] at comm
      exact ⟨e, put_of_error lat t x e (comm.symm.trans hsy)⟩
    · rw [get_keeps_store lat st s ts va ha, hb] at he
      simp only [Option.some.injEq, reduceCtorEq] at he
  · exact (get_never_faults lat s ts e he).elim

/-- Two puts or threshold reads on one cell rejoin with both replies, or
fault in both orders. -/
theorem lvar_putget_diamond (st s t : SoonvarState L) (a b : LVarOp L)
    (va vb : Option (LVarThreshold L)) (sa : a.seals = false) (sb : b.seals = false)
    (ha : stepLVar lat st a = some (.ok (s, va))) (hb : stepLVar lat st b = some (.ok (t, vb))) :
    (∃ u, stepLVar lat s b = some (.ok (u, vb)) ∧ stepLVar lat t a = some (.ok (u, va))) ∨
    ((∃ e, stepLVar lat s b = some (.error e)) ∧ ∃ e, stepLVar lat t a = some (.error e)) := by
  rcases lvar_strong_local_quasi_confluence lat st s t a b va vb ha hb with j | ⟨e, he⟩ | ⟨e, he⟩
  · exact .inl j
  · exact .inr ⟨⟨e, he⟩, putget_fault_sym lat st s t a b va vb e sa sb ha hb he⟩
  · exact .inr ⟨putget_fault_sym lat st t s b a vb va e sb sa hb ha he, ⟨e, he⟩⟩

/-- A put that faults keeps faulting after any other put or read. -/
theorem lvar_putget_fault_persists (st t : SoonvarState L) (a b : LVarOp L)
    (vb : Option (LVarThreshold L)) (e : LVarFault) (sa : a.seals = false)
    (sb : b.seals = false) (ha : stepLVar lat st a = some (.error e))
    (hb : stepLVar lat st b = some (.ok (t, vb))) :
    ∃ e', stepLVar lat t a = some (.error e') := by
  rcases nonsealing_cases a sa with ⟨x, rfl⟩ | ⟨ts, rfl⟩
  · rcases nonsealing_cases b sb with ⟨y, rfl⟩ | ⟨ts, rfl⟩
    · have hx := put_error lat st x e ha
      have hy := put_ok lat st t y vb hb
      have comm := narrowLVar_comm lat st x y
      rw [hx, hy] at comm
      exact ⟨e, put_of_error lat t x e comm.symm⟩
    · rw [get_keeps_store lat st t ts vb hb]
      exact ⟨e, ha⟩
  · exact (get_never_faults lat st ts e ha).elim

end PutGet

section Pools
variable {ι : Type} [DecidableEq ι]

/-- No task seals: every operation the pool can reach is a put or a
threshold read. Threshold sets are unrestricted and cells may start frozen. -/
abbrev LVarProc.FreezeFree {F : LVarFamily ι} {R : Type} (P : LVarProc F R) : Prop :=
  LVarProc.All (fun _ o _ => o.seals = false) P

/-- Complete runs under the LVar semantics of `stepLVar`. -/
abbrev LVarRuns (F : LVarFamily ι) {R : Type} (σ : LVarStore F) (P : LVarProc F R)
    (o : Option (LVarStore F × LVarProc F R)) : Prop :=
  PoolRuns (lvarCellSem F) σ P o

omit [DecidableEq ι] in
theorem lvarPutGet_confluence (F : LVarFamily ι) (R : Type) :
    CellConfluence (R := R) (lvarCellSem F) (fun _ _ => True) (fun _ o _ => o.seals = false) where
  inv_step := fun _ _ _ => trivial
  diamond := fun {i st s t a b _ _ va vb} _ sa sb ha hb => by
    rcases lvar_putget_diamond (F.lat i) st s t a b va vb sa sb ha hb with ⟨u, h₁, h₂⟩ | h
    · exact .inl ⟨u, va, vb, h₁, h₂, rfl, rfl⟩
    · exact .inr h
  fault_persists := fun {i st t a b _ _ vb e} _ sa sb ha hb =>
    lvar_putget_fault_persists (F.lat i) st t a b vb e sa sb ha hb

/-- **Determinism of LVar pools.** For any set of locations, any lattice at
each location, any initial store and any pool of tasks that put and read,
every schedule that runs to the end reaches the same store and the same pool
(hence the same result in every `done` leaf), or every one of them faults. -/
theorem lvar_pool_deterministic (F : LVarFamily ι) {R : Type} (σ : LVarStore F)
    (P : LVarProc F R) (noSeal : P.FreezeFree)
    {o₁ o₂ : Option (LVarStore F × LVarProc F R)}
    (r₁ : LVarRuns F σ P o₁) (r₂ : LVarRuns F σ P o₂) : o₁ = o₂ :=
  pool_runs_agree (lvarPutGet_confluence F R) (fun _ => trivial) noSeal r₁ r₂

end Pools

/-! ## Seals: quasi-determinism through a store that defers the conflict

A frozen cell rejects a put it does not already contain, so a seal and a put
do not commute. In the store below a put always joins, and a run of the real
semantics that never faults is also a run here. -/

/-- Operations for which the deferred store is confluent. A read may not name
a frozen threshold, and `freezeAfter` on a fixed snapshot is excluded. -/
@[expose] def LVarOp.tame {L : Type} : LVarOp L → Bool
  | .put _ | .freeze | .freezeAt _ => true
  | .get ts => ts.entries.all fun p => !p.frozen
  | .freezeAfter _ => false

section Lenient
variable {L : Type} [DecidableEq L] (lat : LVarLattice L)

/-- Join the write and record the seal. Only the lattice's own top faults. -/
@[expose] def lenientUpdate (st : SoonvarState L) (op : LVarOp L) :
    Except LVarFault (SoonvarState L) :=
  if lat.isTop (lat.join st.currentBound (op.write?.getD lat.bot)) then
    .error .incompatibleJoin
  else
    .ok { st with currentBound := lat.join st.currentBound (op.write?.getD lat.bot),
                  frozen := st.frozen || op.seals }

@[expose] def stepLVarLenient (st : SoonvarState L) (op : LVarOp L) :
    Option (Except LVarFault (SoonvarState L × Option (LVarThreshold L))) :=
  match lenientUpdate lat st op with
  | .error e => some (.error e)
  | .ok next => (observeLVar lat next op).map fun v => .ok (next, v)

theorem stepLVarLenient_ok_iff (st next : SoonvarState L) (op : LVarOp L)
    (v : Option (LVarThreshold L)) :
    stepLVarLenient lat st op = some (.ok (next, v)) ↔
    lenientUpdate lat st op = .ok next ∧ observeLVar lat next op = some v := by
  unfold stepLVarLenient
  cases h : lenientUpdate lat st op with
  | error => simp only [Option.some.injEq, reduceCtorEq, false_and]
  | ok s =>
    dsimp only
    by_cases eq : s = next
    · subst s
      cases observeLVar lat next op <;>
        simp only [Option.map, Option.some.injEq, Except.ok.injEq, Prod.mk.injEq, true_and,
          reduceCtorEq]
    · cases observeLVar lat s op <;>
        simp only [Option.map, Option.some.injEq, Except.ok.injEq, Prod.mk.injEq, eq, false_and,
          reduceCtorEq]

theorem stepLVarLenient_error_iff (st : SoonvarState L) (op : LVarOp L) (e : LVarFault) :
    stepLVarLenient lat st op = some (.error e) ↔ lenientUpdate lat st op = .error e := by
  unfold stepLVarLenient
  cases h : lenientUpdate lat st op with
  | error e' => simp only [Option.some.injEq, Except.error.injEq]
  | ok s =>
    dsimp only
    cases observeLVar lat s op <;> simp only [Option.map, reduceCtorEq, Option.some.injEq]

omit [DecidableEq L] in
theorem lenientUpdate_ok_iff (st next : SoonvarState L) (op : LVarOp L) :
    lenientUpdate lat st op = .ok next ↔
    lat.isTop (lat.join st.currentBound (op.write?.getD lat.bot)) = false ∧
    next = { st with currentBound := lat.join st.currentBound (op.write?.getD lat.bot),
                     frozen := st.frozen || op.seals } := by
  unfold lenientUpdate
  cases h : lat.isTop (lat.join st.currentBound (op.write?.getD lat.bot)) with
  | true => simp only [↓reduceIte, reduceCtorEq, Bool.true_eq_false, false_and]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Except.ok.injEq, true_and]
    exact eq_comm

omit [DecidableEq L] in
theorem lenientUpdate_error_iff (st : SoonvarState L) (op : LVarOp L) (e : LVarFault) :
    lenientUpdate lat st op = .error e ↔
    lat.isTop (lat.join st.currentBound (op.write?.getD lat.bot)) = true ∧
    e = .incompatibleJoin := by
  unfold lenientUpdate
  cases h : lat.isTop (lat.join st.currentBound (op.write?.getD lat.bot)) with
  | true =>
    simp only [↓reduceIte, Except.error.injEq, true_and]
    exact eq_comm
  | false => simp only [Bool.false_eq_true, ↓reduceIte, reduceCtorEq, false_and]

omit [DecidableEq L] in
private theorem cell_ext (x y : SoonvarState L) (h₁ : x.contract = y.contract)
    (h₂ : x.currentBound = y.currentBound) (h₃ : x.frozen = y.frozen)
    (h₄ : x.status = y.status) (h₅ : x.anchorTouches = y.anchorTouches)
    (h₆ : x.escrowedBounty = y.escrowedBounty) (h₇ : x.escrowedBond = y.escrowedBond)
    (h₈ : x.solverPayout = y.solverPayout) (h₉ : x.ownerPayout = y.ownerPayout)
    (h₁₀ : x.burnedStake = y.burnedStake) : x = y := by
  cases x; cases y
  dsimp only at h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀
  subst h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀
  rfl

/-- A reply already given stays available after any later deferred update,
and is the same reply unless the operation is a seal. -/
private theorem observe_after_growth (s u : SoonvarState L) (a : LVarOp L)
    (va : Option (LVarThreshold L)) (w : L) (fl : Bool) (ta : a.tame = true)
    (obs : observeLVar lat s a = some va)
    (shape : u = { s with currentBound := lat.join s.currentBound w, frozen := s.frozen || fl })
    (valid : lat.isTop u.currentBound = false) :
    ∃ va', observeLVar lat u a = some va' ∧ (a.seals = false → va' = va) := by
  cases a with
  | put d => exact ⟨va, obs, fun _ => rfl⟩
  | freeze => exact ⟨_, rfl, fun h => Bool.noConfusion h⟩
  | freezeAt d => exact ⟨_, rfl, fun h => Bool.noConfusion h⟩
  | freezeAfter pool => exact Bool.noConfusion ta
  | get ts =>
    simp only [observeLVar] at obs ⊢
    cases read : getThreshold lat s ts with
    | none => rw [read] at obs; simp only [Option.map, reduceCtorEq] at obs
    | some p =>
      rw [read] at obs
      obtain ⟨⟨inc, _⟩, mem, enabled⟩ := (getThreshold_iff lat s ts p).mp read
      have unfrozen : ts.entries.all (fun p => !p.frozen) = true := ta
      have open_ : p.frozen = false := by
        have all := List.all_eq_true.mp unfrozen p mem
        cases hp : p.frozen with
        | false => rfl
        | true => rw [hp] at all; exact Bool.noConfusion all
      unfold thresholdEnabled at enabled
      have le := (of_decide_eq_true enabled).1
      have still : getThreshold lat u ts = some p := by
        refine (getThreshold_iff lat u ts p).mpr ⟨⟨inc, valid⟩, mem, ?_⟩
        unfold thresholdEnabled
        apply decide_eq_true
        refine ⟨?_, fun f => ?_⟩
        · rw [shape]
          exact lat.le_trans le (lat.le_join_left _ _)
        · rw [open_] at f
          exact Bool.noConfusion f
      rw [still]
      exact ⟨va, obs, fun _ => rfl⟩

/-- Two operations on one deferred cell rejoin in one cell. A seal's reply
may differ between the two orders, and no other reply does. Otherwise both
orders fault. -/
theorem lenient_diamond (st s t : SoonvarState L) (a b : LVarOp L)
    (va vb : Option (LVarThreshold L)) (ta : a.tame = true) (tb : b.tame = true)
    (ha : stepLVarLenient lat st a = some (.ok (s, va)))
    (hb : stepLVarLenient lat st b = some (.ok (t, vb))) :
    (∃ u va' vb', stepLVarLenient lat s b = some (.ok (u, vb')) ∧
      stepLVarLenient lat t a = some (.ok (u, va')) ∧
      (b.seals = false → vb' = vb) ∧ (a.seals = false → va' = va)) ∨
    ((∃ e, stepLVarLenient lat s b = some (.error e)) ∧
      ∃ e, stepLVarLenient lat t a = some (.error e)) := by
  obtain ⟨ua, oa⟩ := (stepLVarLenient_ok_iff lat st s a va).mp ha
  obtain ⟨ub, ob⟩ := (stepLVarLenient_ok_iff lat st t b vb).mp hb
  obtain ⟨_, shapeS⟩ := (lenientUpdate_ok_iff lat st s a).mp ua
  obtain ⟨_, shapeT⟩ := (lenientUpdate_ok_iff lat st t b).mp ub
  have boundS : s.currentBound = lat.join st.currentBound (a.write?.getD lat.bot) := by
    rw [shapeS]
  have boundT : t.currentBound = lat.join st.currentBound (b.write?.getD lat.bot) := by
    rw [shapeT]
  have frozenS : s.frozen = (st.frozen || a.seals) := by rw [shapeS]
  have frozenT : t.frozen = (st.frozen || b.seals) := by rw [shapeT]
  have swap : lat.join t.currentBound (a.write?.getD lat.bot) =
      lat.join s.currentBound (b.write?.getD lat.bot) := by
    rw [boundS, boundT, lat.join_assoc, lat.join_assoc,
      lat.join_comm (b.write?.getD lat.bot) (a.write?.getD lat.bot)]
  cases top : lat.isTop (lat.join s.currentBound (b.write?.getD lat.bot)) with
  | true =>
    refine .inr ⟨⟨_, (stepLVarLenient_error_iff lat s b _).mpr
      ((lenientUpdate_error_iff lat s b _).mpr ⟨top, rfl⟩)⟩,
      ⟨_, (stepLVarLenient_error_iff lat t a _).mpr
        ((lenientUpdate_error_iff lat t a _).mpr ⟨by rw [swap]; exact top, rfl⟩)⟩⟩
  | false =>
    let u : SoonvarState L :=
      { s with currentBound := lat.join s.currentBound (b.write?.getD lat.bot),
               frozen := s.frozen || b.seals }
    have su : lenientUpdate lat s b = .ok u := (lenientUpdate_ok_iff lat s u b).mpr ⟨top, rfl⟩
    have tu : lenientUpdate lat t a = .ok u := by
      refine (lenientUpdate_ok_iff lat t u a).mpr ⟨by rw [swap]; exact top, ?_⟩
      refine cell_ext _ _ ?_ swap.symm ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · show s.contract = t.contract
        rw [shapeS, shapeT]
      · show (s.frozen || b.seals) = (t.frozen || a.seals)
        rw [frozenS, frozenT, Bool.or_assoc, Bool.or_assoc, Bool.or_comm a.seals b.seals]
      · show s.status = t.status
        rw [shapeS, shapeT]
      · show s.anchorTouches = t.anchorTouches
        rw [shapeS, shapeT]
      · show s.escrowedBounty = t.escrowedBounty
        rw [shapeS, shapeT]
      · show s.escrowedBond = t.escrowedBond
        rw [shapeS, shapeT]
      · show s.solverPayout = t.solverPayout
        rw [shapeS, shapeT]
      · show s.ownerPayout = t.ownerPayout
        rw [shapeS, shapeT]
      · show s.burnedStake = t.burnedStake
        rw [shapeS, shapeT]
    obtain ⟨va', oa', keepA⟩ := observe_after_growth lat s u a va (b.write?.getD lat.bot)
      b.seals ta oa rfl top
    obtain ⟨vb', ob', keepB⟩ := observe_after_growth lat t u b vb (a.write?.getD lat.bot)
      a.seals tb ob (by
        show u = _
        have := (lenientUpdate_ok_iff lat t u a).mp tu
        exact this.2) top
    exact .inl ⟨u, va', vb', (stepLVarLenient_ok_iff lat s u b vb').mpr ⟨su, ob'⟩,
      (stepLVarLenient_ok_iff lat t u a va').mpr ⟨tu, oa'⟩, keepB, keepA⟩

theorem lenient_fault_persists (st t : SoonvarState L) (a b : LVarOp L)
    (vb : Option (LVarThreshold L)) (e : LVarFault)
    (ha : stepLVarLenient lat st a = some (.error e))
    (hb : stepLVarLenient lat st b = some (.ok (t, vb))) :
    ∃ e', stepLVarLenient lat t a = some (.error e') := by
  obtain ⟨top, _⟩ := (lenientUpdate_error_iff lat st a e).mp
    ((stepLVarLenient_error_iff lat st a e).mp ha)
  obtain ⟨ub, _⟩ := (stepLVarLenient_ok_iff lat st t b vb).mp hb
  obtain ⟨_, shapeT⟩ := (lenientUpdate_ok_iff lat st t b).mp ub
  have boundT : t.currentBound = lat.join st.currentBound (b.write?.getD lat.bot) := by
    rw [shapeT]
  have grown := lat.top_closed _ (b.write?.getD lat.bot) top
  refine ⟨_, (stepLVarLenient_error_iff lat t a _).mpr
    ((lenientUpdate_error_iff lat t a _).mpr ⟨?_, rfl⟩)⟩
  rw [boundT, lat.join_assoc, lat.join_comm (b.write?.getD lat.bot), ← lat.join_assoc]
  exact grown

theorem lenient_keeps_valid (st s : SoonvarState L) (op : LVarOp L)
    (v : Option (LVarThreshold L)) (h : stepLVarLenient lat st op = some (.ok (s, v))) :
    lat.isTop s.currentBound = false := by
  obtain ⟨upd, _⟩ := (stepLVarLenient_ok_iff lat st s op v).mp h
  obtain ⟨top, shape⟩ := (lenientUpdate_ok_iff lat st s op).mp upd
  rw [shape]
  exact top

/-- A successful step from a valid cell is the same step in the deferred store. -/
theorem stepLVar_ok_lenient (st s : SoonvarState L) (op : LVarOp L)
    (v : Option (LVarThreshold L)) (valid : lat.isTop st.currentBound = false)
    (h : stepLVar lat st op = some (.ok (s, v))) :
    stepLVarLenient lat st op = some (.ok (s, v)) := by
  obtain ⟨upd, obs⟩ := (stepLVar_ok_iff lat st s op v).mp h
  obtain ⟨shape, _, keep⟩ := updateLVar_spec lat st s op upd
  have top : lat.isTop (lat.join st.currentBound (op.write?.getD lat.bot)) = false := by
    have := keep valid
    rw [shape] at this
    exact this
  exact (stepLVarLenient_ok_iff lat st s op v).mpr
    ⟨(lenientUpdate_ok_iff lat st s op).mpr ⟨top, shape⟩, obs⟩

private theorem stepLVarLenient_get (st : SoonvarState L) (ts : ThresholdSet L)
    (valid : lat.isTop st.currentBound = false) :
    stepLVarLenient lat st (.get ts) =
      (getThreshold lat st ts).map fun p => .ok (st, some p) := by
  have j : lat.join st.currentBound lat.bot = st.currentBound := by
    rw [lat.join_comm, lat.bot_join]
  have upd : lenientUpdate lat st (.get ts) = .ok st := by
    refine (lenientUpdate_ok_iff lat st st (.get ts)).mpr ⟨?_, ?_⟩
    · show lat.isTop (lat.join st.currentBound lat.bot) = false
      rw [j]; exact valid
    · show st = { st with currentBound := lat.join st.currentBound lat.bot,
                          frozen := st.frozen || false }
      rw [j, Bool.or_false]
  unfold stepLVarLenient
  rw [upd]
  cases h : getThreshold lat st ts <;> simp only [observeLVar, h, Option.map]

/-- Whatever the deferred store lets a tame operation do, the real store
lets it step or fault: only a threshold read blocks, and it blocks in both. -/
theorem lenient_enabled_real (st : SoonvarState L) (op : LVarOp L) (tame : op.tame = true)
    (valid : lat.isTop st.currentBound = false)
    (h : (stepLVarLenient lat st op).isSome = true) : (stepLVar lat st op).isSome = true := by
  cases op with
  | put d => simp only [stepLVar_put, Option.isSome_some]
  | freeze => rfl
  | freezeAt d =>
    unfold stepLVar
    cases updateLVar lat st (.freezeAt d) <;> rfl
  | get ts =>
    rw [stepLVarLenient_get lat st ts valid] at h
    rw [stepLVar_get]
    exact h
  | freezeAfter pool => exact Bool.noConfusion tame

end Lenient

section QuasiPools
variable {ι : Type} [DecidableEq ι]

@[expose] def lenientCellSem (F : LVarFamily ι) : CellSem F :=
  fun i st o => stepLVarLenient (F.lat i) st o

/-- Every operation is tame, and a task continues the same way whatever value
a seal returns. -/
@[expose] def tameGood (F : LVarFamily ι) (R : Type) : OpGood F R :=
  fun _ o k => o.tame = true ∧ (o.seals = true → ∀ v v', k v = k v')

/-- No cell is already at its lattice's error element. -/
abbrev LVarStore.Valid {F : LVarFamily ι} (σ : LVarStore F) : Prop :=
  ∀ i, (F.lat i).isTop (σ i).currentBound = false

/-- The store before any task has run: every cell open, unfunded and at the
least element of its lattice. -/
@[expose] def LVarStore.initial (F : LVarFamily ι) (c : (i : ι) → SoonvarContract (F.L i)) :
    LVarStore F := fun i =>
  { contract := c i, currentBound := (F.lat i).bot, frozen := false, status := .openPending
    anchorTouches := 0, escrowedBounty := 0, escrowedBond := 0, solverPayout := 0
    ownerPayout := 0, burnedStake := 0 }

omit [DecidableEq ι] in
theorem LVarStore.initial_valid (F : LVarFamily ι) (c : (i : ι) → SoonvarContract (F.L i)) :
    (LVarStore.initial F c).Valid := fun i => (F.lat i).bot_valid

/-- No operation, seals included, drives a cell to the error element without
faulting, so a scheduler step keeps the store valid. -/
theorem PoolStep.valid {F : LVarFamily ι} {R : Type} {σ σ' : LVarStore F} {P P' : LVarProc F R}
    (step : PoolStep (lvarCellSem F) σ P σ' P') (valid : σ.Valid) : σ'.Valid := by
  induction step with
  | @op i o k cell v ran =>
    intro j
    by_cases hj : j = i
    · subst hj
      rw [LVarStore.set_same]
      exact (updateLVar_spec (F.lat j) (σ j) cell o
        ((stepLVar_ok_iff (F.lat j) (σ j) cell o v).mp ran).1).2.2 (valid j)
    · rw [LVarStore.set_other _ _ _ hj]
      exact valid j
  | parL _ ih => exact ih
  | parR _ ih => exact ih

/-- A complete run that does not fault ends in a valid store. -/
theorem lvar_runs_valid (F : LVarFamily ι) {R : Type} {c : LVarStore F × LVarProc F R}
    {o : Option (LVarStore F × LVarProc F R)}
    (run : CompleteRun (fun c d => PoolStep (lvarCellSem F) c.1 c.2 d.1 d.2)
      (fun c => PoolFaults (lvarCellSem F) c.1 c.2) c o)
    (valid : c.1.Valid) : ∀ t, o = some t → t.1.Valid := by
  induction run with
  | stuck _ _ => intro t e; cases e; exact valid
  | fault _ => intro _ e; cases e
  | step s _ ih => exact ih (s.valid valid)

omit [DecidableEq ι] in
theorem lenient_confluence (F : LVarFamily ι) (R : Type) :
    CellConfluence (R := R) (lenientCellSem F)
      (fun i st => (F.lat i).isTop st.currentBound = false) (tameGood F R) where
  inv_step := fun {i st s o _ v} _ _ h => lenient_keeps_valid (F.lat i) st s o v h
  diamond := fun {i st s t a b ka kb va vb} _ ga gb ha hb => by
    rcases lenient_diamond (F.lat i) st s t a b va vb ga.1 gb.1 ha hb with
      ⟨u, va', vb', h₁, h₂, keepB, keepA⟩ | h
    · refine .inl ⟨u, va', vb', h₁, h₂, ?_, ?_⟩
      · cases hs : b.seals with
        | false => rw [keepB hs]
        | true => exact gb.2 hs _ _
      · cases hs : a.seals with
        | false => rw [keepA hs]
        | true => exact ga.2 hs _ _
    · exact .inr h
  fault_persists := fun {i st t a b _ _ vb e} _ _ _ ha hb =>
    lenient_fault_persists (F.lat i) st t a b vb e ha hb

/-- A run of the real semantics that ends without a fault is a complete run
of the deferred store to the same configuration. -/
theorem lvar_runs_lenient (F : LVarFamily ι) {R : Type} {c t : LVarStore F × LVarProc F R}
    {o : Option (LVarStore F × LVarProc F R)}
    (run : CompleteRun (fun c d => PoolStep (lvarCellSem F) c.1 c.2 d.1 d.2)
      (fun c => PoolFaults (lvarCellSem F) c.1 c.2) c o) :
    c.1.Valid → LVarProc.All (tameGood F R) c.2 → o = some t →
    CompleteRun (fun c d => PoolStep (lenientCellSem F) c.1 c.2 d.1 d.2)
      (fun c => PoolFaults (lenientCellSem F) c.1 c.2) c (some t) := by
  induction run with
  | @stuck c none ok =>
    intro valid tame e
    have ct : c = t := Option.some.inj e
    subst ct
    have quiet : ¬PoolEnabled (lvarCellSem F) c.1 c.2 := by
      rintro (⟨σ', P', s⟩ | f)
      · exact none (σ', P') s
      · exact ok f
    have transfer : PoolEnabled (lenientCellSem F) c.1 c.2 → PoolEnabled (lvarCellSem F) c.1 c.2 :=
      PoolEnabled.mono (inv := fun i st => (F.lat i).isTop st.currentBound = false)
        (good := tameGood F R)
        (fun {i st o _} v g h => lenient_enabled_real (F.lat i) st o g.1 v h) valid tame
    exact .stuck (fun d s => quiet (transfer (.inl ⟨d.1, d.2, s⟩)))
      (fun f => quiet (transfer (.inr f)))
  | fault _ => intro _ _ e; exact nomatch e
  | @step c d o s _ ih =>
    intro valid tame e
    have valid' : d.1.Valid := s.valid valid
    have s' : PoolStep (lenientCellSem F) c.1 c.2 d.1 d.2 :=
      PoolStep.mono (inv := fun i st => (F.lat i).isTop st.currentBound = false)
        (good := tameGood F R)
        (fun {i st s' o _ v} val _ h => stepLVar_ok_lenient (F.lat i) st s' o v val h)
        s valid tame
    exact .step s' (ih valid' (PoolStep.all_good s tame) e)

/-- **Quasi-determinism of LVar pools with seals.** From a valid store, if
every task uses only `put`, `freeze`, `freezeAt` and reads on unfrozen
thresholds, and continues the same way whatever a seal returns, then two
schedules that run to the end reach the same store and pool, or at least one
of them faults. -/
theorem lvar_pool_quasi_deterministic (F : LVarFamily ι) {R : Type} (σ : LVarStore F)
    (P : LVarProc F R) (valid : σ.Valid) (tame : LVarProc.All (tameGood F R) P)
    {o₁ o₂ : Option (LVarStore F × LVarProc F R)}
    (r₁ : LVarRuns F σ P o₁) (r₂ : LVarRuns F σ P o₂) :
    o₁ = o₂ ∨ o₁ = none ∨ o₂ = none := by
  cases o₁ with
  | none => exact .inr (.inl rfl)
  | some t₁ =>
    cases o₂ with
    | none => exact .inr (.inr rfl)
    | some t₂ =>
      exact .inl (pool_runs_agree (lenient_confluence F R) valid tame
        (lvar_runs_lenient F r₁ valid tame rfl) (lvar_runs_lenient F r₂ valid tame rfl))

end QuasiPools

/-! ## An executable scheduler -/

section Scheduler
variable {ι : Type} [DecidableEq ι] {F : LVarFamily ι} {R : Type}

/-- Run the task at `path` (`false` is the left branch) for one step. -/
@[expose] def poolStepAt (sem : CellSem F) (σ : LVarStore F) :
    LVarProc F R → List Bool → Option (Except LVarFault (LVarStore F × LVarProc F R))
  | .done _, _ => none
  | .op i o k, _ => (sem i (σ i) o).map fun r => r.map fun cv => (σ.set i cv.1, k cv.2)
  | .par _ _, [] => none
  | .par l r, false :: path =>
    (poolStepAt sem σ l path).map fun x => x.map fun c => (c.1, .par c.2 r)
  | .par l r, true :: path =>
    (poolStepAt sem σ r path).map fun x => x.map fun c => (c.1, .par l c.2)

theorem poolStepAt_sound (sem : CellSem F) (σ : LVarStore F) (P : LVarProc F R) :
    ∀ (path : List Bool) (σ' : LVarStore F) (P' : LVarProc F R),
    poolStepAt sem σ P path = some (.ok (σ', P')) → PoolStep sem σ P σ' P' := by
  induction P with
  | done r => intro path σ' P' h; simp only [poolStepAt, reduceCtorEq] at h
  | op i o k _ =>
    intro path σ' P' h
    cases hs : sem i (σ i) o with
    | none => simp only [poolStepAt, hs, Option.map, reduceCtorEq] at h
    | some x =>
      cases x with
      | error e => simp only [poolStepAt, hs, Option.map, Except.map, Option.some.injEq,
          reduceCtorEq] at h
      | ok cv =>
        simp only [poolStepAt, hs, Option.map, Except.map, Option.some.injEq, Except.ok.injEq,
          Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact .op (cell := cv.1) (v := cv.2) hs
  | par l r ihl ihr =>
    intro path σ' P' h
    cases path with
    | nil => simp only [poolStepAt, reduceCtorEq] at h
    | cons side path =>
      cases side with
      | false =>
        cases hl : poolStepAt sem σ l path with
        | none => simp only [poolStepAt, hl, Option.map, reduceCtorEq] at h
        | some x =>
          cases x with
          | error e => simp only [poolStepAt, hl, Option.map, Except.map, Option.some.injEq,
              reduceCtorEq] at h
          | ok c =>
            simp only [poolStepAt, hl, Option.map, Except.map, Option.some.injEq,
              Except.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            exact .parL (ihl path c.1 c.2 hl)
      | true =>
        cases hr : poolStepAt sem σ r path with
        | none => simp only [poolStepAt, hr, Option.map, reduceCtorEq] at h
        | some x =>
          cases x with
          | error e => simp only [poolStepAt, hr, Option.map, Except.map, Option.some.injEq,
              reduceCtorEq] at h
          | ok c =>
            simp only [poolStepAt, hr, Option.map, Except.map, Option.some.injEq,
              Except.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            exact .parR (ihr path c.1 c.2 hr)

/-- No task can step and none faults: each one is finished or blocked. -/
@[expose] def poolQuiescent (sem : CellSem F) (σ : LVarStore F) : LVarProc F R → Bool
  | .done _ => true
  | .op i o _ => (sem i (σ i) o).isNone
  | .par l r => poolQuiescent sem σ l && poolQuiescent sem σ r

theorem poolQuiescent_sound (sem : CellSem F) (σ : LVarStore F) (P : LVarProc F R)
    (h : poolQuiescent sem σ P = true) :
    (∀ σ' P', ¬PoolStep sem σ P σ' P') ∧ ¬PoolFaults sem σ P := by
  induction P with
  | done r => exact ⟨fun _ _ s => (nomatch s), fun f => (nomatch f)⟩
  | op i o k _ =>
    have blocked : sem i (σ i) o = none := by
      cases hs : sem i (σ i) o with
      | none => rfl
      | some x => simp only [poolQuiescent, hs, Option.isNone, Bool.false_eq_true] at h
    refine ⟨fun _ _ s => ?_, fun f => ?_⟩
    · cases s with
      | op hs => rw [blocked] at hs; exact nomatch hs
    · cases f with
      | op hs => rw [blocked] at hs; exact nomatch hs
  | par l r ihl ihr =>
    simp only [poolQuiescent, Bool.and_eq_true] at h
    refine ⟨fun _ _ s => ?_, fun f => ?_⟩
    · cases s with
      | parL sl => exact (ihl h.1).1 _ _ sl
      | parR sr => exact (ihr h.2).1 _ _ sr
    · cases f with
      | parL fl => exact (ihl h.1).2 fl
      | parR fr => exact (ihr h.2).2 fr

/-- Follow a schedule, one path per step. A blocked or faulting choice gives
no result. -/
@[expose] def poolRunSchedule (sem : CellSem F) :
    List (List Bool) → LVarStore F → LVarProc F R → Option (LVarStore F × LVarProc F R)
  | [], σ, P => some (σ, P)
  | path :: rest, σ, P =>
    match poolStepAt sem σ P path with
    | some (.ok c) => poolRunSchedule sem rest c.1 c.2
    | _ => none

theorem poolRunSchedule_complete (sem : CellSem F) (sched : List (List Bool)) :
    ∀ (σ : LVarStore F) (P : LVarProc F R) (t : LVarStore F × LVarProc F R),
    poolRunSchedule sem sched σ P = some t → poolQuiescent sem t.1 t.2 = true →
    PoolRuns sem σ P (some t) := by
  induction sched with
  | nil =>
    intro σ P t h q
    cases Option.some.inj h
    have quiet := poolQuiescent_sound sem σ P q
    exact .stuck (fun d s => quiet.1 d.1 d.2 s) quiet.2
  | cons path rest ih =>
    intro σ P t h q
    cases hs : poolStepAt sem σ P path with
    | none => simp only [poolRunSchedule, hs, reduceCtorEq] at h
    | some x =>
      cases x with
      | error e => simp only [poolRunSchedule, hs, reduceCtorEq] at h
      | ok c =>
        simp only [poolRunSchedule, hs] at h
        exact .step (d := c) (poolStepAt_sound sem σ P path c.1 c.2 hs) (ih c.1 c.2 t h q)

/-- Turn an evaluated schedule into a complete run and an observation of
where it ended. -/
theorem poolRunSchedule_observe (sem : CellSem F) (sched : List (List Bool)) (σ : LVarStore F)
    (P : LVarProc F R) {α : Type} (obs : LVarStore F × LVarProc F R → α) (a : α)
    (h : (poolRunSchedule sem sched σ P).map (fun t => (poolQuiescent sem t.1 t.2, obs t)) =
      some (true, a)) :
    ∃ t, PoolRuns sem σ P (some t) ∧ obs t = a := by
  cases hr : poolRunSchedule sem sched σ P with
  | none => rw [hr] at h; simp only [Option.map, reduceCtorEq] at h
  | some t =>
    rw [hr] at h
    have both := Prod.mk.inj (Option.some.inj h)
    exact ⟨t, poolRunSchedule_complete sem sched σ P t hr both.1, both.2⟩

end Scheduler

/-! ## Why the premises are needed

Two locations over `Nat` with `max`, both open at 0. In each pool the two
tasks mirror one another, and the schedule that lets the left task finish
first ends in a different store from the schedule that lets the right one
finish first. Neither run faults. -/

namespace Regression

abbrev twoCells : LVarFamily Bool := .const Bool Nat natMaxLattice

@[expose] def twoOpen : LVarStore twoCells :=
  fun _ => { testPending 12 with currentBound := 0 }

/-- Seal my cell and put to the other one only if the seal returned 0. -/
@[expose] def sealThenBranch (mine other : Bool) : LVarProc twoCells Nat :=
  .op mine .freeze fun reply =>
    if reply = some ⟨(0 : Nat), true⟩ then .op other (.put (5 : Nat)) fun _ => .done 1
    else .done 0

/-- Seal my cell, wait until it is frozen at exactly 0, then put to the
other one. No reply is inspected. -/
@[expose] def sealThenExactRead (mine other : Bool) : LVarProc twoCells Nat :=
  .op mine .freeze fun _ =>
    .op mine (.get ⟨⟨(0 : Nat), true⟩, []⟩) fun _ =>
      .op other (.put (5 : Nat)) fun _ => .done 0

/-- Freeze my cell once the event 5 has been handled (it has not occurred),
then put 5 to the other one. No reply is inspected. -/
@[expose] def sealAfterThenPut (mine other : Bool) : LVarProc twoCells Nat :=
  .op mine (.freezeAfter ⟨[(5 : Nat)], [], 0⟩) fun _ =>
    .op other (.put (5 : Nat)) fun _ => .done 0

@[expose] def boundsOf (t : LVarStore twoCells × LVarProc twoCells Nat) : Nat × Nat :=
  ((t.1 false).currentBound, (t.1 true).currentBound)

end Regression

open Regression

/-- A task that branches on the value a seal returned: two complete runs, no
fault, different stores. The second premise of quasi-determinism is needed. -/
theorem seal_reply_branch_not_quasi_deterministic :
    ∃ t₁ t₂, LVarRuns twoCells twoOpen
        (.par (sealThenBranch false true) (sealThenBranch true false)) (some t₁) ∧
      LVarRuns twoCells twoOpen
        (.par (sealThenBranch false true) (sealThenBranch true false)) (some t₂) ∧
      boundsOf t₁ = (0, 5) ∧ boundsOf t₂ = (5, 0) := by
  obtain ⟨t₁, r₁, b₁⟩ := poolRunSchedule_observe (lvarCellSem twoCells)
    [[false], [false], [true]] twoOpen
    (.par (sealThenBranch false true) (sealThenBranch true false)) boundsOf (0, 5) (by first | decide | rfl)
  obtain ⟨t₂, r₂, b₂⟩ := poolRunSchedule_observe (lvarCellSem twoCells)
    [[true], [true], [false]] twoOpen
    (.par (sealThenBranch false true) (sealThenBranch true false)) boundsOf (5, 0) (by first | decide | rfl)
  exact ⟨t₁, t₂, r₁, r₂, b₁, b₂⟩

/-- Straight-line tasks that read a frozen threshold: two complete runs, no
fault, different stores. The first premise is needed. -/
theorem frozen_threshold_not_quasi_deterministic :
    ∃ t₁ t₂, LVarRuns twoCells twoOpen
        (.par (sealThenExactRead false true) (sealThenExactRead true false)) (some t₁) ∧
      LVarRuns twoCells twoOpen
        (.par (sealThenExactRead false true) (sealThenExactRead true false)) (some t₂) ∧
      boundsOf t₁ = (0, 5) ∧ boundsOf t₂ = (5, 0) := by
  obtain ⟨t₁, r₁, b₁⟩ := poolRunSchedule_observe (lvarCellSem twoCells)
    [[false], [false], [false], [true]] twoOpen
    (.par (sealThenExactRead false true) (sealThenExactRead true false)) boundsOf (0, 5)
    (by first | decide | rfl)
  obtain ⟨t₂, r₂, b₂⟩ := poolRunSchedule_observe (lvarCellSem twoCells)
    [[true], [true], [true], [false]] twoOpen
    (.par (sealThenExactRead false true) (sealThenExactRead true false)) boundsOf (5, 0)
    (by first | decide | rfl)
  exact ⟨t₁, t₂, r₁, r₂, b₁, b₂⟩

/-- `freezeAfter` on a fixed handler snapshot is disabled by a later put, so
it is not quasi-deterministic as an atomic operation: two complete runs, no
fault, different stores. -/
theorem freezeAfter_snapshot_not_quasi_deterministic :
    ∃ t₁ t₂, LVarRuns twoCells twoOpen
        (.par (sealAfterThenPut false true) (sealAfterThenPut true false)) (some t₁) ∧
      LVarRuns twoCells twoOpen
        (.par (sealAfterThenPut false true) (sealAfterThenPut true false)) (some t₂) ∧
      boundsOf t₁ = (0, 5) ∧ boundsOf t₂ = (5, 0) := by
  obtain ⟨t₁, r₁, b₁⟩ := poolRunSchedule_observe (lvarCellSem twoCells)
    [[false], [false]] twoOpen
    (.par (sealAfterThenPut false true) (sealAfterThenPut true false)) boundsOf (0, 5)
    (by first | decide | rfl)
  obtain ⟨t₂, r₂, b₂⟩ := poolRunSchedule_observe (lvarCellSem twoCells)
    [[true], [true]] twoOpen
    (.par (sealAfterThenPut false true) (sealAfterThenPut true false)) boundsOf (5, 0)
    (by first | decide | rfl)
  exact ⟨t₁, t₂, r₁, r₂, b₁, b₂⟩

/-! ## A pool of four tasks over two different lattices

One location holds a running maximum, the other a flat choice between two
alternatives. A relay turns "the maximum reached 5" into a vote for the first
alternative, which releases an auditor. -/

namespace Regression

/-- `false` is a `Nat` with `max`, `true` a flat pair of alternatives. -/
@[expose] def relayCells : LVarFamily Bool where
  L i := match i with | false => Nat | true => Bool × Bool
  decEq i := match i with
    | false => inferInstanceAs (DecidableEq Nat)
    | true => inferInstanceAs (DecidableEq (Bool × Bool))
  lat i := match i with | false => natMaxLattice | true => diamondLattice

@[expose] def relayStore : LVarStore relayCells :=
  .initial relayCells fun i => match i with
    | false => testContract 12 2
    | true => diamondPending.contract

/-- Two writers race on the maximum. The relay blocks until it reaches 5, then
votes. The auditor blocks on either vote and returns the one it saw. -/
@[expose] def relayPool : LVarProc relayCells Nat :=
  .par
    (.par (.op false (.put (3 : Nat)) fun _ => .done 0)
      (.op false (.put (7 : Nat)) fun _ => .op false (.put (4 : Nat)) fun _ => .done 1))
    (.par
      (.op false (.get ⟨⟨(5 : Nat), false⟩, []⟩) fun _ =>
        .op true (.put (true, false)) fun _ => .done 2)
      (.op true (.get ⟨⟨(true, false), false⟩, [⟨(false, true), false⟩]⟩) fun seen =>
        .done (if seen = some ⟨(true, false), false⟩ then 10 else 20)))

/-- The results in the `done` leaves, left to right, or `none` if a task is
still waiting. -/
@[expose] def poolResults {ι : Type} {F : LVarFamily ι} {R : Type} : LVarProc F R → Option (List R)
  | .done r => some [r]
  | .op .. => none
  | .par l r => do return (← poolResults l) ++ (← poolResults r)

@[expose] def relayView (t : LVarStore relayCells × LVarProc relayCells Nat) :
    Nat × (Bool × Bool) × Option (List Nat) :=
  ((t.1 false).currentBound, (t.1 true).currentBound, poolResults t.2)

theorem relayPool_freezeFree : relayPool.FreezeFree :=
  .par (.par (.op rfl fun _ => .done _) (.op rfl fun _ => .op rfl fun _ => .done _))
    (.par (.op rfl fun _ => .op rfl fun _ => .done _) (.op rfl fun _ => .done _))

end Regression

/-- Every complete run of the pool, under any schedule, finishes all four
tasks with the same results and the same two bounds. None faults and none
stays blocked, although three of its operations race on one cell and two
tasks start out waiting. -/
theorem relayPool_every_schedule
    (o : Option (LVarStore relayCells × LVarProc relayCells Nat))
    (run : LVarRuns relayCells relayStore relayPool o) :
    ∃ t, o = some t ∧ t.1.Valid ∧
      relayView t = (7, (true, false), some [0, 1, 2, 10]) := by
  obtain ⟨t, reference, view⟩ := poolRunSchedule_observe (lvarCellSem relayCells)
    [[false, true], [true, false], [false, false], [true, false], [true, true], [false, true]]
    relayStore relayPool relayView (7, (true, false), some [0, 1, 2, 10]) (by first | decide | rfl)
  have same := lvar_pool_deterministic relayCells relayStore relayPool relayPool_freezeFree
    run reference
  exact ⟨t, same, lvar_runs_valid relayCells reference
    (LVarStore.initial_valid relayCells _) t rfl, view⟩

end Aurora.OS.Soonvar
end
