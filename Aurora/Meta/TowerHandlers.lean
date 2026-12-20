module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/
public import Aurora.Meta.TowerRefinement
public import Aurora.Meta.TowerSize

/-!
# Composition of machine-table handlers

A layer receives the operations of its immediate delegate. It does not receive
the remaining schedule, even at a branch. Specialization folds the layers
once and supplies the resulting operations to a single region translator.

An implementation may change the syntax of each operation. The relation
below includes traps, observation order and the entire state, in every
extended persistent context. Congruence through the machine-table grammar
lifts a local replacement to a result for the entire addressed schedule.
-/

public section
namespace Aurora.Meta.TowerCollapse

open Aurora.Core Aurora.Core.Syntax Aurora.Lift Aurora.Meta.HigherOrderNbe
open MachineTableStepInterp

set_option autoImplicit false
set_option backward.match.sparseCases false

abbrev Effects := MachineStepSemantics Code

variable {Φ : Ctx} {a b : SortTy} {h k : Effects}

@[expose] def CodeEq (x y : Code Φ a) : Prop :=
  ∀ (φ : PhiEnv Φ) (st : MachineState), run φ st x = run φ st y

theorem CodeEq.refl (x : Code Φ a) : CodeEq x x := fun _ _ => rfl

theorem CodeEq.trans {x y z : Code Φ a} (h₁ : CodeEq x y) (h₂ : CodeEq y z) :
    CodeEq x z := fun φ st => (h₁ φ st).trans (h₂ φ st)

theorem CodeEq.join {x y : Code Φ a} {u v : Code (Under a Φ) b}
    (e : CodeEq x y) (f : CodeEq u v) : CodeEq (join x u) (join y v) := by
  intro φ st
  rw [run_join, run_join, e φ st]
  exact congrArg (seq _) (funext fun w => funext fun s => f (extend φ w) s)

theorem CodeEq.branch (c : E Φ .bool) {x y u v : Code Φ a}
    (e : CodeEq x y) (f : CodeEq u v) : CodeEq (branch c x u) (branch c y v) := by
  intro φ st
  rw [run_branch, run_branch, e φ st, f φ st]

/-- Equivalence of the five primitive effects. No premise mentions a region,
a schedule, a handler stack or a hypothesis about closed programs. -/
structure EffectEq (h k : Effects) : Prop where
  read : ∀ {Φ : Ctx} r, CodeEq (Φ := Φ) (h.readReg r) (k.readReg r)
  load : ∀ {Φ : Ctx} (c : Ref Φ .cap) s x, CodeEq (h.load c s x) (k.load c s x)
  store : ∀ {Φ : Ctx} (c : Ref Φ .cap) s x v j, CodeEq (h.store c s x v j) (k.store c s x v j)
  loaded : ∀ {Φ : Ctx} s (x : Ref Φ W) v j, CodeEq (h.loaded s x v j) (k.loaded s x v j)
  register : ∀ {Φ : Ctx} r (v : Ref Φ W) j, CodeEq (h.register r v j) (k.register r v j)

theorem EffectEq.refl (h : Effects) : EffectEq h h :=
  ⟨fun _ => .refl _, fun _ _ _ => .refl _, fun _ _ _ _ _ => .refl _,
   fun _ _ _ _ => .refl _, fun _ _ _ => .refl _⟩

theorem EffectEq.trans {m : Effects} (e : EffectEq h k) (f : EffectEq k m) : EffectEq h m :=
  ⟨fun r => (e.read r).trans (f.read r),
   fun c s x => (e.load c s x).trans (f.load c s x),
   fun c s x v j => (e.store c s x v j).trans (f.store c s x v j),
   fun s x v j => (e.loaded s x v j).trans (f.loaded s x v j),
   fun r v j => (e.register r v j).trans (f.register r v j)⟩


/-- The base effects and each layer leave the single blinded seal to the
outer cut. Flatness is checked locally at the five operations. -/
theorem base_flat : FlatEffects base := by
  intro w hw
  constructor <;> intros <;>
    simp only [base, give, measure, hw, Nat.zero_mul, Nat.add_zero]

private theorem flat_protect (p : CapPolicy) (c : Ref Φ .cap) (rights : UInt8)
    (s : Nat) (x : Ref Φ W) (t : Code Φ W)
    (w : Weights) (hw : w.node = 0) (ht : measure w t = 0) :
    measure w (protect p c rights s x t) = 0 := by
  unfold protect
  cases p.expectedBank == s <;>
    change measure w (.specCapCheck _ _ zz _ (bounds p x t)) = 0 <;>
    simp only [bounds, branch, deny, give, measure, hw, ht, Nat.add_zero]

theorem flat_membrane (p : CapPolicy) (hh : FlatEffects h) :
    FlatEffects (CapSandboxMembrane p h) := by
  intro w hw
  have a := hh w hw
  refine ⟨a.read, ?_, ?_, a.loaded, a.register⟩
  · intro Φ c s x
    rw [hw, Nat.zero_mul]
    apply flat_protect _ _ _ _ _ _ _ hw
    rw [a.load, hw, Nat.zero_mul]
  · intro Φ c s x v j
    rw [hw, Nat.zero_mul]
    apply flat_protect _ _ _ _ _ _ _ hw
    rw [a.store, hw, Nat.zero_mul]

theorem flat_journal (hh : FlatEffects h) :
    FlatEffects (PersistTranscriptJournal h) := by
  intro w hw
  have a := hh w hw
  refine ⟨a.read, a.load, ?_, ?_, ?_⟩
  · intro Φ c s x v j
    simp only [PersistTranscriptJournal, join, give, measure, a.store, hw, Nat.zero_mul, Nat.add_zero]
  · intro Φ s x v j
    simp only [PersistTranscriptJournal, join, give, measure, a.loaded, hw, Nat.zero_mul, Nat.add_zero]
  · intro Φ r v j
    simp only [PersistTranscriptJournal, join, give, measure, a.register, hw, Nat.zero_mul, Nat.add_zero]

section
open Aurora.Meta.ContextualDeLaM
variable {Ψ : Ctx} {Δ : LinCtx stdAlgSig} {i o : Nat} {s : SecrecyLabel}

private theorem measure_copy (w : Weights) (ρ : PhiRen Φ Ψ) (t : Term stdAlgSig Φ Δ i o a s) :
    measure w (walk copy ρ t) = measure w t := by
  induction t generalizing Ψ <;> simp only [walk, copy_term, measure, *]

private theorem measure_foldControl (w : Weights) (hw : w.node = 0)
    (t : Term stdAlgSig Φ Δ i o a s) :
    measure w (optimize.term t) ≤ measure w t := by
  cases t with
  | @caseSum _ _ _ _ _ _ _ _ _ label _ g j hg hj sp x l r =>
    cases label with
    | hid => exact Nat.le_refl _
    | pub =>
      change measure w (foldCase g j hg hj sp x l r) ≤ _
      cases x with
      | inl | inr =>
        simp only [foldCase]
        split <;> simp only [measure, hw, Nat.zero_add, Nat.le_refl,
          Nat.le_add_left, Nat.le_add_right]
      | _ => exact Nat.le_refl _
  | @gammaMux _ _ _ _ _ _ _ label _ sp c u v =>
    cases label with
    | hid => exact Nat.le_refl _
    | pub =>
      change measure w (foldBranch sp c u v) ≤ _
      cases c with
      | litBool b =>
        cases b <;>
          simp only [foldBranch, ↓reduceIte, Bool.false_eq_true, measure, hw, measure_copy,
            Nat.zero_add, Nat.le_add_left, Nat.le_add_right]
      | _ => exact Nat.le_refl _
  | _ => exact Nat.le_refl _

theorem measure_walk (w : Weights) (hw : w.node = 0) (ρ : PhiRen Φ Ψ)
    (t : Term stdAlgSig Φ Δ i o a s) : measure w (walk optimize ρ t) ≤ measure w t := by
  induction t generalizing Ψ <;> rw [walk] <;>
    apply Nat.le_trans (measure_foldControl w hw _) <;> simp only [measure] <;>
    solve
    | exact Nat.le_refl _
    | apply Nat.add_le_add_left <;> apply_assumption
    | apply Nat.add_le_add <;> first | apply_assumption | apply Nat.add_le_add_left <;> apply_assumption

end

/-- A handler is parametric in all behaviorally equivalent implementations
of its delegate. This excludes observers that branch on its syntax. -/
structure HandlerLayer where
  apply : Effects → Effects
  flat : ∀ {h}, FlatEffects h → FlatEffects (apply h)
  respect : ∀ {h k}, EffectEq h k → EffectEq (apply h) (apply k)

namespace HandlerLayer

@[expose] def membrane (p : CapPolicy) : HandlerLayer where
  apply := CapSandboxMembrane p
  flat := flat_membrane p
  respect := by
    intro h k e
    refine ⟨e.read, ?_, ?_, e.loaded, e.register⟩
    · intro Φ c s x φ st
      dsimp only [CapSandboxMembrane]
      rw [run_protect, run_protect, e.load c s x φ st]
    · intro Φ c s x v j φ st
      dsimp only [CapSandboxMembrane]
      rw [run_protect, run_protect, e.store c s x v j φ st]

@[expose] def journal : HandlerLayer where
  apply := PersistTranscriptJournal
  flat := flat_journal
  respect := by
    intro h k e
    exact ⟨e.read, e.load,
      fun c s x v j => (e.store c s x v j).join (.refl _),
      fun s x v j => (e.loaded s x v j).join (.refl _), fun r v j => (e.register r v j).join (.refl _)⟩

open Aurora.Meta.ContextualDeLaM in
/-- Certified specialization at an arbitrary depth in the handler stack. -/
@[expose] def specialize (x : Code Φ W) : Code Φ W :=
  walk optimize (.refl Φ) x

open Aurora.Meta.ContextualDeLaM in
theorem specialize_sound (x : Code Φ W) : CodeEq (specialize x) x :=
  fun φ st => walk_sound optimize_sound (.refl Φ) φ erased st x

@[expose] def specializeEffects (h : Effects) : Effects where
  readReg r := specialize (h.readReg r)
  load c s x := specialize (h.load c s x)
  store c s x v j := specialize (h.store c s x v j)
  loaded s x v j := specialize (h.loaded s x v j)
  register r v j := specialize (h.register r v j)

theorem specializeEffects_sound (h : Effects) : EffectEq (specializeEffects h) h :=
  ⟨fun _ => specialize_sound _, fun _ _ _ => specialize_sound _,
   fun _ _ _ _ _ => specialize_sound _, fun _ _ _ _ => specialize_sound _,
   fun _ _ _ => specialize_sound _⟩

@[expose] def optimization : HandlerLayer where
  apply := specializeEffects
  flat := by
    intro h hh w hw
    have a := hh w hw
    have bound {Φ : Ctx} (x : Code Φ W) (m : Nat) (eq : measure w x = m) (hm : m = 0) :
        measure w (specialize x) = m := by
      apply Nat.le_antisymm
      · rw [← eq]
        exact measure_walk w hw (.refl Φ) x
      · rw [hm]
        exact Nat.zero_le _
    exact ⟨fun r => bound _ _ (a.read r) (by rw [hw, Nat.zero_mul]), fun c s x => bound _ _ (a.load c s x) (by rw [hw, Nat.zero_mul]),
      fun c s x v j => bound _ _ (a.store c s x v j) (by rw [hw, Nat.zero_mul]),
      fun s x v j => bound _ _ (a.loaded s x v j) (by rw [hw, Nat.zero_mul]),
      fun r v j => bound _ _ (a.register r v j) (by rw [hw, Nat.zero_mul])⟩
  respect := by
    intro h k e
    have rev : ∀ {Φ : Ctx} (x : Code Φ W), CodeEq x (specialize x) :=
      fun x φ st => (specialize_sound x φ st).symm
    exact ((specializeEffects_sound h).trans e).trans
      ⟨fun _ => rev _, fun _ _ _ => rev _, fun _ _ _ _ _ => rev _,
       fun _ _ _ _ => rev _, fun _ _ _ => rev _⟩

/-- Stack order is inner to outer. The compiler performs a left fold on
effect algebras before traversing the guest program. -/
@[expose] def fuse (layers : List HandlerLayer) (h : Effects) : Effects :=
  layers.foldl (fun d layer => layer.apply d) h

theorem fuse_flat (xs : List HandlerLayer) (hh : FlatEffects h) : FlatEffects (fuse xs h) := by
  induction xs generalizing h with
  | nil => exact hh
  | cons layer xs ih => exact ih (layer.flat hh)

theorem fuse_append (xs ys : List HandlerLayer) (h : Effects) :
    fuse (xs ++ ys) h = fuse ys (fuse xs h) := List.foldl_append

theorem fuse_respect (xs : List HandlerLayer) (e : EffectEq h k) :
    EffectEq (fuse xs h) (fuse xs k) := by
  induction xs generalizing h k with
  | nil => exact e
  | cons layer _ ih => exact ih (layer.respect e)

theorem insert_optimization (inside outside : List HandlerLayer) (h : Effects) :
    EffectEq (fuse (inside ++ optimization :: outside) h) (fuse (inside ++ outside) h) := by
  rw [fuse_append, fuse_append]
  exact fuse_respect outside (specializeEffects_sound (fuse inside h))

end HandlerLayer

namespace EffectEq

theorem operand_congr (e : EffectEq h k) (f : Frame Φ) (x : Operand) :
    CodeEq (lower (operand h f x)) (lower (operand k f x)) := by
  induction x generalizing Φ with
  | reg r => exact e.read r
  | pc | const | bvar => exact .refl _
  | un op x ih =>
    rw [operand, operand, lower_bjoin, lower_bjoin]
    exact (ih _).join (.refl _)
  | bin op x y ix iy =>
    simp only [operand, lower_bjoin]
    exact (ix _).join ((iy _).join (.refl _))
  | select op x y t u ix iy it iu =>
    simp only [operand, lower_bjoin, lower_bbranch]
    exact (ix _).join ((iy _).join (.branch _ (it _) (iu _)))

theorem guard_congr (e : EffectEq h k) (f : Frame Φ) (x : Guard) :
    CodeEq (lower (MachineTableStepInterp.guard h f x))
      (lower (MachineTableStepInterp.guard k f x)) := by
  induction x generalizing Φ with
  | litBool => exact .refl _
  | cmp =>
    simp only [MachineTableStepInterp.guard, lower_bjoin]
    exact (e.operand_congr _ _).join ((e.operand_congr _ _).join (.refl _))
  | pnot _ ih =>
    simp only [MachineTableStepInterp.guard, lower_bjoin]
    exact (ih _).join (.refl _)
  | pand _ _ ix iy =>
    simp only [MachineTableStepInterp.guard, lower_bjoin, lower_bbranch]
    exact (ix _).join (.branch _ (iy _) (.refl _))
  | por _ _ ix iy =>
    simp only [MachineTableStepInterp.guard, lower_bjoin, lower_bbranch]
    exact (ix _).join (.branch _ (.refl _) (iy _))

theorem control_congr (e : EffectEq h k) (f : Frame Φ) (x : Control) :
    CodeEq (lower (control h f x)) (lower (control k f x)) := by
  cases x with
  | halt | haltWord | fault => exact .refl _
  | jump | envCall =>
    simp only [MachineTableStepInterp.control, transfer, lower_bjoin]
    exact (e.operand_congr _ _).join (.refl _)

theorem writes_congr (e : EffectEq h k) (f : Frame Φ) (n : Control) (ws : Writes) :
    CodeEq (lower (writes h f n ws)) (lower (writes k f n ws)) := by
  induction ws generalizing Φ with
  | nil => exact e.control_congr f n
  | cons hd tl ih =>
    obtain ⟨r,x⟩ := hd
    simp only [writes, lower_bjoin, lower_quoteCode]
    exact (e.operand_congr _ _).join ((e.register _ _ _).join (ih _))

theorem stores_congr (e : EffectEq h k) (f : Frame Φ) (ws : Writes) (n : Control) (ss : Stores) :
    CodeEq (lower (stores h f ws n ss)) (lower (stores k f ws n ss)) := by
  induction ss generalizing Φ with
  | nil => exact e.writes_congr f n ws
  | cons hd tl ih =>
    obtain ⟨s,x,v⟩ := hd
    simp only [stores, lower_bjoin, lower_quoteCode]
    exact (e.operand_congr _ _).join ((e.operand_congr _ _).join ((e.store _ _ _ _ _).join (ih _)))

theorem region_congr (e : EffectEq h k) (f : Frame Φ) (r : Region) :
    CodeEq (lower (region h f r)) (lower (region k f r)) := by
  induction r generalizing Φ with
  | commit => exact e.stores_congr _ _ _ _
  | letVal _ _ _ ih =>
    simp only [region, lower_bjoin]
    exact (e.operand_congr _ _).join (ih _)
  | letLoad _ _ _ _ ih =>
    simp only [region, lower_bjoin, lower_quoteCode]
    exact (e.operand_congr _ _).join ((e.load _ _ _).join ((e.loaded _ _ _ _).join (ih _)))
  | specCapCheck _ _ ih =>
    simp only [region, lower_bjoin, lower_bbranch]
    exact (e.guard_congr _ _).join (.branch _ (ih _) (.refl _))
  | gammaMux _ _ _ it iu =>
    simp only [region, lower_bjoin, lower_bbranch]
    exact (e.guard_congr _ _).join (.branch _ (it _) (iu _))

theorem addr_congr (e : EffectEq h k) (c : Ref Φ .cap) (pc j : Ref Φ W) (rs : AddrProgram) :
    CodeEq (addrProgram h c pc j rs) (addrProgram k c pc j rs) := by
  have fold : ∀ (as : AddrProgram) (x y : Code Φ ExitTy), CodeEq x y →
      CodeEq (as.foldl (advanceAddr h c) x) (as.foldl (advanceAddr k c) y) := by
    intro as
    induction as with
    | nil => exact fun _ _ he => he
    | cons hd tl ih =>
      intro x y he
      apply ih
      intro φ st
      rw [advanceAddr, advanceAddr, run_joinExit, run_joinExit, he φ st]
      apply congrArg (seq _)
      funext v mid
      rw [run_checkPc, run_checkPc, e.region_congr _ _ (exitEnv φ v) mid]
  intro φ st
  rw [addrProgram, addrProgram, run_joinExit, run_joinExit, fold rs _ _ (.refl _) φ st]

end EffectEq

open HandlerLayer

/-- Specialization produces ordinary Core syntax with a single seal.
Neither the stack nor a dispatch function is present in the result type. -/
@[expose] def collapseHandlers (p : CapPolicy) (layers : List HandlerLayer) (rs : AddrProgram) :
    Term stdAlgSig turtlePhiCtx L 0 0 (.prod W W) .pub :=
  sealProgram p (addrProgram (fuse layers base) top (.there top) (.there (.there top)) rs)

/-- The layer bound is independent of stack length. -/
theorem tower_handler_collapse_flat (p : CapPolicy) (layers : List HandlerLayer) (rs : AddrProgram) :
    let t := collapseHandlers p layers rs
    countRuntimeClosures t = 0 ∧ countDispatchLoops t = 0 ∧ countBlindedCommits t = 1 :=
  sealedSchedule_flat p _ (fuse_flat layers base_flat) rs

theorem tower_handler_uniform_image_bounds {State Op : Type} {fetch : State → Option Op}
    {step : State → IsaStepOutcome State Unit}
    (T : Table ⟨State, Op, Unit, fetch, step⟩ word64MachineSig) (img : StaticImage Word Op)
    (p : CapPolicy) (layers : List HandlerLayer) :
    ∃ c d : Nat, ∀ (pcs : List Word) (block : ResidualBlock word64MachineSig Unit),
      residualize T img pcs = some block →
      let t := collapseHandlers p layers block.steps
      153 + 189 * block.steps.length ≤ fullTermAstNodes t ∧
      fullTermAstNodes t ≤ 153 + c * block.steps.length ∧ termContextWidth t ≤ d :=
  sealedSchedule_uniform_image_bounds T img p (fuse layers base)

theorem tower_handler_replacement_sound (p : CapPolicy) (xs ys outer : List HandlerLayer)
    (e : EffectEq (fuse xs base) (fuse ys base)) (rs : AddrProgram) (φ : PhiEnv turtlePhiCtx)
    (lease : Word) (st : MachineState) :
    evalSem φ (mkLinTokenDeltaEnv stdAlgSig 0 lease) st (collapseHandlers p (xs ++ outer) rs) =
    evalSem φ (mkLinTokenDeltaEnv stdAlgSig 0 lease) st (collapseHandlers p (ys ++ outer) rs) := by
  rw [collapseHandlers, collapseHandlers, run_sealProgram, run_sealProgram, fuse_append, fuse_append]
  rw [(fuse_respect outer e).addr_congr _ _ _ _ φ st]

/-- The only obligation for an arbitrary stack is a local implementation
check at its five open operations. -/
theorem tower_handler_collapse_sound (p : CapPolicy) (layers : List HandlerLayer)
    (e : EffectEq (fuse layers base) (handlers p)) (rs : AddrProgram)
    (c : CapVal) (lease j : Word) (st : MachineState) :
    evalSem (inputs c st.pc j) (mkLinTokenDeltaEnv stdAlgSig 0 lease) st
      (collapseHandlers p layers rs) =
      seq (addrProgramRef p c rs j st) (sealRef p lease) := by
  rw [collapseHandlers, run_sealProgram, e.addr_congr _ _ _ _ _ _, run_addrProgram]
  change seq (scheduled p c rs (true, st.pc, j) st) _ = _
  rw [scheduled_eq, ite_eq_left rfl]

/-- Arbitrarily deep specializers between the membrane and the journal. -/
@[expose] def policyStack (p : CapPolicy) (n : Nat) : List HandlerLayer :=
  membrane p :: List.replicate n optimization ++ [journal]

theorem policyStack_correct (p : CapPolicy) (n : Nat) :
    EffectEq (fuse (policyStack p n) base) (handlers p) := by
  induction n with
  | zero => exact .refl _
  | succ n ih =>
    exact (insert_optimization [membrane p] (List.replicate n optimization ++ [journal]) base).trans ih

theorem policyStack_collapse (p : CapPolicy) (n : Nat) (rs : AddrProgram)
    (c : CapVal) (lease j : Word) (st : MachineState) :
    evalSem (inputs c st.pc j) (mkLinTokenDeltaEnv stdAlgSig 0 lease) st
      (collapseHandlers p (policyStack p n) rs) =
      seq (addrProgramRef p c rs j st) (sealRef p lease) :=
  tower_handler_collapse_sound p _ (policyStack_correct p n) rs c lease j st

end Aurora.Meta.TowerCollapse
end
