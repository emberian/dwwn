module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Meta.ContextualFold
public import Aurora.Core.SpatialWP
public import Aurora.Core.SpatialSingleton
public import Aurora.Core.FlatReadPlan
import all Aurora.Core.BunchedUmem.SupportAndLease

/-!
# Recorded proof replay and transfer of client postconditions

Each cache line is indexed by its *actual* plan and world. Only agreement on
the previous dynamic log licenses reuse. Cache misses execute first-order
decision DAGs. Source evaluation appears only in their correctness proofs.
-/

public section

namespace Aurora.Core.IncrementalReplay

open Aurora.Core.Umem
open Aurora.Prelude (agreesOnKeys updateKey)

set_option autoImplicit false

structure Replay (Key Val Goal Cert : Type) (Meaning : (Key → Val) → Goal → Prop) where
  plan : Goal → Cert → ReadTree Key Val Bool
  sound : ∀ g c ρ, ((plan g c).evalWithLog ρ).1 = true → Meaning ρ g
  stable : ∀ g c ρ τ, agreesOnKeys ρ τ ((plan g c).evalWithLog ρ).2 →
    (plan g c).evalWithLog ρ = (plan g c).evalWithLog τ
  live : ∃ g c ρ, ((plan g c).evalWithLog ρ).1 = true

structure PassContract (Src Tgt W V : Type)
    (compile : Src → Option Tgt) (corr : W → V → Prop)
    (wpS : Src → (W → Prop) → W → Prop)
    (wpT : Tgt → (V → Prop) → V → Prop) : Prop where
  move : ∀ e b, compile e = some b → ∀ s t, corr s t →
    ∀ Q, wpS e Q s → wpT b (fun t' => ∃ s', corr s' t' ∧ Q s') t

@[expose] def TotalOn {Src Tgt : Type} (Admissible : Src → Prop) (compile : Src → Option Tgt) :=
  ∀ e, Admissible e → ∃ b, compile e = some b

section Read
variable {K V G C : Type} {M : (K → V) → G → Prop}

/-- The existing induction on ReadTree preserves both projections, including
the continuation chosen by the value of a read. -/
theorem stable_log (t : ReadTree K V Bool) (ρ τ : K → V)
    (agree : agreesOnKeys ρ τ (t.evalWithLog ρ).2) :
    t.evalWithLog ρ = t.evalWithLog τ :=
  recordedProjection_frame_invariance ⟨t⟩ ρ τ agree

/-- Goal, certificate, checker and old world are fixed by the type. The old
result and dynamic footprint are stored together, even for a failed check. -/
structure Line (R : Replay K V G C M) (g : G) (c : C) (ρ : K → V) where
  result : Bool × List K
  ran : Bool
  exactRun : result = (R.plan g c).evalWithLog ρ

variable {R : Replay K V G C M} {g : G} {c : C} {ρ : K → V}

variable [DecidableEq K] [DecidableEq V] [Hashable K] [Hashable V]
  [FlatReadPlan.Shortcut (ReadTree K V Bool)]

@[expose] def Replay.run (R : Replay K V G C M) (g : G) (c : C) (ρ : K → V) :
    Line R g c ρ :=
  let d : FlatReadPlan.Domain K V Bool := .batch (fun k => [ρ k]) inferInstance
  have covered : FlatReadPlan.Covers d.answers ρ := fun _ => .head _
  ⟨FlatReadPlan.run (R.plan g c) ρ d covered, true, FlatReadPlan.run_correct _ _ d covered⟩

@[expose] def agrees (ρ τ : K → V) (ks : List K) : Bool :=
  ks.all fun k => decide (ρ k = τ k)

omit [DecidableEq K] [Hashable K] [Hashable V] [FlatReadPlan.Shortcut (ReadTree K V Bool)] in
theorem agrees_iff (ρ τ : K → V) (ks : List K) :
    agrees ρ τ ks = true ↔ agreesOnKeys ρ τ ks := by
  simp only [agrees, List.all_eq_true, decide_eq_true_eq, agreesOnKeys]

/-- On a hit the erased proof of stability is the only mention of the new
evaluation. In particular no checker is run to *decide* that the hit is safe. -/
@[expose] def Line.refresh (l : Line R g c ρ) (τ : K → V) :
    Line R g c τ :=
  if h : agrees ρ τ l.result.2 then
    ⟨l.result, false, l.exactRun.trans (R.stable g c ρ τ
      (by rw [← l.exactRun]; exact (agrees_iff ..).mp h))⟩
  else R.run g c τ

theorem Line.ran_refresh (l : Line R g c ρ) (τ : K → V) :
    (l.refresh τ).ran = !(agrees ρ τ ((R.plan g c).evalWithLog ρ).2) := by
  rw [← l.exactRun]
  unfold refresh
  split <;> rename_i h <;> simp only [h, Bool.not_true, Bool.not_false, Replay.run,
    Bool.not_eq_true] at *

omit [DecidableEq K] [DecidableEq V] [Hashable K] [Hashable V]
  [FlatReadPlan.Shortcut (ReadTree K V Bool)] in
theorem Line.sound (l : Line R g c ρ) (h : l.result.1 = true) : M ρ g :=
  R.sound g c ρ (by rw [← l.exactRun]; exact h)

/-- Every replay admits a meaningful goal and a successful cache hit. A
checker which always rejects cannot discharge this interface. -/
theorem Replay.live_hit (R : Replay K V G C M) :
    ∃ g c ρ, M ρ g ∧ ((R.run g c ρ).refresh ρ).result.1 = true ∧
      ((R.run g c ρ).refresh ρ).ran = false := by
  obtain ⟨g, c, ρ, ok⟩ := R.live
  refine ⟨g, c, ρ, R.sound g c ρ ok, ?_, ?_⟩
  · rw [Line.exactRun]
    exact ok
  · have yes : agrees ρ ρ ((R.plan g c).evalWithLog ρ).2 = true :=
      (agrees_iff _ _ _).mpr (fun _ _ => rfl)
    simp only [Line.ran_refresh, yes, Bool.not_true]

end Read

/-! ## Dynamic plan choice and exclusive edges -/

/-- In particular the pointer is read *before* selecting the subplan. -/
@[expose] def conditionalWalk {K V : Type} (ptr : K) (leaf : V → K) (test : V → Bool) :
    ReadTree K V Bool :=
  .read ptr fun v => .read (leaf v) fun w => .ret (test w)

theorem conditional_walk_two_edit_sharpness {K V : Type} [DecidableEq K]
    (ptr other : K) (leaf : V → K) (test : V → Bool) (ρ : K → V) (v dest : V)
    (outside : other ∉ [ptr, leaf (ρ ptr)]) (new : leaf dest ∉ [ptr, leaf (ρ ptr)]) :
    let t := conditionalWalk ptr leaf test
    let σ := updateKey ρ other v
    let τ := updateKey ρ ptr dest
    agreesOnKeys ρ σ (t.evalWithLog ρ).2 ∧ t.evalWithLog ρ = t.evalWithLog σ ∧
    ¬ agreesOnKeys ρ τ (t.evalWithLog ρ).2 ∧
    leaf (τ ptr) ∉ (t.evalWithLog ρ).2 ∧ leaf (τ ptr) ∈ (t.evalWithLog τ).2 ∧
    (t.evalWithLog ρ).2 ≠ (t.evalWithLog τ).2 := by
  intro t σ τ
  have untouched : agreesOnKeys ρ σ (t.evalWithLog ρ).2 := by
    intro k hk
    exact (ite_eq_right (show k ≠ other from fun he => outside (he ▸ hk))).symm
  have hp : τ ptr = dest := ite_eq_left rfl
  have fresh : leaf (τ ptr) ∉ (t.evalWithLog ρ).2 := by rw [hp]; exact new
  have visited : leaf (τ ptr) ∈ (t.evalWithLog τ).2 := .tail _ (.head _)
  refine ⟨untouched, stable_log _ _ _ untouched, ?_, fresh, visited, ?_⟩
  · intro h
    have eq := (h ptr (.head _)).trans hp
    rw [← eq] at new
    exact new (.tail _ (.head _))
  · intro h
    exact fresh (h.symm ▸ visited)

/-- Recording an absence matters even if omitting it would certify agreement. -/
theorem missing_negative_lookup_invalidates {K V : Type} (k : K) (ρ τ : K → Option V)
    (v : V) (miss : ρ k = none) (hit : τ k = some v) :
    let t : ReadTree K (Option V) Bool := .read k fun x => .ret x.isNone
    agreesOnKeys ρ τ [] ∧ ¬ agreesOnKeys ρ τ (t.evalWithLog ρ).2 ∧
      t.evalWithLog ρ = (true, [k]) ∧ t.evalWithLog τ = (false, [k]) := by
  intro t
  refine ⟨(fun _ h => nomatch h), ?_, ?_, ?_⟩
  · intro h
    cases miss.symm.trans ((h k (.head _)).trans hit)
  · simp only [t, ReadTree.evalWithLog, miss, Option.isNone_none]
  · simp only [t, ReadTree.evalWithLog, hit, Option.isNone_some]

/-- Even distinct paths on the two sides of a join may name the same
linear ticket. The global identity check rejects their merge. -/
theorem diamond_exclusive_double_use_rejected (a b : UmemView) (ticket : ExclKind)
    (ha : ticket ∈ resourceIds a) (hb : ticket ∈ resourceIds b) :
    checkedViewOp a b = none := by
  cases h : checkedViewOp a b with
  | none => rfl
  | some m => exact False.elim ((checkedViewOp_eq_some_iff.mp h).2.2.2 ticket ha ticket hb rfl)

/-- The same slot reaches a diamond through two different addresses.
Path-local merge succeeds, so this tests actual identity checking. -/
theorem diamond_aliased_slot_witness :
    let edge (pos : Nib) := UmemView.capNode 0 0 0
      (fun i => if i = pos then .exclLeaf (.soonSlot 4 3) else .hole)
    (viewOp (edge 0) (edge 1)).isSome = true ∧ checkedViewOp (edge 0) (edge 1) = none := by
  intro edge
  refine ⟨rfl, diamond_exclusive_double_use_rejected _ _ (.soonSlot 4 3) ?_ ?_⟩
  · exact .head _
  · exact .head _

namespace FlatReadPlan

@[expose] def lookup (mem : ByteArray) (k : UInt8) : Bool :=
  match mem.data[k.toNat]? with
  | some b => decide (b = 1)
  | none => false

/-- Compile every Boolean branch once. The same table works on every image. -/
@[expose] def binary (t : ReadTree UInt8 Bool Bool) := compile t (.batch (fun _ => [false, true]) inferInstance)

theorem binary_correct (t : ReadTree UInt8 Bool Bool) (ρ : UInt8 → Bool) :
    (binary t).eval ρ = some (t.evalWithLog ρ) := by
  apply compile_correct
  intro k
  change ρ k ∈ [false, true]
  cases ρ k <;> simp

abbrev Pointers := UInt8 × UInt8 × UInt8

@[expose] def dereference (ρ : UInt8 → Bool) (g : Pointers) :=
  ρ (if ρ g.1 then g.2.2 else g.2.1) = true

@[expose] def pointerReplay : Replay UInt8 Bool Pointers Unit dereference where
  plan g _ := conditionalWalk g.1 (fun b => if b then g.2.2 else g.2.1) id
  sound _ _ _ h := h
  stable _ _ := stable_log _
  live := ⟨(0, 1, 2), (), fun _ => true, rfl⟩

/-- All three changed images run on one immutable branching program. -/
@[expose] def threeEdits : Bool :=
  let g : Pointers := (0, 1, 2)
  let p := binary (pointerReplay.plan g ())
  let first : ByteArray := ⟨#[0, 1, 0, 0]⟩
  let other : ByteArray := ⟨#[0, 1, 0, 1]⟩
  let moved : ByteArray := ⟨#[1, 1, 0, 1]⟩
  let fixed : ByteArray := ⟨#[1, 1, 1, 1]⟩
  let old := pointerReplay.run g () (lookup first)
  let hit := old.refresh (lookup other)
  let miss := hit.refresh (lookup moved)
  let final := miss.refresh (lookup fixed)
  p.code.size == 5 && !hit.ran && miss.ran && final.ran &&
    decide (hit.result = (true, [0, 1])) && decide (miss.result = (false, [0, 2])) &&
    decide (final.result = (true, [0, 2])) && decide (some hit.result = p.eval (lookup other)) &&
    decide (some miss.result = p.eval (lookup moved)) && decide (some final.result = p.eval (lookup fixed))

theorem flat_walk_edit_witness : threeEdits = true := by rfl

/-- Each level forks to two different read keys and joins at the same
continuation. An unfolded tree would contain 4^depth leaf occurrences. -/
@[expose] def diamond : Nat → ReadTree Nat Bool Bool
  | 0 => .ret true
  | n+1 =>
    let tail := diamond n
    let left : ReadTree Nat Bool Bool := .read (3*n+1) fun _ => tail
    let right : ReadTree Nat Bool Bool := .read (3*n+2) fun _ => tail
    .read (3*n) fun v => if v then right else left

@[expose] def diamondCheck (n : Nat) : Bool :=
  let p := compile (diamond n) (.batch (fun _ => [false, true]) inferInstance)
  p.code.size == 3*n+1 &&
    (p.eval (fun _ => true)).map (fun r => (r.1, r.2.length)) == some (true, 2*n) &&
    (p.eval (fun _ => false)).map (fun r => (r.1, r.2.length)) == some (true, 2*n)

end FlatReadPlan

open Aurora.Core.Syntax

/-! ## Horizontal pass composition -/

section Composition

variable {A B D W V X : Type} {ab : A → Option B} {bd : B → Option D}
  {r : W → V → Prop} {s : V → X → Prop}
  {wpA : A → (W → Prop) → W → Prop} {wpB : B → (V → Prop) → V → Prop}
  {wpD : D → (X → Prop) → X → Prop}

/-- The intermediate state remains existentially bound in the transferred
postcondition. Reassociation is an equivalence, so wpD needs no extra axiom. -/
theorem PassContract.comp (left : PassContract A B W V ab r wpA wpB)
    (right : PassContract B D V X bd s wpB wpD) :
    PassContract A D W X (fun a => (ab a).bind bd)
      (fun w x => ∃ v, r w v ∧ s v x) wpA wpD where
  move := by
    intro a d h w x hv Q hw
    obtain ⟨b, ha, hb⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨v, hr, hs⟩ := hv
    have mid := left.move a b ha w v hr Q hw
    have last := right.move b d hb v x hs _ mid
    have eq : (fun x' => ∃ v', s v' x' ∧ ∃ w', r w' v' ∧ Q w') =
        (fun x' => ∃ w', (∃ v', r w' v' ∧ s v' x') ∧ Q w') := by
      funext x'
      apply propext
      constructor
      · rintro ⟨v', hs', w', hr', hq⟩
        exact ⟨w', ⟨v', hr', hs'⟩, hq⟩
      · rintro ⟨w', ⟨v', hr', hs'⟩, hq⟩
        exact ⟨v', hs', w', hr', hq⟩
    rw [← eq]
    exact last

theorem TotalOn.comp {P : A → Prop} {Q : B → Prop} (left : TotalOn P ab)
    (right : TotalOn Q bd) (admit : ∀ a b, P a → ab a = some b → Q b) :
    TotalOn P (fun a => (ab a).bind bd) := by
  intro a ha
  obtain ⟨b, hb⟩ := left a ha
  obtain ⟨d, hd⟩ := right b (admit a b ha hb)
  exact ⟨d, Option.bind_eq_some_iff.mpr ⟨b, hb, hd⟩⟩

theorem always_none_rejected (P : A → Prop) (e : A) (he : P e) (T : Type) :
    ¬ TotalOn P (fun _ => (none : Option T)) := by
  intro h
  obtain ⟨_, bad⟩ := h e he
  cases bad

end Composition

open Aurora.Meta.ContextualDeLaM
open Aurora.Core.Spatial (LocalWP concreteUmemHeapModel resultState)

/-- Caller-reserved words and scratch register in the actual machine state. -/
structure ProtectedRange where
  space : Nat
  first : Nat
  limit : Nat
  scratch : Nat

/-- Even a transient overlapping write that later restores the old value
is forbidden. A masked store still replaces the entire 8-byte word. -/
@[expose] def ProtectedRange.Intact (f : ProtectedRange) (st st' : MachineState) (o : StepObs) :=
  st'.regs f.scratch = st.regs f.scratch ∧
  (∀ a : BitVec 64, f.first < a.toNat + 8 → a.toNat < f.limit →
    st'.mem f.space a = st.mem f.space a) ∧
  ∀ ev ∈ o.memAccesses, ev.isWrite = true →
    ev.space ≠ f.space ∨ ev.addr.toNat + 8 ≤ f.first ∨ f.limit ≤ ev.addr.toNat

theorem masked_overlap_rejected (st : MachineState) :
    ¬ ProtectedRange.Intact ⟨0, 1, 8, 0⟩ st st
      { StepObs.empty with memAccesses := [⟨0, 0, 1, true⟩] } := by
  intro ok
  have h := ok.2.2 ⟨0, 0, 1, true⟩ (.head _) rfl
  exact (by decide : ¬ (0 ≠ (0 : Nat) ∨ (0#64).toNat + 8 ≤ 1 ∨ 8 ≤ (0#64).toNat)) h

abbrev Result (α : Type) := StepOutcome α × StepObs × UmemView

section Terms

variable {S : AlgSig} {Φ : List (Ty S × SecrecyLabel)} {Δ : List (BindEntry S)}
  {p q : Nat} {a : Ty S} {l : SecrecyLabel}

/-- The contextual optimizer traverses binders and folds constant control
and arithmetic. It applies to every intrinsically typed open input. -/
@[expose] def compileTerm (t : Term S Φ Δ p q a l) : Option (Term S Φ Δ p q a l) :=
  some (optimizeOpenBoxTerm ⟨t⟩).unbox

theorem compileTerm_total :
    TotalOn (fun _ : Term S Φ Δ p q a l => True) compileTerm :=
  fun _ _ => ⟨_, rfl⟩

/-- Lift the spatial triple to the state used by PassContract. A trap is
absorbing. The two passes preserve both the accumulated log and ownership. -/
@[expose] def passWP (φ : PhiEnv Φ) (δ : DeltaEnv Δ) (t : Term S Φ Δ p q a l)
    (Q : Result a.denote → Prop) (w : Result a.denote) : Prop :=
  match w.1 with
  | .trapped .. => Q w
  | .ok _ st => LocalWP concreteUmemHeapModel (fun s => evalSem φ δ s t)
      (fun o obs own => Q (o, w.2.1.append obs, own)) st w.2.2

/-- Split the fused optimizer into arithmetic and control passes. The latter
can eliminate a public branch exposed by folding its comparison. -/
@[expose] def runPass (F : Algebra S) (t : Term S Φ Δ p q a l) : Option (Term S Φ Δ p q a l) :=
  some (walk F (.refl Φ) t)

theorem pass_verified (F : Algebra S) (ok : Sound F) (φ : PhiEnv Φ) (δ : DeltaEnv Δ) :
    TotalOn (fun _ : Term S Φ Δ p q a l => True) (runPass F) ∧
    PassContract (Term S Φ Δ p q a l) (Term S Φ Δ p q a l) _ _ (runPass F) Eq
      (passWP φ δ) (passWP φ δ) := by
  refine ⟨fun _ _ => ⟨_, rfl⟩, ⟨?_⟩⟩
  intro t b h w v hw Q hq
  cases hw
  unfold runPass at h
  cases h
  rcases w with ⟨out, obs, f⟩
  cases out with
  | trapped => exact ⟨_, rfl, hq⟩
  | ok x st =>
    intro frame total split hr
    obtain ⟨own, z, join, model, intact, post⟩ := hq frame total split hr
    simp only [walk_sound ok]
    exact ⟨own, z, join, model, intact, _, rfl, post⟩

@[expose] def arithmetic (S : AlgSig) : Algebra S := { expr := foldHead }
@[expose] def control (S : AlgSig) : Algebra S := { term := foldControl }

theorem two_pass_verified (φ : PhiEnv Φ) (δ : DeltaEnv Δ) :
    let compile := fun t : Term S Φ Δ p q a l =>
      (runPass (arithmetic S) t).bind (runPass (control S))
    TotalOn (fun _ => True) compile ∧
    PassContract (Term S Φ Δ p q a l) (Term S Φ Δ p q a l) _ _ compile
      (fun w x => ∃ v, w = v ∧ v = x) (passWP φ δ) (passWP φ δ) := by
  have fst := pass_verified (p := p) (q := q) (a := a) (l := l) (arithmetic S)
    ⟨optimize_sound.expr, copy_sound.term⟩ φ δ
  have snd := pass_verified (p := p) (q := q) (a := a) (l := l) (control S)
    ⟨copy_sound.expr, optimize_sound.term⟩ φ δ
  exact ⟨fst.1.comp snd.1 (fun _ _ _ _ => trivial), fst.2.comp snd.2⟩

theorem compileTerm_contract (φ : PhiEnv Φ) (δ : DeltaEnv Δ) :
    PassContract (Term S Φ Δ p q a l) (Term S Φ Δ p q a l) _ _ compileTerm Eq
      (passWP φ δ) (passWP φ δ) :=
  (pass_verified optimize optimize_sound φ δ).2

/-- Totality and simulation must be supplied together. -/
theorem compileTerm_verified (φ : PhiEnv Φ) (δ : DeltaEnv Δ) :
    TotalOn (fun _ : Term S Φ Δ p q a l => True) compileTerm ∧
    PassContract (Term S Φ Δ p q a l) (Term S Φ Δ p q a l) _ _ compileTerm Eq
      (passWP φ δ) (passWP φ δ) :=
  ⟨compileTerm_total, compileTerm_contract φ δ⟩

end Terms

section Mutations
variable {α : Type}

/-- The exact client postcondition demanded by Eq correspondence. -/
@[expose] def Transfers (src tgt : Result α) : Prop :=
  ∀ Q : Result α → Prop, Q src → ∃ s', s' = tgt ∧ Q s'

theorem transfers_iff (src tgt : Result α) : Transfers src tgt ↔ src = tgt := by
  constructor
  · intro h
    obtain ⟨w, hw, he⟩ := h (fun x => src = x) rfl
    exact he.trans hw
  · intro h Q hq
    exact ⟨src, h, hq⟩

/-- Any successful compilation with this contract is subject to the
mutation tests below, on every input with an intact source frame. -/
theorem transfers_of_contract {S : AlgSig} {Φ : List (Ty S × SecrecyLabel)}
    {Δ : List (BindEntry S)} {p q : Nat} {a : Ty S} {l : SecrecyLabel}
    {F : Term S Φ Δ p q a l → Option (Term S Φ Δ p q a l)}
    {φ : PhiEnv Φ} {δ : DeltaEnv Δ}
    (pass : PassContract _ _ _ _ F Eq (passWP φ δ) (passWP φ δ))
    (src tgt : Term S Φ Δ p q a l) (ok : F src = some tgt)
    (v : a.denote) (st : MachineState) (trace : StepObs) (w f z w' : UmemView)
    (split : viewOp w f = some z) (model : concreteUmemHeapModel.realizes st z)
    (safe : LocalWP concreteUmemHeapModel (fun s => evalSem φ δ s src)
      (fun _ _ own => own = w') st w) :
    let result := fun t : Term S Φ Δ p q a l =>
      let out := evalSem φ δ st t
      (out.1, trace.append out.2, w')
    Transfers (result src) (result tgt) := by
  intro result Q h
  have source : passWP φ δ src (fun x => Q x ∧ x.2.2 = w') (.ok v st, trace, w) := by
    intro frame total join real
    obtain ⟨own, total', join', real', intact, eq⟩ := safe frame total join real
    subst own
    exact ⟨w', total', join', real', intact, h, rfl⟩
  have target := pass.move src tgt ok _ _ rfl _ source
  obtain ⟨own, _, _, _, _, _, rfl, hq, ho⟩ := target f z split model
  change own = w' at ho
  subst own
  exact ⟨_, rfl, hq⟩

theorem extra_memory_event_rejected (w : Result α) (ev : MemAccess) :
    ¬ Transfers w (w.1, { w.2.1 with memAccesses := ev :: w.2.1.memAccesses }, w.2.2) := by
  intro h
  have hl := congrArg (fun z : Result α => z.2.1.memAccesses.length) ((transfers_iff ..).mp h)
  exact Nat.ne_of_lt (Nat.lt_succ_self _) hl

theorem scratch_clobber_rejected (src tgt : Result α) (scratch : Nat)
    (h : (resultState src.1).regs scratch ≠ (resultState tgt.1).regs scratch) :
    ¬ Transfers src tgt := by
  intro ok
  exact h (congrArg (fun z : Result α => (resultState z.1).regs scratch)
    ((transfers_iff ..).mp ok))

theorem unmatched_trap_rejected (v : α) (st : MachineState) (obs : StepObs) (f : UmemView)
    (r : TrapReason) :
    ¬ Transfers (.ok v st, obs, f) (.trapped r st, obs, f) := by
  intro h
  cases (transfers_iff ..).mp h

end Mutations

namespace IPC

inductive Key where
  | base | offset | capacity | bank | rights | generation | reply | status
  deriving DecidableEq, Hashable, Repr

instance : FlatReadPlan.Shortcut (ReadTree Key Nat Bool) :=
  ⟨fun a b k h => withPtrEq a b k h, fun _ _ _ _ => rfl⟩

inductive Goal where
  | bounds | alignment | rights | protocol
  deriving DecidableEq, Repr

abbrev World := Key → Nat

@[expose] def payloadAddr (base offset : Nat) : BitVec 64 :=
  BitVec.ofNat 64 base + BitVec.ofNat 64 offset

@[expose] def layoutExample (offset : Nat) : World
  | .base => 4096
  | .offset => offset
  | .capacity => 64
  | .bank => 7
  | .rights => 2
  | .generation | .reply => 3
  | .status => 1

@[expose] def addressExpr (ρ : World) : Expr stdAlgSig [] [] (.word 64) .pub :=
  .bvBin .add .nil (.litWord (BitVec.ofNat 64 (ρ .base)) .nil)
    (.litWord (BitVec.ofNat 64 (ρ .offset)) .nil)

@[expose] def address (ρ : World) := payloadAddr (ρ .base) (ρ .offset)

theorem addressExpr_eval (ρ : World) :
    evalExpr .nil .nil (addressExpr ρ) = address ρ := rfl

/-- The software slot state is versioned independently of the reply.
Only state 1 denotes an in-flight slot. Unknown codes fail closed. -/
@[expose] def slot (status gen : Nat) : GenLeaseSlot :=
  ⟨false, match status with
    | 0 => .idle gen
    | 1 => .inFlight gen
    | _ => .canceling gen⟩

/-- Unbounded arithmetic checks that the entire 8-byte write fits, including
the final byte, before interpreting the modular address. Require a canonical
rights byte and the same bank and rights check as the machine instruction. -/
@[expose] def Meaning (ρ : World) : Goal → Prop
  | .bounds => ρ .offset + 8 ≤ ρ .capacity ∧ ρ .base + ρ .capacity ≤ 2^64
  | .alignment => (address ρ).toNat % 8 = 0
  | .rights => ρ .rights < 256 ∧
      (ρ .bank == 7 && decide (u8And (ρ .rights).toUInt8 2 = 2)) = true
  | .protocol => (slot (ρ .status) (ρ .generation)).complete (ρ .reply) =
      some ⟨false, .idle (ρ .generation + 1)⟩

@[expose] def plan : Goal → Unit → ReadTree Key Nat Bool
  | .bounds, _ =>
    .read .offset fun off => .read .capacity fun size => .read .base fun base =>
      .ret (decide (off + 8 ≤ size ∧ base + size ≤ 2^64))
  | .alignment, _ =>
    .read .base fun base => .read .offset fun off =>
      .ret (decide ((payloadAddr base off).toNat % 8 = 0))
  | .rights, _ =>
    .read .bank fun bank => .read .rights fun rights =>
      .ret (decide (rights < 256) && (bank == 7 && decide (u8And rights.toUInt8 2 = 2)))
  | .protocol, _ =>
    .read .status fun status => .read .generation fun gen => .read .reply fun reply =>
      .ret (decide ((slot status gen).complete reply =
        some ⟨false, .idle (gen + 1)⟩))

@[expose] def checker : Replay Key Nat Goal Unit Meaning where
  plan := plan
  sound := by
    intro g c ρ h
    cases g <;> simp only [plan, ReadTree.evalWithLog, Bool.and_eq_true, decide_eq_true_eq,
      Meaning, address] at h ⊢ <;> exact h
  stable g c := stable_log (plan g c)
  live := ⟨.bounds, (), layoutExample 16, rfl⟩

/-- A finite DAG with four persistent proof nodes. Bounds and alignment
share the address inputs, while neither logical check depends on layout.
The fields force each node once, even when the root is later queried twice. -/
structure Cache (ρ : World) where
  bounds : Line checker .bounds () ρ
  alignment : Line checker .alignment () ρ
  rights : Line checker .rights () ρ
  protocol : Line checker .protocol () ρ

variable {ρ : World}

@[expose] def cold (ρ : World) : Cache ρ :=
  ⟨checker.run .bounds () ρ, checker.run .alignment () ρ,
   checker.run .rights () ρ, checker.run .protocol () ρ⟩

@[expose] def edit (c : Cache ρ) (τ : World) : Cache τ :=
  ⟨c.bounds.refresh τ, c.alignment.refresh τ, c.rights.refresh τ, c.protocol.refresh τ⟩

@[expose] def Cache.verdict (c : Cache ρ) : Bool :=
  c.bounds.result.1 && c.alignment.result.1 && c.rights.result.1 && c.protocol.result.1

@[expose] def Cache.invalidated (c : Cache ρ) : List Goal :=
  (if c.bounds.ran then [.bounds] else []) ++ (if c.alignment.ran then [.alignment] else []) ++
  (if c.rights.ran then [.rights] else []) ++ (if c.protocol.ran then [.protocol] else [])

theorem Cache.sound (c : Cache ρ) (h : c.verdict = true) : ∀ g, Meaning ρ g := by
  simp only [verdict, Bool.and_eq_true] at h
  intro g
  cases g with
  | bounds => exact c.bounds.sound h.1.1.1
  | alignment => exact c.alignment.sound h.1.1.2
  | rights => exact c.rights.sound h.1.2
  | protocol => exact c.protocol.sound h.2

theorem Cache.eq_cold (c : Cache ρ) : c.verdict = (cold ρ).verdict := by
  unfold verdict
  rw [c.bounds.exactRun, c.alignment.exactRun, c.rights.exactRun, c.protocol.exactRun,
    (cold ρ).bounds.exactRun, (cold ρ).alignment.exactRun, (cold ρ).rights.exactRun,
    (cold ρ).protocol.exactRun]

end IPC

open IPC in
/-- Even a failing edit, or an edit of a previously failing command,
replays exactly the address nodes. No assumption on the old verdict. -/
theorem ipc_layout_offset_edit_incremental_eq_cold {ρ : World} (c : Cache ρ)
    (off : Nat) (changed : ρ .offset ≠ off) :
    let τ := updateKey ρ .offset off
    let next := edit c τ
    next.invalidated = [.bounds, .alignment] ∧ next.verdict = (cold τ).verdict ∧
      next.rights.result = c.rights.result ∧ next.protocol.result = c.protocol.result := by
  intro τ next
  refine ⟨?_, next.eq_cold, ?_, ?_⟩
  · simp only [next, Cache.invalidated, edit]
    rw [Line.ran_refresh, Line.ran_refresh, Line.ran_refresh, Line.ran_refresh]
    simp only [checker, plan,
      ReadTree.evalWithLog, agrees, List.all_cons, List.all_nil]
    simp [τ, updateKey, changed]
  · rw [next.rights.exactRun, c.rights.exactRun]
    rfl
  · rw [next.protocol.exactRun, c.protocol.exactRun]
    rfl

namespace IPC

@[expose] def liveCheck : Bool :=
  let old := cold (layoutExample 16)
  let new := edit old (layoutExample 24)
  let bad := edit new (layoutExample 64)
  let stale := edit new (updateKey (layoutExample 24) .reply 2)
  let idle := edit new (updateKey (layoutExample 24) .status 0)
  let canceled := edit new (updateKey (layoutExample 24) .status 2)
  FlatReadPlan.threeEdits && old.verdict && new.verdict && !bad.verdict && !stale.verdict &&
    !idle.verdict && !canceled.verdict &&
    decide (new.invalidated = [.bounds, .alignment]) &&
    decide (bad.invalidated = [.bounds, .alignment]) && decide (stale.invalidated = [.protocol])

theorem layout_mutations : liveCheck = true := by rfl

/-! ## The checked payload store -/

variable {ρ : World}

abbrev Block := Term stdAlgSig [] [] 0 0 (.word 64) .pub

/-- The command whose address and capability feed the persistent checks.
Generation is a logical completion obligation, separate from the hardware
store: the slot automaton consumes the reply after the write. -/
@[expose] def staged (ρ : World) (word : BitVec 64) :
    BoxCode stdAlgSig [] [] 0 0 (.word 64) .pub :=
  ⟨.specCapCheck 7 2 .nil (.litCap ⟨0, ρ .bank, (ρ .rights).toUInt8, 0, 0⟩ .nil)
    (.memStore 0 .b8 .nil .nil (.wordToAddr (addressExpr ρ)) (.litWord word .nil)
      (.ret (Nat.le_refl 0) (.litWord word .nil)))⟩

@[expose] def Apart (ρ : World) (f : ProtectedRange) :=
  0 ≠ f.space ∨ (address ρ).toNat + 8 ≤ f.first ∨ f.limit ≤ (address ρ).toNat

@[expose] def stored (ρ : World) (word : BitVec 64) (st : MachineState) : MachineState :=
  { st with meter := st.meter - 1
            mem := fun sp a => if sp == 0 && decide (a.toNat = (address ρ).toNat) then word else st.mem sp a }

@[expose] def writeObs (ρ : World) : StepObs :=
  { StepObs.empty with memAccesses := [⟨0, address ρ, 8, true⟩] }

@[expose] def storeOwn (ρ : World) : UmemView :=
  Spatial.singleton (Spatial.wordPath 0 (address ρ)) (.rwTwistPage 0)

@[expose] def Post (ρ : World) (word : BitVec 64) (st : MachineState) (f : ProtectedRange)
    (out : Result (BitVec 64)) : Prop :=
  out = (.ok word (stored ρ word st), writeObs ρ, storeOwn ρ) ∧
    f.Intact st (resultState out.1) out.2.1 ∧ ∀ g, Meaning ρ g

@[expose] def storeWP (ρ : World) (word : BitVec 64) (st : MachineState)
    (f : ProtectedRange) (b : Block) : Prop :=
  LocalWP concreteUmemHeapModel (fun s => evalSem .nil .nil s b)
    (fun o obs own => Post ρ word st f (o, obs, own)) st (storeOwn ρ)

theorem storeOwn_realized (st : MachineState) (aligned : Meaning ρ .alignment) :
    concreteUmemHeapModel.realizes st (storeOwn ρ) :=
  Spatial.realizes_singleton (.mutableWord 0 (address ρ) aligned)

theorem staged_store (word : BitVec 64) (st : MachineState) (fuel : st.meter ≠ 0)
    (rights : Meaning ρ .rights) :
    evalSem .nil .nil st (staged ρ word).unbox =
      (.ok word (stored ρ word st), writeObs ρ) := by
  have gate := rights.2
  simp only [staged, evalSem, evalExpr, ↓reduceIte, beq_eq_false_iff_ne.mpr fuel,
    Bool.false_eq_true]
  split
  · rfl
  · next denied => exact absurd gate denied

theorem bank_mismatch (word : BitVec 64) (st : MachineState) (wrong : ρ .bank ≠ 7) :
    evalSem .nil .nil st (staged ρ word).unbox = (.trapped .capFault st, StepObs.empty) ∧
    evalSem .nil .nil st (optimizeOpenBoxTerm (staged ρ word)).unbox =
      (.trapped .capFault st, StepObs.empty) := by
  rw [optimizeOpenBoxTerm_evalSem_eq]
  simp only [staged, evalSem, evalExpr, beq_eq_false_iff_ne.mpr wrong, Bool.false_and,
    Bool.false_eq_true, ↓reduceIte, and_self]

theorem stored_intact (word : BitVec 64) (st : MachineState) (f : ProtectedRange)
    (apart : Apart ρ f) : f.Intact st (stored ρ word st) (writeObs ρ) := by
  refine ⟨rfl, ?_, ?_⟩
  · intro a lower upper
    simp only [stored]
    split
    · rename_i h
      simp only [Bool.and_eq_true] at h
      obtain ⟨sp, adr⟩ := h
      have eq := BitVec.eq_of_toNat_eq (of_decide_eq_true adr)
      subst a
      rcases apart with ns | le | ge
      · exact False.elim (ns (eq_of_beq sp).symm)
      · exact False.elim ((Nat.not_lt_of_ge le) lower)
      · exact False.elim ((Nat.not_lt_of_ge ge) upper)
    · rfl
  · intro ev hev _
    have h : ev = ⟨0, address ρ, 8, true⟩ := List.mem_singleton.mp hev
    subst ev
    exact apart

/-- Transfer the IPC specification through the optimizer. The caller chooses
the value, machine and protected range, including the scratch register.
The witnesses name the actual target block and exact state after the write. -/
theorem compiled_wp (c : Cache ρ) (ok : c.verdict = true) (word : BitVec 64)
    (st : MachineState) (f : ProtectedRange) (fuel : st.meter ≠ 0) (apart : Apart ρ f) :
    ∃ b : Block, compileTerm (staged ρ word).unbox = some b ∧
      storeWP ρ word st f b := by
  obtain ⟨b, hb⟩ := compileTerm_total (staged ρ word).unbox trivial
  let initial : Result (BitVec 64) := (.ok 0 st, StepObs.empty, storeOwn ρ)
  have src : passWP .nil .nil (staged ρ word).unbox (Post ρ word st f) initial := by
    intro frame total split hr
    have mem (i : Nat) (a : BitVec 64) :
        (i = 0 ∧ a = address ρ) ∨ (stored ρ word st).mem i a = st.mem i a := by
      simp only [stored]
      split
      · next h => exact .inl (by simpa only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, BitVec.toNat_inj] using h)
      · exact .inr rfl
    have focus : Spatial.focus (Spatial.wordPath 0 (address ρ)) (storeOwn ρ) =
        .exclLeaf (.rwTwistPage 0) := Spatial.focus_singleton _ _
    obtain ⟨model, intact⟩ := Spatial.mutable_update focus split hr mem rfl rfl
    simp only [staged_store word st fuel (c.sound ok .rights)]
    exact ⟨_, _, split, model, intact, rfl, stored_intact word st f apart, c.sound ok⟩
  have tgt := (compileTerm_contract .nil .nil).move _ _ hb _ _ rfl _ src
  refine ⟨b, hb, ?_⟩
  intro frame total split hr
  obtain ⟨own, total', h, model, intact, x, rfl, post⟩ := tgt frame total split hr
  refine ⟨own, total', h, model, intact, ?_⟩
  have empty (o : StepObs) : StepObs.append StepObs.empty o = o := by
    cases o
    simp only [StepObs.append, StepObs.empty, Prelude.StepObs.append, Prelude.StepObs.empty,
      List.nil_append, Nat.zero_add, Bool.false_or]
  simp only [initial, empty] at post
  exact post

@[expose] def demoState : MachineState :=
  { pc := 0, regs := fun _ => 19, mem := fun _ _ => 31, transcript := [],
    squeezeCursor := 0, meter := 8 }

/-- An actual nonempty frame in the same address space as the payload.
The old framed word, new payload, and preserved scratch differ. -/
theorem stored_intact_witness :
    let f : ProtectedRange := ⟨0, 4096, 4112, 5⟩
    let τ := layoutExample 24
    let after := stored τ 42 demoState
    f.Intact demoState after (writeObs τ) ∧ after.mem 0 4096 = 31 ∧
      after.mem 0 4120 = 42 ∧ after.regs 5 = 19 := by
  intro f τ after
  have a : Apart τ f := .inr (.inr (by decide +kernel))
  exact ⟨stored_intact 42 demoState f a, rfl, rfl, rfl⟩

/-- The target triple is witnessed with a real live slot beside the
mutable payload. The frame rule keeps both lease registers intact. -/
theorem framed_edit_witness :
    let f : ProtectedRange := ⟨0, 4096, 4112, 5⟩
    let τ := layoutExample 24
    let c := edit (cold (layoutExample 16)) τ
    let slotFrame := Spatial.singleton (Spatial.slotPath 0) (.soonSlot 0 0)
    c.verdict = true ∧ Apart τ f ∧ f.first < f.limit ∧
    Spatial.focus (Spatial.slotPath 0) slotFrame = .exclLeaf (.soonSlot 0 0) ∧
    (∃ z, viewOp (storeOwn τ) slotFrame = some z ∧
      concreteUmemHeapModel.realizes Spatial.ipcInitial z) ∧
    ∃ b : Block, compileTerm (staged τ 42).unbox = some b ∧
      storeWP τ 42 Spatial.ipcInitial f b := by
  intro f τ c slotFrame
  have a : Apart τ f := .inr (.inr (by decide +kernel))
  have ok : c.verdict = true := by unfold c τ; rfl
  refine ⟨ok, a, by decide +kernel, Spatial.focus_singleton _ _, ?_,
    compiled_wp c ok 42 Spatial.ipcInitial f (by decide) a⟩
  exact Spatial.singleton_pair (i := 1) (j := 0)
    (p := Spatial.radix 0 ++ Spatial.radix ((address τ).toNat / 8)) (q := Spatial.radix 0)
    (by decide) (.mutableWord 0 (address τ) (c.sound ok .alignment)) (.soon 0 0 rfl rfl)

/-- The first pass exposes the boolean literal. The second discards the
dead branch under the correct context extension. Both pass contracts and
totality hold on this same closed, inhabited judgement. -/
theorem two_pass_witness :
    let pass := fun t : Block => (runPass (arithmetic stdAlgSig) t).bind
      (runPass (control stdAlgSig))
    let e : Block := .gammaMux (secCond := .pub) .nil
      (.bvUlt .nil (.litWord 4#64 .nil) (.litWord 5#64 .nil))
      (.ret (Nat.le_refl _) (.bvBin .add .nil (.litWord 19 .nil) (.litWord 23 .nil)))
      (.ret (Nat.le_refl _) (.litWord 0 .nil))
    Sound (arithmetic stdAlgSig) ∧ Sound (control stdAlgSig) ∧
    TotalOn (fun _ => True) pass ∧
    PassContract Block Block _ _ pass (fun w x => ∃ v, w = v ∧ v = x)
      (passWP .nil .nil) (passWP .nil .nil) ∧
    pass e = some (.letPhi .nil (.ret (Nat.le_refl 0) (.litBool true .nil))
      (.ret (Nat.le_refl 0) (.litWord 42 .nil))) := by
  intro pass e
  have ok := two_pass_verified (S := stdAlgSig) (p := 0) (q := 0) (a := .word 64)
    (l := .pub) .nil .nil
  refine ⟨⟨optimize_sound.expr, copy_sound.term⟩, ⟨copy_sound.expr, optimize_sound.term⟩,
    ok.1, ok.2, ?_⟩
  have step : runPass (arithmetic stdAlgSig) e =
      some (.gammaMux (secCond := .pub) .nil (.litBool true .nil)
        (.ret (Nat.le_refl _) (.litWord 42 .nil)) (.ret (Nat.le_refl _) (.litWord 0 .nil))) := by
    simp only [e, runPass, arithmetic, walk, elimBoxExpr]
    rfl
  unfold pass
  rw [step]
  simp only [runPass, control, walk, elimBoxExpr, Option.bind_some]
  change some (Term.letPhi .nil (.ret (Nat.le_refl 0) (.litBool true .nil))
    (walk copy .wk (show Block from .ret (Nat.le_refl 0) (.litWord 42 .nil)))) = _
  simp only [walk, elimBoxExpr, copy]

theorem software_slot_witness :
    Meaning (layoutExample 16) .protocol ∧ Meaning (layoutExample 16) .rights ∧
    Meaning (layoutExample 16) .bounds ∧ Meaning (layoutExample 16) .alignment := by
  have all := (cold (layoutExample 16)).sound (by rfl)
  exact ⟨all _, all _, all _, all _⟩

end IPC

end Aurora.Core.IncrementalReplay
