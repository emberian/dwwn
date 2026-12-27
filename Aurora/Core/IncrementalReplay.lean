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

/-- A line retains the program, its verdict and its dynamic footprint. The
batch is an index. Membership and agreement with the original tree are proof
obligations, so neither the list of worlds nor the tree is run on refresh. -/
structure Line [DecidableEq V] (R : Replay K V G C M) (g : G) (c : C) (ρ : K → V)
    (batch : List (K → V)) where
  program : FlatReadPlan K V Bool
  correct : ∀ τ ∈ batch, program.eval τ = some ((R.plan g c).evalWithLog τ)
  result : Bool × List K
  ran : Bool
  exactRun : result = (R.plan g c).evalWithLog ρ

variable {R : Replay K V G C M} {g : G} {c : C} {ρ : K → V}
  {batch : List (K → V)} [DecidableEq V]

/-- Compile once, before any edits. Include the initial world even for an
empty edit batch. The finite answer sets may contain unbounded values. -/
@[expose] def Replay.run [DecidableEq K] [Hashable K] [Hashable V]
    [FlatReadPlan.Shortcut (ReadTree K V Bool)]
    (R : Replay K V G C M) (g : G) (c : C) (ρ : K → V) (future : List (K → V)) :
    Line R g c ρ (ρ :: future) :=
  let p := FlatReadPlan.compile (R.plan g c)
    (FlatReadPlan.batchDomain (ρ :: future))
  have valid : ∀ τ ∈ ρ :: future, p.eval τ = some ((R.plan g c).evalWithLog τ) := by
    obtain ⟨_, rfl, ok⟩ := FlatReadPlan.compile_batch (R.plan g c) (ρ :: future)
    exact ok
  have initial := valid ρ (.head _)
  ⟨p, valid, (p.eval ρ).get (by rw [initial]; rfl), true, Option.get_of_eq_some _ initial⟩

@[expose] def agrees (ρ τ : K → V) (ks : List K) : Bool :=
  ks.all fun k => decide (ρ k = τ k)

theorem agrees_iff (ρ τ : K → V) (ks : List K) :
    agrees ρ τ ks = true ↔ agreesOnKeys ρ τ ks := by
  simp only [agrees, List.all_eq_true, decide_eq_true_eq, agreesOnKeys]

/-- A hit reuses the old log. A miss interprets only the retained first-order
rows. New domains must be provisioned explicitly at the batch boundary. -/
@[expose] def Line.refresh (l : Line R g c ρ batch) (τ : K → V) (covered : τ ∈ batch) :
    Line R g c τ batch :=
  if h : agrees ρ τ l.result.2 then
    ⟨l.program, l.correct, l.result, false, l.exactRun.trans (R.stable g c ρ τ
      (by rw [← l.exactRun]; exact (agrees_iff ..).mp h))⟩
  else
    have ok := l.correct τ covered
    ⟨l.program, l.correct, (l.program.eval τ).get (by rw [ok]; rfl),
      true, Option.get_of_eq_some _ ok⟩

theorem Line.ran_refresh (l : Line R g c ρ batch) (τ : K → V) (covered : τ ∈ batch) :
    (l.refresh τ covered).ran = !(agrees ρ τ ((R.plan g c).evalWithLog ρ).2) := by
  rw [← l.exactRun]
  unfold refresh
  split <;> rename_i h <;> simp only [h, Bool.not_true, Bool.not_false, Bool.not_eq_true] at *

theorem Line.refresh_program (l : Line R g c ρ batch) (τ : K → V) (covered : τ ∈ batch) :
    (l.refresh τ covered).program = l.program ∧
      l.program.eval τ = some (l.refresh τ covered).result := by
  rw [Line.exactRun, l.correct τ covered]
  unfold refresh
  split <;> exact ⟨rfl, rfl⟩

theorem Line.sound (l : Line R g c ρ batch) (h : l.result.1 = true) : M ρ g :=
  R.sound g c ρ (by rw [← l.exactRun]; exact h)

/-- A successful run transfers across a distinct edit outside its footprint.
A checker may read every key, so the edit and its agreement are explicit. -/
theorem Replay.live_hit (l : Line R g c ρ batch) (τ : K → V) (covered : τ ∈ batch)
    (changed : τ ≠ ρ) (ok : l.result.1 = true) (agree : agreesOnKeys ρ τ l.result.2) :
    τ ≠ ρ ∧ M τ g ∧ (l.refresh τ covered).result = l.result ∧
      (l.refresh τ covered).ran = false := by
  have yes := (agrees_iff ..).mpr agree
  have hit : (l.refresh τ covered).result = l.result ∧ (l.refresh τ covered).ran = false := by
    rw [Line.refresh, dite_eq_left yes]
    exact ⟨rfl, rfl⟩
  exact ⟨changed, (l.refresh τ covered).sound (by rw [hit.1, ok]), hit⟩

/-- An edit that changes any key in the previous dynamic footprint forces a
cache miss and evaluates only the retained first-order plan on `τ`. -/
theorem Replay.live_miss (l : Line R g c ρ batch) (τ : K → V) (covered : τ ∈ batch)
    (k : K) (read : k ∈ l.result.2) (diff : ρ k ≠ τ k) :
    τ ≠ ρ ∧ (l.refresh τ covered).ran = true ∧
      (l.refresh τ covered).program = l.program ∧
      l.program.eval τ = some (l.refresh τ covered).result ∧
      (l.refresh τ covered).result = (R.plan g c).evalWithLog τ := by
  have neq : τ ≠ ρ := fun eq => diff (congrFun eq.symm k)
  have disagree : agrees ρ τ l.result.2 = false := by
    apply Bool.eq_false_iff.mpr
    intro yes
    exact diff ((agrees_iff ρ τ l.result.2).mp yes k read)
  have miss : (l.refresh τ covered).ran = true := by
    rw [Line.ran_refresh, ← l.exactRun, disagree]
    rfl
  obtain ⟨prog, evalEq⟩ := l.refresh_program τ covered
  exact ⟨neq, miss, prog, evalEq, (l.refresh τ covered).exactRun⟩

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

theorem lookup_eq_true_iff (mem : ByteArray) (k : UInt8) :
    lookup mem k = true ↔ mem.data[k.toNat]? = some 1 := by
  unfold lookup
  cases mem.data[k.toNat]? with
  | none => simp
  | some b => simp

theorem lookup_non_one_false (mem : ByteArray) (k : UInt8) (b : UInt8)
    (h : mem.data[k.toNat]? = some b) (ne : b ≠ 1) : lookup mem k = false := by
  unfold lookup
  rw [h]
  exact decide_eq_false ne

theorem lookup_oob_false (mem : ByteArray) (k : UInt8) (h : mem.size ≤ k.toNat) :
    lookup mem k = false := by
  unfold lookup
  rw [ByteArray.size] at h
  rw [Array.getElem?_eq_none h]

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

/-- The certificate names the second leaf. The checker validates it against
the claimed pair before using it as a lookup index. A wrong witness fails
even on a memory image containing only ones. -/
@[expose] def pointerReplay : Replay UInt8 Bool Pointers UInt8 dereference where
  plan g leaf := if leaf = g.2.2 then
    conditionalWalk g.1 (fun b => if b then leaf else g.2.1) id else .ret false
  sound := by
    intro g leaf ρ h
    split at h
    · next e => subst leaf; exact h
    · cases h
  stable _ _ := stable_log _
  live := ⟨(0, 1, 2), 2, fun _ => true, rfl⟩

@[expose] def pointerImage (a b c d : UInt8) := lookup ⟨#[a, b, c, d]⟩

/-- The two images differ at byte three, outside the current read path. -/
theorem pointer_live_hit :
    let first := pointerImage 0 1 0 0
    let other := pointerImage 0 1 0 1
    let g : Pointers := (0, 1, 2)
    let old := pointerReplay.run g 2 first [other]
    let hit := old.refresh other (.tail _ (.head _))
    other ≠ first ∧ dereference other g ∧ hit.result = old.result ∧ hit.ran = false := by
  intro first other g old hit
  apply Replay.live_hit old other (.tail _ (.head _))
  · intro e
    have h : true = false := congrFun e 3
    cases h
  · rw [Line.exactRun]; rfl
  · rw [Line.exactRun]
    exact (agrees_iff ..).mp rfl

/-- Changing byte zero alters a key in the previous dynamic footprint and
forces a cache miss on the retained first-order program. -/
theorem pointer_live_miss :
    let first := pointerImage 0 1 0 0
    let moved := pointerImage 1 1 0 1
    let g : Pointers := (0, 1, 2)
    let old := pointerReplay.run g 2 first [moved]
    let miss := old.refresh moved (.tail _ (.head _))
    moved ≠ first ∧ miss.ran = true ∧ miss.program = old.program ∧
      old.program.eval moved = some miss.result ∧
      miss.result = (false, [0, 2]) := by
  intro first moved g old miss
  have h := Replay.live_miss old moved (.tail _ (.head _)) 0
    (by rw [Line.exactRun]; exact .head _) (by decide)
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

/-- All three changed images use the same immutable branching program. -/
@[expose] def threeEdits : Bool :=
  let g : Pointers := (0, 1, 2)
  let first := pointerImage 0 1 0 0
  let other := pointerImage 0 1 0 1
  let moved := pointerImage 1 1 0 1
  let fixed := pointerImage 1 1 1 1
  let old := pointerReplay.run g 2 first [other, moved, fixed]
  let hit := old.refresh other (.tail _ (.head _))
  let miss := hit.refresh moved (.tail _ (.tail _ (.head _)))
  let final := miss.refresh fixed (.tail _ (.tail _ (.tail _ (.head _))))
  let p := old.program
  let sampleMem : ByteArray := ⟨#[0, 1, 2]⟩
  !lookup sampleMem 0 && lookup sampleMem 1 && !lookup sampleMem 2 && !lookup sampleMem 3 &&
    !(pointerReplay.run g 1 fixed []).result.1 &&
    p.code.size == 5 && !hit.ran && miss.ran && final.ran &&
    decide (hit.result = (true, [0, 1])) && decide (miss.result = (false, [0, 2])) &&
    decide (final.result = (true, [0, 2])) && decide (some hit.result = p.eval other) &&
    decide (some miss.result = p.eval moved) && decide (some final.result = p.eval fixed)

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

namespace Mutation

abbrev Command := Term stdAlgSig [] [] 0 0 (.word 64) .pub

/-- The source reads a live caller register. The guard's bank disagrees
with the capability, so the guarded variant must trap before this read. -/
@[expose] def readScratch : Command :=
  .readReg 5 .lin (by decide) (.ret (Nat.le_refl _) (.deltaVar (.here rfl rfl .nil)))

@[expose] def denied : Command :=
  .specCapCheck 7 2 .nil (.litCap ⟨0, 3, 2, 0, 0⟩ .nil) readScratch

/-- In the test state the receiver already holds 50. Writing it back
still spends meter and produces an observable write. -/
@[expose] def extraStore (t : Command) : Option Command :=
  some (.memStore 0 .b8 .nil .nil (.litAddr 8 .nil) (.litWord 50 .nil) t)

@[expose] def clobber (t : Command) : Option Command :=
  some (.parCommit .nil .nil (.cons 5 .nil (.litWord 89 .nil) (.nil .nil))
    none (fun _ => .nil) t)

@[expose] def dropGuard : Command → Option Command
  | .specCapCheck _ _ .nil _ k => some k
  | t => compileTerm t

open Spatial (ipcOwn ipcFrame ipcTotal ipcInitial)

/-- Instantiate the frame obligation with the live DMA lease, two owned
words and the separate caller word. The source must preserve the input
state on this execution, including when it traps. -/
private theorem preserve {F : Command → Option Command}
    (pass : PassContract Command Command _ _ F Eq (passWP .nil .nil) (passWP .nil .nil))
    (src tgt : Command) (ok : F src = some tgt)
    (fixed : resultState (evalSem .nil .nil ipcInitial src).1 = ipcInitial) :
    let result := fun t : Command =>
      let z := evalSem .nil .nil ipcInitial t
      (z.1, StepObs.empty.append z.2, ipcOwn 0)
    result src = result tgt := by
  apply (transfers_iff ..).mp
  refine transfers_of_contract pass src tgt ok 0#64 ipcInitial .empty (ipcOwn 0)
    ipcFrame (ipcTotal 0) (ipcOwn 0) (Spatial.ipc_split 0) Spatial.ipc_initial_live.1 ?_
  intro f total join real
  dsimp only
  rw [fixed]
  exact ⟨_, _, join, real, Spatial.concrete_intact_refl _ _, rfl⟩

end Mutation

open Mutation in
theorem extraStore_refuted :
    ¬ PassContract Command Command _ _ extraStore Eq (passWP .nil .nil) (passWP .nil .nil) := by
  intro pass
  have h := preserve pass readScratch _ rfl rfl
  let w : Result (BitVec 64) := (.ok 0 Spatial.ipcInitial, .empty, Spatial.ipcOwn 0)
  -- Even forgetting the meter difference cannot hide the inserted event.
  exact extra_memory_event_rejected w ⟨0, 8, 8, true⟩ ((transfers_iff ..).mpr
    (congrArg (fun z : Result (BitVec 64) => (w.1, z.2.1, w.2.2)) h))

open Mutation in
theorem clobber_refuted :
    ¬ PassContract Command Command _ _ clobber Eq (passWP .nil .nil) (passWP .nil .nil) := by
  intro pass
  have h := preserve pass readScratch _ rfl rfl
  refine scratch_clobber_rejected _ _ 5 ?_ ((transfers_iff ..).mpr h)
  exact (by decide : 0#64 ≠ 89#64)

open Mutation in
theorem dropGuard_refuted :
    ¬ PassContract Command Command _ _ dropGuard Eq (passWP .nil .nil) (passWP .nil .nil) := by
  intro pass
  have h := preserve pass denied readScratch rfl rfl
  exact unmatched_trap_rejected 0#64 Spatial.ipcInitial .empty (Spatial.ipcOwn 0) .capFault
    ((transfers_iff ..).mpr h.symm)

end Mutations

/-! ## From replay obligations to bounded byte-image programs -/

namespace FlatReadPlan

abbrev Query := ReadTree UInt8 Bool Bool
abbrev Program := FlatReadPlan UInt8 Bool Bool

/-- Count the source tree before any sharing. A row budget meeting this
bound always suffices. A smaller budget can still fit the actual DAG. -/
@[expose] def expandedRows : Query → Nat
  | .ret _ => 1
  | .read _ f => expandedRows (f false) + expandedRows (f true) + 1

private abbrev BinaryArena := Arena (fun _ : UInt8 => [false, true]) Bool

private theorem reuse_size {s : BinaryArena} {t : Query} {b : Built s t}
    (h : reuse s t (some inferInstance) = some b) :
    b.arena.code.size = s.code.size := by
  unfold reuse at h
  dsimp only at h
  split at h
  · cases h
  · cases h
    rfl

private theorem emit_size (t : Query) (s : BinaryArena) :
    (emit (some inferInstance) t s).arena.code.size ≤ s.code.size + expandedRows t := by
  induction t generalizing s with
  | ret r =>
    rw [emit, expandedRows]
    split
    · next _ h => rw [reuse_size h]; exact Nat.le_add_right _ _
    · simp only [save, Array.size_push, Nat.le_refl]
  | read k f ih =>
    rw [emit, expandedRows]
    split
    · next _ h => rw [reuse_size h]; exact Nat.le_add_right _ _
    · let l := emit (some inferInstance) (f false) s
      let r := emit (some inferInstance) (f true) l.arena
      have hl : l.arena.code.size ≤ s.code.size + expandedRows (f false) := ih false s
      have hr : r.arena.code.size ≤ l.arena.code.size + expandedRows (f true) := ih true l.arena
      simp only [save, Array.size_push]
      change r.arena.code.size + 1 ≤ s.code.size + (expandedRows (f false) + expandedRows (f true) + 1)
      omega

/-- The limit applies to resident rows after hash-consing. -/
@[expose] def lower (limit : Nat) (t : Query) : Option Program :=
  let p := binary t
  if p.code.size ≤ limit then some p else none

theorem lower_total (limit : Nat) : TotalOn (fun t => expandedRows t ≤ limit) (lower limit) := by
  intro t fits
  have bound : (binary t).code.size ≤ expandedRows t := by
    have h := emit_size t (start (fun _ => [false, true]) Bool)
    change (binary t).code.size ≤ 0 + expandedRows t at h
    rwa [Nat.zero_add] at h
  exact ⟨binary t, ite_eq_left (Nat.le_trans bound fits)⟩

abbrev Answers := UInt8 → Bool
abbrev Log := Bool × List UInt8

@[expose] def queryWP (t : Query) (Q : Answers × Log → Prop) (s : Answers × Log) : Prop :=
  Q (s.1, t.evalWithLog s.1)

@[expose] def programWP (p : Program) (Q : ByteArray × Log → Prop)
    (s : ByteArray × Log) : Prop :=
  ∃ log, p.eval (lookup s.1) = some log ∧ Q (s.1, log)

@[expose] def representsImage (s : Answers × Log) (m : ByteArray × Log) : Prop :=
  s.1 = lookup m.1 ∧ s.2 = m.2

/-- Every postcondition on the verdict and ordered footprint survives
lowering. A missing edge, bad jump or exhausted program fails the WP. -/
theorem lower_contract (limit : Nat) :
    PassContract Query Program _ _ (lower limit) representsImage queryWP programWP where
  move := by
    intro t p h s m corr Q src
    unfold lower at h
    dsimp only at h
    split at h
    · cases h
      refine ⟨t.evalWithLog s.1, ?_, (s.1, t.evalWithLog s.1), ⟨corr.1, rfl⟩, src⟩
      rw [corr.1, binary_correct]
    · cases h

variable {G C : Type} {M : Answers → G → Prop}

/-- A checker may reject a valid goal. The source permits either verdict
in that case and requires rejection when the goal is false. -/
@[expose] def goalWP (M : Answers → G → Prop) (gc : G × C)
    (Q : Answers × Bool → Prop) (s : Answers × Bool) : Prop :=
  ∀ answer : Bool, (answer = true → M s.1 gc.1) → Q (s.1, answer)

@[expose] def forgetLog (s : Answers × Bool) (t : Answers × Log) : Prop :=
  s.1 = t.1 ∧ s.2 = t.2.1

@[expose] def extract (R : Replay UInt8 Bool G C M) (gc : G × C) : Option Query :=
  some (R.plan gc.1 gc.2)

theorem extract_contract (R : Replay UInt8 Bool G C M) :
    PassContract (G × C) Query _ _ (extract R) forgetLog (goalWP M) queryWP where
  move := by
    intro gc t h s u corr Q src
    cases Option.some.inj h
    refine ⟨(u.1, ((R.plan gc.1 gc.2).evalWithLog u.1).1), ⟨rfl, rfl⟩, ?_⟩
    rw [← corr.1]
    exact src _ (R.sound _ _ _)

@[expose] def lowerGoal (R : Replay UInt8 Bool G C M) (limit : Nat) (gc : G × C) :=
  (extract R gc).bind (lower limit)

/-- Totality depends on source size. The transfer law applies to every
successful lowering, even if sharing enabled a tighter row limit. -/
theorem lowerGoal_verified (R : Replay UInt8 Bool G C M) (limit : Nat) :
    TotalOn (fun gc => expandedRows (R.plan gc.1 gc.2) ≤ limit) (lowerGoal R limit) ∧
    PassContract (G × C) Program _ _ (lowerGoal R limit)
      (fun s m => ∃ u, forgetLog s u ∧ representsImage u m) (goalWP M) programWP := by
  have total : TotalOn (fun gc => expandedRows (R.plan gc.1 gc.2) ≤ limit) (extract R) :=
    fun _ _ => ⟨_, rfl⟩
  refine ⟨total.comp (lower_total limit) ?_, (extract_contract R).comp (lower_contract limit)⟩
  intro gc t fits h
  cases Option.some.inj h
  exact fits

theorem lowerGoal_sound (R : Replay UInt8 Bool G C M) {limit : Nat} {gc : G × C}
    {p : Program} (ok : lowerGoal R limit gc = some p) (bytes : ByteArray) :
    ∃ log, p.eval (lookup bytes) = some log ∧ (log.1 = true → M (lookup bytes) gc.1) := by
  let s := (lookup bytes, false)
  let m : ByteArray × Log := (bytes, false, [])
  have h := (lowerGoal_verified R limit).2.move gc p ok s m
    ⟨(lookup bytes, false, []), ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    (fun z => z.2 = true → M z.1 gc.1) (fun _ valid => valid)
  obtain ⟨log, run, u, ⟨v, ⟨ha, hb⟩, ⟨hc, hd⟩⟩, valid⟩ := h
  refine ⟨log, run, ?_⟩
  change v.1 = lookup bytes at hc
  change v.2 = log at hd
  rw [← hc, ← ha, ← hd, ← hb]
  exact valid

end FlatReadPlan

open Mutation FlatReadPlan in
/-- Test the compiler at its precise resident limit and execute the three
mutations on the same state used to refute their contracts. -/
@[expose] def passChecks : Bool :=
  let gc : Pointers × UInt8 := ((0, 1, 2), 2)
  let run (cmd : Command) : StepOutcome (BitVec 64) × StepObs :=
    evalSem .nil .nil Spatial.ipcInitial cmd
  let image : ByteArray := ⟨#[1, 0, 1]⟩
  (lowerGoal pointerReplay 4 gc).isNone && (lowerGoal pointerReplay 5 gc).any (fun p =>
    decide (p.eval (lookup image) = some (true, [0, 2]))) &&
    match run readScratch, run denied, extraStore readScratch, clobber readScratch, dropGuard denied with
    | (.ok x _, o), (.trapped .capFault _, _), some a, some b, some c =>
      x == 0 && o.memAccesses.isEmpty &&
      match run a, run b, run c with
      | (.ok y _, oa), (.ok z sb, _), (.ok v _, _) =>
        y == x && oa.memAccesses.length == 1 && z == 89 && sb.regs 5 == z && v == x
      | _, _, _ => false
    | _, _, _, _, _ => false

theorem passChecks_ok : passChecks = true := by rfl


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

@[expose] def addressExpr (ρ : World) (Φ : List (Ty stdAlgSig × SecrecyLabel) := []) :
    Expr stdAlgSig Φ [] (.word 64) .pub :=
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
  batch : List World
  bounds : Line checker .bounds () ρ batch
  alignment : Line checker .alignment () ρ batch
  rights : Line checker .rights () ρ batch
  protocol : Line checker .protocol () ρ batch

variable {ρ : World}

@[expose] def cold (ρ : World) (future : List World := []) : Cache ρ :=
  ⟨ρ :: future, checker.run .bounds () ρ future, checker.run .alignment () ρ future,
   checker.run .rights () ρ future, checker.run .protocol () ρ future⟩

@[expose] def edit (c : Cache ρ) (τ : World) (covered : τ ∈ c.batch) : Cache τ :=
  ⟨c.batch, c.bounds.refresh τ covered, c.alignment.refresh τ covered,
   c.rights.refresh τ covered, c.protocol.refresh τ covered⟩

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
    (off : Nat) (changed : ρ .offset ≠ off) (covered : updateKey ρ .offset off ∈ c.batch) :
    let τ := updateKey ρ .offset off
    let next := edit c τ covered
    next.invalidated = [.bounds, .alignment] ∧ next.verdict = (cold τ).verdict ∧
      next.rights.result = c.rights.result ∧ next.protocol.result = c.protocol.result := by
  intro τ next
  refine ⟨?_, next.eq_cold, ?_, ?_⟩
  · simp only [next, Cache.invalidated, edit]
    simp only [Line.ran_refresh]
    simp only [checker, plan,
      ReadTree.evalWithLog, agrees, List.all_cons, List.all_nil]
    simp [τ, updateKey, changed]
  · rw [next.rights.exactRun, c.rights.exactRun]
    rfl
  · rw [next.protocol.exactRun, c.protocol.exactRun]
    rfl

namespace IPC

@[expose] def liveCheck : Bool :=
  let τ := layoutExample 24
  let reply := updateKey τ .reply 2
  let idleSlot := updateKey τ .status 0
  let canceledSlot := updateKey τ .status 2
  let old := cold (layoutExample 16) [τ, layoutExample 64, reply, idleSlot, canceledSlot]
  let new := edit old τ (.tail _ (.head _))
  let bad := edit new (layoutExample 64) (.tail _ (.tail _ (.head _)))
  let stale := edit new reply (.tail _ (.tail _ (.tail _ (.head _))))
  let idle := edit new idleSlot (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
  let canceled := edit new canceledSlot (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))

  FlatReadPlan.threeEdits && old.verdict && new.verdict && !bad.verdict && !stale.verdict &&
    !idle.verdict && !canceled.verdict &&
    decide (new.invalidated = [.bounds, .alignment]) &&
    decide (bad.invalidated = [.bounds, .alignment]) && decide (stale.invalidated = [.protocol])

theorem layout_mutations : liveCheck = true := by rfl

/-! ## The checked payload store -/

variable {ρ : World}

abbrev Block := Term stdAlgSig [] [] 0 0 (.word 64) .pub

/-- Slot zero uses the generation and status registers of `Spatial.leaseAt`.
The caller supplies the reply, capability fields and layout in registers
2–4 and 6–8. Register 5 is available as scratch. -/
@[expose] def Key.reg : Key → Nat
  | .generation => 0
  | .status => 1
  | .reply => 2
  | .bank => 3
  | .rights => 4
  | .base => 6
  | .offset => 7
  | .capacity => 8

@[expose] def stateWorld (st : MachineState) : World :=
  fun k => (st.regs k.reg).toNat

/-- Comparing the widened register values rules out aliases modulo 2^64. -/
@[expose] def WorldMatchesState (ρ : World) (st : MachineState) : Prop :=
  stateWorld st = ρ

@[expose] def inputs : List Key :=
  [.generation, .status, .reply, .bank, .rights, .base, .offset, .capacity]

@[expose] def matchesState (ρ : World) (st : MachineState) : Bool :=
  inputs.all fun k => decide (stateWorld st k = ρ k)

theorem matchesState_iff (ρ : World) (st : MachineState) :
    matchesState ρ st = true ↔ WorldMatchesState ρ st := by
  simp only [matchesState, List.all_eq_true, decide_eq_true_eq, WorldMatchesState]
  constructor
  · intro h
    funext k
    exact h k (by cases k <;> decide)
  · intro eq k _
    exact congrFun eq k

/-- The software permission corresponds to the live slot in the physical
heap model. Unknown status codes cannot complete the request. -/
theorem leaseAt_match {st : MachineState} (same : WorldMatchesState ρ st)
    (protocol : Meaning ρ .protocol) :
    Spatial.leaseAt st 0 false = slot (ρ .status) (ρ .generation) := by
  have status : ρ .status = 1 := by
    unfold Meaning at protocol
    match h : ρ .status with
    | 0 => rw [h] at protocol; cases protocol
    | 1 => rfl
    | _+2 => rw [h] at protocol; cases protocol
  have gen : (st.regs 0).toNat = ρ .generation := congrFun (show stateWorld st = ρ from same) Key.generation
  have live : st.regs 1 = 1 := BitVec.eq_of_toNat_eq
    ((congrFun (show stateWorld st = ρ from same) Key.status).trans status)
  simp only [Spatial.leaseAt, Nat.mul_zero, Nat.zero_add, gen, live, ↓reduceIte, status, slot]

abbrev StoreCtx : List (Ty stdAlgSig × SecrecyLabel) := [(.cap, .pub)]
abbrev StoreBlock := Term stdAlgSig StoreCtx [] 0 0 (.word 64) .pub

@[expose] def storeInputs (st : MachineState) : PhiEnv StoreCtx :=
  .cons ⟨0, stateWorld st .bank, (stateWorld st .rights).toUInt8, 0, 0⟩ .nil

/-- Specialize the address to the current register snapshot for certified
constant folding. The capability stays open until execution. The verifier
checks the snapshot and software slot before admitting this command. -/
@[expose] def staged (st : MachineState) (word : BitVec 64) :
    BoxCode stdAlgSig StoreCtx [] 0 0 (.word 64) .pub :=
  ⟨.specCapCheck 7 2 .nil (.phiVar (.here rfl) .nil)
    (.memStore 0 .b8 .nil .nil (.wordToAddr (addressExpr (stateWorld st) StoreCtx))
      (.litWord word .nil) (.ret (Nat.le_refl 0) (.litWord word .nil)))⟩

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
    f.Intact st (resultState out.1) out.2.1

@[expose] def storeWP (ρ : World) (word : BitVec 64) (st : MachineState)
    (f : ProtectedRange) (b : StoreBlock) : Prop :=
  LocalWP concreteUmemHeapModel (fun s => evalSem (storeInputs s) .nil s b)
    (fun o obs own => Post ρ word st f (o, obs, own)) st (storeOwn ρ)

theorem storeOwn_realized (st : MachineState) (aligned : Meaning ρ .alignment) :
    concreteUmemHeapModel.realizes st (storeOwn ρ) :=
  Spatial.realizes_singleton (.mutableWord 0 (address ρ) aligned)

/-- Alignment gives a concrete starting heap, so the target triple
determines the actual state and trace even without a caller frame. -/
theorem storeWP.execution {word : BitVec 64} {st : MachineState}
    {f : ProtectedRange} {b : StoreBlock} (h : storeWP ρ word st f b)
    (aligned : Meaning ρ .alignment) :
    evalSem (storeInputs st) .nil st b = (.ok word (stored ρ word st), writeObs ρ) := by
  obtain ⟨_, _, _, _, _, eq, _⟩ := h .hole _ (viewOp_hole_right _) (storeOwn_realized st aligned)
  exact congrArg (fun z : Result (BitVec 64) => (z.1, z.2.1)) eq

theorem staged_store (word : BitVec 64) (st : MachineState) (same : WorldMatchesState ρ st)
    (fuel : st.meter ≠ 0) (rights : Meaning ρ .rights) :
    evalSem (storeInputs st) .nil st (staged st word).unbox =
      (.ok word (stored ρ word st), writeObs ρ) := by
  have gate := rights.2
  have eq : stateWorld st = ρ := same
  simp only [staged, storeInputs, eq, evalSem, evalExpr, ↓reduceIte,
    beq_eq_false_iff_ne.mpr fuel, Bool.false_eq_true]
  split
  · rfl
  · next denied => exact absurd gate denied

/-- Even an already specialized address cannot bypass a revoked bank. -/
theorem bank_mismatch (word : BitVec 64) (snapshot st : MachineState)
    (wrong : stateWorld st .bank ≠ 7) :
    evalSem (storeInputs st) .nil st (staged snapshot word).unbox =
      (.trapped .capFault st, StepObs.empty) ∧
    evalSem (storeInputs st) .nil st (optimizeOpenBoxTerm (staged snapshot word)).unbox =
      (.trapped .capFault st, StepObs.empty) := by
  rw [optimizeOpenBoxTerm_evalSem_eq]
  simp only [staged, storeInputs, evalSem, evalExpr, and_self]
  apply ite_eq_right
  intro gate
  have bank : (stateWorld st .bank == 7) = true := (Bool.and_eq_true_iff.mp gate).1
  exact wrong (eq_of_beq bank)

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

/-- Transfer the IPC specification through the optimizer. The cached layout must
match the caller registers, including the lease and capability.
The witnesses name the actual target block and exact state after the write. -/
theorem compiled_wp (c : Cache ρ) (ok : c.verdict = true) (word : BitVec 64)
    (st : MachineState) (f : ProtectedRange) (same : WorldMatchesState ρ st)
    (fuel : st.meter ≠ 0) (apart : Apart ρ f) :
    ∃ b : StoreBlock, compileTerm (staged st word).unbox = some b ∧
      storeWP ρ word st f b := by
  obtain ⟨b, hb⟩ := compileTerm_total (staged st word).unbox trivial
  let initial : Result (BitVec 64) := (.ok 0 st, StepObs.empty, storeOwn ρ)
  have src : passWP (storeInputs st) .nil (staged st word).unbox (Post ρ word st f) initial := by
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
    simp only [staged_store word st same fuel (c.sound ok .rights)]
    exact ⟨_, _, split, model, intact, rfl, stored_intact word st f apart⟩
  have tgt := (compileTerm_contract (storeInputs st) .nil).move _ _ hb _ _ rfl _ src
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

@[expose] def demoStateAt (offset : Nat) : MachineState :=
  { pc := 0, mem := fun _ _ => 31, transcript := [], squeezeCursor := 0, meter := 8
    regs := fun i => match i with
      | 0 | 2 => 3
      | 1 => 1
      | 3 => 7
      | 4 => 2
      | 6 => 4096
      | 7 => BitVec.ofNat 64 offset
      | 8 => 64
      | _ => 19 }

@[expose] def demoState : MachineState := demoStateAt 24

theorem demoState_matches : WorldMatchesState (layoutExample 24) demoState :=
  (matchesState_iff _ _).mp rfl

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
    let c := edit (cold (layoutExample 16) [layoutExample 24]) τ (.tail _ (.head _))
    let slotFrame := Spatial.singleton (Spatial.slotPath 0) (.soonSlot 0 3)
    c.verdict = true ∧ Apart τ f ∧ f.first < f.limit ∧
    Spatial.focus (Spatial.slotPath 0) slotFrame = .exclLeaf (.soonSlot 0 3) ∧
    (∃ z, viewOp (storeOwn τ) slotFrame = some z ∧
      concreteUmemHeapModel.realizes demoState z) ∧
    ∃ b : StoreBlock, compileTerm (staged demoState 42).unbox = some b ∧
      storeWP τ 42 demoState f b := by
  intro f τ c slotFrame
  have a : Apart τ f := .inr (.inr (by decide +kernel))
  have ok : c.verdict = true := by unfold c τ; rfl
  refine ⟨ok, a, by decide +kernel, Spatial.focus_singleton _ _, ?_,
    compiled_wp c ok 42 demoState f demoState_matches (by decide) a⟩
  exact Spatial.singleton_pair (i := 1) (j := 0)
    (p := Spatial.radix 0 ++ Spatial.radix ((address τ).toNat / 8)) (q := Spatial.radix 0)
    (by decide) (.mutableWord 0 (address τ) (c.sound ok .alignment)) (.soon 0 3 rfl rfl)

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
