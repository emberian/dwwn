module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/
public import Aurora.Lithium.SymLogic

/-!
# Symbolic execution of the intrinsic term, sound against `evalSem`

`sexec` walks a `Syntax.Term` with a symbolic environment, a symbolic heap and
the pure facts of the current path. It either rejects or returns the pure
obligations it could not decide. There is no second evaluator: `sexec_sound`
concludes `LocalWP concreteUmemHeapModel` for `evalSem` itself, for every
valuation of the logical variables, every machine state and every frame.

Memory operations need the cell in the symbolic heap (ownership), found by
syntactic address after normalization. A loop needs an invariant with its own
logical variables, a word measure that decreases on every back edge, and a
per-iteration meter allowance. Termination is part of the conclusion: fuel and
meter are shown sufficient, so the run does not trap.

Parking a computation turns the free token of its slot into a parked one, and
resuming turns that into a lease. The evaluator does not advance generations,
so a lease is never free again within a program.
-/
@[expose] public section
namespace Aurora.Lithium.Sym
open Aurora.Core Aurora.Core.Syntax Aurora.Core.Spatial Aurora.Core.Umem

/-- Invariant of one `thetaLoop`. Its logical variables are the `nvars` indices
starting at the number of variables in scope where the loop is entered.
`acc` is the pattern of the loop state, `heap` the cells the body may touch.
Terms are written in normal form (constant offsets folded). -/
structure LoopSpec where
  nvars : Nat
  acc : Σ t : Ty stdAlgSig, SVal t
  heap : List SCell
  pure : List SProp
  measure : SWord
  memOps : Nat

def LoopSpec.accAt (L : LoopSpec) (a : Ty stdAlgSig) : Option (SVal a) := castVal L.acc a

/-- Symbolic state of one path. `spent` bounds the meter used so far and
`budget` is what the path may use in total. -/
structure Ctx where
  heap : List SCell
  path : List SProp
  nv : Nat
  spent : Nat
  budget : Nat
  loops : List LoopSpec
  slots : List SlotToken := []
  /-- Also check the arm a literal condition rules out. -/
  bothArms : Bool := false

/-- `M` is the meter the machine entered with. -/
structure Ctx.Sat (ctx : Ctx) (M : Nat) (ρ : Val) (s : MachineState) (w : UmemView) : Prop where
  owns : Owns (ownDen ρ ctx.heap ctx.slots) w
  path : PathHolds ρ ctx.path
  meter : M ≤ s.meter + ctx.spent
  budget : ctx.budget ≤ M

/-- Normal termination with a result, state and owned view satisfying `P`. -/
def Returns {A : Type} (P : A → MachineState → UmemView → Prop) :
    Outcome A → Obs → UmemView → Prop :=
  fun o _ w => ∃ v s', o = .ok v s' ∧ P v s' w

/-- What a continuation's success means: whenever it accepts a symbolic result
and state, every machine state those describe satisfies `P`. -/
def KSound {ty : Ty stdAlgSig} (n M : Nat) (ρ : Val) (k : SVal ty → Ctx → Option (List Obl))
    (P : ty.denote → MachineState → UmemView → Prop) : Prop :=
  ∀ (v : SVal ty) (ctx' : Ctx) (os : List Obl), k v ctx' = some os → AllHold os → n ≤ ctx'.nv →
    ∀ (ρ' : Val) (s' : MachineState) (w' : UmemView),
      Agree n ρ ρ' → ctx'.Sat M ρ' s' w' → P (v.den ρ') s' w'

theorem KSound.mono {ty : Ty stdAlgSig} {n m M : Nat} {ρ ρ' : Val}
    {k : SVal ty → Ctx → Option (List Obl)} {P : ty.denote → MachineState → UmemView → Prop}
    (ks : KSound n M ρ k P) (le : n ≤ m) (ag : Agree n ρ ρ') : KSound m M ρ' k P :=
  fun v c os hk hall hm ρ'' s w ag' sat =>
    ks v c os hk hall (Nat.le_trans le hm) ρ'' s w (ag.trans ag' le) sat

/-! ## Checking an assertion against a symbolic state -/

def assertSubst {t : Ty stdAlgSig} (base : Nat) (heap : List SCell) (pat v : SVal t)
    (H : List SCell) : Subst :=
  findSubst base H heap (matchVal base pat v [])

/-- Under the instantiation `θ` of the variables at or above `base`: consume
the pattern cells from `H`, equate the value pattern, and prove the pure part
and one extra goal. Returns the cells left over. -/
def assertCheck {t : Ty stdAlgSig} (θ : Subst) (base : Nat) (heap : List SCell)
    (pure : List SProp) (pat v : SVal t) (path : List SProp) (H : List SCell) (goal : SProp) :
    Option (List SCell × List Obl) :=
  if θ.above base then
    (matchCells θ path heap H).bind fun r =>
      (valObls θ path pat v).bind fun o₂ =>
        (dischargeAll path (pure.map fun q => q.subst θ)).bind fun o₃ =>
          (discharge ⟨path, goal⟩).bind fun o₄ => some (r.1, r.2 ++ o₂ ++ o₃ ++ o₄)
  else none

theorem assertCheck_sound {t : Ty stdAlgSig} {θ : Subst} {base : Nat} {heap : List SCell}
    {pure : List SProp} {pat v : SVal t} {path : List SProp} {H : List SCell} {goal : SProp}
    {left : List SCell} {os : List Obl} {ρ : Val}
    (h : assertCheck θ base heap pure pat v path H goal = some (left, os)) (all : AllHold os)
    (hp : PathHolds ρ path) :
    θ.above base = true ∧
      (heapDen ρ H).Perm (heapDen (override ρ θ) heap ++ heapDen ρ left) ∧
      pat.den (override ρ θ) = v.den ρ ∧ PathHolds (override ρ θ) pure ∧ goal.den ρ := by
  unfold assertCheck at h
  split at h
  · next hab =>
    obtain ⟨r, hr, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨o₂, h₂, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨o₃, h₃, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨o₄, h₄, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    have x := allHold_append.mp all
    have y := allHold_append.mp x.1
    have z := allHold_append.mp y.1
    refine ⟨hab, matchCells_sound hr z.1 hp, valObls_sound hp pat v h₂ z.2, ?_,
      discharge_sound h₄ x.2 ρ hp⟩
    intro q hq
    have ob := dischargeAll_sound h₃ y.2 (q.subst θ) (List.mem_map.mpr ⟨q, hq, rfl⟩)
    exact (SProp.subst_den ρ θ q).mp (ob ρ hp)
  · cases h

/-! ## Loops -/

/-- One generic execution of the body checks every iteration. The body starts
from the invariant with fresh variables and must re-establish it on the back
edge with a smaller measure, leaving the cells outside the invariant as found. -/
def loopExec {a b : Ty stdAlgSig} (L : LoopSpec) (more : List LoopSpec) (fuel : Nat)
    (acc i0 : SVal a) (φb δb : Bool) (ctx : Ctx)
    (runStep : Ctx → (SVal (.sum a b) → Ctx → Option (List Obl)) → Option (List Obl))
    (runCont : SVal b → Ctx → Option (List Obl)) : Option (List Obl) :=
  if φb && δb && ctx.path.all (fun p => p.bounded ctx.nv) &&
      L.measure.bounded (ctx.nv + L.nvars) && decide (fuel < 2 ^ 64) &&
      decide (ctx.spent + fuel * L.memOps ≤ ctx.budget) then
    (assertCheck (assertSubst ctx.nv L.heap acc i0 ctx.heap) ctx.nv L.heap L.pure acc i0
        ctx.path ctx.heap
        (.ult (L.measure.subst (assertSubst ctx.nv L.heap acc i0 ctx.heap))
          (.lit (BitVec.ofNat 64 fuel)))).bind fun r =>
      if r.1.all (fun c => c.bounded ctx.nv) then
        (runStep
          { heap := L.heap ++ r.1, path := L.pure ++ ctx.path, nv := ctx.nv + L.nvars,
            spent := ctx.spent, budget := ctx.spent + L.memOps, loops := more
            slots := ctx.slots, bothArms := ctx.bothArms }
          (fun v c' =>
            if c'.spent ≤ ctx.spent + L.memOps then
              match v with
              | .inl a' =>
                (assertCheck (assertSubst ctx.nv L.heap acc a' c'.heap) ctx.nv L.heap L.pure
                    acc a' c'.path c'.heap
                    (.ult (L.measure.subst (assertSubst ctx.nv L.heap acc a' c'.heap))
                      L.measure)).bind fun r' =>
                  if r'.1 = r.1 ∧ c'.slots = ctx.slots then some r'.2 else none
              | .inr b' =>
                runCont b' { c' with spent := ctx.spent + fuel * L.memOps, budget := ctx.budget }
            else none)).bind fun so => some (r.2 ++ so)
      else none
  else none

def LoopInv {a : Ty stdAlgSig} (L : LoopSpec) (base : Nat) (acc : SVal a) (frame : List SCell)
    (slots : List SlotToken) (ρ : Val) (M spent fuel i : Nat) (x : a.denote) (st : MachineState) (u : UmemView) : Prop :=
  ∃ ρ₁ : Val, Agree base ρ ρ₁ ∧ x = acc.den ρ₁ ∧ Owns (ownDen ρ₁ (L.heap ++ frame) slots) u ∧
    PathHolds ρ₁ L.pure ∧ M ≤ st.meter + spent + i * L.memOps ∧
    (L.measure.den ρ₁).toNat + i < fuel

theorem rebase_meter (stride base i : Nat) (s : MachineState) :
    (rebase stride base i s).meter = s.meter := by cases stride <;> rfl

theorem restore_meter (stride base : Nat) (s : MachineState) :
    (restore stride base s).meter = s.meter := by cases stride <;> rfl

private theorem ult_toNat {x y : BitVec 64} (h : BitVec.ult x y = true) : x.toNat < y.toNat :=
  of_decide_eq_true h

/-- Change the phase of one owned slot. -/
theorem Ctx.Sat.move {ctx : Ctx} {M : Nat} {ρ : Val} {s : MachineState} {w : UmemView}
    (sat : ctx.Sat M ρ s w) {t : SlotToken} (ht : t ∈ ctx.slots) (ph : SlotPhase) :
    focus (slotPath t.slot) w = .exclLeaf t.kind ∧
      Owns (ownDen ρ ctx.heap (⟨t.slot, t.gen, ph⟩ :: ctx.slots.erase t))
        (replaceLeaf (slotPath t.slot) (SlotToken.kind ⟨t.slot, t.gen, ph⟩) w) := by
  have first := sat.owns.perm
    ((((List.perm_cons_erase ht).map Atom.slot).append_left _).trans List.perm_middle)
  refine ⟨(first.owned (List.mem_cons_self ..)).2, ?_⟩
  exact (first.replace_head (b := .slot ⟨t.slot, t.gen, ph⟩) rfl rfl).perm List.perm_middle.symm

theorem heapDen_append (ρ : Val) (xs ys : List SCell) :
    heapDen ρ (xs ++ ys) = heapDen ρ xs ++ heapDen ρ ys := List.map_append ..

theorem loopExec_sound {a b c : Ty stdAlgSig} {L : LoopSpec} {more : List LoopSpec} {fuel : Nat}
    {acc i0 : SVal a} {φb δb : Bool} {ctx : Ctx}
    {runStep : Ctx → (SVal (.sum a b) → Ctx → Option (List Obl)) → Option (List Obl)}
    {runCont : SVal b → Ctx → Option (List Obl)} {os : List Obl}
    (h : loopExec L more fuel acc i0 φb δb ctx runStep runCont = some os) (all : AllHold os)
    {M : Nat} {ρ : Val} {s : MachineState} {w : UmemView} (sat : ctx.Sat M ρ s w)
    {stride : Nat}
    {stepRun : a.denote → MachineState → Outcome (Ty.sum a b).denote × Obs}
    {exitRun : b.denote → MachineState → Outcome c.denote × Obs}
    {P : c.denote → MachineState → UmemView → Prop}
    (hStep : φb = true → ∀ (cx : Ctx) (kk : SVal (.sum a b) → Ctx → Option (List Obl))
      (os' : List Obl), runStep cx kk = some os' → AllHold os' →
      ∀ (M' : Nat) (ρ' : Val) (s' : MachineState) (w' : UmemView)
        (Pk : (Ty.sum a b).denote → MachineState → UmemView → Prop),
        Agree ctx.nv ρ ρ' → cx.Sat M' ρ' s' w' → KSound cx.nv M' ρ' kk Pk →
        LocalWP concreteUmemHeapModel (stepRun (acc.den ρ')) (Returns Pk) s' w')
    (hCont : φb = true → δb = true → ∀ (b' : SVal b) (cx : Ctx) (os' : List Obl),
      runCont b' cx = some os' → AllHold os' →
      ∀ (ρ' : Val) (s' : MachineState) (w' : UmemView),
        Agree ctx.nv ρ ρ' → ctx.nv ≤ cx.nv → cx.Sat M ρ' s' w' →
        LocalWP concreteUmemHeapModel (exitRun (b'.den ρ')) (Returns P) s' w') :
    LoopVC stepRun exitRun stride fuel (i0.den ρ) s w (Returns P) := by
  unfold loopExec at h
  split at h
  case isFalse => cases h
  next checks =>
  simp only [Bool.and_eq_true, decide_eq_true_eq] at checks
  obtain ⟨⟨⟨⟨⟨hφ, hδ⟩, hpathb⟩, hmeasb⟩, hfuel⟩, hbudget⟩ := checks
  obtain ⟨r, hr, h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  case isFalse => cases h
  next hframe =>
  obtain ⟨so, hso, h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  have both := allHold_append.mp all
  generalize assertSubst ctx.nv L.heap acc i0 ctx.heap = θ at hr
  obtain ⟨θab, perm0, acc0, pure0, meas0⟩ := assertCheck_sound hr both.1 sat.path
  refine ⟨LoopInv L ctx.nv acc r.1 ctx.slots ρ M ctx.spent fuel,
    fun _ _ _ _ o obs u => Returns P o obs u, ?_, fun _ _ _ hh => hh, ?_, ?_⟩
  · -- the invariant holds on entry
    refine ⟨override ρ θ, override_agree ρ θab, acc0.symm, ?_, pure0, ?_, ?_⟩
    · have cells := sat.owns.perm (ownDen_perm perm0)
      rw [heapDen_congr (override_agree ρ θab) r.1 hframe] at cells
      rw [ownDen, heapDen_append]
      exact cells
    · have := sat.meter
      omega
    · have lt := ult_toNat meas0
      rw [SWord.subst_den] at lt
      have fw : (BitVec.ofNat 64 fuel).toNat = fuel := by
        rw [BitVec.toNat_ofNat]
        exact Nat.mod_eq_of_lt hfuel
      show (L.measure.den (override ρ θ)).toNat + 0 < fuel
      simp only [SWord.den] at lt
      omega
  · -- fuel cannot run out
    intro x st u hinv
    obtain ⟨ρ₁, _, _, _, _, _, hm⟩ := hinv
    omega
  · -- one iteration
    intro i hi x st u hinv
    obtain ⟨ρ₁, ag, hx, hcells, hpure, hmeter, hmeas⟩ := hinv
    have stepc : (i + 1) * L.memOps ≤ fuel * L.memOps := Nat.mul_le_mul_right _ hi
    rw [Nat.succ_mul] at stepc
    have hb := sat.budget
    show LocalWP concreteUmemHeapModel (stepRun x) _ (rebase stride s.phaseOffset i st) u
    rw [hx]
    refine LocalWP.mono (hStep hφ _ _ so hso both.2 (M - i * L.memOps) ρ₁ _ u
      (fun v t y => match v with
        | Sum.inl a' => LoopInv L ctx.nv acc r.1 ctx.slots ρ M ctx.spent fuel (i + 1) a' t y
        | Sum.inr b' => LocalWP concreteUmemHeapModel (exitRun b') (Returns P)
            (restore stride s.phaseOffset t) y)
      ag ⟨hcells, ?_, ?_, ?_⟩ ?_) ?_
    · intro q hq
      rcases List.mem_append.mp hq with hl | hr'
      · exact hpure q hl
      · exact PathHolds.congr ag hpathb sat.path q hr'
    · show M - i * L.memOps ≤ (rebase stride s.phaseOffset i st).meter + ctx.spent
      rw [rebase_meter]
      omega
    · show ctx.spent + L.memOps ≤ M - i * L.memOps
      omega
    · -- the body's continuation: back edge or exit
      intro v c' os' hk hall hnv ρ₁' s' w' ag' sat'
      have hnv' : ctx.nv + L.nvars ≤ c'.nv := hnv
      have ag₀ : Agree ctx.nv ρ ρ₁' := ag.trans ag' (Nat.le_add_right _ _)
      dsimp only at hk
      split at hk
      · next hsp =>
        have hm' := sat'.meter
        cases v with
        | inl a' =>
          obtain ⟨r', hr', hk⟩ := Option.bind_eq_some_iff.mp hk
          split at hk
          · next same =>
            obtain ⟨hleft, hslots⟩ := same
            cases hk
            generalize assertSubst ctx.nv L.heap acc a' c'.heap = θ' at hr'
            obtain ⟨θab', perm', acc', pure', meas'⟩ := assertCheck_sound hr' hall sat'.path
            show LoopInv L ctx.nv acc r.1 ctx.slots ρ M ctx.spent fuel (i + 1) (a'.den ρ₁') s' w'
            refine ⟨override ρ₁' θ', ag₀.trans (override_agree ρ₁' θab') (Nat.le_refl _),
              acc'.symm, ?_, pure', ?_, ?_⟩
            · have cells := sat'.owns.perm (ownDen_perm perm')
              rw [hleft, hslots, heapDen_congr (override_agree ρ₁' θab') r.1 hframe] at cells
              rw [ownDen, heapDen_append]
              exact cells
            · rw [Nat.succ_mul]
              omega
            · have lt := ult_toNat meas'
              rw [SWord.subst_den, ← SWord.den_congr ag' L.measure hmeasb] at lt
              omega
          · cases hk
        | inr b' =>
          show LocalWP concreteUmemHeapModel (exitRun (b'.den ρ₁')) (Returns P)
            (restore stride s.phaseOffset s') w'
          refine hCont hφ hδ b' _ os' hk hall ρ₁' _ w' ag₀ (Nat.le_trans (Nat.le_add_right _ _) hnv')
            ⟨sat'.owns, sat'.path, ?_, hb⟩
          show M ≤ (restore stride s.phaseOffset s').meter + (ctx.spent + fuel * L.memOps)
          rw [restore_meter]
          omega
      · cases hk
    · intro o obs y hret
      obtain ⟨v, t, rfl, hv⟩ := hret
      cases v with
      | inl a' => exact ⟨hv, fun _ _ _ hh => hh⟩
      | inr b' => exact LocalWP.mono hv (fun _ _ _ hh => hh)

/-! ## The executor -/

/-- Positive evidence of identical symbolic exits. A cut may contain an
arbitrary denotation. If no comparison is available, check both exits. -/
def SVal.same? : {ty : Ty stdAlgSig} → (x y : SVal ty) → Option (PLift (x = y))
  | _, .unit, .unit => some ⟨rfl⟩
  | _, .bool a, .bool b => if h : a = b then some ⟨by rw [h]⟩ else none
  | _, .word a, .word b => if h : a = b then some ⟨by rw [h]⟩ else none
  | _, .addr a, .addr b => if h : a = b then some ⟨by rw [h]⟩ else none
  | _, .cap a, .cap b => if h : a = b then some ⟨by rw [h]⟩ else none
  | _, .pair a b, .pair c d => do
    let ⟨h⟩ ← a.same? c
    let ⟨g⟩ ← b.same? d
    return ⟨by rw [h, g]⟩
  | _, .inl a, .inl b => do
    let ⟨h⟩ ← a.same? b
    return ⟨by rw [h]⟩
  | _, .inr a, .inr b => do
    let ⟨h⟩ ← a.same? b
    return ⟨by rw [h]⟩
  | _, _, _ => none

/-- Both returns must succeed, including the continuation of the unchosen arm. -/
def checkReturns {ty : Ty stdAlgSig} (c : Bool) (x y : Option (SVal ty))
    (k : SVal ty → Option (List Obl)) : Option (List Obl) :=
  (x.bind k).bind fun yes => (y.bind k).bind fun no => some (if c then yes else no)

/-- Direct returns leave the context unchanged. Compare their evaluated
values before invoking the continuation, which can include the entire suffix. -/
def checkReturnsFast {ty : Ty stdAlgSig} (c : Bool) (x y : Option (SVal ty))
    (k : SVal ty → Option (List Obl)) : Option (List Obl) :=
  x.bind fun a => y.bind fun b =>
    match a.same? b with
    | some _ => k a
    | none => (k a).bind fun yes => (k b).bind fun no => some (if c then yes else no)

@[csimp] theorem checkReturns_csimp : @checkReturns = @checkReturnsFast := by
  funext ty c x y k
  cases x with
  | none => rfl
  | some a =>
    cases y with
    | none =>
      change ((k a).bind fun _ => none) = none
      cases k a <;> rfl
    | some b =>
      simp only [checkReturns, checkReturnsFast, Option.bind_some]
      cases a.same? b with
      | none => rfl
      | some h =>
        cases h.down
        cases k a <;> cases c <;> rfl

def checkLiteralArms {Φ Δ p q ty sec} (c : Bool) (t u : Term stdAlgSig Φ Δ p q ty sec)
    (sφ : SPhi Φ) (sδ : SDelta Δ) (k : SVal ty → Option (List Obl))
    (yes no : Unit → Option (List Obl)) : Option (List Obl) :=
  match t, u with
  | .ret _ x, .ret _ y => checkReturns c (seval x sφ sδ) (seval y sφ sδ) k
  | _, _ => (yes ()).bind fun a => (no ()).bind fun b => some (if c then a else b)

/-- Symbolic execution in continuation-passing style. `k` receives the
symbolic result and state of every normal exit. A branch whose condition the
path already decides runs one arm only. A resumption with a recorded demand is
refused, and so are forms that touch the transcript or registers. -/
def sexec : {Φ : List (Ty stdAlgSig × SecrecyLabel)} → {Δ : List (BindEntry stdAlgSig)} →
    {p q : Nat} → {ty : Ty stdAlgSig} → {sec : SecrecyLabel} →
    Term stdAlgSig Φ Δ p q ty sec → SPhi Φ → SDelta Δ → Ctx →
    (SVal ty → Ctx → Option (List Obl)) → Option (List Obl)
  | _, _, _, _, _, _, .ret _ e, sφ, sδ, ctx, k =>
    (seval e sφ sδ).bind fun v => k v ctx
  | _, _, _, _, _, _, .letNeed _ _ sp rhs body, sφ, sδ, ctx, k =>
    (seval rhs sφ (sδ.split sp).1).bind fun v =>
      sexec body sφ (.cons v (sδ.split sp).2) ctx k
  | _, _, _, _, _, _, .letPhi sp rhs body, sφ, sδ, ctx, k =>
    if sφ.bounded ctx.nv && (sδ.split sp).2.bounded ctx.nv then
      sexec rhs sφ (sδ.split sp).1 ctx fun v ctx' =>
        sexec body (.cons v sφ) (sδ.split sp).2 ctx' k
    else none
  | _, _, _, _, _, _, .letPair _ _ _ _ sp scrut body, sφ, sδ, ctx, k =>
    (seval scrut sφ (sδ.split sp).1).bind fun v =>
      match v with
      | .pair x y => sexec body sφ (.cons x (.cons y (sδ.split sp).2)) ctx k
  | _, _, _, _, _, _, .memLoad space width _ _ sp addr body, sφ, sδ, ctx, k =>
    (seval addr sφ (sδ.split sp).1).bind fun a =>
      (findCell ctx.heap space a.asAddr).bind fun c =>
        if ctx.spent < ctx.budget ∧ (regionSec space).le .pub = true then
          sexec body sφ (.cons (.word (SWord.mkMask width c.val)) (sδ.split sp).2)
            { ctx with spent := ctx.spent + 1 } k
        else none
  | _, _, _, _, _, _, .memStore space width spAV spRest addr val body, sφ, sδ, ctx, k =>
    (seval addr sφ ((sδ.split spRest).1.split spAV).1).bind fun a =>
      (seval val sφ ((sδ.split spRest).1.split spAV).2).bind fun x =>
        (findCell ctx.heap space a.asAddr).bind fun c =>
          if ctx.spent < ctx.budget then
            sexec body sφ (sδ.split spRest).2
              { ctx with
                heap := ⟨space, a.asAddr, SWord.mkMask width x.asWord⟩ :: ctx.heap.erase c
                spent := ctx.spent + 1 } k
          else none
  | _, _, _, _, _, _, .specCapCheck bank rights sp cap onPass, sφ, sδ, ctx, k =>
    (seval cap sφ (sδ.split sp).1).bind fun c =>
      if c.asCap.bankId == bank && decide (u8And c.asCap.rightsBits rights = rights) then
        sexec onPass sφ (sδ.split sp).2 ctx k
      else none
  | _, _, _, _, _, _, .gammaMux sp cond thenBr elseBr, sφ, sδ, ctx, k =>
    (seval cond sφ (sδ.split sp).1).bind fun b =>
      match b.asBool with
      | .lit c =>
        if ctx.bothArms then
          checkLiteralArms c thenBr elseBr sφ (sδ.split sp).2 (fun v => k v ctx)
            (fun _ => sexec thenBr sφ (sδ.split sp).2 ctx k)
            (fun _ => sexec elseBr sφ (sδ.split sp).2 ctx k)
        else match c with
          | true => sexec thenBr sφ (sδ.split sp).2 ctx k
          | false => sexec elseBr sφ (sδ.split sp).2 ctx k
      | .ult x y =>
        if .ult x y ∈ ctx.path then sexec thenBr sφ (sδ.split sp).2 ctx k
        else if .not (.ult x y) ∈ ctx.path then sexec elseBr sφ (sδ.split sp).2 ctx k
        else
          (sexec thenBr sφ (sδ.split sp).2 { ctx with path := .ult x y :: ctx.path } k).bind
            fun o₁ =>
              (sexec elseBr sφ (sδ.split sp).2
                { ctx with path := .not (.ult x y) :: ctx.path } k).bind fun o₂ => some (o₁ ++ o₂)
  | _, _, _, _, _, _, .caseSum _ _ _ _ sp scrut left right, sφ, sδ, ctx, k =>
    (seval scrut sφ (sδ.split sp).1).bind fun v =>
      match v with
      | .inl x => sexec left sφ (.cons x (sδ.split sp).2) ctx k
      | .inr y => sexec right sφ (.cons y (sδ.split sp).2) ctx k
  | _, _, _, _, _, _, .thetaLoop (a := a) fuel sp init step cont, sφ, sδ, ctx, k =>
    match ctx.loops with
    | [] => none
    | L :: more =>
      (seval init sφ (sδ.split sp).1).bind fun i0 =>
        (L.accAt a).bind fun acc =>
          loopExec L more fuel acc i0 (sφ.bounded ctx.nv) ((sδ.split sp).2.bounded ctx.nv) ctx
            (fun cx kk => sexec step sφ (.cons acc .nil) cx kk)
            (fun b' cx => sexec cont sφ (.cons b' (sδ.split sp).2) cx k)
  | _, _, _, _, _, _, .parkCut slot gen tag _ expected words _ e, sφ, sδ, ctx, k =>
    (seval e sφ sδ).bind fun v =>
      if ⟨slot, gen, .free⟩ ∈ ctx.slots then
        k (.cut slot gen tag v expected words)
          { ctx with slots := ⟨slot, gen, .parked⟩ :: ctx.slots.erase ⟨slot, gen, .free⟩ }
      else none
  | _, _, _, _, _, _, .fillCut _ _ _ _ sp₁ sp₂ half plug body, sφ, sδ, ctx, k =>
    (seval half sφ (sδ.split sp₁).1).bind fun h =>
      (seval plug sφ ((sδ.split sp₁).2.split sp₂).1).bind fun v =>
        match h with
        | .cut slot gen _ payload expected words =>
          if (expected.isNone ∧ words.isNone) ∧ ⟨slot, gen, .parked⟩ ∈ ctx.slots then
            sexec body sφ (.cons payload (.cons v ((sδ.split sp₁).2.split sp₂).2))
              { ctx with slots := ⟨slot, gen, .leased⟩ :: ctx.slots.erase ⟨slot, gen, .parked⟩ } k
          else none
  | _, _, _, _, _, _, .shiftCommit .., _, _, _, _ => none
  | _, _, _, _, _, _, .squeezeChallenge .., _, _, _, _ => none
  | _, _, _, _, _, _, .readReg .., _, _, _, _ => none
  | _, _, _, _, _, _, .readPc .., _, _, _, _ => none
  | _, _, _, _, _, _, .parCommit .., _, _, _, _ => none
  | _, _, _, _, _, _, .bridgeCut .., _, _, _, _ => none

/-- Constructor tag test for consecutive persistent bindings. -/
def isLetPhi : {Φ : List (Ty stdAlgSig × SecrecyLabel)} → {Δ : List (BindEntry stdAlgSig)} →
    {p q : Nat} → {ty : Ty stdAlgSig} → {sec : SecrecyLabel} →
    Term stdAlgSig Φ Δ p q ty sec → Bool
  | _, _, _, _, _, _, .letPhi .. => true
  | _, _, _, _, _, _, _ => false

/-- Zero-allocation three-deep lookahead so `sexecFast` only enters its
incremental-bound loop on `letPhi` prefixes of length at least four. -/
def hasLetPhiChain3 : {Φ : List (Ty stdAlgSig × SecrecyLabel)} → {Δ : List (BindEntry stdAlgSig)} →
    {p q : Nat} → {ty : Ty stdAlgSig} → {sec : SecrecyLabel} →
    Term stdAlgSig Φ Δ p q ty sec → Bool
  | _, _, _, _, _, _, .letPhi _ _ (.letPhi _ _ (.letPhi _ _ _)) => true
  | _, _, _, _, _, _, _ => false

theorem isLetPhi_of_hasLetPhiChain3 {Φ : List (Ty stdAlgSig × SecrecyLabel)}
    {Δ : List (BindEntry stdAlgSig)} {p q : Nat} {ty : Ty stdAlgSig} {sec : SecrecyLabel}
    (t : Term stdAlgSig Φ Δ p q ty sec) (h : hasLetPhiChain3 t = true) :
    isLetPhi t = true := by
  cases t with
  | letPhi _ _ _ => rfl
  | _ => cases h

mutual
/-- Fast symbolic executor matching `sexec` unconditionally.
Short (`< 4`) persistent-binding prefixes and non-`letPhi` forms execute directly
without entering the incremental-bound loop; chains of four or more consecutive
`letPhi` bindings track `sφ.bounded ctx.nv` as an unboxed `Bool` and only inspect
the newly bound value when `ctx.nv` is unchanged. Every subterm recurses through
`sexecFast`, so nested chains inside right-hand sides and branches also use it. -/
def sexecFast : {Φ : List (Ty stdAlgSig × SecrecyLabel)} → {Δ : List (BindEntry stdAlgSig)} →
    {p q : Nat} → {ty : Ty stdAlgSig} → {sec : SecrecyLabel} →
    Term stdAlgSig Φ Δ p q ty sec → SPhi Φ → SDelta Δ → Ctx →
    (SVal ty → Ctx → Option (List Obl)) → Option (List Obl)
  | _, _, _, _, _, _, .ret _ e, sφ, sδ, ctx, k =>
    (seval e sφ sδ).bind fun v => k v ctx
  | _, _, _, _, _, _, .letNeed _ _ sp rhs body, sφ, sδ, ctx, k =>
    (seval rhs sφ (sδ.split sp).1).bind fun v =>
      sexecFast body sφ (.cons v (sδ.split sp).2) ctx k
  | _, _, _, _, _, _, .letPhi sp rhs body, sφ, sδ, ctx, k =>
    if h : sφ.bounded ctx.nv && (sδ.split sp).2.bounded ctx.nv then
      if hc : hasLetPhiChain3 body = true then
        have ok : sφ.bounded ctx.nv = true := ((Bool.and_eq_true _ _).mp h).1
        have hLet : isLetPhi body = true := isLetPhi_of_hasLetPhiChain3 body hc
        sexecFast rhs sφ (sδ.split sp).1 ctx fun v cx =>
          if same : cx.nv = ctx.nv then
            sexecFastGo body hLet (.cons v sφ) (sδ.split sp).2 cx k (v.bounded ctx.nv)
              (by simp only [SPhi.bounded, same, ok, Bool.and_true])
          else
            sexecFastGo body hLet (.cons v sφ) (sδ.split sp).2 cx k
              ((SPhi.cons v sφ).bounded cx.nv) rfl
      else
        sexecFast rhs sφ (sδ.split sp).1 ctx fun v cx =>
          sexecFast body (.cons v sφ) (sδ.split sp).2 cx k
    else none
  | _, _, _, _, _, _, .letPair _ _ _ _ sp scrut body, sφ, sδ, ctx, k =>
    (seval scrut sφ (sδ.split sp).1).bind fun v =>
      match v with
      | .pair x y => sexecFast body sφ (.cons x (.cons y (sδ.split sp).2)) ctx k
  | _, _, _, _, _, _, .memLoad space width _ _ sp addr body, sφ, sδ, ctx, k =>
    (seval addr sφ (sδ.split sp).1).bind fun a =>
      (findCell ctx.heap space a.asAddr).bind fun c =>
        if ctx.spent < ctx.budget ∧ (regionSec space).le .pub = true then
          sexecFast body sφ (.cons (.word (SWord.mkMask width c.val)) (sδ.split sp).2)
            { ctx with spent := ctx.spent + 1 } k
        else none
  | _, _, _, _, _, _, .memStore space width spAV spRest addr val body, sφ, sδ, ctx, k =>
    (seval addr sφ ((sδ.split spRest).1.split spAV).1).bind fun a =>
      (seval val sφ ((sδ.split spRest).1.split spAV).2).bind fun x =>
        (findCell ctx.heap space a.asAddr).bind fun c =>
          if ctx.spent < ctx.budget then
            sexecFast body sφ (sδ.split spRest).2
              { ctx with
                heap := ⟨space, a.asAddr, SWord.mkMask width x.asWord⟩ :: ctx.heap.erase c
                spent := ctx.spent + 1 } k
          else none
  | _, _, _, _, _, _, .specCapCheck bank rights sp cap onPass, sφ, sδ, ctx, k =>
    (seval cap sφ (sδ.split sp).1).bind fun c =>
      if c.asCap.bankId == bank && decide (u8And c.asCap.rightsBits rights = rights) then
        sexecFast onPass sφ (sδ.split sp).2 ctx k
      else none
  | _, _, _, _, _, _, .gammaMux sp cond thenBr elseBr, sφ, sδ, ctx, k =>
    (seval cond sφ (sδ.split sp).1).bind fun b =>
      match b.asBool with
      | .lit c =>
        if ctx.bothArms then
          checkLiteralArms c thenBr elseBr sφ (sδ.split sp).2 (fun v => k v ctx)
            (fun _ => sexecFast thenBr sφ (sδ.split sp).2 ctx k)
            (fun _ => sexecFast elseBr sφ (sδ.split sp).2 ctx k)
        else match c with
          | true => sexecFast thenBr sφ (sδ.split sp).2 ctx k
          | false => sexecFast elseBr sφ (sδ.split sp).2 ctx k
      | .ult x y =>
        if .ult x y ∈ ctx.path then sexecFast thenBr sφ (sδ.split sp).2 ctx k
        else if .not (.ult x y) ∈ ctx.path then sexecFast elseBr sφ (sδ.split sp).2 ctx k
        else
          (sexecFast thenBr sφ (sδ.split sp).2 { ctx with path := .ult x y :: ctx.path } k).bind
            fun o₁ =>
              (sexecFast elseBr sφ (sδ.split sp).2
                { ctx with path := .not (.ult x y) :: ctx.path } k).bind fun o₂ => some (o₁ ++ o₂)
  | _, _, _, _, _, _, .caseSum _ _ _ _ sp scrut left right, sφ, sδ, ctx, k =>
    (seval scrut sφ (sδ.split sp).1).bind fun v =>
      match v with
      | .inl x => sexecFast left sφ (.cons x (sδ.split sp).2) ctx k
      | .inr y => sexecFast right sφ (.cons y (sδ.split sp).2) ctx k
  | _, _, _, _, _, _, .thetaLoop (a := a) fuel sp init step cont, sφ, sδ, ctx, k =>
    match ctx.loops with
    | [] => none
    | L :: more =>
      (seval init sφ (sδ.split sp).1).bind fun i0 =>
        (L.accAt a).bind fun acc =>
          loopExec L more fuel acc i0 (sφ.bounded ctx.nv) ((sδ.split sp).2.bounded ctx.nv) ctx
            (fun cx kk => sexecFast step sφ (.cons acc .nil) cx kk)
            (fun b' cx => sexecFast cont sφ (.cons b' (sδ.split sp).2) cx k)
  | _, _, _, _, _, _, .parkCut slot gen tag _ expected words _ e, sφ, sδ, ctx, k =>
    (seval e sφ sδ).bind fun v =>
      if ⟨slot, gen, .free⟩ ∈ ctx.slots then
        k (.cut slot gen tag v expected words)
          { ctx with slots := ⟨slot, gen, .parked⟩ :: ctx.slots.erase ⟨slot, gen, .free⟩ }
      else none
  | _, _, _, _, _, _, .fillCut _ _ _ _ sp₁ sp₂ half plug body, sφ, sδ, ctx, k =>
    (seval half sφ (sδ.split sp₁).1).bind fun h =>
      (seval plug sφ ((sδ.split sp₁).2.split sp₂).1).bind fun v =>
        match h with
        | .cut slot gen _ payload expected words =>
          if (expected.isNone ∧ words.isNone) ∧ ⟨slot, gen, .parked⟩ ∈ ctx.slots then
            sexecFast body sφ (.cons payload (.cons v ((sδ.split sp₁).2.split sp₂).2))
              { ctx with slots := ⟨slot, gen, .leased⟩ :: ctx.slots.erase ⟨slot, gen, .parked⟩ } k
          else none
  | _, _, _, _, _, _, .shiftCommit .., _, _, _, _ => none
  | _, _, _, _, _, _, .squeezeChallenge .., _, _, _, _ => none
  | _, _, _, _, _, _, .readReg .., _, _, _, _ => none
  | _, _, _, _, _, _, .readPc .., _, _, _, _ => none
  | _, _, _, _, _, _, .parCommit .., _, _, _, _ => none
  | _, _, _, _, _, _, .bridgeCut .., _, _, _, _ => none
termination_by structural _ _ _ _ _ _ t _ _ _ _ => t

/-- Inner loop for consecutive `.letPhi` prefixes with precomputed `sφ.bounded ctx.nv`.
Only invoked when `isLetPhi t = true`; inspecting `isLetPhi body` avoids computing
`v.bounded` at the tail of the chain when the next term is not a `.letPhi`. -/
def sexecFastGo : {Φ : List (Ty stdAlgSig × SecrecyLabel)} → {Δ : List (BindEntry stdAlgSig)} →
    {p q : Nat} → {ty : Ty stdAlgSig} → {sec : SecrecyLabel} →
    (t : Term stdAlgSig Φ Δ p q ty sec) → isLetPhi t = true →
    (sφ : SPhi Φ) → SDelta Δ → (ctx : Ctx) →
    (SVal ty → Ctx → Option (List Obl)) →
    (sφBounded : Bool) → sφBounded = sφ.bounded ctx.nv → Option (List Obl)
  | _, _, _, _, _, _, .letPhi sp rhs body, _, sφ, sδ, ctx, k, sφBounded, hPhi =>
    if h : sφBounded && (sδ.split sp).2.bounded ctx.nv then
      have ok : sφ.bounded ctx.nv = true := hPhi.symm.trans ((Bool.and_eq_true _ _).mp h).1
      if hb : isLetPhi body = true then
        sexecFast rhs sφ (sδ.split sp).1 ctx fun v cx =>
          if same : cx.nv = ctx.nv then
            sexecFastGo body hb (.cons v sφ) (sδ.split sp).2 cx k (v.bounded ctx.nv)
              (by simp only [SPhi.bounded, same, ok, Bool.and_true])
          else
            sexecFastGo body hb (.cons v sφ) (sδ.split sp).2 cx k
              ((SPhi.cons v sφ).bounded cx.nv) rfl
      else
        sexecFast rhs sφ (sδ.split sp).1 ctx fun v cx =>
          sexecFast body (.cons v sφ) (sδ.split sp).2 cx k
    else none
  | _, _, _, _, _, _, .ret .., h, _, _, _, _, _, _ => nomatch h
  | _, _, _, _, _, _, .letNeed .., h, _, _, _, _, _, _ => nomatch h
  | _, _, _, _, _, _, .letPair .., h, _, _, _, _, _, _ => nomatch h
  | _, _, _, _, _, _, .memLoad .., h, _, _, _, _, _, _ => nomatch h
  | _, _, _, _, _, _, .memStore .., h, _, _, _, _, _, _ => nomatch h
  | _, _, _, _, _, _, .specCapCheck .., h, _, _, _, _, _, _ => nomatch h
  | _, _, _, _, _, _, .gammaMux .., h, _, _, _, _, _, _ => nomatch h
  | _, _, _, _, _, _, .caseSum .., h, _, _, _, _, _, _ => nomatch h
  | _, _, _, _, _, _, .thetaLoop .., h, _, _, _, _, _, _ => nomatch h
  | _, _, _, _, _, _, .parkCut .., h, _, _, _, _, _, _ => nomatch h
  | _, _, _, _, _, _, .fillCut .., h, _, _, _, _, _, _ => nomatch h
  | _, _, _, _, _, _, .shiftCommit .., h, _, _, _, _, _, _ => nomatch h
  | _, _, _, _, _, _, .squeezeChallenge .., h, _, _, _, _, _, _ => nomatch h
  | _, _, _, _, _, _, .readReg .., h, _, _, _, _, _, _ => nomatch h
  | _, _, _, _, _, _, .readPc .., h, _, _, _, _, _, _ => nomatch h
  | _, _, _, _, _, _, .parCommit .., h, _, _, _, _, _, _ => nomatch h
  | _, _, _, _, _, _, .bridgeCut .., h, _, _, _, _, _, _ => nomatch h
termination_by structural _ _ _ _ _ _ t _ _ _ _ _ _ _ => t
end

private theorem sexec_eq_sexecFast_both :
    {Φ : List (Ty stdAlgSig × SecrecyLabel)} → {Δ : List (BindEntry stdAlgSig)} →
    {p q : Nat} → {ty : Ty stdAlgSig} → {sec : SecrecyLabel} →
    (t : Term stdAlgSig Φ Δ p q ty sec) →
    (∀ sφ sδ ctx k, sexec t sφ sδ ctx k = sexecFast t sφ sδ ctx k) ∧
    (∀ (hLet : isLetPhi t = true) sφ sδ ctx k b (hPhi : b = sφ.bounded ctx.nv),
      sexec t sφ sδ ctx k = sexecFastGo t hLet sφ sδ ctx k b hPhi) := by
  intro Φ Δ p q ty sec t
  induction t with
  | ret _ e =>
    exact ⟨fun _ _ _ _ => rfl, fun h => nomatch h⟩
  | letNeed _ _ sp rhs body ih =>
    refine ⟨fun sφ sδ ctx k => ?_, fun h => nomatch h⟩
    simp only [sexec, sexecFast]
    congr 1
    funext v
    exact ih.1 ..
  | letPhi sp rhs body ihr ihb =>
    constructor
    · intro sφ sδ ctx k
      simp only [sexec, sexecFast]
      by_cases h : (sφ.bounded ctx.nv && (sδ.split sp).2.bounded ctx.nv) = true
      · rw [ite_eq_left h, dite_eq_left h]
        split
        · rw [ihr.1]
          apply congrArg (sexecFast rhs sφ (sδ.split sp).1 ctx)
          funext v cx
          split <;> exact ihb.2 ..
        · rw [ihr.1]
          apply congrArg (sexecFast rhs sφ (sδ.split sp).1 ctx)
          funext v cx
          exact ihb.1 ..
      · rw [ite_eq_right h, dite_eq_right h]
    · intro hLet sφ sδ ctx k b hPhi
      simp only [sexec, sexecFastGo, ← hPhi]
      by_cases h : (b && (sδ.split sp).2.bounded ctx.nv) = true
      · rw [ite_eq_left h, dite_eq_left h]
        split
        · rw [ihr.1]
          apply congrArg (sexecFast rhs sφ (sδ.split sp).1 ctx)
          funext v cx
          split <;> exact ihb.2 ..
        · rw [ihr.1]
          apply congrArg (sexecFast rhs sφ (sδ.split sp).1 ctx)
          funext v cx
          exact ihb.1 ..
      · rw [ite_eq_right h, dite_eq_right h]
  | letPair _ _ _ _ sp scrut body ih =>
    refine ⟨fun sφ sδ ctx k => ?_, fun h => nomatch h⟩
    simp only [sexec, sexecFast]
    congr 1
    funext v
    cases v
    exact ih.1 ..
  | memLoad space width _ _ sp addr body ih =>
    refine ⟨fun sφ sδ ctx k => ?_, fun h => nomatch h⟩
    simp only [sexec, sexecFast]
    congr 1
    funext a
    congr 1
    funext c
    split
    · exact ih.1 ..
    · rfl
  | memStore space width spAV spRest addr val body ih =>
    refine ⟨fun sφ sδ ctx k => ?_, fun h => nomatch h⟩
    simp only [sexec, sexecFast]
    congr 1
    funext a
    congr 1
    funext x
    congr 1
    funext c
    split
    · exact ih.1 ..
    · rfl
  | specCapCheck bank rights sp cap onPass ih =>
    refine ⟨fun sφ sδ ctx k => ?_, fun h => nomatch h⟩
    simp only [sexec, sexecFast]
    congr 1
    funext c
    split
    · exact ih.1 ..
    · rfl
  | gammaMux sp cond thenBr elseBr iht ihe =>
    refine ⟨fun sφ sδ ctx k => ?_, fun h => nomatch h⟩
    simp only [sexec, sexecFast]
    congr 1
    funext b
    cases b.asBool with
    | lit c =>
      dsimp only
      split
      · have ht : (fun (_ : Unit) => sexec thenBr sφ (sδ.split sp).2 ctx k) =
            (fun (_ : Unit) => sexecFast thenBr sφ (sδ.split sp).2 ctx k) := funext fun _ => iht.1 ..
        have he : (fun (_ : Unit) => sexec elseBr sφ (sδ.split sp).2 ctx k) =
            (fun (_ : Unit) => sexecFast elseBr sφ (sδ.split sp).2 ctx k) := funext fun _ => ihe.1 ..
        rw [ht, he]
      · cases c
        · exact ihe.1 ..
        · exact iht.1 ..
    | ult x y =>
      dsimp only
      split
      · exact iht.1 ..
      · split
        · exact ihe.1 ..
        · rw [iht.1, ihe.1]
  | caseSum _ _ _ _ sp scrut left right ihl ihr =>
    refine ⟨fun sφ sδ ctx k => ?_, fun h => nomatch h⟩
    simp only [sexec, sexecFast]
    congr 1
    funext v
    cases v
    · exact ihl.1 ..
    · exact ihr.1 ..
  | thetaLoop fuel sp init step cont ihs ihc =>
    refine ⟨fun sφ sδ ctx k => ?_, fun h => nomatch h⟩
    simp only [sexec, sexecFast]
    cases ctx.loops with
    | nil => rfl
    | cons L more =>
      dsimp only
      congr 1
      funext i0
      congr 1
      funext acc
      have hs : (fun cx kk => sexec step sφ (.cons acc .nil) cx kk) =
          (fun cx kk => sexecFast step sφ (.cons acc .nil) cx kk) :=
        funext fun _ => funext fun _ => ihs.1 ..
      have hc : (fun b' cx => sexec cont sφ (.cons b' (sδ.split sp).2) cx k) =
          (fun b' cx => sexecFast cont sφ (.cons b' (sδ.split sp).2) cx k) :=
        funext fun _ => funext fun _ => ihc.1 ..
      rw [hs, hc]
  | fillCut _ _ _ _ sp₁ sp₂ half plug body ih =>
    refine ⟨fun sφ sδ ctx k => ?_, fun h => nomatch h⟩
    simp only [sexec, sexecFast]
    congr 1
    funext h
    congr 1
    funext v
    cases h
    change (if _ then sexec body _ _ _ _ else none) = (if _ then sexecFast body _ _ _ _ else none)
    rw [ih.1]
  | _ =>
    exact ⟨fun _ _ _ _ => rfl, fun h => nomatch h⟩

@[csimp] theorem sexec_csimp : @sexec = @sexecFast := by
  funext Φ Δ p q ty sec t sφ sδ ctx k
  exact (sexec_eq_sexecFast_both t).1 sφ sδ ctx k

/-- The literal policy is still exactly two full symbolic checks, including
the original continuation and all rejection paths. -/
theorem checkLiteralArms_sexec {Φ Δ p q ty sec} (c : Bool) (t u : Term stdAlgSig Φ Δ p q ty sec)
    (sφ : SPhi Φ) (sδ : SDelta Δ) (ctx : Ctx) (k : SVal ty → Ctx → Option (List Obl)) :
    checkLiteralArms c t u sφ sδ (fun v => k v ctx)
      (fun _ => sexec t sφ sδ ctx k) (fun _ => sexec u sφ sδ ctx k) =
    ((sexec t sφ sδ ctx k).bind fun a =>
      (sexec u sφ sδ ctx k).bind fun b => some (if c then a else b)) := by
  unfold checkLiteralArms
  split
  · simp only [checkReturns, sexec]
  · rfl

theorem checkReturns_witness :
    let x : SVal (.word 64) := .word (.lit 2)
    let y : SVal (.word 64) := .word (.lit 3)
    let k := fun v : SVal (.word 64) => if v.asWord = .lit 2 then some [Obl.mk [] .tt] else none
    (x.same? x).isSome = true ∧
    checkReturnsFast false (some x) (some x) k = some [Obl.mk [] .tt] ∧
    checkReturnsFast true (some x) (some y) k = none ∧
    checkReturnsFast true (some x) none k = none := by decide

/-- Soundness of symbolic execution against the evaluator. -/
theorem sexec_sound : {Φ : List (Ty stdAlgSig × SecrecyLabel)} →
    {Δ : List (BindEntry stdAlgSig)} → {p q : Nat} → {ty : Ty stdAlgSig} →
    {sec : SecrecyLabel} → (t : Term stdAlgSig Φ Δ p q ty sec) →
    (sφ : SPhi Φ) → (sδ : SDelta Δ) → (ctx : Ctx) →
    (k : SVal ty → Ctx → Option (List Obl)) → (os : List Obl) →
    sexec t sφ sδ ctx k = some os → AllHold os →
    ∀ (M : Nat) (ρ : Val) (s : MachineState) (w : UmemView)
      (P : ty.denote → MachineState → UmemView → Prop),
      ctx.Sat M ρ s w → KSound ctx.nv M ρ k P →
      LocalWP concreteUmemHeapModel
        (fun st => evalSem (sφ.den ρ) (sδ.den ρ) st t) (Returns P) s w := by
  intro Φ Δ p q ty sec t
  induction t with
  | ret hp e =>
    intro sφ sδ ctx k os h all M ρ s w P sat ks
    simp only [sexec] at h
    obtain ⟨v, hv, hk⟩ := Option.bind_eq_some_iff.mp h
    apply localWP_ret
    rw [seval_sound ρ e sφ sδ v hv]
    exact ⟨_, _, rfl, ks v ctx os hk all (Nat.le_refl _) ρ s w (Agree.refl _ _) sat⟩
  | letNeed g hg sp rhs body ih =>
    intro sφ sδ ctx k os h all M ρ s w P sat ks
    simp only [sexec] at h
    obtain ⟨v, hv, hb⟩ := Option.bind_eq_some_iff.mp h
    apply localWP_letNeed
    simp only [SDelta.split_den, seval_sound ρ rhs sφ (sδ.split sp).1 v hv]
    exact ih sφ (.cons v (sδ.split sp).2) ctx k os hb all M ρ s w P sat ks
  | letPhi sp rhs body ihr ihb =>
    intro sφ sδ ctx k os h all M ρ s w P sat ks
    simp only [sexec] at h
    split at h
    · next hbd =>
      simp only [Bool.and_eq_true] at hbd
      apply localWP_letPhi
      simp only [SDelta.split_den]
      refine LocalWP.mono (ihr sφ (sδ.split sp).1 ctx _ os h all M ρ s w
        (fun v t u => LocalWP concreteUmemHeapModel
          (fun st => evalSem (PhiEnv.cons v (sφ.den ρ)) ((sδ.split sp).2.den ρ) st body)
          (Returns P) t u) sat ?_) ?_
      · intro v ctx' os' hk hall hnv ρ' s' w' ag sat'
        have e₁ := SPhi.den_congr ag sφ hbd.1
        have e₂ := SDelta.den_congr ag (sδ.split sp).2 hbd.2
        show LocalWP concreteUmemHeapModel
          (fun st => evalSem (PhiEnv.cons (v.den ρ') (sφ.den ρ)) ((sδ.split sp).2.den ρ) st body)
          (Returns P) s' w'
        rw [e₁, e₂]
        exact ihb (.cons v sφ) (sδ.split sp).2 ctx' k os' hk hall M ρ' s' w' P sat'
          (ks.mono hnv ag)
      · intro o obs u hret
        obtain ⟨v, t, rfl, hv⟩ := hret
        exact LocalWP.mono hv (fun _ _ _ hh => hh)
    · cases h
  | letPair g₁ g₂ hg₁ hg₂ sp scrut body ih =>
    intro sφ sδ ctx k os h all M ρ s w P sat ks
    simp only [sexec] at h
    obtain ⟨v, hv, hb⟩ := Option.bind_eq_some_iff.mp h
    have ev := seval_sound ρ scrut sφ (sδ.split sp).1 v hv
    cases v with
    | pair x y =>
      apply localWP_letPair
      simp only [SDelta.split_den, ev, SVal.den]
      exact ih sφ (.cons x (.cons y (sδ.split sp).2)) ctx k os hb all M ρ s w P sat ks
  | memLoad space width g hg sp addr body ih =>
    intro sφ sδ ctx k os h all M ρ s w P sat ks
    simp only [sexec] at h
    obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c, hc, h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · next guards =>
      obtain ⟨hbud, _⟩ := guards
      obtain ⟨hin, hsp, had⟩ := findCell_some hc
      have ea := seval_sound ρ addr sφ (sδ.split sp).1 a ha
      rw [SVal.den_addr] at ea
      obtain ⟨al, fo⟩ : alignedWord (c.addr.den ρ) = true ∧
          focus (wordPath c.space (c.addr.den ρ)) w =
            .exclLeaf (.anchoredCell (bytesLE (c.val.den ρ))) :=
        sat.owns.owned (a := .word (c.den ρ))
          (List.mem_append_left _ (List.mem_map_of_mem (List.mem_map_of_mem hin)))
      have hm : s.meter ≠ 0 := by
        have := sat.meter
        have := sat.budget
        omega
      apply localWP_memLoad_cell (v := c.val.den ρ) (meter := hm)
      · simp only [SDelta.split_den]
        rw [ea, ← had]
        exact al
      · simp only [SDelta.split_den]
        rw [ea, ← had, ← hsp]
        exact fo
      · simp only [SDelta.split_den]
        rw [← SWord.mkMask_den ρ width c.val]
        refine ih sφ (.cons (.word (SWord.mkMask width c.val)) (sδ.split sp).2)
          { ctx with spent := ctx.spent + 1 } k os h all M ρ _ w P
          ⟨sat.owns, sat.path, ?_, sat.budget⟩ ks
        have := sat.meter
        show M ≤ (s.meter - 1) + (ctx.spent + 1)
        omega
    · cases h
  | memStore space width spAV spRest addr val body ih =>
    intro sφ sδ ctx k os h all M ρ s w P sat ks
    simp only [sexec] at h
    obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c, hc, h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · next hbud =>
      obtain ⟨hin, hsp, had⟩ := findCell_some hc
      have ea := seval_sound ρ addr sφ _ a ha
      rw [SVal.den_addr] at ea
      have ex := seval_sound ρ val sφ _ x hx
      rw [SVal.den_word] at ex
      have permC : (heapDen ρ ctx.heap).Perm (c.den ρ :: heapDen ρ (ctx.heap.erase c)) :=
        (List.perm_cons_erase hin).map _
      have cs := sat.owns.perm (ownDen_perm permC)
      obtain ⟨al, fo⟩ : alignedWord (c.addr.den ρ) = true ∧
          focus (wordPath c.space (c.addr.den ρ)) w =
            .exclLeaf (.anchoredCell (bytesLE (c.val.den ρ))) :=
        cs.owned (a := .word (c.den ρ)) (List.mem_cons_self ..)
      have hm : s.meter ≠ 0 := by
        have := sat.meter
        have := sat.budget
        omega
      apply localWP_memStore_cell (old := bytesLE (c.val.den ρ)) (meter := hm)
      · simp only [SDelta.split_den]
        rw [ea, ← had]
        exact al
      · simp only [SDelta.split_den]
        rw [ea, ← had, ← hsp]
        exact fo
      · simp only [SDelta.split_den]
        rw [ea, ex]
        refine ih sφ (sδ.split spRest).2
          { ctx with
            heap := ⟨space, a.asAddr, SWord.mkMask width x.asWord⟩ :: ctx.heap.erase c
            spent := ctx.spent + 1 } k os h all M ρ _ _ P ⟨?_, sat.path, ?_, sat.budget⟩ ks
        · have st := cs.replace_head
            (b := .word ⟨c.space, c.addr.den ρ, width.maskWord64 (x.asWord.den ρ)⟩) rfl al
          simp only [Atom.path, Atom.kind, SCell.den] at st
          rw [hsp, had] at st
          simp only [ownDen, heapDen, List.map_cons, SCell.den, SWord.mkMask_den]
          exact st
        · have := sat.meter
          show M ≤ (s.meter - 1) + (ctx.spent + 1)
          omega
    · cases h
  | specCapCheck bank rights sp cap onPass ih =>
    intro sφ sδ ctx k os h all M ρ s w P sat ks
    simp only [sexec] at h
    obtain ⟨c, hc, h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · next pass =>
      have ec := seval_sound ρ cap sφ _ c hc
      rw [SVal.den_cap] at ec
      apply localWP_specCapCheck
      · simp only [SDelta.split_den]
        rw [ec]
        exact pass
      · simp only [SDelta.split_den]
        exact ih sφ (sδ.split sp).2 ctx k os h all M ρ s w P sat ks
    · cases h
  | gammaMux sp cond thenBr elseBr iht ihe =>
    intro sφ sδ ctx k os h all M ρ s w P sat ks
    simp only [sexec, checkLiteralArms_sexec] at h
    obtain ⟨b, hb, h⟩ := Option.bind_eq_some_iff.mp h
    have eb := seval_sound ρ cond sφ _ b hb
    rw [SVal.den_bool] at eb
    apply localWP_gammaMux
    · intro yes
      simp only [SDelta.split_den] at yes ⊢
      rw [eb] at yes
      generalize b.asBool = bb at h yes
      cases bb with
      | lit c =>
        have yes : c = true := yes
        subst yes
        dsimp only at h
        split at h
        · obtain ⟨o₁, h₁, h⟩ := Option.bind_eq_some_iff.mp h
          obtain ⟨o₂, _, h⟩ := Option.bind_eq_some_iff.mp h
          cases h
          exact iht sφ (sδ.split sp).2 ctx k o₁ h₁ all M ρ s w P sat ks
        · exact iht sφ (sδ.split sp).2 ctx k os h all M ρ s w P sat ks
      | ult x y =>
        dsimp only at h
        split at h
        · exact iht sφ (sδ.split sp).2 ctx k os h all M ρ s w P sat ks
        split at h
        · next known => exact absurd yes (sat.path _ known)
        obtain ⟨o₁, h₁, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨o₂, h₂, h⟩ := Option.bind_eq_some_iff.mp h
        cases h
        have both := allHold_append.mp all
        refine iht sφ (sδ.split sp).2 { ctx with path := .ult x y :: ctx.path } k o₁ h₁ both.1
          M ρ s w P ⟨sat.owns, ?_, sat.meter, sat.budget⟩ ks
        intro q hq
        rcases List.mem_cons.mp hq with rfl | tl
        · exact yes
        · exact sat.path q tl
    · intro no
      simp only [SDelta.split_den] at no ⊢
      rw [eb] at no
      generalize b.asBool = bb at h no
      cases bb with
      | lit c =>
        have no : c = false := no
        subst no
        dsimp only at h
        split at h
        · obtain ⟨o₁, _, h⟩ := Option.bind_eq_some_iff.mp h
          obtain ⟨o₂, h₂, h⟩ := Option.bind_eq_some_iff.mp h
          cases h
          exact ihe sφ (sδ.split sp).2 ctx k o₂ h₂ all M ρ s w P sat ks
        · exact ihe sφ (sδ.split sp).2 ctx k os h all M ρ s w P sat ks
      | ult x y =>
        dsimp only at h
        split at h
        · next known =>
          have yes : BitVec.ult (x.den ρ) (y.den ρ) = true := sat.path _ known
          have no' : BitVec.ult (x.den ρ) (y.den ρ) = false := no
          rw [no'] at yes
          cases yes
        split at h
        · exact ihe sφ (sδ.split sp).2 ctx k os h all M ρ s w P sat ks
        obtain ⟨o₁, h₁, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨o₂, h₂, h⟩ := Option.bind_eq_some_iff.mp h
        cases h
        have both := allHold_append.mp all
        refine ihe sφ (sδ.split sp).2 { ctx with path := .not (.ult x y) :: ctx.path } k o₂ h₂
          both.2 M ρ s w P ⟨sat.owns, ?_, sat.meter, sat.budget⟩ ks
        intro q hq
        rcases List.mem_cons.mp hq with rfl | tl
        · intro yes
          have yes' : BitVec.ult (x.den ρ) (y.den ρ) = true := yes
          have no' : BitVec.ult (x.den ρ) (y.den ρ) = false := no
          rw [no'] at yes'
          cases yes'
        · exact sat.path q tl
  | caseSum g₁ g₂ hg₁ hg₂ sp scrut left right ihl ihr =>
    intro sφ sδ ctx k os h all M ρ s w P sat ks
    simp only [sexec] at h
    obtain ⟨v, hv, h⟩ := Option.bind_eq_some_iff.mp h
    have ev := seval_sound ρ scrut sφ _ v hv
    apply localWP_caseSum
    · intro x hx
      simp only [SDelta.split_den] at hx ⊢
      rw [ev] at hx
      cases v with
      | inl y =>
        have e : Sum.inl (y.den ρ) = Sum.inl x := hx
        obtain rfl := Sum.inl.inj e
        exact ihl sφ (.cons y (sδ.split sp).2) ctx k os h all M ρ s w P sat ks
      | inr y =>
        have e : Sum.inr (y.den ρ) = Sum.inl x := hx
        cases e
    · intro x hx
      simp only [SDelta.split_den] at hx ⊢
      rw [ev] at hx
      cases v with
      | inl y =>
        have e : Sum.inl (y.den ρ) = Sum.inr x := hx
        cases e
      | inr y =>
        have e : Sum.inr (y.den ρ) = Sum.inr x := hx
        obtain rfl := Sum.inr.inj e
        exact ihr sφ (.cons y (sδ.split sp).2) ctx k os h all M ρ s w P sat ks
  | thetaLoop fuel sp init step cont ihs ihc =>
    intro sφ sδ ctx k os h all M ρ s w P sat ks
    simp only [sexec] at h
    split at h
    · cases h
    · next L more hl =>
      obtain ⟨i0, hi0, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨acc, hacc, h⟩ := Option.bind_eq_some_iff.mp h
      have ei := seval_sound ρ init sφ (sδ.split sp).1 i0 hi0
      apply localWP_thetaLoop_universal
      simp only [SDelta.split_den]
      rw [ei]
      refine loopExec_sound h all sat ?_ ?_
      · intro hφ cx kk os' hr hall M' ρ' s' w' Pk ag csat cks
        have e₁ := SPhi.den_congr ag sφ hφ
        rw [e₁]
        exact ihs sφ (.cons acc .nil) cx kk os' hr hall M' ρ' s' w' Pk csat cks
      · intro hφ hδ b' cx os' hr hall ρ' s' w' ag hnv csat
        have e₁ := SPhi.den_congr ag sφ hφ
        have e₂ := SDelta.den_congr ag (sδ.split sp).2 hδ
        rw [e₁, e₂]
        exact ihc sφ (.cons b' (sδ.split sp).2) cx k os' hr hall M ρ' s' w' P csat
          (ks.mono hnv ag)
  | parkCut slot gen tag neg expected words hp e =>
    intro sφ sδ ctx k os h all M ρ s w P sat ks
    simp only [sexec] at h
    obtain ⟨v, hv, h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · next owned =>
      obtain ⟨fo, moved⟩ := sat.move owned .parked
      apply localWP_parkCut (owned := fo)
      rw [seval_sound ρ e sφ sδ v hv]
      exact ⟨_, _, rfl, ks (.cut slot gen tag v expected words) _ os h all (Nat.le_refl _) ρ s _
        (Agree.refl _ _) ⟨moved, sat.path, sat.meter, sat.budget⟩⟩
    · cases h
  | fillCut g₁ g₂ hg₁ hg₂ sp₁ sp₂ half plug body ih =>
    intro sφ sδ ctx k os start all M ρ s w P sat ks
    simp only [sexec] at start
    obtain ⟨x, hx, rest⟩ := Option.bind_eq_some_iff.mp start
    obtain ⟨v, hv, h⟩ := Option.bind_eq_some_iff.mp rest
    clear start rest
    have ex := seval_sound ρ half sφ _ x hx
    have ev := seval_sound ρ plug sφ _ v hv
    cases x with
    | cut slot gen tag payload expected words =>
      change (if (expected.isNone ∧ words.isNone) ∧ SlotToken.mk slot gen .parked ∈ ctx.slots then
        _ else none) = some os at h
      split at h
      · next guards =>
        obtain ⟨⟨e₁, e₂⟩, owned⟩ := guards
        rw [Option.isNone_iff_eq_none] at e₁ e₂
        subst e₁ e₂
        obtain ⟨fo, moved⟩ := sat.move owned .leased
        apply localWP_fillCut (ticket := PendingCutVal.mk slot gen (payload.den ρ) tag none none none)
          (v := v.den ρ)
        · simp only [SDelta.split_den]
          exact ex
        · simp only [SDelta.split_den]
          exact ev
        · rfl
        · exact fo
        · simp only [SDelta.split_den]
          exact ih sφ (.cons payload (.cons v ((sδ.split sp₁).2.split sp₂).2)) _ k os h all M ρ s _ P
            ⟨moved, sat.path, sat.meter, sat.budget⟩ ks
      · cases h
  | _ => intro sφ sδ ctx k os h; simp only [sexec, reduceCtorEq] at h

/-! ## A specification and the check of one term against it -/

/-- A specification over `nvars` universally quantified logical variables.
`params` gives each program parameter as a term over them. Variables at or
above `nvars` in the postcondition are existential. -/
structure Spec (Φ : List (Ty stdAlgSig × SecrecyLabel)) where
  nvars : Nat
  params : SPhi Φ
  pre : List SCell
  prePure : List SProp := []
  post : List SCell
  postPure : List SProp := []
  preSlots : List SlotToken := []
  postSlots : List SlotToken := []
  ret : Σ t : Ty stdAlgSig, SVal t
  loops : List LoopSpec := []
  meter : Nat

def Spec.retAt {Φ : List (Ty stdAlgSig × SecrecyLabel)} (spec : Spec Φ) (t : Ty stdAlgSig) :
    Option (SVal t) := castVal spec.ret t

/-- The last continuation: the final state must be exactly the postcondition,
reached within the meter. -/
def finalK {ty : Ty stdAlgSig} (n : Nat) (post : List SCell) (postPure : List SProp)
    (postSlots : List SlotToken) (meter : Nat) (ret : SVal ty) :
    SVal ty → Ctx → Option (List Obl) :=
  fun v c =>
    (assertCheck (assertSubst n post ret v c.heap) n post postPure ret v c.path c.heap .tt).bind
      fun r =>
        if r.1.isEmpty ∧ c.slots.isPerm postSlots = true ∧ c.spent ≤ meter then some r.2 else none

def checkTerm {Φ : List (Ty stdAlgSig × SecrecyLabel)} {p q : Nat} {ty : Ty stdAlgSig}
    {sec : SecrecyLabel} (spec : Spec Φ) (t : Term stdAlgSig Φ [] p q ty sec) :
    Option (List Obl) :=
  (spec.retAt ty).bind fun ret =>
    sexec t spec.params .nil
      { heap := spec.pre.map SCell.norm, path := spec.prePure, nv := spec.nvars, spent := 0,
        budget := spec.meter, loops := spec.loops, slots := spec.preSlots }
      (finalK spec.nvars spec.post spec.postPure spec.postSlots spec.meter ret)

/-- The postcondition as a predicate on the result, for the valuation `ρ` of
the specification's variables: some extension of `ρ` makes it true. -/
def PostHolds {ty : Ty stdAlgSig} (n : Nat) (post : List SCell) (postPure : List SProp)
    (postSlots : List SlotToken) (ret : SVal ty) (ρ : Val) (v : ty.denote) (w : UmemView) : Prop :=
  ∃ ρ' : Val, Agree n ρ ρ' ∧ v = ret.den ρ' ∧ Owns (ownDen ρ' post postSlots) w ∧
    PathHolds ρ' postPure

theorem checkTerm_sound {Φ : List (Ty stdAlgSig × SecrecyLabel)} {p q : Nat}
    {ty : Ty stdAlgSig} {sec : SecrecyLabel} (spec : Spec Φ)
    (t : Term stdAlgSig Φ [] p q ty sec) (os : List Obl)
    (h : checkTerm spec t = some os) (all : AllHold os) :
    ∃ ret : SVal ty, spec.retAt ty = some ret ∧
      ∀ (ρ : Val) (s : MachineState) (w : UmemView),
        Owns (ownDen ρ spec.pre spec.preSlots) w → PathHolds ρ spec.prePure → spec.meter ≤ s.meter →
        LocalWP concreteUmemHeapModel (fun st => evalSem (spec.params.den ρ) .nil st t)
          (Returns fun v s' w' => s.meter ≤ s'.meter + spec.meter ∧
            PostHolds spec.nvars spec.post spec.postPure spec.postSlots ret ρ v w') s w := by
  obtain ⟨ret, hret, h⟩ := Option.bind_eq_some_iff.mp h
  refine ⟨ret, hret, fun ρ s w hpre hpure hmeter => ?_⟩
  refine sexec_sound t spec.params .nil _ _ os h all s.meter ρ s w _
    ⟨?_, hpure, Nat.le_add_right _ _, hmeter⟩ ?_
  · show Owns (ownDen ρ (spec.pre.map SCell.norm) spec.preSlots) w
    rw [ownDen, heapDen_norm]
    exact hpre
  · intro v c os' hk hall hnv ρ' s' w' ag sat'
    unfold finalK at hk
    obtain ⟨r, hr, hk⟩ := Option.bind_eq_some_iff.mp hk
    split at hk
    · next done =>
      obtain ⟨hemp, hslots, hspent⟩ := done
      cases hk
      generalize assertSubst spec.nvars spec.post ret v c.heap = θ at hr
      obtain ⟨θab, perm, hv, hpp, _⟩ := assertCheck_sound hr hall sat'.path
      refine ⟨Nat.le_trans sat'.meter (Nat.add_le_add_left hspent _),
        override ρ' θ, ag.trans (override_agree ρ' θab) (Nat.le_refl _), hv.symm, ?_, hpp⟩
      have cells := sat'.owns.perm (ownDen_perm perm)
      rw [List.isEmpty_iff.mp hemp, show heapDen ρ' [] = [] from rfl, List.append_nil] at cells
      exact cells.perm (((List.isPerm_iff.mp hslots).map _).append_left _)
    · cases hk

end Aurora.Lithium.Sym
