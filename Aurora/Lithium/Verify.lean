module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/
public import Aurora.Lithium.SymExec
public import Aurora.Surface.TermElab

/-!
# Lithium on surface programs

`lithiumCheck` elaborates a `SurfTerm` with the surface elaborator and runs
the symbolic executor on the elaborated `Syntax.Term`. A program that does not
elaborate is rejected. `lithium_sound` is the statement about the evaluator:
for every valuation of the specification's variables, every machine state and
every frame, `evalSem` of the elaborated term returns normally, the frame is
intact, and the owned view satisfies the postcondition.
-/
@[expose] public section
namespace Aurora.Lithium.Sym
open Aurora.Core Aurora.Core.Syntax Aurora.Core.Spatial Aurora.Core.Umem Aurora.Surface.Core

def lithiumCheck (φ : PhiScope) (spec : Spec (phiCtxOf φ)) (prog : SurfTerm) :
    Option (List Obl) :=
  match elabSurfTerm φ prog with
  | .ok e => checkTerm spec e.term
  | .error _ => none

/-- The triple a successful check establishes, with the frame written out.
`own` is the part of the heap the precondition describes, `frame` is anything
disjoint from it, and the machine state is any state that realizes both. -/
def Triple {Φ : List (Ty stdAlgSig × SecrecyLabel)} {p q : Nat} {ty : Ty stdAlgSig}
    {sec : SecrecyLabel} (spec : Spec Φ) (ret : SVal ty)
    (t : Term stdAlgSig Φ [] p q ty sec) : Prop :=
  ∀ (ρ : Val) (s : MachineState) (own frame total : UmemView),
    Owns (ownDen ρ spec.pre spec.preSlots) own → PathHolds ρ spec.prePure → spec.meter ≤ s.meter →
    viewOp own frame = some total → concreteUmemHeapModel.realizes s total →
    ∃ (v : ty.denote) (s' : MachineState) (own' total' : UmemView),
      (evalSem (spec.params.den ρ) .nil s t).1 = .ok v s' ∧
      viewOp own' frame = some total' ∧ concreteUmemHeapModel.realizes s' total' ∧
      concreteUmemHeapModel.intact frame s s' ∧ s.meter ≤ s'.meter + spec.meter ∧
      PostHolds spec.nvars spec.post spec.postPure spec.postSlots ret ρ v own'

theorem lithium_sound (φ : PhiScope) (spec : Spec (phiCtxOf φ)) (prog : SurfTerm)
    (os : List Obl) (h : lithiumCheck φ spec prog = some os) (all : AllHold os) :
    ∃ (e : ElaboratedTerm (phiCtxOf φ)) (ret : SVal e.ty.toCore),
      elabSurfTerm φ prog = .ok e ∧ spec.retAt e.ty.toCore = some ret ∧
      Triple spec ret e.term := by
  unfold lithiumCheck at h
  split at h
  · next e he =>
    obtain ⟨ret, hret, wp⟩ := checkTerm_sound spec e.term os h all
    refine ⟨e, ret, he, hret, ?_⟩
    intro ρ s own frame total hpre hpure hmeter hsplit hreal
    have hx := wp ρ s own hpre hpure hmeter frame total hsplit hreal
    dsimp only at hx
    obtain ⟨own', total', hs', hr', hi, v, s', hout, hmet, hpost⟩ := hx
    rw [hout] at hr' hi
    exact ⟨v, s', own', total', hout, hs', hr', hi, hmet, hpost⟩
  · cases h

/-! ## Running a checked program inside a larger owned heap -/

/-- Elaborate a surface program and evaluate it, reading the result at `ty`.
`none` if it does not elaborate or has another type. -/
def runProg (φ : PhiScope) (prog : SurfTerm) (ty : Ty stdAlgSig) (args : PhiEnv (phiCtxOf φ))
    (s : MachineState) : Option (Outcome ty.denote) :=
  match elabSurfTerm φ prog with
  | .error _ => none
  | .ok e =>
    match tyCast? ty e.ty.toCore with
    | some ⟨h⟩ => some (h ▸ (evalSem args .nil s e.term).1)
    | none => none

private theorem cast_ok {a b : Ty stdAlgSig} (h : a = b) (v : SVal a) (ρ : Val)
    (s : MachineState) :
    (h ▸ (.ok ((h ▸ v : SVal b).den ρ) s : Outcome b.denote) : Outcome a.denote) =
      .ok (v.den ρ) s := by
  subst h
  rfl

/-- The rule a client uses. What the check speaks of is part of a longer list
of owned leaves: the others stay as they are, and any frame outside the owned
heap is untouched. For a postcondition without existential variables. -/
theorem lithium_run (φ : PhiScope) (spec : Spec (phiCtxOf φ)) (prog : SurfTerm)
    (ty : Ty stdAlgSig) (ret : SVal ty) (os : List Obl)
    (check : lithiumCheck φ spec prog = some os) (all : AllHold os) (result : spec.ret = ⟨ty, ret⟩)
    (closed : spec.post.all (fun c => c.bounded spec.nvars) = true ∧
      ret.bounded spec.nvars = true)
    (ρ : Val) (rest : List Atom) (s : MachineState) (own frame total : UmemView)
    (pre : Owns (ownDen ρ spec.pre spec.preSlots ++ rest) own) (pure : PathHolds ρ spec.prePure)
    (meter : spec.meter ≤ s.meter) (split : viewOp own frame = some total)
    (real : concreteUmemHeapModel.realizes s total) :
    ∃ (s' : MachineState) (own' total' : UmemView),
      runProg φ prog ty (spec.params.den ρ) s = some (.ok (ret.den ρ) s') ∧
      viewOp own' frame = some total' ∧ concreteUmemHeapModel.realizes s' total' ∧
      concreteUmemHeapModel.intact frame s s' ∧ s.meter ≤ s'.meter + spec.meter ∧
      Owns (ownDen ρ spec.post spec.postSlots ++ rest) own' := by
  obtain ⟨e, r, he, hr, triple⟩ := lithium_sound φ spec prog os check all
  obtain ⟨a, b, ha, hb, hab⟩ := pre.divide
  have assoc := viewOp_assoc a b frame
  rw [hab, Option.bind_some, split] at assoc
  obtain ⟨outer, ho, hat⟩ := Option.bind_eq_some_iff.mp assoc.symm
  obtain ⟨v, s', a', total', run, split', real', intact, spent, ρ', ag, hv, cells, _⟩ :=
    triple ρ s a outer total ha pure meter hat real
  have assoc' := viewOp_assoc a' b frame
  rw [ho, Option.bind_some, split'] at assoc'
  obtain ⟨own', hown, htot⟩ := Option.bind_eq_some_iff.mp assoc'
  have fr : viewOp frame b = some outer := (viewOp_comm frame b).trans ho
  refine ⟨s', own', total', ?_, htot, real', concrete_intact_sub fr intact, spent, ?_⟩
  · have eqRet : r.den ρ' = r.den ρ := (SVal.den_congr ag r (by
      unfold Spec.retAt castVal at hr
      rw [result] at hr
      split at hr
      · next h _ => cases hr; cases h; exact closed.2
      · cases hr)).symm
    unfold runProg
    rw [he]
    unfold Spec.retAt castVal at hr
    rw [result] at hr
    dsimp only at hr ⊢
    split at hr
    · next h eq =>
      rw [eq]
      dsimp only
      rw [run, hv, eqRet]
      cases hr
      exact congrArg some (cast_ok h ret ρ s')
    · cases hr
  · rw [ownDen, heapDen_congr ag spec.post closed.1]
    exact cells.append hb hown

/-! ## Accepted and rejected programs

Space 7 is an ordinary public space. The capability literal names bank 7 with
read and write rights, which is what the surface `cap_load` and `cap_store`
check before each access. -/

/-- `*p := *p + 2` through a pointer parameter. -/
def addTwoProg : SurfTerm :=
  .capLoad 7 7 (.litCap 1 7 3) (.var "p") 8 "x" .lin
    (.capStore 7 7 (.litCap 1 7 3) (.var "p") (.bvBin .add (.var "x") (.litWord64 2)) 8
      (.ret .litUnit))

def ptrScope : PhiScope := [("p", .addr, .pub)]

/-- For every address `p` (variable 0) and every content `v` (variable 1). -/
def addTwoSpecWith (pre post : List SCell) (meter : Nat) : Spec (phiCtxOf ptrScope) where
  nvars := 2
  params := .cons (.addr (.var 0)) .nil
  pre := pre
  post := post
  ret := ⟨.unit, .unit⟩
  meter := meter

def addTwoSpec : Spec (phiCtxOf ptrScope) :=
  addTwoSpecWith [⟨7, .var 0, .var 1⟩] [⟨7, .var 0, .bin .add (.var 1) (.lit 2)⟩] 2

set_option maxRecDepth 8192 in
theorem addTwo_accepted : lithiumCheck ptrScope addTwoSpec addTwoProg = some [] := by
  decide +kernel

set_option maxRecDepth 8192 in
/-- Wrong postcondition: the cell does not end at `v + 3`. -/
theorem addTwo_wrong_post_rejected :
    lithiumCheck ptrScope
      (addTwoSpecWith [⟨7, .var 0, .var 1⟩] [⟨7, .var 0, .bin .add (.var 1) (.lit 3)⟩] 2)
      addTwoProg = none := by
  decide +kernel

set_option maxRecDepth 8192 in
/-- Missing ownership: nothing is owned, so the load is refused. -/
theorem addTwo_unowned_rejected :
    lithiumCheck ptrScope
      (addTwoSpecWith [] [⟨7, .var 0, .bin .add (.var 1) (.lit 2)⟩] 2) addTwoProg = none := by
  decide +kernel

set_option maxRecDepth 8192 in
/-- Ownership of a different cell does not help. -/
theorem addTwo_other_cell_rejected :
    lithiumCheck ptrScope
      (addTwoSpecWith [⟨7, .bin .add (.var 0) (.lit 8), .var 1⟩]
        [⟨7, .var 0, .bin .add (.var 1) (.lit 2)⟩] 2) addTwoProg = none := by
  decide +kernel

set_option maxRecDepth 8192 in
/-- Not enough meter for two accesses. -/
theorem addTwo_short_meter_rejected :
    lithiumCheck ptrScope
      (addTwoSpecWith [⟨7, .var 0, .var 1⟩] [⟨7, .var 0, .bin .add (.var 1) (.lit 2)⟩] 1)
      addTwoProg = none := by
  decide +kernel

set_option maxRecDepth 8192 in
/-- A postcondition that forgets the cell is not exact. -/
theorem addTwo_leak_rejected :
    lithiumCheck ptrScope (addTwoSpecWith [⟨7, .var 0, .var 1⟩] [] 2) addTwoProg = none := by
  decide +kernel

/-- Count from zero to the parameter `k`, adding one to `*p` each time. -/
def countProg : SurfTerm :=
  .thetaLoop 4096 0 (.litWord64 0) "s" .lin
    (.letNeed "n" .omega .pub .word64 (.var "s")
      (.ifMux (.ult64 (.var "n") (.var "k"))
        (.capLoad 7 7 (.litCap 1 7 3) (.var "p") 8 "x" .lin
          (.capStore 7 7 (.litCap 1 7 3) (.var "p") (.bvBin .add (.var "x") (.litWord64 1)) 8
            (.ret (.inl (.bvBin .add (.var "n") (.litWord64 1)) .word64))))
        (.ret (.inr .word64 (.var "n")))))
    "out" .lin (.ret (.var "out"))

def countScope : PhiScope := [("p", .addr, .pub), ("k", .word64, .pub)]

/-- Variables: 0 is `p`, 1 is `k`, 2 is the initial content `v`. The loop adds
variable 3, the iteration count `i`: the state is `i`, the cell holds `v + i`,
`i ≤ k`, and `k - i` decreases. Two accesses per iteration. -/
def countLoop : LoopSpec where
  nvars := 1
  acc := ⟨.word 64, .word (.var 3)⟩
  heap := [⟨7, .var 0, .bin .add (.var 2) (.var 3)⟩]
  pure := [.not (.ult (.var 1) (.var 3))]
  measure := .bin .sub (.var 1) (.var 3)
  memOps := 2

def countSpec : Spec (phiCtxOf countScope) where
  nvars := 3
  params := .cons (.addr (.var 0)) (.cons (.word (.var 1)) .nil)
  pre := [⟨7, .var 0, .var 2⟩]
  prePure := [.ult (.var 1) (.lit 4096)]
  post := [⟨7, .var 0, .bin .add (.var 2) (.var 1)⟩]
  ret := ⟨.word 64, .word (.var 1)⟩
  loops := [countLoop]
  meter := 8192

/-- What the checker leaves for `countProg`: facts about 64-bit words only.
In order: the invariant holds at entry and its measure fits the fuel; one
iteration restores the invariant and lowers the measure; the exit state gives
the postcondition and the result. -/
def countObls : List Obl :=
  let p := SWord.var 0; let k := SWord.var 1; let v := SWord.var 2; let i := SWord.var 3
  let _ := p
  let small : SProp := .ult k (.lit 4096)
  let step := [SProp.ult i k, .not (.ult k i), small]
  let exit := [SProp.not (.ult i k), .not (.ult k i), small]
  let next := SWord.bin .add i (.lit 1)
  [ ⟨[small], .not (.ult k (.lit 0))⟩,
    ⟨[small], .ult (.bin .sub k (.lit 0)) (.lit 4096)⟩,
    ⟨step, .eq (.bin .add v next) (.bin .add (.bin .add v i) (.lit 1))⟩,
    ⟨step, .not (.ult k next)⟩,
    ⟨step, .ult (.bin .sub k next) (.bin .sub k i)⟩,
    ⟨exit, .eq (.bin .add v k) (.bin .add v i)⟩,
    ⟨exit, .eq k i⟩ ]

set_option maxRecDepth 8192 in
theorem count_checked : lithiumCheck countScope countSpec countProg = some countObls := by
  decide +kernel

private theorem ult_iff (a b : BitVec 64) : BitVec.ult a b = true ↔ a.toNat < b.toNat := by
  simp only [BitVec.ult, decide_eq_true_eq]

private theorem step_facts (k i : BitVec 64) (lt : BitVec.ult i k = true)
    (small : BitVec.ult k 4096#64 = true) :
    ¬ BitVec.ult k (i + 1#64) = true ∧ BitVec.ult (k - (i + 1#64)) (k - i) = true := by
  rw [ult_iff] at *
  have bound : k.toNat < 4096 := small
  have next : (i + 1#64).toNat = i.toNat + 1 := by
    rw [BitVec.toNat_add, show (1#64).toNat = 1 from rfl]
    omega
  constructor
  · rw [next]
    omega
  · rw [ult_iff, BitVec.toNat_sub, BitVec.toNat_sub, next]
    omega

private theorem exit_fact (k i : BitVec 64) (ge : ¬ BitVec.ult i k = true)
    (le : ¬ BitVec.ult k i = true) : k = i := by
  rw [ult_iff] at *
  bv_omega

theorem countObls_hold : AllHold countObls := by
  intro o ho ρ
  simp only [countObls, List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> intro hyps
  · exact fun h => absurd ((ult_iff _ _).mp h) (Nat.not_lt_zero _)
  · have small : BitVec.ult (ρ 1) 4096#64 = true := hyps _ (.head _)
    change BitVec.ult (ρ 1 - 0#64) 4096#64 = true
    rwa [BitVec.sub_zero]
  · exact (BitVec.add_assoc (ρ 2) (ρ 3) 1#64).symm
  · exact (step_facts (ρ 1) (ρ 3) (hyps _ (.head _)) (hyps _ (.tail _ (.tail _ (.head _))))).1
  · exact (step_facts (ρ 1) (ρ 3) (hyps _ (.head _)) (hyps _ (.tail _ (.tail _ (.head _))))).2
  · exact congrArg (ρ 2 + ·) (exit_fact (ρ 1) (ρ 3) (hyps _ (.head _)) (hyps _ (.tail _ (.head _))))
  · exact exit_fact (ρ 1) (ρ 3) (hyps _ (.head _)) (hyps _ (.tail _ (.head _)))

/-- **The loop, verified.** For every address `p`, initial content `v`, bound
`k < 4096`, disjoint frame and machine state, the program returns `k` and
leaves `v + k` in the cell. -/
theorem count_triple :
    ∃ (e : ElaboratedTerm (phiCtxOf countScope)) (ret : SVal e.ty.toCore),
      elabSurfTerm countScope countProg = .ok e ∧ countSpec.retAt e.ty.toCore = some ret ∧
      Triple countSpec ret e.term :=
  lithium_sound countScope countSpec countProg countObls count_checked countObls_hold

/-- The same, read off the machine. -/
theorem count_run (s : MachineState) (p k v : BitVec 64) (own frame total : UmemView)
    (cell : CellsSat [⟨7, p, v⟩] own) (small : BitVec.ult k 4096 = true) (meter : 8192 ≤ s.meter)
    (split : viewOp own frame = some total) (real : concreteUmemHeapModel.realizes s total) :
    ∃ s', runProg countScope countProg (.word 64)
        (.cons (ty := .addr) (sec := .pub) p (.cons (ty := .word 64) (sec := .pub) k .nil)) s =
          some (.ok k s') ∧
      s'.mem 7 p = v + k ∧ concreteUmemHeapModel.intact frame s s' := by
  obtain ⟨s', own', total', run, split', real', intact, _, cells⟩ :=
    lithium_run countScope countSpec countProg (.word 64) (.word (.var 1)) countObls
      count_checked countObls_hold rfl (by decide)
      (fun | 0 => p | 1 => k | _ => v) [] s own frame total cell
      (fun q hq => by rw [List.mem_singleton.mp hq]; exact small) meter split real
  exact ⟨s', run, cells.mem_eq split' real' (c := ⟨7, p, v + k⟩) (List.mem_cons_self ..), intact⟩

set_option maxRecDepth 8192 in
/-- Without an invariant and measure the loop is refused. -/
theorem count_without_invariant_rejected :
    lithiumCheck countScope { countSpec with loops := [] } countProg = none := by
  decide +kernel

end Aurora.Lithium.Sym
