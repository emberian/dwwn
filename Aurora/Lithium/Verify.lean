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
    CellsSat (heapDen ρ spec.pre) own → PathHolds ρ spec.prePure → spec.meter ≤ s.meter →
    viewOp own frame = some total → concreteUmemHeapModel.realizes s total →
    ∃ (v : ty.denote) (s' : MachineState) (own' total' : UmemView),
      (evalSem (spec.params.den ρ) .nil s t).1 = .ok v s' ∧
      viewOp own' frame = some total' ∧ concreteUmemHeapModel.realizes s' total' ∧
      concreteUmemHeapModel.intact frame s s' ∧
      PostHolds spec.nvars spec.post spec.postPure ret ρ v own'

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
    obtain ⟨own', total', hs', hr', hi, v, s', hout, hpost⟩ := hx
    rw [hout] at hr' hi
    exact ⟨v, s', own', total', hout, hs', hr', hi, hpost⟩
  · cases h

/-- After a verified run, the machine holds every word the postcondition names. -/
theorem PostHolds.mem_eq {ty : Ty stdAlgSig} {n : Nat} {post : List SCell}
    {postPure : List SProp} {ret : SVal ty} {ρ : Val} {v : ty.denote}
    {own frame total : UmemView} {s : MachineState}
    (h : PostHolds n post postPure ret ρ v own) (split : viewOp own frame = some total)
    (real : concreteUmemHeapModel.realizes s total) :
    ∃ ρ' : Val, Agree n ρ ρ' ∧ v = ret.den ρ' ∧
      ∀ c ∈ post, s.mem c.space (c.addr.den ρ') = c.val.den ρ' := by
  obtain ⟨ρ', ag, hv, cells, _⟩ := h
  exact ⟨ρ', ag, hv, fun c hc =>
    cells.mem_eq split real (c := c.den ρ') (List.mem_map_of_mem hc)⟩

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

end Aurora.Lithium.Sym
