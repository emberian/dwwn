module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Rewrite.EqSat.Core

/-!
# Rewrite rules, saturation and extraction

A rule is a left pattern, a function computing the right pattern from the
matched terms, and a proof that every instance it produces is a kernel
conversion. Applying a rule interns both instances and merges their
identifiers with that proof as evidence. Which instances to try is decided
by a planner that proves nothing: a wrong match costs nodes, never soundness.

Metavariables are instantiated verbatim, including under binders. A rule is
therefore a statement about raw de Bruijn terms, and its soundness proof is
about exactly the terms the bank will hold.
-/

public section

namespace Aurora.Rewrite.EqSat

open Aurora.Core Aurora.Core.ABT Aurora.Core.Judge

mutual
  /-- Patterns over kernel terms. `term` embeds a closed-form subterm. -/
  inductive Pat where
    | var (v : Nat)
    | bvar (i : Nat)
    | term (t : ABT)
    | node (op : KernelOp) (kids : Pats)

  inductive Pats where
    | nil
    | cons (p : Pat) (ps : Pats)
end

mutual
  @[expose] def Pat.inst (τ : Nat → ABT) : Pat → ABT
    | .var v => τ v
    | .bvar i => .bvar i
    | .term t => t
    | .node op kids => .node op (kids.inst τ op.valence)

  @[expose] def Pats.inst (τ : Nat → ABT) : Pats → (ks : List Nat) → ScopedKids ks
    | _, [] => .nil
    | .nil, k :: ks => kidsOf τ (k :: ks) []
    | .cons p ps, k :: ks => .cons k (p.inst τ) (ps.inst τ ks)
end

@[expose] def Pats.ofList : List Pat → Pats
  | [] => .nil
  | p :: ps => .cons p (Pats.ofList ps)

/-- `op(p₁, …, pₙ)`. -/
@[expose] def Pat.app (op : KernelOp) (kids : List Pat) : Pat := .node op (Pats.ofList kids)

variable {E : Judge.GlobalEnv} {U : UnfoldSet}

mutual
  /-- Intern a pattern instance whose metavariables denote existing identifiers. -/
  @[expose] def addPat (σ : Nat → Nat) (g : EGraph E U) : Pat → EGraph E U × Nat
    | .var v => (g, σ v)
    | .bvar i => g.addNode (.bvar i)
    | .term t => g.addTerm t
    | .node op kids =>
      let r := addPats σ g kids
      r.1.addNode (.app op r.2)

  @[expose] def addPats (σ : Nat → Nat) (g : EGraph E U) : Pats → EGraph E U × List Nat
    | .nil => (g, [])
    | .cons p ps =>
      let r₁ := addPat σ g p
      let r₂ := addPats σ r₁.1 ps
      (r₂.1, r₁.2 :: r₂.2)
end

open EGraph in
mutual
  theorem addPat_spec (σ : Nat → Nat) (g : EGraph E U) (hσ : ∀ v, σ v < g.nodes.size) : (p : Pat) →
      Ext g (addPat σ g p).1 ∧ (addPat σ g p).2 < (addPat σ g p).1.nodes.size ∧
        (addPat σ g p).1.termOf (addPat σ g p).2 = p.inst (fun v => g.termOf (σ v))
    | .var v => ⟨Ext.refl g, hσ v, rfl⟩
    | .bvar i => by
      have h := addNode_spec g (.bvar i) (by intro k hk; cases hk)
      exact ⟨h.1, h.2.1, h.2.2⟩
    | .term t => addTerm_spec g t
    | .node op kids => by
      have hk := addPats_spec σ g hσ kids
      have hn := addNode_spec (addPats σ g kids).1 (.app op (addPats σ g kids).2) hk.2.1
      refine ⟨hk.1.trans hn.1, hn.2.1, ?_⟩
      simp only [addPat]
      rw [hn.2.2]
      simp only [nodeTerm, Pat.inst]
      rw [hk.2.2]

  theorem addPats_spec (σ : Nat → Nat) (g : EGraph E U) (hσ : ∀ v, σ v < g.nodes.size) : (ps : Pats) →
      Ext g (addPats σ g ps).1 ∧ (∀ k ∈ (addPats σ g ps).2, k < (addPats σ g ps).1.nodes.size) ∧
        ∀ ks, kidsOf (addPats σ g ps).1.termOf ks (addPats σ g ps).2 =
          ps.inst (fun v => g.termOf (σ v)) ks
    | .nil => by
      refine ⟨Ext.refl g, (fun k hk => by cases hk), ?_⟩
      intro ks
      cases ks with
      | nil => rfl
      | cons k ks =>
        simp only [addPats, Pats.inst]
        exact kidsOf_congr _ _ (fun i hi => by cases hi)
    | .cons p ps => by
      have h₁ := addPat_spec σ g hσ p
      have hσ' : ∀ v, σ v < (addPat σ g p).1.nodes.size :=
        fun v => Nat.lt_of_lt_of_le (hσ v) h₁.1.size_le
      have h₂ := addPats_spec σ (addPat σ g p).1 hσ' ps
      have same : (fun v => (addPat σ g p).1.termOf (σ v)) = (fun v => g.termOf (σ v)) :=
        funext fun v => h₁.1.term _ (hσ v)
      refine ⟨h₁.1.trans h₂.1, ?_, ?_⟩
      · intro j hj
        simp only [addPats, List.mem_cons] at hj
        rcases hj with rfl | hj
        · exact Nat.lt_of_lt_of_le h₁.2.1 h₂.1.size_le
        · exact h₂.2.1 j hj
      · intro ks
        cases ks with
        | nil => rfl
        | cons k ks =>
          simp only [addPats, kidsOf, Pats.inst]
          rw [h₂.1.term _ h₁.2.1, h₁.2.2, h₂.2.2 ks, same]
end

/-! ## Rules -/

/-- A rewrite rule with its own soundness proof. `rhs` sees the terms bound
to the metavariables and may decline. The name keys the memo of attempted
instances, so two rules in one run should not share it. -/
structure Rule (E : Judge.GlobalEnv) (U : UnfoldSet) where
  name : String
  kind : EvKind
  lhs : Pat
  rhs : (Nat → ABT) → Option Pat
  sound : ∀ τ p, rhs τ = some p → ConvRel E U (lhs.inst τ) (p.inst τ)

namespace Rule

/-- A rule from a universally proved pattern equation. -/
@[expose] def ofProof (name : String) (lhs rhs : Pat)
    (h : ∀ τ, ConvRel E U (lhs.inst τ) (rhs.inst τ)) : Rule E U where
  name := name
  kind := .other
  lhs := lhs
  rhs := fun _ => some rhs
  sound := by
    intro τ p e
    cases e
    exact h τ

/-- A candidate identity of the 64-bit word ring. Each instance is decided
by the kernel's polynomial normal form on the two instantiated terms, so a
pattern pair that is not an identity never fires. -/
@[expose] def ring (name : String) (lhs rhs : Pat) : Rule E U where
  name := name
  kind := .ring
  lhs := lhs
  rhs := fun τ => if normPolyEq (lhs.inst τ) (rhs.inst τ) = true then some rhs else none
  sound := by
    intro τ p e
    split at e
    · rename_i ok
      cases e
      exact normPolyEq_sound E U _ _ ok
    · cases e

/-- Evaluate a closed word expression to its literal. -/
@[expose] def eval (name : String) (lhs : Pat) (fuel : Nat) : Rule E U where
  name := name
  kind := .fold
  lhs := lhs
  rhs := fun τ => (evalPrim64 fuel (lhs.inst τ)).map fun w => .term (mkPrimLit w)
  sound := by
    intro τ p e
    obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp e
    exact evalPrim64_sound E U fuel _ hw

/-- Contract a cut when the kernel's focusing discipline allows it. -/
@[expose] def beta (name : String) (pol : SysDPolarity) : Rule E U where
  name := name
  kind := .beta
  lhs := .node (.Cut pol) (.cons (.var 0) (.cons (.var 1) (.cons (.var 2) .nil)))
  rhs := fun τ =>
    if betaCutAllowed pol (τ 0) = true then some (.term (substAt 0 (τ 0) (τ 2))) else none
  sound := by
    intro τ p e
    split at e
    · rename_i ok
      cases e
      exact .betaCut pol (τ 0) (τ 1) (τ 2) ok
    · cases e

/-- Unfold a constant the environment defines and the policy permits. -/
@[expose] def delta (sym : SymRef) (body : ABT) (envSealed : Bool)
    (hDef : E sym.id = some (body, envSealed))
    (hAllowed : (if envSealed then U sym.id else true) = true) : Rule E U where
  name := "delta"
  kind := .delta
  lhs := .term (.node (.Const sym) .nil)
  rhs := fun _ => some (.term body)
  sound := by
    intro τ p e
    cases e
    exact .deltaUnfold sym body envSealed hDef hAllowed

end Rule

/-- Apply one instance. The identifiers must exist; otherwise nothing happens. -/
@[expose] def applyRule (g : EGraph E U) (r : Rule E U) (ids : List Nat) : EGraph E U :=
  if h : 0 < g.nodes.size ∧ ∀ i ∈ ids, i < g.nodes.size then
    have hσ : ∀ v, ids.getD v 0 < g.nodes.size := by
      intro v
      rw [List.getD_eq_getElem?_getD]
      cases hv : ids[v]? with
      | none => exact h.1
      | some i => exact h.2 i (List.mem_of_getElem? hv)
    match hr : r.rhs (fun v => g.termOf (ids.getD v 0)) with
    | none => g
    | some p =>
      let r₁ := addPat (fun v => ids.getD v 0) g r.lhs
      let r₂ := addPat (fun v => ids.getD v 0) r₁.1 p
      r₂.1.unionEv r₁.2 r₂.2 (by
        have h₁ := addPat_spec (fun v => ids.getD v 0) g hσ r.lhs
        have hσ' : ∀ v, ids.getD v 0 < r₁.1.nodes.size :=
          fun v => Nat.lt_of_lt_of_le (hσ v) h₁.1.size_le
        have h₂ := addPat_spec (fun v => ids.getD v 0) r₁.1 hσ' p
        have same : (fun v => r₁.1.termOf (ids.getD v 0)) = (fun v => g.termOf (ids.getD v 0)) :=
          funext fun v => h₁.1.term _ (hσ v)
        rw [h₂.1.term _ h₁.2.1, h₁.2.2, h₂.2.2, same]
        exact r.sound _ p hr) r.kind
  else g

theorem applyRule_ext (g : EGraph E U) (r : Rule E U) (ids : List Nat) :
    EGraph.Ext g (applyRule g r ids) := by
  unfold applyRule
  split
  · rename_i h
    have hσ : ∀ v, ids.getD v 0 < g.nodes.size := by
      intro v
      rw [List.getD_eq_getElem?_getD]
      cases hv : ids[v]? with
      | none => exact h.1
      | some i => exact h.2 i (List.mem_of_getElem? hv)
    dsimp only
    split
    · exact EGraph.Ext.refl g
    · rename_i p hr
      have h₁ := addPat_spec (fun v => ids.getD v 0) g hσ r.lhs
      have hσ' : ∀ v, ids.getD v 0 < (addPat (fun v => ids.getD v 0) g r.lhs).1.nodes.size :=
        fun v => Nat.lt_of_lt_of_le (hσ v) h₁.1.size_le
      have h₂ := addPat_spec (fun v => ids.getD v 0) _ hσ' p
      exact (h₁.1.trans h₂.1).trans (EGraph.unionEv_ext ..)
  · exact EGraph.Ext.refl g

/-! ## Instructions and the saturation loop -/

/-- What a planner may ask for. Both forms are rechecked when executed. -/
inductive Instr (E : Judge.GlobalEnv) (U : UnfoldSet) where
  | cong (i j : Nat)
  | rule (r : Rule E U) (ids : List Nat)

@[expose] def step (g : EGraph E U) : Instr E U → EGraph E U
  | .cong i j => g.congUnion i j
  | .rule r ids => (applyRule g r ids).markFired r.name.hash ids

theorem step_ext (g : EGraph E U) (ins : Instr E U) : EGraph.Ext g (step g ins) := by
  cases ins with
  | cong i j => exact EGraph.congUnion_ext g i j
  | rule r ids => exact (applyRule_ext g r ids).trans (EGraph.markFired_ext ..)

@[expose] def run (g : EGraph E U) (is : List (Instr E U)) : EGraph E U := is.foldl step g

theorem run_ext (g : EGraph E U) (is : List (Instr E U)) : EGraph.Ext g (run g is) := by
  unfold run
  induction is generalizing g with
  | nil => exact EGraph.Ext.refl g
  | cons ins rest ih => exact (step_ext g ins).trans (ih (step g ins))

/-- Run the planner until it has nothing to propose, nothing changes, or
the fuel is spent. -/
@[expose] def saturate (plan : EGraph E U → List (Instr E U)) : Nat → EGraph E U → EGraph E U
  | 0, g => g
  | fuel + 1, g =>
    let is := plan g
    if is.isEmpty then g else
      let g' := run g is
      if g'.nodes.size = g.nodes.size ∧ g'.log.size = g.log.size then g'
      else saturate plan fuel g'

theorem saturate_ext (plan : EGraph E U → List (Instr E U)) : (fuel : Nat) → (g : EGraph E U) →
    EGraph.Ext g (saturate plan fuel g)
  | 0, g => EGraph.Ext.refl g
  | fuel + 1, g => by
    simp only [saturate]
    split
    · exact EGraph.Ext.refl g
    · split
      · exact run_ext g _
      · exact (run_ext g _).trans (saturate_ext plan fuel _)

/-- Read a choice table: class representative to proposed member. -/
@[expose] def choiceOf (table : Array Nat) (r : Nat) : Nat := (table[r]?).getD r

/-- Saturate from a single term and read a term back out of its class. The
planner and the extraction choice are arbitrary functions of the bank. The
choice is a table so that it is computed once, not once per extracted node. -/
@[expose] def optimizeWith (plan : EGraph E U → List (Instr E U))
    (choose : EGraph E U → Array Nat) (fuel : Nat) (t : ABT) : Option ABT :=
  let r := (EGraph.empty : EGraph E U).addTerm t
  let g := saturate plan fuel r.1
  let table := choose g
  g.extract (choiceOf table) (g.nodes.size + 1) r.2

/-- Soundness of the whole pipeline, for every planner (hence every rule
set, since rules carry their proofs), every extraction choice and all fuel. -/
theorem optimizeWith_sound (plan : EGraph E U → List (Instr E U))
    (choose : EGraph E U → Array Nat) (fuel : Nat) {t t' : ABT}
    (ok : optimizeWith plan choose fuel t = some t') : ConvRel E U t t' := by
  unfold optimizeWith at ok
  have added := EGraph.addTerm_spec (EGraph.empty : EGraph E U) t
  have grown := saturate_ext plan fuel ((EGraph.empty : EGraph E U).addTerm t).1
  have out := EGraph.extract_conv _ _ _ _ ok
  rw [grown.term _ added.2.1, added.2.2] at out
  exact .symm out

end Aurora.Rewrite.EqSat
end
