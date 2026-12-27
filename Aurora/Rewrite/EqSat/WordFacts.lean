module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Rewrite.EqSat.Plan
public import Aurora.Rewrite.PresheafLattices
public import Aurora.Core.JudgeSpec.ConvModel

/-!
# Known bits of an e-class

An e-class analysis in the `KnownBits` domain. A node's facts come from its
operator and the facts of its children's classes: a literal is exact, `&`
and `^` use the domain's transfer functions, everything else is unknown. A
class refines the facts of all its member nodes, and the table is iterated a
caller-chosen number of rounds; every round is sound, so no fixed point has
to be reached.

Soundness is against the word-valued models of conversion: in every model
of the environment and under every assignment of the free variables, the
value of each identifier satisfies the facts of its class. Closed members
are a special case, since the closed evaluator computes the denotation.

The facts cannot justify a merge. `ConvRel` has ring laws and literal
folding but no bitwise laws, so `x & 0 = 0` holds in every model without
being a conversion. They are for consumers that work at the level of values.
-/

public section

namespace Aurora.Rewrite.EqSat

open Aurora.Core Aurora.Core.ABT Aurora.Core.Judge Aurora.Rewrite.Presheaf Aurora.Prelude

variable {E : Judge.GlobalEnv} {U : UnfoldSet}

/-- Facts of one node, given facts for identifiers. -/
@[expose] def nodeFacts (f : Nat → KnownBits 64) : ENode → KnownBits 64
  | .app (.Prim64 (.lit w)) _ => .ofConst w.toBitVec
  | .app (.Prim64 (.bin .bitAnd)) [a, b] => (f a).abstractAnd (f b)
  | .app (.Prim64 (.bin .bitXor)) [a, b] => (f a).abstractXor (f b)
  | _ => .top 64

/-- `f` holds of every identifier's value, in the model `M`. -/
@[expose] def FactsSound (g : EGraph E U) (M : WordModel) (f : Nat → KnownBits 64) : Prop :=
  ∀ i ρ, MatchesKnownBits (f i) (M.den (g.termOf i) ρ).toBitVec

theorem nodeFacts_sound (g : EGraph E U) (M : WordModel) {f : Nat → KnownBits 64}
    (sound : FactsSound g M f) (i : Nat) (ρ : Nat → UInt64) :
    MatchesKnownBits (nodeFacts f (g.nodeOf i)) (M.den (g.termOf i) ρ).toBitVec := by
  rw [g.termOf_eq i]
  unfold nodeFacts
  split
  · rename_i hn
    rw [hn]
    exact matchesKnownBits_ofConst _
  · rename_i a b hn
    rw [hn]
    change MatchesKnownBits _ (M.den (mkPrimBin .bitAnd (g.termOf a) (g.termOf b)) ρ).toBitVec
    rw [WordModel.den_bin]
    change MatchesKnownBits _ (boundedAnd (M.den (g.termOf a) ρ).toBitVec (M.den (g.termOf b) ρ).toBitVec)
    rw [boundedAnd_eq_native]
    exact MatchesKnownBits_and (sound a ρ) (sound b ρ)
  · rename_i a b hn
    rw [hn]
    change MatchesKnownBits _ (M.den (mkPrimBin .bitXor (g.termOf a) (g.termOf b)) ρ).toBitVec
    rw [WordModel.den_bin]
    change MatchesKnownBits _
      (BoundedXor.bvXor (M.den (g.termOf a) ρ).toBitVec (M.den (g.termOf b) ρ).toBitVec)
    rw [BoundedXor.bvXor_eq_native]
    exact MatchesKnownBits_xor (sound a ρ) (sound b ρ)
  · exact matchesKnownBits_top _

/-- One round: refine the facts of `c` by the node facts of every identifier
with the same representative. -/
@[expose] def refineClass (g : EGraph E U) (f : Nat → KnownBits 64) (c : Nat) : KnownBits 64 :=
  (List.range g.nodes.size).foldl
    (fun acc m => if g.find m = g.find c then acc.refineAnd (nodeFacts f (g.nodeOf m)) else acc)
    (f c)

theorem refineClass_sound (g : EGraph E U) (M : WordModel) (sat : M.Satisfies E U)
    {f : Nat → KnownBits 64} (sound : FactsSound g M f) : FactsSound g M (refineClass g f) := by
  intro c ρ
  unfold refineClass
  generalize List.range g.nodes.size = ms
  have start := sound c ρ
  generalize f c = acc at start ⊢
  induction ms generalizing acc with
  | nil => exact start
  | cons m rest ih =>
    rw [List.foldl_cons]
    apply ih
    split
    · rename_i same
      have member := nodeFacts_sound g M sound m ρ
      rw [ConvRelIn.den_eq M sat (g.conv_of_find_eq same) ρ] at member
      exact (matchesKnownBits_refineAnd _ _ _).mpr ⟨start, member⟩
    · exact start

/-- Keep the materialized array across lookups, including under partial
application. A functional table can recompute earlier rounds at each read. -/
@[expose] def factRows (n : Nat) (f : Nat → KnownBits 64) : Array (KnownBits 64) :=
  ((List.range n).map f).toArray

@[expose] def factAt (rows : Array (KnownBits 64)) (i : Nat) : KnownBits 64 :=
  (rows[i]?).getD (.top 64)

@[expose] def tabulate (n : Nat) (f : Nat → KnownBits 64) : Nat → KnownBits 64 :=
  factAt (factRows n f)

theorem tabulate_sound (g : EGraph E U) (M : WordModel) (n : Nat) {f : Nat → KnownBits 64}
    (sound : FactsSound g M f) : FactsSound g M (tabulate n f) := by
  intro i ρ
  unfold tabulate factAt factRows
  rw [List.getElem?_toArray, List.getElem?_map]
  cases h : (List.range n)[i]? with
  | none => exact matchesKnownBits_top _
  | some j =>
    have at_j := List.getElem?_eq_some_iff.mp h
    obtain ⟨lt, eq⟩ := at_j
    rw [List.getElem_range] at eq
    subst eq
    exact sound i ρ

/-- Each iteration builds exactly one array using the completed previous
round. In particular fan-out never recursively re-runs a child analysis. -/
@[expose] def classFactsRows (g : EGraph E U) : Nat → Array (KnownBits 64)
  | 0 => #[]
  | rounds + 1 => factRows g.nodes.size (refineClass g (factAt (classFactsRows g rounds)))

@[expose] def classFactsTable (g : EGraph E U) (rounds : Nat) : Nat → KnownBits 64 :=
  factAt (classFactsRows g rounds)

theorem classFactsTable_sound (g : EGraph E U) (M : WordModel) (sat : M.Satisfies E U) :
    (rounds : Nat) → FactsSound g M (classFactsTable g rounds)
  | 0 => by
    intro i ρ
    simp only [classFactsTable, classFactsRows, factAt, Array.getElem?_empty, Option.getD_none]
    exact matchesKnownBits_top _
  | rounds + 1 =>
    tabulate_sound g M _ (refineClass_sound g M sat (classFactsTable_sound g M sat rounds))

@[expose] def classFacts (g : EGraph E U) (rounds c : Nat) : KnownBits 64 :=
  classFactsTable g rounds c

/-- In every model of the environment, under every assignment, the value of
an identifier satisfies the facts of its class, after any number of rounds. -/
theorem classFacts_sound (g : EGraph E U) (M : WordModel) (sat : M.Satisfies E U)
    (rounds c : Nat) (ρ : Nat → UInt64) :
    MatchesKnownBits (classFacts g rounds c) (M.den (g.termOf c) ρ).toBitVec :=
  classFactsTable_sound g M sat rounds c ρ

/-- The facts of a class contain the value of each of its closed members. -/
theorem classFacts_contains_closed (g : EGraph E U) (model : HasWordModel E U)
    {rounds c m fuel : Nat} {v : UInt64} (same : g.find m = g.find c)
    (closed : evalPrim64 fuel (g.termOf m) = some v) :
    MatchesKnownBits (classFacts g rounds c) v.toBitVec := by
  obtain ⟨M, sat⟩ := model
  have h := classFacts_sound g M sat rounds c (fun _ => 0)
  rw [← ConvRelIn.den_eq M sat (g.conv_of_find_eq same) (fun _ => 0),
    evalPrim64_den M (fun _ => 0) fuel _ closed] at h
  exact h

/-- A bank over a satisfiable environment never holds contradictory facts. -/
theorem classFacts_consistent (g : EGraph E U) (model : HasWordModel E U) (rounds c : Nat) :
    (classFacts g rounds c).hasConflict = false := by
  obtain ⟨M, sat⟩ := model
  exact matchesKnownBits_noConflict (classFacts_sound g M sat rounds c (fun _ => 0))

end Aurora.Rewrite.EqSat
end
