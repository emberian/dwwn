module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Lithium.ZkBook.R1Constraints
public import Aurora.Core.JudgeSpec.ArenaTape

/-! # A derivation tape as rank-one rows

The rule table and the ground arena are public. So is a list of rule
instances: a rule, its bindings and the handles its premises and conclusion
match. The receiver checks each instance once, outside the circuit. Private
are the instances a derivation uses, their order, and which earlier steps
discharge their premises.

`deriv_sound` says that satisfied rows decode to a tape the kernel's
`checkArenaDerivTape` accepts, with the public target as its conclusion. The
reflective budget is checked publicly against the worst case, the number of
steps times the largest cost of one step, so that the actual cost stays
private.
-/

set_option autoImplicit false

public section

namespace Aurora.Lithium.ZkCircuit

open Aurora.Core.Judge
open Aurora.Exec.FieldsSoA
open Aurora.Proof.ProvableCircuit

/-! ## Public rule instances -/

structure RuleInst where
  ruleIdx : Nat
  bindings : HandleSubst
  prems : List Nat
  concl : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Premise patterns against ground handles, position by position. -/
@[expose] def premsMatch (G : GroundArena) (σ : HandleSubst) : List SchemaTerm → List Nat → Bool
  | [], [] => true
  | s :: ss, h :: hs => matchSchemaHandle G σ s h && premsMatch G σ ss hs
  | _, _ => false

/-- Public data of the derivation. `stepCost` bounds the cost of one step. -/
structure DerivShape where
  ground : GroundArena
  rules : List RuleSchema
  trust : ExecModel
  insts : List RuleInst
  stepCost : Nat
  budget : Nat
  target : Nat
  steps : Nat

namespace DerivShape

variable (S : DerivShape)

/-- The receiver's check of one instance. -/
@[expose] def instOk (i : RuleInst) : Bool :=
  match nthStep? S.rules i.ruleIdx with
  | none => false
  | some rule =>
    rule.minTrust.le S.trust && decide (rule.lobStepCost ≤ S.stepCost) &&
    decide (i.prems.length ≤ 3) && premsMatch S.ground i.bindings rule.premises i.prems &&
    matchSchemaHandle S.ground i.bindings rule.conclusion i.concl &&
    (i.concl :: i.prems).all (fun h => decide (h + 1 < UInt64.size))

/-- The receiver's check of the public part. -/
@[expose] def publicOk : Bool :=
  groundArenaWellFormed S.ground && S.insts.all S.instOk &&
  decide (0 < S.steps ∧ S.steps * S.stepCost ≤ S.budget ∧ S.steps + 1 ≤ UInt64.size ∧
    S.insts.length ≤ UInt64.size ∧ S.target + 1 < UInt64.size)

abbrev R : Nat := S.insts.length

@[expose] def stepW : Nat := S.R + 1 + 3 * (S.steps + 2) + 3 * S.steps
@[expose] def wires : Nat := S.steps + S.steps * S.stepW

/-- Conclusion of step `s`, shifted by one. Zero marks an absent premise. -/
@[expose] def cw (o s : Nat) : Nat := o + s
@[expose] def is (o s k : Nat) : Nat := o + S.steps + s * S.stepW + k
@[expose] def ix (o s : Nat) : Nat := o + S.steps + s * S.stepW + S.R
@[expose] def es (o s j k : Nat) : Nat :=
  o + S.steps + s * S.stepW + S.R + 1 + j * (S.steps + 2) + k
@[expose] def ex (o s j : Nat) : Nat :=
  o + S.steps + s * S.stepW + S.R + 1 + j * (S.steps + 2) + (S.steps + 1)
@[expose] def et (o s j k : Nat) : Nat :=
  o + S.steps + s * S.stepW + S.R + 1 + 3 * (S.steps + 2) + j * S.steps + k

@[expose] def inst (k : Nat) : RuleInst := S.insts.getD k default

/-- Premise `j` of an instance as a table constant. -/
@[expose] def premCode (i : RuleInst) (j : Nat) : W :=
  embNat (if j < i.prems.length then i.prems.getD j 0 + 1 else 0)

@[expose] def stepRows (o s : Nat) : List (GateRow W) :=
  onehotRows (S.is o s) S.R (S.ix o s) ++
  [zeroRow (.add (.wire (cw o s))
    (.block S.R (fun k => (S.is o s k, embNat ((S.inst k).concl + 1)))))] ++
  (List.range 3).flatMap (fun j => onehotRows (S.es o s j) (1 + s) (S.ex o s j)) ++
  (List.range 3).flatMap (fun j => prodRows (fun k => S.es o s j (1 + k)) (S.et o s j) s
    (fun k => .wire (cw o k))) ++
  (List.range 3).map (fun j => zeroRow
    (.add (mixedA (S.es o s j) (S.et o s j) (fun _ => embNat 0) 1 s)
      (.block S.R (fun k => (S.is o s k, premCode (S.inst k) j)))))

@[expose] def rows (o : Nat) : List (GateRow W) :=
  (List.range S.steps).flatMap (S.stepRows o) ++
  [zeroRow (.add (.wire (cw o (S.steps - 1))) (.const (embNat (S.target + 1))))]

/-! ## Decoding -/

section Decode

variable (o : Nat) (w : Array W)

/-- The instance step `s` uses. -/
@[expose] def used (s : Nat) : RuleInst := S.inst (idxOf (wv w (S.ix o s)))

@[expose] def entryAt (s : Nat) : DerivTapeEntry :=
  ⟨(S.used o w s).ruleIdx, (S.used o w s).bindings,
    (List.range (S.used o w s).prems.length).map (fun j => idxOf (wv w (S.ex o s j)) - 1),
    (S.used o w s).concl⟩

/-- The derivation tape the private wires encode. -/
@[expose] def tape : Array DerivTapeEntry := ((List.range S.steps).map (S.entryAt o w)).toArray

end Decode

end DerivShape

/-! ## Soundness -/

private theorem table_get {α : Type} (f : Nat → α) {n i : Nat} (h : i < n) :
    ((List.range n).map f).toArray[i]? = some (f i) := by
  rw [List.getElem?_toArray, List.getElem?_map, List.getElem?_range h, Option.map_some]

private theorem prems_found (G : GroundArena) (σ : HandleSubst) (verified : Array Nat) :
    ∀ (ss : List SchemaTerm) (hs : List Nat) (ix : Nat → Nat),
      premsMatch G σ ss hs = true →
      (∀ j < hs.length, verified[ix j]? = some (hs.getD j 0)) →
      checkArenaDerivPrems G σ verified ss ((List.range hs.length).map ix) = true
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, m, _ => by cases m
  | _ :: _, [], _, m, _ => by cases m
  | s :: ss, h :: hs, ix, m, found => by
    simp only [premsMatch, Bool.and_eq_true] at m
    have first := found 0 (Nat.succ_pos _)
    have rest := prems_found G σ verified ss hs (fun j => ix (j+1)) m.2
      (fun j hj => found (j+1) (Nat.succ_lt_succ hj))
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [checkArenaDerivPrems, first, List.getD_cons_zero, m.1, Bool.true_and]
    exact rest

section Sound

variable {S : DerivShape} {o : Nat} {p w : Array W}

private theorem hot {ix : Nat → Nat} {n x : Nat} (cap : n ≤ UInt64.size)
    (h : ∀ g ∈ onehotRows ix n x, Holds p w g) : OneHot w ix n x (idxOf (wv w x)) := by
  obtain ⟨j, hj⟩ := onehot_sound cap h
  have e : idxOf (wv w x) = j := by
    rw [hj.2.1]
    exact idxOf_embNat (Nat.lt_of_lt_of_le hj.1 cap)
  rw [e]
  exact hj

private theorem inst_mem {k : Nat} (h : k < S.R) : S.inst k ∈ S.insts := by
  rw [DerivShape.inst, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
  exact List.getElem_mem h

/-- One satisfied step: its instance passed the public check, its conclusion
wire carries that instance's conclusion, and each premise names an earlier
step with the required conclusion. -/
theorem deriv_step (ok : S.publicOk = true) {s : Nat} (hs : s < S.steps)
    (prior : ∀ k < s, wv w (DerivShape.cw o k) = embNat ((S.used o w k).concl + 1))
    (bounds : ∀ k < s, (S.used o w k).concl + 1 < UInt64.size)
    (h : ∀ g ∈ S.stepRows o s, Holds p w g) :
    S.instOk (S.used o w s) = true ∧
    wv w (DerivShape.cw o s) = embNat ((S.used o w s).concl + 1) ∧
    ∀ j < (S.used o w s).prems.length, idxOf (wv w (S.ex o s j)) - 1 < s ∧
      (S.used o w (idxOf (wv w (S.ex o s j)) - 1)).concl = (S.used o w s).prems.getD j 0 := by
  simp only [DerivShape.publicOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨_, insts⟩, _, _, capS, capR, _⟩ := ok
  simp only [DerivShape.stepRows, List.forall_mem_append, forall_famL, forall_fam] at h
  obtain ⟨⟨⟨⟨pick, concl⟩, ents⟩, prods⟩, prems⟩ := h
  have H := hot capR pick
  have good : S.instOk (S.used o w s) = true := insts _ (inst_mem H.1)
  have r := (holds_zeroRow _ p w).mp (concl _ (List.mem_singleton.mpr rfl))
  rw [Aff.val_add, Aff.val_wire, onehot_lookup H (fun k => embNat ((S.inst k).concl + 1))] at r
  refine ⟨good, add_eq_zero r, ?_⟩
  have shape := good
  unfold DerivShape.instOk at shape
  split at shape
  · cases shape
  · simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at shape
    obtain ⟨⟨⟨⟨⟨_, _⟩, three⟩, _⟩, _⟩, small⟩ := shape
    intro j hj
    have hj3 : j < 3 := by omega
    have E := hot (Nat.le_trans (by omega) capS) (ents j hj3)
    have q := (holds_zeroRow _ p w).mp (prems j hj3)
    rw [Aff.val_add, mixed_lookup (c := fun _ => embNat 0)
        (v := fun k => (Aff.wire (DerivShape.cw o k)).val w) E (prodRows_iff.mp (prods j hj3)),
      onehot_lookup H (fun k => DerivShape.premCode (S.inst k) j)] at q
    have want : DerivShape.premCode (S.used o w s) j =
        embNat ((S.used o w s).prems.getD j 0 + 1) := by
      rw [DerivShape.premCode, ite_eq_left hj]
    have mem : (S.used o w s).prems.getD j 0 ∈ (S.used o w s).prems := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
      exact List.getElem_mem hj
    have lim := small _ (List.mem_cons_of_mem _ mem)
    have e := (add_eq_zero q).trans want
    by_cases z : idxOf (wv w (S.ex o s j)) < 1
    · rw [ite_eq_left z] at e
      have bad := embNat_inj (show 0 < UInt64.size by decide) lim e
      omega
    · have lt : idxOf (wv w (S.ex o s j)) - 1 < s := by
        have := E.1
        omega
      rw [ite_eq_right z, Aff.val_wire, prior _ lt] at e
      exact ⟨lt, Nat.succ.inj (embNat_inj (bounds _ lt) lim e)⟩

private theorem all_steps (ok : S.publicOk = true)
    (h : ∀ s < S.steps, ∀ g ∈ S.stepRows o s, Holds p w g) :
    ∀ s < S.steps, wv w (DerivShape.cw o s) = embNat ((S.used o w s).concl + 1) ∧
      (S.used o w s).concl + 1 < UInt64.size := by
  intro s
  induction s using Nat.strongRecOn with
  | _ s ih =>
    intro hs
    obtain ⟨good, word, _⟩ := deriv_step ok hs
      (fun k hk => (ih k hk (Nat.lt_trans hk hs)).1)
      (fun k hk => (ih k hk (Nat.lt_trans hk hs)).2) (h s hs)
    refine ⟨word, ?_⟩
    unfold DerivShape.instOk at good
    split at good
    · cases good
    · simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at good
      exact good.2 _ List.mem_cons_self

/-- **Satisfied derivation rows are an accepted derivation tape** for the
public ground arena, rule table, trust level and budget. -/
theorem deriv_sound (S : DerivShape) (o : Nat) (p w : Array W) (ok : S.publicOk = true)
    (h : ∀ g ∈ S.rows o, Holds p w g) :
    checkArenaDerivTape S.ground S.rules S.trust S.budget (S.tape o w) = some S.target := by
  rw [DerivShape.rows, List.forall_mem_append, forall_famL] at h
  obtain ⟨steps, last⟩ := h
  have all := all_steps ok steps
  have pub := ok
  simp only [DerivShape.publicOk, Bool.and_eq_true, decide_eq_true_eq] at pub
  obtain ⟨⟨wf, _⟩, pos, cost, _, _, tcap⟩ := pub
  have size : (S.tape o w).size = S.steps := by
    rw [DerivShape.tape, List.size_toArray, List.length_map, List.length_range]
  have run : ∀ (n s lob : Nat), s + n = S.steps → n * S.stepCost ≤ lob →
      runArenaDerivLoop S.ground S.rules S.trust (S.tape o w) n lob
        ((List.range s).map (fun k => (S.used o w k).concl)).toArray =
      some ((List.range S.steps).map (fun k => (S.used o w k).concl)).toArray := by
    intro n
    induction n with
    | zero => intro s lob e _; rw [runArenaDerivLoop, ← e, Nat.add_zero]
    | succ n ih =>
      intro s lob e enough
      have hs : s < S.steps := by omega
      have at_ : S.steps - (n + 1) = s := by omega
      obtain ⟨good, _, prems⟩ := deriv_step ok hs (fun k hk => (all k (by omega)).1)
        (fun k hk => (all k (by omega)).2) (steps s hs)
      have entry : (S.tape o w)[s]? = some (S.entryAt o w s) := table_get _ hs
      rw [runArenaDerivLoop, size, at_]
      simp only [entry]
      unfold DerivShape.instOk at good
      split at good
      · cases good
      · rename_i rule hrule
        simp only [Bool.and_eq_true, decide_eq_true_eq] at good
        obtain ⟨⟨⟨⟨⟨trust, cheap⟩, _⟩, pm⟩, cm⟩, _⟩ := good
        rw [Nat.succ_mul] at enough
        have afford : rule.lobStepCost ≤ lob := by omega
        have found := prems_found S.ground (S.used o w s).bindings
          ((List.range s).map (fun k => (S.used o w k).concl)).toArray rule.premises
          (S.used o w s).prems (fun j => idxOf (wv w (S.ex o s j)) - 1) pm
          (fun j hj => by
            obtain ⟨lt, eq⟩ := prems j hj
            rw [table_get _ lt, eq])
        have accepted : checkArenaDerivStep S.ground S.rules S.trust
            ((List.range s).map (fun k => (S.used o w k).concl)).toArray lob (S.entryAt o w s) =
            some ((S.used o w s).concl, lob - rule.lobStepCost) := by
          simp only [checkArenaDerivStep, DerivShape.entryAt, hrule, trust, afford, found, cm,
            decide_true, Bool.and_self, ↓reduceIte]
        have pushed : ((List.range s).map (fun k => (S.used o w k).concl)).toArray.push
            (S.used o w s).concl =
            ((List.range (s+1)).map (fun k => (S.used o w k).concl)).toArray := by
          rw [List.push_toArray, List.range_succ, List.map_append, List.map_cons, List.map_nil]
        simp only [accepted, pushed]
        exact ih (s+1) _ (by omega) (by omega)
  have final : (S.used o w (S.steps - 1)).concl = S.target := by
    have z := (holds_zeroRow _ p w).mp (last _ (List.mem_singleton.mpr rfl))
    obtain ⟨word, lim⟩ := all (S.steps - 1) (by omega)
    rw [Aff.val_add, Aff.val_wire, Aff.val_const, word] at z
    exact Nat.succ.inj (embNat_inj lim tcap (add_eq_zero z))
  have whole := run S.steps 0 S.budget (Nat.zero_add _) cost
  unfold checkArenaDerivTape
  rw [wf, ite_eq_left rfl, size]
  have start : ((List.range 0).map (fun k => (S.used o w k).concl)).toArray = #[] := rfl
  rw [start] at whole
  rw [whole]
  show ((List.range S.steps).map (fun k => (S.used o w k).concl)).toArray.back? = some S.target
  rw [Array.back?, List.size_toArray, List.length_map, List.length_range,
    table_get _ (show S.steps - 1 < S.steps by omega), final]

end Sound

end Aurora.Lithium.ZkCircuit
end
