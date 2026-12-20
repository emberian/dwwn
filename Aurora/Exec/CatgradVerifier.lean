module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/
public import Aurora.Exec.CatgradOpticPullback

set_option autoImplicit false

public section
namespace Aurora.Exec.OpenHypergraph

open Aurora.Prelude Aurora.Core.Syntax Aurora.Exec.FieldsSoA

variable {R : Type}

private theorem consumerDemand_ne_zero (g : DiffGraph UInt64) (i : Nat) (offs : Array Nat)
    (n : Nat) : consumerDemand g i offs n ≠ .zero := by
  induction n with
  | zero => intro h; contradiction
  | succ n ih =>
    rw [consumerDemand]
    split
    · cases g.x[n]? with
      | none => intro h; contradiction
      | some op =>
        cases op with
        | copy k =>
          simp only [spiderDemand]
          split
          · intro h; contradiction
          · split <;> intro h <;> contradiction
        | const | scale | add | mul | matVec => intro h; contradiction
    · exact ih

/-- Weakening is exact at the contract boundary. An in-bounds wire can be
erased precisely when neither a gate nor the output boundary reads it. -/
theorem contract_zero_grade_iff (g : DiffGraph UInt64) (i : Nat)
    (ok : auroraOpenHypergraphCsrContract.monogamousHypergraphOk g = true)
    (hi : i < g.w.size) :
    auroraOpenHypergraphCsrContract.wireFipGrade g i = .zero ↔
      i ∉ (wireReaders g).toList := by
  change monogamousHypergraphOk g = true at ok
  change wireFipGrade g i = .zero ↔ _
  obtain ⟨hr, hw⟩ := monogamous_incidence g ok i
  have hv : hgValid g = true := (Bool.and_eq_true_iff.mp ok).1
  simp only [wireFipGrade, hv, linearIncidence, decide_eq_true hi, decide_eq_true hr,
    decide_eq_true hw, Bool.and_self, ite_true, beq_iff_eq, List.count_eq_zero]
  split
  · rename_i hn
    exact iff_of_true rfl hn
  · rename_i hn
    exact iff_of_false (consumerDemand_ne_zero _ _ _ _) hn

/-- Bind the polynomial gate semantics to the consuming SSA store. The scheduler
checks the returned arity against the number of target ports before committing. -/
@[expose] def runGateSsa (C : CommRingModel R) (op : DiffHgOp R) (xs : Array R) :
    Option (Array R) :=
  if xs.size == hgInputs op && validPayload op then some (gate C op xs.toList).toArray
  else none

theorem evalDiffSsaMimd_eq_seq (C : CommRingModel R) (tile : Nat)
    (g : DiffGraph R) (x : Array R) (ht : 0 < tile) :
    evalSsaMimd (runGateSsa C) tile g x = evalSsaSeq (runGateSsa C) g x :=
  evalSsaMimd_eq_evalSsaSeq _ tile g x ht

/-- On every read port a successful execution agrees with *any* solution of
the original equations. The port permutation accounts for drops, and makes
the assertion independent of values assigned to isolated scratch slots. -/
private theorem original_agrees (C : CommRingModel R) (g : DiffGraph R) (x : Array R)
    (v u : Nat → R) (hv : evalWires C g x = some v) (hb : portBalance g = true)
    (hi : g.s.table.toList.map u = x.toList)
    (he : ∀ e ∈ hgEdges g, satisfied C u e) (w : Nat) (hw : w ∈ readers g) :
    v w = u w := by
  unfold evalWires solveGraph at hv
  obtain ⟨order, _, h⟩ := Option.bind_eq_some_iff.mp hv
  have hw' : w ∈ writers g :=
    (portBalance_perm g hb).mem_iff.mpr (List.mem_append_left _ hw)
  refine solveHg_unique _ _ _ _ _ _ order v u h hi ?_ w ?_
  · intro e hm
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hm
    exact he a ha
  · simpa only [writers, List.flatMap_map, Function.comp_def] using hw'

/-- Compiling the forward leg preserves the entire output vector and appends
exactly the original multiplication inputs, in CSR order. This relates two
executions with possibly different wire counts, gate counts and schedules. -/
theorem optic_forward_eq (C : CommRingModel R) (g : DiffGraph R)
    (opt : CompiledOptic Unit R) (x y fwdOut : Array R)
    (hc : compileOptic C g = some opt) (hy : evalHg C g x = some y)
    (hf : evalHg C opt.fwd x = some fwdOut) :
    ∃ v, evalWires C g x = some v ∧
      fwdOut.toList = y.toList ++ (residualSources g).map v ∧
      opt.residualCount = (residualSources g).length := by
  obtain ⟨rfl, hb, _⟩ := compileOptic_spec C g opt hc
  obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp hy
  obtain ⟨u, hi, ho, he⟩ := evalHg_sound C (forwardGraph g) x fwdOut hf
  obtain ⟨hs, hr⟩ := forwardGraph_sound C g u he
  have src : (forwardGraph g).s.table.toList = g.s.table.toList := by
    unfold forwardGraph
    split <;> rfl
  rw [src] at hi
  have agree := original_agrees C g x v u hv hb hi hs
  refine ⟨v, hv, ?_, List.length_map (resId g.w.size)⟩
  rw [← ho, forwardGraph_outputs, List.map_append, List.toList_toArray]
  refine congr (congrArg (fun a : List R => (a ++ ·) : List R → List R → List R) ?_) ?_
  · exact List.map_congr_left fun w hw => (agree w (List.mem_append_left _ hw)).symm
  · rw [residualPorts, List.map_map]
    apply List.map_congr_left
    intro w hw
    refine (hr w hw).trans (agree w ?_).symm
    obtain ⟨e, he, hw⟩ := List.mem_flatMap.mp hw
    apply List.mem_append_right
    refine List.mem_flatMap.mpr ⟨e, he, ?_⟩
    unfold savedSources at hw
    split at hw <;> first | exact hw | contradiction

/-- Pull a verifier's output weights back to the original input boundary.
The verifier needs neither a primal input nor an intermediate wire assignment.
In particular, a constant gate is rejected even though its derivative is free. -/
@[expose] def gkrPullback? (C : CommRingModel R) (g : DiffGraph R) (q : Array R) :
    Option (Array R) :=
  if g.x.all homogeneousGate then (compileOptic C g).bind fun opt => evalHg C opt.rev q
  else none

/-- The successful verifier call certifies the pairing with *every* evaluation
of the circuit. The residual count refers to the actual compiler result. -/
theorem gkrPullback_sound (C : CommRingModel R) (g : DiffGraph R) (x q y grad : Array R)
    (hp : gkrPullback? C g q = some grad)
    (hy : evalHg C g x = some y) (hq : q.size = y.size) :
    (∃ opt, compileOptic C g = some opt ∧ opt.residualCount = 0) ∧
    grad.size = x.size ∧ hgDot C q.toList y.toList = hgDot C grad.toList x.toList := by
  unfold gkrPullback? at hp
  split at hp
  · rename_i ha
    obtain ⟨opt, hc, hr⟩ := Option.bind_eq_some_iff.mp hp
    have hom : ∀ op ∈ g.x.toList, homogeneousGate op = true :=
      fun op h => Array.all_eq_true_iff_forall_mem.mp ha op (Array.mem_def.mpr h)
    obtain ⟨hz, h⟩ := gkrLinearHypergraph_pullback_sound C g opt x q y grad hom hc hy hq hr
    exact ⟨⟨opt, hc, hz⟩, h⟩
  · contradiction

theorem gf192_gkrPullback_sound (g : DiffGraph GF192Word) (x q y grad : Array GF192Word)
    (hp : gkrPullback? gf192RingModel g q = some grad)
    (hy : evalHg gf192RingModel g x = some y) (hq : q.size = y.size) :
    (∃ opt, compileOptic gf192RingModel g = some opt ∧ opt.residualCount = 0) ∧
    grad.size = x.size ∧
    hgDot gf192RingModel q.toList y.toList = hgDot gf192RingModel grad.toList x.toList :=
  gkrPullback_sound gf192RingModel g x q y grad hp hy hq

theorem fp61_gkrPullback_sound (g : DiffGraph Fp61) (x q y grad : Array Fp61)
    (hp : gkrPullback? Fp61.ringModel g q = some grad)
    (hy : evalHg Fp61.ringModel g x = some y) (hq : q.size = y.size) :
    (∃ opt, compileOptic Fp61.ringModel g = some opt ∧ opt.residualCount = 0) ∧
    grad.size = x.size ∧
    hgDot Fp61.ringModel q.toList y.toList = hgDot Fp61.ringModel grad.toList x.toList :=
  gkrPullback_sound Fp61.ringModel g x q y grad hp hy hq

end Aurora.Exec.OpenHypergraph
end
