module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

import all Aurora.Core.ABTAndCAM.Kernel
import all Aurora.Core.ABTAndCAM.Summary
public import Aurora.MicroKernel.AurmGoal

/-!
# A grounded bundle environment has a word model

A tape that uses the ring normalizer is accepted only if `envGrounded` holds:
every definition the tape could unfold bottoms out. Here that check is
connected to the model. If it accepts, and definition bodies are closed as
the decoder requires, the bundle's environment is `Judge.Grounded`, so it has
a word model, and conversion under it relates no two distinct literals.
-/

public section

-- Keep generated case dispatch independent of the bit-mask library.
set_option backward.match.sparseCases false

namespace Aurora.MicroKernel.AuroracMicro

open Aurora.Core
open Aurora.Core.ABT
open Aurora.Core.Judge
open Aurora.Proof.PresSquares

/-! ## Closed bodies -/

private theorem ofNode_scope (op : KernelOp) (cs : List (Nat × CamSummary64)) :
    (CamSummary64.ofNode op cs).looseB = (CamSummary64.foldChildSummaries cs).1 ∧
    (CamSummary64.ofNode op cs).maxLooseBVar = (CamSummary64.foldChildSummaries cs).2.1 := by
  unfold CamSummary64.ofNode
  generalize CamSummary64.foldChildSummaries cs = R
  obtain ⟨a, b, c, d, e⟩ := R
  exact ⟨rfl, rfl⟩

private theorem fold_cons_scope (k : Nat) (cs : CamSummary64) (rest : List (Nat × CamSummary64)) :
    (CamSummary64.foldChildSummaries ((k, cs) :: rest)).1 =
      ((CamSummary64.liftBinderScope k cs).1 || (CamSummary64.foldChildSummaries rest).1) ∧
    (CamSummary64.foldChildSummaries ((k, cs) :: rest)).2.1 =
      (if (CamSummary64.liftBinderScope k cs).1 && (CamSummary64.foldChildSummaries rest).1 then
        CamSummary64.natMax (CamSummary64.liftBinderScope k cs).2
          (CamSummary64.foldChildSummaries rest).2.1
      else if (CamSummary64.liftBinderScope k cs).1 then (CamSummary64.liftBinderScope k cs).2
      else (CamSummary64.foldChildSummaries rest).2.1) := by
  rw [CamSummary64.foldChildSummaries]
  generalize CamSummary64.foldChildSummaries rest = R
  generalize CamSummary64.liftBinderScope k cs = L
  obtain ⟨a, b, c, d, e⟩ := R
  obtain ⟨x, y⟩ := L
  exact ⟨rfl, rfl⟩

private theorem lift_scope {k : Nat} {cs : CamSummary64}
    (h : (CamSummary64.liftBinderScope k cs).1 = true) :
    cs.looseB = true ∧ k ≤ cs.maxLooseBVar ∧
      (CamSummary64.liftBinderScope k cs).2 = cs.maxLooseBVar - k := by
  unfold CamSummary64.liftBinderScope at h ⊢
  split
  · rename_i c
    simp only [Bool.and_eq_true, decide_eq_true_eq] at c
    exact ⟨c.1, c.2, rfl⟩
  · rename_i c
    rw [ite_eq_right c] at h
    cases h

mutual
  private theorem loose_lt : (t : ABT) → (summaryOf t).looseB = true →
      (summaryOf t).maxLooseBVar < freeBound t
    | .bvar i, _ => Nat.lt_succ_self i
    | .node op kids, h => by
      have s := ofNode_scope op (summaryKids kids)
      have hk : (CamSummary64.foldChildSummaries (summaryKids kids)).1 = true := s.1 ▸ h
      have lt := kidsLoose_lt kids hk
      change (CamSummary64.ofNode op (summaryKids kids)).maxLooseBVar < freeBoundKids kids
      rw [s.2]
      exact lt

  private theorem kidsLoose_lt : {ks : List Nat} → (K : ScopedKids ks) →
      (CamSummary64.foldChildSummaries (summaryKids K)).1 = true →
      (CamSummary64.foldChildSummaries (summaryKids K)).2.1 < freeBoundKids K
    | _, .nil, h => by cases h
    | _, .cons k b rest, h => by
      obtain ⟨e1, e2⟩ := fold_cons_scope k (summaryOf b) (summaryKids rest)
      have ihb := loose_lt b
      have ihr := kidsLoose_lt rest
      change (CamSummary64.foldChildSummaries ((k, summaryOf b) :: summaryKids rest)).1 = true at h
      change (CamSummary64.foldChildSummaries ((k, summaryOf b) :: summaryKids rest)).2.1 <
        max (freeBound b - k) (freeBoundKids rest)
      rw [e1] at h
      rw [e2]
      cases hc : (CamSummary64.liftBinderScope k (summaryOf b)).1 <;>
        cases hr : (CamSummary64.foldChildSummaries (summaryKids rest)).1
      · rw [hc, hr] at h
        cases h
      · have r := ihr hr
        simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        omega
      · obtain ⟨loose, le, eq⟩ := lift_scope hc
        have l := ihb loose
        simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte, eq]
        omega
      · obtain ⟨loose, le, eq⟩ := lift_scope hc
        have l := ihb loose
        have r := ihr hr
        simp only [Bool.and_self, ↓reduceIte, eq, CamSummary64.natMax]
        split <;> omega
end

/-- A term with no free variable is closed in the sense of its summary. -/
theorem looseB_of_freeBound {t : ABT} (h : freeBound t = 0) : (summaryOf t).looseB = false := by
  cases hl : (summaryOf t).looseB with
  | false => rfl
  | true =>
    have lt := loose_lt t hl
    omega

private def depthStep (ds : Array Nat) (d : Nat) (e : Nat × Nat) : Nat :=
  max d ((ds[e.2]?).getD (e.1 + 1) - e.1)

private def nodeDepth (ds : Array Nat) : AurmCamNode → Nat
  | .bvar i _ => i + 1
  | .opNode _ kids _ _ => kids.foldl (depthStep ds) 0

private theorem foldDepth_ge (ds : Array Nat) : ∀ (kids : List (Nat × Nat)) (d : Nat),
    d ≤ kids.foldl (depthStep ds) d
  | [], d => Nat.le_refl d
  | e :: rest, d => by
    rw [List.foldl_cons]
    exact Nat.le_trans (Nat.le_max_left _ _) (foldDepth_ge ds rest _)

private theorem KidsAt.depth {ts : Array ABT} {ds : Array Nat} {ks : List Nat}
    {kids : List (Nat × Nat)} {K : ScopedKids ks} (h : KidsAt ts ks kids K)
    (hp : ∀ e ∈ kids, ∀ t, ts[e.2]? = some t → freeBound t ≤ (ds[e.2]?).getD (e.1 + 1)) :
    ∀ d, freeBoundKids K ≤ kids.foldl (depthStep ds) d := by
  induction h with
  | nil => intro d; exact Nat.zero_le _
  | cons hk _ ih =>
    intro d
    rw [List.foldl_cons]
    simp only [freeBoundKids]
    have h1 := hp _ List.mem_cons_self _ hk
    have h2 := ih (fun e he => hp e (List.mem_cons_of_mem _ he))
    refine Nat.max_le.mpr ⟨?_, h2 _⟩
    refine Nat.le_trans ?_ (foldDepth_ge ds _ _)
    exact Nat.le_trans (Nat.sub_le_sub_right h1 _) (Nat.le_max_right _ _)

private theorem NodeAt.depth {ts : Array ABT} {ds : Array Nat} {nd : AurmCamNode} {t : ABT}
    (h : NodeAt ts nd t)
    (hp : ∀ e ∈ camKids nd, ∀ t, ts[e.2]? = some t → freeBound t ≤ (ds[e.2]?).getD (e.1 + 1)) :
    freeBound t ≤ nodeDepth ds nd := by
  cases h with
  | var i => exact Nat.le_refl _
  | hid i => simp [hiddenVar, freeBound, freeBoundKids, nodeDepth]
  | plain op hk => exact hk.depth hp 0
  | ext op kids w hid _ hk =>
    exact Nat.le_trans (Nat.le_of_eq (freeBoundKids_appendMarker _ _)) (hk.depth hp 0)

private theorem depth_fold_spec {nodes : Array AurmCamNode} {ts : Array ABT} (rb : Readback nodes ts)
    (f : Array Nat → AurmCamNode → Array Nat) (hf : ∀ ds nd, f ds nd = ds.push (nodeDepth ds nd)) :
    (nodes.foldl f #[]).size = nodes.size ∧
    ∀ (i d : Nat), (nodes.foldl f #[])[i]? = some d → ∃ t, ts[i]? = some t ∧ freeBound t ≤ d := by
  refine Array.foldl_induction (as := nodes)
    (fun n (acc : Array Nat) => acc.size = n ∧
      ∀ (i d : Nat), acc[i]? = some d → ∃ t, ts[i]? = some t ∧ freeBound t ≤ d)
    ⟨rfl, by intro i d h; simp at h⟩ ?_
  intro i acc ⟨hsz, hacc⟩
  rw [hf]
  refine ⟨by rw [Array.size_push, hsz], ?_⟩
  intro j d hj
  rw [Array.getElem?_push] at hj
  split at hj
  · rename_i heq
    cases Option.some.inj hj
    obtain ⟨t, ht, hn, hl⟩ := rb.node i.val nodes[i] (Array.getElem?_eq_getElem i.isLt)
    refine ⟨t, by rw [heq, hsz]; exact ht, hn.depth ?_⟩
    intro e he t' ht'
    have lt : e.2 < acc.size := by rw [hsz]; exact hl e he
    obtain ⟨t'', ht'', hb⟩ := hacc e.2 acc[e.2] (Array.getElem?_eq_getElem lt)
    cases Option.some.inj (ht''.symm.trans ht')
    rw [Array.getElem?_eq_getElem lt]
    exact hb
  · exact hacc j d hj

/-- The decoder's test on definition bodies means what it says: the term at
every body handle is closed. -/
theorem closedEnvBodies_spec {nodes : Array AurmCamNode} {ts : Array ABT} (rb : Readback nodes ts)
    {env : Array AurmEnvEntry} (h : closedEnvBodies nodes env = true) :
    ∀ e ∈ env.toList, ∀ t, ts[e.bodyH]? = some t → (summaryOf t).looseB = false := by
  intro e he t ht
  unfold closedEnvBodies at h
  split at h
  · rename_i empty
    rw [Array.isEmpty_iff.mp empty] at he
    cases he
  · dsimp only at h
    have hz := beq_iff_eq.mp (List.all_eq_true.mp h e he)
    have spec := fun f hf => (depth_fold_spec rb f hf).2 e.bodyH 0
    obtain ⟨t', ht', le⟩ := spec _ (by
      intro ds nd
      cases nd with
      | bvar i hid => rfl
      | opNode op kids w hid =>
        have hstep : (fun d (p : Nat × Nat) => match p with
            | (k, h) => max d ((ds[h]?.getD (k + 1)) - k)) = depthStep ds := by
          funext d ⟨k, h⟩
          rfl
        exact congrArg ds.push (congrFun (congrFun (congrArg List.foldl hstep) 0) kids)) hz
    cases Option.some.inj (ht'.symm.trans ht)
    exact looseB_of_freeBound (Nat.le_zero.mp le)

/-! ## The settling rounds -/

/-- The test `settledNodes` applies to a constant, as a predicate on symbols. -/
private def settledConst (env : Array AurmEnvEntry) (s : Array Bool) (sym : SymRef) : Bool :=
  match env.toList.findIdx? (fun e => e.symId == sym.id) with
  | none => true
  | some j => s[j]? == some true

private theorem constsAllKidsB_appendMarker (p : SymRef → Bool) (key : Nat) :
    {ks : List Nat} → (K : ScopedKids ks) →
      constsAllKidsB p (appendMarker key K) = constsAllKidsB p K
  | _, .nil => rfl
  | _, .cons k t K => by
    simp only [appendMarker, constsAllKidsB, constsAllKidsB_appendMarker p key K]

private theorem KidsAt.consts {ts : Array ABT} {p : SymRef → Bool} {ks : List Nat}
    {kids : List (Nat × Nat)} {K : ScopedKids ks} (h : KidsAt ts ks kids K)
    (hp : ∀ e ∈ kids, ∀ t, ts[e.2]? = some t → constsAllB p t = true) :
    constsAllKidsB p K = true := by
  induction h with
  | nil => rfl
  | cons hk _ ih =>
    simp only [constsAllKidsB, Bool.and_eq_true]
    exact ⟨hp _ List.mem_cons_self _ hk, ih (fun e he => hp e (List.mem_cons_of_mem _ he))⟩

private theorem NodeAt.consts {ts : Array ABT} {env : Array AurmEnvEntry} {s : Array Bool}
    {nd : AurmCamNode} {t : ABT} (h : NodeAt ts nd t)
    (ref : (match constRef env nd with
      | none => true
      | some j => s[j]? == some true) = true)
    (hp : ∀ e ∈ camKids nd, ∀ t, ts[e.2]? = some t → constsAllB (settledConst env s) t = true) :
    constsAllB (settledConst env s) t = true := by
  cases h with
  | var i => rfl
  | hid i => rfl
  | plain op hk =>
    simp only [constsAllB, Bool.and_eq_true]
    refine ⟨?_, hk.consts hp⟩
    cases op with
    | Const sym => simpa [constRef, settledConst] using ref
    | _ => rfl
  | ext op kids w hid _ hk =>
    change (true && constsAllKidsB (settledConst env s)
      (appendMarker (opaqueKey (.opNode op kids w hid)) _)) = true
    rw [Bool.true_and, constsAllKidsB_appendMarker]
    exact hk.consts hp

private theorem settledNodes_spec {nodes : Array AurmCamNode} {ts : Array ABT} (rb : Readback nodes ts)
    (env : Array AurmEnvEntry) (s : Array Bool) :
    (settledNodes nodes env s).size = nodes.size ∧
    ∀ (i : Nat), (settledNodes nodes env s)[i]? = some true →
      ∃ t, ts[i]? = some t ∧ constsAllB (settledConst env s) t = true := by
  unfold settledNodes
  refine Array.foldl_induction (as := nodes)
    (fun n (acc : Array Bool) => acc.size = n ∧
      ∀ (i : Nat), acc[i]? = some true → ∃ t, ts[i]? = some t ∧ constsAllB (settledConst env s) t = true)
    ⟨rfl, by intro i h; simp at h⟩ ?_
  intro i acc ⟨hsz, hacc⟩
  refine ⟨by rw [Array.size_push, hsz], ?_⟩
  intro j hj
  rw [Array.getElem?_push] at hj
  split at hj
  · rename_i heq
    have val := Option.some.inj hj
    simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at val
    obtain ⟨ref, kids⟩ := val
    obtain ⟨t, ht, hn, hl⟩ := rb.node i.val nodes[i] (Array.getElem?_eq_getElem i.isLt)
    refine ⟨t, by rw [heq, hsz]; exact ht, hn.consts ref ?_⟩
    intro e he t' ht'
    obtain ⟨t'', ht'', hc⟩ := hacc e.2 (kids e he)
    cases Option.some.inj (ht''.symm.trans ht')
    exact hc
  · exact hacc j hj

private theorem find_of_idx {α : Type} (p : α → Bool) : ∀ (l : List α) (j : Nat),
    l.findIdx? p = some j → l.find? p = l[j]? ∧ j < l.length
  | [], j, h => by simp at h
  | x :: l, j, h => by
    rw [List.findIdx?_cons] at h
    rw [List.find?_cons]
    cases hp : p x
    · simp only [hp, Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff] at h
      obtain ⟨i, hi, rfl⟩ := h
      obtain ⟨hf, lt⟩ := find_of_idx p l i hi
      exact ⟨by rw [List.getElem?_cons_succ]; exact hf, by rw [List.length_cons]; omega⟩
    · simp only [hp, ↓reduceIte, Option.some.injEq] at h
      subst h
      exact ⟨rfl, by rw [List.length_cons]; omega⟩

private theorem find_none_of_idx {α : Type} (p : α → Bool) (l : List α)
    (h : l.findIdx? p = none) : l.find? p = none :=
  List.find?_eq_none.mpr fun x hx => by simp [List.findIdx?_eq_none_iff.mp h x hx]

/-- Every entry marked settled that a symbol resolves to is not unfoldable or
settles within `r` rounds of the model's own definition. -/
private def SettledInv (env : Array AurmEnvEntry) (E : Judge.GlobalEnv) (U : UnfoldSet) (r : Nat)
    (s : Array Bool) : Prop :=
  ∀ (id j : Nat), env.toList.findIdx? (fun e => e.symId == id) = some j → s[j]? = some true →
    ((unfoldBody? E U id).isNone || settlesAt E U r id) = true

private theorem settledInv_step {nodes : Array AurmCamNode} {ts : Array ABT} (rb : Readback nodes ts)
    {env : Array AurmEnvEntry} {E : Judge.GlobalEnv} {U : UnfoldSet}
    (spec : ∀ id body, unfoldBody? E U id = some body →
      ∃ e, findEnvEntry env id = some e ∧ ts[e.bodyH]? = some body)
    (closed : ∀ e ∈ env.toList, ∀ t, ts[e.bodyH]? = some t → (summaryOf t).looseB = false)
    {r : Nat} {s : Array Bool} (inv : SettledInv env E U r s) :
    SettledInv env E U (r + 1) (settleRound nodes env s) := by
  intro id j hj hnew
  cases hb : unfoldBody? E U id with
  | none => rfl
  | some body =>
    obtain ⟨hfind, jlt⟩ := find_of_idx _ _ _ hj
    obtain ⟨e, he, hbody⟩ := spec id body hb
    have hej : env.toList[j]? = some e := hfind.symm.trans he
    have emem : e ∈ env.toList := List.mem_of_getElem? hej
    have inner : (fun s' : SymRef => (unfoldBody? E U s'.id).isNone || settlesAt E U r s'.id) =
        fun s' => (unfoldBody? E U s'.id).isNone || settlesAt E U r s'.id := rfl
    unfold settleRound at hnew
    dsimp only at hnew
    rw [List.getElem?_toArray, List.getElem?_map] at hnew
    obtain ⟨j', hrange, hval⟩ := Option.map_eq_some_iff.mp hnew
    obtain ⟨_, hjj⟩ := List.getElem?_eq_some_iff.mp hrange
    rw [List.getElem_range] at hjj
    subst hjj
    rw [Bool.or_eq_true] at hval
    rcases hval with old | fresh
    · have prior := inv id j hj (beq_iff_eq.mp old)
      rw [hb] at prior
      simp only [Option.isNone_some, Bool.false_or] at prior ⊢
      exact settlesAt_mono r id prior
    · have ej : env[j]? = some e := by
        rw [← Array.getElem?_toList]
        exact hej
      rw [ej] at fresh
      obtain ⟨t, ht, consts⟩ := (settledNodes_spec rb env s).2 e.bodyH (beq_iff_eq.mp fresh)
      cases Option.some.inj (ht.symm.trans hbody)
      simp only [Option.isNone_some, Bool.false_or]
      rw [settlesAt]
      simp only [hb, closed e emem body hbody, Bool.not_false, Bool.true_and]
      refine constsAllB_mono ?_ body consts
      intro sym hs
      unfold settledConst at hs
      split at hs
      · rename_i none
        cases hu : unfoldBody? E U sym.id with
        | none => rfl
        | some body' =>
          obtain ⟨e', he', _⟩ := spec sym.id body' hu
          rw [findEnvEntry, find_none_of_idx _ _ none] at he'
          cases he'
      · rename_i j' hj'
        exact inv sym.id j' hj' (beq_iff_eq.mp hs)

/-- The first pass marks a real unsealed definition. Its literal body is
closed, and marking it before the first pass violates the invariant. -/
private theorem settledInv_singleton_witness (w : UInt64) :
    let nodes : Array AurmCamNode := #[.opNode (.kernel (.Prim64 (.lit w))) [] 1 false]
    let env : Array AurmEnvEntry := #[⟨1, 0, false, false⟩]
    let E : Judge.GlobalEnv := fun i => if i = 1 then some (mkPrimLit w, false) else none
    let U : UnfoldSet := fun _ => false
    closedEnvBodies nodes env = true ∧ unfoldBody? E U 1 = some (mkPrimLit w) ∧
      settleRound nodes env #[false] = #[true] ∧ SettledInv env E U 1 #[true] ∧
      settlesAt E U 1 1 = true ∧ ¬ SettledInv env E U 0 #[true] := by
  intro nodes env E U
  have rb : Readback nodes #[mkPrimLit w] := lowerTerms_readback rfl
  have spec : ∀ id body, unfoldBody? E U id = some body →
      ∃ e, findEnvEntry env id = some e ∧ (#[mkPrimLit w])[e.bodyH]? = some body := by
    intro id body hb
    by_cases hi : id = 1
    · subst id
      change some (mkPrimLit w) = some body at hb
      cases Option.some.inj hb
      exact ⟨⟨1, 0, false, false⟩, rfl, rfl⟩
    · simp [unfoldBody?, E, hi] at hb
  have closed : closedEnvBodies nodes env = true := rfl
  have base : SettledInv env E U 0 #[false] := by
    intro _ j _ hj
    have h : true ∈ #[false] := Array.mem_iff_getElem?.mpr ⟨j, hj⟩
    simp at h
  have tick : settleRound nodes env #[false] = #[true] := rfl
  have inv := settledInv_step rb spec (closedEnvBodies_spec rb closed) base
  rw [tick] at inv
  refine ⟨closed, rfl, tick, inv, inv 1 0 rfl rfl, ?_⟩
  intro early
  exact Bool.false_ne_true (early 1 0 rfl rfl)

private theorem all_true {s : Array Bool} (h : s.toList.all id = true) {j : Nat} (lt : j < s.size) :
    s[j]? = some true := by
  rw [Array.getElem?_eq_getElem lt]
  exact congrArg some (List.all_eq_true.mp h s[j] (Array.getElem_mem_toList lt))

private theorem settleRound_size (nodes : Array AurmCamNode) (env : Array AurmEnvEntry)
    (s : Array Bool) : (settleRound nodes env s).size = env.size := by
  simp only [settleRound, List.size_toArray, List.length_map, List.length_range]

private theorem loop_settles {nodes : Array AurmCamNode} {ts : Array ABT} (rb : Readback nodes ts)
    {env : Array AurmEnvEntry} {E : Judge.GlobalEnv} {U : UnfoldSet}
    (spec : ∀ id body, unfoldBody? E U id = some body →
      ∃ e, findEnvEntry env id = some e ∧ ts[e.bodyH]? = some body)
    (closed : ∀ e ∈ env.toList, ∀ t, ts[e.bodyH]? = some t → (summaryOf t).looseB = false) :
    ∀ (fuel r : Nat) (s : Array Bool), SettledInv env E U r s → s.size = env.size →
      envGroundedLoop nodes env fuel s = true →
      ∃ (r' : Nat) (s' : Array Bool), SettledInv env E U r' s' ∧ s'.size = env.size ∧
        s'.toList.all id = true
  | 0, r, s, inv, size, h => ⟨r, s, inv, size, h⟩
  | fuel + 1, r, s, inv, size, h => by
    rw [envGroundedLoop] at h
    split at h
    · rename_i all
      exact ⟨r, s, inv, size, all⟩
    · dsimp only at h
      split at h
      · cases h
      · exact loop_settles rb spec closed fuel (r + 1) _ (settledInv_step rb spec closed inv)
          (settleRound_size nodes env s) h

/-- The check that guards ring steps gives the model's notion of a grounded
environment, for any environment whose unfoldable definitions are entries of
the list with closed bodies. -/
private theorem grounded_of_loop {nodes : Array AurmCamNode} {ts : Array ABT} (rb : Readback nodes ts)
    {env : Array AurmEnvEntry} {E : Judge.GlobalEnv} {U : UnfoldSet}
    (spec : ∀ id body, unfoldBody? E U id = some body →
      ∃ e, findEnvEntry env id = some e ∧ ts[e.bodyH]? = some body ∧
        (e.envSealed && !e.unfoldAllowed) = false)
    (closed : ∀ e ∈ env.toList, ∀ t, ts[e.bodyH]? = some t → (summaryOf t).looseB = false)
    (ok : envGrounded nodes env = true) : Grounded E U := by
  have spec' : ∀ id body, unfoldBody? E U id = some body →
      ∃ e, findEnvEntry env id = some e ∧ ts[e.bodyH]? = some body := fun id body h => by
    obtain ⟨e, he, hb, _⟩ := spec id body h
    exact ⟨e, he, hb⟩
  have base : SettledInv env E U 0
      (env.toList.map fun e => e.envSealed && !e.unfoldAllowed).toArray := by
    intro id j hj hs
    cases hb : unfoldBody? E U id with
    | none => rfl
    | some body =>
      obtain ⟨e, he, _, open_⟩ := spec id body hb
      obtain ⟨hfind, _⟩ := find_of_idx _ _ _ hj
      have hej : env.toList[j]? = some e := hfind.symm.trans he
      rw [List.getElem?_toArray, List.getElem?_map, hej, Option.map_some, open_] at hs
      cases hs
  obtain ⟨r, s, inv, size, all⟩ := loop_settles rb spec' closed (env.size + 1) 0 _ base
    (by simp only [List.size_toArray, List.length_map, Array.length_toList]) ok
  refine ⟨r, fun id body hb => ?_⟩
  obtain ⟨e, he, _⟩ := spec' id body hb
  cases hidx : env.toList.findIdx? (fun e => e.symId == id) with
  | none =>
    rw [findEnvEntry, find_none_of_idx _ _ hidx] at he
    cases he
  | some j =>
    obtain ⟨_, jlt⟩ := find_of_idx _ _ _ hidx
    have settled := inv id j hidx (all_true all (by rw [size]; simpa using jlt))
    rw [hb] at settled
    simpa only [Option.isNone_some, Bool.false_or] using settled

private theorem unfoldBody_bundle {b : AurmBundle} {a : CamArena} {ts : Array ABT}
    (ha : toCamArena? b.camNodes = some a) (hget : ∀ i, arenaGet? a i = ts[i]?) {id : Nat}
    {body : ABT} (h : unfoldBody? b.toGlobalEnv b.toUnfoldSet id = some body) :
    ∃ e, findEnvEntry b.envEntries id = some e ∧ ts[e.bodyH]? = some body ∧
      (e.envSealed && !e.unfoldAllowed) = false := by
  unfold unfoldBody? AurmBundle.toGlobalEnv AurmBundle.envAt AurmBundle.toUnfoldSet at h
  rw [ha] at h
  dsimp only [Bind.bind, Option.bind, Pure.pure] at h
  cases he : findEnvEntry b.envEntries id with
  | none => rw [he] at h; cases h
  | some e =>
    rw [he] at h
    dsimp only [Bind.bind, Option.bind, Pure.pure] at h
    cases ht : arenaGet? a e.bodyH with
    | none => rw [ht] at h; cases h
    | some t =>
      rw [ht] at h
      refine ⟨e, rfl, ?_⟩
      rw [← hget, ht]
      cases hs : e.envSealed <;> cases hu : e.unfoldAllowed <;>
        simp_all [Option.map, Option.getD]

/-- A bundle that passes the ring-step check has a grounded environment, when
its definition bodies are closed. Every decoded bundle has closed bodies. -/
theorem envGrounded_grounded {b : AurmBundle}
    (closed : closedEnvBodies b.camNodes b.envEntries = true)
    (ok : envGrounded b.camNodes b.envEntries = true) :
    Grounded b.toGlobalEnv b.toUnfoldSet := by
  cases ha : toCamArena? b.camNodes with
  | none =>
    refine ⟨0, fun id body hb => ?_⟩
    unfold unfoldBody? AurmBundle.toGlobalEnv at hb
    rw [ha] at hb
    cases hb
  | some a =>
    obtain ⟨ts, rb, _, hget⟩ := toCamArena?_readback ha
    exact grounded_of_loop rb (fun id body h => unfoldBody_bundle ha hget h)
      (closedEnvBodies_spec rb closed) ok

/-- A decoded bundle whose tape uses the ring normalizer and passes the
reflection policy has a grounded environment. -/
theorem ring_tape_grounded {flags : UInt8} {bytes : ByteArray} {b : AurmBundle}
    (hd : decodeAurmWithFlags flags bytes = some b) (policy : b.reflectionContextOk = true)
    (ring : b.hasPoly = true) : Grounded b.toGlobalEnv b.toUnfoldSet := by
  obtain ⟨_, _, closed⟩ := decodeAurm_wire hd
  apply envGrounded_grounded closed
  rw [AurmBundle.reflectionContextOk_eq] at policy
  rw [ring] at policy
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.all_eq_true] at policy
  unfold AurmBundle.hasPoly at ring
  obtain ⟨step, mem, isRing⟩ := List.any_eq_true.mp ring
  have checked := policy step mem
  cases step <;> first | cases isRing | skip
  simp only [reflectionStepOk, reflectionStepOkWith, Bool.and_eq_true] at checked
  exact checked.2

/-- An accepted tape that uses the ring normalizer never relates two distinct
literals: under the bundle's own definitions and unfolding policy, literals
that are convertible in any guard profile are equal. -/
theorem verifyAurmBundle_ring_lit_inj {bytes : ByteArray} (ok : verifyAurmBundle bytes = true) :
    ∃ b : AurmBundle, decodeAurm bytes = some b ∧
      (b.hasPoly = true → ∀ (G : ConvGuard) (v w : UInt64),
        ConvRelIn G b.toGlobalEnv b.toUnfoldSet (mkPrimLit v) (mkPrimLit w) → v = w) := by
  unfold verifyAurmBundle at ok
  cases hd : decodeAurm bytes with
  | none => rw [hd] at ok; cases ok
  | some b =>
    rw [hd] at ok
    simp only [verifyDecoded, Bool.and_eq_true] at ok
    refine ⟨b, rfl, fun ring G v w rel => ?_⟩
    exact convRelIn_lit_inj_of_grounded (ring_tape_grounded hd ok.1.1.1.1.1.1 ring) rel

end Aurora.MicroKernel.AuroracMicro

end
