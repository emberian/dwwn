module
public import Aurora.Rewrite.HypergraphFrame

/-! # Pulling a convex image together in the SSA schedule

The match and the complement use host indices. An unmatched edge in a gap
moves after the image if it can cross the remaining image and its required
predecessors. Otherwise it joins the predecessors. Each exchange checks the
declared ports, scalar rows and actual tangent program. The theorem preserves
the full assignments, including failure, with no presupposed successful run.
-/

set_option backward.match.sparseCases false
public section
namespace Aurora.Rewrite
open Aurora.Core.Syntax Aurora.Core.OpenHypergraph Dpo
variable {Sig : AlgSig}

namespace Grouping

/-- None of the writes of `f` can interfere with `e`. -/
@[expose] def avoids (e f : HEdge Sig) : Bool :=
  decide ((∀ i ∈ e.srcs ++ e.tgts, i ∉ f.tgts) ∧
    (∀ i ∈ edgeReads e, i ∉ edgeWrites f) ∧
    (∀ i ∈ edgeWrites e, i ∉ edgeWrites f) ∧
    (∀ s ∈ ss [e], s.src ∉ (ss [f]).map Slope.dst ∧ s.dst ∉ (ss [f]).map Slope.dst))

@[expose] def independent (e f : HEdge Sig) : Bool := avoids e f && avoids f e

private theorem failed {r : Sig.Regime} {v : RegimeAssign Sig r} {e : HEdge Sig}
    (h : step r v e = none) (w : RegimeAssign Sig r) : step r w e = none := by
  cases hr : rows e with
  | none => simp [step, hr]
  | some ys => simp [step, hr] at h

private theorem primal {e f : HEdge Sig} (ok : independent e f = true)
    (r : Sig.Regime) (v : RegimeAssign Sig r) :
    (step r v e).bind (fun a => step r a f) = (step r v f).bind (fun b => step r b e) := by
  simp only [independent, avoids, Bool.and_eq_true, decide_eq_true_eq] at ok
  cases he : step r v e with
  | none =>
    cases step r v f with
    | none => rfl
    | some b => exact (failed he b).symm
  | some a =>
    cases hf : step r v f with
    | none => exact failed hf a
    | some b =>
      obtain ⟨u,hu,eu⟩ := step_agree (v' := a) hf
        (fun i hi => (step_outside he (ok.2.2.1 i hi)).symm)
      obtain ⟨w,hw,ew⟩ := step_agree (v' := b) he
        (fun i hi => (step_outside hf (ok.1.2.1 i hi)).symm)
      change step r a f = step r b e
      rw [hu, hw]
      apply congrArg some
      funext i
      by_cases h : i ∈ edgeWrites e
      · exact (step_outside hu (ok.1.2.2.1 i h)).trans (ew i (.inr h))
      · exact (eu i (.inl (step_outside he h).symm)).symm.trans (step_outside hw h).symm

private theorem diff {e f : HEdge Sig} (ok : independent e f = true)
    (r : Sig.Regime) (v d : RegimeAssign Sig r) :
    tangent r [f] v (tangent r [e] v d) = tangent r [e] v (tangent r [f] v d) := by
  simp only [independent, avoids, Bool.and_eq_true, decide_eq_true_eq] at ok
  have same (a b : HEdge Sig)
      (h : ∀ s ∈ ss [a], s.src ∉ (ss [b]).map Slope.dst ∧ s.dst ∉ (ss [b]).map Slope.dst)
      (i : Nat) (hi : i ∉ (ss [b]).map Slope.dst) :
      tangent r [a] v (tangent r [b] v d) i = tangent r [a] v d i :=
    tangent_agree (fun _ _ _ _ => rfl)
      (fun s hs => ⟨tangent_outside v d (h s hs).1, tangent_outside v d (h s hs).2⟩)
      i (tangent_outside v d hi)
  funext i
  by_cases h : i ∈ (ss [e]).map Slope.dst
  · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp h
    have fresh := (ok.1.2.2.2 s hs).2
    exact (tangent_outside v _ fresh).trans (same e f ok.1.2.2.2 _ fresh).symm
  · exact (same f e ok.2.2.2.2 i h).trans (tangent_outside v _ h).symm

private def Same (a b : List (HEdge Sig)) : Prop :=
  ∀ (r : Sig.Regime) (v d : RegimeAssign Sig r),
    a.foldlM (step r) v = b.foldlM (step r) v ∧ tangent r a v d = tangent r b v d

private theorem trans {a b c : List (HEdge Sig)} (h : Same a b) (k : Same b c) :
    Same a c := fun r v d =>
  ⟨(h r v d).1.trans (k r v d).1, (h r v d).2.trans (k r v d).2⟩

private theorem cons {a b : List (HEdge Sig)} (e : HEdge Sig) (h : Same a b) :
    Same (e :: a) (e :: b) := by
  intro r v d
  constructor
  · rw [List.foldlM_cons, List.foldlM_cons]
    cases step r v e with
    | none => rfl
    | some u => exact (h r u d).1
  · change tangent r ([e] ++ a) v d = tangent r ([e] ++ b) v d
    rw [tangent_append, tangent_append]
    exact (h r v _).2

private theorem swap {e f : HEdge Sig} (ok : independent e f = true)
    (rest : List (HEdge Sig)) : Same (e :: f :: rest) (f :: e :: rest) := by
  intro r v d
  constructor
  · change ([e,f] ++ rest).foldlM (step r) v = ([f,e] ++ rest).foldlM (step r) v
    have h : [e,f].foldlM (step r) v = [f,e].foldlM (step r) v := by
      have one (a : HEdge Sig) (u : RegimeAssign Sig r) :
          [a].foldlM (step r) u = step r u a := by
        rw [List.foldlM_cons]
        cases step r u a <;> rfl
      rw [List.foldlM_cons, List.foldlM_cons]
      simp only [one]
      exact primal ok r v
    rw [List.foldlM_append, List.foldlM_append, h]
  · change tangent r ([e] ++ ([f] ++ rest)) v d =
      tangent r ([f] ++ ([e] ++ rest)) v d
    rw [tangent_append, tangent_append, tangent_append, tangent_append, diff ok]

private theorem cross (e : HEdge Sig) (pre post : List (HEdge Sig))
    (ok : pre.all (independent e) = true) :
    Same (e :: (pre ++ post)) (pre ++ e :: post) := by
  induction pre with
  | nil => exact fun _ _ _ => ⟨rfl, rfl⟩
  | cons f fs ih =>
    simp only [List.all_cons, Bool.and_eq_true] at ok
    exact trans (swap ok.1 _) (cons f (ih ok.2))

/-- `seen` stops us moving unrelated context that precedes the whole image.
The scan preserves the original host order within each of the three lists. -/
@[expose] def groupAt (x : List Nat) : Nat → Bool → List (HEdge Sig) →
    Option (List (HEdge Sig) × List (HEdge Sig) × List (HEdge Sig))
  | _, _, [] => some ([], [], [])
  | i, seen, e :: es => do
    let (a,b,c) ← groupAt x (i+1) (seen || x.contains i) es
    if x.contains i then
      if a.all (independent e) then some (a,e :: b,c) else none
    else if seen && (a ++ b).all (independent e) then
      some (a,b,e :: c)
    else some (e :: a,b,c)

private theorem exchanges_witnessed :
    let e : HEdge stdAlgSig := ⟨.mul .intRing, [0,1], [3]⟩
    let f : HEdge stdAlgSig := ⟨.neg .intRing, [2], [4]⟩
    Same [e,f] [f,e] ∧ Same [f,e] [e,f] := by
  intro e f
  exact ⟨swap rfl [], swap rfl []⟩

private theorem groupAt_sound {x : List Nat} {i : Nat} {seen : Bool}
    {es a b c : List (HEdge Sig)} (h : groupAt x i seen es = some (a,b,c)) :
    Same es (a ++ b ++ c) ∧
    ((es.zipIdx i).filter (fun p => x.contains p.2)).map Prod.fst = b ∧
    (((es.zipIdx i).filter (fun p => !x.contains p.2)).map Prod.fst).Perm (a ++ c) := by
  induction es generalizing i seen a b c with
  | nil =>
    cases h
    exact ⟨fun _ _ _ => ⟨rfl, rfl⟩, rfl, .nil⟩
  | cons e es ih =>
    rw [groupAt] at h
    obtain ⟨⟨p,q,t⟩,hs,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨run,mid,rest⟩ := ih hs
    have base := cons e run
    dsimp only at h
    by_cases hit : x.contains i = true
    · rw [ite_eq_left hit] at h
      split at h
      · next yes =>
        cases h
        simp only [List.zipIdx_cons, List.filter_cons, hit, ↓reduceIte,
          Bool.not_true, Bool.false_eq_true, List.map_cons, mid]
        rw [List.append_assoc] at base ⊢
        exact ⟨trans base (cross e _ _ yes), True.intro, rest⟩
      · contradiction
    · rw [ite_eq_right hit] at h
      have miss := Bool.eq_false_iff.mpr hit
      simp only [List.zipIdx_cons, List.filter_cons, miss, ↓reduceIte,
        Bool.not_false, Bool.false_eq_true, List.map_cons, mid]
      split at h
      · next yes =>
        cases h
        exact ⟨trans base (cross e _ _ (Bool.and_eq_true_iff.mp yes).2),
          rfl, List.perm_cons_append_cons e rest⟩
      · cases h
        exact ⟨base, rfl, rest.cons e⟩

/-- Move the indicated edge to the front, rejecting a crossed dependency.
Indices stay attached to their original occurrences, including duplicates
of the same edge label. -/
@[expose] def pull (k : Nat) : List Nat → List (HEdge Sig) →
    Option (HEdge Sig × List Nat × List (HEdge Sig))
  | j :: js, e :: es =>
    if k = j then some (e, js, es)
    else do
      let (f,rest,tail) ← pull k js es
      if independent e f then some (f,j :: rest,e :: tail) else none
  | _, _ => none

private theorem pull_sound {k : Nat} {js rest : List Nat}
    {es tail : List (HEdge Sig)} {e : HEdge Sig}
    (h : pull k js es = some (e,rest,tail)) :
    Same es (e :: tail) ∧ es.Perm (e :: tail) := by
  induction js generalizing es tail rest with
  | nil => cases es <;> contradiction
  | cons j js ih =>
    cases es with
    | nil => contradiction
    | cons f fs =>
      rw [pull] at h
      split at h
      · cases h
        exact ⟨fun _ _ _ => ⟨rfl, rfl⟩, List.Perm.refl _⟩
      · obtain ⟨⟨g,gs,t⟩,hs,h⟩ := Option.bind_eq_some_iff.mp h
        dsimp only at h
        split at h
        · next ok =>
          cases h
          obtain ⟨run,perm⟩ := ih hs
          exact ⟨trans (cons f run) (swap ok _), (perm.cons f).trans (.swap _ _ _)⟩
        · contradiction

/-- Restore LHS order among selected operations. A different linearization
of independent generators gives the same match, even for a nonmonotone x. -/
@[expose] def orderImage : List Nat → List Nat → List (HEdge Sig) → Option (List (HEdge Sig))
  | [], _, es => some es
  | k :: ks, js, es => do
    let (e,rest,tail) ← pull k js es
    let out ← orderImage ks rest tail
    return e :: out

private theorem orderImage_sound {x js : List Nat} {es out : List (HEdge Sig)}
    (h : orderImage x js es = some out) : Same es out ∧ es.Perm out := by
  induction x generalizing js es out with
  | nil =>
    cases h
    exact ⟨fun _ _ _ => ⟨rfl,rfl⟩, List.Perm.refl _⟩
  | cons k ks ih =>
    rw [orderImage] at h
    obtain ⟨⟨e,rest,tail⟩,hs,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨ys,kt,h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    obtain ⟨run,perm⟩ := pull_sound hs
    obtain ⟨runs,perms⟩ := ih kt
    exact ⟨trans run (cons e runs), perm.trans (perms.cons e)⟩

private theorem plug {b b' : List (HEdge Sig)} (a c : List (HEdge Sig)) (h : Same b b') :
    Same (a ++ b ++ c) (a ++ b' ++ c) := by
  induction a with
  | nil =>
    intro r v d
    simp only [List.nil_append, List.foldlM_append, tangent_append, (h r v d).1,
      (h r v d).2, and_self]
  | cons e es ih => exact cons e ih

end Grouping

/-- First collect the image in host order, then restore the order supplied
by the operation map. Reindexing affects only the matched part. -/
@[expose] def groupMatch (es : List (HEdge Sig)) (x : List Nat) :=
  do
    let (a,b,c) ← Grouping.groupAt x 0 false es
    let ids := (es.zipIdx.filter (fun (p : HEdge Sig × Nat) => x.contains p.2)).map Prod.snd
    let mid ← Grouping.orderImage x ids b
    return (a,mid,c)

private theorem groupMatch_spec {es : List (HEdge Sig)} {x : List Nat}
    {a b c : List (HEdge Sig)} (h : groupMatch es x = some (a,b,c)) :
    ∃ mid, Grouping.groupAt x 0 false es = some (a,mid,c) ∧
      Grouping.orderImage x
        ((es.zipIdx.filter (fun p => x.contains p.2)).map Prod.snd) mid = some b := by
  unfold groupMatch at h
  obtain ⟨⟨pre,mid,post⟩,hg,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨b',hb,h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  exact ⟨mid,hg,hb⟩

theorem groupMatch_sound {es : List (HEdge Sig)} {x : List Nat}
    {a b c : List (HEdge Sig)} (h : groupMatch es x = some (a,b,c))
    (r : Sig.Regime) (v d : RegimeAssign Sig r) :
    es.foldlM (step r) v = (a ++ b ++ c).foldlM (step r) v ∧
    tangent r es v d = tangent r (a ++ b ++ c) v d := by
  obtain ⟨_,hg,hb⟩ := groupMatch_spec h
  have before := (Grouping.groupAt_sound hg).1
  have inside := (Grouping.orderImage_sound hb).1
  exact Grouping.trans before (Grouping.plug a c inside) r v d

/-- The hole contains a permutation of exactly the selected edges. The two
context lists together retain the full complement with multiplicities. -/
theorem groupMatch_partition {es : List (HEdge Sig)} {x : List Nat}
    {a b c : List (HEdge Sig)} (h : groupMatch es x = some (a,b,c)) :
    ((es.zipIdx.filter (fun p => x.contains p.2)).map Prod.fst).Perm b ∧
    ((es.zipIdx.filter (fun p => !x.contains p.2)).map Prod.fst).Perm (a ++ c) := by
  obtain ⟨_,hg,hb⟩ := groupMatch_spec h
  obtain ⟨_,selected,rest⟩ := Grouping.groupAt_sound hg
  exact ⟨selected.symm ▸ (Grouping.orderImage_sound hb).2, rest⟩

/-- A producer between two matched edges must move left, while a consumer
of the first edge must move right. Both move in this one grouping. -/
theorem groupMatch_noncontiguous (r : Sig.Regime) :
    let a : HEdge Sig := ⟨.neg r, [0], [2]⟩
    let b : HEdge Sig := ⟨.neg r, [2], [3]⟩
    let c : HEdge Sig := ⟨.neg r, [1], [4]⟩
    let d : HEdge Sig := ⟨.neg r, [4], [5]⟩
    groupMatch [a,b,c,d] [0,3] = some ([c], [a,d], [b]) := by rfl

/-- A reversed match of independent edges is valid. Reversing a producer
and its consumer would change the result, so that map is rejected. -/
theorem groupMatch_reversed (r : Sig.Regime) :
    let a : HEdge Sig := ⟨.neg r, [0], [2]⟩
    let b : HEdge Sig := ⟨.neg r, [1], [3]⟩
    let c : HEdge Sig := ⟨.neg r, [2], [4]⟩
    groupMatch [a,b] [1,0] = some ([], [b,a], []) ∧
    groupMatch [a,c] [1,0] = none := by
  exact ⟨rfl,rfl⟩

end Aurora.Rewrite
end
