module
public import Aurora.Rewrite.HypergraphFrame

/-! # Contextual closure of local primal and tangent equations -/
set_option backward.match.sparseCases false
public section
namespace Aurora.Rewrite.Dpo
open Aurora.Core.Syntax Aurora.Core.OpenHypergraph
variable {Sig : AlgSig} {r : Sig.Regime}

@[expose] def needed (a c : List (HEdge Sig)) (os : List Nat) : List Nat :=
  os ++ c.flatMap edgeReads ++ (ss a).filterMap OSt.resW ++
    (ss c).filterMap OSt.resW ++ (ss c).map Slope.src ++ (ss c).map Slope.dst

/-- Nothing private escapes to the context. Substituting the initial
tangent for a block's cleared tangent is safe at fresh write addresses. -/
@[expose] def frame (a c : List (HEdge Sig)) (ins os : List Nat) (n : HNet Sig) : Bool :=
  (needed a c os).all (fun w => decide (w ∈ n.outputs ∨
    (w ∉ n.edges.flatMap edgeWrites ∧ w ∉ (ss n.edges).map Slope.dst))) &&
  (n.edges.flatMap HEdge.tgts).all (fun w => decide (w ∉ ins ∧ w ∉ (ss a).map Slope.dst)) &&
  ((ss n.edges).filterMap OSt.resW).all (fun w => w ∉ c.flatMap edgeWrites)

private theorem agree_point {u v : RegimeAssign Sig r} {ws : List Nat}
    (eq : ws.map u = ws.map v) {i : Nat} (hi : i ∈ ws) : u i = v i := by
  induction ws with
  | nil => contradiction
  | cons j js ih =>
    simp only [List.map_cons, List.cons.injEq] at eq
    rcases List.mem_cons.mp hi with rfl | hi
    · exact eq.1
    · exact ih eq.2 hi

private theorem finish_block {a c : List (HEdge Sig)} {ins os : List Nat}
    {n : HNet Sig} {u v : RegimeAssign Sig r}
    (ok : frame a c ins os n = true) (ev : c.foldlM (step r) u = some v)
    (z dx : RegimeAssign Sig r) :
    let seed := scatter (Sig.ring r) ins (ins.map dx)
    let d := tangent r a z seed
    tangent r n.edges v d = tangent r n.edges u (clearTargets r n.edges d) := by
  intro seed d
  simp only [frame, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at ok
  have clear : clearTargets r n.edges d = d := by
    funext i
    unfold clearTargets
    split
    · next mem =>
      obtain ⟨hi,ha⟩ := ok.1.2 i mem
      exact ((tangent_outside z seed ha).trans (scatter_outside _ _ _ _ hi)).symm
    · rfl
  rw [clear]
  funext i
  exact tangent_agree (fun s hs w hw =>
    run_outside ev (ok.2 w (List.mem_filterMap.mpr ⟨s,hs,hw⟩)))
    (fun _ _ => ⟨rfl,rfl⟩) i rfl

/-- The context theorem uses only the equation of the block on its ports.
Neither the initial register file nor the external direction is restricted. -/
theorem splice {a c : List (HEdge Sig)} {l b : HNet Sig} {ins os : List Nat}
    (left : frame a c ins os l = true) (right : frame a c ins os b = true)
    (outs : l.outputs = b.outputs)
    (eq : ∀ v d : RegimeAssign Sig r, observe r l v d = observe r b v d)
    (start v dx : RegimeAssign Sig r)
    (ev : (a ++ l.edges ++ c).foldlM (step r) start = some v) :
    ∃ v', (a ++ b.edges ++ c).foldlM (step r) start = some v' ∧
      ∀ i ∈ os, v i = v' i ∧
        tangent r (a ++ l.edges ++ c) v (scatter (Sig.ring r) ins (ins.map dx)) i =
        tangent r (a ++ b.edges ++ c) v' (scatter (Sig.ring r) ins (ins.map dx)) i := by
  rw [List.foldlM_append, List.foldlM_append] at ev ⊢
  obtain ⟨u,hu,post⟩ := Option.bind_eq_some_iff.mp ev
  obtain ⟨z,hz,block⟩ := Option.bind_eq_some_iff.mp hu
  let seed := scatter (Sig.ring r) ins (ins.map dx)
  let d := tangent r a v seed
  have localEq := eq z d
  simp only [observe, block, Option.map_some] at localEq
  cases run : b.edges.foldlM (step r) z with
  | none => simp [run] at localEq
  | some y =>
    simp only [run, Option.map_some, Option.some.injEq, Prod.mk.injEq, ← outs] at localEq
    have both : ∀ i ∈ needed a c os, u i = y i ∧
        tangent r l.edges u (clearTargets r l.edges d) i =
        tangent r b.edges y (clearTargets r b.edges d) i := by
      intro i hi
      by_cases ho : i ∈ l.outputs
      · exact ⟨agree_point localEq.1 ho, agree_point localEq.2 ho⟩
      have el := left
      have er := right
      simp only [frame, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, ← outs] at el er
      obtain ⟨ul,dl⟩ := (el.1.1 i hi).resolve_left ho
      obtain ⟨ur,dr⟩ := (er.1.1 i hi).resolve_left ho
      refine ⟨(run_outside block ul).trans (run_outside run ur).symm, ?_⟩
      rw [tangent_outside _ _ dl, tangent_outside _ _ dr]
      have fresh (n : HNet Sig) (h : frame a c ins os n = true) :
          clearTargets r n.edges d i = d i := by
        unfold clearTargets
        split
        · next mem =>
          simp only [frame, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
          obtain ⟨hi,ha⟩ := h.1.2 i mem
          exact ((tangent_outside v seed ha).trans (scatter_outside _ _ _ _ hi)).symm
        · rfl
      rw [fresh l left, fresh b right]
    obtain ⟨v',post',agree⟩ := run_agree (v' := y) post
      (fun i hi => (both i (by simp [needed,hi])).1)
    have finalEq (i) (hi : i ∈ needed a c os) : v i = v' i := agree i (both i hi).1
    have pre : tangent r a v' seed = d := by
      funext i
      apply tangent_agree _ (fun _ _ => ⟨rfl,rfl⟩) i rfl
      intro s hs w hw
      have mem : w ∈ (ss a).filterMap OSt.resW := List.mem_filterMap.mpr ⟨s,hs,hw⟩
      exact (finalEq w (by simp [needed,mem])).symm
    refine ⟨v', Option.bind_eq_some_iff.mpr ⟨y,Option.bind_eq_some_iff.mpr ⟨z,hz,run⟩,post'⟩, ?_⟩
    intro i hi
    have mem : i ∈ needed a c os := by simp [needed,hi]
    refine ⟨finalEq i mem, ?_⟩
    simp only [tangent_append]
    change tangent r c v (tangent r l.edges v d) i =
      tangent r c v' (tangent r b.edges v' (tangent r a v' seed)) i
    rw [pre, finish_block left post v dx, finish_block right post' v dx]
    apply tangent_agree _ _ i (both i mem).2
    · intro s hs w hw
      have h : w ∈ (ss c).filterMap OSt.resW := List.mem_filterMap.mpr ⟨s,hs,hw⟩
      exact finalEq w (by simp [needed,h])
    · intro s hs
      have src : s.src ∈ (ss c).map Slope.src := List.mem_map_of_mem hs
      have dst : s.dst ∈ (ss c).map Slope.dst := List.mem_map_of_mem hs
      exact ⟨(both _ (by simp [needed,src])).2, (both _ (by simp [needed,dst])).2⟩

end Aurora.Rewrite.Dpo
end
