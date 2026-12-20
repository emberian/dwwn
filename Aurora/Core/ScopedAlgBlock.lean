module

public import Aurora.Core.HypergraphStackEval
public import Aurora.Core.OpenHypergraph.OpticSound
import all Aurora.Core.OpenHypergraph.Net
public import Aurora.Core.ScopedAlgBlock.Fold

/-! # Reading back ordered scalar networks and applying the compiled pullback -/

public section
set_option backward.match.sparseCases false
namespace Aurora.Core.ScopedFoldEngine
open Syntax Levitation OpenHypergraph Aurora.Meta.HigherOrderNbe

variable {S : AlgSig} {Φ : IntCtx S} {Δ L R : LinCtx S}
  {p q : Nat} {a : Ty S} {s : SecrecyLabel}

namespace AlgBlock

variable (v : Wires S)

private theorem rows_targets (e : HEdge S) (rs : List (Nat × List (Monomial S)))
    (h : rows e = some rs) : ∀ p ∈ rs, p.1 ∈ e.tgts := by
  have aux (ok : Bool) (f : Nat → List (Monomial S)) (hs : emitRows e.tgts ok f = some rs) :
      ∀ p ∈ rs, p.1 ∈ e.tgts := by
    unfold emitRows at hs
    split at hs
    · cases hs
      intro p hp
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
      exact List.fst_mem_of_mem_zipIdx hq
    · contradiction
  unfold rows at h
  dsimp only at h
  split at h <;> first | exact aux _ _ h | contradiction

private theorem step_outside (r : S.Regime) (e : HEdge S) (u w : RegimeAssign S r)
    (h : step r u e = some w) (i : Nat) (hi : i ∉ e.tgts) : w i = u i := by
  unfold step at h
  obtain ⟨rs,hrs,h⟩ := Option.bind_eq_some_iff.mp h
  have aux (f : Nat × List (Monomial S) → S.Carrier r)
      (ys : List (Nat × List (Monomial S))) (hy : ∀ p ∈ ys, p.1 ∈ e.tgts)
      (a : RegimeAssign S r) :
      (ys.foldl (fun b p j => if j = p.1 then f p else b j) a) i = a i := by
    induction ys generalizing a with
    | nil => rfl
    | cons p ps ih =>
      rw [List.foldl_cons, ih (fun x hx => hy x (List.mem_cons_of_mem _ hx))]
      exact ite_eq_right (fun eq : i = p.1 => hi (eq.symm ▸ hy p List.mem_cons_self))
  cases h
  exact aux _ rs (rows_targets e rs hrs) u

private theorem readback (r : S.Regime) (es : List (HEdge S)) (d : List Nat)
    (u w : RegimeAssign S r) (ok : orderedFrom es d = true)
    (run : es.foldlM (step r) u = some w) :
    (∀ i ∈ d, u i = w i) ∧
    ∀ e ∈ es, ∃ pre post, step r pre e = some post ∧
      (∀ i ∈ e.srcs, pre i = w i) ∧ (∀ i ∈ e.tgts, post i = w i) := by
  induction es generalizing d u with
  | nil =>
    cases run
    exact ⟨fun _ _ => rfl, fun _ h => nomatch h⟩
  | cons e es ih =>
    simp only [orderedFrom, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at ok
    rw [List.foldlM_cons] at run
    obtain ⟨m,hm,hw⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨same,rest⟩ := ih _ m ok.2 hw
    have kept (i) (hi : i ∈ d) : u i = w i :=
      (step_outside _ _ _ _ hm i (fun h => ok.1.1.2 i h hi)).symm.trans
        (same i (List.mem_append_right _ hi))
    refine ⟨kept, ?_⟩
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ht
    · exact ⟨u,m,hm,fun i hi => kept i (ok.1.1.1 i hi),
        fun i hi => same i (List.mem_append_left _ hi)⟩
    · exact rest a ht

theorem equations {net : HNet S} (xs : ∀ r, List (S.Carrier r))
    (wf : wfGraded (toHg net) = true)
    (run : ∀ r, evalRegime r net (xs r) = some (v r)) :
    ∀ e ∈ net.edges, equation v e := by
  intro e he r
  specialize run r
  unfold evalRegime at run
  split at run
  · exact (readback r _ _ _ _ (wfGraded_ordered wf).2.1 run).2 e he
  · contradiction

end AlgBlock
open AlgBlock

/-- Report success only for a well-graded, topologically ordered net
whose exact pads have each been consumed by a blind commitment. -/
@[expose] def lowerAlgBlockToHNet {r : S.Regime} (t : Term S Φ Δ p q (.alg r) s) :
    Option (HNet S) :=
  (emitBlock t).filter fun net => wfGraded (toHg net)

theorem lowerAlgBlockToHNet_spec {r : S.Regime} {t : Term S Φ Δ p q (.alg r) s}
    {net : HNet S} (compiled : lowerAlgBlockToHNet t = some net) :
    emitBlock t = some net ∧ wfGraded (toHg net) = true :=
  Option.filter_eq_some_iff.mp compiled

private theorem chain_tail {f : Build S} {k : Nat → Build S} {g : Draft S} {j z}
    (h : chain f k g = some (j,z)) :
    ∃ i t u, f g = some (i,t) ∧ k i t.val = some (j,u) ∧ u.val = z.val := by
  unfold chain at h
  obtain ⟨⟨i,t⟩,ht,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨w,u⟩,hu,h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  exact ⟨_,_,_,ht,hu,rfl⟩

/-- Successful lowering preserves the holder, tag, phase, data port
and fresh pad of a private commitment through any continuation. -/
theorem lowerAlgBlockToHNet_hidden {r r' : S.Regime} (holder : CommitHolder) (tag : UInt64)
    (g : FIPGrade) (hg : g ≠ .zero ∧ g ≠ .bot) (sp : SplitCtx L R Δ)
    (e : Expr S Φ L (.alg r) .hid)
    (k : Term S Φ (⟨.downPos (.alg r),g,.hid⟩ :: R) p q (.alg r') s)
    {net : HNet S}
    (compiled : lowerAlgBlockToHNet (.shiftCommit holder tag g hg sp e k) = some net) :
    ∃ msg pad, (⟨.blindCommit r holder tag p, [msg,pad], [pad+1]⟩ : HEdge S) ∈ net.edges ∧
      pad ∈ net.padInputs ∧ (readPorts net).count pad = 1 := by
  obtain ⟨ok,wf⟩ := lowerAlgBlockToHNet_spec compiled
  unfold emitBlock at ok
  obtain ⟨⟨w,z⟩,hz,rfl⟩ := Option.map_eq_some_iff.mp ok
  rw [term] at hz
  obtain ⟨_,_,u,_,hu,eu⟩ := chain_tail hz
  obtain ⟨i,t,y,_,hy,ey⟩ := chain_tail hu
  obtain ⟨_,b,c,hb,_,ec⟩ := chain_tail hy
  have he : (⟨.blindCommit r holder tag p,[i,t.val.next],[t.val.next+1]⟩ : HEdge S) ∈
      (finish w z.val).edges := by
    apply List.mem_reverse.mpr
    rw [← eu, ← ey, ← ec]
    apply c.property
    cases hb
    exact List.mem_cons_self
  obtain ⟨_,_,shape,hp,_,hn⟩ := (blindPads_count _ wf).2 _ he r holder tag p rfl
  cases shape
  exact ⟨_,_,he,hp,hn⟩

/-- The command returns successfully, and the designated result wire agrees
with the actual intrinsic interpreter for every matching input environment. -/
theorem lowerAlgBlockToHNet_sound {r : S.Regime}
    (t : Term S Φ Δ p q (.alg r) s) (net : HNet S) (v : Wires S)
    (φ : PhiEnv Φ) (δ : DeltaEnv Δ) (st : MachineState)
    (compiled : lowerAlgBlockToHNet t = some net)
    (globals : Globals v φ id) (locals : Locals v δ (slots Φ.length Δ))
    (xs : ∀ r, List (S.Carrier r))
    (run : ∀ r, evalRegime r net (xs r) = some (v r)) :
    ∃ w st', net.outputs.head? = some w ∧ (evalSem φ δ st t).1 = .ok (v r w) st' := by
  obtain ⟨ok,wf⟩ := lowerAlgBlockToHNet_spec compiled
  exact emitBlock_equations t net v φ δ st ok globals locals (equations v xs wf run)

/-- The dedicated pad input is a fresh linear supply. The blinded
output is the scalar sum even when the same message has several readers. -/
theorem AlgBlock.blindCommit_port {net : HNet S} (v : Wires S)
    (xs : ∀ r, List (S.Carrier r)) (wf : wfGraded (toHg net) = true)
    (run : ∀ r, evalRegime r net (xs r) = some (v r))
    (r : S.Regime) (holder : CommitHolder) (tag : UInt64) (phase msg pad out : Nat)
    (site : (⟨.blindCommit r holder tag phase,[msg,pad],[out]⟩ : HEdge S) ∈ net.edges) :
    net.wires[pad]? = some ⟨.alg r,.linExact,.hid⟩ ∧ pad ∈ net.padInputs ∧
    (readPorts net).count pad = 1 ∧ v r out = (S.ring r).add (v r msg) (v r pad) := by
  obtain ⟨m,z,hshape,hp,hw,hn⟩ := (blindPads_count net wf).2 _ site r holder tag phase rfl
  change [msg,pad] = [m,z] at hshape
  cases hshape
  refine ⟨hw,hp,hn,?_⟩
  have eq := equations v xs wf run _ site
  obtain ⟨u,w,step',ins,outs⟩ := eq r
  have hr : rows (Sig := S) ⟨.blindCommit r holder tag phase,[msg,pad],[out]⟩ =
      some [(out,[.lin r (S.ring r).one msg,.lin r (S.ring r).one pad])] := rfl
  simp [step, hr, Monomial.value, (S.ring r).add_zero, (S.ring r).one_mul] at step'
  subst w
  simpa [ins msg List.mem_cons_self, ins pad (by simp)] using (outs out List.mem_cons_self).symm

/-- The forward scalar and the reverse dot product refer to the same
execution. The pullback consumes the concrete tape selected by the cut mask. -/
theorem lowerAlgBlockToHNet_vjp {r : S.Regime}
    (t : Term S Φ Δ p q (.alg r) s) (net : HNet S) (v : Wires S)
    (φ : PhiEnv Φ) (δ : DeltaEnv Δ) (st : MachineState)
    (compiled : lowerAlgBlockToHNet t = some net)
    (globals : Globals v φ id) (locals : Locals v δ (slots Φ.length Δ))
    (xs : ∀ r, List (S.Carrier r))
    (run : ∀ r, evalRegime r net (xs r) = some (v r))
    (mask : CutMask) (dx cot : RegimeAssign S r) :
    ∃ w st' grad, net.outputs.head? = some w ∧ (evalSem φ δ st t).1 = .ok (v r w) st' ∧
      evalRegime r (toOptic mask net).rev
        (((toOptic mask net).residuals.map (v r)) ++ net.outputs.map cot) = some grad ∧
      dotPorts r net.outputs cot (jvpRegime r net (v r) dx) = dotPorts r net.inputs grad dx := by
  obtain ⟨w,u,hw,hu⟩ :=
    lowerAlgBlockToHNet_sound t net v φ δ st compiled globals locals xs run
  obtain ⟨grad,rev,dual⟩ := reverse_correct r mask net (v r) dx cot
  exact ⟨w,u,grad,hw,hu,rev,dual⟩

/-- A linear input feeds the copy gate once. The body observes the copy,
the blind commitment observes it again, and only the latter uses the pad. -/
@[expose] def linearCommit :
    Term stdAlgSig [] [⟨.alg .fp61,.lin,.hid⟩] 0 0 (.alg .fp61) .hid :=
  .shiftCommit (a := Ty.alg (Sig := stdAlgSig) StdRegime.fp61) (secA := .hid) .localProver 11 .lin ⟨by decide, by decide⟩
    (.cons (g₁ := .lin) (g₂ := .zero) (by decide) rfl .nil)
    (.deltaVar (.here rfl rfl .nil))
    (.ret (Nat.le_refl _) (.readCommitted (.deltaVar (.here rfl rfl (.cons rfl .nil)))))

theorem linearCommit_well_graded :
    ∃ net, lowerAlgBlockToHNet linearCommit = some net ∧ net.inputs = [0,2] ∧
      net.padInputs = [2] ∧ net.outputs = [1,3] ∧
      net.edges = [⟨.copy .fp61 1,[0],[1]⟩, ⟨.blindCommit .fp61 .localProver 11 0,[1,2],[3]⟩] := by
  let r : stdAlgSig.Regime := .fp61
  let net : HNet stdAlgSig := {
    wires := [⟨.alg r,.lin,.hid⟩, ⟨.alg r,.omega,.hid⟩,
      ⟨.alg r,.linExact,.hid⟩, ⟨.alg r,.omega,.pub⟩]
    edges := [⟨.copy r 1,[0],[1]⟩, ⟨.blindCommit r .localProver 11 0,[1,2],[3]⟩]
    inputs := [0,2], padInputs := [2], outputs := [1,3] }
  have raw : emitBlock linearCommit = some net := rfl
  refine ⟨net, Option.filter_eq_some_iff.mpr ⟨raw,?_⟩, rfl, rfl, rfl, rfl⟩
  simp only [wfGraded, ofHg_toHg, Bool.and_eq_true]
  refine ⟨?_, ?_⟩
  · unfold net r; decide +kernel
  have hi : markFresh [0,2] (Array.replicate 4 false) = some #[true,false,true,false] := rfl
  have hp : markFresh [2] (Array.replicate 4 false) = some #[false,false,true,false] := rfl
  have hi' : markFresh net.inputs (Array.replicate net.wires.toArray.size false) =
      some #[true,false,true,false] := hi
  have hp' : markFresh net.padInputs (Array.replicate net.wires.toArray.size false) =
      some #[false,false,true,false] := hp
  have hu : markFresh (net.edges.filterMap padPort) (Array.replicate net.wires.toArray.size false) =
      some #[false,false,true,false] := hp
  simp only [checkNet, hi', hp', hu, Bool.and_eq_true]
  refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
  · unfold net r; decide +kernel
  · unfold net r; decide +kernel
  · simp only [net, List.all_cons, List.all_nil, padOk, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨trivial,⟨⟨⟨rfl,rfl⟩,?_⟩,trivial⟩⟩
    unfold r
    decide +kernel
  · unfold net r; decide +kernel


/-- A scalar and its copy are read by the continuation and the commit.
Check the input environments, local transfer and reverse run together. -/
theorem linearCommit_pullback :
    ∃ (net : HNet stdAlgSig) (v : Wires stdAlgSig),
      lowerAlgBlockToHNet linearCommit = some net ∧
      Globals v .nil id ∧
      Locals v (.cons (e := ⟨Ty.alg (Sig := stdAlgSig) StdRegime.fp61,.lin,.hid⟩) (v .fp61 0) .nil)
        (slots 0 [⟨Ty.alg (Sig := stdAlgSig) StdRegime.fp61,.lin,.hid⟩]) ∧
      Represents v (.alg .fp61) (v .fp61 0) 1 ∧
      equation v ⟨.copy .fp61 1,[0],[1]⟩ ∧
      Correct v (share (.alg .fp61) .hid 0) (Represents v (.alg .fp61) (v .fp61 0)) ∧
      ∀ dx cot, ∃ grad,
        evalRegime (Sig := stdAlgSig) .fp61 (toOptic #[] net).rev
          (((toOptic #[] net).residuals.map (v .fp61)) ++ net.outputs.map cot) = some grad ∧
        dotPorts (Sig := stdAlgSig) .fp61 net.outputs cot
          (jvpRegime (Sig := stdAlgSig) .fp61 net (v .fp61) dx) =
          dotPorts (Sig := stdAlgSig) .fp61 net.inputs grad dx := by
  obtain ⟨net,ok,hi,hp,ho,he⟩ := linearCommit_well_graded
  let xs := fun r => [(stdAlgSig.ring r).one, (stdAlgSig.ring r).zero]
  let v : Wires stdAlgSig := fun r => (evalRegime r net (xs r)).getD (fun _ => (stdAlgSig.ring r).zero)
  have run (r) : evalRegime r net (xs r) = some (v r) := by
    generalize hv : evalRegime r net (xs r) = result
    unfold v
    rw [hv]
    cases result with
    | some => rfl
    | none =>
      simp only [evalRegime, he, hi, xs, List.length_cons, List.length_nil, ↓reduceIte,
        List.foldlM_cons, List.foldlM_nil] at hv
      have hc : rows (Sig := stdAlgSig) ⟨.copy .fp61 1,[0],[1]⟩ =
          some [(1,[.lin .fp61 (stdAlgSig.ring .fp61).one 0])] := rfl
      have hb : rows (Sig := stdAlgSig) ⟨.blindCommit .fp61 .localProver 11 0,[1,2],[3]⟩ =
          some [(3,[.lin .fp61 (stdAlgSig.ring .fp61).one 1,
                    .lin .fp61 (stdAlgSig.ring .fp61).one 2])] := rfl
      simp [step, hc, hb] at hv
  have ec : equation v ⟨.copy .fp61 1,[0],[1]⟩ :=
    equations v xs (lowerAlgBlockToHNet_spec ok).2 run _ (he.symm ▸ List.mem_cons_self)
  have hd : Locals v (.cons (e := ⟨Ty.alg (Sig := stdAlgSig) StdRegime.fp61,.lin,.hid⟩) (v .fp61 0) .nil)
      (slots 0 [⟨Ty.alg (Sig := stdAlgSig) StdRegime.fp61,.lin,.hid⟩]) := ⟨fun _ => rfl,trivial⟩
  have input : Represents v (.alg .fp61) (v .fp61 0) 0 := rfl
  refine ⟨net,v,ok,trivial,hd,ec.copy,ec,correct_share input,?_⟩
  intro dx cot
  let st : MachineState :=
    { pc := 0, regs := fun _ => 0, mem := fun _ _ => 0, transcript := [], squeezeCursor := 0, meter := 1 }
  obtain ⟨_,_,grad,_,_,rev,dual⟩ :=
    lowerAlgBlockToHNet_vjp linearCommit net v .nil _ st ok trivial hd xs run #[] dx cot
  exact ⟨grad,rev,dual⟩

/-- A compiled box may receive persistent values only. In particular the
ordinary lowering of a blinded commitment cannot be run through this API. -/
@[expose] def evalBoxedTerm {r : S.Regime} (t : Term S Φ Δ p q (.alg r) s)
    (x : List (S.Carrier r)) (st : HypergraphStackEval.State (S.Carrier r)) :
    Option (HypergraphStackEval.State (S.Carrier r)) :=
  (lowerAlgBlockToHNet t).bind fun net =>
    (HypergraphStackEval.box? net).bind fun box =>
      HypergraphStackEval.evalBoxedSubNet r box x st

theorem evalBoxedTerm_eq_evalRegime {r : S.Regime} (t : Term S Φ Δ p q (.alg r) s)
    (x : List (S.Carrier r)) (st : HypergraphStackEval.State (S.Carrier r))
    {net : HNet S} {box : HypergraphStackEval.BoxedSubNet S}
    (compiled : lowerAlgBlockToHNet t = some net)
    (boxed : HypergraphStackEval.box? net = some box) :
    (evalBoxedTerm t x st).map HypergraphStackEval.State.arena =
      (evalRegime r net x).map fun v => st.arena ++ (net.outputs.map v).toArray := by
  simp only [evalBoxedTerm, compiled, boxed, Option.bind_some,
    HypergraphStackEval.evalBoxedSubNet_eq_evalRegime, HypergraphStackEval.box?_net boxed]

end Aurora.Core.ScopedFoldEngine
