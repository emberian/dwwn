module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/
public import Aurora.Core.OpenHypergraph.OpticSound
public import Aurora.Rewrite.ArenaReplay
public import Aurora.Rewrite.CutOptimal

/-!
# Residual arithmetic, cut placement and the cotangent program

Emit one SSA schedule with the same wire numbers for cut search and hypergraph
execution. Wire values are wrapping words in the receiver ring. Control stays
in Core. The equality operands are separate arithmetic outputs so that the
reverse leg is the pullback of the straight-line computation only.
-/
set_option autoImplicit false
public section
namespace Aurora.Rewrite.ResidualOptic
open Aurora.Core.OpenHypergraph Aurora.Rewrite.CutAssign Aurora.Rewrite.CutDp
open Aurora.Rewrite.ArenaCuts (wordSig)
open Aurora.Target.Receiver (u64RingModel)
open Aurora.Proof.FoldCore Aurora.Choreo

abbrev Val := Nat → UInt64
abbrev E := SymExpr UInt64

structure Schedule where
  nodes : Array (PolNode UInt64)
  edges : Array (HEdge wordSig)

@[expose] def inputSlot (c a x : Nat) : Option Nat :=
  if x = 0 then some 0 else if x = 1 then some 1 else
  if x = c then some 2 else if x = a then some 3 else none

@[expose] def start (c a : Nat) : Schedule :=
  ⟨#[⟨.input 0,.neg⟩, ⟨.input 1,.neg⟩, ⟨.input c,.neg⟩, ⟨.input a,.neg⟩], #[]⟩

@[expose] def emit (s : Schedule) (o : PolNodeOp UInt64) (op : HOp wordSig)
    (srcs : List Nat) : Nat × Schedule :=
  (s.nodes.size, ⟨s.nodes.push ⟨o,.neg⟩, s.edges.push ⟨op,srcs,[s.nodes.size]⟩⟩)

@[expose] def lower (c a : Nat) : E → Schedule → Option (Nat × Schedule)
  | .var x, s => do return (← inputSlot c a x, s)
  | .const k, s => some (emit s (.const k) (.const () k) [])
  | .add x y, s => do
    let (i,t) ← lower c a x s
    let (j,u) ← lower c a y t
    return emit u (.add i j) (.add ()) [i,j]
  | .mul x y, s => do
    let (i,t) ← lower c a x s
    let (j,u) ← lower c a y t
    return emit u (.mul i j) (.mul ()) [i,j]

@[expose] def lowerAll (c a : Nat) : List E → Schedule → Option (List Nat × Schedule)
  | [], s => some ([],s)
  | x :: xs, s => do
    let (i,t) ← lower c a x s
    let (is,u) ← lowerAll c a xs t
    if i ∈ is then
      let (dup,q) := emit u (.scale 1 i) (.scale () (1 : UInt64)) [i]
      return (dup::is,q)
    else return (i::is,u)

@[expose] def Schedule.net (s : Schedule) (out : List Nat) : HNet wordSig :=
  ⟨List.replicate s.nodes.size ⟨.alg (),.omega,.pub⟩, s.edges.toList, [0,1,2,3], [], out⟩

@[expose] def inputs (c a : Nat) (ρ : Nat → UInt64) := [ρ 0, ρ 1, ρ c, ρ a]

private def tape (ρ : Nat → UInt64) (s : Schedule) :=
  evalDagArray u64RingModel ρ (fun _ => false) #[] s.nodes.toList

private structure Inv (c a : Nat) (ρ : Nat → UInt64) (s : Schedule) (v : Val) : Prop where
  run : s.edges.toList.foldlM (step (Sig := wordSig) ())
    (scatter u64RingModel [0,1,2,3] (inputs c a ρ)) = some v
  size : (tape ρ s).size = s.nodes.size
  val : ∀ i, i < s.nodes.size → (tape ρ s).getD i u64RingModel.zero = v i
  slot : ∀ x i, inputSlot c a x = some i → i < s.nodes.size ∧ v i = ρ x

variable {c a : Nat} {ρ : Nat → UInt64} {s t : Schedule} {v : Val}

private theorem initial (c a : Nat) (ρ : Nat → UInt64) :
    Inv c a ρ (start c a) (scatter u64RingModel [0,1,2,3] (inputs c a ρ)) := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  · intro i hi
    change i < 4 at hi
    have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases h with rfl | rfl | rfl | rfl <;>
      simp [tape, start, evalDagArray, evalNodeOp, inputs, scatter, u64RingModel.zero_add,
        Array.getD_eq_getD_getElem?]
  · intro x i h
    unfold inputSlot at h
    repeat' split at h
    all_goals cases h
    all_goals rename_i eq; subst x
    all_goals exact ⟨by simp [start], by simp [inputs,scatter,u64RingModel.zero_add]⟩

private theorem input_frame :
    Inv 2 3 (fun x => x.toUInt64) (start 2 3)
      (scatter u64RingModel [0,1,2,3] (inputs 2 3 (fun x => x.toUInt64))) :=
  initial 2 3 _

private theorem appendEval (ρ : Nat → UInt64) (z : Array UInt64)
    (ns : List (PolNode UInt64)) (nd : PolNode UInt64) :
    let r := evalDagArray u64RingModel ρ (fun _ => false) z ns
    evalDagArray u64RingModel ρ (fun _ => false) z (ns ++ [nd]) =
      r.push (evalNodeOp u64RingModel ρ (fun _ => false) (fun i => r.getD i u64RingModel.zero) nd.op) := by
  induction ns generalizing z with
  | nil => rfl
  | cons n ns ih => exact ih _

private theorem extend (h : Inv c a ρ s v)
    (op : PolNodeOp UInt64) (o : HOp wordSig) (src : List Nat) (z : UInt64)
    (node : evalNodeOp u64RingModel ρ (fun _ => false)
      (fun i => (tape ρ s).getD i u64RingModel.zero) op = z)
    (edge : step (Sig := wordSig) () v ⟨o,src,[s.nodes.size]⟩ =
      some (fun i => if i = s.nodes.size then z else v i)) :
    Inv c a ρ (emit s op o src).2 (fun i => if i = s.nodes.size then z else v i) := by
  have eq : tape ρ (emit s op o src).2 = (tape ρ s).push z := by
    simp only [tape, emit, Array.toList_push, appendEval]
    rw [← node]
    rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [emit, Array.toList_push, List.foldlM_append, h.run]
    change (step (Sig := wordSig) () v ⟨o,src,[s.nodes.size]⟩).bind some = _
    rw [edge]
    rfl
  · rw [eq, Array.size_push,h.size]; simp only [emit,Array.size_push]
  · intro i hi
    rw [eq]
    simp only [emit, Array.size_push] at hi
    by_cases he : i = s.nodes.size
    · rw [he, ← h.size]; simp [Array.getD_eq_getD_getElem?]
    · have lt : i < s.nodes.size := by omega
      rw [ite_eq_right he, ← h.val i lt]
      simp only [Array.getD_eq_getD_getElem?,Array.getElem?_push,h.size,he,↓reduceIte]
  · intro x i ht
    obtain ⟨lt,e⟩ := h.slot x i ht
    simp only [emit, Array.size_push, ite_eq_right (Nat.ne_of_lt lt), e]
    exact ⟨Nat.lt_succ_of_lt lt, trivial⟩

private theorem lower_sound (e : E) (h : Inv c a ρ s v) {i : Nat}
    (ok : lower c a e s = some (i,t)) :
    ∃ u, Inv c a ρ t u ∧ s.nodes.size ≤ t.nodes.size ∧
      (∀ j, j < s.nodes.size → u j = v j) ∧
      i < t.nodes.size ∧ u i = evalSymExpr u64RingModel ρ e := by
  induction e generalizing s t v i with
  | var x =>
    obtain ⟨k, hit, eq⟩ := Option.bind_eq_some_iff.mp ok
    cases eq
    exact ⟨v,h,Nat.le_refl _,fun _ _ => rfl,h.slot x i hit⟩
  | const k =>
    cases ok
    refine ⟨_, extend h (.const k) (.const () k) [] k rfl ?_, ?_, ?_, ?_, ?_⟩
    · change some (fun i => if i = s.nodes.size then u64RingModel.add k u64RingModel.zero else v i) = _
      rw [u64RingModel.add_zero]
    · simp
    · exact fun _ lt => ite_eq_right (Nat.ne_of_lt lt)
    · simp
    · exact ite_eq_left rfl
  | add x y ihx ihy | mul x y ihx ihy =>
    rw [lower] at ok
    obtain ⟨⟨j,r⟩,hj,rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨⟨k,q⟩,hk,eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    obtain ⟨w,hw,lw,pw,lj,ej⟩ := ihx h hj
    obtain ⟨u,hu,lu,pu,lk,ek⟩ := ihy hw hk
    have lj' := Nat.lt_of_lt_of_le lj lu
    have ej' := (pu j lj).trans ej
    first
    | refine ⟨_, extend hu (.add j k) (.add ()) [j,k] (u64RingModel.add (u j) (u k)) ?_ ?_, ?_, ?_, ?_, ?_⟩
    | refine ⟨_, extend hu (.mul j k) (.mul ()) [j,k] (u64RingModel.mul (u j) (u k)) ?_ ?_, ?_, ?_, ?_, ?_⟩
    · simp only [evalNodeOp, hu.val j lj', hu.val k lk]
    · first
      | change some (fun i => if i = q.nodes.size then
          u64RingModel.add (u j) (u64RingModel.add (u k) u64RingModel.zero) else u i) = _
      | change some (fun i => if i = q.nodes.size then
          u64RingModel.add (u64RingModel.mul (u j) (u k)) u64RingModel.zero else u i) = _
      rw [u64RingModel.add_zero]
    · simp only [Array.size_push]; omega
    · intro m lm
      have l := Nat.lt_of_lt_of_le lm lw
      rw [ite_eq_right (Nat.ne_of_lt (Nat.lt_of_lt_of_le l lu)),pu m l,pw m lm]
    · simp
    · simp only [↓reduceIte,ej',ek,evalSymExpr]

private theorem lowerAll_sound (es : List E) (h : Inv c a ρ s v) {out : List Nat}
    (ok : lowerAll c a es s = some (out,t)) :
    ∃ u, Inv c a ρ t u ∧ s.nodes.size ≤ t.nodes.size ∧
      (∀ j, j < s.nodes.size → u j = v j) ∧
      out.Nodup ∧ (∀ i ∈ out, i < t.nodes.size) ∧ out.map u = es.map (evalSymExpr u64RingModel ρ) := by
  induction es generalizing s t out v with
  | nil =>
    cases ok
    exact ⟨v,h,Nat.le_refl _,fun _ _ => rfl, List.nodup_nil, by simp, rfl⟩
  | cons x xs ih =>
    rw [lowerAll] at ok
    obtain ⟨⟨j,r⟩,hj,rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨⟨ks,q⟩,hk,eq⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨w,hw,lw,pw,lj,ej⟩ := lower_sound x h hj
    obtain ⟨u,hu,lu,pu,nd,bounds,values⟩ := ih hw hk
    have lt := Nat.lt_of_lt_of_le lj lu
    have firstEq := (pu j lj).trans ej
    have le := Nat.le_trans lw lu
    have prev := fun m lm => (pu m (Nat.lt_of_lt_of_le lm lw)).trans (pw m lm)
    dsimp only at eq
    split at eq
    · cases eq
      have copy := extend hu (.scale 1 j) (.scale () (1 : UInt64)) [j] (u j)
        (by rw [evalNodeOp, hu.val j lt]; exact u64RingModel.one_mul _) (by
          change some (fun i => if i = q.nodes.size then u64RingModel.add
            (u64RingModel.mul u64RingModel.one (u j)) u64RingModel.zero else u i) = _
          rw [u64RingModel.add_zero,u64RingModel.one_mul])
      refine ⟨_,copy,?_,?_,List.nodup_cons.mpr ⟨fun mem =>
        Nat.lt_irrefl _ (bounds _ mem),nd⟩,?_,?_⟩
      · simp only [emit,Array.size_push]; exact Nat.le_succ_of_le le
      · intro i hi
        rw [ite_eq_right (Nat.ne_of_lt (Nat.lt_of_lt_of_le hi le)), prev i hi]
      · intro i hi
        simp only [emit,Array.size_push]
        rcases List.mem_cons.mp hi with rfl | hi
        · exact Nat.lt_succ_self _
        · exact Nat.lt_succ_of_lt (bounds _ hi)
      · rw [List.map_cons,List.map_cons, ← values, ← firstEq]
        simp only [emit,↓reduceIte]
        apply congrArg (List.cons (u j))
        apply List.map_congr_left
        intro i hi
        exact ite_eq_right (Nat.ne_of_lt (bounds i hi))
    · rename_i fresh
      cases eq
      refine ⟨u,hu,le,prev,List.nodup_cons.mpr ⟨fresh,nd⟩,?_,?_⟩
      · intro i hi
        rcases List.mem_cons.mp hi with rfl | hi
        · exact lt
        · exact bounds i hi
      · simp only [List.map_cons, firstEq, values]

structure Plan where
  dag : PolDag UInt64
  net : HNet wordSig
  mask : List Bool
  peak : Nat

@[expose] def Plan.optic (p : Plan) := toOptic p.mask.toArray p.net

/-- Require all roots at the cut boundary. Only repeated output occurrences receive a
fresh identity edge so each port accepts an independent cotangent. The optic also saves the primal arguments of nonlinear operations. -/
@[expose] def compile (c a : Nat) (es : List E) (cap width : Nat)
    (spec : ProofBackendSpec) : Option Plan := do
  let (out,s) ← lowerAll c a es (start c a)
  let d : PolDag UInt64 := ⟨s.nodes.toList,out⟩
  let net := s.net out
  if wfGraded (toHg net) then
    let (mask, peak) ← (searchMinBackendCostCuts d cap width true spec).summary?
    return ⟨d,net,mask,peak⟩
  else none

structure Correct (c a : Nat) (es : List E) (cap width : Nat) (spec : ProofBackendSpec)
    (p : Plan) : Prop where
  distinct : p.net.outputs.Nodup
  graded : wfGraded (toHg p.net) = true
  search : (searchMinBackendCostCuts p.dag cap width true spec).summary? = some (p.mask,p.peak)
  optimal : ∀ other, checkCutFeasible p.dag (applyCutMask p.dag other) ⟨other,cap⟩ = true →
      outputsCovered true p.dag.outputs other = true →
      dagBackendCost spec (applyCutMask p.dag p.mask) ≤ dagBackendCost spec (applyCutMask p.dag other)
  forward : ∀ ρ : Nat → UInt64, ∃ v : Val,
    evalRegime () p.net (inputs c a ρ) = some v ∧
    p.net.outputs.map v = es.map (evalSymExpr u64RingModel ρ) ∧
    evalPolDag u64RingModel ρ (fun _ => false) (applyCutMask p.dag p.mask) = p.net.outputs.map v
  pullback : ∀ v dx q : RegimeAssign wordSig (), ∃ u : RegimeAssign wordSig (),
    evalRegime () p.optic.rev (p.optic.residuals.map v ++ p.net.outputs.map q) = some u ∧
    dotPorts (Sig := wordSig) () p.net.outputs q (jvpRegime () p.net v dx) = dotPorts (Sig := wordSig) () p.net.inputs u dx

theorem compile_sound {es : List E} {cap width : Nat} {spec : ProofBackendSpec} {p : Plan}
    (ok : compile c a es cap width spec = some p) : Correct c a es cap width spec p := by
  unfold compile at ok
  obtain ⟨⟨out,b⟩,run,h⟩ := Option.bind_eq_some_iff.mp ok
  dsimp only at h
  split at h
  · rename_i wf
    obtain ⟨⟨mask,peak⟩,found,hp⟩ := Option.bind_eq_some_iff.mp h
    cases hp
    obtain ⟨_,_,_,_,nd,_⟩ := lowerAll_sound es (initial c a (fun i => i.toUInt64)) run
    refine ⟨nd,wf,found,searchMinBackendCostCuts_optimal _ _ _ _ _ _ _ found,?_,?_⟩
    case refine_2 =>
      unfold Plan.optic
      exact reverse_correct (Sig := wordSig) () mask.toArray (b.net out)
    intro ρ
    obtain ⟨v,hv,_,_,_,bound,values⟩ := lowerAll_sound es (initial c a ρ) run
    refine ⟨v,hv.run,values,?_⟩
    dsimp only
    rw [(searchMinBackendCostCuts_sound u64RingModel width found).1]
    exact List.map_congr_left fun i hi => hv.val i (bound i hi)
  · contradiction

end Aurora.Rewrite.ResidualOptic
end
