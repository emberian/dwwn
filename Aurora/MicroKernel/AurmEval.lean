module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

import all Aurora.Core.ABTAndCAM.Kernel
import all Aurora.Core.ModesAndGrades
public import Aurora.MicroKernel.AurmSweep

/-!
# Literal folding, unfolding, congruence and evaluation on handles

Each of these instructions inspects a constant number of nodes, one list of
children or one table entry. None of them reads a term: a child is compared
by its handle, a definition body by the handle the environment names, and a
closed arithmetic node by the height and value cached for it when the arena
was read.

Soundness is stated against the terms read back at the handles and needs no
injectivity of the arena.
-/

public section

set_option backward.match.sparseCases false

namespace Aurora.MicroKernel.AuroracMicro

open Aurora.Core
open Aurora.Core.ABT
open Aurora.Core.Judge

/-- A plain node reads back as its operator applied to the terms at its children. -/
theorem NodeAt.plain_inv {ts : Array ABT} {nd : AurmCamNode} {t : ABT} {op : KernelOp}
    (h : NodeAt ts nd t) (hp : plainOp? nd = some op) :
    ∃ K : ScopedKids op.valence, KidsAt ts op.valence (camKids nd) K ∧ t = .node op K := by
  cases h with
  | var i => cases hp
  | hid i => cases hp
  | plain op' hk =>
    simp only [plainOp?, and_self, ↓reduceIte, Option.some.injEq] at hp
    subst hp
    exact ⟨_, hk, rfl⟩
  | ext op' kids w hid hp' hk =>
    rw [hp'] at hp
    cases hp

/-! ## Cached evaluation of closed arithmetic -/

theorem evalPrim64_bin (fuel : Nat) (op : BinPrim64) (a b : ABT) :
    evalPrim64 (fuel + 1) (mkPrimBin op a b) =
      (match evalPrim64 fuel a, evalPrim64 fuel b with
       | some x, some y => some (op.eval x y)
       | _, _ => none) := rfl

/-- More fuel never changes a result. -/
theorem evalPrim64_mono : ∀ (fuel : Nat) (t : ABT) {w : UInt64},
    evalPrim64 fuel t = some w → ∀ fuel', fuel ≤ fuel' → evalPrim64 fuel' t = some w
  | 0, _, _, h, _, _ => by cases h
  | fuel + 1, .bvar _, _, h, _, _ => by cases h
  | fuel + 1, .node op ks, w, h, fuel', le => by
    obtain ⟨g, rfl⟩ : ∃ g, fuel' = g + 1 := ⟨fuel' - 1, by omega⟩
    cases op with
    | Prim64 p =>
      cases p with
      | lit w₀ =>
        cases ks with
        | nil => exact h
      | bin bop =>
        cases ks with
        | cons _ a rest =>
          cases rest with
          | cons _ b tail =>
            cases tail with
            | nil =>
              change evalPrim64 (fuel + 1) (mkPrimBin bop a b) = some w at h
              change evalPrim64 (g + 1) (mkPrimBin bop a b) = some w
              rw [evalPrim64_bin] at h ⊢
              cases hA : evalPrim64 fuel a with
              | none => rw [hA] at h; cases h
              | some x =>
                rw [hA] at h
                cases hB : evalPrim64 fuel b with
                | none => rw [hB] at h; cases h
                | some y =>
                  rw [hB] at h
                  rw [evalPrim64_mono fuel a hA g (by omega), evalPrim64_mono fuel b hB g (by omega)]
                  exact h
    | Univ _ _ | Hom | Coh _ | Data _ _ | Con _ _ | ElimPos _ _
    | Codata _ _ | Cocase _ | Obs _ _ | Isect _ | Shift _ | Cut _
    | Const _ | CertCut _ => cases h

/-- The height and value of a node from those of its children. A literal has
height one. An arithmetic node over two evaluated children is one higher than
the taller and holds the result of its operator. Height zero means the node is
open or not arithmetic. -/
@[expose] def evalNode (prior : Array (Nat × UInt64)) (nd : AurmCamNode) : Nat × UInt64 :=
  match plainOp? nd, camKids nd with
  | some (.Prim64 (.lit w)), _ => (1, w)
  | some (.Prim64 (.bin op)), [(_, x), (_, y)] =>
    match prior[x]?, prior[y]? with
    | some (hx, vx), some (hy, vy) =>
      if hx ≠ 0 ∧ hy ≠ 0 then (max hx hy + 1, op.eval vx vy) else (0, 0)
    | _, _ => (0, 0)
  | _, _ => (0, 0)

/-- One entry per handle, computed in a single pass over the arena. -/
@[expose] def evalNodes (nodes : Array AurmCamNode) : Array (Nat × UInt64) :=
  nodes.foldl (fun es nd => es.push (evalNode es nd)) #[]

/-- Each entry with a height evaluates the term at its handle with that fuel. -/
@[expose] def EvalsOk (ts : Array ABT) (evals : Array (Nat × UInt64)) : Prop :=
  ∀ (i h : Nat) (v : UInt64), evals[i]? = some (h, v) → h ≠ 0 →
    ∃ t, ts[i]? = some t ∧ evalPrim64 h t = some v

theorem NodeAt.eval {ts : Array ABT} {prior : Array (Nat × UInt64)} {nd : AurmCamNode} {t : ABT}
    (hn : NodeAt ts nd t)
    (hp : ∀ e ∈ camKids nd, ∀ (h : Nat) (v : UInt64), prior[e.2]? = some (h, v) → h ≠ 0 →
      ∃ u, ts[e.2]? = some u ∧ evalPrim64 h u = some v)
    {h : Nat} {v : UInt64} (he : evalNode prior nd = (h, v)) (h0 : h ≠ 0) :
    evalPrim64 h t = some v := by
  unfold evalNode at he
  split at he
  · rename_i _ _ w hop
    cases he
    obtain ⟨K, _, rfl⟩ := hn.plain_inv hop
    cases K
    rfl
  · rename_i op k1 x k2 y hop hkids
    obtain ⟨K, hk, rfl⟩ := hn.plain_inv hop
    rw [hkids] at hk hp
    cases hk with
    | cons hx hk =>
      cases hk with
      | cons hy hk =>
        cases hk
        split at he
        · rename_i hx' vx hy' vy px py
          split at he
          · rename_i hne
            cases he
            obtain ⟨a, ha, ea⟩ := hp (0, x) (by simp) hx' vx px hne.1
            obtain ⟨b, hb, eb⟩ := hp (0, y) (by simp) hy' vy py hne.2
            cases Option.some.inj (ha.symm.trans hx)
            cases Option.some.inj (hb.symm.trans hy)
            change evalPrim64 (max hx' hy' + 1) (mkPrimBin op _ _) = _
            rw [evalPrim64_bin, evalPrim64_mono hx' _ ea _ (Nat.le_max_left _ _),
              evalPrim64_mono hy' _ eb _ (Nat.le_max_right _ _)]
          · cases he
            exact (h0 rfl).elim
        · cases he
          exact (h0 rfl).elim
  · cases he
    exact (h0 rfl).elim

theorem evalNodes_spec {nodes : Array AurmCamNode} {ts : Array ABT} (rb : Readback nodes ts) :
    (evalNodes nodes).size = nodes.size ∧ EvalsOk ts (evalNodes nodes) := by
  unfold evalNodes EvalsOk
  refine Array.foldl_induction (as := nodes)
    (fun n (acc : Array (Nat × UInt64)) => acc.size = n ∧
      ∀ (i h : Nat) (v : UInt64), acc[i]? = some (h, v) → h ≠ 0 →
        ∃ t, ts[i]? = some t ∧ evalPrim64 h t = some v)
    ⟨rfl, by intro i h v e; simp at e⟩ ?_
  intro i acc ⟨hsz, hacc⟩
  refine ⟨by rw [Array.size_push, hsz], ?_⟩
  intro j h v hj h0
  rw [Array.getElem?_push] at hj
  split at hj
  · rename_i heq
    obtain ⟨t, ht, hn, hl⟩ := rb.node i.val nodes[i] (Array.getElem?_eq_getElem i.isLt)
    refine ⟨t, by rw [heq, hsz]; exact ht, hn.eval ?_ (Option.some.inj hj) h0⟩
    intro e he h' v' hp hne
    exact hacc e.2 h' v' hp hne
  · exact hacc j h v hj h0

/-- A zero height denotes failure at every fuel, including for an open term.
A positive height is the least fuel at which the term produces its word. -/
@[expose] def evalHandle? (evals : Array (Nat × UInt64)) (i fuel : Nat) : Option UInt64 :=
  match evals[i]? with
  | some (h, v) => if h ≠ 0 ∧ h ≤ fuel then some v else none
  | none => none

private theorem NodeAt.eval_complete {ts : Array ABT} {prior : Array (Nat × UInt64)}
    {nd : AurmCamNode} {t : ABT} (hn : NodeAt ts nd t)
    (hp : ∀ e ∈ camKids nd, ∀ u, ts[e.2]? = some u → ∀ f v, evalPrim64 f u = some v →
      ∃ h, prior[e.2]? = some (h, v) ∧ h ≠ 0 ∧ h ≤ f)
    {fuel : Nat} {v : UInt64} (he : evalPrim64 fuel t = some v) :
    ∃ h, evalNode prior nd = (h, v) ∧ h ≠ 0 ∧ h ≤ fuel := by
  cases fuel with
  | zero => cases he
  | succ fuel =>
    cases hn with
    | var _ | hid _ | ext _ _ _ _ _ _ => cases he
    | plain op hk =>
      rename_i kids K
      cases op with
      | Prim64 prim =>
        cases prim with
        | lit w =>
          cases hk
          cases he
          exact ⟨1, rfl, Nat.one_ne_zero, Nat.succ_pos _⟩
        | bin op =>
          cases K with
          | cons _ a rest =>
            cases rest with
            | cons _ b tail =>
              cases tail
              change evalPrim64 (fuel + 1) (mkPrimBin op a b) = _ at he
              rw [evalPrim64_bin] at he
              cases ea : evalPrim64 fuel a with
              | none => rw [ea] at he; cases he
              | some x =>
                rw [ea] at he
                cases eb : evalPrim64 fuel b with
                | none => rw [eb] at he; cases he
                | some y =>
                  rw [eb] at he
                  cases he
                  cases hk with
                  | cons ha hk =>
                    cases hk with
                    | cons hb hk =>
                      cases hk
                      simp only [camKids] at hp
                      obtain ⟨hx, px, nx, lx⟩ := hp _ List.mem_cons_self a ha fuel x ea
                      obtain ⟨hy, py, ny, ly⟩ :=
                        hp _ (List.mem_cons_of_mem _ List.mem_cons_self) b hb fuel y eb
                      refine ⟨max hx hy + 1, ?_, Nat.succ_ne_zero _,
                        Nat.succ_le_succ (Nat.max_le.mpr ⟨lx, ly⟩)⟩
                      simp only [evalNode, plainOp?, camKids, and_self, ↓reduceIte, px, py,
                        ite_eq_left (And.intro nx ny)]
      | _ => cases he

private theorem evalNodes_complete {nodes : Array AurmCamNode} {ts : Array ABT}
    (rb : Readback nodes ts) :
    ∀ i, i < nodes.size → ∀ t, ts[i]? = some t → ∀ fuel v, evalPrim64 fuel t = some v →
      ∃ h, (evalNodes nodes)[i]? = some (h, v) ∧ h ≠ 0 ∧ h ≤ fuel := by
  have inv : (evalNodes nodes).size = nodes.size ∧
      ∀ i, i < nodes.size → ∀ t, ts[i]? = some t → ∀ fuel v, evalPrim64 fuel t = some v →
        ∃ h, (evalNodes nodes)[i]? = some (h, v) ∧ h ≠ 0 ∧ h ≤ fuel := by
    unfold evalNodes
    refine Array.foldl_induction (as := nodes)
      (fun n (acc : Array (Nat × UInt64)) => acc.size = n ∧
        ∀ i, i < n → ∀ t, ts[i]? = some t → ∀ fuel v, evalPrim64 fuel t = some v →
          ∃ h, acc[i]? = some (h, v) ∧ h ≠ 0 ∧ h ≤ fuel)
      ⟨rfl, by intro i hi; cases hi⟩ ?_
    intro i acc ⟨sz, ih⟩
    refine ⟨by rw [Array.size_push, sz], ?_⟩
    intro j hj t ht fuel v run
    simp only [Array.getElem?_push, sz]
    by_cases eq : j = i.val
    · subst j
      obtain ⟨u, hu, hn, back⟩ := rb.node i.val nodes[i] (Array.getElem?_eq_getElem i.isLt)
      cases Option.some.inj (hu.symm.trans ht)
      obtain ⟨h, he, ne, le⟩ := hn.eval_complete (prior := acc)
        (fun e he => ih e.2 (back e he)) run
      exact ⟨h, by rw [ite_eq_left rfl, he], ne, le⟩
    · simp only [ite_eq_right eq]
      exact ih j (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hj) eq) t ht fuel v run
  exact inv.2

/-- Every handle lookup agrees with tree evaluation at the requested fuel.
This includes failure, and requires only readback with strict back edges. -/
theorem evalHandle?_eq {nodes : Array AurmCamNode} {ts : Array ABT} (rb : Readback nodes ts)
    {i : Nat} {t : ABT} (ht : ts[i]? = some t) (fuel : Nat) :
    evalHandle? (evalNodes nodes) i fuel = evalPrim64 fuel t := by
  apply Option.ext
  intro v
  constructor
  · intro ok
    unfold evalHandle? at ok
    split at ok
    · rename_i h w hw
      split at ok
      · rename_i valid
        obtain ⟨u, hu, run⟩ := (evalNodes_spec rb).2 i h w hw valid.1
        cases Option.some.inj ok
        cases Option.some.inj (hu.symm.trans ht)
        exact evalPrim64_mono h _ run fuel valid.2
      · cases ok
    · cases ok
  · intro run
    obtain ⟨lt, _⟩ := Array.getElem?_eq_some_iff.mp ht
    rw [rb.size] at lt
    obtain ⟨h, he, ne, le⟩ := evalNodes_complete rb i lt t ht fuel v run
    simp only [evalHandle?, he, ite_eq_left (And.intro ne le)]

/-- Both handles carry closed arithmetic no taller than the fuel, with one value. -/
@[expose] def checkNormEval (evals : Array (Nat × UInt64)) (l r fuel : Nat) : Bool :=
  match evals[l]?, evals[r]? with
  | some (hl, vl), some (hr, vr) =>
    decide (hl ≠ 0 ∧ hl ≤ fuel ∧ hr ≠ 0 ∧ hr ≤ fuel) && decide (vl = vr)
  | _, _ => false

theorem checkNormEval_sound {ts : Array ABT} {evals : Array (Nat × UInt64)} (ok : EvalsOk ts evals)
    (E : Judge.GlobalEnv) (U : UnfoldSet) {l r fuel : Nat}
    (h : checkNormEval evals l r fuel = true) : Rel ts E U l r := by
  unfold checkNormEval at h
  split at h
  · rename_i hl vl hr vr el er
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨nl, _, nr, _⟩, rfl⟩ := h
    obtain ⟨a, ha, ea⟩ := ok l hl vl el nl
    obtain ⟨b, hb, eb⟩ := ok r hr vl er nr
    exact ⟨a, b, ha, hb, .trans (evalPrim64_sound E U hl a ea) (.symm (evalPrim64_sound E U hr b eb))⟩
  · cases h

/-! ## Literal folding -/

/-- The word of a literal node. -/
@[expose] def litOf? (nodes : Array AurmCamNode) (h : Nat) : Option UInt64 :=
  match nodes[h]? with
  | some nd =>
    match plainOp? nd with
    | some (.Prim64 (.lit w)) => some w
    | _ => none
  | none => none

theorem litOf?_spec {nodes : Array AurmCamNode} {ts : Array ABT} (rb : Readback nodes ts)
    {h : Nat} {w : UInt64} (ok : litOf? nodes h = some w) : ts[h]? = some (mkPrimLit w) := by
  unfold litOf? at ok
  split at ok
  · rename_i nd hnd
    split at ok
    · rename_i w' hop
      cases ok
      obtain ⟨t, ht, hn, _⟩ := rb.node h nd hnd
      obtain ⟨K, _, rfl⟩ := hn.plain_inv hop
      cases K
      exact ht
    · cases ok
  · cases ok

/-- An arithmetic node over two literals against the literal of their result. -/
@[expose] def checkPrim64Bin (nodes : Array AurmCamNode) (op : BinPrim64) (l r : Nat) : Bool :=
  match nodes[l]? with
  | some nd =>
    match plainOp? nd, camKids nd with
    | some (.Prim64 (.bin op')), [(_, x), (_, y)] =>
      match litOf? nodes x, litOf? nodes y, litOf? nodes r with
      | some v, some w, some u => decide (op' = op) && u.toNat == (op.eval v w).toNat
      | _, _, _ => false
    | _, _ => false
  | none => false

theorem checkPrim64Bin_sound {nodes : Array AurmCamNode} {ts : Array ABT} (rb : Readback nodes ts)
    (E : Judge.GlobalEnv) (U : UnfoldSet) {op : BinPrim64} {l r : Nat}
    (h : checkPrim64Bin nodes op l r = true) : Rel ts E U l r := by
  unfold checkPrim64Bin at h
  split at h
  · rename_i nd hnd
    split at h
    · rename_i op' k1 x k2 y hop hkids
      split at h
      · rename_i v w u lx ly lr
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
        obtain ⟨rfl, hu⟩ := h
        obtain rfl : u = op'.eval v w := UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hu)
        obtain ⟨t, ht, hn, _⟩ := rb.node l nd hnd
        obtain ⟨K, hk, rfl⟩ := hn.plain_inv hop
        rw [hkids] at hk
        cases hk with
        | cons hx hk =>
          cases hk with
          | cons hy hk =>
            cases hk
            cases Option.some.inj ((litOf?_spec rb lx).symm.trans hx)
            cases Option.some.inj ((litOf?_spec rb ly).symm.trans hy)
            exact ⟨_, _, ht, litOf?_spec rb lr, .prim64Bin op' v w⟩
      · cases h
    · cases h
  · cases h

/-! ## Unfolding a definition -/

/-- The environment and unfolding policy that a list of entries denotes over
the terms read back at their body handles. -/
@[expose] def EnvAt (ts : Array ABT) (env : Array AurmEnvEntry) (E : Judge.GlobalEnv)
    (U : UnfoldSet) : Prop :=
  ∀ (id : Nat) (e : AurmEnvEntry), findEnvEntry env id = some e →
    U id = e.unfoldAllowed ∧ ∀ body, ts[e.bodyH]? = some body → E id = some (body, e.envSealed)

/-- A constant against the body handle its definition names. The environment
decides whether it may be unfolded. The flag on the constant is not read. -/
@[expose] def checkDelta (nodes : Array AurmCamNode) (env : Array AurmEnvEntry) (l r : Nat) : Bool :=
  match nodes[l]? with
  | some nd =>
    match plainOp? nd with
    | some (.Const sym) =>
      match findEnvEntry env sym.id with
      | some e => (!e.envSealed || e.unfoldAllowed) && e.bodyH == r && decide (r < nodes.size)
      | none => false
    | _ => false
  | none => false

theorem checkDelta_sound {nodes : Array AurmCamNode} {ts : Array ABT} (rb : Readback nodes ts)
    {env : Array AurmEnvEntry} {E : Judge.GlobalEnv} {U : UnfoldSet} (envAt : EnvAt ts env E U)
    {l r : Nat} (h : checkDelta nodes env l r = true) : Rel ts E U l r := by
  unfold checkDelta at h
  split at h
  · rename_i nd hnd
    split at h
    · rename_i sym hop
      split at h
      · rename_i e he
        simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq,
          decide_eq_true_eq] at h
        obtain ⟨⟨allowed, rfl⟩, lt⟩ := h
        obtain ⟨t, ht, hn, _⟩ := rb.node l nd hnd
        obtain ⟨K, _, rfl⟩ := hn.plain_inv hop
        cases K
        rw [← rb.size] at lt
        obtain ⟨hU, hE⟩ := envAt sym.id e he
        refine ⟨_, ts[e.bodyH], ht, Array.getElem?_eq_getElem lt, ?_⟩
        refine ConvRelIn.deltaUnfold (G := .kernel) sym _ e.envSealed
          (hE _ (Array.getElem?_eq_getElem lt)) ?_ rfl
        rw [hU]
        rcases allowed with a | a <;> simp [a]
      · cases h
    · cases h
  · cases h

/-! ## Congruence from earlier pairs -/

/-- One earlier pair per child, in order, naming exactly the two child handles. -/
@[expose] def checkKidsAt (verified : Array (Nat × Nat)) :
    List (Nat × Nat) → List (Nat × Nat) → List Nat → Bool
  | [], [], [] => true
  | (_, x) :: as, (_, y) :: bs, i :: is =>
    verified[i]? == some (x, y) && checkKidsAt verified as bs is
  | _, _, _ => false

/-- Two operator nodes with equal heads whose children are related pairwise by
earlier steps. A variable has no children to relate and is refused. -/
@[expose] def checkCongKids (nodes : Array AurmCamNode) (verified : Array (Nat × Nat))
    (l r : Nat) (idxs : List Nat) : Bool :=
  match nodes[l]?, nodes[r]? with
  | some (.opNode o ks w h), some b =>
    sameHead (.opNode o ks w h) b && checkKidsAt verified ks (camKids b) idxs
  | _, _ => false

theorem checkKidsAt_rel {R : Nat → Nat → Prop} {verified : Array (Nat × Nat)}
    (valid : ∀ (i : Nat) (p : Nat × Nat), verified[i]? = some p → R p.1 p.2) :
    ∀ (as bs : List (Nat × Nat)) (is : List Nat), checkKidsAt verified as bs is = true →
      PairRel R as bs
  | [], [], [], _ => .nil
  | (_, x) :: as, (_, y) :: bs, i :: is, h => by
    simp only [checkKidsAt, Bool.and_eq_true, beq_iff_eq] at h
    exact .cons (valid i (x, y) h.1) (checkKidsAt_rel valid as bs is h.2)
  | [], [], _ :: _, h => by simp [checkKidsAt] at h
  | [], _ :: _, _, h => by simp [checkKidsAt] at h
  | _ :: _, [], _, h => by simp [checkKidsAt] at h
  | _ :: _, _ :: _, [], h => by simp [checkKidsAt] at h

theorem checkCongKids_sound {nodes : Array AurmCamNode} {ts : Array ABT} (rb : Readback nodes ts)
    (E : Judge.GlobalEnv) (U : UnfoldSet) {verified : Array (Nat × Nat)}
    (valid : ∀ (i : Nat) (p : Nat × Nat), verified[i]? = some p → Rel ts E U p.1 p.2)
    {l r : Nat} {idxs : List Nat} (h : checkCongKids nodes verified l r idxs = true) :
    Rel ts E U l r := by
  unfold checkCongKids at h
  split at h
  · rename_i o ks w hd b hl hr
    simp only [Bool.and_eq_true] at h
    exact node_conv rb E U hl hr h.1 (checkKidsAt_rel valid _ _ _ h.2)
  · cases h

end Aurora.MicroKernel.AuroracMicro

end
