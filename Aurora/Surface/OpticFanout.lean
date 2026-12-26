module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Exec.OpenHypergraphCsr
public import Aurora.Exec.CatgradGraph

set_option autoImplicit false
set_option backward.match.sparseCases false

@[expose] public section

namespace Aurora.Surface.OpticVerifier

open Aurora.Prelude
open Aurora.Exec.OpenHypergraph

variable {R : Type}

theorem splitPorts_length : (ks vs : List Nat) → (splitPorts ks vs).length = ks.length
  | [], _ => rfl
  | _ :: ks, vs => congrArg Nat.succ (splitPorts_length ks (vs.drop _))

theorem splitPorts_flatten :
    (ks vs : List Nat) → ks.sum = vs.length → (splitPorts ks vs).flatten = vs
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | k :: ks, vs, h => by
    dsimp only [List.sum_cons] at h
    have hDrop : ks.sum = (vs.drop k).length := by
      rw [List.length_drop]
      omega
    dsimp only [splitPorts, List.flatten_cons]
    rw [splitPorts_flatten ks (vs.drop k) hDrop, List.take_append_drop]

private theorem zip3_flatMap_fst :
    (xs : List (DiffHgOp R)) → (as bs : List (List Nat)) →
    xs.length = as.length → as.length = bs.length →
    (xs.zip (as.zip bs)).flatMap (fun e => e.2.1) = as.flatten
  | [], [], [], _, _ => rfl
  | _ :: xs, a :: as, _ :: bs, h1, h2 => by
    simp only [List.zip_cons_cons, List.flatMap_cons, List.flatten_cons]
    rw [zip3_flatMap_fst xs as bs (Nat.succ.inj h1) (Nat.succ.inj h2)]
  | [], _ :: _, _, h1, _ => by cases h1
  | _ :: _, [], _, h1, _ => by cases h1
  | _ :: _, _ :: _, [], _, h2 => by cases h2

private theorem zip3_flatMap_snd :
    (xs : List (DiffHgOp R)) → (as bs : List (List Nat)) →
    xs.length = as.length → as.length = bs.length →
    (xs.zip (as.zip bs)).flatMap (fun e => e.2.2) = bs.flatten
  | [], [], [], _, _ => rfl
  | _ :: xs, _ :: as, b :: bs, h1, h2 => by
    simp only [List.zip_cons_cons, List.flatMap_cons, List.flatten_cons]
    rw [zip3_flatMap_snd xs as bs (Nat.succ.inj h1) (Nat.succ.inj h2)]
  | [], _ :: _, _, h1, _ => by cases h1
  | _ :: _, [], _, h1, _ => by cases h1
  | _ :: _, _ :: _, [], _, h2 => by cases h2

theorem hgEdges_srcs_flatten (g : DiffGraph R) (hv : hgValid g = true) :
    (hgEdges g).flatMap (fun e => e.2.1) = g.hs.values.table.toList := by
  simp only [hgValid, icValid, Bool.and_eq_true, beq_iff_eq] at hv
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _, hSumS⟩, _, _⟩, _⟩, _⟩, _⟩, _⟩, hLenS⟩, hLenT⟩ := hv
  have hPortLenS : (portRows g.hs).length = g.x.toList.length := by
    rw [portRows, splitPorts_length, Array.length_toList, Array.length_toList, hLenS]
  have hPortLenT : (portRows g.hs).length = (portRows g.ht).length := by
    rw [portRows, portRows, splitPorts_length, splitPorts_length,
      Array.length_toList, Array.length_toList, hLenS, hLenT]
  rw [hgEdges, zip3_flatMap_fst _ _ _ hPortLenS.symm hPortLenT, portRows,
    splitPorts_flatten _ _ (by simpa only [Array.sum_toList, Array.length_toList] using hSumS)]

theorem hgEdges_tgts_flatten (g : DiffGraph R) (hv : hgValid g = true) :
    (hgEdges g).flatMap (fun e => e.2.2) = g.ht.values.table.toList := by
  simp only [hgValid, icValid, Bool.and_eq_true, beq_iff_eq] at hv
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _, _⟩, _, hSumT⟩, _⟩, _⟩, _⟩, _⟩, hLenS⟩, hLenT⟩ := hv
  have hPortLenS : (portRows g.hs).length = g.x.toList.length := by
    rw [portRows, splitPorts_length, Array.length_toList, Array.length_toList, hLenS]
  have hPortLenT : (portRows g.hs).length = (portRows g.ht).length := by
    rw [portRows, portRows, splitPorts_length, splitPorts_length,
      Array.length_toList, Array.length_toList, hLenS, hLenT]
  rw [hgEdges, zip3_flatMap_snd _ _ _ hPortLenS.symm hPortLenT, portRows,
    splitPorts_flatten _ _ (by simpa only [Array.sum_toList, Array.length_toList] using hSumT)]

namespace Fanout

/-- Allocate one wire per use, in gate argument order and then result order.
An empty cursor rejects reads before a definition, including self-dependence. -/
def takeUses (next : Array (Option Nat)) : List Nat → Option (List Nat × Array (Option Nat))
  | [] => some ([], next)
  | w :: ws => do
    let p ← next[w]?.join
    let (rest, cursor') ← takeUses (next.setIfInBounds w (some (p + 1))) ws
    return (p :: rest, cursor')

/-- Register newly produced wires in `cursor`, emitting an explicit `.copy k` spider whenever
read multiplicity `k != 1` (including `0`-output drops for unused wires). -/
def bindTargets (demand : Array Nat) (cursor : Array (Option Nat))
    (edges : Array (DiffHgOp R × List Nat × List Nat)) (fresh : Nat) :
    List Nat → Option (Array (Option Nat) × Array (DiffHgOp R × List Nat × List Nat) × Nat)
  | [] => some (cursor, edges, fresh)
  | w :: ws => do
    guard (cursor.getD w none).isNone
    let k := demand.getD w 0
    let cursor' := cursor.setIfInBounds w (some (if k == 1 then w else fresh))
    if k != 1 then
      bindTargets demand cursor' (edges.push (.copy k, [w], List.range' fresh k)) (fresh + k) ws
    else
      bindTargets demand cursor' edges fresh ws

/-- Rewrite each gate's source ports through `takeUses` and register its target ports via `bindTargets`. -/
def copyEdges (demand : Array Nat) (cursor : Array (Option Nat))
    (edges : Array (DiffHgOp R × List Nat × List Nat)) (fresh : Nat) :
    List (DiffHgOp R × List Nat × List Nat) →
    Option (Array (Option Nat) × Array (DiffHgOp R × List Nat × List Nat) × Nat)
  | [] => some (cursor, edges, fresh)
  | e :: es => do
    guard (gateShaped e)
    let (args, cursor₁) ← takeUses cursor e.2.1
    let (cursor₂, edges₂, fresh₂) ←
      bindTargets demand cursor₁ (edges.push (e.1, args, e.2.2)) fresh e.2.2
    copyEdges demand cursor₂ edges₂ fresh₂ es

/-- Keep original producer IDs. Give a multiply read wire a contiguous block
of fresh targets immediately after its definition. Single uses keep their ID,
and drops get a nullary-output copy. The input boundary acts as the first
producer, so free variables and bound terms have identical sharing semantics.
The histogram, cursor pass and CSR packing each take linear work. -/
def insertCopies (g : DiffGraph R) : Option (DiffGraph R) := do
  guard (hgValid g)
  let demand := wireCounts g.w.size (wireReaders g)
  let inputs := g.s.table.toList
  let (c₀, es₀, f₀) ← bindTargets demand (Array.replicate g.w.size none) #[] g.w.size inputs
  let (c₁, es₁, f₁) ← copyEdges demand c₀ es₀ f₀ (hgEdges g)
  let (outputs, _) ← takeUses c₁ g.t.table.toList
  return packHg f₁ inputs outputs es₁.toList

private structure CursorInv (n₀ : Nat) (demand : Array Nat) (v : Nat → R)
    (c : Array (Option Nat)) (rem : List Nat) (fresh : Nat) (u : Nat → R) : Prop where
  cSize    : c.size = n₀
  freshGe  : n₀ ≤ fresh
  baseEq   : ∀ w < n₀, u w = v w
  remBound : ∀ w < n₀, rem.count w ≤ demand.getD w 0
  slotsOk  : ∀ w p, c[w]? = some (some p) →
               w < n₀ ∧ ∀ j < rem.count w, p + j < fresh ∧ u (p + j) = v w

private def EdgesInv (C : CommRingModel R) (fresh : Nat) (u : Nat → R)
    (es : List (DiffHgOp R × List Nat × List Nat)) : Prop :=
  ∀ e ∈ es, (∀ s ∈ e.2.1, s < fresh) ∧ (∀ t ∈ e.2.2, t < fresh) ∧
    e.2.2.map u = gate C e.1 (e.2.1.map u)

private def gf2RingModel : CommRingModel Bool where
  zero := false
  one := true
  add := xor
  mul := and
  neg := id
  add_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  add_comm a b := by cases a <;> cases b <;> rfl
  zero_add a := by cases a <;> rfl
  add_zero a := by cases a <;> rfl
  add_left_neg a := by cases a <;> rfl
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  mul_comm a b := by cases a <;> cases b <;> rfl
  one_mul a := by cases a <;> rfl
  mul_one a := by cases a <;> rfl
  zero_mul a := by cases a <;> rfl
  mul_zero a := by cases a <;> rfl
  left_distrib a b c := by cases a <;> cases b <;> cases c <;> rfl
  right_distrib a b c := by cases a <;> cases b <;> cases c <;> rfl

private theorem fanout_inv_witness :
    CursorInv (R := Nat) 1 #[1] (fun i => i + 7) #[some 0] [0] 1 (fun i => i + 7) ∧
    EdgesInv (R := Bool) gf2RingModel 1 (fun _ => true) [(.const true, [], [0])] := by
  refine ⟨⟨rfl, Nat.le_refl 1, fun _ _ => rfl, ?_, ?_⟩, ?_⟩
  · intro w hw
    obtain rfl : w = 0 := by omega
    decide
  · intro w p hc
    cases w with
    | zero =>
      cases Option.some.inj (Option.some.inj hc)
      refine ⟨Nat.zero_lt_one, fun j hj => ?_⟩
      have hj0 : j = 0 := by
        have hCnt : ([0] : List Nat).count 0 = 1 := rfl
        rw [hCnt] at hj
        omega
      subst hj0
      exact ⟨Nat.zero_lt_one, rfl⟩
    | succ k =>
      have hNone : (#[some 0] : Array (Option Nat))[k + 1]? = none :=
        Array.getElem?_eq_none (by show 1 ≤ k + 1; omega)
      rw [hNone] at hc
      cases hc
  · intro e he
    rcases List.mem_singleton.mp he with rfl
    refine ⟨(fun _ hs => nomatch hs), ?_, rfl⟩
    intro t ht
    rcases List.mem_singleton.mp ht with rfl
    exact Nat.zero_lt_one

private theorem edgesInv_mono {C : CommRingModel R} {f₁ f₂ : Nat} {u₁ u₂ : Nat → R}
    {es : List (DiffHgOp R × List Nat × List Nat)}
    (hInv : EdgesInv C f₁ u₁ es) (hLe : f₁ ≤ f₂) (hAgree : ∀ x < f₁, u₂ x = u₁ x) :
    EdgesInv C f₂ u₂ es := by
  intro e he
  obtain ⟨hSrc, hTgt, hEq⟩ := hInv e he
  refine ⟨fun s hs => Nat.lt_of_lt_of_le (hSrc s hs) hLe,
    fun t ht => Nat.lt_of_lt_of_le (hTgt t ht) hLe, ?_⟩
  have hMapT : e.2.2.map u₂ = e.2.2.map u₁ :=
    List.map_congr_left (fun t ht => hAgree t (hTgt t ht))
  have hMapS : e.2.1.map u₂ = e.2.1.map u₁ :=
    List.map_congr_left (fun s hs => hAgree s (hSrc s hs))
  rw [hMapT, hMapS, hEq]

private theorem map_range'_const (val : R) (u : Nat → R) :
    (start k : Nat) → (∀ i < k, u (start + i) = val) →
    (List.range' start k).map u = List.replicate k val
  | _, 0, _ => rfl
  | start, k + 1, h => by
    rw [List.range'_succ, List.map_cons, List.replicate_succ]
    have h0 : u start = val := by simpa only [Nat.add_zero] using h 0 (Nat.zero_lt_succ k)
    rw [h0]
    apply congrArg (List.cons val)
    exact map_range'_const val u (start + 1) k (fun i hi => by
      have h1 := h (i + 1) (Nat.succ_lt_succ hi)
      simpa only [Nat.add_assoc, Nat.add_comm 1 i] using h1)

private theorem bindTargets_inv (C : CommRingModel R) (n₀ : Nat) (demand : Array Nat)
    (v : Nat → R) (rem : List Nat) :
    (targets : List Nat) →
    (c c' : Array (Option Nat)) →
    (es es' : Array (DiffHgOp R × List Nat × List Nat)) →
    (fresh fresh' : Nat) → (u : Nat → R) →
    (∀ w ∈ targets, w < n₀) →
    CursorInv n₀ demand v c rem fresh u →
    EdgesInv C fresh u es.toList →
    bindTargets demand c es fresh targets = some (c', es', fresh') →
    ∃ u' : Nat → R,
      fresh ≤ fresh' ∧
      (∀ x < fresh, u' x = u x) ∧
      CursorInv n₀ demand v c' rem fresh' u' ∧
      EdgesInv C fresh' u' es'.toList
  | [], c, c', es, es', fresh, fresh', u, _, hC, hE, hRun => by
    cases Option.some.inj hRun
    exact ⟨u, Nat.le_refl fresh, fun _ _ => rfl, hC, hE⟩
  | w :: ws, c, c', es, es', fresh, fresh', u, hTgtBound, hC, hE, hRun => by
    have hw : w < n₀ := hTgtBound w (.head _)
    have hRestBound : ∀ x ∈ ws, x < n₀ := fun x hx => hTgtBound x (.tail _ hx)
    have hwSize : w < c.size := hC.cSize.symm ▸ hw
    dsimp only [bindTargets] at hRun
    obtain ⟨_, _, hRun⟩ := Option.bind_eq_some_iff.mp hRun
    let k := demand.getD w 0
    by_cases hk : (k != 1) = true
    · rw [ite_eq_left hk] at hRun
      let u₁ : Nat → R := fun x => if fresh ≤ x ∧ x < fresh + k then v w else u x
      have hAgree₁ : ∀ x < fresh, u₁ x = u x := by
        intro x hx
        have hNot : ¬ (fresh ≤ x ∧ x < fresh + k) := fun h => Nat.not_lt_of_ge h.1 hx
        exact ite_eq_right hNot
      have hC₁ : CursorInv n₀ demand v (c.setIfInBounds w (some (if k == 1 then w else fresh)))
          rem (fresh + k) u₁ := by
        have hkFalse : (k == 1) = false := by
          cases hEq : (k == 1) with
          | false => rfl
          | true => rw [bne, hEq] at hk; cases hk
        refine ⟨by rw [Array.size_setIfInBounds, hC.cSize],
          Nat.le_trans hC.freshGe (Nat.le_add_right fresh k),
          fun x hx => (hAgree₁ x (Nat.lt_of_lt_of_le hx hC.freshGe)).trans (hC.baseEq x hx),
          hC.remBound, ?_⟩
        intro x p hLk
        by_cases hwx : w = x
        · subst hwx
          rw [Array.getElem?_setIfInBounds_self_of_lt hwSize] at hLk
          have hpEq : (if k == 1 then w else fresh) = p := Option.some.inj (Option.some.inj hLk)
          rw [ite_eq_right (by rw [hkFalse]; decide)] at hpEq
          subst hpEq
          refine ⟨hw, fun j hj => ?_⟩
          have hjK : j < k := Nat.lt_of_lt_of_le hj (hC.remBound w hw)
          have hIn : fresh ≤ fresh + j ∧ fresh + j < fresh + k :=
            ⟨Nat.le_add_right fresh j, Nat.add_lt_add_left hjK fresh⟩
          exact ⟨hIn.2, ite_eq_left hIn⟩
        · rw [Array.getElem?_setIfInBounds_ne hwx] at hLk
          obtain ⟨hxLt, hSlots⟩ := hC.slotsOk x p hLk
          refine ⟨hxLt, fun j hj => ?_⟩
          obtain ⟨hLtF, hVal⟩ := hSlots j hj
          exact ⟨Nat.lt_of_lt_of_le hLtF (Nat.le_add_right fresh k),
            (hAgree₁ (p + j) hLtF).trans hVal⟩
      have hE₁ : EdgesInv C (fresh + k) u₁ (es.push (.copy k, [w], List.range' fresh k)).toList := by
        rw [Array.toList_push]
        intro e he
        rcases List.mem_append.mp he with heOld | heNew
        · exact edgesInv_mono hE (Nat.le_add_right fresh k) hAgree₁ e heOld
        · obtain rfl : e = (.copy k, [w], List.range' fresh k) := List.mem_singleton.mp heNew
          refine ⟨?_, ?_, ?_⟩
          · intro s hs
            obtain rfl := List.mem_singleton.mp hs
            exact Nat.lt_of_lt_of_le hw (Nat.le_trans hC.freshGe (Nat.le_add_right fresh k))
          · intro t ht
            obtain ⟨i, hi, rfl⟩ := List.mem_range'.mp ht
            rw [Nat.one_mul]
            exact Nat.add_lt_add_left hi fresh
          · simp only [List.map_cons, List.map_nil, gate, List.headD_cons]
            have huw : u₁ w = v w :=
              (hAgree₁ w (Nat.lt_of_lt_of_le hw hC.freshGe)).trans (hC.baseEq w hw)
            rw [huw]
            exact map_range'_const (v w) u₁ fresh k (fun i hi =>
              ite_eq_left ⟨Nat.le_add_right fresh i, Nat.add_lt_add_left hi fresh⟩)
      obtain ⟨u₂, hF₂, hAg₂, hC₂, hE₂⟩ :=
        bindTargets_inv C n₀ demand v rem ws _ c' _ es' (fresh + k) fresh' u₁
          hRestBound hC₁ hE₁ hRun
      exact ⟨u₂, Nat.le_trans (Nat.le_add_right fresh k) hF₂,
        fun x hx => (hAg₂ x (Nat.lt_of_lt_of_le hx (Nat.le_add_right fresh k))).trans (hAgree₁ x hx),
        hC₂, hE₂⟩
    · rw [ite_eq_right hk] at hRun
      have hkOne : k = 1 := by
        cases hEq : (k == 1) with
        | true => exact eq_of_beq hEq
        | false => rw [bne, hEq] at hk; cases hk rfl
      have hkTrue : (k == 1) = true := beq_iff_eq.mpr hkOne
      have hC₁ : CursorInv n₀ demand v (c.setIfInBounds w (some (if k == 1 then w else fresh)))
          rem fresh u := by
        refine ⟨by rw [Array.size_setIfInBounds, hC.cSize], hC.freshGe, hC.baseEq, hC.remBound, ?_⟩
        intro x p hLk
        by_cases hwx : w = x
        · subst hwx
          rw [Array.getElem?_setIfInBounds_self_of_lt hwSize] at hLk
          have hpEq : p = (if k == 1 then w else fresh) := (Option.some.inj (Option.some.inj hLk)).symm
          rw [ite_eq_left hkTrue] at hpEq
          subst hpEq
          refine ⟨hw, fun j hj => ?_⟩
          have hj1 : j < 1 := hkOne ▸ Nat.lt_of_lt_of_le hj (hC.remBound p hw)
          obtain rfl : j = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hj1)
          rw [Nat.add_zero]
          exact ⟨Nat.lt_of_lt_of_le hw hC.freshGe, hC.baseEq p hw⟩
        · rw [Array.getElem?_setIfInBounds_ne hwx] at hLk
          exact hC.slotsOk x p hLk
      exact bindTargets_inv C n₀ demand v rem ws _ c' es es' fresh fresh' u
        hRestBound hC₁ hE hRun

private theorem takeUses_inv (n₀ : Nat) (demand : Array Nat) (v : Nat → R)
    (tailRem : List Nat) (fresh : Nat) (u : Nat → R) :
    (ports : List Nat) → (c c' : Array (Option Nat)) → (args : List Nat) →
    CursorInv n₀ demand v c (ports ++ tailRem) fresh u →
    takeUses c ports = some (args, c') →
    (∀ a ∈ args, a < fresh) ∧ args.map u = ports.map v ∧
    CursorInv n₀ demand v c' tailRem fresh u
  | [], c, c', args, hC, hRun => by
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hRun)
    exact ⟨(fun _ h => nomatch h), rfl, hC⟩
  | w :: ws, c, c', args, hC, hRun => by
    letI : LawfulBEq Nat := {
      rfl := fun {x} => decide_eq_true (rfl : x = x)
      eq_of_beq := fun h => of_decide_eq_true h
    }
    dsimp only [takeUses] at hRun
    obtain ⟨p, hpJoin, hRun⟩ := Option.bind_eq_some_iff.mp hRun
    obtain ⟨⟨restArgs, cFinal⟩, hRec, hRet⟩ := Option.bind_eq_some_iff.mp hRun
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hRet)
    have hcLk : c[w]? = some (some p) := Option.join_eq_some_iff.mp hpJoin
    rw [List.cons_append] at hC
    obtain ⟨hwLt, hSlotsW⟩ := hC.slotsOk w p hcLk
    have hPos : 0 < (w :: (ws ++ tailRem)).count w := by
      rw [List.count_cons_self]
      exact Nat.zero_lt_succ _
    obtain ⟨hpFresh, hupEq⟩ := hSlotsW 0 hPos
    rw [Nat.add_zero] at hpFresh hupEq
    have hwSize : w < c.size := hC.cSize.symm ▸ hwLt
    have hCNext : CursorInv n₀ demand v (c.setIfInBounds w (some (p + 1))) (ws ++ tailRem) fresh u := by
      refine ⟨by rw [Array.size_setIfInBounds, hC.cSize], hC.freshGe, hC.baseEq, ?_, ?_⟩
      · intro x hx
        refine Nat.le_trans ?_ (hC.remBound x hx)
        rw [List.count_cons]
        exact Nat.le_add_right _ _
      · intro x q hLk
        by_cases hwx : w = x
        · subst hwx
          rw [Array.getElem?_setIfInBounds_self_of_lt hwSize] at hLk
          obtain rfl : p + 1 = q := Option.some.inj (Option.some.inj hLk)
          refine ⟨hwLt, fun j hj => ?_⟩
          have hj1 : j + 1 < (w :: (ws ++ tailRem)).count w := by
            rw [List.count_cons_self]
            exact Nat.succ_lt_succ hj
          simpa only [Nat.add_assoc, Nat.add_comm 1 j] using hSlotsW (j + 1) hj1
        · rw [Array.getElem?_setIfInBounds_ne hwx] at hLk
          obtain ⟨hxLt, hSlotsX⟩ := hC.slotsOk x q hLk
          refine ⟨hxLt, fun j hj => hSlotsX j ?_⟩
          rwa [List.count_cons_of_ne hwx]
    obtain ⟨hRestFresh, hRestMap, hCFinal⟩ :=
      takeUses_inv n₀ demand v tailRem fresh u ws _ cFinal restArgs hCNext hRec
    refine ⟨?_, ?_, hCFinal⟩
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | hTail
      · exact hpFresh
      · exact hRestFresh a hTail
    · rw [List.map_cons, List.map_cons, hupEq, hRestMap]

private theorem copyEdges_inv (C : CommRingModel R) (n₀ : Nat) (demand : Array Nat)
    (v : Nat → R) (tailOut : List Nat) :
    (rows : List (DiffHgOp R × List Nat × List Nat)) →
    (c c' : Array (Option Nat)) →
    (es es' : Array (DiffHgOp R × List Nat × List Nat)) →
    (fresh fresh' : Nat) → (u : Nat → R) →
    (∀ e ∈ rows, (∀ t ∈ e.2.2, t < n₀) ∧ e.2.2.map v = gate C e.1 (e.2.1.map v)) →
    CursorInv n₀ demand v c (rows.flatMap (fun e => e.2.1) ++ tailOut) fresh u →
    EdgesInv C fresh u es.toList →
    copyEdges demand c es fresh rows = some (c', es', fresh') →
    ∃ u' : Nat → R,
      fresh ≤ fresh' ∧
      (∀ x < fresh, u' x = u x) ∧
      CursorInv n₀ demand v c' tailOut fresh' u' ∧
      EdgesInv C fresh' u' es'.toList
  | [], c, c', es, es', fresh, fresh', u, _, hC, hE, hRun => by
    cases Option.some.inj hRun
    exact ⟨u, Nat.le_refl fresh, fun _ _ => rfl, hC, hE⟩
  | e :: rows, c, c', es, es', fresh, fresh', u, hRows, hC, hE, hRun => by
    dsimp only [copyEdges] at hRun
    obtain ⟨_, _, hRun⟩ := Option.bind_eq_some_iff.mp hRun
    obtain ⟨⟨args, c₁⟩, hTake, hRun⟩ := Option.bind_eq_some_iff.mp hRun
    obtain ⟨⟨c₂, es₂, fresh₂⟩, hBind, hRec⟩ := Option.bind_eq_some_iff.mp hRun
    rw [List.flatMap_cons, List.append_assoc] at hC
    obtain ⟨hArgsFresh, hArgsMap, hC₁⟩ :=
      takeUses_inv n₀ demand v (rows.flatMap (fun r => r.2.1) ++ tailOut) fresh u e.2.1 c c₁ args hC hTake
    obtain ⟨hETgtLt, hEGate⟩ := hRows e (.head _)
    have hEWithGate : EdgesInv C fresh u (es.push (e.1, args, e.2.2)).toList := by
      rw [Array.toList_push]
      intro r hr
      rcases List.mem_append.mp hr with hrOld | hrNew
      · exact hE r hrOld
      · obtain rfl := List.mem_singleton.mp hrNew
        refine ⟨hArgsFresh, fun t ht => Nat.lt_of_lt_of_le (hETgtLt t ht) hC₁.freshGe, ?_⟩
        have hMapT : e.2.2.map u = e.2.2.map v :=
          List.map_congr_left (fun t ht => hC₁.baseEq t (hETgtLt t ht))
        rw [hMapT, hArgsMap, hEGate]
    obtain ⟨u₂, hF₂, hAg₂, hC₂, hE₂⟩ :=
      bindTargets_inv C n₀ demand v (rows.flatMap (fun r => r.2.1) ++ tailOut) e.2.2
        c₁ c₂ (es.push (e.1, args, e.2.2)) es₂ fresh fresh₂ u hETgtLt hC₁ hEWithGate hBind
    obtain ⟨u₃, hF₃, hAg₃, hC₃, hE₃⟩ :=
      copyEdges_inv C n₀ demand v tailOut rows c₂ c' es₂ es' fresh₂ fresh' u₂
        (fun r hr => hRows r (.tail _ hr)) hC₂ hE₂ hRec
    exact ⟨u₃, Nat.le_trans hF₂ hF₃,
      fun x hx => (hAg₃ x (Nat.lt_of_lt_of_le hx hF₂)).trans (hAg₂ x hx), hC₃, hE₃⟩

end Fanout

/-- Normalize a topologically ordered CSR graph before reverse compilation.
Reject malformed rows, duplicate writers and missing producers. -/
def explicitCopies (g : DiffGraph R) : Option (DiffGraph R) := do
  let h ← Fanout.insertCopies g
  if monogamousHypergraphOk h then some h else none

theorem explicitCopies_monogamous {g h : DiffGraph R} (ok : explicitCopies g = some h) :
    monogamousHypergraphOk h = true := by
  unfold explicitCopies at ok
  obtain ⟨h', _, he⟩ := Option.bind_eq_some_iff.mp ok
  split at he
  · cases Option.some.inj he
    assumption
  · contradiction

/-- Every wire valuation `v` satisfying the gate equations of `g` lifts across `explicitCopies`
to a wire valuation `u` on `h` with the exact same input wires, input values, output port values,
and gate equations on every row of `hgEdges h` (including synthesized `.copy k` fan-out spiders). -/
theorem explicitCopies_lift_solution (C : CommRingModel R) (g h : DiffGraph R)
    (v : Nat → R) (ok : explicitCopies g = some h)
    (he : ∀ e ∈ hgEdges g, e.2.2.map v = gate C e.1 (e.2.1.map v)) :
    ∃ u : Nat → R,
      h.s.table.toList = g.s.table.toList ∧
      (∀ w ∈ g.s.table.toList, u w = v w) ∧
      h.t.table.toList.map u = g.t.table.toList.map v ∧
      ∀ e ∈ hgEdges h, e.2.2.map u = gate C e.1 (e.2.1.map u) := by
  unfold explicitCopies at ok
  obtain ⟨h', hIns, hMono⟩ := Option.bind_eq_some_iff.mp ok
  split at hMono
  case isFalse => contradiction
  cases Option.some.inj hMono
  unfold Fanout.insertCopies at hIns
  obtain ⟨_, hGuardValid, hIns⟩ := Option.bind_eq_some_iff.mp hIns
  have hv : hgValid g = true := by
    unfold guard at hGuardValid
    split at hGuardValid
    · assumption
    · contradiction
  obtain ⟨⟨c₀, es₀, f₀⟩, hBind₀, hIns⟩ := Option.bind_eq_some_iff.mp hIns
  obtain ⟨⟨c₁, es₁, f₁⟩, hCopy, hIns⟩ := Option.bind_eq_some_iff.mp hIns
  obtain ⟨⟨outputs, c₂⟩, hOut, hPack⟩ := Option.bind_eq_some_iff.mp hIns
  cases Option.some.inj hPack
  obtain ⟨hWritersLt, _⟩ := hgValid_wire_bounds g hv
  have hInputsLt : ∀ w ∈ g.s.table.toList, w < g.w.size :=
    fun w hw => hWritersLt w (Array.mem_append.mpr (.inl (Array.mem_toList_iff.mp hw)))
  have hTgtsLt : ∀ e ∈ hgEdges g, ∀ t ∈ e.2.2, t < g.w.size := by
    intro e heMem t htMem
    have hInFlat : t ∈ (hgEdges g).flatMap (fun r => r.2.2) :=
      List.mem_flatMap.mpr ⟨e, heMem, htMem⟩
    rw [hgEdges_tgts_flatten g hv] at hInFlat
    exact hWritersLt t (Array.mem_append.mpr (.inr (Array.mem_toList_iff.mp hInFlat)))
  let demand := wireCounts g.w.size (wireReaders g)
  let allRem := (hgEdges g).flatMap (fun e => e.2.1) ++ g.t.table.toList
  have hAllRemEq : allRem = (wireReaders g).toList := by
    unfold allRem wireReaders
    rw [Array.toList_append, hgEdges_srcs_flatten g hv]
  have hInitC : Fanout.CursorInv g.w.size demand v
      (Array.replicate g.w.size none) allRem g.w.size v := by
    refine ⟨Array.size_replicate, Nat.le_refl _, fun _ _ => rfl, ?_, ?_⟩
    · intro w hw
      rw [hAllRemEq, ← wireCounts_eq g.w.size (wireReaders g) w hw]
      exact Nat.le_refl _
    · intro w p hLk
      rw [Array.getElem?_replicate] at hLk
      split at hLk <;> cases hLk
  have hInitE : Fanout.EdgesInv C g.w.size v (#[] : Array (DiffHgOp R × List Nat × List Nat)).toList :=
    fun _ h => nomatch h
  obtain ⟨u₀, _, _, hC₀, hE₀⟩ :=
    Fanout.bindTargets_inv C g.w.size demand v allRem g.s.table.toList
      (Array.replicate g.w.size none) c₀ #[] es₀ g.w.size f₀ v hInputsLt hInitC hInitE hBind₀
  obtain ⟨u₁, _, _, hC₁, hE₁⟩ :=
    Fanout.copyEdges_inv C g.w.size demand v g.t.table.toList (hgEdges g)
      c₀ c₁ es₀ es₁ f₀ f₁ u₀ (fun e heMem => ⟨hTgtsLt e heMem, he e heMem⟩) hC₀ hE₀ hCopy
  have hC₁Nil : Fanout.CursorInv g.w.size demand v c₁ (g.t.table.toList ++ []) f₁ u₁ := by
    simpa only [List.append_nil] using hC₁
  obtain ⟨_, hOutMap, _⟩ :=
    Fanout.takeUses_inv g.w.size demand v [] f₁ u₁ g.t.table.toList c₁ c₂ outputs hC₁Nil hOut
  refine ⟨u₁, ?_, ?_, ?_, ?_⟩
  · simp only [packHg, List.toList_toArray]
  · intro w hw
    exact hC₁.baseEq w (hInputsLt w hw)
  · simpa only [packHg, List.toList_toArray] using hOutMap
  · intro e heMem
    rw [hgEdges_pack] at heMem
    exact (hE₁ e heMem).2.2

end Aurora.Surface.OpticVerifier

end
