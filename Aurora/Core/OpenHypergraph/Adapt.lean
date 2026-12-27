module
public import Aurora.Core.OpenHypergraph.Net
public import Aurora.Core.OpenHypergraph.OpticSound
import all Aurora.Core.OpenHypergraph.Net

/-! # Bending an optic into a single net

The combined arrow pairs each primal port with its cotangent. The reverse
wire space is disjoint from the forward one except at the shared residual
boundary. Adaptation groups each direction, then exchanges the two reverse
blocks with the CSR partial dagger.
-/

set_option backward.match.sparseCases false

public section
namespace Aurora.Core.OpenHypergraph
open Aurora.Core.Syntax

variable {Sig : AlgSig}

/-- Interleave the singleton blocks on an optic boundary. Empty blocks
are permitted at the end of either direction. -/
@[expose] def interleave : List Nat → List Nat → List Nat
  | x :: xs, y :: ys => x :: y :: interleave xs ys
  | [], ys => ys
  | xs, [] => xs

/-- Group an interleaved boundary into its two direction blocks. -/
@[expose] def uninterleave : Nat → Nat → List Nat → List Nat × List Nat
  | a + 1, b + 1, x :: y :: xs =>
    let (l, r) := uninterleave a b xs
    (x :: l, y :: r)
  | 0, _, xs => ([], xs)
  | _, _, xs => (xs, [])

theorem uninterleave_interleave (xs ys : List Nat) :
    uninterleave xs.length ys.length (interleave xs ys) = (xs, ys) := by
  induction xs generalizing ys with
  | nil => simp [uninterleave, interleave]
  | cons x xs ih =>
    cases ys with
    | nil => rfl
    | cons y ys => simp only [List.length_cons, interleave, uninterleave, ih]

/-- The reverse slots corresponding to tape entries are identified directly
with their forward producers. Only the other slots require new declarations. -/
@[expose] def glueWires (o : HOptic Sig) : Array (WireDecl Sig) × Array Nat :=
  let tape := (o.rev.inputs.zip o.residuals).foldl
    (fun t p => t.setIfInBounds p.1 (some p.2))
    (Array.replicate o.rev.wires.length none : Array (Option Nat))
  o.rev.wires.foldl (fun (st : Array (WireDecl Sig) × Array Nat) d =>
    match tape.getD st.2.size none with
    | some w => (st.1, st.2.push w)
    | none => (st.1.push d, st.2.push st.1.size)) (o.fwd.wires.toArray, #[])

@[expose] def rewire (f : Nat → Nat) (e : HEdge Sig) : HEdge Sig :=
  ⟨e.op, e.srcs.map f, e.tgts.map f⟩

/-- Interleaved source and target legs of the common cospan. -/
@[expose] def opticArrow (o : HOptic Sig) : HNet Sig :=
  let (ws, ren) := glueWires o
  let shift := fun w => ren.getD w (ws.size + w)
  let fb := o.fwd.outputs.take (o.fwd.outputs.length - o.residuals.length)
  let rb := (o.rev.inputs.drop o.residuals.length).map shift
  ⟨ws.toList, o.fwd.edges ++ o.rev.edges.map (rewire shift),
   interleave o.fwd.inputs (o.rev.outputs.map shift),
   o.fwd.padInputs ++ o.rev.padInputs.map shift, interleave fb rb⟩

/-- Bend the reverse direction without rewriting any incidence row. -/
@[expose] def bend (n : HNet Sig) (fa fb ra rb : Nat) : HNet Sig :=
  let s := uninterleave fa ra n.inputs
  let t := uninterleave fb rb n.outputs
  let grouped := { n with inputs := s.1 ++ s.2, outputs := t.1 ++ t.2 }
  let c := partialDagger (toHg grouped).core fa fb ra rb
  { n with inputs := c.s.table.toList, outputs := c.t.table.toList }

theorem bend_interleave (n : HNet Sig) (fa fb ra rb : List Nat) :
    bend { n with inputs := interleave fa ra, outputs := interleave fb rb }
      fa.length fb.length ra.length rb.length =
    { n with inputs := fa ++ rb, outputs := fb ++ ra } := by
  simp [bend, uninterleave_interleave, partialDagger, toHg]

/-- Compose the two legs over the residual interface. The external
arguments are primal inputs followed by output cotangents. -/
@[expose] def adapt (o : HOptic Sig) : HNet Sig :=
  bend (opticArrow o) o.fwd.inputs.length (o.fwd.outputs.length - o.residuals.length)
    o.rev.outputs.length (o.rev.inputs.length - o.residuals.length)

/-- The adapted cospan removes the internal tape, preserves the order of
each remaining port block and schedules every reverse edge after the primal. -/
theorem adapt_eq (o : HOptic Sig) :
    let (ws, ren) := glueWires o
    let shift := fun w => ren.getD w (ws.size + w)
    adapt o =
      ⟨ws.toList, o.fwd.edges ++ o.rev.edges.map (rewire shift),
       o.fwd.inputs ++ (o.rev.inputs.drop o.residuals.length).map shift,
       o.fwd.padInputs ++ o.rev.padInputs.map shift,
       o.fwd.outputs.take (o.fwd.outputs.length - o.residuals.length) ++
         o.rev.outputs.map shift⟩ := by
  let ws := (glueWires o).1
  let ren := (glueWires o).2
  let shift := fun w => ren.getD w (ws.size + w)
  let fb := o.fwd.outputs.take (o.fwd.outputs.length - o.residuals.length)
  let rb := (o.rev.inputs.drop o.residuals.length).map shift
  have b := bend_interleave (opticArrow o) o.fwd.inputs fb (o.rev.outputs.map shift) rb
  have hfb : fb.length = o.fwd.outputs.length - o.residuals.length :=
    (List.length_take).trans (Nat.min_eq_left (Nat.sub_le ..))
  have hrb : rb.length = o.rev.inputs.length - o.residuals.length := by simp [rb]
  rw [hfb, hrb, List.length_map] at b
  exact b

private theorem tape_fold_none (ps : List (Nat × Nat)) (a : Array (Option Nat)) (k : Nat)
    (hk : k ∉ ps.map Prod.fst) (ha : a.getD k none = none) :
    (ps.foldl (fun t p => t.setIfInBounds p.1 (some p.2)) a).getD k none = none := by
  induction ps generalizing a with
  | nil => exact ha
  | cons p ps ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at hk
    rw [List.foldl_cons]
    apply ih _ hk.2
    simp only [Array.getD_eq_getD_getElem?] at ha ⊢
    rw [Array.getElem?_setIfInBounds_ne (Ne.symm hk.1)]
    exact ha

private theorem glue_fold_fresh (tape : Array (Option Nat)) (base : Nat) :
    ∀ (ds : List (WireDecl Sig)) (st : Array (WireDecl Sig) × Array Nat),
      base ≤ st.1.size →
      (∀ k, k < st.2.size → tape.getD k none = none →
        base ≤ st.2.getD k 0 ∧ st.2.getD k 0 < st.1.size) →
      (∀ j k, j < k → k < st.2.size → tape.getD j none = none → tape.getD k none = none →
        st.2.getD j 0 < st.2.getD k 0) →
      let out := ds.foldl (fun (st : Array (WireDecl Sig) × Array Nat) d =>
        match tape.getD st.2.size none with
        | some w => (st.1, st.2.push w)
        | none => (st.1.push d, st.2.push st.1.size)) st
      base ≤ out.1.size ∧
      (∀ k, k < out.2.size → tape.getD k none = none →
        base ≤ out.2.getD k 0 ∧ out.2.getD k 0 < out.1.size) ∧
      (∀ j k, j < k → k < out.2.size → tape.getD j none = none → tape.getD k none = none →
        out.2.getD j 0 < out.2.getD k 0)
  | [], st, hBase, hBnd, hMono => ⟨hBase, hBnd, hMono⟩
  | d :: ds, st, hBase, hBnd, hMono => by
    rw [List.foldl_cons]
    cases hTape : tape.getD st.2.size none with
    | some w =>
      apply glue_fold_fresh tape base ds (st.1, st.2.push w) hBase
      · intro k hk hNone
        rw [Array.size_push] at hk
        by_cases hEq : k = st.2.size
        · subst hEq; rw [hTape] at hNone; cases hNone
        · have hLt : k < st.2.size := by omega
          have hGet : (st.2.push w).getD k 0 = st.2.getD k 0 := by
            simp [Array.getD_eq_getD_getElem?, Array.getElem?_push, Nat.ne_of_lt hLt]
          rw [hGet]
          exact hBnd k hLt hNone
      · intro j k hjk hk hNj hNk
        rw [Array.size_push] at hk
        by_cases hEq : k = st.2.size
        · subst hEq; rw [hTape] at hNk; cases hNk
        · have hkLt : k < st.2.size := by omega
          have hjLt : j < st.2.size := by omega
          have hGetJ : (st.2.push w).getD j 0 = st.2.getD j 0 := by
            simp [Array.getD_eq_getD_getElem?, Array.getElem?_push, Nat.ne_of_lt hjLt]
          have hGetK : (st.2.push w).getD k 0 = st.2.getD k 0 := by
            simp [Array.getD_eq_getD_getElem?, Array.getElem?_push, Nat.ne_of_lt hkLt]
          rw [hGetJ, hGetK]
          exact hMono j k hjk hkLt hNj hNk
    | none =>
      apply glue_fold_fresh tape base ds (st.1.push d, st.2.push st.1.size)
        (by rw [Array.size_push]; omega)
      · intro k hk hNone
        rw [Array.size_push] at hk ⊢
        by_cases hEq : k = st.2.size
        · subst hEq
          have hSelf : (st.2.push st.1.size).getD st.2.size 0 = st.1.size := by
            simp [Array.getD_eq_getD_getElem?]
          rw [hSelf]
          exact ⟨hBase, Nat.lt_succ_self _⟩
        · have hLt : k < st.2.size := by omega
          have hGet : (st.2.push st.1.size).getD k 0 = st.2.getD k 0 := by
            simp [Array.getD_eq_getD_getElem?, Array.getElem?_push, Nat.ne_of_lt hLt]
          rw [hGet]
          obtain ⟨h1, h2⟩ := hBnd k hLt hNone
          exact ⟨h1, Nat.lt_succ_of_lt h2⟩
      · intro j k hjk hk hNj hNk
        rw [Array.size_push] at hk
        have hjLt : j < st.2.size := by omega
        have hGetJ : (st.2.push st.1.size).getD j 0 = st.2.getD j 0 := by
          simp [Array.getD_eq_getD_getElem?, Array.getElem?_push, Nat.ne_of_lt hjLt]
        rw [hGetJ]
        by_cases hEq : k = st.2.size
        · subst hEq
          have hSelf : (st.2.push st.1.size).getD st.2.size 0 = st.1.size := by
            simp [Array.getD_eq_getD_getElem?]
          rw [hSelf]
          exact (hBnd j hjLt hNj).2
        · have hkLt : k < st.2.size := by omega
          have hGetK : (st.2.push st.1.size).getD k 0 = st.2.getD k 0 := by
            simp [Array.getD_eq_getD_getElem?, Array.getElem?_push, Nat.ne_of_lt hkLt]
          rw [hGetK]
          exact hMono j k hjk hkLt hNj hNk

private theorem zip_fst_mem_take {α β : Type} :
    ∀ (xs : List α) (ys : List β) {p : α × β}, p ∈ xs.zip ys → p.1 ∈ xs.take ys.length
  | [], _, _, h => by simp at h
  | _, [], _, h => by simp at h
  | x :: xs, y :: ys, p, h => by
    simp only [List.zip_cons_cons, List.mem_cons] at h
    simp only [List.length_cons, List.take_succ_cons, List.mem_cons]
    rcases h with rfl | h
    · exact Or.inl rfl
    · exact Or.inr (zip_fst_mem_take xs ys h)

/-- Adapting an optic whose forward inputs are in-bounds and duplicate-free and
whose reverse inputs are duplicate-free yields duplicate-free adapted inputs. -/
theorem adapt_inputs_nodup (o : HOptic Sig)
    (hFwdNd : o.fwd.inputs.Nodup)
    (hFwdBnd : ∀ w ∈ o.fwd.inputs, w < o.fwd.wires.length)
    (hRevNd : o.rev.inputs.Nodup) :
    (adapt o).inputs.Nodup := by
  rw [adapt_eq]
  dsimp only
  let tape := (o.rev.inputs.zip o.residuals).foldl
    (fun t p => t.setIfInBounds p.1 (some p.2))
    (Array.replicate o.rev.wires.length none : Array (Option Nat))
  let ws := (glueWires o).1
  let ren := (glueWires o).2
  let shift := fun w => ren.getD w (ws.size + w)
  obtain ⟨hBase, hBnd, hMono⟩ := glue_fold_fresh (Sig := Sig) tape o.fwd.wires.length
    o.rev.wires (o.fwd.wires.toArray, #[]) (by simp)
    (fun _ h => nomatch h) (fun _ _ _ h => nomatch h)
  change (o.fwd.inputs ++ (o.rev.inputs.drop o.residuals.length).map shift).Nodup
  have hSplitEq : o.rev.inputs.take o.residuals.length ++
      o.rev.inputs.drop o.residuals.length = o.rev.inputs := List.take_append_drop ..
  have hSplitNd := List.nodup_append.mp (hSplitEq ▸ hRevNd)
  have hDropNd : (o.rev.inputs.drop o.residuals.length).Nodup := hSplitNd.2.1
  have hNoneOnDrop : ∀ k ∈ o.rev.inputs.drop o.residuals.length, tape.getD k none = none := by
    intro k hk
    apply tape_fold_none
    · intro hMem
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hMem
      exact hSplitNd.2.2 p.1 (zip_fst_mem_take _ _ hp) p.1 hk rfl
    · simp [Array.getD_eq_getD_getElem?, Array.getElem?_replicate]
      split <;> rfl
  have hShiftGe : ∀ k, tape.getD k none = none → o.fwd.wires.length ≤ shift k := by
    intro k hNone
    by_cases hk : k < ren.size
    · have hEq : shift k = ren.getD k 0 := by
        simp [shift, Array.getD_eq_getD_getElem?, hk]
      rw [hEq]
      exact (hBnd k hk hNone).1
    · have hEq : shift k = ws.size + k := by
        simp [shift, Array.getD_eq_getD_getElem?, hk]
      rw [hEq]
      have hWsz : o.fwd.wires.length ≤ ws.size := hBase
      omega
  have hShiftLt : ∀ j k, j < k → tape.getD j none = none → tape.getD k none = none →
      shift j < shift k := by
    intro j k hjk hNj hNk
    by_cases hk : k < ren.size
    · have hj : j < ren.size := Nat.lt_trans hjk hk
      have hEqJ : shift j = ren.getD j 0 := by simp [shift, Array.getD_eq_getD_getElem?, hj]
      have hEqK : shift k = ren.getD k 0 := by simp [shift, Array.getD_eq_getD_getElem?, hk]
      rw [hEqJ, hEqK]
      exact hMono j k hjk hk hNj hNk
    · have hEqK : shift k = ws.size + k := by simp [shift, Array.getD_eq_getD_getElem?, hk]
      rw [hEqK]
      by_cases hj : j < ren.size
      · have hEqJ : shift j = ren.getD j 0 := by simp [shift, Array.getD_eq_getD_getElem?, hj]
        rw [hEqJ]
        have hLtWs := (hBnd j hj hNj).2
        change ren.getD j 0 < ws.size at hLtWs
        omega
      · have hEqJ : shift j = ws.size + j := by simp [shift, Array.getD_eq_getD_getElem?, hj]
        rw [hEqJ]
        omega
  have hMapNd : ((o.rev.inputs.drop o.residuals.length).map shift).Nodup := by
    refine List.Pairwise.map shift (R := fun a b => shift a ≠ shift b) (fun _ _ p => p)
      (List.Pairwise.imp_of_mem ?_ (List.nodup_iff_pairwise_ne.mp hDropNd))
    intro x y hx hy hne hEq
    rcases Nat.lt_trichotomy x y with hlt | heq | hgt
    · exact Nat.ne_of_lt (hShiftLt x y hlt (hNoneOnDrop x hx) (hNoneOnDrop y hy)) hEq
    · exact hne heq
    · exact Nat.ne_of_lt (hShiftLt y x hgt (hNoneOnDrop y hy) (hNoneOnDrop x hx)) hEq.symm
  refine List.nodup_append.mpr ⟨hFwdNd, hMapNd, ?_⟩
  intro x hx y hy hEq
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hy
  have hLt := hFwdBnd x hx
  have hGe := hShiftGe k (hNoneOnDrop k hk)
  omega

/-- Every graded net whose output ports carry algebraic declarations adapts via
`adapt (toOptic mask net)` to a single net with duplicate-free inputs, even when
output ports repeat. -/
theorem adapt_toOptic_inputs_nodup (mask : CutMask) (net : HNet Sig)
    (wf : wfGraded (toHg net) = true)
    (hAlg : ∀ w ∈ net.outputs, ∃ r, (net.wires[w]?).map WireDecl.ty = some (.alg r)) :
    (adapt (toOptic mask net)).inputs.Nodup := by
  have hFwdNd : (toOptic mask net).fwd.inputs.Nodup := (wfGraded_ordered wf).1
  have hValid := (Bool.and_eq_true_iff.mp wf).1
  have hSValid : Aurora.Exec.OpenHypergraph.ffValid (toHg net).core.s = true := by
    simp only [Aurora.Exec.OpenHypergraph.hgValid, Bool.and_eq_true] at hValid
    exact hValid.1.1.1.1.1.1.1.1.1
  have hFwdBnd : ∀ w ∈ (toOptic mask net).fwd.inputs, w < (toOptic mask net).fwd.wires.length := by
    have hIn : (toOptic mask net).fwd.inputs = net.inputs := rfl
    have hWs : (toOptic mask net).fwd.wires = net.wires := rfl
    intro w hw
    rw [hIn] at hw
    rw [hWs]
    have h := Aurora.Exec.OpenHypergraph.ffValid_iff.mp hSValid w (by simpa [toHg] using hw)
    simpa [toHg] using h
  exact adapt_inputs_nodup (toOptic mask net) hFwdNd hFwdBnd
    (toOptic_rev_inputs_nodup mask net hAlg)

/-- Bending the optic of `dupOutNet`, which exports wire `0` twice, gives a single net
whose inputs are duplicate-free. -/
theorem dupOutNet_adapt_inputs_nodup (r : Sig.Regime) :
    (adapt (toOptic #[] (dupOutNet (Sig := Sig) r))).inputs.Nodup :=
  adapt_toOptic_inputs_nodup #[] (dupOutNet (Sig := Sig) r) (dupOutNet_graded r) (fun w hw => by
    rcases List.mem_cons.mp hw with rfl | hw
    · exact ⟨r, rfl⟩
    · rcases List.mem_singleton.mp hw with rfl
      exact ⟨r, rfl⟩)

/-- At the `Fp61` regime the bent net of `dupOutNet` has inputs `[0, 2, 3]` and is graded. -/
theorem dupOutNet_adapt_fp61 :
    (adapt (toOptic #[] (dupOutNet (Sig := stdAlgSig) .fp61))).inputs = [0, 2, 3] ∧
    wfGraded (toHg (adapt (toOptic #[] (dupOutNet (Sig := stdAlgSig) .fp61)))) = true :=
  ⟨rfl, by rw [wfGraded, ofHg_toHg]; rfl⟩

end Aurora.Core.OpenHypergraph
end
