module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Proof.PresSquares.Knowledge
public import Aurora.Proof.ProvableCircuit
import all Aurora.Proof.ProvableCircuit.Compiler
import all Aurora.Proof.ProvableCircuit

/-!
# Knowledge accounting for the authenticated circuit zerocheck

The candidate wires and mask bank come from the same pre-challenge oracle.
The verifier never takes either of them as input. The terminal authenticator
may depend on both tapes and on every message. A terminal response differing
from the decoded oracle is charged on the same probability space as the
algebraic test, so there is no independence or zero-error hypothesis about it.
-/

set_option autoImplicit false
set_option backward.match.sparseCases false
public section

namespace Aurora.Exec.Circuit384

open Aurora.Prelude (CommRingModel)
open Aurora.Proof.ProvableCircuit Aurora.Proof.PresSquares
open Aurora.Proof.Soundcalc (ExactRat)
open Aurora.Proof.JaggedRound (Cancel nodup_iff)
open Aurora.Proof.BridgeCut (sumBadCard)

variable {R : Type} [DecidableEq R] (C : CommRingModel R)

/-- The sender sees the separation challenge and all earlier cubic rounds. -/
@[expose] def circuitPlayPass (c : ProvableCircuit R) (pub : Array R)
    (auth : List R → RoundLog R → Authenticate R)
    (finish : List R → RoundLog R → Opening R) (ts : List R) (tr : RoundLog R) : Bool :=
  verifyCircuitZerocheck C c pub (tauPoint C ts) (tr.map Prod.snd)
    (auth ts tr) ⟨tr,finish ts tr⟩

/-- Uniform tapes for separation and the adaptive cubic phase. Each ordered
pair of tapes appears once for a duplicate-free coin alphabet. -/
@[expose] def circuitMass (coins : List R) (pos : 0 < coins.length) (depth : Nat)
    (send : List R → RoundLog R → Words R) (event : List R → RoundLog R → Bool) : ExactRat :=
  let tapes := coinDraws coins depth
  let nz : 0 < tapes.length := by rw [coinDraws_card]; exact Nat.pow_pos pos
  ⟨countPairs tapes tapes (fun ts cs => event ts (play (send ts) cs)),
    tapes.length * tapes.length, Nat.mul_pos nz nz⟩

namespace CircuitRbr

/-- The statement in the second phase is the assignment fixed by the
commitment decoder. Every valid root witness has to be that very assignment. -/
@[expose] def input (c : ProvableCircuit R) (pub : Array R) (ts : List R) : PresObj where
  Stmt := Array R
  Wit _ := Array R
  Meaning wit := total C (columns C c pub wit (tauPoint C ts)) = C.zero

@[expose] def inputRel (c : ProvableCircuit R) (pub : Array R) (ts : List R) :
    Realizes (input C c pub ts) where
  valid wit w := w = wit ∧ total C (columns C c pub w (tauPoint C ts)) = C.zero
  exactMeaning wit := ⟨fun h => ⟨wit,rfl,h⟩,fun ⟨_,e,h⟩ => e ▸ h⟩

/-- The leaf records the same assignment and the public transcript. -/
@[expose] def output (c : ProvableCircuit R) (pub : Array R) (ts : List R)
    (pads : Pads R) (finish : RoundLog R → Opening R) : PresObj where
  Stmt := Array R × RoundLog R
  Wit _ := Array R
  Meaning t := finish t.2 = oracleOpening C (columns C c pub t.1 (tauPoint C ts))
    pads (t.2.map Prod.snd)

@[expose] def outputRel (c : ProvableCircuit R) (pub : Array R) (ts : List R)
    (pads : Pads R) (finish : RoundLog R → Opening R) :
    Realizes (output C c pub ts pads finish) where
  valid t w := w = t.1 ∧ finish t.2 =
    oracleOpening C (columns C c pub w (tauPoint C ts)) pads (t.2.map Prod.snd)
  exactMeaning t := ⟨fun h => ⟨t.1,rfl,h⟩,fun ⟨w,e,h⟩ => by subst w; exact h⟩

/-- Only the result carries the assignment. The acceptance decision is
exactly the public zerocheck. -/
@[expose] def receiver (c : ProvableCircuit R) (pub : Array R)
    (auth : List R → RoundLog R → Authenticate R)
    (finish : List R → RoundLog R → Opening R) (ts : List R) :
    Recv R (Words R) (Array R) (Array R × RoundLog R) where
  N := c.depth
  run wit tr := if circuitPlayPass C c pub auth finish ts tr then some (wit,tr) else none

/-- The receiver can only return the original assignment and transcript,
and it does so precisely when the public zerocheck accepts. -/
theorem receiver_exact (c : ProvableCircuit R) (pub wit : Array R)
    (auth : List R → RoundLog R → Authenticate R) (finish : List R → RoundLog R → Opening R)
    (ts : List R) (tr : RoundLog R) (out : Array R × RoundLog R) :
    (receiver C c pub auth finish ts).run wit tr = some out ↔
      circuitPlayPass C c pub auth finish ts tr = true ∧ (wit,tr) = out := by
  simp only [receiver]
  cases h : circuitPlayPass C c pub auth finish ts tr <;>
    simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq, reduceCtorEq,
      false_and, true_and]

@[expose] def ghost (dom : Cancel C) (c : ProvableCircuit R) (pub : Array R) (pads : Pads R)
    (auth : List R → RoundLog R → Authenticate R)
    (finish : List R → RoundLog R → Opening R) (ts : List R) :
    RbrKnowledgeGhost (inputRel C c pub ts) (outputRel C c pub ts pads (finish ts))
      (receiver C c pub auth finish ts) where
  Witness _ _ := Array R
  state wit tr w := w = wit ∧ replay C C.zero tr =
    maskedSum C (columns C c pub w (tauPoint C ts)) pads tr
  extractRoot _ w := some w
  extractRev _ _ _ _ w := w
  extractLeaf _ _ _ _ w := w
  emptyTranscript wit w h := by
    refine ⟨w,rfl,h.1,?_⟩
    have e := h.2
    rw [maskedSum, residual] at e
    change C.zero = C.add (total C (columns C c pub w (tauPoint C ts))) C.zero at e
    rw [C.add_zero] at e
    exact e.symm
  fullTranscript wit tr b run w len valid := by
    obtain ⟨ok,rfl⟩ := (receiver_exact C c pub wit auth finish ts tr b).mp run
    obtain ⟨e,he⟩ := valid
    refine ⟨e,?_⟩
    have eq := of_decide_eq_true (Bool.and_eq_true_iff.mp ok).2
    change replay C C.zero tr = readSeal C (eqAt C (tauPoint C ts : Fin c.depth → R)
      (atPoint C tr)) (finish ts tr) at eq
    change finish ts tr = oracleOpening C (columns C c pub w (tauPoint C ts))
      pads (tr.map Prod.snd) at he
    rw [he] at eq
    exact eq.trans (opening_exact C c pub w _ pads tr len)
  badCard _ := 3
  flip_bound_rev wit rev m lt L nd bad := by
    simp only [List.reverse_cons] at bad
    let tr := rev.reverse
    let f := columns C c pub wit (tauPoint C ts)
    cases L with
    | nil => exact Nat.zero_le _
    | cons x xs =>
      refine badRound_le C dom f pads C.zero tr lt m ?_ _ ((nodup_iff _).mp nd) ?_
      · intro live
        apply bad x (.head _)
        rintro ⟨w,pre,e,_⟩
        exact pre ⟨e,e.symm ▸ live⟩
      · intro y hy
        refine Decidable.of_not_not (fun wrong => bad y hy ?_)
        rintro ⟨w,_,e,post⟩
        subst w
        exact wrong post

/-- The backward map returns the decoded wire vector itself. In particular
the extractor cannot replace an assignment by a satisfying assignment to
the same public input after the verifier has drawn its challenges. -/
theorem extract_wires (dom : Cancel C) (c : ProvableCircuit R) (pub wit : Array R) (pads : Pads R)
    (auth : List R → RoundLog R → Authenticate R) (finish : List R → RoundLog R → Opening R)
    (ts : List R) (tr : RoundLog R)
    (run : (receiver C c pub auth finish ts).run wit tr = some (wit,tr)) :
    (ghost C dom c pub pads auth finish ts).extract wit tr (wit,tr) run wit = some wit := by
  let g := ghost C dom c pub pads auth finish ts
  have aux (xs : RoundLog R) : g.toRoot wit xs.reverse wit = some wit := by
    induction xs with
    | nil => rfl
    | cons z xs ih =>
      rcases z with ⟨m,x⟩
      exact (g.toRoot_reverse wit ((m,x)::xs) wit).trans
        ((g.toRoot_reverse wit xs wit).symm.trans ih)
  specialize aux tr.reverse
  rw [List.reverse_reverse] at aux
  exact aux

/-- For a separated assignment every successful, correctly opened transcript
is an extraction failure in the knowledge game. -/
private theorem separated (dom : Cancel C) (c : ProvableCircuit R) (pub wit : Array R)
    (pads : Pads R) (auth : List R → RoundLog R → Authenticate R)
    (finish : List R → RoundLog R → Opening R) (ts : List R)
    (sep : total C (columns C c pub wit (tauPoint C ts)) ≠ C.zero)
    (send : RoundLog R → Words R) (coins : List R) (nd : ListNodup coins) :
    let pass := circuitPlayPass C c pub auth finish ts
    let expected := fun tr : RoundLog R =>
      oracleOpening C (columns C c pub wit (tauPoint C ts)) pads (tr.map Prod.snd)
    let exactPass := fun tr => (pass tr && !c.evalClear C pub wit) &&
      !(pass tr && decide (finish ts tr ≠ expected tr))
    ((coinDraws coins c.depth).filter (fun cs => exactPass (play send cs))).length *
      coins.length ≤ 3 * c.depth * (coinDraws coins c.depth).length := by
  intro pass expected exactPass
  have sum (n : Nat) : sumBadCard (fun _ => 3) n = 3 * n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [sumBadCard, ih, Nat.mul_succ]
  rw [← sum]
  refine (ghost C dom c pub pads auth finish ts).adaptive_knowledge_count wit send coins nd exactPass ?_
  intro tr _ h
  obtain ⟨hp,hm⟩ := Bool.and_eq_true_iff.mp h
  have ok := (Bool.and_eq_true_iff.mp hp).1
  rw [ok, Bool.true_and, Bool.not_eq_true'] at hm
  have same := Decidable.of_not_not (of_decide_eq_false hm)
  have run : (receiver C c pub auth finish ts).run wit tr = some (wit,tr) :=
    (receiver_exact C c pub wit auth finish ts tr _).mpr ⟨ok,rfl⟩
  refine ⟨(wit,tr),run,wit,⟨rfl,same⟩,?_⟩
  rintro ⟨u,he,hu⟩
  rw [extract_wires] at he
  cases he
  exact sep hu.2

private theorem failed_row {X : Type} (ok : X → Bool) (rows : List X)
    (bad : rows.all ok = false) : ∃ g ∈ rows, ok g ≠ true := by
  induction rows with
  | nil => cases bad
  | cons g rest ih =>
    rw [List.all_cons] at bad
    cases h : ok g with
    | false => exact ⟨g,.head _,Bool.not_eq_true _ |>.mpr h⟩
    | true =>
      rw [h,Bool.true_and] at bad
      obtain ⟨x,hx,e⟩ := ih bad
      exact ⟨x,.tail _ hx,e⟩

/-- A violated row gives a concrete nonzero Boolean point of the table.
Find the row *value* in the materialized array. This works even if the
matrix has duplicate constraints. -/
private theorem nonzero (c : ProvableCircuit R) (pub wit : Array R)
    (bad : c.evalClear C pub wit = false) :
    ∃ y, (defect C ∘ triples C c pub wit) y ≠ C.zero := by
  unfold ProvableCircuit.evalClear at bad
  obtain ⟨g,hg,ne⟩ := failed_row _ _ bad
  let rows := c.rows.map fun x => x.eval C pub wit
  have hm : g.eval C pub wit ∈ rows := List.mem_map_of_mem hg
  obtain ⟨i,hi,he⟩ := List.getElem_of_mem hm
  have size : rows.length = c.rows.length := List.length_map _
  have bound : i < rows.toArray.size := by rw [List.size_toArray]; exact hi
  obtain ⟨y,hy⟩ := cubeIndex_surjective (m := c.depth) i
    (Nat.lt_of_lt_of_le (show i < c.rows.length by rw [←size]; exact hi) (circuitDepth_fits _))
  have eq : triples C c pub wit y = g.eval C pub wit := by
    change (rows.toArray[cubeIndex y]?).getD _ = _
    rw [hy, Array.getElem?_eq_getElem bound, List.getElem_toArray, he]
    rfl
  refine ⟨y,fun h => ne (decide_eq_true ?_)⟩
  rw [Function.comp_apply, eq, defect, CommRingModel.ringSub] at h
  exact (C.neg_unique h).trans (C.neg_neg _)

private theorem clean_count (dom : Cancel C) (c : ProvableCircuit R) (pub wit : Array R)
    (pads : Pads R) (auth : List R → RoundLog R → Authenticate R)
    (send : List R → RoundLog R → Words R) (finish : List R → RoundLog R → Opening R)
    (coins : List R) (nd : ListNodup coins) :
    let pass := circuitPlayPass C c pub auth finish
    let expected := fun ts tr => oracleOpening C (columns C c pub wit (tauPoint C ts))
      pads ((tr : RoundLog R).map Prod.snd)
    let tapes := coinDraws coins c.depth
    (tapes.flatMap fun ts => tapes.filter fun cs =>
      let tr := play (send ts) cs
      (pass ts tr && !c.evalClear C pub wit) &&
        !(pass ts tr && decide (finish ts tr ≠ expected ts tr))).length * coins.length ≤
      (c.depth + 3 * c.depth) * (tapes.length * tapes.length) := by
  intro pass expected tapes
  cases valid : c.evalClear C pub wit with
  | true =>
    have nil (xs : List (List R)) : xs.filter (fun _ => false) = [] := by
      induction xs with
      | nil => rfl
      | cons x xs ih => exact ih
    simp only [Bool.not_true, Bool.and_false, Bool.false_and, nil]
    rw [List.flatMap_eq_nil_iff.mpr (fun _ _ => rfl), List.length_nil, Nat.zero_mul]
    exact Nat.zero_le _
  | false =>
    rw [← valid]
    let f := defect C ∘ triples C c pub wit
    apply conditional_count_bound coins c.depth
      (fun ts => decide (Aurora.Proof.MBP.mle C f (tauPoint C ts) = C.zero))
    · exact tau_separation_bound C dom f (nonzero C c pub wit valid) coins ((nodup_iff _).mp nd)
    · intro ts _ sep
      exact separated C dom c pub wit pads auth finish ts
        (by rw [total_eq_mle]; exact of_decide_eq_false sep) (send ts) coins nd

private theorem filter_split {X : Type} (xs : List X) (bad loss : X → Bool) :
    (xs.filter bad).length ≤
      (xs.filter (fun x => bad x && !loss x)).length + (xs.filter loss).length := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    cases h : loss x <;> cases hb : bad x <;>
      simp only [List.filter_cons, h, hb, Bool.not_false, Bool.not_true, Bool.and_true,
        Bool.and_false, Bool.false_eq_true, ↓reduceIte, List.length_cons, Nat.succ_add]
    · exact ih
    · exact Nat.succ_le_succ ih
    · exact Nat.le.step ih
    · exact Nat.succ_le_succ ih

theorem pair_split {X Y : Type} (xs : List X) (ys : List Y) (bad loss : X → Y → Bool) :
    countPairs xs ys bad ≤
      countPairs xs ys (fun x y => bad x y && !loss x y) + countPairs xs ys loss := by
  unfold countPairs
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append]
    rw [Nat.add_add_add_comm]
    exact Nat.add_le_add (filter_split ys _ _) ih

end CircuitRbr

/-- Mass of accepted transcripts whose decoded assignment violates a gate.
The two algebraic phases together cost at most four challenges per variable.
The remaining term is an observable mismatch with the fixed oracle opening,
charged only on accepting transcripts. The terminal authenticator may depend
on both tapes and the final response. -/
theorem circuit_rbr_knowledge (dom : Cancel C) (c : ProvableCircuit R) (pub wit : Array R)
    (pads : Pads R) (auth : List R → RoundLog R → Authenticate R)
    (send : List R → RoundLog R → Words R) (finish : List R → RoundLog R → Opening R)
    (coins : List R) (nd : ListNodup coins) (pos : 0 < coins.length) :
    (circuitMass coins pos c.depth send (fun ts tr =>
      circuitPlayPass C c pub auth finish ts tr && !c.evalClear C pub wit)).le
      ((ExactRat.mkPos (c.depth + 3*c.depth) coins.length pos).add
        (circuitMass coins pos c.depth send (fun ts tr =>
          circuitPlayPass C c pub auth finish ts tr && decide
            (finish ts tr ≠ oracleOpening C (columns C c pub wit (tauPoint C ts))
              pads (tr.map Prod.snd))))) := by
  let tapes := coinDraws coins c.depth
  let pass := circuitPlayPass C c pub auth finish
  let bad := fun ts cs => pass ts (play (send ts) cs) && !c.evalClear C pub wit
  let loss := fun ts cs =>
    let tr := play (send ts) cs
    pass ts tr && decide (finish ts tr ≠
      oracleOpening C (columns C c pub wit (tauPoint C ts)) pads (tr.map Prod.snd))
  have split := CircuitRbr.pair_split tapes tapes bad loss
  have clean := CircuitRbr.clean_count C dom c pub wit pads auth send finish coins nd
  simp only [circuitMass, ExactRat.le, ExactRat.add, ExactRat.mkPos]
  rw [← Nat.mul_assoc]
  apply Nat.mul_le_mul_right
  refine Nat.le_trans (Nat.mul_le_mul_right _ split) ?_
  rw [Nat.add_mul]
  exact Nat.add_le_add_right clean _

open Aurora.Proof.MBP (intRingModel)
open Aurora.Proof.JaggedRound (cancel_int)

namespace CircuitRbr.Example

@[expose] def program := compileVProgToCircuit intRingModel 0 [.loadConst 1, .loadConst 0]
@[expose] def incorrect : Array Int := #[0,0]
@[expose] def coins : List Int := [0,1,2,3,4]
@[expose] def zeroPads : Pads Int := ⟨fun _ => (0,0,0),(0,0,0)⟩
@[expose] def send (_ : List Int) (_ : RoundLog Int) : Words Int := (0,0,0)
@[expose] def expected (ts : List Int) (tr : RoundLog Int) :=
  oracleOpening intRingModel (columns intRingModel program #[] incorrect (tauPoint intRingModel ts))
    zeroPads (tr.map Prod.snd)
@[expose] def auth (ts : List Int) (tr : RoundLog Int) :=
  matchOpening program #[] (tauPoint intRingModel ts) (tr.map Prod.snd) (expected ts tr)

private theorem nd : ListNodup coins := (nodup_iff _).mpr (by decide)

/-- The separation challenge 1 selects the satisfied second row.
The extractor returns the original incorrect assignment from a matching
leaf on this accepting transcript. -/
theorem recover_bad :
    let r := receiver intRingModel program #[] auth expected [1]
    let tr := play (send [1]) [0]
    ∃ run : r.run incorrect tr = some (incorrect,tr),
      (ghost intRingModel cancel_int program #[] zeroPads auth expected [1]).extract
        incorrect tr (incorrect,tr) run incorrect = some incorrect :=
  ⟨rfl,extract_wires intRingModel cancel_int program #[] incorrect zeroPads auth expected [1]
    (play (send [1]) [0]) rfl⟩

end CircuitRbr.Example

open CircuitRbr.Example

/-- The circuit has a satisfying assignment. The decoded table supplies
a wrong value for the first constant. For draws from five elements an
all-zero message with a matching response passes on six of 25 tapes,
namely every tape ending in 1 and the additional tape (1,0). -/
theorem circuit_knowledge_witness :
    let pass := circuitPlayPass intRingModel program #[] auth expected
    let mass := circuitMass coins (by decide) program.depth send
    let wrong := mass (fun ts tr => pass ts tr && !program.evalClear intRingModel #[] incorrect)
    let loss := mass (fun ts tr => pass ts tr && decide (expected ts tr ≠
      oracleOpening intRingModel (columns intRingModel program #[] incorrect (tauPoint intRingModel ts))
        zeroPads (tr.map Prod.snd)))
    program.evalClear intRingModel #[] #[1,0] = true ∧ program.evalClear intRingModel #[] incorrect = false ∧
    wrong.num = 6 ∧ wrong.den = 25 ∧ loss.num = 0 ∧
    wrong.le ((ExactRat.mkPos 4 5).add loss) := by
  intro pass mass wrong loss
  refine ⟨by decide, by decide, by decide, by decide, by decide, ?_⟩
  exact circuit_rbr_knowledge intRingModel cancel_int program #[] incorrect
    zeroPads auth send expected coins nd (by decide)

end Aurora.Exec.Circuit384
end
