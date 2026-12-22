module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Lithium.ZkBook.R1Constraints
public import Aurora.Lithium.BasicJudges

/-! # Reverse unit propagation as rank-one rows

The formula is public and enters through the public inputs, one packed
word per clause. The derived clauses and the hints are private wires.
Each hint slot selects one clause of the current database through a
one-hot selector, removes the literals falsified by the current units,
shows that at most one literal remains, and adds it to the units. The
last slot of every step must leave no literal, and the last derived
clause must be empty.

A clause is a mask over literal indices `2 * var` (positive) and
`2 * var + 1` (negative). `clauseOf` lists a mask in index order, which
is the form the host checker `runLratSteps` is run on.
-/

set_option autoImplicit false

public section

namespace Aurora.Lithium.ZkCircuit

open Aurora.Exec.FieldsSoA
open Aurora.Proof.ProvableCircuit

attribute [local instance] lexOrd

/-! ## Literal indices and clause masks -/

@[expose] def litOf (j : Nat) : CnfLit := ⟨j / 2, j % 2 == 0⟩
@[expose] def litIx (l : CnfLit) : Nat := 2 * l.var + (if l.pos then 0 else 1)
/-- Index of the complementary literal. -/
@[expose] def negIx (j : Nat) : Nat := if j % 2 = 0 then j + 1 else j - 1

theorem litIx_litOf (j : Nat) : litIx (litOf j) = j := by
  show 2 * (j / 2) + (if (j % 2 == 0) = true then 0 else 1) = j
  by_cases h : j % 2 = 0
  · have e : (j % 2 == 0) = true := by rw [h]; rfl
    rw [e, ite_eq_left rfl]
    omega
  · have one : j % 2 = 1 := by omega
    have e : (j % 2 == 0) = false := by rw [one]; rfl
    rw [e, ite_eq_right Bool.false_ne_true]
    omega

theorem litOf_litIx (l : CnfLit) : litOf (litIx l) = l := by
  obtain ⟨v, pos⟩ := l
  cases pos
  · show CnfLit.mk ((2 * v + 1) / 2) ((2 * v + 1) % 2 == 0) = ⟨v, false⟩
    have a : (2 * v + 1) / 2 = v := by omega
    have b : (2 * v + 1) % 2 = 1 := by omega
    rw [a, b]
    rfl
  · show CnfLit.mk ((2 * v + 0) / 2) ((2 * v + 0) % 2 == 0) = ⟨v, true⟩
    have a : (2 * v + 0) / 2 = v := by omega
    have b : (2 * v + 0) % 2 = 0 := by omega
    rw [a, b]
    rfl

theorem litOf_inj {a b : Nat} (h : litOf a = litOf b) : a = b := by
  rw [← litIx_litOf a, ← litIx_litOf b, h]

theorem negIx_lt {j V : Nat} (h : j < 2 * V) : negIx j < 2 * V := by
  unfold negIx
  split <;> omega

theorem negIx_negIx (j : Nat) : negIx (negIx j) = j := by
  by_cases h : j % 2 = 0
  · have a : negIx j = j + 1 := ite_eq_left h
    have b : ¬ (j + 1) % 2 = 0 := by omega
    rw [a]
    exact (ite_eq_right b).trans (by omega)
  · have a : negIx j = j - 1 := ite_eq_right h
    have b : (j - 1) % 2 = 0 := by omega
    rw [a]
    exact (ite_eq_left b).trans (by omega)

theorem litOf_negIx (j : Nat) : litOf (negIx j) = (litOf j).neg := by
  by_cases h : j % 2 = 0
  · have e : negIx j = j + 1 := ite_eq_left h
    rw [e]
    show CnfLit.mk ((j + 1) / 2) ((j + 1) % 2 == 0) = ⟨j / 2, !(j % 2 == 0)⟩
    have a : (j + 1) / 2 = j / 2 := by omega
    have b : (j + 1) % 2 = 1 := by omega
    rw [a, b, h]
    rfl
  · have e : negIx j = j - 1 := ite_eq_right h
    rw [e]
    show CnfLit.mk ((j - 1) / 2) ((j - 1) % 2 == 0) = ⟨j / 2, !(j % 2 == 0)⟩
    have a : (j - 1) / 2 = j / 2 := by omega
    have b : (j - 1) % 2 = 0 := by omega
    have c : j % 2 = 1 := by omega
    rw [a, b, c]
    rfl

/-- The literals of a mask in index order. -/
@[expose] def clauseOf (V : Nat) (m : Nat → Bool) : CnfClause :=
  ((List.range (2 * V)).filter m).map litOf

/-- The mask of a clause. -/
@[expose] def maskOf (cl : CnfClause) (j : Nat) : Bool := cl.contains (litOf j)

theorem clauseOf_congr {V : Nat} {m m' : Nat → Bool} (h : ∀ j < 2 * V, m j = m' j) :
    clauseOf V m = clauseOf V m' :=
  congrArg (List.map litOf) (List.filter_congr (fun j hj => h j (List.mem_range.mp hj)))

private theorem exists_or_all (n : Nat) (m : Nat → Bool) :
    (∀ j < n, m j = false) ∨ ∃ j, j < n ∧ m j = true := by
  induction n with
  | zero => exact .inl (fun j hj => absurd hj (Nat.not_lt_zero j))
  | succ n ih =>
    rcases ih with all | ⟨j, hj, t⟩
    · cases e : m n with
      | false =>
        refine .inl (fun j hj => ?_)
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with lt | eq
        · exact all j lt
        · rw [eq]; exact e
      | true => exact .inr ⟨n, Nat.lt_succ_self n, e⟩
    · exact .inr ⟨j, Nat.lt_succ_of_lt hj, t⟩

private theorem filter_range_none {n : Nat} {m : Nat → Bool} (h : ∀ j < n, m j = false) :
    (List.range n).filter m = [] :=
  List.filter_eq_nil_iff.mpr (fun j hj => by
    rw [h j (List.mem_range.mp hj)]
    exact Bool.false_ne_true)

private theorem filter_range_single {n j0 : Nat} {m : Nat → Bool} (hj : j0 < n) (on : m j0 = true)
    (only : ∀ k < n, m k = true → k = j0) : (List.range n).filter m = [j0] := by
  induction n with
  | zero => exact absurd hj (Nat.not_lt_zero _)
  | succ n ih =>
    rw [List.range_succ, List.filter_append]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with lt | eq
    · have off : m n = false := by
        cases e : m n with
        | false => rfl
        | true => exact absurd (only n (Nat.lt_succ_self n) e) (by omega)
      rw [ih lt (fun k hk => only k (Nat.lt_succ_of_lt hk))]
      simp [off]
    · have none : ∀ k < n, m k = false := by
        intro k hk
        cases e : m k with
        | false => rfl
        | true => exact absurd (only k (Nat.lt_succ_of_lt hk) e) (by omega)
      rw [filter_range_none none, ← eq]
      simp [on]

theorem clauseOf_none {V : Nat} {m : Nat → Bool} (h : ∀ j < 2 * V, m j = false) :
    clauseOf V m = [] :=
  congrArg (List.map litOf) (filter_range_none h)

theorem clauseOf_single {V j0 : Nat} {m : Nat → Bool} (hj : j0 < 2 * V) (on : m j0 = true)
    (only : ∀ k < 2 * V, m k = true → k = j0) : clauseOf V m = [litOf j0] :=
  congrArg (List.map litOf) (filter_range_single hj on only)

/-! ## The host propagation loop on masks -/

/-- Literals of a clause not falsified by the units. -/
@[expose] def remLits (D U : Nat → Bool) (j : Nat) : Bool := D j && !U (negIx j)

theorem key_inj {a b : CnfLit} (h : a.key = b.key) : a = b :=
  congrArg (fun x : Nat × Bool => CnfLit.mk x.1 x.2) h

theorem filter_clauseOf (V : Nat) (units : RupUnits) (D : Nat → Bool) :
    filterWithUnits units (clauseOf V D) =
      clauseOf V (fun j => D j && !(units.contains (litOf (negIx j)).key)) := by
  unfold filterWithUnits clauseOf
  rw [List.filter_map, List.filter_filter]
  exact congrArg (List.map litOf) (List.filter_congr (fun j _ => by
    show (!(units.contains (litOf j).neg.key) && D j) =
      (D j && !(units.contains (litOf (negIx j)).key))
    rw [litOf_negIx, Bool.and_comm]))

/-- One hint slot as the circuit sees it: the selected index and its mask. -/
structure Slot where
  idx : Nat
  D : Nat → Bool

/-- A run of hint slots that ends in a conflict. Every selected clause is
in the database, at most one of its literals survives the current units,
and either none does or the survivor joins the units for the rest. -/
@[expose] def SlotsOk (V : Nat) (db : Array CnfClause) : (Nat → Bool) → List Slot → Prop
  | _, [] => False
  | U, s :: rest =>
    db[s.idx]? = some (clauseOf V s.D) ∧
    (∀ a < 2 * V, ∀ b < 2 * V, remLits s.D U a = true → remLits s.D U b = true → a = b) ∧
    ((∀ j < 2 * V, remLits s.D U j = false) ∨
      SlotsOk V db (fun j => U j || remLits s.D U j) rest)

theorem propagate_slots (V : Nat) (db : Array CnfClause) :
    ∀ (slots : List Slot) (units : RupUnits) (U : Nat → Bool),
      (∀ j < 2 * V, (U j = true ↔ (litOf j).key ∈ units)) →
      SlotsOk V db U slots → propagateRup db units (slots.map (·.idx)) = true
  | [], _, _, _, ok => ok.elim
  | s :: rest, units, U, inv, ok => by
    obtain ⟨hGet, amo, tail⟩ := ok
    have filt : filterWithUnits units (clauseOf V s.D) = clauseOf V (remLits s.D U) := by
      rw [filter_clauseOf]
      apply clauseOf_congr
      intro j hj
      show (s.D j && !(units.contains (litOf (negIx j)).key)) = (s.D j && !U (negIx j))
      have e : units.contains (litOf (negIx j)).key = U (negIx j) := by
        have i := inv (negIx j) (negIx_lt hj)
        cases hu : U (negIx j) with
        | true => exact Std.TreeSet.contains_iff_mem.mpr (i.mp hu)
        | false =>
          cases hc : units.contains (litOf (negIx j)).key with
          | false => rfl
          | true =>
            rw [i.mpr (Std.TreeSet.contains_iff_mem.mp hc)] at hu
            cases hu
      rw [e]
    show propagateRup db units (s.idx :: rest.map (·.idx)) = true
    unfold propagateRup
    rw [hGet]
    dsimp only
    rw [filt]
    rcases exists_or_all (2 * V) (remLits s.D U) with none | ⟨j0, hj0, on⟩
    · simp only [clauseOf_none none]
    · simp only [clauseOf_single hj0 on (fun k hk t => amo k hk j0 hj0 t on)]
      rcases tail with none | more
      · rw [none j0 hj0] at on
        cases on
      · refine propagate_slots V db rest (units.insert (litOf j0).key) _ ?_ more
        intro j hj
        show (U j || remLits s.D U j) = true ↔ (litOf j).key ∈ units.insert (litOf j0).key
        constructor
        · intro h
          rcases Bool.or_eq_true_iff.mp h with old | new
          · exact Std.TreeSet.mem_insert.mpr (.inr ((inv j hj).mp old))
          · rw [amo j hj j0 hj0 new on]
            exact Std.TreeSet.mem_insert_self
        · intro h
          rcases Std.TreeSet.mem_insert.mp h with eq | old
          · have e : j0 = j := litOf_inj (key_inj (Std.LawfulEqCmp.eq_of_compare eq))
            rw [← e]
            exact Bool.or_eq_true_iff.mpr (.inr on)
          · exact Bool.or_eq_true_iff.mpr (.inl ((inv j hj).mpr old))

/-- The units a step starts from are the negated new clause. -/
theorem start_units (V : Nat) (N : Nat → Bool) (j : Nat) (hj : j < 2 * V) :
    N (negIx j) = true ↔ (litOf j).key ∈ indexUnits ((clauseOf V N).map CnfLit.neg) := by
  rw [mem_indexUnits, List.mem_map]
  constructor
  · intro on
    refine ⟨litOf (negIx j), List.mem_map.mpr ⟨negIx j, ?_, rfl⟩, ?_⟩
    · exact List.mem_filter.mpr ⟨List.mem_range.mpr (negIx_lt hj), on⟩
    · rw [← litOf_negIx, negIx_negIx]
  · rintro ⟨l, mem, e⟩
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp mem
    have same : negIx k = j := litOf_inj ((litOf_negIx k).trans e)
    rw [← same, negIx_negIx]
    exact (List.mem_filter.mp hk).2

/-! ## Layout -/

/-- Public size bounds: variables, formula clauses, derivation steps and
hint slots per step. The circuit shape depends on nothing else. -/
structure RupBounds where
  vars : Nat
  cnf : Nat
  steps : Nat
  hints : Nat
  deriving Repr, DecidableEq

namespace RupBounds

variable (B : RupBounds)

@[expose] def maxDb : Nat := B.cnf + B.steps
@[expose] def slotW : Nat := 2 * B.maxDb + 3 * (2 * B.vars) + 2
@[expose] def stepW : Nat := 2 * B.vars + B.hints * B.slotW
@[expose] def wires : Nat := B.steps * B.stepW

/-- The packing fits one field element and every index fits a word. -/
@[expose] def Ok : Prop :=
  2 * B.vars ≤ 192 ∧ B.maxDb ≤ UInt64.size ∧ 0 < B.steps ∧ 0 < B.hints

/-- Up to 96 variables and any nonempty trace whose database indices fit a word. -/
theorem ok_word (v c n k : Nat) (vars : v ≤ 96) (db : c + (n+1) ≤ UInt64.size) :
    Ok ⟨v, c, n+1, k+1⟩ :=
  ⟨Nat.mul_le_mul_left 2 vars, db, Nat.succ_pos n, Nat.succ_pos k⟩

/-- New clause of step `s`, literal `j`. -/
@[expose] def nc (o s j : Nat) : Nat := o + s * B.stepW + j
@[expose] def slot (o s h : Nat) : Nat := o + s * B.stepW + 2 * B.vars + h * B.slotW
/-- Selector over the database. -/
@[expose] def sel (o s h c : Nat) : Nat := B.slot o s h + c
/-- Selector times packed clause. -/
@[expose] def tp (o s h c : Nat) : Nat := B.slot o s h + B.maxDb + c
/-- Mask of the selected clause. -/
@[expose] def dbit (o s h j : Nat) : Nat := B.slot o s h + 2 * B.maxDb + j
/-- Surviving literals. -/
@[expose] def rr (o s h j : Nat) : Nat := B.slot o s h + 2 * B.maxDb + 2 * B.vars + j
/-- Units after the slot. -/
@[expose] def uu (o s h j : Nat) : Nat := B.slot o s h + 2 * B.maxDb + 2 * (2 * B.vars) + j
/-- Index of the selected clause: the hint. -/
@[expose] def xi (o s h : Nat) : Nat := B.slot o s h + 2 * B.maxDb + 3 * (2 * B.vars)
/-- Index of the surviving literal. -/
@[expose] def yy (o s h : Nat) : Nat := B.slot o s h + 2 * B.maxDb + 3 * (2 * B.vars) + 1

/-- Unit mask before slot `h`: the negated new clause, then the previous slot's output. -/
@[expose] def uPrev (o s : Nat) : Nat → Nat → Aff
  | 0, j => .wire (B.nc o s (negIx j))
  | h+1, j => .wire (B.uu o s h j)

/-- `selector * packed clause = product wire`. Formula clauses are public inputs. -/
@[expose] def prodRow (o s h c : Nat) : GateRow W :=
  if c < B.cnf then mkIn (.wire (B.sel o s h c)) c (.wire (B.tp o s h c))
  else mk3 (.wire (B.sel o s h c))
    (.block (2 * B.vars) (fun j => (B.nc o (c - B.cnf) j, basis (0 + j))))
    (.wire (B.tp o s h c))

@[expose] def slotRows (o s h : Nat) : List (GateRow W) :=
  onehotRows (B.sel o s h) (B.cnf + s) (B.xi o s h) ++
  (List.range (B.cnf + s)).map (B.prodRow o s h) ++
  (List.range (2 * B.vars)).map (fun j => boolRow (B.dbit o s h j)) ++
  [zeroRow (.add (.block (2 * B.vars) (fun j => (B.dbit o s h j, basis (0 + j))))
    (.block (B.cnf + s) (fun c => (B.tp o s h c, F.one))))] ++
  (List.range (2 * B.vars)).map (fun j =>
    mk3 (.wire (B.dbit o s h j)) (.add (.const F.one) (B.uPrev o s h (negIx j)))
      (.wire (B.rr o s h j))) ++
  (List.range (2 * B.vars)).map (fun j =>
    mk3 (.wire (B.rr o s h j)) (.add (.wire (B.yy o s h)) (.const (embNat j))) (.const F.zero)) ++
  (List.range (2 * B.vars)).map (fun j =>
    mk3 (.wire (B.rr o s h j)) (.add (.const F.one) (B.uPrev o s h j))
      (.add (.wire (B.uu o s h j)) (B.uPrev o s h j)))

@[expose] def stepRows (o s : Nat) : List (GateRow W) :=
  (List.range (2 * B.vars)).map (fun j => boolRow (B.nc o s j)) ++
  (List.range B.hints).flatMap (B.slotRows o s) ++
  [zeroRow (.block (2 * B.vars) (fun j => (B.rr o s (B.hints - 1) j, F.one)))]

@[expose] def rows (o : Nat) : List (GateRow W) :=
  (List.range B.steps).flatMap (B.stepRows o) ++
  [zeroRow (.block (2 * B.vars) (fun j => (B.nc o (B.steps - 1) j, basis (0 + j))))]

end RupBounds

/-- Public inputs: one packed mask per formula clause. -/
@[expose] def rupInputs (V : Nat) (cnf : List CnfClause) : List W :=
  cnf.map (fun cl => pack (maskOf cl) 0 (2 * V))

/-- The formula in the order the circuit reads it. -/
@[expose] def canonCnf (V : Nat) (cnf : List CnfClause) : List CnfClause :=
  (List.range cnf.length).map (fun c => clauseOf V (maskOf (cnf.getD c [])))

/-! ## Decoding the private wires -/

section Decode

variable (B : RupBounds) (o : Nat) (cnf : List CnfClause) (w : Array W)

/-- New clause mask of step `s`. -/
@[expose] def rupNew (s j : Nat) : Bool := rd (wv w (B.nc o s j))
/-- Mask of database entry `c`: formula clauses first, then derived ones. -/
@[expose] def rupMask (c : Nat) : Nat → Bool :=
  if c < B.cnf then maskOf (cnf.getD c []) else rupNew B o w (c - B.cnf)
/-- Mask the circuit holds for the clause selected in slot `(s, h)`. -/
@[expose] def rupSel (s h j : Nat) : Bool := rd (wv w (B.dbit o s h j))
/-- The hint of slot `(s, h)`. -/
@[expose] def rupHint (s h : Nat) : Nat := idxOf (wv w (B.xi o s h))

/-- Step `s` as the host checker reads it. -/
@[expose] def rupStepAt (s : Nat) : LratStep :=
  ⟨clauseOf B.vars (rupNew B o w s), (List.range B.hints).map (rupHint B o w s)⟩

/-- The derivation the private wires encode. -/
@[expose] def rupSteps : List LratStep := (List.range B.steps).map (rupStepAt B o w)

/-- Units before slot `h` of step `s`, computed from the decoded masks. -/
@[expose] def rupUnits (s : Nat) : Nat → Nat → Bool
  | 0 => fun j => rupNew B o w s (negIx j)
  | h+1 => fun j => rupUnits s h j || remLits (rupSel B o w s h) (rupUnits s h) j

/-- Literals of the selected clause that survive the units of slot `(s, h)`. -/
@[expose] def rupRem (s h : Nat) : Nat → Bool :=
  remLits (rupSel B o w s h) (rupUnits B o w s h)

/-- Database before step `s`. -/
@[expose] def rupDb (s : Nat) : List CnfClause :=
  (List.range (B.cnf + s)).map (fun c => clauseOf B.vars (rupMask B o cnf w c))

end Decode

/-! ## Soundness -/

theorem wv_rupInputs (V : Nat) (cnf : List CnfClause) (c : Nat) (hc : c < cnf.length) :
    wv (rupInputs V cnf).toArray c = pack (maskOf (cnf.getD c [])) 0 (2 * V) := by
  simp [wv, rupInputs, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc]

private theorem or_xor (r u : Bool) : ((r && !u) ^^ u) = (u || r) := by
  cases r <;> cases u <;> rfl

section Sound

variable {B : RupBounds} {o : Nat} {cnf : List CnfClause} {w : Array W}

theorem rupMask_new (s : Nat) : rupMask B o cnf w (B.cnf + s) = rupNew B o w s := by
  have e : rupMask B o cnf w (B.cnf + s) = rupNew B o w (B.cnf + s - B.cnf) :=
    ite_eq_right (by omega)
  rw [e, Nat.add_sub_cancel_left]

/-- What one satisfied hint slot says about the decoded masks. -/
theorem slot_sound (ok : B.Ok) (len : cnf.length = B.cnf) {s h : Nat} (hs : s < B.steps)
    (rowsOk : ∀ g ∈ B.slotRows o s h, Holds (rupInputs B.vars cnf).toArray w g)
    (newBits : ∀ t < B.steps, ∀ j < 2 * B.vars, wv w (B.nc o t j) = bit (rupNew B o w t j))
    (prev : ∀ j < 2 * B.vars, (B.uPrev o s h j).val w = bit (rupUnits B o w s h j)) :
    (∃ i, i < B.cnf + s ∧ rupHint B o w s h = i ∧
      ∀ j < 2 * B.vars, rupSel B o w s h j = rupMask B o cnf w i j) ∧
    (∀ j < 2 * B.vars, wv w (B.rr o s h j) = bit (rupRem B o w s h j)) ∧
    (∀ a < 2 * B.vars, ∀ b < 2 * B.vars,
      rupRem B o w s h a = true → rupRem B o w s h b = true → a = b) ∧
    (∀ j < 2 * B.vars, wv w (B.uu o s h j) = bit (rupUnits B o w s (h+1) j)) := by
  obtain ⟨fit, cap, _, _⟩ := ok
  have capM : B.cnf + s ≤ UInt64.size :=
    Nat.le_trans (Nat.add_le_add_left (Nat.le_of_lt hs) _) cap
  rw [RupBounds.slotRows, List.forall_mem_append, List.forall_mem_append, List.forall_mem_append,
    List.forall_mem_append, List.forall_mem_append, List.forall_mem_append,
    forall_fam, forall_fam, forall_fam, forall_fam, forall_fam] at rowsOk
  obtain ⟨⟨⟨⟨⟨⟨hot, prod⟩, dbool⟩, look⟩, rrow⟩, amoRow⟩, urow⟩ := rowsOk
  obtain ⟨i, oh⟩ := onehot_sound capM hot
  have hint : rupHint B o w s h = i := by
    show idxOf (wv w (B.xi o s h)) = i
    rw [oh.2.1]
    exact idxOf_embNat (Nat.lt_of_lt_of_le oh.1 capM)
  have dB' : ∀ j < 2 * B.vars,
      wv w (B.dbit o s h j) = bit (rd (wv w (B.dbit o s h j))) :=
    fun j hj => (holds_boolRow _ _ w).mp (dbool j hj)
  have dB : ∀ j < 2 * B.vars, wv w (B.dbit o s h j) = bit (rupSel B o w s h j) := dB'
  have packed : ∀ c < B.cnf + s, wv w (B.tp o s h c) =
      F.mul (wv w (B.sel o s h c)) (pack (rupMask B o cnf w c) 0 (2 * B.vars)) := by
    intro c hc
    have r := prod c hc
    by_cases pub : c < B.cnf
    · have mask : rupMask B o cnf w c = maskOf (cnf.getD c []) := ite_eq_left pub
      have row : B.prodRow o s h c =
          mkIn (.wire (B.sel o s h c)) c (.wire (B.tp o s h c)) := ite_eq_left pub
      rw [row, holds_mkIn, Aff.val_wire, Aff.val_wire,
        wv_rupInputs B.vars cnf c (by omega)] at r
      rw [mask]
      exact r.symm
    · have mask : rupMask B o cnf w c = rupNew B o w (c - B.cnf) := ite_eq_right pub
      have row : B.prodRow o s h c = mk3 (.wire (B.sel o s h c))
          (.block (2 * B.vars) (fun j => (B.nc o (c - B.cnf) j, basis (0 + j))))
          (.wire (B.tp o s h c)) := ite_eq_right pub
      rw [row, holds_mk3, Aff.val_wire, Aff.val_wire,
        val_bits w (B.nc o (c - B.cnf)) 0 (2 * B.vars)
          (fun j hj => newBits (c - B.cnf) (by omega) j hj)] at r
      rw [mask]
      exact r.symm
  have sameMask : ∀ j < 2 * B.vars, rupSel B o w s h j = rupMask B o cnf w i j := by
    have z := (holds_zeroRow _ _ w).mp (look _ (List.mem_singleton.mpr rfl))
    rw [Aff.val_add, val_bits w (B.dbit o s h) 0 (2 * B.vars) dB',
      product_lookup oh (fun c => pack (rupMask B o cnf w c) 0 (2 * B.vars)) packed] at z
    exact pack_inj (by omega) (add_eq_zero z)
  have rv : ∀ j < 2 * B.vars, wv w (B.rr o s h j) = bit (rupRem B o w s h j) := by
    intro j hj
    have r := (holds_mk3 _ _ _ _ w).mp (rrow j hj)
    simp only [Aff.val_wire, Aff.val_add, Aff.val_const] at r
    rw [prev (negIx j) (negIx_lt hj), dB j hj, bit_not, bit_mul] at r
    exact r.symm
  have amo : ∀ a < 2 * B.vars, ∀ b < 2 * B.vars,
      rupRem B o w s h a = true → rupRem B o w s h b = true → a = b := by
    have pin : ∀ a < 2 * B.vars, rupRem B o w s h a = true →
        wv w (B.yy o s h) = embNat a := by
      intro a ha on
      have r := (holds_mk3 _ _ _ _ w).mp (amoRow a ha)
      simp only [Aff.val_wire, Aff.val_add, Aff.val_const] at r
      rw [rv a ha, on] at r
      exact add_eq_zero ((F.one_mul _).symm.trans r)
    intro a ha b hb oa ob
    have big : 192 ≤ UInt64.size := by decide
    exact embNat_inj (by omega) (by omega) ((pin a ha oa).symm.trans (pin b hb ob))
  have uv : ∀ j < 2 * B.vars, wv w (B.uu o s h j) = bit (rupUnits B o w s (h+1) j) := by
    intro j hj
    have r := (holds_mk3 _ _ _ _ w).mp (urow j hj)
    simp only [Aff.val_wire, Aff.val_add, Aff.val_const] at r
    rw [prev j hj, rv j hj, bit_not, bit_mul, eq_comm, add_right_iff, bit_add] at r
    exact r.trans (congrArg bit (or_xor _ _))
  exact ⟨⟨i, oh.1, hint, sameMask⟩, rv, amo, uv⟩

/-- Unit wires carry the units computed from the decoded masks. -/
theorem units_wires (ok : B.Ok) (len : cnf.length = B.cnf) {s : Nat} (hs : s < B.steps)
    (slots : ∀ h < B.hints, ∀ g ∈ B.slotRows o s h, Holds (rupInputs B.vars cnf).toArray w g)
    (newBits : ∀ t < B.steps, ∀ j < 2 * B.vars, wv w (B.nc o t j) = bit (rupNew B o w t j)) :
    ∀ h, h ≤ B.hints → ∀ j < 2 * B.vars,
      (B.uPrev o s h j).val w = bit (rupUnits B o w s h j) := by
  intro h
  induction h with
  | zero =>
    intro _ j hj
    show (Aff.wire (B.nc o s (negIx j))).val w = bit (rupNew B o w s (negIx j))
    rw [Aff.val_wire]
    exact newBits s hs _ (negIx_lt hj)
  | succ h ih =>
    intro hh j hj
    show (Aff.wire (B.uu o s h j)).val w = bit (rupUnits B o w s (h+1) j)
    rw [Aff.val_wire]
    exact (slot_sound ok len hs (slots h (by omega)) newBits (ih (by omega))).2.2.2 j hj

/-- Database lookup of an in-range hint. -/
theorem rupDb_get {s i : Nat} (hi : i < B.cnf + s) :
    (rupDb B o cnf w s).toArray[i]? = some (clauseOf B.vars (rupMask B o cnf w i)) := by
  rw [List.getElem?_toArray, rupDb, List.getElem?_map, List.getElem?_range hi, Option.map_some]

theorem rupDb_push (s : Nat) :
    (rupDb B o cnf w s).toArray.push (clauseOf B.vars (rupNew B o w s)) =
      (rupDb B o cnf w (s+1)).toArray := by
  rw [List.push_toArray]
  show ((List.range (B.cnf + s)).map (fun c => clauseOf B.vars (rupMask B o cnf w c)) ++
      [clauseOf B.vars (rupNew B o w s)]).toArray =
    ((List.range (B.cnf + s + 1)).map (fun c => clauseOf B.vars (rupMask B o cnf w c))).toArray
  rw [List.range_succ, List.map_append, List.map_cons, List.map_nil, rupMask_new]

/-- The hint slots of one satisfied step form a run ending in a conflict. -/
theorem slots_ok (ok : B.Ok) (len : cnf.length = B.cnf) {s : Nat} (hs : s < B.steps)
    (stepOk : ∀ g ∈ B.stepRows o s, Holds (rupInputs B.vars cnf).toArray w g)
    (newBits : ∀ t < B.steps, ∀ j < 2 * B.vars, wv w (B.nc o t j) = bit (rupNew B o w t j)) :
    ∀ n h, h + (n+1) = B.hints →
      SlotsOk B.vars (rupDb B o cnf w s).toArray (rupUnits B o w s h)
        ((List.range' h (n+1)).map (fun h => (⟨rupHint B o w s h, rupSel B o w s h⟩ : Slot))) := by
  rw [RupBounds.stepRows, List.forall_mem_append, List.forall_mem_append, forall_fam,
    forall_famL] at stepOk
  obtain ⟨⟨_, slots⟩, last⟩ := stepOk
  have units := units_wires ok len hs slots newBits
  have facts (h : Nat) (hh : h < B.hints) :=
    slot_sound ok len hs (slots h hh) newBits (units h (Nat.le_of_lt hh))
  have get (h : Nat) (hh : h < B.hints) :
      (rupDb B o cnf w s).toArray[rupHint B o w s h]? =
        some (clauseOf B.vars (rupSel B o w s h)) := by
    obtain ⟨⟨i, hi, hint, same⟩, _⟩ := facts h hh
    rw [hint, rupDb_get hi, clauseOf_congr same]
  intro n
  induction n with
  | zero =>
    intro h hh
    have last' : h = B.hints - 1 := by omega
    obtain ⟨_, rv, amo, _⟩ := facts h (by omega)
    refine ⟨get h (by omega), amo, .inl ?_⟩
    rcases exists_or_all (2 * B.vars) (rupRem B o w s h) with none | ⟨j0, hj0, on⟩
    · exact none
    · exfalso
      have z := (holds_zeroRow _ _ w).mp (last _ (List.mem_singleton.mpr rfl))
      rw [Aff.val_ones, ← last'] at z
      have other : ∀ k < 2 * B.vars, k ≠ j0 → (fun j => wv w (B.rr o s h j)) k = F.zero := by
        intro k hk ne
        show wv w (B.rr o s h k) = F.zero
        rw [rv k hk]
        cases e : rupRem B o w s h k with
        | false => rfl
        | true => exact absurd (amo k hk j0 hj0 e on) ne
      rw [sumR_single hj0 other] at z
      have one : wv w (B.rr o s h j0) = F.one := (rv j0 hj0).trans (congrArg bit on)
      exact one_ne_zero (one.symm.trans z)
  | succ n ih =>
    intro h hh
    obtain ⟨_, _, amo, _⟩ := facts h (by omega)
    exact ⟨get h (by omega), amo, .inr (ih (h+1) (by omega))⟩

theorem step_sound (ok : B.Ok) (len : cnf.length = B.cnf) {s : Nat} (hs : s < B.steps)
    (stepOk : ∀ g ∈ B.stepRows o s, Holds (rupInputs B.vars cnf).toArray w g)
    (newBits : ∀ t < B.steps, ∀ j < 2 * B.vars, wv w (B.nc o t j) = bit (rupNew B o w t j)) :
    checkRupStepIn (rupDb B o cnf w s).toArray (rupStepAt B o w s).newClause
      (rupStepAt B o w s).hints = true := by
  have e : (List.range B.hints).map (rupHint B o w s) =
      ((List.range' 0 B.hints).map
        (fun h => (⟨rupHint B o w s h, rupSel B o w s h⟩ : Slot))).map (·.idx) := by
    rw [List.range_eq_range', List.map_map]
    rfl
  have pos : B.hints - 1 + 1 = B.hints := by have := ok.2.2.2; omega
  have run := slots_ok ok len hs stepOk newBits (B.hints - 1) 0 (by omega)
  rw [pos] at run
  show propagateRup (rupDb B o cnf w s).toArray
    (indexUnits ((clauseOf B.vars (rupNew B o w s)).map CnfLit.neg))
    ((List.range B.hints).map (rupHint B o w s)) = true
  rw [e]
  exact propagate_slots B.vars _ _ _ _
    (fun j hj => start_units B.vars (rupNew B o w s) j hj) run

theorem run_sound (ok : B.Ok) (len : cnf.length = B.cnf)
    (steps : ∀ s < B.steps, ∀ g ∈ B.stepRows o s, Holds (rupInputs B.vars cnf).toArray w g)
    (newBits : ∀ t < B.steps, ∀ j < 2 * B.vars, wv w (B.nc o t j) = bit (rupNew B o w t j)) :
    ∀ n s, s + n = B.steps →
      runLratStepsAux (rupDb B o cnf w s).toArray ((List.range' s n).map (rupStepAt B o w)) =
        some (rupDb B o cnf w (s + n)).toArray := by
  intro n
  induction n with
  | zero => intro s _; rfl
  | succ n ih =>
    intro s hs
    rw [List.range'_succ, List.map_cons, runLratStepsAux,
      ite_eq_left (step_sound ok len (by omega) (steps s (by omega)) newBits)]
    show runLratStepsAux ((rupDb B o cnf w s).toArray.push (clauseOf B.vars (rupNew B o w s)))
      ((List.range' (s + 1) n).map (rupStepAt B o w)) = _
    rw [rupDb_push, ih (s+1) (by omega)]
    have e : s + 1 + n = s + (n + 1) := by omega
    rw [e]

/-- Satisfying the rows forces the host checker to accept the decoded
derivation on the public formula and to end with the empty clause. -/
theorem rup_sound (B : RupBounds) (o : Nat) (cnf : List CnfClause) (w : Array W)
    (ok : B.Ok) (len : cnf.length = B.cnf)
    (h : ∀ g ∈ B.rows o, Holds (rupInputs B.vars cnf).toArray w g) :
    ∃ db, runLratSteps (canonCnf B.vars cnf) (rupSteps B o w) = some db ∧
      ([] : CnfClause) ∈ db := by
  rw [RupBounds.rows, List.forall_mem_append, forall_famL] at h
  obtain ⟨steps, final⟩ := h
  have newBits : ∀ t < B.steps, ∀ j < 2 * B.vars,
      wv w (B.nc o t j) = bit (rupNew B o w t j) := by
    intro t ht j hj
    have st := steps t ht
    rw [RupBounds.stepRows, List.forall_mem_append, List.forall_mem_append, forall_fam] at st
    exact (holds_boolRow _ _ w).mp (st.1.1 j hj)
  have db0 : rupDb B o cnf w 0 = canonCnf B.vars cnf := by
    show (List.range (B.cnf + 0)).map (fun c => clauseOf B.vars (rupMask B o cnf w c)) =
      (List.range cnf.length).map (fun c => clauseOf B.vars (maskOf (cnf.getD c [])))
    rw [len, Nat.add_zero]
    apply List.map_congr_left
    intro c hc
    have m : rupMask B o cnf w c = maskOf (cnf.getD c []) :=
      ite_eq_left (List.mem_range.mp hc)
    rw [m]
  have run := run_sound ok len steps newBits B.steps 0 (Nat.zero_add _)
  rw [Nat.zero_add] at run
  refine ⟨rupDb B o cnf w B.steps, ?_, ?_⟩
  · show (runLratStepsAux (canonCnf B.vars cnf).toArray (rupSteps B o w)).map Array.toList =
      some (rupDb B o cnf w B.steps)
    rw [← db0, rupSteps, List.range_eq_range', run]
    rfl
  · have pos := ok.2.2.1
    have z := (holds_zeroRow _ _ w).mp (final _ (List.mem_singleton.mpr rfl))
    rw [val_bits w (B.nc o (B.steps - 1)) 0 (2 * B.vars)
      (fun j hj => newBits (B.steps - 1) (by omega) j hj)] at z
    have none : ∀ j < 2 * B.vars, rupNew B o w (B.steps - 1) j = false :=
      pack_eq_zero (by have := ok.1; omega) z
    refine List.mem_map.mpr ⟨B.cnf + (B.steps - 1), List.mem_range.mpr (by omega), ?_⟩
    show clauseOf B.vars (rupMask B o cnf w (B.cnf + (B.steps - 1))) = []
    rw [rupMask_new]
    exact clauseOf_none none

end Sound

end Aurora.Lithium.ZkCircuit
end
