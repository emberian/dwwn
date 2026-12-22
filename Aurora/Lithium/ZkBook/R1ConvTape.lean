module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Lithium.ZkBook.R1Arena
public import Aurora.MicroKernel.AuroracMicro
public import Aurora.MicroKernel.AurmArenaView

/-! # A conversion tape as rank-one rows

The tape is checked over the private arena of `R1Arena`. Every entry of the
tape is a pair of node handles. The table starts with entries that cost no
wire: one reflexivity entry per node, then the unfoldings the public
environment allows on public nodes. After these come the private entries, one
field element each: literal foldings of 64-bit addition, subtraction, XOR and
AND, then general steps. A general step is symmetry, transitivity or
congruence, chosen by a private one-hot selector, and it reads up to three
earlier entries through one-hot selectors.

`replay_sound` says what the rows mean: the private wires decode to a bundle
that the kernel's own replay (`AurmBundle.replay`) accepts, with the public
pair as its last entry. There is no second semantics of conversion here.

Not in the circuit: cut contraction, congruence sweeps, polynomial
normalisation, and folding of multiplication. A private constant node cannot
be unfolded, since the table of unfoldings is public.
-/

set_option autoImplicit false

public section

namespace Aurora.Lithium.ZkCircuit

open Aurora.Core Aurora.Core.ABT
open Aurora.Exec.FieldsSoA
open Aurora.Proof.ProvableCircuit
open Aurora.MicroKernel.AuroracMicro

/-! ## Heads of nodes -/

section Heads

variable {A : ArenaBounds} {o : Nat} {w : Array W}

/-- The head word of table position `t` with payload bits `q`. -/
@[expose] def headAt (A : ArenaBounds) (t : Nat) (q : Nat → Bool) : W :=
  headOf A (fun k => decide (k = t)) q

theorem headOf_inj {s q s' q' : Nat → Bool} (fit : numShapes + A.pbits ≤ 192)
    (h : headOf A s q = headOf A s' q') :
    (∀ k < numShapes, s k = s' k) ∧ ∀ k < A.pbits, q k = q' k := by
  have at_ (j : Nat) (hj : j < 192) :
      ((decide (0 ≤ j ∧ j < 0 + numShapes) && s (j - 0)) ^^
        (decide (numShapes ≤ j ∧ j < numShapes + A.pbits) && q (j - numShapes))) =
      ((decide (0 ≤ j ∧ j < 0 + numShapes) && s' (j - 0)) ^^
        (decide (numShapes ≤ j ∧ j < numShapes + A.pbits) && q' (j - numShapes))) := by
    have e := congrArg (fun x => tb x j) h
    simp only [headOf, tb_add] at e
    rw [tb_pack s 0 _ (by omega) j hj, tb_pack s' 0 _ (by omega) j hj,
      tb_pack q _ _ fit j hj, tb_pack q' _ _ fit j hj] at e
    exact e
  constructor
  · intro k hk
    have e := at_ k (by omega)
    have a : 0 ≤ k ∧ k < 0 + numShapes := by omega
    have b : ¬ (numShapes ≤ k ∧ k < numShapes + A.pbits) := by omega
    simpa only [decide_eq_true a, decide_eq_false b, Bool.true_and, Bool.false_and,
      Bool.xor_false, Nat.sub_zero] using e
  · intro k hk
    have e := at_ (numShapes + k) (by omega)
    have a : ¬ (0 ≤ numShapes + k ∧ numShapes + k < 0 + numShapes) := by omega
    have b : numShapes ≤ numShapes + k ∧ numShapes + k < numShapes + A.pbits := by omega
    simpa only [decide_eq_false a, decide_eq_true b, Bool.true_and, Bool.false_and,
      Bool.false_xor, Nat.add_sub_cancel_left] using e

theorem headW_at {i t : Nat} (f : NodeFacts A o w i t) :
    wv w (A.hd o i) = headAt A t (fun k => rd (wv w (A.pay o i k))) := by
  rw [f.headW, headAt, headOf, headOf]
  exact congrArg (fun x => F.add x _)
    (pack_congr (fun k hk => by rw [f.hot.2.2 k hk, rd_bit]))

/-- A node whose head word is known has the shape and payload of that word. -/
theorem head_known {i t s : Nat} {q : Nat → Bool} (ok : A.Ok) (f : NodeFacts A o w i t)
    (hs : s < numShapes) (h : wv w (A.hd o i) = headAt A s q) :
    arenaShape A o w i = shAt s ∧ arenaPay A o w i = natOf q A.pbits := by
  have fit : numShapes + A.pbits ≤ 192 := by
    have := ok.1
    unfold ArenaBounds.bitW at this
    omega
  obtain ⟨sel, pay⟩ := headOf_inj fit ((headW_at f).symm.trans h)
  have e := sel s hs
  rw [decide_eq_true (rfl : s = s)] at e
  have st : s = t := of_decide_eq_true e
  exact ⟨(arenaShape_eq f).trans (by rw [st]), natOf_congr pay⟩

end Heads

/-! ## Layout -/

/-- Public shape of a tape: its arena, the unfoldings on offer, the word
operator of every folding slot and the number of general steps. -/
structure TapeShape where
  arena : ArenaBounds
  base : Nat
  delta : List (Nat × Nat)
  prims : List BinPrim64
  steps : Nat

namespace TapeShape

variable (T : TapeShape)

abbrev N : Nat := T.arena.nodes
/-- Entries that are constants of the circuit. -/
abbrev C : Nat := T.N + T.delta.length
abbrev P : Nat := T.prims.length
/-- Entries that are private. -/
abbrev D : Nat := T.P + T.steps

@[expose] def constPair (e : Nat) : Nat × Nat :=
  if e < T.N then (e, e) else T.delta.getD (e - T.N) (0, 0)

/-- Payloads are full words, handles fit the wire format and the table is not
only constants. -/
@[expose] def Ok : Prop :=
  T.arena.Ok ∧ T.arena.pbits = 64 ∧ T.N ≤ 65536 ∧ T.C + T.D ≤ UInt64.size ∧ 0 < T.D ∧
    ∀ q ∈ T.delta, q.1 < T.N ∧ q.2 < T.N

/-- Any nonempty tape over at most `2 ^ 16` nodes satisfies the bounds, as
long as its unfoldings name nodes and its entries can be counted in a word. -/
theorem ok_word (n h o : Nat) (delta : List (Nat × Nat)) (prims : List BinPrim64) (steps : Nat)
    (pos : 0 < h) (cap : h ≤ 16) (fits : n ≤ 2 ^ h) (some_ : 0 < prims.length + steps)
    (small : n + delta.length + (prims.length + steps) ≤ UInt64.size)
    (inside : ∀ q ∈ delta, q.1 < n ∧ q.2 < n) : Ok ⟨⟨n, h, 64⟩, o, delta, prims, steps⟩ :=
  ⟨ArenaBounds.ok_word n h pos (Nat.le_trans cap (by decide)) fits, rfl,
    Nat.le_trans fits (Nat.pow_le_pow_right (by decide) cap), small, some_, inside⟩

@[expose] def primW : Nat := 4 * (T.N + 1) + 6 * T.N + 256
@[expose] def stepW : Nat := 3 * (T.N + 1) + 4 + 8 * T.N + 3 * (T.C + T.D + 1) + 3 * T.D
@[expose] def wires : Nat := T.D + T.P * T.primW + T.steps * T.stepW

/-- Private entry `d` as a word. -/
@[expose] def pr (o d : Nat) : Nat := o + d

@[expose] def primAt (o p : Nat) : Nat := o + T.D + p * T.primW
/-- Node selectors of a folding: the operator node, its operands, the result. -/
@[expose] def ps (o p s k : Nat) : Nat := T.primAt o p + s * (T.N + 1) + k
@[expose] def px (o p s : Nat) : Nat := T.primAt o p + s * (T.N + 1) + T.N
@[expose] def pt (o p j k : Nat) : Nat := T.primAt o p + 4 * (T.N + 1) + j * T.N + k
/-- Bits of the two operands and of the result, then the carries. -/
@[expose] def pb (o p i k : Nat) : Nat :=
  T.primAt o p + 4 * (T.N + 1) + 6 * T.N + i * 64 + k

@[expose] def stepAt (o t : Nat) : Nat := o + T.D + T.P * T.primW + t * T.stepW
/-- Node selectors of a step: left, right, and the middle of a transitivity. -/
@[expose] def ss (o t s k : Nat) : Nat := T.stepAt o t + s * (T.N + 1) + k
@[expose] def sx (o t s : Nat) : Nat := T.stepAt o t + s * (T.N + 1) + T.N
@[expose] def kd (o t k : Nat) : Nat := T.stepAt o t + 3 * (T.N + 1) + k
@[expose] def kx (o t : Nat) : Nat := T.stepAt o t + 3 * (T.N + 1) + 3
@[expose] def st (o t j k : Nat) : Nat := T.stepAt o t + 3 * (T.N + 1) + 4 + j * T.N + k
/-- Entry selectors of a step. -/
@[expose] def es (o t j k : Nat) : Nat :=
  T.stepAt o t + 3 * (T.N + 1) + 4 + 8 * T.N + j * (T.C + T.D + 1) + k
@[expose] def ex (o t j : Nat) : Nat :=
  T.stepAt o t + 3 * (T.N + 1) + 4 + 8 * T.N + j * (T.C + T.D + 1) + (T.C + T.D)
@[expose] def et (o t j k : Nat) : Nat :=
  T.stepAt o t + 3 * (T.N + 1) + 4 + 8 * T.N + 3 * (T.C + T.D + 1) + j * T.D + k

/-! ## Rows -/

/-- The word of a pair of selected nodes. -/
abbrev pairA (ix jx : Nat → Nat) : Aff :=
  .add (.block T.N (fun k => (ix k, embNat k))) (.block T.N (fun k => (jx k, embHi k)))
abbrev outA (tx : Nat → Nat) : Aff := .block T.N (fun k => (tx k, F.one))
abbrev kidA (j off : Nat) (k : Nat) : Aff := T.arena.hndA T.base k j off
abbrev hdA (k : Nat) : Aff := .wire (T.arena.hd T.base k)

/-- The selected node is a literal and its payload bits are `pb i`. -/
@[expose] def litRow (o p j i : Nat) : GateRow W :=
  zeroRow (.add (T.outA (T.pt o p j))
    (.add (.const (pack (fun k => decide (k = Sh.lit.code)) 0 numShapes))
      (.block 64 (fun k => (T.pb o p i k, basis (numShapes + k))))))

@[expose] def opRows (o p : Nat) : BinPrim64 → List (GateRow W)
  | .add => addRows (T.pb o p 0) (T.pb o p 1) (T.pb o p 2) (T.pb o p 3) 64
  | .sub => addRows (T.pb o p 2) (T.pb o p 1) (T.pb o p 0) (T.pb o p 3) 64
  | .bitXor => (List.range 64).map (fun k => zeroRow
      (.add (.add (.wire (T.pb o p 0 k)) (.wire (T.pb o p 1 k))) (.wire (T.pb o p 2 k))))
  | .bitAnd => (List.range 64).map (fun k =>
      mk3 (.wire (T.pb o p 0 k)) (.wire (T.pb o p 1 k)) (.wire (T.pb o p 2 k)))
  | .mul => [zeroRow (.const F.one)]

@[expose] def primRows (o p : Nat) (op : BinPrim64) : List (GateRow W) :=
  (List.range 4).flatMap (fun s => onehotRows (T.ps o p s) T.N (T.px o p s)) ++
  prodRows (T.ps o p 0) (T.pt o p 0) T.N T.hdA ++
  prodRows (T.ps o p 0) (T.pt o p 1) T.N (T.kidA 0 0) ++
  prodRows (T.ps o p 0) (T.pt o p 2) T.N (T.kidA 1 0) ++
  (List.range 3).flatMap (fun s => prodRows (T.ps o p (1+s)) (T.pt o p (3+s)) T.N T.hdA) ++
  [zeroRow (.add (T.outA (T.pt o p 0))
     (.const (headAt T.arena (Sh.bin op).code (fun _ => false)))),
   zeroRow (.add (T.outA (T.pt o p 1)) (.wire (T.px o p 1))),
   zeroRow (.add (T.outA (T.pt o p 2)) (.wire (T.px o p 2))),
   zeroRow (.add (.wire (pr o p)) (T.pairA (T.ps o p 0) (T.ps o p 3)))] ++
  (List.range 3).map (fun s => T.litRow o p (3+s) s) ++
  (List.range 3).flatMap (fun i => (List.range 64).map (fun k => boolRow (T.pb o p i k))) ++
  T.opRows o p op

/-- The entry read by slot `j` of step `t`. -/
abbrev entA (o t j : Nat) : Aff :=
  mixedA (T.es o t j) (T.et o t j) (fun e => pairW (T.constPair e).1 (T.constPair e).2)
    T.C (T.P + t)

@[expose] def gate (o t k : Nat) (a : Aff) : GateRow W := mk3 (.wire (T.kd o t k)) a (.const F.zero)

@[expose] def stepRows (o t : Nat) : List (GateRow W) :=
  (List.range 3).flatMap (fun s => onehotRows (T.ss o t s) T.N (T.sx o t s)) ++
  onehotRows (T.kd o t) 3 (T.kx o t) ++
  prodRows (T.ss o t 0) (T.st o t 0) T.N T.hdA ++
  prodRows (T.ss o t 1) (T.st o t 1) T.N T.hdA ++
  (List.range 3).flatMap (fun j =>
    prodRows (T.ss o t 0) (T.st o t (2+j)) T.N (T.kidA j 0)) ++
  (List.range 3).flatMap (fun j =>
    prodRows (T.ss o t 1) (T.st o t (5+j)) T.N (T.kidA j 64)) ++
  (List.range 3).flatMap (fun j => onehotRows (T.es o t j) (T.C + (T.P + t)) (T.ex o t j)) ++
  (List.range 3).flatMap (fun j => prodRows (fun k => T.es o t j (T.C + k)) (T.et o t j)
    (T.P + t) (fun k => .wire (pr o k))) ++
  [zeroRow (.add (.wire (pr o (T.P + t))) (T.pairA (T.ss o t 0) (T.ss o t 1))),
   T.gate o t 0 (.add (T.entA o t 0) (T.pairA (T.ss o t 1) (T.ss o t 0))),
   T.gate o t 1 (.add (T.entA o t 0) (T.pairA (T.ss o t 0) (T.ss o t 2))),
   T.gate o t 1 (.add (T.entA o t 1) (T.pairA (T.ss o t 2) (T.ss o t 1))),
   T.gate o t 2 (.add (T.outA (T.st o t 0)) (T.outA (T.st o t 1)))] ++
  (List.range 3).map (fun j => T.gate o t 2
    (.add (T.entA o t j) (.add (T.outA (T.st o t (2+j))) (T.outA (T.st o t (5+j))))))

/-- The tape, ending in the pair `(l, r)`. -/
@[expose] def rows (o l r : Nat) : List (GateRow W) :=
  (List.range T.P).flatMap (fun p => T.primRows o p (T.prims.getD p .mul)) ++
  (List.range T.steps).flatMap (T.stepRows o) ++
  [zeroRow (.add (.wire (pr o (T.D - 1))) (.const (pairW l r)))]

/-! ## Decoding -/

section Decode

variable (o : Nat) (w : Array W)

/-- The index carried by an index wire. -/
abbrev at_ (x : Nat) : Nat := idxOf (wv w x)

/-- Entry `e` of the table. -/
@[expose] def pairAt (e : Nat) : Nat × Nat :=
  if e < T.C then T.constPair e
  else if e - T.C < T.P then (at_ w (T.px o (e - T.C) 0), at_ w (T.px o (e - T.C) 3))
  else (at_ w (T.sx o (e - T.C - T.P) 0), at_ w (T.sx o (e - T.C - T.P) 1))

/-- Step `t` as the kernel reads it. A congruence between two variables with
one head is a reflexivity. -/
@[expose] def genStep (t : Nat) : AurmConvStep :=
  if at_ w (T.kx o t) = 0 then .symm (at_ w (T.ex o t 0))
  else if at_ w (T.kx o t) = 1 then .trans (at_ w (T.ex o t 0)) (at_ w (T.ex o t 1))
  else match (arenaShape T.arena T.base w (at_ w (T.sx o t 0))).var? with
    | some _ => .refl (at_ w (T.sx o t 0))
    | none => .congKids (at_ w (T.sx o t 0)) (at_ w (T.sx o t 1))
        ((List.range (arenaShape T.arena T.base w (at_ w (T.sx o t 0))).valence.length).map
          (fun j => at_ w (T.ex o t j)))

@[expose] def convAt (e : Nat) : AurmConvStep :=
  if e < T.N then .refl e
  else if e < T.C then .deltaUnfold (T.constPair e).1 (T.constPair e).2
  else if e - T.C < T.P then .prim64Bin (T.prims.getD (e - T.C) .mul)
    (at_ w (T.px o (e - T.C) 0)) (at_ w (T.px o (e - T.C) 3))
  else T.genStep o w (e - T.C - T.P)

/-- The conversion tape the private wires encode. -/
@[expose] def convSteps : Array AurmConvStep :=
  ((List.range (T.C + T.D)).map (T.convAt o w)).toArray

end Decode

end TapeShape

/-! ## Soundness -/

private theorem table_get {α : Type} (f : Nat → α) {n i : Nat} (h : i < n) :
    ((List.range n).map f).toArray[i]? = some (f i) := by
  rw [List.getElem?_toArray, List.getElem?_map, List.getElem?_range h, Option.map_some]

/-- A tape whose steps are accepted one by one is accepted as a whole. -/
theorem runConv_table (b : AurmBundle) (R : ReplayTables) (pair : Nat → Nat × Nat) (K : Nat)
    (size : b.convSteps.size = K)
    (step : ∀ e < K, ∃ s, b.convSteps[e]? = some s ∧
      (b.convStep R ((List.range e).map pair).toArray s).1 = some (pair e)) :
    ∀ (n e : Nat) (c : ReplayCost), e + n = K →
      (b.runConv R n ((List.range e).map pair).toArray c).1 =
        some ((List.range K).map pair).toArray := by
  intro n
  induction n with
  | zero => intro e c h; rw [AurmBundle.runConv, ← h, Nat.add_zero]
  | succ n ih =>
    intro e c h
    obtain ⟨s, hs, ok⟩ := step e (by omega)
    have ix : b.convSteps.size - (n + 1) = e := by omega
    rw [AurmBundle.runConv, ix, hs]
    simp only
    cases hc : b.convStep R ((List.range e).map pair).toArray s with
    | mk verdict d =>
      rw [hc] at ok
      cases ok
      have pushed : ((List.range e).map pair).toArray.push (pair e) =
          ((List.range (e+1)).map pair).toArray := by
        rw [List.push_toArray, List.range_succ, List.map_append, List.map_cons, List.map_nil]
      simp only [pushed]
      exact ih (e+1) _ (by omega)

section Sound

variable {T : TapeShape} {o : Nat} {p w : Array W}

private theorem hot_ix {ix : Nat → Nat} {n x j : Nat} (cap : n ≤ UInt64.size)
    (h : OneHot w ix n x j) : TapeShape.at_ w x = j := by
  show idxOf (wv w x) = j
  rw [h.2.1]
  exact idxOf_embNat (Nat.lt_of_lt_of_le h.1 cap)

private theorem onehots {ix : Nat → Nat} {n x : Nat} (cap : n ≤ UInt64.size)
    (h : ∀ g ∈ onehotRows ix n x, Holds p w g) :
    OneHot w ix n x (TapeShape.at_ w x) := by
  obtain ⟨j, hj⟩ := onehot_sound cap h
  rw [hot_ix cap hj]
  exact hj

private theorem pairA_val {ix jx : Nat → Nat} {x y i j : Nat}
    (hi : OneHot w ix T.N x i) (hj : OneHot w jx T.N y j) :
    (T.pairA ix jx).val w = pairW i j := by
  rw [Aff.val_add, onehot_lookup hi embNat, onehot_lookup hj embHi]
  rfl

private theorem outA_val {ix tx : Nat → Nat} {x j : Nat} {v : Nat → Aff}
    (h : OneHot w ix T.N x j) (rows : ∀ g ∈ prodRows ix tx T.N v, Holds p w g) :
    (T.outA tx).val w = (v j).val w :=
  product_lookup h (fun k => (v k).val w) (prodRows_iff.mp rows)

/-- Everything the arena rows give the tape. -/
structure ArenaFacts (T : TapeShape) (w : Array W) : Prop where
  node : ∀ i, i < T.N → ∃ t, NodeFacts T.arena T.base w i t
  distinct : ∀ i j, i < j → j < T.N →
    arenaNode T.arena T.base w i ≠ arenaNode T.arena T.base w j

private theorem handle_bits (ok : T.Ok) : T.arena.hbits ≤ 64 :=
  Nat.le_trans ok.1.2.2.2.1 (show 30 ≤ 64 by decide)

private theorem kid_lo (ok : T.Ok) (A : ArenaFacts T w) {i j : Nat} (hi : i < T.N) (hj : j < 3) :
    (T.kidA j 0 i).val w = embNat (arenaHnd T.arena T.base w i j) := by
  obtain ⟨t, f⟩ := A.node i hi
  exact (val_bits w (T.arena.hnd T.base i j) 0 T.arena.hbits (f.hndBits j hj)).trans
    (pack_lo _ _ (handle_bits ok))

private theorem kid_hi (ok : T.Ok) (A : ArenaFacts T w) {i j : Nat} (hi : i < T.N) (hj : j < 3) :
    (T.kidA j 64 i).val w = embHi (arenaHnd T.arena T.base w i j) := by
  obtain ⟨t, f⟩ := A.node i hi
  exact (val_bits w (T.arena.hnd T.base i j) 64 T.arena.hbits (f.hndBits j hj)).trans
    (pack_hi _ _ (handle_bits ok))

private theorem hnd_lt (ok : T.Ok) (i j : Nat) :
    arenaHnd T.arena T.base w i j < UInt64.size :=
  Nat.lt_of_lt_of_le (natOf_lt _ _)
    (Nat.pow_le_pow_right (by decide) (handle_bits ok))

theorem constPair_lt (ok : T.Ok) {e : Nat} (h : e < T.C) :
    (T.constPair e).1 < T.N ∧ (T.constPair e).2 < T.N := by
  unfold TapeShape.constPair
  split
  · rename_i lt
    exact ⟨lt, lt⟩
  · have lt : e - T.N < T.delta.length := by
      have : e < T.N + T.delta.length := h
      omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem lt, Option.getD_some]
    exact ok.2.2.2.2.2 _ (List.getElem_mem lt)

/-! ### Word operators -/

private theorem ofNat_ext {a b : UInt64} (h : ∀ k < 64, a.toNat.testBit k = b.toNat.testBit k) :
    a = b := by
  apply UInt64.toNat_inj.mp
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < 64
  · exact h j hj
  · have big : (2:Nat)^64 ≤ 2^j := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le a.toNat_lt big),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le b.toNat_lt big)]

private theorem word_nat (f : Nat → Bool) : (UInt64.ofNat (natOf f 64)).toNat = natOf f 64 :=
  UInt64.toNat_ofNat_of_lt' (natOf_lt f 64)

private theorem add_words {a b s : Nat → Bool}
    (h : ∀ k < 64, s k = (a k ^^ b k ^^ carryB a b k)) :
    UInt64.ofNat (natOf s 64) = UInt64.ofNat (natOf a 64) + UInt64.ofNat (natOf b 64) := by
  apply UInt64.toNat_inj.mp
  have spec := carryB_spec a b 64
  have small := natOf_lt s 64
  rw [UInt64.toNat_add, word_nat, word_nat, word_nat]
  rw [← natOf_congr h] at spec
  split at spec <;> omega

theorem opRows_sound {op : BinPrim64} {q : Nat}
    (bits : ∀ i < 3, ∀ k < 64, wv w (T.pb o q i k) = bit (rd (wv w (T.pb o q i k))))
    (h : ∀ g ∈ T.opRows o q op, Holds p w g) :
    UInt64.ofNat (natOf (fun k => rd (wv w (T.pb o q 2 k))) 64) =
      op.eval (UInt64.ofNat (natOf (fun k => rd (wv w (T.pb o q 0 k))) 64))
        (UInt64.ofNat (natOf (fun k => rd (wv w (T.pb o q 1 k))) 64)) := by
  have b0 := bits 0 (by decide)
  have b1 := bits 1 (by decide)
  have b2 := bits 2 (by decide)
  cases op with
  | add =>
    have r := addRows_sound b0 b1 h
    exact add_words (fun k hk => by
      show rd (wv w (T.pb o q 2 k)) = _
      rw [r k hk, rd_bit])
  | sub =>
    have r := addRows_sound b2 b1 h
    have e := add_words (a := fun k => rd (wv w (T.pb o q 2 k)))
      (b := fun k => rd (wv w (T.pb o q 1 k))) (s := fun k => rd (wv w (T.pb o q 0 k)))
      (fun k hk => by
        show rd (wv w (T.pb o q 0 k)) = _
        rw [r k hk, rd_bit])
    show _ = _ - _
    rw [e, UInt64.add_sub_cancel]
  | mul =>
    have r := (holds_zeroRow _ p w).mp (h _ (List.mem_singleton.mpr rfl))
    rw [Aff.val_const] at r
    exact absurd r one_ne_zero
  | bitXor =>
    have r := (forall_fam 64 (fun k => zeroRow
      (.add (.add (.wire (T.pb o q 0 k)) (.wire (T.pb o q 1 k))) (.wire (T.pb o q 2 k)))) p w).mp h
    show _ = UInt64.ofBitVec _
    apply ofNat_ext
    intro k hk
    have e := (holds_zeroRow _ p w).mp (r k hk)
    simp only [Aff.val_add, Aff.val_wire] at e
    rw [b0 k hk, b1 k hk, bit_add] at e
    have e' : rd (wv w (T.pb o q 2 k)) =
        (rd (wv w (T.pb o q 0 k)) ^^ rd (wv w (T.pb o q 1 k))) := by rw [← add_eq_zero e, rd_bit]
    rw [Aurora.Prelude.BoundedXor.bvXor_eq_native, word_nat, natOf_get _ hk, e']
    show _ = (BitVec.toNat (_ ^^^ _)).testBit k
    rw [BitVec.toNat_xor, Nat.testBit_xor]
    show _ = (((UInt64.ofNat _).toNat.testBit k) ^^ ((UInt64.ofNat _).toNat.testBit k))
    rw [word_nat, word_nat, natOf_get _ hk, natOf_get _ hk]
  | bitAnd =>
    have r := (forall_fam 64 (fun k =>
      mk3 (.wire (T.pb o q 0 k)) (.wire (T.pb o q 1 k)) (.wire (T.pb o q 2 k))) p w).mp h
    show _ = UInt64.ofBitVec _
    apply ofNat_ext
    intro k hk
    have e := (holds_mk3 _ _ _ p w).mp (r k hk)
    simp only [Aff.val_wire] at e
    rw [b0 k hk, b1 k hk, bit_mul] at e
    have e' : rd (wv w (T.pb o q 2 k)) =
        (rd (wv w (T.pb o q 0 k)) && rd (wv w (T.pb o q 1 k))) := by rw [← e, rd_bit]
    rw [Aurora.Prelude.boundedAnd_eq_native, word_nat, natOf_get _ hk, e']
    show _ = (BitVec.toNat (_ &&& _)).testBit k
    rw [BitVec.toNat_and, Nat.testBit_and]
    show _ = (((UInt64.ofNat _).toNat.testBit k) && ((UInt64.ofNat _).toNat.testBit k))
    rw [word_nat, word_nat, natOf_get _ hk, natOf_get _ hk]

/-! ### Foldings of word operators -/

/-- The nodes the private wires encode, as the kernel receives them. -/
abbrev tapeNodes (T : TapeShape) (w : Array W) : Array AurmCamNode :=
  (arenaNodes T.arena T.base w).toArray

theorem tapeNodes_get {i : Nat} (h : i < T.N) :
    (tapeNodes T w)[i]? = some (arenaNode T.arena T.base w i) := table_get _ h

private theorem lit_node {i : Nat} (hi : i < T.N) (sh : arenaShape T.arena T.base w i = .lit) :
    litOf? (tapeNodes T w) i = some (UInt64.ofNat (arenaPay T.arena T.base w i)) := by
  have e : arenaNode T.arena T.base w i =
      .opNode (.kernel (.Prim64 (.lit (UInt64.ofNat (arenaPay T.arena T.base w i))))) [] 1 false := by
    unfold arenaNode
    rw [sh]
    rfl
  simp only [litOf?, tapeNodes_get hi, e, plainOp?, and_self, ↓reduceIte]

private theorem bin_node {i : Nat} {op : BinPrim64} (hi : i < T.N)
    (sh : arenaShape T.arena T.base w i = .bin op) :
    (tapeNodes T w)[i]? = some (.opNode (.kernel (.Prim64 (.bin op)))
      [(0, arenaHnd T.arena T.base w i 0), (0, arenaHnd T.arena T.base w i 1)] 1 false) := by
  rw [tapeNodes_get hi]
  unfold arenaNode
  rw [sh]
  rfl

private theorem cap_nodes (ok : T.Ok) : T.N ≤ UInt64.size :=
  Nat.le_trans ok.2.2.1 (show 65536 ≤ UInt64.size by decide)

theorem prim_sound (ok : T.Ok) (A : ArenaFacts T w) {q : Nat} {op : BinPrim64}
    (h : ∀ g ∈ T.primRows o q op, Holds p w g) :
    TapeShape.at_ w (T.px o q 0) < T.N ∧ TapeShape.at_ w (T.px o q 3) < T.N ∧
    wv w (TapeShape.pr o q) =
      pairW (TapeShape.at_ w (T.px o q 0)) (TapeShape.at_ w (T.px o q 3)) ∧
    checkPrim64Bin (tapeNodes T w) op (TapeShape.at_ w (T.px o q 0))
      (TapeShape.at_ w (T.px o q 3)) = true := by
  have cap := cap_nodes ok
  simp only [TapeShape.primRows, List.forall_mem_append, forall_famL, forall_fam] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hots, heads⟩, kid0⟩, kid1⟩, lits⟩, links⟩, words⟩, bools⟩, ops⟩ := h
  have hot (s : Nat) (hs : s < 4) := onehots cap (hots s hs)
  have H0 := hot 0 (by decide)
  have H1 := hot 1 (by decide)
  have H2 := hot 2 (by decide)
  have H3 := hot 3 (by decide)
  have r0 := (holds_zeroRow _ p w).mp (links _ List.mem_cons_self)
  have r1 := (holds_zeroRow _ p w).mp (links _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have r2 := (holds_zeroRow _ p w).mp
    (links _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  have r3 := (holds_zeroRow _ p w).mp (links _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
  rw [Aff.val_add, outA_val H0 heads, Aff.val_const, Aff.val_wire] at r0
  rw [Aff.val_add, outA_val H0 kid0, kid_lo ok A H0.1 (by decide), Aff.val_wire, H1.2.1] at r1
  rw [Aff.val_add, outA_val H0 kid1, kid_lo ok A H0.1 (by decide), Aff.val_wire, H2.2.1] at r2
  rw [Aff.val_add, Aff.val_wire, pairA_val H0 H3] at r3
  have bits : ∀ i < 3, ∀ k < 64, wv w (T.pb o q i k) = bit (rd (wv w (T.pb o q i k))) :=
    fun i hi k hk => (holds_boolRow _ p w).mp (bools i hi k hk)
  obtain ⟨t0, f0⟩ := A.node _ H0.1
  obtain ⟨shL, _⟩ := head_known ok.1 f0 (Sh.code_lt _) (add_eq_zero r0)
  rw [shAt_code] at shL
  have k0 := embNat_inj (hnd_lt ok _ _) (Nat.lt_of_lt_of_le H1.1 cap) (add_eq_zero r1)
  have k1 := embNat_inj (hnd_lt ok _ _) (Nat.lt_of_lt_of_le H2.1 cap) (add_eq_zero r2)
  have lit (s : Nat) (hs : s < 3) :
      litOf? (tapeNodes T w) (TapeShape.at_ w (T.px o q (1+s))) =
        some (UInt64.ofNat (natOf (fun k => rd (wv w (T.pb o q s k))) 64)) := by
    have H := hot (1+s) (by omega)
    have r := (holds_zeroRow _ p w).mp (words s hs)
    rw [Aff.val_add, outA_val H (lits s hs), Aff.val_add, Aff.val_const, Aff.val_wire,
      val_bits w (T.pb o q s) numShapes 64 (bits s hs)] at r
    obtain ⟨t, f⟩ := A.node _ H.1
    have word : headAt T.arena Sh.lit.code (fun k => rd (wv w (T.pb o q s k))) =
        F.add (pack (fun k => decide (k = Sh.lit.code)) 0 numShapes)
          (pack (fun k => rd (wv w (T.pb o q s k))) numShapes 64) := by
      rw [headAt, headOf, ok.2.1]
    obtain ⟨sh, pay⟩ := head_known ok.1 f (Sh.code_lt .lit) ((add_eq_zero r).trans word.symm)
    rw [shAt_code] at sh
    rw [lit_node H.1 sh, pay, ok.2.1]
  have node : (tapeNodes T w)[TapeShape.at_ w (T.px o q 0)]? =
      some (.opNode (.kernel (.Prim64 (.bin op)))
        [(0, TapeShape.at_ w (T.px o q 1)), (0, TapeShape.at_ w (T.px o q 2))] 1 false) := by
    rw [bin_node H0.1 shL, k0, k1]
  refine ⟨H0.1, H3.1, add_eq_zero r3, ?_⟩
  simp only [checkPrim64Bin, node, plainOp?, camKids, and_self, ↓reduceIte, lit 0 (by decide),
    lit 1 (by decide), lit 2 (by decide), opRows_sound bits ops, decide_true, beq_self_eq_true,
    Bool.and_self]

/-! ### General steps -/

private theorem kids_three (verified : Array (Nat × Nat)) (val : List Nat) (len : val.length ≤ 3)
    (a0 a1 a2 b0 b1 b2 : Nat) (ix : Nat → Nat)
    (h0 : 0 < val.length → verified[ix 0]? = some (a0, b0))
    (h1 : 1 < val.length → verified[ix 1]? = some (a1, b1))
    (h2 : 2 < val.length → verified[ix 2]? = some (a2, b2)) :
    checkKidsAt verified (val.zip [a0, a1, a2]) (val.zip [b0, b1, b2])
      ((List.range val.length).map ix) = true := by
  match val, len, h0, h1, h2 with
  | [], _, _, _, _ => rfl
  | [_], _, h0, _, _ =>
    have e0 := h0 (by simp)
    simp [checkKidsAt, List.range_succ, e0]
  | [_, _], _, h0, h1, _ =>
    have e0 := h0 (by simp)
    have e1 := h1 (by simp)
    simp [checkKidsAt, List.range_succ, e0, e1]
  | [_, _, _], _, h0, h1, h2 =>
    have e0 := h0 (by simp)
    have e1 := h1 (by simp)
    have e2 := h2 (by simp)
    simp [checkKidsAt, List.range_succ, e0, e1, e2]
  | _ :: _ :: _ :: _ :: _, len, _, _, _ =>
    simp only [List.length_cons] at len
    omega

/-- Two nodes with one head word agree in shape and payload. -/
private theorem heads_agree (ok : T.Ok) (A : ArenaFacts T w) {l r : Nat} (hl : l < T.N) (hr : r < T.N)
    (h : wv w (T.arena.hd T.base l) = wv w (T.arena.hd T.base r)) :
    arenaShape T.arena T.base w l = arenaShape T.arena T.base w r ∧
    arenaPay T.arena T.base w l = arenaPay T.arena T.base w r := by
  obtain ⟨tl, fl⟩ := A.node l hl
  obtain ⟨tr, fr⟩ := A.node r hr
  obtain ⟨sh, pay⟩ := head_known ok.1 fl fr.hot.1 (h.trans (headW_at fr))
  exact ⟨sh.trans (arenaShape_eq fr).symm, pay⟩

private theorem cong_sound (ok : T.Ok) (A : ArenaFacts T w) {l r : Nat} (hl : l < T.N)
    (hr : r < T.N) (h : wv w (T.arena.hd T.base l) = wv w (T.arena.hd T.base r))
    (op : (arenaShape T.arena T.base w l).var? = none) (verified : Array (Nat × Nat)) (ix : Nat → Nat)
    (kids : ∀ j < 3, j < (arenaShape T.arena T.base w l).valence.length → verified[ix j]? =
      some (arenaHnd T.arena T.base w l j, arenaHnd T.arena T.base w r j)) :
    checkCongKids (tapeNodes T w) verified l r
      ((List.range (arenaShape T.arena T.base w l).valence.length).map ix) = true := by
  obtain ⟨sh, pay⟩ := heads_agree ok A hl hr h
  have nl : arenaNode T.arena T.base w l = .opNode
      ((arenaShape T.arena T.base w l).op (arenaPay T.arena T.base w l))
      ((arenaShape T.arena T.base w l).valence.zip [arenaHnd T.arena T.base w l 0,
        arenaHnd T.arena T.base w l 1, arenaHnd T.arena T.base w l 2]) 1 false := by
    unfold arenaNode Sh.node
    rw [op]
  have nr : arenaNode T.arena T.base w r = .opNode
      ((arenaShape T.arena T.base w l).op (arenaPay T.arena T.base w l))
      ((arenaShape T.arena T.base w l).valence.zip [arenaHnd T.arena T.base w r 0,
        arenaHnd T.arena T.base w r 1, arenaHnd T.arena T.base w r 2]) 1 false := by
    unfold arenaNode Sh.node
    rw [← sh, ← pay, op]
  have len := Sh.valence_len (arenaShape T.arena T.base w l)
  have fst (a b c : Nat) : ((arenaShape T.arena T.base w l).valence.zip [a, b, c]).map Prod.fst =
      (arenaShape T.arena T.base w l).valence := List.map_fst_zip len
  simp only [checkCongKids, tapeNodes_get hl, tapeNodes_get hr, nl, nr, sameHead, camKids, fst,
    decide_true, Bool.true_and]
  exact kids_three verified _ len _ _ _ _ _ _ ix (kids 0 (by decide)) (kids 1 (by decide))
    (kids 2 (by decide))

/-- Two variables with one head are one node. -/
private theorem var_unique (ok : T.Ok) (A : ArenaFacts T w) {l r : Nat} (hl : l < T.N)
    (hr : r < T.N) (h : wv w (T.arena.hd T.base l) = wv w (T.arena.hd T.base r)) {hid : Bool}
    (var : (arenaShape T.arena T.base w l).var? = some hid) : l = r := by
  obtain ⟨sh, pay⟩ := heads_agree ok A hl hr h
  have same : arenaNode T.arena T.base w l = arenaNode T.arena T.base w r := by
    unfold arenaNode Sh.node
    rw [← sh, ← pay, var]
  rcases Nat.lt_trichotomy l r with lt | eq | gt
  · exact absurd same (A.distinct l r lt hr)
  · exact eq
  · exact absurd same.symm (A.distinct r l gt hl)

/-- The entries a step may read, as wires and as handles. -/
structure Earlier (T : TapeShape) (o : Nat) (w : Array W) (m : Nat) : Prop where
  word : ∀ d < m, wv w (TapeShape.pr o d) =
    pairW (T.pairAt o w (T.C + d)).1 (T.pairAt o w (T.C + d)).2
  bound : ∀ i < T.C + m, (T.pairAt o w i).1 < T.N ∧ (T.pairAt o w i).2 < T.N

private theorem gate_open {o t k : Nat} {a : Aff}
    (hot : OneHot w (T.kd o t) 3 (T.kx o t) k) (h : Holds p w (T.gate o t k a)) :
    a.val w = F.zero := by
  have r := (holds_mk3 _ _ _ p w).mp h
  rw [Aff.val_wire, Aff.val_const, hot.2.2 k hot.1, decide_eq_true rfl] at r
  exact (F.one_mul _).symm.trans r

theorem step_sound_conv (ok : T.Ok) (A : ArenaFacts T w) {t : Nat} (ht : t < T.steps)
    (prior : Earlier T o w (T.P + t)) (h : ∀ g ∈ T.stepRows o t, Holds p w g) :
    TapeShape.at_ w (T.sx o t 0) < T.N ∧ TapeShape.at_ w (T.sx o t 1) < T.N ∧
    wv w (TapeShape.pr o (T.P + t)) =
      pairW (TapeShape.at_ w (T.sx o t 0)) (TapeShape.at_ w (T.sx o t 1)) ∧
    ∀ (b : AurmBundle) (R : ReplayTables) (verified : Array (Nat × Nat)),
      b.camNodes = tapeNodes T w →
      (∀ i < T.C + (T.P + t), verified[i]? = some (T.pairAt o w i)) →
      (b.convStep R verified (T.genStep o w t)).1 =
        some (TapeShape.at_ w (T.sx o t 0), TapeShape.at_ w (T.sx o t 1)) := by
  have cap := cap_nodes ok
  have big : T.C + (T.P + t) ≤ UInt64.size :=
    Nat.le_trans (by show _ ≤ T.C + (T.P + T.steps); omega) ok.2.2.2.1
  simp only [TapeShape.stepRows, List.forall_mem_append, forall_famL, forall_fam] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hots, kind⟩, headL⟩, headR⟩, kidsL⟩, kidsR⟩, ents⟩, prods⟩, links⟩, congs⟩ := h
  have H0 := onehots cap (hots 0 (by decide))
  have H1 := onehots cap (hots 1 (by decide))
  have H2 := onehots cap (hots 2 (by decide))
  have HK := onehots (show 3 ≤ UInt64.size by decide) kind
  have HE (j : Nat) (hj : j < 3) := onehots big (ents j hj)
  have lt64 {i : Nat} (hi : i < T.N) : i < UInt64.size := Nat.lt_of_lt_of_le hi cap
  have entry (j : Nat) (hj : j < 3) : (T.entA o t j).val w =
      pairW (T.pairAt o w (TapeShape.at_ w (T.ex o t j))).1
        (T.pairAt o w (TapeShape.at_ w (T.ex o t j))).2 := by
    have look := mixed_lookup (c := fun e => pairW (T.constPair e).1 (T.constPair e).2)
      (v := fun k => (Aff.wire (TapeShape.pr o k)).val w) (HE j hj) (prodRows_iff.mp (prods j hj))
    refine look.trans ?_
    have hi := (HE j hj).1
    by_cases c : TapeShape.at_ w (T.ex o t j) < T.C
    · rw [ite_eq_left c, TapeShape.pairAt, ite_eq_left c]
    · have back : T.C + (TapeShape.at_ w (T.ex o t j) - T.C) = TapeShape.at_ w (T.ex o t j) := by
        omega
      rw [ite_eq_right c, Aff.val_wire, prior.word _ (by omega), back]
  have eb (j : Nat) (hj : j < 3) := prior.bound _ (HE j hj).1
  have r0 := (holds_zeroRow _ p w).mp (links _ List.mem_cons_self)
  rw [Aff.val_add, Aff.val_wire, pairA_val H0 H1] at r0
  refine ⟨H0.1, H1.1, add_eq_zero r0, ?_⟩
  intro b R verified nodes table
  have three := HK.1
  have get (j : Nat) (hj : j < 3) := table _ (HE j hj).1
  unfold TapeShape.genStep
  by_cases k0 : TapeShape.at_ w (T.kx o t) = 0
  · rw [ite_eq_left k0]
    rw [k0] at HK
    have g := gate_open HK (links _ (List.mem_cons_of_mem _ List.mem_cons_self))
    rw [Aff.val_add, entry 0 (by decide), pairA_val H1 H0] at g
    obtain ⟨e1, e2⟩ := pairW_inj (lt64 (eb 0 (by decide)).1) (lt64 (eb 0 (by decide)).2)
      (lt64 H1.1) (lt64 H0.1) (add_eq_zero g)
    simp only [AurmBundle.convStep, get 0 (by decide), Option.map_some, e1, e2]
  · rw [ite_eq_right k0]
    by_cases k1 : TapeShape.at_ w (T.kx o t) = 1
    · rw [ite_eq_left k1]
      rw [k1] at HK
      have g0 := gate_open HK (links _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        List.mem_cons_self)))
      have g1 := gate_open HK (links _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ List.mem_cons_self))))
      rw [Aff.val_add, entry 0 (by decide), pairA_val H0 H2] at g0
      rw [Aff.val_add, entry 1 (by decide), pairA_val H2 H1] at g1
      obtain ⟨e1, e2⟩ := pairW_inj (lt64 (eb 0 (by decide)).1) (lt64 (eb 0 (by decide)).2)
        (lt64 H0.1) (lt64 H2.1) (add_eq_zero g0)
      obtain ⟨e3, e4⟩ := pairW_inj (lt64 (eb 1 (by decide)).1) (lt64 (eb 1 (by decide)).2)
        (lt64 H2.1) (lt64 H1.1) (add_eq_zero g1)
      simp only [AurmBundle.convStep, get 0 (by decide), get 1 (by decide), e1, e2, e3, e4,
        beq_self_eq_true, ↓reduceIte]
    · rw [ite_eq_right k1]
      have k2 : TapeShape.at_ w (T.kx o t) = 2 := by omega
      rw [k2] at HK
      have g := gate_open HK (links _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
      rw [Aff.val_add, outA_val H0 headL, outA_val H1 headR, Aff.val_wire, Aff.val_wire] at g
      have heads := add_eq_zero g
      cases var : (arenaShape T.arena T.base w (TapeShape.at_ w (T.sx o t 0))).var? with
      | some hid =>
        have same := var_unique ok A H0.1 H1.1 heads var
        have size : b.camNodes.size = T.N := by
          rw [nodes, List.size_toArray, arenaNodes, List.length_map, List.length_range]
        simp only [AurmBundle.convStep, unpaid, size, H0.1, decide_true, ↓reduceIte]
        rw [← same]
      | none =>
        have kid (j : Nat) (hj : j < 3) :
            T.pairAt o w (TapeShape.at_ w (T.ex o t j)) =
              (arenaHnd T.arena T.base w (TapeShape.at_ w (T.sx o t 0)) j,
               arenaHnd T.arena T.base w (TapeShape.at_ w (T.sx o t 1)) j) := by
          have c := gate_open HK (congs j hj)
          rw [Aff.val_add, entry j hj, Aff.val_add, outA_val H0 (kidsL j hj),
            outA_val H1 (kidsR j hj), kid_lo ok A H0.1 hj, kid_hi ok A H1.1 hj] at c
          obtain ⟨e1, e2⟩ := pairW_inj (lt64 (eb j hj).1) (lt64 (eb j hj).2)
            (hnd_lt ok _ _) (hnd_lt ok _ _) (add_eq_zero c)
          exact Prod.ext e1 e2
        have accepted := cong_sound ok A H0.1 H1.1 heads var verified
          (fun j => TapeShape.at_ w (T.ex o t j))
          (fun j hj _ => (get j hj).trans (congrArg some (kid j hj)))
        simp only [AurmBundle.convStep, unpaid, nodes, accepted, ↓reduceIte]

/-! ### The whole tape -/

theorem earlier_all (ok : T.Ok) (A : ArenaFacts T w)
    (prims : ∀ q < T.P, ∀ g ∈ T.primRows o q (T.prims.getD q .mul), Holds p w g)
    (steps : ∀ t < T.steps, ∀ g ∈ T.stepRows o t, Holds p w g) :
    ∀ m, m ≤ T.D → Earlier T o w m := by
  intro m
  induction m with
  | zero =>
    intro _
    refine ⟨fun d hd => absurd hd (Nat.not_lt_zero d), fun i hi => ?_⟩
    rw [TapeShape.pairAt, ite_eq_left (show i < T.C from hi)]
    exact constPair_lt ok hi
  | succ m ih =>
    intro hm
    have prior := ih (Nat.le_of_succ_le hm)
    have here : wv w (TapeShape.pr o m) =
        pairW (T.pairAt o w (T.C + m)).1 (T.pairAt o w (T.C + m)).2 ∧
        (T.pairAt o w (T.C + m)).1 < T.N ∧ (T.pairAt o w (T.C + m)).2 < T.N := by
      have a : ¬ T.C + m < T.C := by omega
      have e : T.C + m - T.C = m := Nat.add_sub_cancel_left _ _
      rw [TapeShape.pairAt, ite_eq_right a, e]
      by_cases c : m < T.P
      · rw [ite_eq_left c]
        obtain ⟨l, r, word, _⟩ := prim_sound ok A (prims m c)
        exact ⟨word, l, r⟩
      · rw [ite_eq_right c]
        have back : T.P + (m - T.P) = m := by omega
        have ht : m - T.P < T.steps := by
          have : m < T.P + T.steps := hm
          omega
        obtain ⟨l, r, word, _⟩ := step_sound_conv ok A ht (back.symm ▸ prior) (steps _ ht)
        rw [back] at word
        exact ⟨word, l, r⟩
    constructor
    · intro d hd
      rcases Nat.lt_succ_iff_lt_or_eq.mp hd with lt | eq
      · exact prior.word d lt
      · rw [eq]; exact here.1
    · intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp (show i < (T.C + m) + 1 from hi) with lt | eq
      · exact prior.bound i lt
      · rw [eq]; exact here.2

/-- **Satisfied tape rows are an accepted replay.** Take any bundle that
carries the decoded nodes and the decoded tape. If its environment allows the
public unfoldings, the kernel's replay accepts it and ends in `(l, r)`. -/
theorem replay_sound (ok : T.Ok) (A : ArenaFacts T w) {l r : Nat} (hl : l < T.N) (hr : r < T.N)
    (h : ∀ g ∈ T.rows o l r, Holds p w g) (b : AurmBundle)
    (nodes : b.camNodes = tapeNodes T w) (steps : b.convSteps = T.convSteps o w)
    (delta : ∀ q ∈ T.delta, checkDelta b.camNodes b.envEntries q.1 q.2 = true) :
    b.replay = some (l, r) := by
  rw [TapeShape.rows, List.forall_mem_append, List.forall_mem_append, forall_famL,
    forall_famL] at h
  obtain ⟨⟨hp, ht⟩, last⟩ := h
  have all := earlier_all ok A hp ht
  have pos : 0 < T.D := ok.2.2.2.2.1
  have size : b.convSteps.size = T.C + T.D := by
    rw [steps, TapeShape.convSteps, List.size_toArray, List.length_map, List.length_range]
  have csize : b.camNodes.size = T.N := by
    rw [nodes, List.size_toArray, arenaNodes, List.length_map, List.length_range]
  have run := runConv_table b b.tables (T.pairAt o w) (T.C + T.D) size (by
    intro e he
    refine ⟨T.convAt o w e, by rw [steps]; exact table_get _ he, ?_⟩
    have table : ∀ i < e, ((List.range e).map (T.pairAt o w)).toArray[i]? =
        some (T.pairAt o w i) := fun i hi => table_get _ hi
    unfold TapeShape.convAt
    by_cases c1 : e < T.N
    · have c : e < T.C := Nat.lt_of_lt_of_le c1 (Nat.le_add_right _ _)
      rw [ite_eq_left c1, TapeShape.pairAt, ite_eq_left c, TapeShape.constPair, ite_eq_left c1]
      simp only [AurmBundle.convStep, unpaid, csize, c1, decide_true, ↓reduceIte]
    · rw [ite_eq_right c1]
      by_cases c2 : e < T.C
      · rw [ite_eq_left c2, TapeShape.pairAt, ite_eq_left c2]
        have lt : e - T.N < T.delta.length := by
          have : e < T.N + T.delta.length := c2
          omega
        have here : T.constPair e = T.delta[e - T.N] := by
          rw [TapeShape.constPair, ite_eq_right c1, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem lt, Option.getD_some]
        have d := delta _ (List.getElem_mem lt)
        rw [here]
        simp only [AurmBundle.convStep, unpaid, d, ↓reduceIte]
      · rw [ite_eq_right c2, TapeShape.pairAt, ite_eq_right c2]
        by_cases c3 : e - T.C < T.P
        · rw [ite_eq_left c3, ite_eq_left c3]
          obtain ⟨_, _, _, accepted⟩ := prim_sound ok A (hp _ c3)
          rw [← nodes] at accepted
          simp only [AurmBundle.convStep, unpaid, accepted, ↓reduceIte]
        · rw [ite_eq_right c3, ite_eq_right c3]
          have back : T.C + (T.P + (e - T.C - T.P)) = e := by omega
          have lt : e - T.C - T.P < T.steps := by
            have : e < T.C + (T.P + T.steps) := he
            omega
          obtain ⟨_, _, _, accepted⟩ := step_sound_conv ok A lt
            (all _ (by show _ ≤ T.P + T.steps; omega)) (ht _ lt)
          exact accepted b b.tables _ nodes (fun i hi => table i (by omega)))
    (T.C + T.D) 0 ⟨0, 0⟩ (Nat.zero_add _)
  have final : T.pairAt o w (T.C + T.D - 1) = (l, r) := by
    have z := (holds_zeroRow _ p w).mp (last _ (List.mem_singleton.mpr rfl))
    have E := all T.D (Nat.le_refl _)
    have e : T.C + (T.D - 1) = T.C + T.D - 1 := by omega
    rw [Aff.val_add, Aff.val_wire, Aff.val_const, E.word _ (by omega), e] at z
    have cap := cap_nodes ok
    have bd := E.bound (T.C + T.D - 1) (by omega)
    obtain ⟨e1, e2⟩ := pairW_inj (Nat.lt_of_lt_of_le bd.1 cap) (Nat.lt_of_lt_of_le bd.2 cap)
      (Nat.lt_of_lt_of_le hl cap) (Nat.lt_of_lt_of_le hr cap) (add_eq_zero z)
    exact Prod.ext e1 e2
  unfold AurmBundle.replay AurmBundle.replayRun
  rw [size]
  refine (congrArg (fun x => Option.bind x (·.back?)) run).trans ?_
  show ((List.range (T.C + T.D)).map (T.pairAt o w)).toArray.back? = some (l, r)
  rw [Array.back?, List.size_toArray, List.length_map, List.length_range,
    table_get _ (show T.C + T.D - 1 < T.C + T.D by omega), final]

/-! ### The decoded nodes are an arena -/

private theorem Sh.node_fits (sh : Sh) (q a b c : Nat) (hq : q < 18446744073709551616)
    (small : ∀ e ∈ sh.valence.zip [a, b, c], e.2 < 65536) :
    camFits (sh.node q [a, b, c]) = true := by
  have word (x : UInt64) : x.toNat < 18446744073709551616 := x.toNat_lt
  cases sh with
  | bvar hid => simpa [camFits, camWidthFits, Sh.node, Sh.var?] using hq
  | coh n | data n | con n | codata n | obs n => cases n <;> simp_all [camFits, camWidthFits,
      camArityFits, Sh.node, Sh.var?, Sh.op, Sh.valence, Ar.n, Ar3.n, AuroraOp.fields,
      AuroraOp.kernelFields, AuroraOp.valence, KernelOp.valence]
  | univ g => cases g <;> simp_all [camFits, camWidthFits, camArityFits, Sh.node, Sh.var?, Sh.op,
      Sh.valence, AuroraOp.fields, AuroraOp.kernelFields, AuroraOp.valence, KernelOp.valence]
  | isect f => cases f <;> simp_all [camFits, camWidthFits, camArityFits, Sh.node, Sh.var?, Sh.op,
      Sh.valence, AuroraOp.fields, AuroraOp.kernelFields, AuroraOp.valence, KernelOp.valence]
  | shift f => cases f <;> simp_all [camFits, camWidthFits, camArityFits, Sh.node, Sh.var?, Sh.op,
      Sh.valence, AuroraOp.fields, AuroraOp.kernelFields, AuroraOp.valence, KernelOp.valence]
  | cut f => cases f <;> simp_all [camFits, camWidthFits, camArityFits, Sh.node, Sh.var?, Sh.op,
      Sh.valence, AuroraOp.fields, AuroraOp.kernelFields, AuroraOp.valence, KernelOp.valence]
  | const s m => cases s <;> cases m <;> simp_all [camFits, camWidthFits, camArityFits, Sh.node,
      Sh.var?, Sh.op, Sh.valence, AuroraOp.fields, AuroraOp.kernelFields, AuroraOp.valence,
      KernelOp.valence]
  | bin f => cases f <;> simp_all [camFits, camWidthFits, camArityFits, Sh.node, Sh.var?, Sh.op,
      Sh.valence, AuroraOp.fields, AuroraOp.kernelFields, AuroraOp.valence, KernelOp.valence,
      PrimOp64.arity]
  | lit => simpa [camFits, camWidthFits, camArityFits, Sh.node, Sh.var?, Sh.op, Sh.valence,
      AuroraOp.fields, AuroraOp.kernelFields, AuroraOp.valence, KernelOp.valence, PrimOp64.arity]
      using word (UInt64.ofNat q)
  | hom | certCut => simp_all [camFits, camWidthFits, camArityFits, Sh.node, Sh.var?, Sh.op,
      Sh.valence, AuroraOp.fields, AuroraOp.kernelFields, AuroraOp.valence, KernelOp.valence]

/-- The decoded nodes pass the kernel's arena check. -/
theorem tape_arena (ok : T.Ok) (A : ArenaFacts T w) :
    ∃ a, toCamArena? (tapeNodes T w) = some a := by
  have at_ {i : Nat} {nd : AurmCamNode} (h : (tapeNodes T w)[i]? = some nd) :
      i < T.N ∧ nd = arenaNode T.arena T.base w i := by
    have lt : i < T.N := by
      have := (Array.getElem?_eq_some_iff.mp h).choose
      rwa [List.size_toArray, arenaNodes, List.length_map, List.length_range] at this
    exact ⟨lt, Option.some.inj (h.symm.trans (tapeNodes_get lt))⟩
  have edge {i : Nat} (hi : i < T.N) :
      HomoiconicArena.ScopedBelow i (arenaNode T.arena T.base w i) := by
    obtain ⟨t, f⟩ := A.node i hi
    exact node_scoped f
  refine toCamArena?_total ?_ ?_ ?_
  · intro nd mem
    obtain ⟨i, hi⟩ := Array.mem_iff_getElem?.mp mem
    obtain ⟨lt, rfl⟩ := at_ hi
    have e := edge lt
    unfold arenaNode at e ⊢
    apply Sh.node_fits _ _ _ _ _ (arenaPay_lt ok.1 i)
    intro x hx
    cases var : (arenaShape T.arena T.base w i).var? with
    | some hid =>
      simp only [Sh.valence, var, List.zip_nil_left, List.not_mem_nil] at hx
    | none =>
      simp only [Sh.node, var] at e
      exact Nat.lt_of_lt_of_le (Nat.lt_trans (e.2 x hx) lt) ok.2.2.1
  · intro i nd h
    obtain ⟨lt, rfl⟩ := at_ h
    exact edge lt
  · intro i j nd hi hj
    obtain ⟨li, ei⟩ := at_ hi
    obtain ⟨lj, ej⟩ := at_ hj
    have same := ei.symm.trans ej
    rcases Nat.lt_trichotomy i j with lt | eq | gt
    · exact absurd same (A.distinct i j lt lj)
    · exact eq
    · exact absurd same.symm (A.distinct j i gt li)

end Sound

end Aurora.Lithium.ZkCircuit
end
