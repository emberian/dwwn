module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Init.Data.BitVec.Bitblast
public import Aurora.Hardware.Silicon.ClockWire

public section
namespace Aurora.Hardware

variable {w aw : Nat} {src dst : ClockDom}

/-- Registered value at a source edge. -/
def gray (x : BitVec w) : BitVec w := x ^^^ (x >>> 1)

theorem gray_injective {x y : BitVec w} (h : gray x = gray y) : x = y := by
  have he : ∀ k i : Nat, w ≤ i + k → x.getLsbD i = y.getLsbD i := by
    intro k
    induction k with
    | zero =>
      intro i hi
      rw [BitVec.getLsbD_of_ge x i hi, BitVec.getLsbD_of_ge y i hi]
    | succ k ih =>
      intro i hi
      have e := congrArg (fun z => z.getLsbD i) h
      simp only [gray, BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight, ih (1+i) (by omega)] at e
      exact Bool.xor_left_inj.mp e
  exact BitVec.eq_of_getLsbD_eq fun i _ => he w i (by omega)

private def incCarry (x : BitVec w) (i : Nat) := BitVec.carry i x 0 true

private theorem incCarry_succ (x : BitVec w) (i : Nat) :
    incCarry x (i+1) = (x.getLsbD i && incCarry x i) := by
  simp [incCarry, BitVec.carry_succ]

private theorem incBit (x : BitVec w) {i : Nat} (hi : i < w) :
    (x + 1).getLsbD i = (x.getLsbD i ^^ incCarry x i) := by
  simpa [incCarry, BitVec.ofBool, BitVec.setWidth_ofNat_one_eq_ofNat_one_of_lt (v := 1) (by decide)] using BitVec.getLsbD_add_add_bool hi x 0 true

private theorem carry_cut (x : BitVec w) {i : Nat} (hi : i < w)
    (h : (gray (x+1)).getLsbD i ≠ (gray x).getLsbD i) :
    incCarry x i = true ∧ (i+1 = w ∨ incCarry x (i+1) = false) := by
  simp only [gray, BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight, Nat.add_comm 1 i,
    incBit x hi] at h
  by_cases htop : i+1 = w
  · rw [BitVec.getLsbD_of_ge _ _ (show w ≤ i+1 by omega), BitVec.getLsbD_of_ge _ _ (show w ≤ i+1 by omega)] at h
    cases hc : incCarry x i <;> simp_all
  rw [incBit x (show i+1 < w by omega), incCarry_succ] at h
  rw [incCarry_succ]
  cases hc : incCarry x i <;> cases hb : x.getLsbD i <;>
    cases ht : x.getLsbD (i+1) <;> simp_all

private theorem change_lt_absurd (x : BitVec w) {i j : Nat} (hij : i < j) (hj : j < w)
    (a : (gray (x+1)).getLsbD i ≠ (gray x).getLsbD i)
    (b : (gray (x+1)).getLsbD j ≠ (gray x).getLsbD j) : False := by
  have base := (carry_cut x (Nat.lt_trans hij hj) a).2.resolve_left (by omega)
  have stop : ∀ n, i+1 ≤ n → incCarry x n = false := by
    intro n hn
    induction n with
    | zero => omega
    | succ n ih =>
      by_cases eq : i+1 = n+1
      · exact eq ▸ base
      rw [incCarry_succ, ih (by omega), Bool.and_false]
  exact Bool.false_ne_true ((stop j hij).symm.trans (carry_cut x hj b).1)

/-- Hamming distance ≤ 1, including the wrap to zero. This is a property of
successive *source* edges. A slower receiving domain can skip several codes. -/
theorem grayStep_hamming_distance_one (x : BitVec w) (i j : Fin w)
    (a : (gray (x+1)).getLsbD i ≠ (gray x).getLsbD i)
    (b : (gray (x+1)).getLsbD j ≠ (gray x).getLsbD j) : i = j := by
  apply Fin.ext
  rcases Nat.lt_trichotomy i.val j.val with lt | eq | gt
  · exact (change_lt_absurd x lt j.isLt a b).elim
  · exact eq
  · exact (change_lt_absurd x gt i.isLt b a).elim

/-- For positive widths the distance is exactly one. -/
theorem grayStep_changes (x : BitVec (aw+1)) :
    ∃ i : Fin (aw+1), (gray (x+1)).getLsbD i ≠ (gray x).getLsbD i := by
  by_cases h : ∃ i : Fin (aw+1), (gray (x+1)).getLsbD i ≠ (gray x).getLsbD i
  · exact h
  have e : gray (x+1) = gray x := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    exact Decidable.byContradiction (fun ne => h ⟨⟨i,hi⟩, ne⟩)
  have inc := gray_injective e
  rw [BitVec.add_comm] at inc
  have bad := congrArg (fun z => (z-x).getLsbD 0) inc
  simp [BitVec.add_sub_cancel] at bad

/-! A dual-port circular RAM with one wrap bit on each pointer. Each event is
one local edge, in arbitrary interleaving. Assumptions are joint reset,
coherent sampling of a source Gray register and no combinational glitch
between the register and synchronizer. Analog settling is outside the model. -/

structure GrayFifo (src dst : ClockDom) (aw w : Nat) where
  wp : Wire src (aw+1)
  rp : Wire dst (aw+1)
  writeAtRead : Wire.Sync2 dst (aw+1)
  readAtWrite : Wire.Sync2 src (aw+1)
  mem : BitVec aw → BitVec w

inductive FifoEdge (src dst : ClockDom) (w : Nat) where
  | write (offer : Option (Wire src w))
  | read (ready : Bool)

structure FifoStep (src dst : ClockDom) (aw w : Nat) where
  next : GrayFifo src dst aw w
  accepted : Option (Wire src w)
  emitted : Option (Wire dst w)

namespace GrayFifo

def reset : GrayFifo src dst aw w :=
  ⟨⟨0⟩, ⟨0⟩, ⟨⟨0⟩, ⟨0⟩⟩, ⟨⟨0⟩, ⟨0⟩⟩, fun _ => 0⟩

/-- Full iff the synchronized read pointer is one lap behind the write pointer. -/
def full (s : GrayFifo src dst aw w) : Bool :=
  gray (s.wp.bits - BitVec.ofNat (aw+1) (2^aw)) == s.readAtWrite.second.bits

/-- Moving one lap toggles only the high binary bit, hence the high
two Gray bits (just the high bit for the one-slot FIFO). -/
theorem gray_lap (p : BitVec (aw+1)) :
    gray (p - BitVec.ofNat (aw+1) (2^aw)) =
      gray p ^^^ gray (BitVec.intMin (aw+1)) := by
  have top : BitVec.ofNat (aw+1) (2^aw) = BitVec.intMin (aw+1) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, BitVec.toNat_intMin, Nat.add_sub_cancel]
  have toggle : p + BitVec.intMin (aw+1) = p ^^^ BitVec.intMin (aw+1) := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have zero : (BitVec.intMin (aw+1)).toNat % 2^i = 0 := by
      rw [BitVec.toNat_intMin_of_pos (by omega)]
      exact Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow _ (by omega))
    have small := Nat.mod_lt p.toNat (Nat.two_pow_pos i)
    rw [BitVec.getLsbD_add hi, BitVec.getLsbD_xor]
    rw [BitVec.carry, zero]
    simp [Nat.not_le.mpr small]
  rw [top, BitVec.sub_eq_add_neg, BitVec.neg_intMin, toggle]
  simp only [gray, BitVec.ushiftRight_xor_distrib]
  ac_rfl

/-- The full comparator used by the emitted depth-eight FIFO. -/
theorem full_eq_sv (s : GrayFifo src dst 3 w) :
    s.full = (gray s.wp.bits == (s.readAtWrite.second.bits ^^^ 12#4)) := by
  have mask : gray (BitVec.intMin 4) = 12#4 := by decide +kernel
  rw [full, gray_lap, mask]
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq, beq_iff_eq, ← BitVec.xor_left_inj (12#4) (x := gray s.wp.bits ^^^ 12#4)]
  simp [BitVec.xor_assoc]

def empty (s : GrayFifo src dst aw w) : Bool :=
  gray s.rp.bits == s.writeAtRead.second.bits

def store (mem : BitVec aw → BitVec w) (i : BitVec aw) (x : BitVec w) :=
  fun j => if j = i then x else mem j

end GrayFifo

/-- One local clock edge. Only the second synchronizer stages drive flow
control. Idle edges still sample and advance the synchronizer. -/
def asyncFifoGray (_cross : src ≠ dst) (s : GrayFifo src dst aw w) :
    FifoEdge src dst w → FifoStep src dst aw w
  | .write input =>
    let sampled := { s with readAtWrite := s.readAtWrite.tick (⟨gray s.rp.bits⟩ : Wire dst (aw+1)) }
    match (if s.full then none else input) with
    | none => ⟨sampled, none, none⟩
    | some data =>
      ⟨{ sampled with
         wp := ⟨s.wp.bits + 1⟩
         mem := GrayFifo.store s.mem (s.wp.bits.setWidth aw) data.bits }, some data, none⟩
  | .read ready =>
    let sampled := { s with writeAtRead := s.writeAtRead.tick (⟨gray s.wp.bits⟩ : Wire src (aw+1)) }
    if ready && !s.empty then
      ⟨{ sampled with rp := ⟨s.rp.bits + 1⟩ }, none, some ⟨s.mem (s.rp.bits.setWidth aw)⟩⟩
    else ⟨sampled, none, none⟩

/-- Each transmitted Gray bus changes in at most one bit at every edge. -/
def GrayTransition (x y : BitVec w) : Prop :=
  ∀ i j : Fin w, (gray y).getLsbD i ≠ (gray x).getLsbD i →
    (gray y).getLsbD j ≠ (gray x).getLsbD j → i = j

private theorem gray_hold (x : BitVec w) : GrayTransition x x := by
  intro i _ h
  exact (h rfl).elim

theorem asyncFifoGray_source_hamming (cross : src ≠ dst) (s : GrayFifo src dst aw w)
    (e : FifoEdge src dst w) :
    let t := (asyncFifoGray cross s e).next
    GrayTransition s.wp.bits t.wp.bits ∧ GrayTransition s.rp.bits t.rp.bits := by
  cases e with
  | write x =>
    simp only [asyncFifoGray]
    split
    · exact ⟨gray_hold _, gray_hold _⟩
    · exact ⟨grayStep_hamming_distance_one _, gray_hold _⟩
  | read ready =>
    simp only [asyncFifoGray]
    split
    · exact ⟨gray_hold _, grayStep_hamming_distance_one _⟩
    · exact ⟨gray_hold _, gray_hold _⟩

namespace GrayFifo

/-- Ghost timestamps are confined to the simulation proof. All decisions
above use bounded words, including when the physical pointers wrap. -/
def view (wr rd w₁ w₂ r₁ r₂ : Nat) (mem : BitVec aw → BitVec w) : GrayFifo src dst aw w :=
  let p := BitVec.ofNat (aw+1)
  ⟨⟨p wr⟩, ⟨p rd⟩, ⟨⟨gray (p w₁)⟩, ⟨gray (p w₂)⟩⟩,
    ⟨⟨gray (p r₁)⟩, ⟨gray (p r₂)⟩⟩, mem⟩

def Stores (mem : BitVec aw → BitVec w) (rd : Nat) (q : List (BitVec w)) : Prop :=
  ∀ i (h : i < q.length), mem (BitVec.ofNat aw (rd + i)) = q[i]

inductive Represents : GrayFifo src dst aw w → List (BitVec w) → Prop where
  | mk {wr rd w₁ w₂ r₁ r₂ : Nat} {mem : BitVec aw → BitVec w} {q : List (BitVec w)}
      (bounds : r₂ ≤ r₁ ∧ r₁ ≤ rd ∧ rd ≤ w₂ ∧ w₂ ≤ w₁ ∧ w₁ ≤ wr ∧ wr ≤ r₂ + 2^aw)
      (len : wr = rd + q.length) (data : Stores mem rd q) :
      Represents (view wr rd w₁ w₂ r₁ r₂ mem) q

theorem reset_represents : Represents (reset : GrayFifo src dst aw w) [] := by
  simpa [reset, view, gray] using
    (Represents.mk (src := src) (dst := dst) (wr := 0) (rd := 0) (w₁ := 0) (w₂ := 0)
      (r₁ := 0) (r₂ := 0) (mem := fun _ : BitVec aw => (0 : BitVec w)) (q := [])
      (by simp) rfl (by simp [Stores]))

private theorem ptr_offset_eq {base n m : Nat} (hn : n < 2^aw) (hm : m < 2^aw)
    (eq : BitVec.ofNat aw (base+n) = BitVec.ofNat aw (base+m)) : n = m := by
  rw [Nat.add_comm base n, Nat.add_comm base m, BitVec.ofNat_add, BitVec.ofNat_add] at eq
  have e := congrArg (fun z => (z - BitVec.ofNat aw base).toNat) eq
  simpa only [BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn,
    Nat.mod_eq_of_lt hm] using e

private theorem store_append {mem : BitVec aw → BitVec w} {rd : Nat} {q : List (BitVec w)}
    (h : Stores mem rd q) (room : q.length < 2^aw) (x : BitVec w) :
    Stores (store mem (BitVec.ofNat aw (rd + q.length)) x) rd (q ++ [x]) := by
  intro i hi
  simp only [List.length_append, List.length_cons, List.length_nil] at hi
  by_cases lt : i < q.length
  · have noAlias : BitVec.ofNat aw (rd + i) ≠ BitVec.ofNat aw (rd + q.length) := by
      intro eq
      exact Nat.ne_of_lt lt (ptr_offset_eq (Nat.lt_trans lt room) room eq)
    rw [List.getElem_append_left lt]
    exact (ite_eq_right noAlias).trans (h i lt)
  have e : i = q.length := by omega
  subst i
  rw [List.getElem_append_right (Nat.le_refl _)]
  simp [store]

private theorem stores_tail {mem : BitVec aw → BitVec w} {rd : Nat} {q : List (BitVec w)}
    {x : BitVec w} (h : Stores mem rd (x :: q)) : Stores mem (rd+1) q := by
  intro i hi
  rw [show rd+1+i = rd+(i+1) by omega]
  exact h (i+1) (by simp [hi])

def arrivals (t : FifoStep src dst aw w) := t.accepted.toList.map Wire.bits
def departures (t : FifoStep src dst aw w) := t.emitted.toList.map Wire.bits

theorem represents_bound {s : GrayFifo src dst aw w} {q : List (BitVec w)}
    (h : Represents s q) : q.length ≤ 2^aw := by
  cases h
  omega

theorem no_overflow {s : GrayFifo src dst aw w} {q : List (BitVec w)}
    (h : Represents s q) (space : s.full = false) : q.length < 2^aw := by
  cases h with
  | @mk wr rd w₁ w₂ r₁ r₂ mem q bounds len _ =>
    have diff : wr ≠ r₂ + 2^aw := by
      intro eq
      simp [full, view, eq, BitVec.ofNat_add, BitVec.add_sub_cancel] at space
    omega

theorem no_underflow {s : GrayFifo src dst aw w} {q : List (BitVec w)}
    (h : Represents s q) (avail : s.empty = false) : 0 < q.length := by
  cases h with
  | @mk wr rd w₁ w₂ r₁ r₂ mem q bounds len _ =>
    have diff : rd ≠ w₂ := by
      intro eq
      simp [empty, view, eq] at avail
    omega

theorem step_ordered (cross : src ≠ dst) {s : GrayFifo src dst aw w} {q : List (BitVec w)}
    (h : Represents s q) (e : FifoEdge src dst w) :
    let t := asyncFifoGray cross s e
    ∃ q', Represents t.next q' ∧ q ++ arrivals t = departures t ++ q' := by
  cases h with
  | @mk wr rd w₁ w₂ r₁ r₂ mem q bounds len data =>
    let v : GrayFifo src dst aw w := view wr rd w₁ w₂ r₁ r₂ mem
    cases e with
    | write input =>
      have idle : Represents (view (src := src) (dst := dst) wr rd w₁ w₂ rd r₁ mem) q :=
        .mk (by omega) len data
      cases hf : v.full with
      | true =>
        simp only [asyncFifoGray, show (view (src := src) (dst := dst) wr rd w₁ w₂ r₁ r₂ mem).full = true from hf, ↓reduceIte]
        exact ⟨q, idle, List.append_nil _⟩
      | false =>
        simp only [asyncFifoGray, show (view (src := src) (dst := dst) wr rd w₁ w₂ r₁ r₂ mem).full = false from hf,
          Bool.false_eq_true, ↓reduceIte]
        cases input with
        | none => exact ⟨q, idle, List.append_nil _⟩
        | some x =>
          have diff : wr ≠ r₂ + 2^aw := by
            intro eq
            simp [v, full, view, eq, BitVec.ofNat_add, BitVec.add_sub_cancel] at hf
          refine ⟨q ++ [x.bits], ?_, rfl⟩
          have data' := store_append data (by omega) x.bits
          rw [← len] at data'
          have ok := Represents.mk (src := src) (dst := dst) (wr := wr+1) (rd := rd)
            (w₁ := w₁) (w₂ := w₂) (r₁ := rd) (r₂ := r₁) (by omega)
            (by simp; omega) data'
          simpa only [view, BitVec.ofNat_add, BitVec.setWidth_ofNat_of_le (Nat.le_succ aw),
            Wire.Sync2.tick] using! ok
    | read ready =>
      simp only [asyncFifoGray]
      split
      next fire =>
        have diff : rd ≠ w₂ := by
          intro eq
          simp [empty, view, eq] at fire
        cases q with
        | nil => simp at len; omega
        | cons x xs =>
          simp only [List.length_cons] at len
          refine ⟨xs, ?_, ?_⟩
          · have ok := Represents.mk (src := src) (dst := dst) (wr := wr) (rd := rd+1)
              (w₁ := wr) (w₂ := w₁) (r₁ := r₁) (r₂ := r₂) (by omega) (by omega) (stores_tail data)
            simpa only [view, BitVec.ofNat_add, Wire.Sync2.tick] using! ok
          · have head : mem (BitVec.ofNat aw rd) = x := data 0 (by simp)
            simp [arrivals, departures, view, BitVec.setWidth_ofNat_of_le (Nat.le_succ aw), head]
      next =>
        exact ⟨q, Represents.mk (wr := wr) (rd := rd) (w₁ := wr) (w₂ := w₁)
          (r₁ := r₁) (r₂ := r₂) (by omega) len data, List.append_nil _⟩

/-- Accumulate the observable handshake streams over an arbitrary clock schedule. -/
def run (cross : src ≠ dst) (s : GrayFifo src dst aw w) :
    List (FifoEdge src dst w) → GrayFifo src dst aw w × List (BitVec w) × List (BitVec w)
  | [] => (s, [], [])
  | e :: es =>
    let t := asyncFifoGray cross s e
    let (last, ins, outs) := run cross t.next es
    (last, arrivals t ++ ins, departures t ++ outs)

private theorem run_represents (cross : src ≠ dst) (es : List (FifoEdge src dst w))
    {s : GrayFifo src dst aw w} {q : List (BitVec w)} (h : Represents s q) :
    let t := run cross s es
    ∃ q', Represents t.1 q' ∧ q ++ t.2.1 = t.2.2 ++ q' := by
  induction es generalizing s q with
  | nil => exact ⟨q, h, List.append_nil _⟩
  | cons e es ih =>
    obtain ⟨mid, hm, one⟩ := step_ordered cross h e
    obtain ⟨last, hl, rest⟩ := ih hm
    refine ⟨last, hl, ?_⟩
    simp only [run]
    rw [← List.append_assoc, one, List.append_assoc, rest, List.append_assoc]

/-- From reset, the entire output sequence is a prefix of the accepted
input sequence and the remaining suffix fits the physical ring. -/
theorem fifo_ordered (cross : src ≠ dst) (es : List (FifoEdge src dst w)) (aw : Nat) :
    let t := run cross (reset (aw := aw)) es
    ∃ pending, t.2.1 = t.2.2 ++ pending ∧ pending.length ≤ 2^aw ∧ Represents t.1 pending := by
  obtain ⟨q, h, eq⟩ := run_represents cross es (reset_represents (aw := aw))
  exact ⟨q, eq, represents_bound h, h⟩

/-- Two idle receiving edges make the empty flag exact. -/
theorem empty_after_sync (cross : src ≠ dst) {s : GrayFifo src dst aw w} {q : List (BitVec w)}
    (h : Represents s q) :
    let a := (asyncFifoGray cross s (.read false)).next
    let b := (asyncFifoGray cross a (.read false)).next
    b.empty = true ↔ q = [] := by
  have cap := represents_bound h
  cases h with
  | @mk wr rd w₁ w₂ r₁ r₂ mem q bounds len data =>
    simp only [asyncFifoGray, Bool.false_and, Bool.false_eq_true, ↓reduceIte, empty, view,
      Wire.Sync2.tick, beq_iff_eq, len]
    constructor
    · intro eq
      have pos : 0 < 2^aw := Nat.two_pow_pos _
      have l := ptr_offset_eq (aw := aw+1) (base := rd) (n := 0) (m := q.length)
        (Nat.two_pow_pos _) (by rw [Nat.pow_succ]; omega) (gray_injective eq)
      exact List.length_eq_zero_iff.mp l.symm
    · rintro rfl; rfl

/-- Two idle receiving edges make the full flag exact. -/
theorem full_after_sync (cross : src ≠ dst) {s : GrayFifo src dst aw w} {q : List (BitVec w)}
    (h : Represents s q) :
    let a := (asyncFifoGray cross s (.write none)).next
    let b := (asyncFifoGray cross a (.write none)).next
    b.full = true ↔ q.length = 2^aw := by
  have cap := represents_bound h
  cases h with
  | @mk wr rd w₁ w₂ r₁ r₂ mem q bounds len data =>
    simp only [asyncFifoGray, ite_self, full, view, Wire.Sync2.tick, beq_iff_eq, len]
    constructor
    · intro eq
      have pos : 0 < 2^aw := Nat.two_pow_pos _
      have e := congrArg (fun z => z + BitVec.ofNat (aw+1) (2^aw)) (gray_injective eq)
      simp only [BitVec.sub_add_cancel, BitVec.ofNat_add_ofNat] at e
      exact ptr_offset_eq (by rw [Nat.pow_succ]; omega) (by rw [Nat.pow_succ]; omega) e
    · intro eq
      rw [eq, BitVec.ofNat_add, BitVec.add_sub_cancel]

/-- Full ring, rejected overwrite, delayed read and delayed reuse across
pointer wrap. Empty reads are refused both before and after the drain. -/
theorem wrap_refusal :
    let t := run (src := 0) (dst := 1) (by decide) (reset (aw := 1) (w := 8))
      [.read true, .write (some ⟨1⟩), .write (some ⟨2⟩), .write (some ⟨91⟩),
       .read true, .read true, .read true, .read true, .read true,
       .write (some ⟨92⟩), .write (some ⟨93⟩), .write (some ⟨3⟩), .write (some ⟨4⟩),
       .read true, .read true, .read true, .read true, .read true]
    t.2.1 = [1,2,3,4] ∧ t.2.2 = [1,2,3,4] ∧ t.1.wp.bits = 0 ∧ t.1.rp.bits = 0 := by
  decide +kernel

/-- A two-word packet straddles the wrap boundary. The write side still
sees the old read pointer, and only its first word has become visible. -/
def wrapMem (i : BitVec 2) : BitVec 8 :=
  if i = 3 then 17 else if i = 0 then 29 else 0

theorem wrapped_packet :
    Stores wrapMem 3 [17, 29] ∧
    Represents (view (src := 0) (dst := 1) 5 3 5 4 3 2 wrapMem) [17, 29] := by
  have data : Stores wrapMem 3 [17, 29] := by
    intro i h
    change i < 2 at h
    match i with
    | 0 | 1 => rfl
    | _+2 => omega
  exact ⟨data, .mk (by decide) rfl data⟩

/-- Show-ahead port, sampled only on the input handshake of the consumer. -/
def offer (s : GrayFifo src dst aw w) : Option (BitVec w) :=
  if s.empty then none else some (s.mem (s.rp.bits.setWidth aw))

theorem read_handshake (cross : src ≠ dst) (s : GrayFifo src dst aw w) (ready : Bool) :
    let t := asyncFifoGray cross s (.read ready)
    arrivals t = [] ∧ departures t = (if ready then s.offer else none).toList := by
  cases ready <;> cases h : s.empty <;>
    simp [arrivals, departures, asyncFifoGray, offer, h]

end GrayFifo
end Aurora.Hardware
