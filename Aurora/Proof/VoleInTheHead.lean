module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Proof.FoldCore.BackendAndBinaryTowers
public import Aurora.Protocol.Custody.PuncturableTickets
public import Aurora.Proof.ProvableCircuit.Compiler
public import Aurora.Exec.CircuitAlphabet
public import Aurora.Exec.CircuitField
public import Aurora.Exec.CircuitFS
public import Aurora.Exec.Horner
public import Aurora.Exec.LazyDotWide

/-!
# VOLE in the head over all-but-one ticket trees

One tree with `2^d` leaves gives a VOLE correlation whose key is the tag of
the leaf that stays closed. Every leaf seed expands to one share of each
wire and of one mask. The prover holds the sums `u` and `v = Σ tag·share`.
A verifier who knows every leaf except `i` computes `Σ (tag i + tag j)·share j`,
in which the closed leaf has coefficient zero, and obtains `v + tag i · u`.

The gate rows `left · right = out` are checked on these keys as in
QuickSilver. With keys `q = v + Δ·w` the batched value is
`A₀ + Δ·A₁ + Δ²·E`, where `E` is the batched defect of the rows on the
committed wires. The prover sends `A₀` and `A₁` under the mask before `Δ`
is known. A false assignment therefore leaves a quadratic in `Δ` with
leading coefficient `E`, which vanishes at no more than two of the `2^d` tags.
One tree cannot do better than that, so a proof consists of several trees
whose closed leaves are drawn together from one transcript.

The commitment follows the tree vector commitment of Baum et al. (2023/996,
section 3.1): a digest of all leaf commitments, opened by the co-path and
the commitment of the closed leaf. The field has characteristic two.
-/

set_option autoImplicit false

@[expose] public section
namespace Aurora.Proof.VoleInTheHead

open Aurora.Prelude (CommRingModel Digest384)
open Aurora.Proof.ProvableCircuit
open Aurora.Proof.JaggedRound (Cancel)
open Aurora.Protocol.CustodyAndSettlement
open Aurora.Exec.FieldsSoA (horner horner_agreement_cancel GF192Word gf192RingModel)

/-! ## Leaves of a depth-`d` tree -/

/-- Every path of length `d`, the `false` subtree first. -/
def leafIndices : Nat → List (List Bool)
  | 0 => [[]]
  | d + 1 => (leafIndices d).map (false :: ·) ++ (leafIndices d).map (true :: ·)

theorem mem_leafIndices (d : Nat) (i : List Bool) : i ∈ leafIndices d ↔ i.length = d := by
  induction d generalizing i with
  | zero => simp [leafIndices]
  | succ d ih =>
    cases i with
    | nil => simp [leafIndices]
    | cons b bs => cases b <;> simp [leafIndices, ih]

theorem leafIndices_nodup (d : Nat) : (leafIndices d).Nodup := by
  induction d with
  | zero => simp [leafIndices]
  | succ d ih =>
    rw [leafIndices]
    refine List.nodup_append.mpr ⟨?_, ?_, ?_⟩
    · exact List.pairwise_map.mpr (ih.imp fun ne e => ne (List.cons.inj e).2)
    · exact List.pairwise_map.mpr (ih.imp fun ne e => ne (List.cons.inj e).2)
    · intro a ha b hb e
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp ha
      obtain ⟨y, _, rfl⟩ := List.mem_map.mp hb
      cases e

/-- The `d` low bits of a number, most significant first. -/
def toIndex : Nat → Nat → List Bool
  | 0, _ => []
  | d + 1, x => x.testBit d :: toIndex d x

theorem toIndex_length (d x : Nat) : (toIndex d x).length = d := by
  induction d with
  | zero => rfl
  | succ d ih => rw [toIndex, List.length_cons, ih]

theorem punctureAt_bits {n : Nat} (H : TicketHash n) (t : GgmTicketTree n) (i : List Bool) :
    (punctureAt H t i).map Prod.fst = i := by
  induction i generalizing t with
  | nil => rfl
  | cons b bs ih => simp only [punctureAt, List.map_cons, ih]

/-- Any co-path opens every leaf other than the one its own bits name. -/
theorem evalAtCoPath_isSome {n : Nat} (H : TicketHash n) (cp : TicketCoPath n) (j : List Bool)
    (len : j.length = cp.length) (ne : j ≠ cp.map Prod.fst) :
    (evalAtCoPath H cp j).isSome = true := by
  induction cp generalizing j with
  | nil =>
    cases j with
    | nil => exact (ne rfl).elim
    | cons => cases len
  | cons p rest ih =>
    obtain ⟨b, sibling⟩ := p
    cases j with
    | nil => cases len
    | cons c cs =>
      have tail : cs.length = rest.length := Nat.succ.inj len
      by_cases h : b = c
      · subst h
        have rest_ne : cs ≠ rest.map Prod.fst := fun e => ne (by rw [List.map_cons, e])
        simpa [evalAtCoPath] using ih cs tail rest_ne
      · simp [evalAtCoPath, h, tail]

/-- A co-path does not open the leaf its own bits name. -/
theorem evalAtCoPath_closed {n : Nat} (H : TicketHash n) (cp : TicketCoPath n) :
    evalAtCoPath H cp (cp.map Prod.fst) = none := by
  induction cp with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨b, sibling⟩ := p
    simp [evalAtCoPath, ih]

section Generic

variable {R : Type} (C : CommRingModel R)

private local instance : Std.Associative C.add := ⟨C.add_assoc⟩
private local instance : Std.Commutative C.add := ⟨C.add_comm⟩
private local instance : Std.Associative C.mul := ⟨C.mul_assoc⟩
private local instance : Std.Commutative C.mul := ⟨C.mul_comm⟩

/-! ## Sums and polynomials -/

def sumOver {α : Type} (xs : List α) (f : α → R) : R :=
  xs.foldr (fun x acc => C.add (f x) acc) C.zero

private theorem sumOver_congr {α : Type} (xs : List α) (f g : α → R)
    (h : ∀ x ∈ xs, f x = g x) : sumOver C xs f = sumOver C xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change C.add (f x) (sumOver C xs f) = C.add (g x) (sumOver C xs g)
    rw [h x (.head _), ih fun y hy => h y (.tail _ hy)]

private theorem sumOver_add {α : Type} (xs : List α) (f g : α → R) :
    sumOver C xs (fun x => C.add (f x) (g x)) = C.add (sumOver C xs f) (sumOver C xs g) := by
  induction xs with
  | nil => exact (C.add_zero C.zero).symm
  | cons x xs ih =>
    change C.add (C.add (f x) (g x)) (sumOver C xs fun x => C.add (f x) (g x)) =
      C.add (C.add (f x) (sumOver C xs f)) (C.add (g x) (sumOver C xs g))
    rw [ih]
    ac_rfl

private theorem sumOver_mul {α : Type} (xs : List α) (a : R) (f : α → R) :
    sumOver C xs (fun x => C.mul a (f x)) = C.mul a (sumOver C xs f) := by
  induction xs with
  | nil => exact (C.mul_zero a).symm
  | cons x xs ih =>
    change C.add (C.mul a (f x)) (sumOver C xs fun x => C.mul a (f x)) =
      C.mul a (C.add (f x) (sumOver C xs f))
    rw [ih, C.left_distrib]

private theorem add_cancel_right (char2 : ∀ x : R, C.add x x = C.zero) (x y : R) :
    C.add (C.add x y) y = x := by
  rw [C.add_assoc, char2, C.add_zero]

private theorem eq_of_add_zero (char2 : ∀ x : R, C.add x x = C.zero) (x y : R)
    (h : C.add x y = C.zero) : x = y :=
  calc x = C.add (C.add x y) y := (add_cancel_right C char2 x y).symm
    _ = C.add C.zero y := by rw [h]
    _ = y := C.zero_add y

private theorem horner_zeros (x : R) (xs : List R) (h : ∀ a ∈ xs, a = C.zero) :
    horner C x xs = C.zero := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    rw [horner, h a (.head _), ih fun b hb => h b (.tail _ hb), C.mul_zero, C.add_zero]

private theorem sub_ne (x r : R) (ne : x ≠ r) : C.ringSub x r ≠ C.zero := by
  intro h
  apply ne
  have e : C.add (C.add x (C.neg r)) r = C.add C.zero r := congrArg (fun z => C.add z r) h
  rwa [C.add_assoc, C.add_left_neg, C.add_zero, C.zero_add] at e

/-- A coefficient list no longer than a list of distinct roots is zero. -/
private theorem coeffs_zero_of_roots (dom : Cancel C) (p xs : List R) (nd : xs.Nodup)
    (many : p.length ≤ xs.length) (roots : ∀ x ∈ xs, horner C x p = C.zero) :
    ∀ a ∈ p, a = C.zero := by
  have len : (xs.take p.length).length = p.length := List.length_take_of_le many
  have flat : p = List.replicate p.length C.zero := by
    refine horner_agreement_cancel C (xs.take p.length) p _ len.symm
      (by rw [List.length_replicate, len]) ?_ ?_
    · refine (List.Pairwise.take nd).imp ?_
      intro r x ne a b hab
      rw [C.mul_comm _ a, C.mul_comm _ b] at hab
      exact dom a b _ (sub_ne C x r (Ne.symm ne)) hab
    · intro x hx
      rw [roots x (List.mem_of_mem_take hx)]
      exact (horner_zeros C x _ fun a ha => List.eq_of_mem_replicate ha).symm
  intro a ha
  rw [flat] at ha
  exact List.eq_of_mem_replicate ha

/-- Three coefficient sequences batch separately. -/
private theorem horner_combine {α : Type} (χ Δ : R) (f0 f1 f2 : α → R) (xs : List α) :
    horner C χ (xs.map fun g =>
      C.add (f0 g) (C.add (C.mul Δ (f1 g)) (C.mul (C.mul Δ Δ) (f2 g)))) =
    C.add (horner C χ (xs.map f0))
      (C.add (C.mul Δ (horner C χ (xs.map f1))) (C.mul (C.mul Δ Δ) (horner C χ (xs.map f2)))) := by
  induction xs with
  | nil => simp only [List.map_nil, horner, C.mul_zero, C.add_zero]
  | cons x xs ih =>
    simp only [List.map_cons, horner, ih, C.left_distrib]
    ac_rfl

/-! ## The correlation of one tree -/

/-- Share `k` of the party at leaf `j`. -/
abbrev Shares (R : Type) := List Bool → Nat → R

def voleU (d : Nat) (s : Shares R) (k : Nat) : R :=
  sumOver C (leafIndices d) fun j => s j k

def voleV (tag : List Bool → R) (d : Nat) (s : Shares R) (k : Nat) : R :=
  sumOver C (leafIndices d) fun j => C.mul (tag j) (s j k)

/-- The key side. At `Δ = tag i` the share of leaf `i` has coefficient zero. -/
def voleQ (tag : List Bool → R) (d : Nat) (s : Shares R) (Δ : R) (k : Nat) : R :=
  sumOver C (leafIndices d) fun j => C.mul (C.add Δ (tag j)) (s j k)

theorem voleQ_eq (tag : List Bool → R) (d : Nat) (s : Shares R) (Δ : R) (k : Nat) :
    voleQ C tag d s Δ k = C.add (voleV C tag d s k) (C.mul Δ (voleU C d s k)) := by
  unfold voleQ voleV voleU
  rw [← sumOver_mul, ← sumOver_add]
  apply sumOver_congr
  intro j _
  rw [C.right_distrib]
  exact C.add_comm _ _

/-- The key at `tag i` does not read the share of leaf `i`. -/
theorem voleQ_hidden (char2 : ∀ x : R, C.add x x = C.zero) (tag : List Bool → R) (d : Nat)
    (s s' : Shares R) (i : List Bool) (agree : ∀ j, j.length = d → j ≠ i → s' j = s j) :
    voleQ C tag d s' (tag i) = voleQ C tag d s (tag i) := by
  funext k
  unfold voleQ
  apply sumOver_congr
  intro j hj
  by_cases e : j = i
  · rw [e, char2, C.zero_mul, C.zero_mul]
  · rw [agree j ((mem_leafIndices d j).mp hj) e]

/-! ## Affine forms on keys -/

def coeffSum (x : Array R) (ts : List (Nat × R)) : R :=
  (ts.map (evalCoeff C x)).foldr C.add C.zero

def wirePart (a : SparseAffine R) (x : Array R) : R := coeffSum C x a.wires

def constPart (a : SparseAffine R) (pub : Array R) : R :=
  C.add (coeffSum C pub a.inputs) a.offset

theorem eval_split (a : SparseAffine R) (pub w : Array R) :
    a.eval C pub w = C.add (constPart C a pub) (wirePart C a w) := by
  rw [SparseAffine.eval_sum]
  unfold constPart wirePart coeffSum
  ac_rfl

private theorem coeffSum_combine (Δ : R) (q v w : Array R)
    (h : ∀ i : Nat, q[i]?.getD C.zero = C.add (v[i]?.getD C.zero) (C.mul Δ (w[i]?.getD C.zero)))
    (ts : List (Nat × R)) :
    coeffSum C q ts = C.add (coeffSum C v ts) (C.mul Δ (coeffSum C w ts)) := by
  induction ts with
  | nil =>
    change C.zero = C.add C.zero (C.mul Δ C.zero)
    rw [C.mul_zero, C.add_zero]
  | cons t ts ih =>
    change C.add (evalCoeff C q t) (coeffSum C q ts) =
      C.add (C.add (evalCoeff C v t) (coeffSum C v ts))
        (C.mul Δ (C.add (evalCoeff C w t) (coeffSum C w ts)))
    rw [ih]
    unfold evalCoeff
    rw [h t.1]
    simp only [C.left_distrib]
    ac_rfl

/-- An affine form on keys. Constants are scaled by `Δ`. -/
def liftAffine (a : SparseAffine R) (pub : Array R) (Δ : R) (q : Array R) : R :=
  C.add (C.mul Δ (constPart C a pub)) (wirePart C a q)

private theorem liftAffine_split (a : SparseAffine R) (pub : Array R) (Δ : R) (q v w : Array R)
    (h : ∀ i : Nat, q[i]?.getD C.zero = C.add (v[i]?.getD C.zero) (C.mul Δ (w[i]?.getD C.zero))) :
    liftAffine C a pub Δ q = C.add (wirePart C a v) (C.mul Δ (a.eval C pub w)) := by
  have e := coeffSum_combine C Δ q v w h a.wires
  rw [liftAffine, eval_split, C.left_distrib]
  unfold wirePart
  rw [e]
  ac_rfl

def tabulate (m : Nat) (f : Nat → R) : Array R := Array.ofFn fun k : Fin m => f k.val

theorem tabulate_size (m : Nat) (f : Nat → R) : (tabulate m f).size = m := Array.size_ofFn

theorem tabulate_get (m : Nat) (f : Nat → R) (z : R) (i : Nat) :
    (tabulate m f)[i]?.getD z = if i < m then f i else z := by
  by_cases h : i < m <;> simp [tabulate, h]

private theorem tabulate_getElem? (m : Nat) (f : Nat → R) (i : Nat) :
    (tabulate m f)[i]? = if i < m then some (f i) else none := by
  by_cases h : i < m <;> simp [tabulate, h]

/-- The first `m` coordinates of every leaf's share, computed once. A lookup
checks the stored leaf and falls back to the function, so the table never
changes a value. -/
def memoShares (d m : Nat) (s : Shares R) : Shares R :=
  let rows := ((leafIndices d).map fun j => (j, tabulate m (s j))).toArray
  fun j k =>
    match rows[ticketIndex j]? with
    | some (j', row) =>
      if j' = j then
        match row[k]? with
        | some v => v
        | none => s j k
      else s j k
    | none => s j k

theorem memoShares_eq (d m : Nat) (s : Shares R) : memoShares d m s = s := by
  funext j k
  unfold memoShares
  split
  · rename_i j' row hit
    split
    · rename_i same
      split
      · rename_i v hv
        rw [List.getElem?_toArray, List.getElem?_map] at hit
        cases at_j : (leafIndices d)[ticketIndex j]? with
        | none => rw [at_j] at hit; cases hit
        | some j'' =>
          rw [at_j] at hit
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hit)
          rw [tabulate_getElem?] at hv
          split at hv
          · exact (Option.some.inj hv).symm.trans (congrArg (fun x => s x k) same)
          · cases hv
      · rfl
    · rfl
  · rfl

-- The specification's function-valued table must never be eta-expanded
-- into per-coordinate table construction. Direct clients use the original
-- function. The transcript implementation below materializes its own array.
def unmemoized (_d _m : Nat) (s : Shares R) : Shares R := s

@[csimp] theorem memoShares_csimp : @memoShares = @unmemoized := by
  funext R d m s
  exact memoShares_eq d m s

/-! ## Rows -/

variable (pub : Array R)

def gateKey (g : GateRow R) (Δ : R) (q : Array R) : R :=
  C.add (C.mul (liftAffine C g.left pub Δ q) (liftAffine C g.right pub Δ q))
    (C.mul Δ (liftAffine C g.out pub Δ q))

def gateA0 (g : GateRow R) (v : Array R) : R :=
  C.mul (wirePart C g.left v) (wirePart C g.right v)

def gateA1 (g : GateRow R) (v w : Array R) : R :=
  C.add (C.add (C.mul (wirePart C g.left v) (g.right.eval C pub w))
    (C.mul (wirePart C g.right v) (g.left.eval C pub w))) (wirePart C g.out v)

def gateDefect (g : GateRow R) (w : Array R) : R :=
  C.add (C.mul (g.left.eval C pub w) (g.right.eval C pub w)) (g.out.eval C pub w)

private theorem gateKey_split (g : GateRow R) (Δ : R) (q v w : Array R)
    (h : ∀ i : Nat, q[i]?.getD C.zero = C.add (v[i]?.getD C.zero) (C.mul Δ (w[i]?.getD C.zero))) :
    gateKey C pub g Δ q = C.add (gateA0 C g v)
      (C.add (C.mul Δ (gateA1 C pub g v w)) (C.mul (C.mul Δ Δ) (gateDefect C pub g w))) := by
  unfold gateKey gateA0 gateA1 gateDefect
  rw [liftAffine_split C g.left pub Δ q v w h, liftAffine_split C g.right pub Δ q v w h,
    liftAffine_split C g.out pub Δ q v w h]
  simp only [C.left_distrib, C.right_distrib]
  ac_rfl

variable (c : ProvableCircuit R)

def batchKey (χ Δ : R) (q : Array R) : R :=
  horner C χ (c.rows.map fun g => gateKey C pub g Δ q)

def batchA0 (χ : R) (v : Array R) : R := horner C χ (c.rows.map fun g => gateA0 C g v)

def batchA1 (χ : R) (v w : Array R) : R :=
  horner C χ (c.rows.map fun g => gateA1 C pub g v w)

/-- The rows' defects as a polynomial in the batching challenge. -/
def batchDefect (χ : R) (w : Array R) : R :=
  horner C χ (c.rows.map fun g => gateDefect C pub g w)

private theorem batchKey_split (χ Δ : R) (q v w : Array R)
    (h : ∀ i : Nat, q[i]?.getD C.zero = C.add (v[i]?.getD C.zero) (C.mul Δ (w[i]?.getD C.zero))) :
    batchKey C pub c χ Δ q = C.add (batchA0 C c χ v)
      (C.add (C.mul Δ (batchA1 C pub c χ v w)) (C.mul (C.mul Δ Δ) (batchDefect C pub c χ w))) := by
  unfold batchKey batchA0 batchA1 batchDefect
  rw [← horner_combine]
  exact congrArg (horner C χ) (List.map_congr_left fun g _ => gateKey_split C pub g Δ q v w h)

theorem evalClear_iff_defects [DecidableEq R] (char2 : ∀ x : R, C.add x x = C.zero)
    (w : Array R) :
    c.evalClear C pub w = true ↔ ∀ g ∈ c.rows, gateDefect C pub g w = C.zero := by
  rw [ProvableCircuit.evalClear_iff_rows]
  constructor
  · intro h g hg
    rw [gateDefect, h g hg, char2]
  · intro h g hg
    exact eq_of_add_zero C char2 _ _ (h g hg)

/-! ## One tree, in terms of its shares -/

variable (tag : List Bool → R) (d : Nat)

/-- Published wire corrections for an assignment. -/
def corrections (s : Shares R) (wit : Array R) : Array R :=
  tabulate wit.size fun k : Nat => C.add (wit[k]?.getD C.zero) (voleU C d s k)

/-- The assignment fixed by the shares and the corrections. -/
def opened (s : Shares R) (delta : Array R) : Array R :=
  tabulate delta.size fun k : Nat => C.add (voleU C d s k) (delta[k]?.getD C.zero)

def macs (s : Shares R) (m : Nat) : Array R := tabulate m (voleV C tag d s)

def keys (s : Shares R) (Δ : R) (delta : Array R) : Array R :=
  tabulate delta.size fun k : Nat => C.add (voleQ C tag d s Δ k) (C.mul Δ (delta[k]?.getD C.zero))

theorem corrections_size (s : Shares R) (wit : Array R) :
    (corrections C d s wit).size = wit.size := tabulate_size _ _

theorem opened_corrections (char2 : ∀ x : R, C.add x x = C.zero) (s : Shares R)
    (wit : Array R) : opened C d s (corrections C d s wit) = wit := by
  apply Array.ext
  · rw [opened, tabulate_size, corrections_size]
  · intro i h₁ h₂
    have at_i : i < (corrections C d s wit).size := by rw [corrections_size]; exact h₂
    have read : (opened C d s (corrections C d s wit))[i] =
        (opened C d s (corrections C d s wit))[i]?.getD C.zero := by
      rw [Array.getElem?_eq_getElem h₁, Option.getD_some]
    have src : wit[i]?.getD C.zero = wit[i] := by
      rw [Array.getElem?_eq_getElem h₂, Option.getD_some]
    rw [read, opened, tabulate_get, ite_eq_left at_i, corrections, tabulate_get, ite_eq_left h₂,
      src, C.add_comm (wit[i]) _, ← C.add_assoc, char2, C.zero_add]

private theorem keys_get (s : Shares R) (Δ : R) (delta : Array R) (i : Nat) :
    (keys C tag d s Δ delta)[i]?.getD C.zero =
      C.add ((macs C tag d s delta.size)[i]?.getD C.zero)
        (C.mul Δ ((opened C d s delta)[i]?.getD C.zero)) := by
  rw [keys, macs, opened, tabulate_get, tabulate_get, tabulate_get]
  by_cases h : i < delta.size
  · rw [ite_eq_left h, ite_eq_left h, ite_eq_left h, voleQ_eq, C.left_distrib]
    ac_rfl
  · rw [ite_eq_right h, ite_eq_right h, ite_eq_right h, C.mul_zero, C.add_zero]

structure Response (R : Type) where
  a : R
  b : R
  deriving DecidableEq, Repr

/-- The two batched coefficients, each under one coordinate of the mask share. -/
def respond (s : Shares R) (wit : Array R) (χ : R) : Response R :=
  ⟨C.add (batchA0 C c χ (macs C tag d s wit.size)) (voleV C tag d s wit.size),
   C.add (batchA1 C pub c χ (macs C tag d s wit.size) wit) (voleU C d s wit.size)⟩

/-- The test on keys. The mask sits at the first unused coordinate. -/
def checks [DecidableEq R] (s : Shares R) (delta : Array R) (χ Δ : R) (r : Response R) : Bool :=
  decide (C.add (batchKey C pub c χ Δ (keys C tag d s Δ delta)) (voleQ C tag d s Δ delta.size) =
    C.add r.a (C.mul Δ r.b))

/-- What is left of the test, by degree in the key. -/
def residual (s : Shares R) (delta : Array R) (χ : R) (r : Response R) : List R :=
  [C.add (C.add (batchA0 C c χ (macs C tag d s delta.size)) (voleV C tag d s delta.size)) r.a,
   C.add (C.add (batchA1 C pub c χ (macs C tag d s delta.size) (opened C d s delta))
     (voleU C d s delta.size)) r.b,
   batchDefect C pub c χ (opened C d s delta)]

/-- The test holds exactly at the roots of the residual. -/
theorem checks_iff_root [DecidableEq R] (char2 : ∀ x : R, C.add x x = C.zero) (s : Shares R)
    (delta : Array R) (χ Δ : R) (r : Response R) :
    checks C pub c tag d s delta χ Δ r = true ↔
      horner C Δ (residual C pub c tag d s delta χ r) = C.zero := by
  have expand : horner C Δ (residual C pub c tag d s delta χ r) =
      C.add (C.add (batchKey C pub c χ Δ (keys C tag d s Δ delta))
        (voleQ C tag d s Δ delta.size)) (C.add r.a (C.mul Δ r.b)) := by
    rw [batchKey_split C pub c χ Δ _ (macs C tag d s delta.size) (opened C d s delta)
      (keys_get C tag d s Δ delta), voleQ_eq]
    simp only [residual, horner, C.mul_zero, C.add_zero, C.left_distrib]
    ac_rfl
  rw [checks, decide_eq_true_eq, expand]
  constructor
  · intro h
    rw [h, char2]
  · exact eq_of_add_zero C char2 _ _

/-- Shares that differ only at leaf `i` pass the same test at `tag i`. -/
theorem checks_transfer [DecidableEq R] (char2 : ∀ x : R, C.add x x = C.zero)
    (s s' : Shares R) (i : List Bool) (agree : ∀ j, j.length = d → j ≠ i → s' j = s j)
    (delta : Array R) (χ : R) (r : Response R) :
    checks C pub c tag d s' delta χ (tag i) r = checks C pub c tag d s delta χ (tag i) r := by
  unfold checks keys
  rw [voleQ_hidden C char2 tag d s s' i agree]

/-- An honest response to a satisfying assignment leaves no residual. -/
theorem respond_residual [DecidableEq R] (char2 : ∀ x : R, C.add x x = C.zero) (s : Shares R)
    (wit : Array R) (χ : R) (sat : c.evalClear C pub wit = true) :
    residual C pub c tag d s (corrections C d s wit) χ (respond C pub c tag d s wit χ) =
      [C.zero, C.zero, C.zero] := by
  have zero : batchDefect C pub c χ wit = C.zero := by
    apply horner_zeros
    intro a ha
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp ha
    exact (evalClear_iff_defects C pub c char2 wit).mp sat g hg
  simp only [residual, respond, corrections_size, opened_corrections C d char2, char2, zero]

end Generic

/-! ## One tree, in terms of its seeds -/

/-- Public parameters. `expand` gives coordinate `k` of the share of a leaf
seed, `leafCom` commits to a seed at its position, and `tag` assigns each
leaf its field element. -/
structure Params (n : Nat) (R D : Type) where
  depth : Nat
  reps : Nat
  treeHash : TicketHash n
  expand : Fin n → Nat → R
  leafCom : List Bool → Fin n → D
  hashAll : List D → D
  tag : List Bool → R

/-- Sent before any challenge. The corrections fix the assignment. -/
structure Commitment (R D : Type) where
  root : D
  delta : Array R

/-- All leaves except one, and the commitment of that one. -/
structure Opening (n : Nat) (D : Type) where
  coPath : TicketCoPath n
  hidden : D

structure TreeProof (n : Nat) (R D : Type) where
  commit : Commitment R D
  response : Response R
  opening : Opening n D

section Tree

variable {R : Type} (C : CommRingModel R) {n : Nat} {D : Type} (P : Params n R D)

def sharesOf (leaf : List Bool → Fin n) : Shares R := fun j k => P.expand (leaf j) k

/-- Shares of the leaves a co-path opens. The closed leaf contributes zero. -/
def openedShares (cp : TicketCoPath n) : Shares R := fun j k =>
  match evalAtCoPath P.treeHash cp j with
  | some sd => P.expand sd k
  | none => C.zero

def claimedComs (o : Opening n D) : List D :=
  (leafIndices P.depth).map fun j =>
    match evalAtCoPath P.treeHash o.coPath j with
    | some sd => P.leafCom j sd
    | none => o.hidden

def committedComs (leaf : List Bool → Fin n) : List D :=
  (leafIndices P.depth).map fun j => P.leafCom j (leaf j)

/-- The receiver's decision for one tree, given the batching challenge and
the leaf to keep closed. The co-path must be the one for that leaf. -/
def acceptsTree [DecidableEq R] [DecidableEq D] (c : ProvableCircuit R) (pub : Array R)
    (χ : R) (iStar : List Bool) (π : TreeProof n R D) : Bool :=
  decide (iStar.length = P.depth) && decide (π.opening.coPath.map Prod.fst = iStar) &&
  decide (P.hashAll (claimedComs P π.opening) = π.commit.root) &&
  checks C pub c P.tag P.depth
    (memoShares P.depth (π.commit.delta.size + 1) (openedShares C P π.opening.coPath))
    π.commit.delta χ (P.tag iStar) π.response

/-- Everything one tree publishes, from its leaf seeds and a co-path. -/
def publishTree (c : ProvableCircuit R) (pub wit : Array R) (χ : R) (iStar : List Bool)
    (leaf : List Bool → Fin n) (cp : TicketCoPath n) : TreeProof n R D :=
  ⟨⟨P.hashAll (committedComs P leaf),
     corrections C P.depth (memoShares P.depth (wit.size + 1) (sharesOf P leaf)) wit⟩,
   respond C pub c P.tag P.depth (memoShares P.depth (wit.size + 1) (sharesOf P leaf)) wit χ,
   ⟨cp, P.leafCom iStar (leaf iStar)⟩⟩

theorem publishTree_eq (c : ProvableCircuit R) (pub wit : Array R) (χ : R) (iStar : List Bool)
    (leaf : List Bool → Fin n) (cp : TicketCoPath n) :
    publishTree C P c pub wit χ iStar leaf cp =
      ⟨⟨P.hashAll (committedComs P leaf), corrections C P.depth (sharesOf P leaf) wit⟩,
       respond C pub c P.tag P.depth (sharesOf P leaf) wit χ,
       ⟨cp, P.leafCom iStar (leaf iStar)⟩⟩ := by
  rw [publishTree, memoShares_eq]

def proveTree (c : ProvableCircuit R) (pub wit : Array R) (root : Fin n) (χ : R)
    (iStar : List Bool) : TreeProof n R D :=
  publishTree C P c pub wit χ iStar (evalTicket P.treeHash root)
    (punctureAt P.treeHash ⟨root⟩ iStar)

def commitTree (wit : Array R) (root : Fin n) : Commitment R D :=
  ⟨P.hashAll (committedComs P (evalTicket P.treeHash root)),
   corrections C P.depth
     (memoShares P.depth (wit.size + 1) (sharesOf P (evalTicket P.treeHash root))) wit⟩

def respondTree (c : ProvableCircuit R) (pub wit : Array R) (root : Fin n) (χ : R) : Response R :=
  respond C pub c P.tag P.depth
    (memoShares P.depth (wit.size + 1) (sharesOf P (evalTicket P.treeHash root))) wit χ

private theorem claimed_honest (root : Fin n) (i : List Bool) (len : i.length = P.depth) :
    claimedComs P ⟨punctureAt P.treeHash ⟨root⟩ i, P.leafCom i (evalTicket P.treeHash root i)⟩ =
      committedComs P (evalTicket P.treeHash root) := by
  unfold claimedComs committedComs
  apply List.map_congr_left
  intro j hj
  have lj := (mem_leafIndices _ _).mp hj
  dsimp only
  rw [evalAtCoPath_exact]
  by_cases e : i = j
  · subst e
    simp
  · simp [e, len, lj]

private theorem opened_honest (root : Fin n) (i : List Bool) (len : i.length = P.depth) :
    ∀ j, j.length = P.depth → j ≠ i →
      openedShares C P (punctureAt P.treeHash ⟨root⟩ i) j =
        sharesOf P (evalTicket P.treeHash root) j := by
  intro j lj ne
  funext k
  have hit : evalAtCoPath P.treeHash (punctureAt P.treeHash ⟨root⟩ i) j =
      some (evalTicket P.treeHash root j) :=
    (evalAtCoPath_exact _ ⟨root⟩ i j).trans
      (ite_eq_left ⟨len.trans lj.symm, fun e => ne e.symm⟩)
  simp only [openedShares, sharesOf, hit]

/-- **One tree is complete.** For every tree hash, root seed, batching
challenge and leaf of the right depth, the honest tree on a satisfying
assignment is accepted. -/
theorem acceptsTree_proveTree [DecidableEq R] [DecidableEq D]
    (char2 : ∀ x : R, C.add x x = C.zero) (c : ProvableCircuit R) (pub wit : Array R)
    (sat : c.evalClear C pub wit = true) (root : Fin n) (χ : R) (iStar : List Bool)
    (len : iStar.length = P.depth) :
    acceptsTree C P c pub χ iStar (proveTree C P c pub wit root χ iStar) = true := by
  unfold acceptsTree proveTree
  rw [publishTree_eq, memoShares_eq, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨⟨decide_eq_true len, decide_eq_true (punctureAt_bits _ _ _)⟩,
    decide_eq_true (congrArg P.hashAll (claimed_honest P root iStar len))⟩, ?_⟩
  change checks C pub c P.tag P.depth (openedShares C P (punctureAt P.treeHash ⟨root⟩ iStar))
    (corrections C P.depth (sharesOf P (evalTicket P.treeHash root)) wit) χ (P.tag iStar)
    (respond C pub c P.tag P.depth (sharesOf P (evalTicket P.treeHash root)) wit χ) = true
  rw [checks_transfer C pub c P.tag P.depth char2 _ _ iStar (opened_honest C P root iStar len),
    checks_iff_root C pub c P.tag P.depth char2,
    respond_residual C pub c P.tag P.depth char2 _ _ _ sat]
  simp only [horner, C.mul_zero, C.add_zero]

/-! ### Binding and the residual -/

/-- Two commitment lists with one digest, or two seeds with one commitment
at one leaf. Both refer to the hash calls of this opening. -/
def OpeningCollision (leaf : List Bool → Fin n) (o : Opening n D) : Prop :=
  (claimedComs P o ≠ committedComs P leaf ∧
    P.hashAll (claimedComs P o) = P.hashAll (committedComs P leaf)) ∨
  ∃ j sd, evalAtCoPath P.treeHash o.coPath j = some sd ∧ sd ≠ leaf j ∧
    P.leafCom j sd = P.leafCom j (leaf j)

/-- An opening against the digest of a leaf assignment reveals that
assignment at every leaf it opens. -/
theorem opened_agree_or_collision (leaf : List Bool → Fin n) (iStar : List Bool)
    (o : Opening n D) (bits : o.coPath.map Prod.fst = iStar) (len : iStar.length = P.depth)
    (root : P.hashAll (claimedComs P o) = P.hashAll (committedComs P leaf)) :
    OpeningCollision P leaf o ∨
    ∀ j, j.length = P.depth → j ≠ iStar →
      evalAtCoPath P.treeHash o.coPath j = some (leaf j) := by
  by_cases same : claimedComs P o = committedComs P leaf
  · by_cases clash : ∃ j sd, evalAtCoPath P.treeHash o.coPath j = some sd ∧ sd ≠ leaf j ∧
        P.leafCom j sd = P.leafCom j (leaf j)
    · exact .inl (.inr clash)
    · right
      intro j hj ne
      have cpLen : o.coPath.length = P.depth := by rw [← len, ← bits, List.length_map]
      have open_j := evalAtCoPath_isSome P.treeHash o.coPath j (hj.trans cpLen.symm)
        (by rw [bits]; exact ne)
      obtain ⟨sd, hsd⟩ := Option.isSome_iff_exists.mp open_j
      have elem := List.map_inj_left.mp same j ((mem_leafIndices _ _).mpr hj)
      simp only [hsd] at elem
      by_cases eq : sd = leaf j
      · rw [hsd, eq]
      · exact (clash ⟨j, sd, hsd, eq, elem⟩).elim
  · exact .inl (.inl ⟨same, root⟩)

/-- **An accepted tree puts its closed leaf on a root of the residual.**
The leaf assignment is any one whose commitments hash to the tree's root,
so the residual is fixed by the first message, the batching challenge and
the response. -/
theorem accepted_root [DecidableEq R] [DecidableEq D] (char2 : ∀ x : R, C.add x x = C.zero)
    (c : ProvableCircuit R) (pub : Array R) (χ : R) (iStar : List Bool) (π : TreeProof n R D)
    (leaf : List Bool → Fin n) (ok : acceptsTree C P c pub χ iStar π = true)
    (root : P.hashAll (committedComs P leaf) = π.commit.root) :
    OpeningCollision P leaf π.opening ∨
    horner C (P.tag iStar)
      (residual C pub c P.tag P.depth (sharesOf P leaf) π.commit.delta χ π.response) = C.zero := by
  simp only [acceptsTree, memoShares_eq, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨len, bits⟩, claimed⟩, eqn⟩ := ok
  rcases opened_agree_or_collision P leaf iStar π.opening bits len (claimed.trans root.symm)
    with bad | agree
  · exact .inl bad
  · right
    have shares : ∀ j, j.length = P.depth → j ≠ iStar →
        openedShares C P π.opening.coPath j = sharesOf P leaf j := by
      intro j hj ne
      funext k
      simp only [openedShares, sharesOf, agree j hj ne]
    rw [checks_transfer C pub c P.tag P.depth char2 _ _ iStar shares] at eqn
    exact (checks_iff_root C pub c P.tag P.depth char2 _ _ _ _ _).mp eqn

/-- **Soundness of one tree.** The assignment is the one fixed by the
committed leaves and the corrections. If the tree is accepted, then a hash
collision is exhibited, or the assignment satisfies every row, or the
batching challenge is a root of the nonzero defect polynomial, or the tag
of the closed leaf is a root of a quadratic with nonzero leading coefficient. -/
theorem accepted_sound [DecidableEq R] [DecidableEq D] (char2 : ∀ x : R, C.add x x = C.zero)
    (c : ProvableCircuit R) (pub : Array R) (χ : R) (iStar : List Bool) (π : TreeProof n R D)
    (leaf : List Bool → Fin n) (ok : acceptsTree C P c pub χ iStar π = true)
    (root : P.hashAll (committedComs P leaf) = π.commit.root) :
    OpeningCollision P leaf π.opening ∨
    c.evalClear C pub (opened C P.depth (sharesOf P leaf) π.commit.delta) = true ∨
    (c.evalClear C pub (opened C P.depth (sharesOf P leaf) π.commit.delta) = false ∧
      batchDefect C pub c χ (opened C P.depth (sharesOf P leaf) π.commit.delta) = C.zero) ∨
    (batchDefect C pub c χ (opened C P.depth (sharesOf P leaf) π.commit.delta) ≠ C.zero ∧
      horner C (P.tag iStar)
        (residual C pub c P.tag P.depth (sharesOf P leaf) π.commit.delta χ π.response) =
          C.zero) := by
  rcases accepted_root C P char2 c pub χ iStar π leaf ok root with bad | zero
  · exact .inl bad
  · by_cases e : batchDefect C pub c χ (opened C P.depth (sharesOf P leaf) π.commit.delta) = C.zero
    · cases sat : c.evalClear C pub (opened C P.depth (sharesOf P leaf) π.commit.delta) with
      | true => exact .inr (.inl rfl)
      | false => exact .inr (.inr (.inl ⟨rfl, e⟩))
    · exact .inr (.inr (.inr ⟨e, zero⟩))

end Tree

section Counting

variable {R : Type} (C : CommRingModel R)

/-- **Fewer bad batching challenges than rows.** For an assignment that
fails some row, the defect polynomial vanishes at fewer distinct challenges
than there are rows. -/
theorem bad_batch_lt [DecidableEq R] (char2 : ∀ x : R, C.add x x = C.zero) (dom : Cancel C)
    (c : ProvableCircuit R) (pub w : Array R) (fails : c.evalClear C pub w = false)
    (xs : List R) (nd : xs.Nodup) (roots : ∀ χ ∈ xs, batchDefect C pub c χ w = C.zero) :
    xs.length < c.rows.length := by
  apply Nat.lt_of_not_le
  intro many
  have zero := coeffs_zero_of_roots C dom (c.rows.map fun g => gateDefect C pub g w) xs nd
    (by rw [List.length_map]; exact many) roots
  have ok : c.evalClear C pub w = true :=
    (evalClear_iff_defects C pub c char2 w).mpr fun g hg =>
      zero _ (List.mem_map.mpr ⟨g, hg, rfl⟩)
  rw [ok] at fails
  cases fails

/-- **At most two bad leaves.** With a nonzero batched defect, the residual
vanishes at the tags of at most two leaves of the tree. -/
theorem bad_leaves_le_two (dom : Cancel C) (c : ProvableCircuit R) (pub : Array R)
    (tag : List Bool → R) (d : Nat)
    (inj : ∀ i j : List Bool, i.length = d → j.length = d → tag i = tag j → i = j)
    (s : Shares R) (delta : Array R) (χ : R) (r : Response R)
    (nonzero : batchDefect C pub c χ (opened C d s delta) ≠ C.zero)
    (is : List (List Bool)) (nd : is.Nodup) (len : ∀ i ∈ is, i.length = d)
    (roots : ∀ i ∈ is, horner C (tag i) (residual C pub c tag d s delta χ r) = C.zero) :
    is.length ≤ 2 := by
  apply Nat.le_of_not_lt
  intro many
  have distinct : (is.map tag).Nodup := by
    refine List.pairwise_map.mpr (List.Pairwise.imp_of_mem ?_ (List.nodup_iff_pairwise_ne.mp nd))
    intro i j hi hj ne e
    exact ne (inj i j (len i hi) (len j hj) e)
  have zero := coeffs_zero_of_roots C dom (residual C pub c tag d s delta χ r) (is.map tag)
    distinct (by rw [List.length_map]; exact many) (by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
      exact roots i hi)
  exact nonzero (zero _ (by simp [residual]))

end Counting

/-! ### Three openings give the assignment

No leaf assignment is assumed here. Two openings of one first message at
different leaves determine every leaf seed, and a third pins the residual. -/

section Special

variable {R : Type} (C : CommRingModel R) {n : Nat} {D : Type} (P : Params n R D)

/-- **Three accepted openings.** One first message and one response, accepted
at three different leaves under one batching challenge. The seeds opened by
the first two form a leaf assignment. Then two of the commitment lists
collide, or an opening collides with that assignment, or the assignment it
fixes satisfies every row, or the batching challenge is a root of its
nonzero defect polynomial. -/
theorem three_openings_sound [DecidableEq R] [DecidableEq D]
    (char2 : ∀ x : R, C.add x x = C.zero) (dom : Cancel C)
    (inj : ∀ i j : List Bool, i.length = P.depth → j.length = P.depth → P.tag i = P.tag j → i = j)
    (c : ProvableCircuit R) (pub : Array R) (χ : R) (m : Commitment R D) (r : Response R)
    (i₁ i₂ i₃ : List Bool) (o₁ o₂ o₃ : Opening n D) (fallback : Fin n)
    (ne₁₂ : i₁ ≠ i₂) (ne₁₃ : i₁ ≠ i₃) (ne₂₃ : i₂ ≠ i₃)
    (ok₁ : acceptsTree C P c pub χ i₁ ⟨m, r, o₁⟩ = true)
    (ok₂ : acceptsTree C P c pub χ i₂ ⟨m, r, o₂⟩ = true)
    (ok₃ : acceptsTree C P c pub χ i₃ ⟨m, r, o₃⟩ = true) :
    ∃ leaf : List Bool → Fin n,
      (∀ j, j.length = P.depth → j ≠ i₁ →
        evalAtCoPath P.treeHash o₁.coPath j = some (leaf j)) ∧
      evalAtCoPath P.treeHash o₂.coPath i₁ = some (leaf i₁) ∧
      ((claimedComs P o₁ ≠ claimedComs P o₂ ∧
          P.hashAll (claimedComs P o₁) = P.hashAll (claimedComs P o₂)) ∨
        OpeningCollision P leaf o₁ ∨ OpeningCollision P leaf o₂ ∨ OpeningCollision P leaf o₃ ∨
        c.evalClear C pub (opened C P.depth (sharesOf P leaf) m.delta) = true ∨
        (c.evalClear C pub (opened C P.depth (sharesOf P leaf) m.delta) = false ∧
          batchDefect C pub c χ (opened C P.depth (sharesOf P leaf) m.delta) = C.zero)) := by
  let leaf : List Bool → Fin n := fun j =>
    match evalAtCoPath P.treeHash o₁.coPath j with
    | some sd => sd
    | none => (evalAtCoPath P.treeHash o₂.coPath j).getD fallback
  have h₁ := ok₁
  have h₂ := ok₂
  have h₃ := ok₃
  simp only [acceptsTree, Bool.and_eq_true, decide_eq_true_eq] at h₁ h₂ h₃
  obtain ⟨⟨⟨len₁, bits₁⟩, root₁⟩, _⟩ := h₁
  obtain ⟨⟨⟨len₂, bits₂⟩, root₂⟩, _⟩ := h₂
  obtain ⟨⟨⟨len₃, _⟩, _⟩, _⟩ := h₃
  have cp₁ : o₁.coPath.length = P.depth := by rw [← len₁, ← bits₁, List.length_map]
  have cp₂ : o₂.coPath.length = P.depth := by rw [← len₂, ← bits₂, List.length_map]
  have closed : evalAtCoPath P.treeHash o₁.coPath i₁ = none := by
    rw [← bits₁]
    exact evalAtCoPath_closed _ _
  have off₁ : ∀ j, j.length = P.depth → j ≠ i₁ →
      evalAtCoPath P.treeHash o₁.coPath j = some (leaf j) := by
    intro j hj ne
    obtain ⟨sd, hsd⟩ := Option.isSome_iff_exists.mp
      (evalAtCoPath_isSome P.treeHash o₁.coPath j (hj.trans cp₁.symm) (by rw [bits₁]; exact ne))
    simp only [leaf, hsd]
  have at₁ : evalAtCoPath P.treeHash o₂.coPath i₁ = some (leaf i₁) := by
    obtain ⟨sd, hsd⟩ := Option.isSome_iff_exists.mp
      (evalAtCoPath_isSome P.treeHash o₂.coPath i₁ (len₁.trans cp₂.symm)
        (by rw [bits₂]; exact ne₁₂))
    simp only [leaf, closed, hsd, Option.getD_some]
  refine ⟨leaf, off₁, at₁, ?_⟩
  by_cases same : claimedComs P o₁ = claimedComs P o₂
  · have committed : committedComs P leaf = claimedComs P o₁ := by
      unfold committedComs claimedComs
      apply List.map_congr_left
      intro j hj
      have lj := (mem_leafIndices _ _).mp hj
      by_cases e : j = i₁
      · have elem := List.map_inj_left.mp same j hj
        rw [e] at elem ⊢
        simp only [closed, at₁] at elem
        simp only [closed]
        exact elem.symm
      · simp only [off₁ j lj e]
    have root : P.hashAll (committedComs P leaf) = m.root := by
      rw [committed]
      exact root₁
    rcases accepted_root C P char2 c pub χ i₁ ⟨m, r, o₁⟩ leaf ok₁ root with b₁ | z₁'
    · exact .inr (.inl b₁)
    rcases accepted_root C P char2 c pub χ i₂ ⟨m, r, o₂⟩ leaf ok₂ root with b₂ | z₂'
    · exact .inr (.inr (.inl b₂))
    rcases accepted_root C P char2 c pub χ i₃ ⟨m, r, o₃⟩ leaf ok₃ root with b₃ | z₃'
    · exact .inr (.inr (.inr (.inl b₃)))
    have z₁ : horner C (P.tag i₁)
        (residual C pub c P.tag P.depth (sharesOf P leaf) m.delta χ r) = C.zero := z₁'
    have z₂ : horner C (P.tag i₂)
        (residual C pub c P.tag P.depth (sharesOf P leaf) m.delta χ r) = C.zero := z₂'
    have z₃ : horner C (P.tag i₃)
        (residual C pub c P.tag P.depth (sharesOf P leaf) m.delta χ r) = C.zero := z₃'
    by_cases flat : batchDefect C pub c χ (opened C P.depth (sharesOf P leaf) m.delta) = C.zero
    · cases sat : c.evalClear C pub (opened C P.depth (sharesOf P leaf) m.delta) with
      | true => exact .inr (.inr (.inr (.inr (.inl rfl))))
      | false => exact .inr (.inr (.inr (.inr (.inr ⟨rfl, flat⟩))))
    · have two := bad_leaves_le_two C dom c pub P.tag P.depth inj (sharesOf P leaf) m.delta χ r
        flat [i₁, i₂, i₃] (by simp [ne₁₂, ne₁₃, ne₂₃])
        (by
          intro i hi
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
          rcases hi with rfl | rfl | rfl <;> assumption)
        (by
          intro i hi
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
          rcases hi with rfl | rfl | rfl <;> assumption)
      exact absurd two (Nat.not_succ_le_self 2)
  · exact .inl ⟨same, root₁.trans root₂.symm⟩

end Special

/-! ## Several trees under one transcript -/

/-- The batching challenge is drawn from the statement and all first
messages. The closed leaves of all trees are drawn together after all
responses, one number per tree. -/
structure Challenger (R D : Type) where
  batch : ProvableCircuit R → Array R → List (Commitment R D) → R
  pick : ProvableCircuit R → Array R → List (Commitment R D) → List (Response R) → Nat → Nat

def openAll {α β : Type} (d : Nat) (pick : Nat → Nat) (mk : α → List Bool → β) :
    Nat → List α → List β
  | _, [] => []
  | t, x :: xs => mk x (toIndex d (pick t)) :: openAll d pick mk (t + 1) xs

def acceptsAll {β : Type} (d : Nat) (pick : Nat → Nat) (acc : List Bool → β → Bool) :
    Nat → List β → Bool
  | _, [] => true
  | t, x :: xs => acc (toIndex d (pick t)) x && acceptsAll d pick acc (t + 1) xs

private theorem openAll_map {α β γ : Type} (d : Nat) (pick : Nat → Nat) (mk : α → List Bool → β)
    (f : β → γ) (g : α → γ) (h : ∀ x i, f (mk x i) = g x) (t : Nat) (xs : List α) :
    (openAll d pick mk t xs).map f = xs.map g := by
  induction xs generalizing t with
  | nil => rfl
  | cons x xs ih => rw [openAll, List.map_cons, List.map_cons, h, ih]

private theorem openAll_length {α β : Type} (d : Nat) (pick : Nat → Nat) (mk : α → List Bool → β)
    (t : Nat) (xs : List α) : (openAll d pick mk t xs).length = xs.length := by
  induction xs generalizing t with
  | nil => rfl
  | cons x xs ih => rw [openAll, List.length_cons, List.length_cons, ih]

private theorem acceptsAll_openAll {α β : Type} (d : Nat) (pick : Nat → Nat)
    (acc : List Bool → β → Bool) (mk : α → List Bool → β)
    (h : ∀ x i, i.length = d → acc i (mk x i) = true) (t : Nat) (xs : List α) :
    acceptsAll d pick acc t (openAll d pick mk t xs) = true := by
  induction xs generalizing t with
  | nil => rfl
  | cons x xs ih =>
    rw [openAll, acceptsAll, h x _ (toIndex_length d _), ih]
    rfl

private theorem acceptsAll_get {β : Type} (d : Nat) (pick : Nat → Nat)
    (acc : List Bool → β → Bool) (t : Nat) (xs : List β)
    (ok : acceptsAll d pick acc t xs = true) (k : Nat) (h : k < xs.length) :
    acc (toIndex d (pick (t + k))) xs[k] = true := by
  induction xs generalizing t k with
  | nil => exact absurd h (Nat.not_lt_zero _)
  | cons x xs ih =>
    rw [acceptsAll, Bool.and_eq_true] at ok
    cases k with
    | zero => exact ok.1
    | succ k =>
      have step := ih (t + 1) ok.2 k (Nat.lt_of_succ_lt_succ h)
      rw [show t + (k + 1) = t + 1 + k by omega]
      exact step

section Transcript

variable {R : Type} (C : CommRingModel R) {n : Nat} {D : Type} (P : Params n R D)
  (fs : Challenger R D)

/-- One root seed per tree. No message depends on a later challenge. -/
def prove (c : ProvableCircuit R) (pub wit : Array R) (roots : List (Fin n)) :
    List (TreeProof n R D) :=
  let commits := roots.map (commitTree C P wit)
  let χ := fs.batch c pub commits
  let responses := roots.map fun root => respondTree C P c pub wit root χ
  openAll P.depth (fs.pick c pub commits responses)
    (fun root i => proveTree C P c pub wit root χ i) 0 roots

/-- The depth is between 1 and 16, the number of trees is the configured
one, and every tree is accepted at its drawn leaf. -/
def verify [DecidableEq R] [DecidableEq D] (c : ProvableCircuit R) (pub : Array R)
    (π : List (TreeProof n R D)) : Bool :=
  decide (1 ≤ P.depth ∧ P.depth ≤ 16 ∧ π.length = P.reps) &&
    acceptsAll P.depth (fs.pick c pub (π.map (·.commit)) (π.map (·.response)))
      (acceptsTree C P c pub (fs.batch c pub (π.map (·.commit)))) 0 π

theorem prove_commits (c : ProvableCircuit R) (pub wit : Array R) (roots : List (Fin n)) :
    (prove C P fs c pub wit roots).map (·.commit) = roots.map (commitTree C P wit) :=
  openAll_map P.depth _ (fun root i => proveTree C P c pub wit root
    (fs.batch c pub (roots.map (commitTree C P wit))) i) (·.commit) (commitTree C P wit)
    (fun _ _ => rfl) 0 roots

/-- **Completeness.** For every tree hash, leaf expansion, commitment
functions, challenger and list of root seeds of the configured length, the
honest proof of a satisfying assignment verifies. -/
theorem verify_prove [DecidableEq R] [DecidableEq D] (char2 : ∀ x : R, C.add x x = C.zero)
    (c : ProvableCircuit R) (pub wit : Array R) (roots : List (Fin n))
    (shape : 1 ≤ P.depth ∧ P.depth ≤ 16) (count : roots.length = P.reps)
    (sat : c.evalClear C pub wit = true) :
    verify C P fs c pub (prove C P fs c pub wit roots) = true := by
  have commits := prove_commits C P fs c pub wit roots
  have responses : (prove C P fs c pub wit roots).map (·.response) =
      roots.map fun root => respondTree C P c pub wit root
        (fs.batch c pub (roots.map (commitTree C P wit))) :=
    openAll_map P.depth _ (fun root i => proveTree C P c pub wit root
      (fs.batch c pub (roots.map (commitTree C P wit))) i) (·.response)
      (fun root => respondTree C P c pub wit root
        (fs.batch c pub (roots.map (commitTree C P wit)))) (fun _ _ => rfl) 0 roots
  have size : (prove C P fs c pub wit roots).length = roots.length := openAll_length _ _ _ 0 roots
  rw [verify, commits, responses, size, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨shape.1, shape.2, count⟩, acceptsAll_openAll _ _ _ _
    (fun root i len => acceptsTree_proveTree C P char2 c pub wit sat root _ i len) 0 roots⟩

/-- **Soundness of a verified proof, tree by tree.** Each tree was accepted
at the leaf drawn for it from the whole transcript, so `accepted_sound`
applies to it with the transcript's batching challenge. -/
theorem verify_sound [DecidableEq R] [DecidableEq D] (char2 : ∀ x : R, C.add x x = C.zero)
    (c : ProvableCircuit R) (pub : Array R) (π : List (TreeProof n R D))
    (ok : verify C P fs c pub π = true) :
    (1 ≤ P.depth ∧ P.depth ≤ 16 ∧ π.length = P.reps) ∧
    ∀ (k : Nat) (h : k < π.length) (leaf : List Bool → Fin n),
      P.hashAll (committedComs P leaf) = π[k].commit.root →
      OpeningCollision P leaf π[k].opening ∨
      c.evalClear C pub (opened C P.depth (sharesOf P leaf) π[k].commit.delta) = true ∨
      (c.evalClear C pub (opened C P.depth (sharesOf P leaf) π[k].commit.delta) = false ∧
        batchDefect C pub c (fs.batch c pub (π.map (·.commit)))
          (opened C P.depth (sharesOf P leaf) π[k].commit.delta) = C.zero) ∨
      (batchDefect C pub c (fs.batch c pub (π.map (·.commit)))
          (opened C P.depth (sharesOf P leaf) π[k].commit.delta) ≠ C.zero ∧
        horner C (P.tag (toIndex P.depth
            (fs.pick c pub (π.map (·.commit)) (π.map (·.response)) k)))
          (residual C pub c P.tag P.depth (sharesOf P leaf) π[k].commit.delta
            (fs.batch c pub (π.map (·.commit))) π[k].response) = C.zero) := by
  rw [verify, Bool.and_eq_true, decide_eq_true_eq] at ok
  refine ⟨ok.1, fun k h leaf root => ?_⟩
  have acc := acceptsAll_get _ _ _ 0 π ok.2 k h
  rw [Nat.zero_add] at acc
  exact accepted_sound C P char2 c pub _ _ _ leaf acc root

end Transcript

/-! ## The 192-bit field -/

open Aurora.Exec.Circuit384 (challengeWord challengeNat challengeNat_challengeWord gf192_cancel)

theorem gf192_char2 (x : GF192Word) : gf192RingModel.add x x = gf192RingModel.zero :=
  gf192RingModel.add_left_neg x

private theorem ticketIndex_false (bs : List Bool) :
    ticketIndex (false :: bs) = ticketIndex bs := Nat.zero_add _

private theorem ticketIndex_true (bs : List Bool) :
    ticketIndex (true :: bs) = 2 ^ bs.length + ticketIndex bs := rfl

theorem ticketIndex_lt (i : List Bool) : ticketIndex i < 2 ^ i.length := by
  induction i with
  | nil => exact Nat.one_pos
  | cons b bs ih =>
    cases b
    · rw [ticketIndex_false, List.length_cons, Nat.pow_succ]
      omega
    · rw [ticketIndex_true, List.length_cons, Nat.pow_succ]
      omega

theorem ticketIndex_inj : ∀ (i j : List Bool), i.length = j.length →
    ticketIndex i = ticketIndex j → i = j
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by cases h
  | _ :: _, [], h, _ => by cases h
  | b :: bs, c :: cs, h, e => by
    have len : bs.length = cs.length := Nat.succ.inj h
    have lb := ticketIndex_lt bs
    have lc := ticketIndex_lt cs
    rw [len] at lb
    cases b <;> cases c
    · rw [ticketIndex_false, ticketIndex_false] at e
      rw [ticketIndex_inj bs cs len e]
    · rw [ticketIndex_false, ticketIndex_true] at e
      omega
    · rw [ticketIndex_true, ticketIndex_false, len] at e
      omega
    · rw [ticketIndex_true, ticketIndex_true, len] at e
      rw [ticketIndex_inj bs cs len (by omega)]

/-- The position of a leaf, read as a field element. -/
def tagWord (i : List Bool) : GF192Word := challengeWord (ticketIndex i)

theorem tagWord_inj (d : Nat) (cap : d ≤ 192) (i j : List Bool) (hi : i.length = d)
    (hj : j.length = d) (e : tagWord i = tagWord j) : i = j := by
  have bound (x : List Bool) (hx : x.length = d) : ticketIndex x < 2 ^ 192 :=
    Nat.lt_of_lt_of_le (ticketIndex_lt x)
      (Nat.pow_le_pow_right (by decide) (by rw [hx]; exact cap))
  have nat := congrArg challengeNat e
  rw [tagWord, tagWord, challengeNat_challengeWord _ (bound i hi),
    challengeNat_challengeWord _ (bound j hj)] at nat
  exact ticketIndex_inj i j (hi.trans hj.symm) nat

/-! ## What a tree shows of the assignment

Fix the leaf that stays closed. For two satisfying assignments of one size,
moving that leaf's share by an invertible map sends the corrections and
the response of one assignment to those of the other. The opened leaves do
not move. Only the commitment of the closed leaf, and through it the
digest of all commitments, depends on the moved share. -/

section Blinding

variable {R : Type} (C : CommRingModel R)

private local instance : Std.Associative C.add := ⟨C.add_assoc⟩
private local instance : Std.Commutative C.add := ⟨C.add_comm⟩
private local instance : Std.Associative C.mul := ⟨C.mul_assoc⟩
private local instance : Std.Commutative C.mul := ⟨C.mul_comm⟩

private theorem cancel_right (char2 : ∀ x : R, C.add x x = C.zero) (x y : R) :
    C.add (C.add x y) y = x := by
  rw [C.add_assoc, char2, C.add_zero]

private theorem sumOver_update {α : Type} [DecidableEq α] (xs : List α) (nd : xs.Nodup) (i : α)
    (hi : i ∈ xs) (f : α → R) (x : R) :
    sumOver C xs (fun j => if j = i then C.add (f j) x else f j) =
      C.add (sumOver C xs f) x := by
  induction xs with
  | nil => cases hi
  | cons y ys ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp nd
    change C.add (if y = i then C.add (f y) x else f y)
      (sumOver C ys fun j => if j = i then C.add (f j) x else f j) =
        C.add (C.add (f y) (sumOver C ys f)) x
    by_cases e : y = i
    · have rest : sumOver C ys (fun j => if j = i then C.add (f j) x else f j) =
          sumOver C ys f := by
        apply sumOver_congr
        intro j hj
        exact ite_eq_right fun h => fresh (by rw [e, ← h]; exact hj)
      rw [rest, ite_eq_left e]
      ac_rfl
    · have mem : i ∈ ys := by
        rcases List.mem_cons.mp hi with h | h
        · exact (e h.symm).elim
        · exact h
      rw [ih tail mem, ite_eq_right e]
      ac_rfl

private theorem tabulate_congr (m : Nat) (f g : Nat → R) (h : ∀ k, k < m → f k = g k) :
    tabulate m f = tabulate m g :=
  congrArg Array.ofFn (funext fun k : Fin m => h k.val k.isLt)

/-- Add `t` to the share of leaf `i`. -/
def reshare (s : Shares R) (i : List Bool) (t : Nat → R) (j : List Bool) (k : Nat) : R :=
  if j = i then C.add (s j k) (t k) else s j k

private theorem voleU_reshare (d : Nat) (s : Shares R) (i : List Bool) (hi : i.length = d)
    (t : Nat → R) (k : Nat) :
    voleU C d (reshare C s i t) k = C.add (voleU C d s k) (t k) :=
  sumOver_update C (leafIndices d) (leafIndices_nodup d) i ((mem_leafIndices d i).mpr hi)
    (fun j => s j k) (t k)

private theorem voleV_reshare (tag : List Bool → R) (d : Nat) (s : Shares R) (i : List Bool)
    (hi : i.length = d) (t : Nat → R) (k : Nat) :
    voleV C tag d (reshare C s i t) k =
      C.add (voleV C tag d s k) (C.mul (tag i) (t k)) := by
  have step := sumOver_update C (leafIndices d) (leafIndices_nodup d) i
    ((mem_leafIndices d i).mpr hi) (fun j => C.mul (tag j) (s j k)) (C.mul (tag i) (t k))
  unfold voleV
  rw [← step]
  apply sumOver_congr
  intro j _
  change C.mul (tag j) (reshare C s i t j k) =
    if j = i then C.add (C.mul (tag j) (s j k)) (C.mul (tag i) (t k)) else C.mul (tag j) (s j k)
  unfold reshare
  by_cases e : j = i
  · rw [ite_eq_left e, ite_eq_left e, C.left_distrib, e]
  · rw [ite_eq_right e, ite_eq_right e]

variable (pub : Array R) (c : ProvableCircuit R) (tag : List Bool → R) (d : Nat)

/-- The wire macs after leaf `i` moves by the difference of two assignments. -/
def movedMacs (s : Shares R) (i : List Bool) (w w' : Array R) : Array R :=
  tabulate w.size fun k : Nat => C.add (voleV C tag d s k)
    (C.mul (tag i) (C.add (w[k]?.getD C.zero) (w'[k]?.getD C.zero)))

/-- The move: the difference of the assignments on the wires, and on the
mask coordinate the difference of the two cross terms. -/
def blind (s : Shares R) (i : List Bool) (w w' : Array R) (χ : R) (k : Nat) : R :=
  if k < w.size then C.add (w[k]?.getD C.zero) (w'[k]?.getD C.zero)
  else if k = w.size then
    C.add (batchA1 C pub c χ (macs C tag d s w.size) w)
      (batchA1 C pub c χ (movedMacs C tag d s i w w') w')
  else C.zero

def blinded (s : Shares R) (i : List Bool) (w w' : Array R) (χ : R) : Shares R :=
  reshare C s i (blind C pub c tag d s i w w' χ)

theorem blinded_apply (s : Shares R) (i : List Bool) (w w' : Array R) (χ : R) (j : List Bool)
    (k : Nat) :
    blinded C pub c tag d s i w w' χ j k =
      if j = i then C.add (s j k) (blind C pub c tag d s i w w' χ k) else s j k := rfl

/-- The opened leaves keep their shares. -/
theorem blinded_off (s : Shares R) (i : List Bool) (w w' : Array R) (χ : R) (j : List Bool)
    (ne : j ≠ i) : blinded C pub c tag d s i w w' χ j = s j := by
  funext k
  rw [blinded_apply, ite_eq_right ne]

private theorem macs_blinded (s : Shares R) (i : List Bool) (hi : i.length = d) (w w' : Array R)
    (χ : R) :
    macs C tag d (blinded C pub c tag d s i w w' χ) w.size = movedMacs C tag d s i w w' := by
  unfold macs movedMacs blinded
  apply tabulate_congr
  intro k hk
  rw [voleV_reshare C tag d s i hi, blind, ite_eq_left hk]

/-- **Same corrections.** -/
theorem blinded_corrections (char2 : ∀ x : R, C.add x x = C.zero) (s : Shares R) (i : List Bool)
    (hi : i.length = d) (w w' : Array R) (size : w.size = w'.size) (χ : R) :
    corrections C d (blinded C pub c tag d s i w w' χ) w' = corrections C d s w := by
  unfold corrections blinded
  rw [← size]
  apply tabulate_congr
  intro k hk
  rw [voleU_reshare C d s i hi, blind, ite_eq_left hk]
  have order : C.add (w'[k]?.getD C.zero)
      (C.add (voleU C d s k) (C.add (w[k]?.getD C.zero) (w'[k]?.getD C.zero))) =
      C.add (C.add (w[k]?.getD C.zero) (voleU C d s k))
        (C.add (w'[k]?.getD C.zero) (w'[k]?.getD C.zero)) := by ac_rfl
  rw [order, char2, C.add_zero]

/-- **Same response.** The cross term agrees by the choice of the mask move.
The other term then agrees because both responses pass one and the same test. -/
theorem blinded_respond [DecidableEq R] (char2 : ∀ x : R, C.add x x = C.zero) (s : Shares R)
    (i : List Bool) (hi : i.length = d) (w w' : Array R) (size : w.size = w'.size)
    (sat : c.evalClear C pub w = true) (sat' : c.evalClear C pub w' = true) (χ : R) :
    respond C pub c tag d (blinded C pub c tag d s i w w' χ) w' χ =
      respond C pub c tag d s w χ := by
  have hb : (respond C pub c tag d (blinded C pub c tag d s i w w' χ) w' χ).b =
      (respond C pub c tag d s w χ).b := by
    change C.add (batchA1 C pub c χ (macs C tag d (blinded C pub c tag d s i w w' χ) w'.size) w')
        (voleU C d (blinded C pub c tag d s i w w' χ) w'.size) =
      C.add (batchA1 C pub c χ (macs C tag d s w.size) w) (voleU C d s w.size)
    rw [← size, macs_blinded C pub c tag d s i hi]
    unfold blinded
    rw [voleU_reshare C d s i hi, blind, ite_eq_right (Nat.lt_irrefl _), ite_eq_left rfl]
    have order : C.add (batchA1 C pub c χ (movedMacs C tag d s i w w') w')
        (C.add (voleU C d s w.size) (C.add (batchA1 C pub c χ (macs C tag d s w.size) w)
          (batchA1 C pub c χ (movedMacs C tag d s i w w') w'))) =
        C.add (C.add (batchA1 C pub c χ (macs C tag d s w.size) w) (voleU C d s w.size))
          (C.add (batchA1 C pub c χ (movedMacs C tag d s i w w') w')
            (batchA1 C pub c χ (movedMacs C tag d s i w w') w')) := by ac_rfl
    rw [order, char2, C.add_zero]
  have same := blinded_corrections C pub c tag d char2 s i hi w w' size χ
  have zeros : horner C (tag i) [C.zero, C.zero, C.zero] = C.zero := by
    simp only [horner, C.mul_zero, C.add_zero]
  have ok : checks C pub c tag d s (corrections C d s w) χ (tag i)
      (respond C pub c tag d s w χ) = true :=
    (checks_iff_root C pub c tag d char2 _ _ _ _ _).mpr
      (by rw [respond_residual C pub c tag d char2 _ _ _ sat]; exact zeros)
  have ok' : checks C pub c tag d s (corrections C d s w) χ (tag i)
      (respond C pub c tag d (blinded C pub c tag d s i w w' χ) w' χ) = true := by
    rw [← checks_transfer C pub c tag d char2 s (blinded C pub c tag d s i w w' χ) i
      (fun j _ ne => blinded_off C pub c tag d s i w w' χ j ne), ← same]
    exact (checks_iff_root C pub c tag d char2 _ _ _ _ _).mpr
      (by rw [respond_residual C pub c tag d char2 _ _ _ sat']; exact zeros)
  rw [checks, decide_eq_true_eq] at ok ok'
  have ha : (respond C pub c tag d (blinded C pub c tag d s i w w' χ) w' χ).a =
      (respond C pub c tag d s w χ).a := by
    have e := ok'.symm.trans ok
    rw [hb] at e
    have moved := congrArg
      (fun z => C.add z (C.mul (tag i) (respond C pub c tag d s w χ).b)) e
    simpa only [cancel_right C char2] using moved
  calc respond C pub c tag d (blinded C pub c tag d s i w w' χ) w' χ
      = ⟨(respond C pub c tag d (blinded C pub c tag d s i w w' χ) w' χ).a,
          (respond C pub c tag d (blinded C pub c tag d s i w w' χ) w' χ).b⟩ := rfl
    _ = ⟨(respond C pub c tag d s w χ).a, (respond C pub c tag d s w χ).b⟩ := by rw [ha, hb]
    _ = respond C pub c tag d s w χ := rfl

/-- **The move is invertible.** Moving back with the assignments exchanged
returns the original shares. -/
theorem blinded_blinded (char2 : ∀ x : R, C.add x x = C.zero) (s : Shares R) (i : List Bool)
    (hi : i.length = d) (w w' : Array R) (size : w.size = w'.size) (χ : R) :
    blinded C pub c tag d (blinded C pub c tag d s i w w' χ) i w' w χ = s := by
  have m1 := macs_blinded C pub c tag d s i hi w w' χ
  have m2 : movedMacs C tag d (blinded C pub c tag d s i w w' χ) i w' w =
      macs C tag d s w.size := by
    unfold movedMacs macs blinded
    rw [← size]
    apply tabulate_congr
    intro k hk
    rw [voleV_reshare C tag d s i hi, blind, ite_eq_left hk,
      C.add_comm (w'[k]?.getD C.zero), cancel_right C char2]
  funext j k
  rw [blinded_apply, blinded_apply]
  by_cases e : j = i
  · rw [ite_eq_left e, ite_eq_left e]
    by_cases lt : k < w.size
    · rw [blind, blind, ite_eq_left lt, ite_eq_left (size ▸ lt),
        C.add_comm (w'[k]?.getD C.zero), cancel_right C char2]
    · by_cases at_mask : k = w.size
      · rw [blind, blind, ite_eq_right lt, ite_eq_left at_mask, ← size, ite_eq_right lt,
          ite_eq_left at_mask, m1, m2,
          C.add_comm (batchA1 C pub c χ (movedMacs C tag d s i w w') w'), cancel_right C char2]
      · rw [blind, blind, ite_eq_right lt, ite_eq_right at_mask, ← size, ite_eq_right lt,
          ite_eq_right at_mask, C.add_zero, C.add_zero]
  · rw [ite_eq_right e, ite_eq_right e]

/-! ### Two leaves can always be met

For any committed shares and corrections, and any two keys, this response
passes the test at both. With `2^d` leaves, a false assignment therefore
survives one tree with probability `2 / 2^d`, which is why trees repeat. -/

def forge (s : Shares R) (delta : Array R) (χ Δ₁ Δ₂ : R) : Response R :=
  ⟨C.add (C.add (batchA0 C c χ (macs C tag d s delta.size)) (voleV C tag d s delta.size))
     (C.mul (batchDefect C pub c χ (opened C d s delta)) (C.mul Δ₁ Δ₂)),
   C.add (C.add (batchA1 C pub c χ (macs C tag d s delta.size) (opened C d s delta))
       (voleU C d s delta.size))
     (C.mul (batchDefect C pub c χ (opened C d s delta)) (C.add Δ₁ Δ₂))⟩

theorem forge_passes_both [DecidableEq R] (char2 : ∀ x : R, C.add x x = C.zero) (s : Shares R)
    (delta : Array R) (χ Δ₁ Δ₂ : R) :
    checks C pub c tag d s delta χ Δ₁ (forge C pub c tag d s delta χ Δ₁ Δ₂) = true ∧
    checks C pub c tag d s delta χ Δ₂ (forge C pub c tag d s delta χ Δ₁ Δ₂) = true := by
  have left (x y : R) : C.add x (C.add x y) = y := by
    rw [← C.add_assoc, char2, C.zero_add]
  have shape : residual C pub c tag d s delta χ (forge C pub c tag d s delta χ Δ₁ Δ₂) =
      [C.mul (batchDefect C pub c χ (opened C d s delta)) (C.mul Δ₁ Δ₂),
       C.mul (batchDefect C pub c χ (opened C d s delta)) (C.add Δ₁ Δ₂),
       batchDefect C pub c χ (opened C d s delta)] := by
    simp only [residual, forge, left]
  constructor
  · rw [checks_iff_root C pub c tag d char2, shape]
    simp only [horner, C.mul_zero, C.add_zero, C.left_distrib]
    have order : C.add (C.mul (batchDefect C pub c χ (opened C d s delta)) (C.mul Δ₁ Δ₂))
        (C.add (C.add (C.mul Δ₁ (C.mul (batchDefect C pub c χ (opened C d s delta)) Δ₁))
          (C.mul Δ₁ (C.mul (batchDefect C pub c χ (opened C d s delta)) Δ₂)))
          (C.mul Δ₁ (C.mul Δ₁ (batchDefect C pub c χ (opened C d s delta))))) =
        C.add (C.add (C.mul (batchDefect C pub c χ (opened C d s delta)) (C.mul Δ₁ Δ₂))
            (C.mul (batchDefect C pub c χ (opened C d s delta)) (C.mul Δ₁ Δ₂)))
          (C.add (C.mul (batchDefect C pub c χ (opened C d s delta)) (C.mul Δ₁ Δ₁))
            (C.mul (batchDefect C pub c χ (opened C d s delta)) (C.mul Δ₁ Δ₁))) := by ac_rfl
    rw [order, char2, char2, C.add_zero]
  · rw [checks_iff_root C pub c tag d char2, shape]
    simp only [horner, C.mul_zero, C.add_zero, C.left_distrib]
    have order : C.add (C.mul (batchDefect C pub c χ (opened C d s delta)) (C.mul Δ₁ Δ₂))
        (C.add (C.add (C.mul Δ₂ (C.mul (batchDefect C pub c χ (opened C d s delta)) Δ₁))
          (C.mul Δ₂ (C.mul (batchDefect C pub c χ (opened C d s delta)) Δ₂)))
          (C.mul Δ₂ (C.mul Δ₂ (batchDefect C pub c χ (opened C d s delta))))) =
        C.add (C.add (C.mul (batchDefect C pub c χ (opened C d s delta)) (C.mul Δ₁ Δ₂))
            (C.mul (batchDefect C pub c χ (opened C d s delta)) (C.mul Δ₁ Δ₂)))
          (C.add (C.mul (batchDefect C pub c χ (opened C d s delta)) (C.mul Δ₂ Δ₂))
            (C.mul (batchDefect C pub c χ (opened C d s delta)) (C.mul Δ₂ Δ₂))) := by ac_rfl
    rw [order, char2, char2, C.add_zero]

end Blinding

/-! ### The closed leaf under a random tree hash

The game of `TicketGame` draws the root and the tree hash, gives the
observer the co-path with classical access to the tree hash, and compares
the closed leaf's seed with a fresh one. A tree here uses that seed in two
places only, its commitment and its share. -/

section ClosedLeaf

open Aurora.Prob.FinProb Aurora.Prob.OwlAgility

variable {R : Type} (C : CommRingModel R) {n : Nat} {D : Type} (P : Params n R D)

/-- What the closed leaf contributes: its commitment and the first `m`
coordinates of its share. -/
def closedLeafView (i : List Bool) (m : Nat) (seed : Fin n) : D × Array R :=
  (P.leafCom i seed, tabulate m (P.expand seed))

/-- Corrections and response read the tree's shares at the first
`wit.size + 1` coordinates only. -/
theorem respond_congr (pub : Array R) (c : ProvableCircuit R) (tag : List Bool → R) (d : Nat)
    (s s' : Shares R) (wit : Array R) (χ : R)
    (h : ∀ j, j.length = d → ∀ k, k ≤ wit.size → s j k = s' j k) :
    corrections C d s wit = corrections C d s' wit ∧
    respond C pub c tag d s wit χ = respond C pub c tag d s' wit χ := by
  have u (k : Nat) (hk : k ≤ wit.size) : voleU C d s k = voleU C d s' k :=
    sumOver_congr C _ _ _ fun j hj => h j ((mem_leafIndices d j).mp hj) k hk
  have v (k : Nat) (hk : k ≤ wit.size) : voleV C tag d s k = voleV C tag d s' k :=
    sumOver_congr C _ _ _ fun j hj =>
      congrArg (C.mul (tag j)) (h j ((mem_leafIndices d j).mp hj) k hk)
  have m : macs C tag d s wit.size = macs C tag d s' wit.size :=
    tabulate_congr _ _ _ fun k hk => v k (Nat.le_of_lt hk)
  constructor
  · exact tabulate_congr _ _ _ fun k hk =>
      congrArg (C.add (wit[k]?.getD C.zero)) (u k (Nat.le_of_lt hk))
  · unfold respond
    rw [m, v _ (Nat.le_refl _), u _ (Nat.le_refl _)]

/-- **A tree reads its closed leaf through that view alone.** Leaf seeds
that agree at the opened leaves and have one view at the closed leaf
publish the same tree. -/
theorem publishTree_closed (c : ProvableCircuit R) (pub wit : Array R) (χ : R) (i : List Bool)
    (leaf leaf' : List Bool → Fin n) (cp : TicketCoPath n)
    (off : ∀ j, j.length = P.depth → j ≠ i → leaf' j = leaf j)
    (view : closedLeafView P i (wit.size + 1) (leaf' i) =
      closedLeafView P i (wit.size + 1) (leaf i)) :
    publishTree C P c pub wit χ i leaf' cp = publishTree C P c pub wit χ i leaf cp := by
  have com : P.leafCom i (leaf' i) = P.leafCom i (leaf i) := congrArg Prod.fst view
  have share (k : Nat) (hk : k ≤ wit.size) : P.expand (leaf' i) k = P.expand (leaf i) k := by
    have at_k := congrArg (fun a : Array R => a[k]?.getD C.zero) (congrArg Prod.snd view)
    simp only [closedLeafView, tabulate_get, ite_eq_left (Nat.lt_succ_of_le hk)] at at_k
    exact at_k
  have shares : ∀ j, j.length = P.depth → ∀ k, k ≤ wit.size →
      sharesOf P leaf' j k = sharesOf P leaf j k := by
    intro j hj k hk
    by_cases e : j = i
    · rw [e]
      exact share k hk
    · unfold sharesOf
      rw [off j hj e]
  have coms : committedComs P leaf' = committedComs P leaf := by
    unfold committedComs
    apply List.map_congr_left
    intro j hj
    by_cases e : j = i
    · rw [e]
      exact com
    · rw [off j ((mem_leafIndices _ _).mp hj) e]
  obtain ⟨cor, res⟩ := respond_congr C pub c P.tag P.depth _ _ wit χ shares
  rw [publishTree_eq, publishTree_eq, coms, cor, res, com]

/-- **The closed leaf's view under a random tree hash.** The tree hash is a
lazily sampled random function and the root is uniform. An observer who
receives the co-path and the closed leaf's view, and makes at most `q`
classical queries to the tree hash, tells the view of the real seed from
the view of an independent uniform seed with advantage at most
`TicketGame.advantage hn q d`, which is twice the sum of `(q + 2k)/n` over
`k < d`. The commitment and expansion functions are fixed public functions
here, not oracles. -/
theorem closed_leaf_view_hidden (hn : 0 < n) (q : Nat) (i : List Bool) (m : Nat)
    (observe : TicketCoPath n → D × Array R → TicketOracle n)
    (budget : ∀ cp v, WithinTotalQueries q (observe cp v)) :
    QProb.le (SampleDist.tv
        (TicketGame.experiment hn i (fun cp seed => observe cp (closedLeafView P i m seed)) true)
        (TicketGame.experiment hn i (fun cp seed => observe cp (closedLeafView P i m seed)) false))
      (TicketGame.advantage hn q i.length) :=
  TicketGame.hybrid hn q i _ fun cp _ => budget cp _

end ClosedLeaf

/-! ## Materialized trees for native execution

A function-valued let in a partially applied definition can move under
both lookup arguments during eta expansion. The array-producing call
below is saturated before any closure is passed to a column reduction.
The DFS also stores sibling seeds, so opening a tree needs no new hashes. -/

section Materialized

variable {R : Type} (C : CommRingModel R) {n : Nat} {D : Type} {α : Type}

private theorem leafCount (d : Nat) : (leafIndices d).length = 2 ^ d := by
  induction d with
  | zero => rfl
  | succ d ih => simp only [leafIndices, List.length_append, List.length_map, ih, Nat.pow_succ]; omega

private theorem leafAt (j : List Bool) (d : Nat) (len : j.length = d) :
    (leafIndices d)[ticketIndex j]? = some j := by
  subst d
  induction j with
  | nil => rfl
  | cons b j ih =>
    rw [List.length_cons, leafIndices]
    cases b
    · rw [ticketIndex_false, List.getElem?_append_left (by
        rw [List.length_map, leafCount]; exact ticketIndex_lt _), List.getElem?_map, ih]
      rfl
    · rw [ticketIndex_true, List.getElem?_append_right (by rw [List.length_map, leafCount]; omega),
        List.length_map, leafCount, Nat.add_sub_cancel_left, List.getElem?_map, ih]
      rfl

/-- Visit each edge once, sharing the sibling seeds across descendants. -/
def dfs (H : TicketHash n) :
    Nat → Fin n → (List Bool → Fin n → TicketCoPath n → α) → List α
  | 0, s, emit => [emit [] s []]
  | d+1, s, emit =>
    let l := H (s, ticketBranch false)
    let r := H (s, ticketBranch true)
    dfs H d l (fun j k cp => emit (false :: j) k ((false,r) :: cp)) ++
    dfs H d r (fun j k cp => emit (true :: j) k ((true,l) :: cp))

private theorem dfs_eq (H : TicketHash n) (d : Nat) (s : Fin n)
    (emit : List Bool → Fin n → TicketCoPath n → α) :
    dfs H d s emit = (leafIndices d).map fun j =>
      emit j (evalTicket H s j) (punctureAt H ⟨s⟩ j) := by
  induction d generalizing s emit with
  | zero => rfl
  | succ d ih =>
    simp only [dfs, ih, leafIndices, List.map_append, List.map_map, Function.comp_def,
      punctureAt, evalTicket, Bool.not_false, Bool.not_true]

def dfsOpen (H : TicketHash n) : TicketCoPath n → List (Option (Fin n))
  | [] => [none]
  | (b,s) :: cp =>
    let visible := dfs H cp.length s fun _ k _ => some k
    let hidden := dfsOpen H cp
    if b then visible ++ hidden else hidden ++ visible

private theorem dfsOpen_eq (H : TicketHash n) (cp : TicketCoPath n) :
    dfsOpen H cp = (leafIndices cp.length).map (evalAtCoPath H cp) := by
  induction cp with
  | nil => rfl
  | cons p cp ih =>
    obtain ⟨b,s⟩ := p
    cases b <;> simp only [dfsOpen, dfs_eq, ih, List.length_cons, leafIndices,
      List.map_append, List.map_map, Function.comp_def, evalAtCoPath, Bool.false_eq_true,
      Bool.true_eq_false, ↓reduceIte] <;>
      congr 1 <;> apply List.map_congr_left <;> intro j hj <;>
      simp [(mem_leafIndices _ _).mp hj]

abbrev ShareMatrix (R : Type) := Array (Array R)

def materialize (expand : α → Nat → R) (m : Nat) (seed : α) : Array R :=
  tabulate m (expand seed)

@[noinline] def buildShareMatrix (m : Nat) (seeds : List α) (row : Nat → α → Array R) :
    ShareMatrix R :=
  (seeds.map (row m)).toArray

@[noinline] def readShareMatrix (rows : ShareMatrix R) (zero : R) (idx k : Nat) : R :=
  (rows[idx]?.getD #[])[k]?.getD zero

private theorem matrix_get (d m : Nat) (seed : List Bool → α) (expand : α → Nat → R)
    (zero : R) (j : List Bool) (hj : j.length = d) (k : Nat) (hk : k < m) :
    readShareMatrix (buildShareMatrix m ((leafIndices d).map seed) (materialize expand)) zero (ticketIndex j) k =
      expand (seed j) k := by
  rw [readShareMatrix, buildShareMatrix, List.getElem?_toArray (xs := List.map _ _), List.getElem?_map,
    List.getElem?_map, leafAt j d hj]
  simp only [Option.map_some, Option.getD_some, materialize, tabulate_get, ite_eq_left hk]

variable (P : Params n R D)

structure Prepared (n : Nat) (R D : Type) where
  commit : Commitment R D
  v : Array R
  uMask : R
  vMask : R
  openings : Array (Opening n D)

/-- Cache both the index and weight once per leaf, outside all columns. -/
@[noinline] def weights (d : Nat) (f : List Bool → R) : List (Nat × R) :=
  (leafIndices d).map fun j => (ticketIndex j, f j)

def column (rows : ShareMatrix R) (ws : List (Nat × R)) (k : Nat) :=
  sumOver C ws fun t => C.mul t.2 (readShareMatrix rows C.zero t.1 k)

def columnSum (rows : ShareMatrix R) (ws : List (Nat × R)) (k : Nat) :=
  sumOver C ws fun t => readShareMatrix rows C.zero t.1 k

def lookup (rows : ShareMatrix R) : Shares R :=
  fun j => readShareMatrix rows C.zero (ticketIndex j)

private theorem column_eq (rows : ShareMatrix R) (d : Nat) (f : List Bool → R) (k : Nat) :
    column C rows (weights d f) k =
      sumOver C (leafIndices d) fun j => C.mul (f j) (lookup C rows j k) := by
  simp only [column, weights, sumOver, List.foldr_map, lookup]

private theorem columnSum_eq (rows : ShareMatrix R) (d : Nat) (f : List Bool → R) (k : Nat) :
    columnSum C rows (weights d f) k = voleU C d (lookup C rows) k := by
  simp only [columnSum, weights, voleU, sumOver, List.foldr_map, lookup]

@[noinline] def prepare (row : Nat → Fin n → Array R) (wit : Array R) (root : Fin n) : Prepared n R D :=
  let leaves := dfs P.treeHash P.depth root fun j s cp => (s, Opening.mk cp (P.leafCom j s))
  let rows := buildShareMatrix (wit.size + 1) (leaves.map Prod.fst) row
  let ws := weights P.depth P.tag
  let openings := leaves.map Prod.snd
  let delta := tabulate wit.size fun k => C.add (wit[k]?.getD C.zero) (columnSum C rows ws k)
  ⟨⟨P.hashAll (openings.map (·.hidden)), delta⟩,
    tabulate wit.size (fun k => column C rows ws k), columnSum C rows ws wit.size,
    column C rows ws wit.size, openings.toArray⟩

def answer (c : ProvableCircuit R) (pub wit : Array R) (χ : R)
    (t : Prepared n R D) : Response R :=
  ⟨C.add (batchA0 C c χ t.v) t.vMask, C.add (batchA1 C pub c χ t.v wit) t.uMask⟩

private theorem prepare_spec (wit : Array R) (root : Fin n) :
    let t := prepare C P (materialize P.expand) wit root
    t.commit = commitTree C P wit root ∧
    (∀ c pub χ, answer C c pub wit χ t = respondTree C P c pub wit root χ) ∧
    ∀ j : List Bool, j.length = P.depth →
      t.openings[ticketIndex j]? = some (Opening.mk (punctureAt P.treeHash ⟨root⟩ j)
        (P.leafCom j (evalTicket P.treeHash root j))) := by
  let seed := evalTicket P.treeHash root
  let s := lookup C
    (buildShareMatrix (wit.size+1) ((leafIndices P.depth).map seed) (materialize P.expand))
  have agree (j : List Bool) (hj : j.length = P.depth) (k : Nat) (hk : k ≤ wit.size) :
      s j k = sharesOf P seed j k :=
    matrix_get _ _ seed P.expand C.zero j hj k (Nat.lt_succ_of_le hk)
  simp only [prepare, columnSum_eq, column_eq, dfs_eq, List.map_map, Function.comp_def, commitTree, respondTree,
    memoShares_eq, committedComs]
  refine ⟨?_, ?_, ?_⟩
  · exact congrArg (Commitment.mk _) (respond_congr C #[] ⟨[],0⟩ P.tag P.depth s
      (sharesOf P seed) wit C.zero agree).1
  · intro c pub χ
    exact (respond_congr C pub c P.tag P.depth s (sharesOf P seed) wit χ agree).2
  · intro j hj
    rw [List.getElem?_toArray, List.getElem?_map, leafAt j _ hj]
    rfl

variable (fs : Challenger R D)

def finishTrees (c : ProvableCircuit R) (pub wit : Array R) (trees : List (Prepared n R D)) :
    List (TreeProof n R D) :=
  let commits := trees.map (·.commit)
  let χ := fs.batch c pub commits
  let ready := trees.map fun t => (t, answer C c pub wit χ t)
  let responses := ready.map Prod.snd
  (openAll P.depth (fs.pick c pub commits responses)
    (fun t i => t.1.openings[ticketIndex i]?.map (TreeProof.mk t.1.commit t.2)) 0 ready).filterMap id

def proveFast (c : ProvableCircuit R) (pub wit : Array R) (roots : List (Fin n)) :
    List (TreeProof n R D) :=
  let trees := roots.map (prepare C P (materialize P.expand) wit)
  finishTrees C P fs c pub wit trees

private theorem openPrepared {β γ : Type} (d : Nat) (pick : Nat → Nat) (f : α → β)
    (mk : β → List Bool → Option γ) (spec : α → List Bool → γ)
    (h : ∀ a i, i.length = d → mk (f a) i = some (spec a i)) (t : Nat) (xs : List α) :
    (openAll d pick mk t (xs.map f)).filterMap id = openAll d pick spec t xs := by
  induction xs generalizing t with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons, openAll, openAll, h x _ (toIndex_length _ _), List.filterMap_cons]
    simp only [id_eq, ih]

theorem proveFast_eq_prove (c : ProvableCircuit R) (pub wit : Array R) (roots : List (Fin n)) :
    proveFast C P fs c pub wit roots = prove C P fs c pub wit roots := by
  have cm (r : Fin n) := (prepare_spec C P wit r).1
  have resp (r : Fin n) := (prepare_spec C P wit r).2.1 c pub
  simp only [proveFast, finishTrees, prove, List.map_map, Function.comp_def, cm, resp]
  apply openPrepared
  intro a i hi
  simp only [(prepare_spec C P wit a).2.2 i hi, Option.map_some, cm]
  rfl

@[csimp] theorem prove_csimp : @prove = @proveFast := by
  funext R C n D P fs c pub wit roots
  exact (proveFast_eq_prove C P fs c pub wit roots).symm

def expandOpen (s : Option (Fin n)) (k : Nat) : R :=
  match s with
  | some seed => P.expand seed k
  | none => C.zero

def openRow (row : Nat → Fin n → Array R) (m : Nat) (s : Option (Fin n)) : Array R :=
  match s with
  | some seed => row m seed
  | none => tabulate m fun _ => C.zero

private theorem openRow_eq :
    openRow C (materialize P.expand) = materialize (expandOpen C P) := by
  funext m s
  cases s <;> rfl

def openedCom (hidden : D) (j : List Bool) (s : Option (Fin n)) : D :=
  match s with
  | some seed => P.leafCom j seed
  | none => hidden

def checkMatrix [DecidableEq R] (c : ProvableCircuit R) (pub : Array R)
    (rows : ShareMatrix R) (delta : Array R) (χ Δ : R) (r : Response R) : Bool :=
  let ws := weights P.depth (fun j => C.add Δ (P.tag j))
  let q := tabulate delta.size fun k =>
    C.add (column C rows ws k) (C.mul Δ (delta[k]?.getD C.zero))
  decide (C.add (batchKey C pub c χ Δ q) (column C rows ws delta.size) = C.add r.a (C.mul Δ r.b))

private theorem checkMatrix_eq [DecidableEq R] (c : ProvableCircuit R) (pub : Array R)
    (rows : ShareMatrix R) (delta : Array R) (χ Δ : R) (r : Response R) :
    checkMatrix C P c pub rows delta χ Δ r =
      checks C pub c P.tag P.depth (lookup C rows) delta χ Δ r := by
  simp only [checkMatrix, column_eq, checks, keys, voleQ]
  rfl

@[noinline] def checkPrepared (row : Nat → Fin n → Array R) [DecidableEq R] [DecidableEq D] (c : ProvableCircuit R)
    (pub : Array R) (χ : R) (i : List Bool) (t : TreeProof n R D) : Bool :=
  decide (i.length = P.depth) && decide (t.opening.coPath.map Prod.fst = i) &&
    (let seeds := dfsOpen P.treeHash t.opening.coPath
     decide (P.hashAll (List.zipWith (openedCom P t.opening.hidden) (leafIndices P.depth) seeds)
         = t.commit.root) &&
       (let rows := buildShareMatrix (t.commit.delta.size+1) seeds (openRow C row)
        checkMatrix C P c pub rows
          t.commit.delta χ (P.tag i) t.response))

private theorem zip_map_self {β γ : Type} (f : α → β → γ) (xs : List α) (g : α → β) :
    List.zipWith f xs (xs.map g) = xs.map fun x => f x (g x) := by
  induction xs <;> simp_all

private theorem checkPrepared_eq [DecidableEq R] [DecidableEq D] (c : ProvableCircuit R)
    (pub : Array R) (χ : R) (i : List Bool) (t : TreeProof n R D) :
    checkPrepared C P (materialize P.expand) c pub χ i t = acceptsTree C P c pub χ i t := by
  by_cases hi : i.length = P.depth
  · by_cases hb : t.opening.coPath.map Prod.fst = i
    · have len : t.opening.coPath.length = P.depth := by rw [← hi, ← hb, List.length_map]
      let seed := evalAtCoPath P.treeHash t.opening.coPath
      let m := t.commit.delta.size
      let s := lookup C
        (buildShareMatrix (m+1) ((leafIndices P.depth).map seed) (materialize (expandOpen C P)))
      have q (k : Nat) (hk : k ≤ m) :
          voleQ C P.tag P.depth s (P.tag i) k =
          voleQ C P.tag P.depth (openedShares C P t.opening.coPath) (P.tag i) k := by
        apply sumOver_congr
        intro j hj
        exact congrArg (C.mul _) (matrix_get _ _ seed (expandOpen C P) C.zero j
          ((mem_leafIndices _ _).mp hj) k (Nat.lt_succ_of_le hk))
      have ks : keys C P.tag P.depth s (P.tag i) t.commit.delta =
          keys C P.tag P.depth (openedShares C P t.opening.coPath) (P.tag i) t.commit.delta :=
        tabulate_congr _ _ _ fun k hk => congrArg (fun x => C.add x _) (q k (Nat.le_of_lt hk))
      simp only [checkPrepared, openRow_eq, checkMatrix_eq, acceptsTree, hi, hb, dfsOpen_eq, len, zip_map_self, memoShares_eq,
        decide_true, Bool.true_and]
      congr 1
      unfold checks
      rw [ks, q _ (Nat.le_refl m)]
    · simp [checkPrepared, acceptsTree, hb]
  · simp [checkPrepared, acceptsTree, hi]

def verifyRows (bind : List (Commitment R D) → Challenger R D) (row : Nat → Fin n → Array R)
    [DecidableEq R] [DecidableEq D] (c : ProvableCircuit R) (pub : Array R)
    (π : List (TreeProof n R D)) : Bool :=
  decide (1 ≤ P.depth ∧ P.depth ≤ 16 ∧ π.length = P.reps) &&
    (let commits := π.map (·.commit)
     let bound := bind commits
     acceptsAll P.depth (bound.pick c pub commits (π.map (·.response)))
       (checkPrepared C P row c pub (bound.batch c pub commits)) 0 π)

def verifyFast [DecidableEq R] [DecidableEq D] (c : ProvableCircuit R) (pub : Array R)
    (π : List (TreeProof n R D)) : Bool :=
  verifyRows C P (fun _ => fs) (materialize P.expand) c pub π

theorem verifyFast_eq_verify [DecidableEq R] [DecidableEq D] (c : ProvableCircuit R)
    (pub : Array R) (π : List (TreeProof n R D)) :
    verifyFast C P fs c pub π = verify C P fs c pub π := by
  have h (χ : R) : checkPrepared C P (materialize P.expand) c pub χ = acceptsTree C P c pub χ :=
    funext fun i => funext fun t => checkPrepared_eq C P c pub χ i t
  simp only [verifyFast, verifyRows, verify, h]

@[csimp] theorem verify_csimp : @verify = @verifyFast := by
  funext R C n D P fs instR instD c pub π
  exact (verifyFast_eq_verify C P fs c pub π).symm

end Materialized

/-! ## Keccak parameters -/

namespace Keccak

/-- Seeds are 128 bits. -/
abbrev seedCard : Nat := 2 ^ 128

def seedWords (s : Fin seedCard) : List UInt64 :=
  [UInt64.ofNat (s.val % 2 ^ 64), UInt64.ofNat (s.val / 2 ^ 64)]

def toSeed (x : Digest384) : Fin seedCard :=
  ⟨(x.w0.toNat + 2 ^ 64 * x.w1.toNat) % 2 ^ 128, Nat.mod_lt _ (Nat.two_pow_pos 128)⟩

def treeHash : TicketHash seedCard := fun p =>
  toSeed (Aurora.Exec.CircuitFS.step default 0x564f4c4501
    (UInt64.ofNat p.2.val :: seedWords p.1))

def expand (s : Fin seedCard) (k : Nat) : GF192Word :=
  Aurora.Exec.CircuitFS.sample
    (Aurora.Exec.CircuitFS.step default 0x564f4c4502 (UInt64.ofNat k :: seedWords s))

/-- The expansion frame always fits in one rate block. Fill its lanes
directly, including both squeeze markers, before calling the same permutation. -/
def expandWords (lo hi : UInt64) (k : Nat) : GF192Word :=
  let out := Aurora.Prelude.keccakF1600
    { Aurora.Prelude.zeroKState with
      a00 := 0x324653525541, a01 := 0x564f4c4502, a02 := 3, a09 := UInt64.ofNat k,
      a10 := lo, a11 := hi,
      a12 := 6, a17 := 6 }
  ⟨out.a00, out.a01, out.a02⟩

def expandFast (s : Fin seedCard) (k : Nat) : GF192Word :=
  expandWords (UInt64.ofNat (s.val % 2^64)) (UInt64.ofNat (s.val / 2^64)) k

/-- Convert the seed to machine words once for the entire share row. -/
@[noinline] def expandRow (m : Nat) (s : Fin seedCard) : Array GF192Word :=
  let lo := UInt64.ofNat (s.val % 2^64)
  let hi := UInt64.ofNat (s.val / 2^64)
  tabulate m (expandWords lo hi)

open Aurora.Exec.KeccakDuplexMerkle Aurora.Prelude in
set_option maxRecDepth 4096 in
@[csimp] theorem expand_csimp : expand = expandFast := by
  funext s k
  let frame := [0x324653525541,0x564f4c4502,3,0,0,0,0,0,0,UInt64.ofNat k,
    UInt64.ofNat (s.val % 2^64),UInt64.ofNat (s.val / 2^64)]
  have input : execDuplexAbsorbList execDuplexInit frame =
      ⟨{ zeroKState with
        a00 := 0x324653525541, a01 := 0x564f4c4502, a02 := 3,
        a09 := 0 ^^^ UInt64.ofNat k, a10 := 0 ^^^ UInt64.ofNat (s.val % 2^64),
        a11 := 0 ^^^ UInt64.ofNat (s.val / 2^64) }, 12⟩ := by rfl
  let get := fun d : ExecDuplex =>
    let out := (execDuplexSqueezeBlock d).st
    GF192Word.mk out.a00 out.a01 out.a02
  change get (execDuplexAbsorbList execDuplexInit frame) = _
  rw [input, UInt64.zero_xor, UInt64.zero_xor, UInt64.zero_xor]
  simp only [get, execDuplexSqueezeBlock, framed, xorRateLaneK, zeroKState,
    UInt64.zero_xor, expandFast, expandWords, Aurora.Proof.QromDuplex.squeezePadTag]

def leafCom (i : List Bool) (s : Fin seedCard) : Digest384 :=
  Aurora.Exec.CircuitFS.step default 0x564f4c4503
    (UInt64.ofNat i.length :: UInt64.ofNat (ticketIndex i) :: seedWords s)

def hashAll (xs : List Digest384) : Digest384 :=
  Aurora.Exec.CircuitFS.step default 0x564f4c4504 (xs.flatMap Aurora.Exec.CircuitFS.words)

def params (depth reps : Nat) : Params seedCard GF192Word Digest384 :=
  ⟨depth, reps, treeHash, expand, leafCom, hashAll, tagWord⟩

theorem expandRow_eq (d r : Nat) : expandRow = materialize (params d r).expand := by
  change expandRow = materialize expand
  rw [expand_csimp]
  rfl

def fieldWords (x : GF192Word) : List UInt64 := [x.w0, x.w1, x.w2]

def termWords (ts : List (Nat × GF192Word)) : List UInt64 :=
  UInt64.ofNat ts.length :: ts.flatMap fun t => UInt64.ofNat t.1 :: fieldWords t.2

def affineWords (a : SparseAffine GF192Word) : List UInt64 :=
  fieldWords a.offset ++ termWords a.inputs ++ termWords a.wires

def circuitWords (c : ProvableCircuit GF192Word) : List UInt64 :=
  UInt64.ofNat c.numInputs :: UInt64.ofNat c.rows.length ::
    c.rows.flatMap fun g => affineWords g.left ++ affineWords g.right ++ affineWords g.out

def arrayWords (xs : Array GF192Word) : List UInt64 :=
  UInt64.ofNat xs.size :: xs.toList.flatMap fieldWords

/-- Parameters, circuit and public inputs, each list preceded by its length. -/
def statementDigest (depth reps : Nat) (c : ProvableCircuit GF192Word) (pub : Array GF192Word) :
    Digest384 :=
  Aurora.Exec.CircuitFS.step default 0x564f4c4505
    (UInt64.ofNat depth :: UInt64.ofNat reps :: (circuitWords c ++ arrayWords pub))

def commitWords (m : Commitment GF192Word Digest384) : List UInt64 :=
  Aurora.Exec.CircuitFS.words m.root ++ arrayWords m.delta

def firstDigest (depth reps : Nat) (c : ProvableCircuit GF192Word) (pub : Array GF192Word)
    (commits : List (Commitment GF192Word Digest384)) : Digest384 :=
  Aurora.Exec.CircuitFS.step (statementDigest depth reps c pub) 0x564f4c4506
    (UInt64.ofNat commits.length :: commits.flatMap commitWords)

/-- The leaf of tree `t` is drawn from the statement, every first message
and every response. -/
def challenger (depth reps : Nat) : Challenger GF192Word Digest384 where
  batch c pub commits := Aurora.Exec.CircuitFS.sample (firstDigest depth reps c pub commits)
  pick c pub commits responses t :=
    (Aurora.Exec.CircuitFS.step (firstDigest depth reps c pub commits) 0x564f4c4507
      (UInt64.ofNat t :: responses.flatMap fun r => fieldWords r.a ++ fieldWords r.b)).w0.toNat

end Keccak

/-! ## The routed backend -/

open Aurora.Proof.FoldCore (DispatchPolicy routeProofBackend)

/-- A small hidden workload outside the lattice route is sent here. -/
theorem route_small_hid (pol : DispatchPolicy) (hid : pol.secrecy = .hid)
    (direct : pol.isLatticeEligible = false)
    (small : pol.statementLog2Size ≤ pol.voleMaxLog2Size) :
    (routeProofBackend pol).family = .voleInTheHead ∧
    (routeProofBackend pol).extractor = .straightLineVole ∧
    (routeProofBackend pol).assumption = .voleSymmetric pol.tierRbrBits ∧
    (routeProofBackend pol).tierRbrBits = pol.tierRbrBits := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [routeProofBackend, direct, hid, small]

/-- What the backend asks of a policy and a circuit. One tree leaves two
bad leaves in `2^depth`, so `t` bits need `t ≤ reps * (depth - 1)`. Fewer
than `10^4` rows keep the batching error below `2^-(192 - 14)`. -/
def admissible (pol : DispatchPolicy) (depth reps : Nat) (c : ProvableCircuit GF192Word) : Bool :=
  decide ((routeProofBackend pol).family = .voleInTheHead) && decide (pol.secrecy = .hid) &&
  decide (1 ≤ depth ∧ depth ≤ 16) &&
  decide ((routeProofBackend pol).tierRbrBits ≤ reps * (depth - 1)) &&
  decide ((routeProofBackend pol).tierRbrBits + 14 ≤ 192) &&
  decide (c.rows.length < 10 ^ 4)

abbrev KeccakProof := List (TreeProof Keccak.seedCard GF192Word Digest384)

def routedProve (pol : DispatchPolicy) (depth reps : Nat) (c : ProvableCircuit GF192Word)
    (pub wit : Array GF192Word) (roots : List (Fin Keccak.seedCard)) : Option KeccakProof :=
  if admissible pol depth reps c = true ∧ wit.size < 10 ^ 4 ∧ roots.length = reps then
    some (prove gf192RingModel (Keccak.params depth reps) (Keccak.challenger depth reps)
      c pub wit roots)
  else none

def routedVerify (pol : DispatchPolicy) (depth reps : Nat) (c : ProvableCircuit GF192Word)
    (pub : Array GF192Word) (π : KeccakProof) : Bool :=
  admissible pol depth reps c && π.all (fun t => decide (t.commit.delta.size < 10 ^ 4)) &&
    verify gf192RingModel (Keccak.params depth reps) (Keccak.challenger depth reps) c pub π

/-! The routed instance has two additional opportunities for sharing.
The statement and first messages form one digest for all leaf draws.
Tree tags lie in the low binary subfield. Only the public left operand
of a scaling operation determines the length of the scalar loop. -/

namespace Keccak

open Aurora.Exec.FieldsSoA

def publicMul (a b : GF192Word) : GF192Word :=
  if a.w1 = 0 ∧ a.w2 = 0 then
    ⟨reducedProductLoop true 64 a.w0 b.w0 0 0 0,
     reducedProductLoop true 64 a.w0 b.w1 0 0 0,
     reducedProductLoop true 64 a.w0 b.w2 0 0 0⟩
  else (Aurora.Exec.GF192Wide.mul a b).reduce

theorem publicMul_eq : publicMul = gf192RingModel.mul := by
  funext a b
  obtain ⟨x,y,z⟩ := a
  unfold publicMul
  split
  · rename_i h
    change y = 0 ∧ z = 0 at h
    obtain ⟨rfl,rfl⟩ := h
    have scale : gf192ScaleGF64Exec x b = gf192MulExec ⟨x,0,0⟩ b := by
      apply gf192_eq_of_toSyntax
      rw [gf192ScaleGF64Exec_eq_syntax, gf192MulExec_eq_syntax]
      rfl
    exact Eq.trans (by simp only [gf192ScaleGF64Exec, gf64MulExec, clmul64,
      reducedProductLoop_correct]) scale
  · exact Aurora.Exec.GF192Wide.reduce_mul _ _

def withProduct (C : CommRingModel GF192Word) (m : GF192Word → GF192Word → GF192Word)
    (eq : m = C.mul) : CommRingModel GF192Word :=
  { C with
    mul := m
    mul_assoc := by rw [eq]; exact C.mul_assoc
    mul_comm := by rw [eq]; exact C.mul_comm
    one_mul := by rw [eq]; exact C.one_mul
    mul_one := by rw [eq]; exact C.mul_one
    zero_mul := by rw [eq]; exact C.zero_mul
    mul_zero := by rw [eq]; exact C.mul_zero
    left_distrib := by rw [eq]; exact C.left_distrib
    right_distrib := by rw [eq]; exact C.right_distrib }

def publicFactors := withProduct gf192RingModel publicMul publicMul_eq

/-- Multiplication of private factors uses the fixed-work straight-line
carryless kernel, including on zero and one. -/
def privateFactors := withProduct gf192RingModel
  (fun a b => (Aurora.Exec.GF192Wide.mul a b).reduce) (funext fun _ => funext fun _ =>
    Aurora.Exec.GF192Wide.reduce_mul _ _)

theorem factors_eq : publicFactors = gf192RingModel ∧ privateFactors = gf192RingModel := by
  have h (m : GF192Word → GF192Word → GF192Word) (e : m = gf192RingModel.mul) :
      withProduct gf192RingModel m e = gf192RingModel := by subst m; rfl
  exact ⟨h _ _,h _ _⟩

@[noinline] def boundChallenger (depth reps : Nat) (c : ProvableCircuit GF192Word)
    (pub : Array GF192Word) (commits : List (Commitment GF192Word Digest384)) :
    Challenger GF192Word Digest384 :=
  let h := firstDigest depth reps c pub commits
  { batch := fun _ _ _ => Aurora.Exec.CircuitFS.sample h
    pick := fun _ _ _ responses t =>
      (Aurora.Exec.CircuitFS.step h 0x564f4c4507
        (UInt64.ofNat t :: responses.flatMap fun r => fieldWords r.a ++ fieldWords r.b)).w0.toNat }

end Keccak

def routedProveFast (pol : DispatchPolicy) (depth reps : Nat) (c : ProvableCircuit GF192Word)
    (pub wit : Array GF192Word) (roots : List (Fin Keccak.seedCard)) : Option KeccakProof :=
  if admissible pol depth reps c = true ∧ wit.size < 10 ^ 4 ∧ roots.length = reps then
    let trees := roots.map (prepare Keccak.publicFactors (Keccak.params depth reps) Keccak.expandRow wit)
    let fs := Keccak.boundChallenger depth reps c pub (trees.map (·.commit))
    some (finishTrees Keccak.privateFactors (Keccak.params depth reps) fs c pub wit trees)
  else none

@[csimp] theorem routedProve_csimp : routedProve = routedProveFast := by
  funext pol depth reps c pub wit roots
  rw [routedProve, routedProveFast, ← proveFast_eq_prove, Keccak.factors_eq.1, Keccak.factors_eq.2,
    Keccak.expandRow_eq depth reps]
  simp only [proveFast, finishTrees, Keccak.challenger, Keccak.boundChallenger]

def routedVerifyFast (pol : DispatchPolicy) (depth reps : Nat) (c : ProvableCircuit GF192Word)
    (pub : Array GF192Word) (π : KeccakProof) : Bool :=
  admissible pol depth reps c && π.all (fun t => decide (t.commit.delta.size < 10 ^ 4)) &&
    verifyRows Keccak.publicFactors (Keccak.params depth reps)
      (Keccak.boundChallenger depth reps c pub) Keccak.expandRow c pub π

@[csimp] theorem routedVerify_csimp : routedVerify = routedVerifyFast := by
  funext pol depth reps c pub π
  rw [routedVerify, routedVerifyFast, ← verifyFast_eq_verify, Keccak.factors_eq.1,
    Keccak.expandRow_eq depth reps]
  simp only [verifyFast, verifyRows, Keccak.challenger, Keccak.boundChallenger]

/-- A routed proof of a satisfying assignment verifies. -/
theorem routedVerify_routedProve (pol : DispatchPolicy) (depth reps : Nat)
    (c : ProvableCircuit GF192Word) (pub wit : Array GF192Word)
    (roots : List (Fin Keccak.seedCard)) (π : KeccakProof)
    (made : routedProve pol depth reps c pub wit roots = some π)
    (sat : c.evalClear gf192RingModel pub wit = true) :
    routedVerify pol depth reps c pub π = true := by
  unfold routedProve at made
  split at made
  · rename_i h
    cases made
    have shape : 1 ≤ depth ∧ depth ≤ 16 := by
      have adm := h.1
      simp only [admissible, Bool.and_eq_true, decide_eq_true_eq] at adm
      exact adm.1.1.1.2
    rw [routedVerify, Bool.and_eq_true, Bool.and_eq_true]
    refine ⟨⟨h.1, ?_⟩, verify_prove gf192RingModel (Keccak.params depth reps)
      (Keccak.challenger depth reps) gf192_char2 c pub wit roots shape h.2.2 sat⟩
    apply List.all_eq_true.mpr
    intro t ht
    have mem : t.commit ∈ (prove gf192RingModel (Keccak.params depth reps)
        (Keccak.challenger depth reps) c pub wit roots).map (·.commit) :=
      List.mem_map.mpr ⟨t, ht, rfl⟩
    rw [prove_commits] at mem
    obtain ⟨root, _, eq⟩ := List.mem_map.mp mem
    rw [← eq]
    apply decide_eq_true
    change (corrections gf192RingModel _ _ wit).size < 10 ^ 4
    rw [corrections_size]
    exact h.2.1
  · cases made

/-- A routed verification is a verification of this backend at a tier the
number of trees covers. `verify_sound`, `bad_batch_lt` and
`bad_leaves_le_two` then apply with `gf192_cancel` and `tagWord_inj`. -/
theorem routedVerify_sound (pol : DispatchPolicy) (depth reps : Nat)
    (c : ProvableCircuit GF192Word) (pub : Array GF192Word) (π : KeccakProof)
    (ok : routedVerify pol depth reps c pub π = true) :
    (routeProofBackend pol).family = .voleInTheHead ∧ pol.secrecy = .hid ∧
    (routeProofBackend pol).tierRbrBits ≤ reps * (depth - 1) ∧ c.rows.length < 10 ^ 4 ∧
    verify gf192RingModel (Keccak.params depth reps) (Keccak.challenger depth reps)
      c pub π = true := by
  simp only [routedVerify, admissible, Bool.and_eq_true, decide_eq_true_eq] at ok
  exact ⟨ok.1.1.1.1.1.1.1, ok.1.1.1.1.1.1.2, ok.1.1.1.1.2, ok.1.1.2, ok.2⟩

/-- Over the 192-bit field a false assignment has fewer bad batching
challenges than rows, and at most two bad leaves in a tree. -/
theorem gf192_bad_counts (c : ProvableCircuit GF192Word) (pub : Array GF192Word) (d : Nat)
    (cap : d ≤ 192) (s : Shares GF192Word) (delta : Array GF192Word)
    (fails : c.evalClear gf192RingModel pub (opened gf192RingModel d s delta) = false) :
    (∀ xs : List GF192Word, xs.Nodup →
      (∀ χ ∈ xs, batchDefect gf192RingModel pub c χ (opened gf192RingModel d s delta) =
        gf192RingModel.zero) → xs.length < c.rows.length) ∧
    ∀ (χ : GF192Word) (r : Response GF192Word),
      batchDefect gf192RingModel pub c χ (opened gf192RingModel d s delta) ≠ gf192RingModel.zero →
      ∀ is : List (List Bool), is.Nodup → (∀ i ∈ is, i.length = d) →
        (∀ i ∈ is, horner gf192RingModel (tagWord i)
          (residual gf192RingModel pub c tagWord d s delta χ r) = gf192RingModel.zero) →
        is.length ≤ 2 :=
  ⟨fun xs nd roots => bad_batch_lt gf192RingModel gf192_char2 gf192_cancel c pub _ fails xs nd roots,
   fun χ r nonzero is nd len roots => bad_leaves_le_two gf192RingModel gf192_cancel c pub tagWord d
     (tagWord_inj d cap) s delta χ r nonzero is nd len roots⟩

/-! ## A capability mini-book -/

namespace Example

open Aurora.Proof.FoldCore (DispatchPolicy)

def one : GF192Word := gf192RingModel.one
def zero : GF192Word := gf192RingModel.zero

def wire (i : Nat) : SparseAffine GF192Word := { offset := zero, wires := [(i, one)] }
def wirePlusOne (i : Nat) : SparseAffine GF192Word := { offset := one, wires := [(i, one)] }
def input (i : Nat) : SparseAffine GF192Word := { offset := zero, inputs := [(i, one)] }
def const (x : GF192Word) : SparseAffine GF192Word := { offset := x }

/-- Wires: key, read bit, write bit, key squared, both bits. Inputs: the
handle `key² + key`, and whether the policy demands write. The holder
shows a key for the handle and rights that include read, and write when
demanded, without showing the key or the bits. -/
def capabilityBook : ProvableCircuit GF192Word :=
  { numInputs := 2
    rows := [
      ⟨wire 0, wire 0, wire 3⟩,
      ⟨{ offset := zero, wires := [(3, one), (0, one)] }, const one, input 0⟩,
      ⟨wire 1, wirePlusOne 1, const zero⟩,
      ⟨wire 2, wirePlusOne 2, const zero⟩,
      ⟨wire 1, wire 2, wire 4⟩,
      ⟨wire 1, const one, const one⟩,
      ⟨input 1, wirePlusOne 2, const zero⟩] }

def key : GF192Word := ⟨0x1f2e3d4c5b6a7988, 0x0123456789abcdef, 0x0fedcba987654321⟩

def bookWitness : Array GF192Word := #[key, one, one, gf192RingModel.mul key key, one]

def bookInputs : Array GF192Word :=
  #[gf192RingModel.add (gf192RingModel.mul key key) key, one]

/-- The write bit is cleared although the policy demands write. -/
def badWitness : Array GF192Word := #[key, one, zero, gf192RingModel.mul key key, zero]

def seeds (reps : Nat) : List (Fin Keccak.seedCard) :=
  (List.range reps).map fun t =>
    Keccak.toSeed (Aurora.Exec.CircuitFS.step default 0x564f4c4508 [UInt64.ofNat t])

/-- Strict straight-line policy at 128 bits. The book has seven rows.
Dispatch uses log₂ size 3, corresponding to a size of eight. -/
def policy : DispatchPolicy :=
  { secrecy := .hid, statementLog2Size := 3, voleMaxLog2Size := 13, clearMaxLog2Size := 0,
    requireStraightLineQrom := true, preferLatticeFold := false,
    preferredHashVariety := .binPcsCwyz26, preferredLatticeVariety := .akitaWhiteout,
    tierRbrBits := 128, hashChallengeBits := 192, latticeChallengeBits := 256,
    latticeRankKappa := 4, latticeNormBound := 1024, latticeModulusQ := 4096,
    hashDigestBits := 384 }

/-- The honest routed case in `checks`. The seven clear equations and the
prover's guards hold for the same inputs, witness and list of roots. -/
private theorem capabilityBook_routed_witness :
    ∃ π, routedProve policy 6 26 capabilityBook bookInputs bookWitness (seeds 26) = some π ∧
      capabilityBook.evalClear gf192RingModel bookInputs bookWitness = true ∧
      routedVerify policy 6 26 capabilityBook bookInputs π = true := by
  have sat : capabilityBook.evalClear gf192RingModel bookInputs bookWitness = true := by
    let C := gf192RingModel
    let cell (x : GF192Word) := C.add (C.mul C.one x) C.zero
    have read (x : GF192Word) : cell x = x := (C.add_zero _).trans (C.one_mul x)
    -- Both bit checks and the write demand evaluate to the same equation.
    have bit : C.mul (cell C.one) (C.add (C.mul C.one C.one) C.one) = C.zero := by
      rw [read, C.one_mul, C.one_mul]
      exact gf192_char2 _
    rw [ProvableCircuit.evalClear_iff_rows]
    simp only [capabilityBook, List.forall_mem_cons, List.not_mem_nil, false_implies,
      implies_true, and_true]
    refine ⟨?_, ?_, bit, bit, ?_, ?_, bit⟩
    · change C.mul (cell key) (cell key) = cell (C.mul key key)
      rw [read, read]
    · change C.mul (C.add (C.mul C.one (C.mul key key)) (cell key)) C.one =
        cell (C.add (C.mul key key) key)
      rw [C.mul_one, C.one_mul, read, read]
    · change C.mul (cell C.one) (cell C.one) = cell C.one
      rw [read, C.one_mul]
    · change C.mul (cell C.one) C.one = C.one
      rw [read, C.one_mul]
  have adm : admissible policy 6 26 capabilityBook = true := by
    have route := route_small_hid policy rfl rfl (by decide)
    simp only [admissible, Bool.and_eq_true, decide_eq_true_eq, route.2.2.2]
    exact ⟨⟨⟨⟨⟨route.1, rfl⟩, by decide⟩, by decide⟩, by decide⟩, by decide⟩
  have ready : admissible policy 6 26 capabilityBook = true ∧
      bookWitness.size < 10 ^ 4 ∧ (seeds 26).length = 26 :=
    ⟨adm, by decide, by simp [seeds]⟩
  obtain ⟨π, made⟩ : ∃ π,
      routedProve policy 6 26 capabilityBook bookInputs bookWitness (seeds 26) = some π := by
    rw [routedProve, ite_eq_left ready]
    exact ⟨_, rfl⟩
  exact ⟨π, made, sat, routedVerify_routedProve policy 6 26 capabilityBook bookInputs
    bookWitness (seeds 26) π made sat⟩

set_option compiler.extract_closed false in
/-- How many of the sixteen leaves of one tree accept a response to the
false assignment: the honest response, and the forged one aimed at two leaves. -/
@[noinline] def runAcceptedLeaves (_u : Unit) : Nat × Nat :=
  let P := Keccak.params 4 1
  let root := Keccak.toSeed default
  let χ : GF192Word := ⟨3, 5, 7⟩
  let honest := fun i => proveTree gf192RingModel P capabilityBook bookInputs badWitness root χ i
  let s := sharesOf P (evalTicket P.treeHash root)
  let aimed := forge gf192RingModel bookInputs capabilityBook tagWord 4 s
    (corrections gf192RingModel 4 s badWitness) χ
    (tagWord [false, true, true, false]) (tagWord [true, false, false, true])
  let count := fun (f : List Bool → TreeProof Keccak.seedCard GF192Word Digest384) =>
    ((leafIndices 4).filter fun i =>
      acceptsTree gf192RingModel P capabilityBook bookInputs χ i (f i)).length
  (count honest, count fun i => { honest i with response := aimed })

set_option compiler.extract_closed false in
@[noinline] def runChecks (u : Unit := ()) : List (String × Bool) :=
  let c := capabilityBook
  let P := Keccak.params 4 3
  let fs := Keccak.challenger 4 3
  let π := prove gf192RingModel P fs c bookInputs bookWitness (seeds 3)
  let ok := fun p => verify gf192RingModel P fs c bookInputs p
  let edit := fun (f : TreeProof Keccak.seedCard GF192Word Digest384 →
      TreeProof Keccak.seedCard GF192Word Digest384) =>
    match π with
    | t :: rest => f t :: rest
    | [] => []
  [("VOLE in the head: a routed 128-bit proof of the capability mini-book verifies",
      match routedProve policy 6 26 c bookInputs bookWitness (seeds 26) with
      | some p => routedVerify policy 6 26 c bookInputs p
      | none => false),
   ("VOLE in the head: three depth-4 trees are refused at the 128-bit tier",
      (routedProve policy 4 3 c bookInputs bookWitness (seeds 3)).isNone &&
        !routedVerify policy 4 3 c bookInputs π),
   ("VOLE in the head: the honest proof verifies",
      c.evalClear gf192RingModel bookInputs bookWitness && ok π),
   ("VOLE in the head: a proof from a false assignment is rejected",
      !c.evalClear gf192RingModel bookInputs badWitness &&
        !ok (prove gf192RingModel P fs c bookInputs badWitness (seeds 3))),
   ("VOLE in the head: a changed co-path sibling is rejected",
      !ok (edit fun t => { t with opening := { t.opening with
        coPath := match t.opening.coPath with
          | (b, _) :: rest => (b, Keccak.toSeed default) :: rest
          | [] => [] } })),
   ("VOLE in the head: a changed wire correction is rejected",
      !ok (edit fun t => { t with commit := { t.commit with
        delta := t.commit.delta.modify 0 (gf192RingModel.add one) } })),
   ("VOLE in the head: a changed cross term is rejected",
      !ok (edit fun t => { t with response := { t.response with
        b := gf192RingModel.add t.response.b one } })),
   ("VOLE in the head: a false assignment passes at one leaf, a forged response at two",
      runAcceptedLeaves u == (1, 2))]

@[macro_inline] def checks : List (String × Bool) := runChecks ()
@[macro_inline] def acceptedLeaves : Nat × Nat := runAcceptedLeaves ()

end Example

end Aurora.Proof.VoleInTheHead
end
