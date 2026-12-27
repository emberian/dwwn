module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.JudgeSpec
public import Aurora.Exec.CatgradGate
import all Aurora.Exec.CatgradGate
public import Aurora.Target.TwoStratumReceiver

/-!
# Algebraic meanings of AURM endpoints

The v2 conversion kernel proves word identities. This interpretation also checks the
meaning of the *same* two ABTs in the selected ring. Arbitrary polynomial identities
modulo 2^64 do not transfer to other rings. Normalize tagged scalar expressions using the selected carrier for every coefficient
operation. The row-major pullback also has an independent semantic proof.
-/

set_option backward.match.sparseCases false
public section

namespace Aurora.Rewrite.AurmCertEmit

open Aurora.Core Aurora.Core.Syntax Aurora.Core.ABT Aurora.Core.Judge
open Aurora.Prelude Aurora.Exec.OpenHypergraph

/-- The low ternary digit of a variable identifies its public regime. Literals
carry the full unsigned representative, including every binary basis bit. -/
structure ScalarCodec (R : Type) where
  ring : CommRingModel R
  tag : Fin 3
  encode : R → UInt64
  decode : UInt64 → R
  roundtrip : ∀ x, decode (encode x) = x
  /-- Only the actual word model can select the kernel conversion tape. -/
  word : tag.val = 2 → HEq ring Aurora.Target.Receiver.u64RingModel ∧ HEq decode (id : UInt64 → UInt64)

namespace ScalarCodec

@[expose] def gf2_64 : ScalarCodec GF2_64 :=
  ⟨GF2_64.ringModel, 0, fun x => UInt64.ofBitVec x.val, fun x => ⟨x.toBitVec⟩, fun _ => rfl, by intro h; cases h⟩

@[expose] def fp61 : ScalarCodec Fp61 :=
  ⟨Fp61.ringModel, 1, fun x => UInt64.ofNat x.val, fun x => Fp61.ofNat x.toNat, by
    rintro ⟨x, hx⟩
    have h : (UInt64.ofNat x).toNat = x :=
      UInt64.toNat_ofNat_of_lt' (Nat.lt_trans hx (by decide))
    simp only [h, Fp61.ofNat, ModRing.ofNat, Nat.mod_eq_of_lt hx], by intro h; cases h⟩

@[expose] def prim64 : ScalarCodec UInt64 :=
  ⟨Aurora.Target.Receiver.u64RingModel, 2, id, id, fun _ => rfl, fun _ => ⟨HEq.rfl, HEq.rfl⟩⟩

variable {R : Type} (s : ScalarCodec R)

@[expose] def slot (i : Nat) : Nat := 3 * i + s.tag.val

/-- Interpret each operator on its evaluated spine. Keeping the operator
case independent of the dependent index allows ordinary equation lemmas
for the structural traversal. -/
@[expose] def readOp : KernelOp → List (Option R) → Option R
  | .Prim64 (.lit w), [] => some (s.decode w)
  | .Prim64 (.bin .add), [a, b] => do return s.ring.add (← a) (← b)
  | .Prim64 (.bin .mul), [a, b] => do return s.ring.mul (← a) (← b)
  | _, _ => none

mutual
  /-- Reject unsupported syntax and variables tagged for a different regime. -/
  @[expose] def readRing (ρ : Nat → R) : ABT → Option R
    | .bvar i => if i % 3 = s.tag.val then some (ρ (i / 3)) else none
    | .node op kids => s.readOp op (readOperands ρ kids)

  @[expose] def readOperands (ρ : Nat → R) : {ks : List Nat} → ScopedKids ks → List (Option R)
    | _, .nil => []
    | _, .cons _ a rest => readRing ρ a :: readOperands ρ rest
end

@[expose] def lit (x : R) : ABT := mkPrimLit (s.encode x)
@[expose] def input (i : Nat) : ABT := .bvar (s.slot i)

theorem read_input (ρ : Nat → R) (i : Nat) :
    s.readRing ρ (s.input i) = some (ρ i) := by
  have hi := s.tag.isLt
  have tag : (3 * i + s.tag.val) % 3 = s.tag.val := by omega
  have idx : (3 * i + s.tag.val) / 3 = i := by omega
  change (if (3 * i + s.tag.val) % 3 = s.tag.val then
    some (ρ ((3 * i + s.tag.val) / 3)) else none) = _
  rw [ite_eq_left tag, idx]

theorem read_lit (ρ : Nat → R) (x : R) :
    s.readRing ρ (s.lit x) = some x := by
  exact congrArg some (s.roundtrip x)

theorem read_mul {ρ : Nat → R} {a b : ABT} {x y : R}
    (ha : s.readRing ρ a = some x) (hb : s.readRing ρ b = some y) :
    s.readRing ρ (mkPrimBin .mul a b) = some (s.ring.mul x y) := by
  change (do return s.ring.mul (← s.readRing ρ a) (← s.readRing ρ b)) = (some _ : Option R)
  rw [ha, hb]
  rfl

theorem read_add {ρ : Nat → R} {a b : ABT} {x y : R}
    (ha : s.readRing ρ a = some x) (hb : s.readRing ρ b = some y) :
    s.readRing ρ (mkPrimBin .add a b) = some (s.ring.add x y) := by
  change (do return s.ring.add (← s.readRing ρ a) (← s.readRing ρ b)) = (some _ : Option R)
  rw [ha, hb]
  rfl

/-- Factor a common coefficient from two independently addressed inputs. -/
@[expose] def factor (c : R) (i j : Nat) : ABT × ABT :=
  let mul := mkPrimBin .mul (s.lit c)
  let x := s.input i
  let y := s.input j
  (mkPrimBin .add (mul x) (mul y), mul (mkPrimBin .add x y))

theorem factor_sound (c : R) (i j : Nat) (ρ : Nat → R) :
    let value := s.ring.mul c (s.ring.add (ρ i) (ρ j))
    s.readRing ρ (s.factor c i j).1 = some value ∧
    s.readRing ρ (s.factor c i j).2 = some value := by
  have hc := s.read_lit ρ c
  have hi := s.read_input ρ i
  have hj := s.read_input ρ j
  intro value
  constructor
  · unfold value
    rw [s.ring.left_distrib]
    exact s.read_add (s.read_mul hc hi) (s.read_mul hc hj)
  · exact s.read_mul hc (s.read_add hi hj)

@[expose] def sum (is : List Nat) (f : Nat → ABT) : ABT :=
  (is.map f).foldr (mkPrimBin .add) (s.lit s.ring.zero)

private theorem read_sum (ρ : Nat → R) (is : List Nat) {f : Nat → ABT} {g : Nat → R}
    (h : ∀ i ∈ is, s.readRing ρ (f i) = some (g i)) :
    s.readRing ρ (s.sum is f) = some (portSum s.ring is g) := by
  induction is with
  | nil => exact s.read_lit ρ _
  | cons i is ih =>
    exact s.read_add (h i List.mem_cons_self)
      (ih (fun j hj => h j (List.mem_cons_of_mem _ hj)))

/-- Generate one complete row. The matrix in the reverse pass is the
same transposed payload used by the executable hypergraph gate. -/
@[expose] def row (cols : Nat) (w : Array R) (i base : Nat) : ABT :=
  s.sum (List.range cols) fun j =>
    mkPrimBin .mul (s.lit (w.getD (i * cols + j) s.ring.zero)) (s.input (base + j))

@[expose] def pairings (rows cols : Nat) (w : Array R) : ABT × ABT :=
  let wt := transposeWeights s.ring rows cols w
  (s.sum (List.range rows) fun i =>
    mkPrimBin .mul (s.input (cols + i)) (s.row cols w i 0),
   s.sum (List.range cols) fun j =>
    mkPrimBin .mul (s.row rows wt j cols) (s.input (0 + j)))

/-- Tabulate the tangent followed by the cotangent from the open environment. -/
@[expose] def ports (ρ : Nat → R) (base n : Nat) : List R :=
  (List.range n).map fun i => ρ (base + i)

private theorem read_port (ρ : Nat → R) (base n j : Nat) (hj : j ∈ List.range n) :
    (ports ρ base n).toArray.getD j s.ring.zero = ρ (base + j) := by
  have h : j < (ports ρ base n).toArray.size := by
    rw [List.size_toArray, ports, List.length_map, List.length_range]
    exact List.mem_range.mp hj
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h, Option.getD_some,
    List.getElem_toArray]
  simp only [ports, List.getElem_map, List.getElem_range]

private theorem read_row (ρ : Nat → R) (rows cols : Nat) (w : Array R)
    (i base : Nat) (hi : i < rows) :
    s.readRing ρ (s.row cols w i base) = some
      ((hgMatVec s.ring rows cols w (ports ρ base cols)).toArray.getD i s.ring.zero) := by
  rw [hgMatVec_getD s.ring _ _ _ _ hi]
  apply s.read_sum
  intro j hj
  rw [s.read_port ρ base cols j hj]
  exact s.read_mul (s.read_lit _ _) (s.read_input _ _)

/-- Both decoded endpoints denote the same pairing for every assignment.
The proof computes the reverse value by the actual OpenHypergraph pullback. -/
theorem pairings_sound (rows cols : Nat) (w : Array R) (ρ : Nat → R) :
    let dx := ports ρ 0 cols
    let q := ports ρ cols rows
    let op := DiffHgOp.matVec rows cols w
    let fwd := hgDot s.ring q (gate s.ring op dx)
    let rev := hgDot s.ring (pullGate s.ring op [] q) dx
    s.readRing ρ (s.pairings rows cols w).1 = some fwd ∧
    s.readRing ρ (s.pairings rows cols w).2 = some rev ∧ fwd = rev := by
  intro dx q op fwd rev
  have hd : dx.length = cols := by simp only [dx, ports, List.length_map, List.length_range]
  have hq : q.length = rows := by simp only [q, ports, List.length_map, List.length_range]
  refine ⟨?_, ?_, hgMatVec_duality s.ring rows cols w dx q hd hq⟩
  · unfold fwd
    rw [hgDot_range s.ring _ _ rows hq (gate_length s.ring op dx)]
    apply s.read_sum
    intro i hi
    rw [s.read_port ρ cols rows i hi]
    exact s.read_mul (s.read_input _ _) (s.read_row ρ rows cols w i 0 (List.mem_range.mp hi))
  · unfold rev
    let wt := transposeWeights s.ring rows cols w
    have hr : (pullGate s.ring op [] q).length = cols :=
      gate_length s.ring (.matVec cols rows wt) q
    rw [hgDot_range s.ring _ _ cols hr hd]
    apply s.read_sum
    intro j hj
    rw [s.read_port ρ 0 cols j hj]
    exact s.read_mul (s.read_row ρ cols rows wt j cols (List.mem_range.mp hj)) (s.read_input _ _)


/-! ### Sparse polynomials over the selected carrier

The coefficient of a monomial is always a carrier value. Equality of
coefficients uses the codec's left inverse. In particular there is no
conversion from a word-ring coefficient after collecting like terms. -/

abbrev Poly (α : Type) := List (List Nat × α)

@[expose] def coeffEq (x y : R) := s.encode x == s.encode y

theorem coeffEq_spec (x y : R) : s.coeffEq x y = true ↔ x = y := by
  rw [coeffEq, beq_iff_eq]
  exact ⟨fun h => (s.roundtrip x).symm.trans ((congrArg s.decode h).trans (s.roundtrip y)),
    congrArg s.encode⟩

@[expose] def insert (s : ScalarCodec R) (m : List Nat) (c : R) : Poly R → Poly R
  | [] => if s.coeffEq c s.ring.zero then [] else [(m,c)]
  | (n,d) :: p =>
    if m = n then
      let e := s.ring.add c d
      if s.coeffEq e s.ring.zero then p else (m,e) :: p
    else if m.lex n then
      if s.coeffEq c s.ring.zero then (n,d) :: p else (m,c) :: (n,d) :: p
    else (n,d) :: s.insert m c p

@[expose] def plus (s : ScalarCodec R) : Poly R → Poly R → Poly R
  | [], q => q
  | (m,c) :: p, q => s.insert m c (s.plus p q)

@[expose] def timesMono (s : ScalarCodec R) (m : List Nat) (c : R) : Poly R → Poly R
  | [] => []
  | (n,d) :: p => s.insert ((m ++ n).mergeSort Nat.ble) (s.ring.mul c d) (s.timesMono m c p)

@[expose] def times (s : ScalarCodec R) : Poly R → Poly R → Poly R
  | [], _ => []
  | (m,c) :: p, q => s.plus (s.timesMono m c q) (s.times p q)

@[expose] def product (s : ScalarCodec R) (ρ : Nat → R) : List Nat → R
  | [] => s.ring.one
  | i :: m => s.ring.mul (ρ i) (s.product ρ m)

@[expose] def value (s : ScalarCodec R) (ρ : Nat → R) : Poly R → R
  | [] => s.ring.zero
  | (m,c) :: p => s.ring.add (s.ring.mul c (s.product ρ m)) (s.value ρ p)

private theorem product_perm (ρ : Nat → R) {m n : List Nat} (h : m.Perm n) :
    s.product ρ m = s.product ρ n := by
  induction h with
  | nil => rfl
  | cons i _ ih => exact congrArg (s.ring.mul (ρ i)) ih
  | swap i j m =>
    rw [product, product, product, product, ← s.ring.mul_assoc, s.ring.mul_comm (ρ j),
        s.ring.mul_assoc]
  | trans _ _ ih jk => exact ih.trans jk

private theorem product_append (ρ : Nat → R) (m n : List Nat) :
    s.product ρ (m ++ n) = s.ring.mul (s.product ρ m) (s.product ρ n) := by
  induction m with
  | nil => exact (s.ring.one_mul _).symm
  | cons i m ih => rw [List.cons_append, product, ih, product, s.ring.mul_assoc]

private theorem value_insert (ρ : Nat → R) (m : List Nat) (c : R) (p : Poly R) :
    s.value ρ (s.insert m c p) = s.ring.add (s.ring.mul c (s.product ρ m)) (s.value ρ p) := by
  induction p with
  | nil =>
    rw [insert]
    split
    · next h => rw [(s.coeffEq_spec _ _).mp h, s.ring.zero_mul, s.ring.zero_add]
    · rfl
  | cons term p ih =>
    obtain ⟨n,d⟩ := term
    rw [insert, value]
    split
    · next h =>
      subst n
      rw [← s.ring.add_assoc, ← s.ring.right_distrib]
      dsimp only
      split
      · next h => rw [(s.coeffEq_spec _ _).mp h, s.ring.zero_mul, s.ring.zero_add]
      · rfl
    · split
      · split
        · next h => rw [(s.coeffEq_spec _ _).mp h, s.ring.zero_mul, s.ring.zero_add]; rfl
        · rfl
      · rw [value, ih, ← s.ring.add_assoc, s.ring.add_comm (s.ring.mul d _), s.ring.add_assoc]

private theorem value_plus (ρ : Nat → R) (p q : Poly R) :
    s.value ρ (s.plus p q) = s.ring.add (s.value ρ p) (s.value ρ q) := by
  induction p with
  | nil => exact (s.ring.zero_add _).symm
  | cons term p ih =>
    obtain ⟨m,c⟩ := term
    rw [plus, value_insert, ih, value, s.ring.add_assoc]

private theorem value_timesMono (ρ : Nat → R) (m : List Nat) (c : R) (p : Poly R) :
    s.value ρ (s.timesMono m c p) =
      s.ring.mul (s.ring.mul c (s.product ρ m)) (s.value ρ p) := by
  induction p with
  | nil => exact (s.ring.mul_zero _).symm
  | cons term p ih =>
    obtain ⟨n,d⟩ := term
    rw [timesMono, value_insert, ih, value, s.ring.left_distrib,
      product_perm s ρ (List.mergeSort_perm _ _), product_append, s.ring.mul_four_interchange]

private theorem value_times (ρ : Nat → R) (p q : Poly R) :
    s.value ρ (s.times p q) = s.ring.mul (s.value ρ p) (s.value ρ q) := by
  induction p with
  | nil => exact (s.ring.zero_mul _).symm
  | cons term p ih =>
    obtain ⟨m,c⟩ := term
    rw [times, value_plus, value_timesMono, ih, value, s.ring.right_distrib]

/-- Refuse expansion before materializing a cross product larger than the
chosen budget. Unsupported operators and mixed variable tags fail closed. -/
@[expose] def normalizeOp (limit : Nat) : KernelOp → List (Option (Poly R)) → Option (Poly R)
  | .Prim64 (.lit w), [] => some (s.insert [] (s.decode w) [])
  | .Prim64 (.bin .add), [some p, some q] =>
    if p.length + q.length ≤ limit then some (s.plus p q) else none
  | .Prim64 (.bin .mul), [some p, some q] =>
    if p.length * q.length ≤ limit then some (s.times p q) else none
  | _, _ => none

mutual
  @[expose] def normalize (limit : Nat) : ABT → Option (Poly R)
    | .bvar i => if i % 3 = s.tag.val then some [([i / 3], s.ring.one)] else none
    | .node op ks => s.normalizeOp limit op (normalizeKids limit ks)

  @[expose] def normalizeKids (limit : Nat) : {ks : List Nat} → ScopedKids ks → List (Option (Poly R))
    | _, .nil => []
    | _, .cons _ a as => normalize limit a :: normalizeKids limit as
end

@[expose] def agrees (s : ScalarCodec R) (ρ : Nat → R) :
    List (Option (Poly R)) → List (Option R) → Prop
  | [], [] => True
  | p :: ps, v :: vs => (∀ q, p = some q → v = some (s.value ρ q)) ∧ agrees s ρ ps vs
  | _, _ => False

private theorem normalizeOp_sound (limit : Nat) (ρ : Nat → R) (op : KernelOp)
    (ps : List (Option (Poly R))) (vs : List (Option R)) (p : Poly R)
    (child : s.agrees ρ ps vs) (h : s.normalizeOp limit op ps = some p) :
    s.readOp op vs = some (s.value ρ p) := by
  rw [normalizeOp.eq_def] at h
  split at h
  · cases h
    cases vs with
    | nil => rw [value_insert, product, value, s.ring.mul_one, s.ring.add_zero]; rfl
    | cons => contradiction
  · split at h
    · cases h
      match vs with
      | [a,b] =>
        have ha := child.1 _ rfl
        have hb := child.2.1 _ rfl
        simp only [readOp, ha, hb, value_plus]
        rfl
      | [] | [_] | _ :: _ :: _ :: _ => simp only [agrees, and_false] at child
    · contradiction
  · split at h
    · cases h
      match vs with
      | [a,b] =>
        have ha := child.1 _ rfl
        have hb := child.2.1 _ rfl
        simp only [readOp, ha, hb, value_times]
        rfl
      | [] | [_] | _ :: _ :: _ :: _ => simp only [agrees, and_false] at child
    · contradiction
  · contradiction

mutual
  theorem normalize_sound (limit : Nat) (ρ : Nat → R) :
      ∀ t p, s.normalize limit t = some p → s.readRing ρ t = some (s.value ρ p)
    | .bvar i, _, h => by
      rw [normalize] at h
      split at h
      · next tag =>
        cases h
        simp only [readRing, tag, ↓reduceIte, value, product, s.ring.one_mul, s.ring.mul_one,
          s.ring.add_zero]
      · contradiction
    | .node op ks, _, h => by
      exact s.normalizeOp_sound limit ρ _ _ _ _ (normalizeKids_sound limit ρ ks) h
  theorem normalizeKids_sound (limit : Nat) (ρ : Nat → R) :
      ∀ {ks} (kids : ScopedKids ks), s.agrees ρ
        (s.normalizeKids limit kids) (s.readOperands ρ kids)
    | _, .nil => trivial
    | _, .cons _ a as => ⟨normalize_sound limit ρ a, normalizeKids_sound limit ρ as⟩
end

@[expose] def samePolynomial (limit : Nat) (lhs rhs : ABT) : Bool :=
  letI : DecidableEq R := fun x y =>
    if h : s.coeffEq x y then isTrue ((s.coeffEq_spec x y).mp h)
    else isFalse (fun e => h ((s.coeffEq_spec x y).mpr e))
  match s.normalize limit lhs, s.normalize limit rhs with
  | some p, some q => decide (p = q)
  | _, _ => false

theorem samePolynomial_sound {limit : Nat} {lhs rhs : ABT}
    (ok : s.samePolynomial limit lhs rhs = true) (ρ : Nat → R) :
    ∃ v, s.readRing ρ lhs = some v ∧ s.readRing ρ rhs = some v := by
  letI : DecidableEq R := fun x y =>
    if h : s.coeffEq x y then isTrue ((s.coeffEq_spec x y).mp h)
    else isFalse (fun e => h ((s.coeffEq_spec x y).mpr e))
  unfold samePolynomial at ok
  split at ok
  · next p q hp hq =>
    have e : p = q := @of_decide_eq_true _ _ ok
    cases e
    exact ⟨_, s.normalize_sound limit ρ lhs p hp, s.normalize_sound limit ρ rhs p hq⟩
  · contradiction

end ScalarCodec
end Aurora.Rewrite.AurmCertEmit
end
