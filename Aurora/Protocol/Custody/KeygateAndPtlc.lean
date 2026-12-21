module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.ModesAndGrades
public import Aurora.Proof.MBP
public import Aurora.Prelude.Basic

public section
namespace Aurora.Protocol.CustodyAndSettlement

open Aurora.Core
open Aurora.Proof.MBP
open Aurora.Prelude (Hash256 MerkleStep256 verifyMerklePath256)

/-! ## 2. `Keygate` and Unbounded-Hop (`H = ∞`) Lattice PTLCs -/

/-- Deterministic dCBOR tree value for `Keygate` `DcborTreeAut` tool-call confinement
(omits `deriving Repr` on recursive inductive to stay 100% `partial`-free). -/
inductive DcborVal where
  | uint  (n : Nat)
  | text  (tag : Nat)
  | array (items : List DcborVal)

/-- A state selects one constructor and either a literal tag, an integer
interval, or exactly one child state per array position. -/
inductive DcborTransition where
  | uint (lo hi : Nat)
  | text (tag : Nat)
  | array (children : List Nat)
  deriving DecidableEq

structure DcborTreeAut where
  root : Nat
  transitions : List DcborTransition
  maxDepth : Nat
  maxArity : Nat

mutual
  @[expose] def checkDcborState (pol : DcborTreeAut) (depth state : Nat) : DcborVal → Bool
    | .uint n => match pol.transitions[state]? with
      | some (.uint lo hi) => decide (depth ≤ pol.maxDepth ∧ lo ≤ n ∧ n ≤ hi)
      | _ => false
    | .text t => match pol.transitions[state]? with
      | some (.text tag) => decide (depth ≤ pol.maxDepth ∧ t = tag)
      | _ => false
    | .array xs => match pol.transitions[state]? with
      | some (.array states) =>
        decide (depth < pol.maxDepth ∧ xs.length ≤ pol.maxArity) &&
          checkDcborList pol (depth + 1) states xs
      | _ => false

  @[expose] def checkDcborList (pol : DcborTreeAut) (depth : Nat) :
      List Nat → List DcborVal → Bool
    | [], [] => true
    | s :: ss, x :: xs => checkDcborState pol depth s x && checkDcborList pol depth ss xs
    | _, _ => false
end

@[expose] def checkDcborPolicy (pol : DcborTreeAut) := checkDcborState pol 0 pol.root

inductive KeygateVerdict where
  | allowed (token : Hash256)
  | denied
  deriving DecidableEq, Repr, Inhabited

structure KeygateEntry where
  token : Hash256
  revoked : Bool
  policy : DcborTreeAut

@[expose] def keygateLookup (db : Hash256 → Option KeygateEntry)
    (key : Hash256) (request : DcborVal) : KeygateVerdict :=
  match db key with
  | none => .denied
  | some e =>
    if !e.revoked && checkDcborPolicy e.policy request then .allowed e.token else .denied

/-- Equality of returned verdicts. No timing assumption is made. -/
theorem uniform_refusal_hides_revocation_reason (db : Hash256 → Option KeygateEntry)
    (missing revoked blocked : Hash256) (a b : KeygateEntry) (v : DcborVal)
    (hm : db missing = none) (hr : db revoked = some a) (hb : db blocked = some b)
    (rev : a.revoked = true) (bad : checkDcborPolicy b.policy v = false) :
    keygateLookup db missing v = .denied ∧
    keygateLookup db revoked v = keygateLookup db missing v ∧
    keygateLookup db blocked v = keygateLookup db missing v := by
  simp [keygateLookup, hm, hr, hb, rev, bad]

theorem dcbor_position_and_range_regression :
    let pol : DcborTreeAut := ⟨0,[.array [1,2,3],.text 7,.text 8,.uint 1 9],1,3⟩
    checkDcborPolicy pol (.array [.text 7,.text 8,.uint 9]) = true ∧
    checkDcborPolicy pol (.array [.text 8,.text 7,.uint 9]) = false ∧
    checkDcborPolicy pol (.array [.text 7,.text 8,.uint 10]) = false := by decide

/-- Integral-domain cancellation predicate on `Aurora.Proof.MBP.CommRingModel`. -/
@[expose] def IsIntegralDomain {R : Type} (C : CommRingModel R) : Prop :=
  ∀ a b : R, C.mul a b = C.zero → a = C.zero ∨ b = C.zero

/-- Closed non-vacuous witness establishing `IsIntegralDomain` on `intRingModel`. -/
theorem isIntegralDomain_int_witness : IsIntegralDomain intRingModel := by
  intro a b h
  exact Int.mul_eq_zero.mp h

/-- Field-polymorphic degree-1 Shamir double-show tag: `tag(x) = s + k · x`. -/
@[expose] def shamirTag {R : Type} (C : CommRingModel R) (s k x : R) : R :=
  C.add s (C.mul k x)

private theorem ring_sub_eq_zero_iff {R : Type} (C : CommRingModel R) (a b : R) :
    C.add a (C.neg b) = C.zero ↔ a = b := by
  constructor
  · intro h
    calc
      a = C.add a C.zero := (C.add_zero a).symm
      _ = C.add a (C.add (C.neg b) b) := by rw [C.add_left_neg]
      _ = C.add (C.add a (C.neg b)) b := (C.add_assoc a (C.neg b) b).symm
      _ = C.add C.zero b := by rw [h]
      _ = b := C.zero_add b
  · intro h
    subst h
    exact C.add_right_neg a

/-- **Field-Polymorphic Shamir Double-Show Secret Extraction (`shamir_double_show_extracts_secret_line`):**
Over ANY commutative ring `C : CommRingModel R` satisfying `IsIntegralDomain C`:
1. Two shows at `x₁, x₂` satisfy exact slope linearity: `t₁ - t₂ = k · (x₁ - x₂)`.
2. For `x₁ ≠ x₂`, any pair `(s', k')` matching both tags MUST satisfy `k' = k` and `s' = s`
   (unique extraction of the secret line).
3. Single-show uniformity: for any invertible challenge `x` (`x · xInv = 1`), any two secrets
   `s₁, s₂` admit matching masks `k₁, k₂` producing the exact same single tag. -/
theorem shamir_double_show_extracts_secret_line {R : Type}
    (C : CommRingModel R) (hDom : IsIntegralDomain C)
    (s k x₁ x₂ : R) :
    C.add (shamirTag C s k x₁) (C.neg (shamirTag C s k x₂)) =
      C.mul k (C.add x₁ (C.neg x₂)) ∧
    (x₁ ≠ x₂ → ∀ s' k' : R,
      shamirTag C s' k' x₁ = shamirTag C s k x₁ →
      shamirTag C s' k' x₂ = shamirTag C s k x₂ →
      k' = k ∧ s' = s) ∧
    (∀ s₂ x xInv : R, C.mul x xInv = C.one →
      ∃ k₂ : R, shamirTag C s₂ k₂ x = shamirTag C s k x) := by
  have hDiff : ∀ (a b u v : R),
      C.add (shamirTag C a b u) (C.neg (shamirTag C a b v)) = C.mul b (C.add u (C.neg v)) := by
    intro a b u v
    unfold shamirTag
    rw [C.ringNeg_add_distrib a (C.mul b v), C.add_four_interchange, C.add_right_neg, C.zero_add,
        ← C.ringMul_neg_right b v, ← C.left_distrib]
  refine ⟨hDiff s k x₁ x₂, ?_, ?_⟩
  · intro hNe s' k' h1 h2
    have hSlopeEq : C.mul k' (C.add x₁ (C.neg x₂)) = C.mul k (C.add x₁ (C.neg x₂)) := by
      rw [← hDiff s' k' x₁ x₂, ← hDiff s k x₁ x₂, h1, h2]
    have hProdZero : C.mul (C.add k' (C.neg k)) (C.add x₁ (C.neg x₂)) = C.zero := by
      rw [C.right_distrib, C.ringMul_neg_left k, hSlopeEq, C.add_right_neg]
    have hXDiffNe : C.add x₁ (C.neg x₂) ≠ C.zero := fun hz =>
      hNe ((ring_sub_eq_zero_iff C x₁ x₂).mp hz)
    have hkEq : k' = k := by
      cases hDom _ _ hProdZero with
      | inl hk0 => exact (ring_sub_eq_zero_iff C k' k).mp hk0
      | inr hx0 => exact absurd hx0 hXDiffNe
    subst hkEq
    have hsZero : C.add s' (C.neg s) = C.zero := by
      unfold shamirTag at h1
      have hSub : C.add (C.add s' (C.mul k' x₁)) (C.neg (C.add s (C.mul k' x₁))) = C.zero := by
        rw [h1, C.add_right_neg]
      rw [C.ringNeg_add_distrib s (C.mul k' x₁), C.add_four_interchange, C.add_right_neg, C.add_zero] at hSub
      exact hSub
    exact ⟨rfl, (ring_sub_eq_zero_iff C s' s).mp hsZero⟩
  · intro s₂ x xInv hInv
    refine ⟨C.add k (C.mul (C.add s (C.neg s₂)) xInv), ?_⟩
    unfold shamirTag
    rw [C.right_distrib, C.mul_assoc, C.mul_comm xInv x, hInv, C.mul_one,
        ← C.add_assoc, C.add_comm s₂ (C.mul k x), C.add_assoc (C.mul k x) s₂,
        C.add_comm s₂ (C.add s (C.neg s₂)), C.add_assoc, C.add_left_neg, C.add_zero, C.add_comm]

/-- State of one hop in an unbounded-hop (`H = ∞`) telescoping lattice PTLC. -/
inductive PtlcState where
  | pending
  | unlocked
  | locked
  deriving DecidableEq, Repr, Inhabited

/-- Public PTLC data. The secret is supplied only at settlement. -/
structure PtlcHop where
  q : Nat
  matrix : List (List Int)
  lock : List Int
  adaptorDelta : List Int
  state : PtlcState
  deriving DecidableEq, Repr, Inhabited

@[expose] def matVecMod (q : Nat) (A : List (List Int)) (s : List Int) : List Int :=
  A.map fun row => (List.zipWith (· * ·) row s).sum % (q : Int)

@[expose] def infNorm : List Int → Nat
  | [] => 0
  | x :: xs => max x.natAbs (infNorm xs)

@[expose] def verifyPtlcWitness (h : PtlcHop) (B : Nat) (s : List Int) : Bool :=
  decide (1 < h.q ∧ 0 < h.matrix.length ∧ 0 < s.length ∧ infNorm s ≤ B) &&
  h.matrix.all (fun row => row.length == s.length) &&
  (matVecMod h.q h.matrix s == h.lock)

@[expose] def settlePtlcHop (h : PtlcHop) (B : Nat) (s : List Int) : PtlcHop :=
  if h.state == .pending && verifyPtlcWitness h B s then { h with state := .unlocked }
  else h

theorem ptlc_out_of_bound_rejected (h : PtlcHop) (B : Nat) (s : List Int)
    (over : B < infNorm s) : settlePtlcHop h B s = h := by
  simp [settlePtlcHop, verifyPtlcWitness, Nat.not_le.mpr over]

theorem ptlc_same_lock_different_norm :
    let h : PtlcHop := ⟨7, [[2,3]], [1], [1,0], .pending⟩
    matVecMod 7 h.matrix [8,2] = h.lock ∧
    (settlePtlcHop h 2 [1,2]).state = .unlocked ∧
    (settlePtlcHop h 2 [8,2]).state = .pending := by decide

private theorem infNorm_add_le (s d : List Int) :
    infNorm (List.zipWith (· + ·) s d) ≤ infNorm s + infNorm d := by
  induction s generalizing d with
  | nil => simp [infNorm]
  | cons x xs ih =>
    cases d with
    | nil => simp [infNorm]
    | cons y ys =>
      have := Int.natAbs_add_le x y
      have ht := ih ys
      simp only [List.zipWith, infNorm]
      omega

/-- Extract backwards from a verified terminal witness. Check dimensions
before addition, and check each recovered witness against its public lock.
At distance j from the terminal, the verifier permits norm (j+1)B. -/
@[expose] def telescopingPtlc (B : Nat) (terminal : List Int) : List PtlcHop → Option (List Int)
  | [] => if infNorm terminal ≤ B then some terminal else none
  | h :: hs => do
    let next ← telescopingPtlc B terminal hs
    if next.length != h.adaptorDelta.length || decide (B < infNorm h.adaptorDelta) then none
    else
      let s := List.zipWith (· + ·) next h.adaptorDelta
      if verifyPtlcWitness h ((hs.length + 2) * B) s then some s else none

/-- The bound follows from the triangle inequality even without trusting
the norm test on intermediate locks. -/
theorem ptlc_extraction_linear_bound (B : Nat) (terminal : List Int) (hs : List PtlcHop)
    (s : List Int) (ok : telescopingPtlc B terminal hs = some s) :
    infNorm s ≤ (hs.length + 1) * B := by
  induction hs generalizing s with
  | nil =>
    simp only [telescopingPtlc] at ok
    split at ok
    · cases ok
      simpa using ‹infNorm terminal ≤ B›
    · cases ok
  | cons h hs ih =>
    simp only [telescopingPtlc] at ok
    cases he : telescopingPtlc B terminal hs with
    | none => simp [he] at ok
    | some next =>
      simp only [he, Option.bind_eq_bind, Option.bind] at ok
      split at ok
      · cases ok
      · rename_i hg
        have hd : infNorm h.adaptorDelta ≤ B := by
          simp at hg
          exact hg.2
        split at ok
        · cases ok
          rw [List.length_cons, Nat.succ_mul]
          exact Nat.le_trans (infNorm_add_le _ _) (Nat.add_le_add (ih _ he) hd)
        · cases ok

theorem ptlc_adaptor_unlock (h : PtlcHop) (hs : List PtlcHop) (terminal s : List Int)
    (B : Nat) (ok : telescopingPtlc B terminal (h :: hs) = some s) (pending : h.state = .pending) :
    ∃ next, telescopingPtlc B terminal hs = some next ∧
      next.length = h.adaptorDelta.length ∧ s = List.zipWith (· + ·) next h.adaptorDelta ∧
      (settlePtlcHop h ((hs.length + 2) * B) s).state = .unlocked := by
  simp only [telescopingPtlc] at ok
  cases he : telescopingPtlc B terminal hs with
  | none => simp [he] at ok
  | some next =>
    simp only [he, Option.bind_eq_bind, Option.bind] at ok
    split at ok
    · cases ok
    · rename_i hg
      simp at hg
      split at ok
      · rename_i hv
        cases ok
        exact ⟨next, rfl, hg.1, rfl, by simp [settlePtlcHop, pending, hv]⟩
      · cases ok

theorem ptlc_locked_terminal (h : PtlcHop) (s : List Int) (B : Nat) (locked : h.state = .locked) :
    settlePtlcHop h B s = h := by simp [settlePtlcHop, locked]

theorem keygate_lookup_witness :
    let z : Hash256 := ⟨0,0,0,0⟩
    let x : Hash256 := ⟨1,0,0,0⟩
    let y : Hash256 := ⟨2,0,0,0⟩
    let p : DcborTreeAut := ⟨0,[.uint 1 9],0,0⟩
    let a : KeygateEntry := ⟨z,true,p⟩
    let b : KeygateEntry := ⟨z,false,p⟩
    let db := fun k : Hash256 => if k.w0 == 1 then some a else if k.w0 == 2 then some b else none
    keygateLookup db y (.uint 8) = .allowed z ∧
    keygateLookup db x (.uint 10) = .denied ∧ keygateLookup db y (.uint 10) = .denied := by
  intro z x y p a b db
  obtain ⟨hm, hx, hy⟩ := uniform_refusal_hides_revocation_reason db z x y a b (.uint 10)
    rfl rfl rfl rfl rfl
  exact ⟨rfl,hx.trans hm,hy.trans hm⟩

theorem ptlc_growth_witness :
    let h : PtlcHop := ⟨7, [[1,1]], [3], [2,0], .pending⟩
    telescopingPtlc 2 [2,-1] [h] = some [4,-1] ∧
    infNorm [4,-1] = 4 ∧ (settlePtlcHop h 4 [4,-1]).state = .unlocked := by
  intro h
  have ok : telescopingPtlc 2 [2,-1] [h] = some [4,-1] := by decide
  obtain ⟨_,_,_,_,opened⟩ := ptlc_adaptor_unlock h [] [2,-1] [4,-1] 2 ok rfl
  exact ⟨ok, rfl, opened⟩

/-! ### 3.1 Galois Ring $\mathrm{GR}(2^{128}, 5)$ Base-Ring Zero Divisors, Hensel Unit Lifting, & Teichmüller Unit-Difference Algebra -/

/-- Constructive commutative ring $\mathbb{Z}/2^k\mathbb{Z} = \mathrm{GR}(2^k, 1)$ over `Fin (2^k)`
for any `k > 0` (including the base ring $\mathbb{Z}/2^{128}\mathbb{Z}$ of $\mathrm{GR}(2^{128}, 5)$). -/
@[expose] def zmodPow2RingModel (k : Nat) (hk : 0 < k) : CommRingModel (Fin (2 ^ k)) where
  zero := ⟨0, Nat.two_pow_pos k⟩
  one  := ⟨1 % 2 ^ k, Nat.mod_lt 1 (Nat.two_pow_pos k)⟩
  add  := fun a b => ⟨(a.val + b.val) % 2 ^ k, Nat.mod_lt _ (Nat.two_pow_pos k)⟩
  mul  := fun a b => ⟨(a.val * b.val) % 2 ^ k, Nat.mod_lt _ (Nat.two_pow_pos k)⟩
  neg  := fun a => ⟨(2 ^ k - a.val) % 2 ^ k, Nat.mod_lt _ (Nat.two_pow_pos k)⟩
  add_assoc a b c := by
    apply Fin.ext; dsimp only
    rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
  add_comm a b := by
    apply Fin.ext; dsimp only
    rw [Nat.add_comm]
  zero_add a := by
    apply Fin.ext; dsimp only
    rw [Nat.zero_add, Nat.mod_eq_of_lt a.isLt]
  add_zero a := by
    apply Fin.ext; dsimp only
    rw [Nat.add_zero, Nat.mod_eq_of_lt a.isLt]
  add_left_neg a := by
    apply Fin.ext; dsimp only
    rw [Nat.mod_add_mod, Nat.sub_add_cancel (Nat.le_of_lt a.isLt), Nat.mod_self]
  mul_assoc a b c := by
    apply Fin.ext; dsimp only
    rw [Nat.mod_mul_mod, Nat.mul_mod_mod, Nat.mul_assoc]
  mul_comm a b := by
    apply Fin.ext; dsimp only
    rw [Nat.mul_comm]
  one_mul a := by
    apply Fin.ext; dsimp only
    have h1 : 1 < 2 ^ k := by
      have h2 : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
      omega
    rw [Nat.mod_eq_of_lt h1, Nat.one_mul, Nat.mod_eq_of_lt a.isLt]
  mul_one a := by
    apply Fin.ext; dsimp only
    have h1 : 1 < 2 ^ k := by
      have h2 : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
      omega
    rw [Nat.mod_eq_of_lt h1, Nat.mul_one, Nat.mod_eq_of_lt a.isLt]
  zero_mul a := by
    apply Fin.ext; dsimp only
    rw [Nat.zero_mul, Nat.zero_mod]
  mul_zero a := by
    apply Fin.ext; dsimp only
    rw [Nat.mul_zero, Nat.zero_mod]
  left_distrib a b c := by
    apply Fin.ext; dsimp only
    rw [Nat.mul_mod_mod, Nat.mul_add, ← Nat.add_mod]
  right_distrib a b c := by
    apply Fin.ext; dsimp only
    rw [Nat.mod_mul_mod, Nat.add_mul, ← Nat.add_mod]

/-- **Zero-Divisor Witness in $\mathbb{Z}/2^k\mathbb{Z}$ (`zmodPow2_two_is_zero_divisor`):**
For every `k ≥ 2` (in particular `k = 128`, the base ring of $\mathrm{GR}(2^{128}, 5)$), `2` is a
genuine non-zero zero divisor: `2 ≠ 0`, `2^{k-1} ≠ 0`, yet `2 · 2^{k-1} = 0 (mod 2^k)`. -/
theorem zmodPow2_two_is_zero_divisor (k : Nat) (hk : 2 ≤ k) :
    let R := zmodPow2RingModel k (by omega)
    let two : Fin (2 ^ k) := ⟨2, by
      have h4 : 2 ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
      omega⟩
    let half : Fin (2 ^ k) := ⟨2 ^ (k - 1), Nat.pow_lt_pow_right (by decide) (by omega)⟩
    two ≠ R.zero ∧ half ≠ R.zero ∧ R.mul two half = R.zero := by
  intro R two half
  refine ⟨?_, ?_, ?_⟩
  · intro h; have hv := congrArg Fin.val h; dsimp only [two, R, zmodPow2RingModel] at hv; omega
  · intro h
    have hv := congrArg Fin.val h
    dsimp only [half, R, zmodPow2RingModel] at hv
    have hPos : 0 < 2 ^ (k - 1) := Nat.two_pow_pos (k - 1)
    omega
  · apply Fin.ext
    dsimp only [two, half, R, zmodPow2RingModel]
    have hPow : 2 * 2 ^ (k - 1) = 2 ^ k := by
      rw [Nat.mul_comm, ← Nat.pow_succ]
      exact congrArg (2 ^ ·) (by omega)
    rw [hPow, Nat.mod_self]

/-- Constructive 1-bit Hensel lifting computing the multiplicative inverse of any odd `x`
modulo `2^k` in the base ring, including `k = 128`. -/
@[expose] def henselInvModPow2 : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, x =>
    let y := henselInvModPow2 k x
    let m := 2 ^ (k + 1)
    if (x * y) % m == 1 then y % m else (y + 2 ^ k) % m

/-- **Constructive Hensel Unit Lifting (`henselInvModPow2_spec`):**
Every odd residue `x` (`x % 2 = 1`) is an invertible unit modulo `2^k` for every `k ≥ 1`, with
explicit inverse `henselInvModPow2 k x < 2^k` satisfying `(x * henselInvModPow2 k x) % 2^k = 1`. -/
theorem henselInvModPow2_spec :
    (k : Nat) → (hk : 1 ≤ k) → (x : Nat) → (hOdd : x % 2 = 1) →
    henselInvModPow2 k x < 2 ^ k ∧ (x * henselInvModPow2 k x) % 2 ^ k = 1
  | 0, hk, _, _ => by omega
  | 1, _, x, hOdd => by
    have hBase : henselInvModPow2 1 x = 1 := rfl
    rw [hBase, Nat.pow_one, Nat.mul_one]
    exact ⟨by decide, hOdd⟩
  | k + 2, _, x, hOdd => by
    have ih := henselInvModPow2_spec (k + 1) (by omega) x hOdd
    unfold henselInvModPow2
    dsimp only
    let y := henselInvModPow2 (k + 1) x
    let m := 2 ^ (k + 2)
    have hPosM : 0 < m := Nat.two_pow_pos (k + 2)
    by_cases hHit : (x * y) % m = 1
    · have hBeq : ((x * y) % m == 1) = true := beq_iff_eq.mpr hHit
      rw [hBeq]
      simp only [↓reduceIte]
      refine ⟨Nat.mod_lt y hPosM, ?_⟩
      rw [Nat.mul_mod_mod]
      exact hHit
    · have hBeq : ((x * y) % m == 1) = false := beq_false_of_ne hHit
      rw [hBeq]
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨Nat.mod_lt _ hPosM, ?_⟩
      rw [Nat.mul_mod_mod]
      have hDivMod := Nat.div_add_mod (x * y) (2 ^ (k + 1))
      have hRem : (x * y) % 2 ^ (k + 1) = 1 := ih.2
      rw [hRem] at hDivMod
      let q := (x * y) / 2 ^ (k + 1)
      have hM : m = 2 ^ (k + 1) * 2 := Nat.pow_succ 2 (k + 1)
      have hQOdd : q % 2 = 1 := by
        by_cases hQ0 : q % 2 = 0
        · exfalso
          have hEq1 : (x * y) % m = 1 := by
            have hMul : x * y = 1 + m * (q / 2) := by
              have hq2 := Nat.div_add_mod q 2
              rw [hQ0, Nat.add_zero] at hq2
              calc x * y = 2 ^ (k + 1) * q + 1 := hDivMod.symm
                _ = 1 + 2 ^ (k + 1) * (2 * (q / 2)) := by rw [hq2, Nat.add_comm]
                _ = 1 + (2 ^ (k + 1) * 2) * (q / 2) := by rw [Nat.mul_assoc]
                _ = 1 + m * (q / 2) := by rw [← hM]
            rw [hMul, Nat.add_mul_mod_self_left]
            have h1LtM : 1 < m := by
              have h4 : 2 ^ 2 ≤ 2 ^ (k + 2) := Nat.pow_le_pow_right (by decide) (by omega)
              omega
            exact Nat.mod_eq_of_lt h1LtM
          exact hHit hEq1
        · omega
      have hQxEven : (q + x) % 2 = 0 := by omega
      have hQx2 := Nat.div_add_mod (q + x) 2
      rw [hQxEven, Nat.add_zero] at hQx2
      have hProd : x * (y + 2 ^ (k + 1)) = 1 + m * ((q + x) / 2) := by
        calc x * (y + 2 ^ (k + 1))
            = x * y + x * 2 ^ (k + 1) := Nat.mul_add x y (2 ^ (k + 1))
          _ = (2 ^ (k + 1) * q + 1) + 2 ^ (k + 1) * x := by rw [hDivMod, Nat.mul_comm x (2 ^ (k + 1))]
          _ = 1 + (2 ^ (k + 1) * q + 2 ^ (k + 1) * x) := by omega
          _ = 1 + 2 ^ (k + 1) * (q + x) := by rw [← Nat.mul_add]
          _ = 1 + 2 ^ (k + 1) * (2 * ((q + x) / 2)) := by rw [hQx2]
          _ = 1 + (2 ^ (k + 1) * 2) * ((q + x) / 2) := by rw [Nat.mul_assoc]
          _ = 1 + m * ((q + x) / 2) := by rw [← hM]
      rw [hProd, Nat.add_mul_mod_self_left]
      have h1LtM : 1 < m := by
        have h4 : 2 ^ 2 ≤ 2 ^ (k + 2) := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      exact Nat.mod_eq_of_lt h1LtM

/-- **Teichmüller Exceptional-Set Unit-Difference Predicate (`IsTeichmullerUnitSet`):**
Every pair of distinct challenges `x ≠ y` in `T` has an invertible difference
`∃ u, u * (x - y) = 1` over `CommRingModel R` — holding in Galois rings $\mathrm{GR}(2^{128}, 5)$
despite zero divisors `2 · 2^{127} = 0`. -/
@[expose] def IsTeichmullerUnitSet {R : Type} (C : CommRingModel R) (T : List R) : Prop :=
  ∀ x ∈ T, ∀ y ∈ T, x ≠ y → ∃ u : R, C.mul u (ringSub C x y) = C.one

/-- Closed concrete Gate-4 witness: `[0, 1]` is a Teichmüller unit-difference set in the
zero-divisor base ring $\mathbb{Z}/2^{128}\mathbb{Z}$ (`zmodPow2RingModel 128`), alongside an
explicit Hensel inverse for `3`. The zero divisors are shown by `zmodPow2_two_is_zero_divisor`. -/
theorem gr128_teichmuller_and_hensel_witness :
    let R := zmodPow2RingModel 128 (by decide)
    IsTeichmullerUnitSet R [R.zero, R.one] ∧
    (3 * henselInvModPow2 128 3) % 2 ^ 128 = 1 := by
  intro R
  refine ⟨?_, (henselInvModPow2_spec 128 (by decide) 3 (by decide)).2⟩
  intro x hx y hy hNe
  rcases List.mem_cons.mp hx with rfl | hx1
  · rcases List.mem_cons.mp hy with rfl | hy1
    · exact absurd rfl hNe
    · rcases List.mem_cons.mp hy1 with rfl | hy2
      · refine ⟨R.neg R.one, ?_⟩
        dsimp only [Aurora.Prelude.ringSub, Aurora.Prelude.CommRingModel.ringSub]
        rw [R.zero_add, R.ringMul_neg_right, R.mul_one, R.neg_neg]
      · cases hy2
  · rcases List.mem_cons.mp hx1 with rfl | hx2
    · rcases List.mem_cons.mp hy with rfl | hy1
      · refine ⟨R.one, ?_⟩
        dsimp only [Aurora.Prelude.ringSub, Aurora.Prelude.CommRingModel.ringSub]
        rw [R.neg_zero, R.add_zero, R.mul_one]
      · rcases List.mem_cons.mp hy1 with rfl | hy2
        · exact absurd rfl hNe
        · cases hy2
    · cases hx2

/-- Expose the concrete unit-set predicate directly for the closed-premise audit. -/
theorem gr128_unit_set_witness :
    IsTeichmullerUnitSet (zmodPow2RingModel 128 (by decide))
      [(zmodPow2RingModel 128 (by decide)).zero, (zmodPow2RingModel 128 (by decide)).one] :=
  gr128_teichmuller_and_hensel_witness.1

/-- **Galois-Ring Teichmüller Unit-Difference Shamir Extraction (`galoisRing_teichmuller_unit_diff_shamir_extract`):**
Over ANY commutative ring `CommRingModel R` (including $\mathcal{A}_{\mathrm{GR}}(2^{128}, 5)$
with zero divisors!), given ANY two distinct Teichmüller evaluation points `x₁ ≠ x₂ ∈ T`
(`hTeich : IsTeichmullerUnitSet C T`) and a degree-1 Shamir polynomial `f(x) = s + a · x` with
shares `y₁ = f(x₁)` and `y₂ = f(x₂)`:
1. There exists an invertible difference unit `u` with `u · (x₁ - x₂) = 1`;
2. `u` constructively extracts BOTH the slope `a = u · (y₁ - y₂)` AND the secret constant term
   `s = u · (x₁ · y₂ - x₂ · y₁)`;
3. Any second degree-1 polynomial `(s', a')` agreeing on `(x₁, x₂)` satisfies `s' = s ∧ a' = a`. -/
theorem galoisRing_teichmuller_unit_diff_shamir_extract {R : Type} (C : CommRingModel R)
    (T : List R) (hTeich : IsTeichmullerUnitSet C T)
    (x₁ x₂ s a : R) (hx₁ : x₁ ∈ T) (hx₂ : x₂ ∈ T) (hNe : x₁ ≠ x₂) :
    let y₁ := C.add s (C.mul a x₁)
    let y₂ := C.add s (C.mul a x₂)
    ∃ u : R,
      C.mul u (ringSub C x₁ x₂) = C.one ∧
      C.mul u (ringSub C y₁ y₂) = a ∧
      C.mul u (ringSub C (C.mul x₁ y₂) (C.mul x₂ y₁)) = s ∧
      (∀ s' a' : R,
        C.add s' (C.mul a' x₁) = y₁ →
        C.add s' (C.mul a' x₂) = y₂ →
        s' = s ∧ a' = a) := by
  intro y₁ y₂
  obtain ⟨u, hu⟩ := hTeich x₁ hx₁ x₂ hx₂ hNe
  have hDiffY : ringSub C y₁ y₂ = C.mul a (ringSub C x₁ x₂) := by
    dsimp only [y₁, y₂, Aurora.Prelude.ringSub, Aurora.Prelude.CommRingModel.ringSub]
    rw [C.ringNeg_add_distrib, C.left_distrib, C.ringMul_neg_right]
    calc C.add (C.add s (C.mul a x₁)) (C.add (C.neg s) (C.neg (C.mul a x₂)))
        = C.add (C.add s (C.neg s)) (C.add (C.mul a x₁) (C.neg (C.mul a x₂))) :=
          C.add_four_interchange _ _ _ _
      _ = C.add (C.mul a x₁) (C.neg (C.mul a x₂)) := by rw [C.add_right_neg, C.zero_add]
  have hSlope : C.mul u (ringSub C y₁ y₂) = a := by
    rw [hDiffY, ← C.mul_assoc, C.mul_comm u a, C.mul_assoc, hu, C.mul_one]
  have hCross : ringSub C (C.mul x₁ y₂) (C.mul x₂ y₁) = C.mul s (ringSub C x₁ x₂) := by
    dsimp only [y₁, y₂, Aurora.Prelude.ringSub, Aurora.Prelude.CommRingModel.ringSub]
    rw [C.left_distrib, C.left_distrib, C.ringNeg_add_distrib, C.left_distrib, C.ringMul_neg_right]
    have hMid : C.mul x₁ (C.mul a x₂) = C.mul x₂ (C.mul a x₁) := by
      calc C.mul x₁ (C.mul a x₂)
          = C.mul (C.mul x₁ a) x₂ := (C.mul_assoc _ _ _).symm
        _ = C.mul x₂ (C.mul x₁ a) := C.mul_comm _ _
        _ = C.mul x₂ (C.mul a x₁) := by rw [C.mul_comm x₁ a]
    rw [hMid]
    calc C.add (C.add (C.mul x₁ s) (C.mul x₂ (C.mul a x₁)))
               (C.add (C.neg (C.mul x₂ s)) (C.neg (C.mul x₂ (C.mul a x₁))))
        = C.add (C.add (C.mul x₁ s) (C.neg (C.mul x₂ s)))
                (C.add (C.mul x₂ (C.mul a x₁)) (C.neg (C.mul x₂ (C.mul a x₁)))) :=
          C.add_four_interchange _ _ _ _
      _ = C.add (C.mul x₁ s) (C.neg (C.mul x₂ s)) := by rw [C.add_right_neg, C.add_zero]
      _ = C.add (C.mul s x₁) (C.neg (C.mul s x₂)) := by rw [C.mul_comm x₁ s, C.mul_comm x₂ s]
  have hSecret : C.mul u (ringSub C (C.mul x₁ y₂) (C.mul x₂ y₁)) = s := by
    rw [hCross, ← C.mul_assoc, C.mul_comm u s, C.mul_assoc, hu, C.mul_one]
  refine ⟨u, hu, hSlope, hSecret, ?_⟩
  intro s' a' h1 h2
  have hDiffY' : ringSub C y₁ y₂ = C.mul a' (ringSub C x₁ x₂) := by
    rw [← h1, ← h2]
    dsimp only [Aurora.Prelude.ringSub, Aurora.Prelude.CommRingModel.ringSub]
    rw [C.ringNeg_add_distrib, C.left_distrib, C.ringMul_neg_right]
    calc C.add (C.add s' (C.mul a' x₁)) (C.add (C.neg s') (C.neg (C.mul a' x₂)))
        = C.add (C.add s' (C.neg s')) (C.add (C.mul a' x₁) (C.neg (C.mul a' x₂))) :=
          C.add_four_interchange _ _ _ _
      _ = C.add (C.mul a' x₁) (C.neg (C.mul a' x₂)) := by rw [C.add_right_neg, C.zero_add]
  have haEq : a' = a := by
    calc a' = C.mul a' C.one := (C.mul_one a').symm
      _ = C.mul a' (C.mul u (ringSub C x₁ x₂)) := by rw [hu]
      _ = C.mul u (C.mul a' (ringSub C x₁ x₂)) := by
          rw [← C.mul_assoc, C.mul_comm a' u, C.mul_assoc]
      _ = C.mul u (ringSub C y₁ y₂) := by rw [← hDiffY']
      _ = a := hSlope
  subst haEq
  have hsEq : s' = s := by
    have hCancel := congrArg (fun z => ringSub C z (C.mul a' x₁)) h1
    dsimp only [y₁, Aurora.Prelude.ringSub, Aurora.Prelude.CommRingModel.ringSub] at hCancel
    rw [C.add_assoc, C.add_right_neg, C.add_zero, C.add_assoc, C.add_right_neg, C.add_zero] at hCancel
    exact hCancel
  exact ⟨hsEq, rfl⟩

/-- Constructive Teichmüller Lagrange basis polynomial `L(z) = ∏_{(x_j, u_j) ∈ others} (z - x_j) · u_j`
over any `CommRingModel R`, where `u_j · (x_i - x_j) = 1` for every `j ≠ i`. -/
@[expose] def teichmullerLagrangeEval {R : Type} (C : CommRingModel R)
    (others : List (R × R)) (z : R) : R :=
  others.foldl (fun acc p => C.mul acc (C.mul (ringSub C z p.1) p.2)) C.one

private theorem teichmullerLagrangeEval_mul_shift {R : Type} (C : CommRingModel R)
    (init : R) :
    (others : List (R × R)) → (z : R) →
    others.foldl (fun acc p => C.mul acc (C.mul (ringSub C z p.1) p.2)) init =
      C.mul init (teichmullerLagrangeEval C others z)
  | [], _ => (C.mul_one init).symm
  | p :: rest, z => by
    unfold teichmullerLagrangeEval
    simp only [List.foldl_cons, C.one_mul]
    rw [teichmullerLagrangeEval_mul_shift C (C.mul init (C.mul (ringSub C z p.1) p.2)) rest z,
        teichmullerLagrangeEval_mul_shift C (C.mul (ringSub C z p.1) p.2) rest z,
        C.mul_assoc]

/-- **Galois-Ring Teichmüller Lagrange Kronecker-Delta Property (`galoisRing_teichmuller_lagrange_kronecker`):**
For any target Teichmüller point `x_i` and list `others` of `(x_j, u_j)` pairs satisfying
`u_j · (x_i - x_j) = 1`, the Lagrange polynomial evaluates to `1` at `x_i` and `0` at every
other node `x_j`. The caller supplies the inverse differences for the chosen nodes. -/
theorem galoisRing_teichmuller_lagrange_kronecker {R : Type} (C : CommRingModel R)
    (x_i : R) :
    (others : List (R × R)) →
    (∀ p ∈ others, C.mul p.2 (ringSub C x_i p.1) = C.one) →
    teichmullerLagrangeEval C others x_i = C.one ∧
    (∀ p ∈ others, teichmullerLagrangeEval C others p.1 = C.zero)
  | [], _ => ⟨rfl, fun _ h => by cases h⟩
  | p :: rest, hInv => by
    have hp := hInv p (.head _)
    have hRest := galoisRing_teichmuller_lagrange_kronecker C x_i rest
      (fun q hq => hInv q (.tail _ hq))
    constructor
    · unfold teichmullerLagrangeEval
      simp only [List.foldl_cons, C.one_mul]
      rw [C.mul_comm (ringSub C x_i p.1) p.2, hp]
      exact hRest.1
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hqTail
      · unfold teichmullerLagrangeEval
        simp only [List.foldl_cons, C.one_mul]
        rw [teichmullerLagrangeEval_mul_shift C _ rest q.1,
            ringSub_self C q.1, C.zero_mul, C.zero_mul]
      · unfold teichmullerLagrangeEval
        simp only [List.foldl_cons, C.one_mul]
        rw [teichmullerLagrangeEval_mul_shift C _ rest q.1, hRest.2 q hqTail, C.mul_zero]

private theorem interpolate_unit_pair {R : Type} (C : CommRingModel R)
    (units : IsTeichmullerUnitSet C [C.zero, C.one]) (s a : R)
    (hNe : C.one ≠ C.zero) (haNe : a ≠ C.zero) :
    let y₁ := C.add s (C.mul a C.one)
    let y₀ := C.add s (C.mul a C.zero)
    C.one ≠ C.zero ∧ y₁ ≠ y₀ ∧
    (∃ u, C.mul u (ringSub C y₁ y₀) = a ∧
      C.mul u (ringSub C (C.mul C.one y₀) (C.mul C.zero y₁)) = s ∧
      teichmullerLagrangeEval C [(C.zero, u)] C.one = C.one ∧
      teichmullerLagrangeEval C [(C.zero, u)] C.zero = C.zero) := by
  intro y₁ y₀
  obtain ⟨u, hu, ha, hs, _⟩ := galoisRing_teichmuller_unit_diff_shamir_extract C
    [C.zero, C.one] units C.one C.zero s a (.tail _ (.head _)) (.head _) hNe
  have hBasis := galoisRing_teichmuller_lagrange_kronecker C C.one [(C.zero, u)] (by
    intro p hp
    rw [List.mem_singleton.mp hp]
    exact hu)
  have hDistinct : y₁ ≠ y₀ := by
    intro h
    change C.mul u (ringSub C y₁ y₀) = a at ha
    rw [h, ringSub_self, C.mul_zero] at ha
    exact haNe ha.symm
  exact ⟨hNe, hDistinct, u, ha, hs, hBasis.1, hBasis.2 _ (.head _)⟩

/-- Two distinct base-ring points give both an actual extraction and a nonempty basis.
This instantiates the unit-difference hypothesis without assuming a field or an extension. -/
theorem gr128_interpolation_witness :
    let C := zmodPow2RingModel 128 (by decide)
    let s : Fin (2 ^ 128) := ⟨5, by decide⟩
    let a : Fin (2 ^ 128) := ⟨3, by decide⟩
    let y₁ := C.add s (C.mul a C.one)
    let y₀ := C.add s (C.mul a C.zero)
    C.one ≠ C.zero ∧ y₁ ≠ y₀ ∧
    (∃ u, C.mul u (ringSub C y₁ y₀) = a ∧
      C.mul u (ringSub C (C.mul C.one y₀) (C.mul C.zero y₁)) = s ∧
      teichmullerLagrangeEval C [(C.zero, u)] C.one = C.one ∧
      teichmullerLagrangeEval C [(C.zero, u)] C.zero = C.zero) := by
  intro C s a
  exact interpolate_unit_pair C gr128_unit_set_witness s a (by decide) (by decide)

end Aurora.Protocol.CustodyAndSettlement
end
