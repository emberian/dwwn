module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.JudgeSpec.ConvDag
import all Aurora.Prelude.ArrayInduction

set_option backward.match.sparseCases false

public section

namespace Aurora.Core.Judge

open Aurora.Core
open Aurora.Core.ABT
open Aurora.Proof.PresSquares

/-! ## 5. Linear-Time $O(|C|)$ Bottom-Up `Array`-Backed Memoized `ConvTape` Checker -/

/-- One instruction in an $O(|C|)$ bottom-up memoized conversion tape (`ConvTape`).
Every back-reference `prevIdx` / `leftIdx` / `rightIdx` / `childTapeIdxs` may ONLY address
strictly earlier verified tape entries `j < i` (`0` fuel required, $O(1)$ `Array` lookup
`verified[j]?`, and $O(1)$ `CamArena` handle equality in `.trans`), eliminating $\Omega(2^D)$
exponential diamond-DAG re-traversal. Also supports `300×` collapse opcodes:
- `.sweepCong lhsH rhsH`: implicit 1-pass bottom-up union-find congruence closure over the arena
  seeded from all earlier verified pairs (`0` `.refl` / `0` `.congKids` boilerplate);
- `.normEval lhsH rhsH fuel`: reflective closed `Prim64` ground tree evaluator;
- `.normPolyEq lhsH rhsH`: reflective `Prim64` commutative-ring polynomial normalizer. -/
inductive ConvTapeStep where
  | refl (nodeH : Nat)
  | symm (prevIdx : Nat)
  | trans (leftIdx rightIdx : Nat)
  | congKids (op : KernelOp) (lhsH rhsH : Nat) (childTapeIdxs : List Nat)
  | betaCut (pol : SysDPolarity) (lhsH rhsH prodH tyH consBodyH : Nat)
  | deltaUnfold (sym : SymRef) (lhsH rhsH : Nat)
  | prim64Bin (op : BinPrim64) (w₁ w₂ : UInt64) (lhsH rhsH : Nat)
  | sweepCong (lhsH rhsH : Nat)
  | normEval (lhsH rhsH fuel : Nat)
  | normPolyEq (lhsH rhsH : Nat)
  deriving DecidableEq, Repr

/-! ### 5a. Union-Find & Implicit 1-Pass Bottom-Up Arena Congruence (`.sweepCong`) -/

/-- Initialize a union-find parent table of length `n` with `parent[i] = i`
(pure structural recursion on `n` so kernel `rfl` reduces cleanly). -/
@[expose] def ufInit : Nat → Array Nat
  | 0 => #[]
  | n + 1 => (ufInit n).push n

theorem ufInit_size : (n : Nat) → (ufInit n).size = n
  | 0 => rfl
  | n + 1 => by simp [ufInit, ufInit_size n]

theorem ufInit_getElem? : (n h : Nat) → h < n → (ufInit n)[h]? = some h
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, h, hLt => by
    unfold ufInit
    by_cases hN : h < n
    · rw [Array.getElem?_push_lt (by rw [ufInit_size]; exact hN),
          ← Array.getElem?_eq_getElem (by rw [ufInit_size]; exact hN)]
      exact ufInit_getElem? n h hN
    · have hEq : h = n := by omega
      subst hEq
      have hSz : (ufInit h).size = h := ufInit_size h
      simpa [hSz] using (Array.getElem?_push_size (xs := ufInit h) (x := h))

/-- Bounded root lookup in a union-find parent table (structurally recursive on `fuel`). -/
@[expose] def ufFind (parent : Array Nat) : Nat → Nat → Nat
  | 0, x => x
  | fuel + 1, x =>
    match parent[x]? with
    | none => x
    | some p => if p == x then x else ufFind parent fuel p

/-- Union the equivalence classes of `x` and `y` in `parent` (linking `root(x) ↦ root(y)`). -/
@[expose] def ufUnion (parent : Array Nat) (fuel x y : Nat) : Array Nat :=
  let rx := ufFind parent fuel x
  let ry := ufFind parent fuel y
  if rx == ry then
    parent
  else if hRx : rx < parent.size then
    if ry < parent.size then
      parent.set rx ry hRx
    else
      parent
  else
    parent

/-- Seed a union-find parent table over `0 .. A.size - 1` from all verified pairs in `verified`. -/
@[expose] def ufSeedPairsLoop (A : CamArena) (verified : Array (Nat × Nat)) :
    Nat → Array Nat → Array Nat
  | 0, parent => parent
  | rem + 1, parent =>
    let idx := verified.size - (rem + 1)
    match verified[idx]? with
    | none => parent
    | some (hL, hR) =>
      let parent' :=
        if hL < A.size && hR < A.size then
          ufUnion parent A.size hL hR
        else
          parent
      ufSeedPairsLoop A verified rem parent'

@[expose] def ufSeedPairs (A : CamArena) (verified : Array (Nat × Nat)) : Array Nat :=
  ufSeedPairsLoop A verified verified.size (ufInit A.size)

/-- Pointer equality short-circuits on actual sharing. The fallback is full
structural comparison, which is also the kernel meaning of `withPtrEq`. -/
@[expose] def sharedChildEq (a b : ABT) : Bool :=
  withPtrEq a b (fun _ => abtEq a b) (fun h => by subst b; exact abtEq_refl a)

/-- Scan `0 .. A.size - 1` for the unique handle storing `t` in `A`. -/
@[expose] def findArenaHandleLoop (A : CamArena) (t : ABT) : Nat → Option Nat
  | 0 => none
  | rem + 1 =>
    let idx := A.size - (rem + 1)
    match arenaGet? A idx with
    | some u => if sharedChildEq u t then some idx else findArenaHandleLoop A t rem
    | none => findArenaHandleLoop A t rem

@[expose] def findArenaHandle (A : CamArena) (t : ABT) : Option Nat :=
  findArenaHandleLoop A t A.size

/-- Check whether `lhs` and `rhs` both appear in `A` and share a union-find canonical root. -/
@[expose] def ufHitCond (A : CamArena) (parent : Array Nat) (lhs rhs : ABT) : Bool :=
  match findArenaHandle A lhs, findArenaHandle A rhs with
  | some hL, some hR => ufFind parent A.size hL == ufFind parent A.size hR
  | _, _ => false

mutual
  /-- Congruence checker modulo union-find equivalence classes in `parent`:
  returns `true` without needing `.refl` or `.congKids` boilerplate whenever `lhs` and `rhs`
  are identical, share a union-find canonical leader, or have the same `KernelOp` with congruent
  child spines. -/
  @[expose] def abtCongUnderUF (A : CamArena) (parent : Array Nat) : ABT → ABT → Bool
    | lhs, rhs =>
      if abtEq lhs rhs then
        true
      else if ufHitCond A parent lhs rhs then
        true
      else
        match lhs, rhs with
        | .node op₁ ks₁, .node op₂ ks₂ =>
          if hOp : op₁ = op₂ then
            abtKidsCongUnderUF A parent (hOp ▸ ks₁) ks₂
          else
            false
        | _, _ => false

  @[expose] def abtKidsCongUnderUF (A : CamArena) (parent : Array Nat) :
      {ks : List Nat} → ScopedKids ks → ScopedKids ks → Bool
    | _, .nil, .nil => true
    | _, .cons _ b₁ r₁, .cons _ b₂ r₂ =>
      abtCongUnderUF A parent b₁ b₂ && abtKidsCongUnderUF A parent r₁ r₂
end

/-- Find an earlier arena node `j < limit` whose `ABT` is directly congruent to `t` under `parent`. -/
@[expose] def findCongRepLoop (A : CamArena) (parent : Array Nat) (t : ABT) : Nat → Option Nat
  | 0 => none
  | j + 1 =>
    match arenaGet? A j with
    | some u => if abtCongUnderUF A parent u t then some j else findCongRepLoop A parent t j
    | none => findCongRepLoop A parent t j

/-- 1-pass bottom-up arena congruence closure sweep across nodes `0 .. A.size - 1`. -/
@[expose] def ufSweepArenaLoop (A : CamArena) : Nat → Array Nat → Array Nat
  | 0, parent => parent
  | rem + 1, parent =>
    let idx := A.size - (rem + 1)
    let parent' :=
      match arenaGet? A idx with
      | none => parent
      | some t =>
        match findCongRepLoop A parent t idx with
        | some repIdx => ufUnion parent A.size idx repIdx
        | none => parent
    ufSweepArenaLoop A rem parent'

@[expose] def ufSweepArena (A : CamArena) (verified : Array (Nat × Nat)) : Array Nat :=
  ufSweepArenaLoop A A.size (ufSeedPairs A verified)

/-- Complete `.sweepCong` decision procedure: runs the 1-pass bottom-up union-find congruence sweep
and checks whether `lhsH` and `rhsH` share a canonical leader or are congruent under the
seeded or swept union-find equivalence classes. -/
@[expose] def checkSweepCong (A : CamArena) (verified : Array (Nat × Nat))
    (lhsH rhsH : Nat) : Bool :=
  match arenaGet? A lhsH, arenaGet? A rhsH with
  | some lhs, some rhs =>
    let seeded := ufSeedPairs A verified
    let parent := ufSweepArenaLoop A A.size seeded
    (ufFind parent A.size lhsH == ufFind parent A.size rhsH) ||
      abtCongUnderUF A seeded lhs rhs ||
      abtCongUnderUF A parent lhs rhs
  | _, _ => false

/-! ### 5b. Reflective Closed `Prim64` Evaluator (`.normEval`) -/

/-- Structurally recursive evaluator for closed ground `Prim64` expression trees. -/
@[expose] def evalPrim64 : Nat → ABT → Option UInt64
  | 0, _ => none
  | fuel + 1, t =>
    match t with
    | .bvar _ => none
    | .node op ks =>
      match op with
      | .Prim64 p =>
        match p, ks with
        | .lit w, .nil => some w
        | .bin bop, .cons _ a (.cons _ b .nil) =>
          match evalPrim64 fuel a, evalPrim64 fuel b with
          | some w₁, some w₂ => some (bop.eval w₁ w₂)
          | _, _ => none
      | _ => none

/-! ### 5c. Reflective `Prim64` Commutative-Ring Polynomial Normalizer (`.normPolyEq`) -/

/-- Lexicographic order of the full operator fields. An explicit list
recursion avoids pulling the general list order instance into the checker. -/
@[expose] def compareFields : List Nat → List Nat → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | a :: xs, b :: ys =>
    match compare a b with
    | .eq => compareFields xs ys
    | o => o

mutual
  /-- Deterministic structural comparator on `ABT` atoms used to canonicalize monomials and sums. -/
  @[expose] def abtCmp : ABT → ABT → Ordering
    | .bvar i, .bvar j => compare i j
    | .bvar _, .node _ _ => .lt
    | .node _ _, .bvar _ => .gt
    | .node op₁ ks₁, .node op₂ ks₂ =>
      -- Distinct atoms can share a 64-bit mix. Compare the full fields,
      -- including binder counts and arbitrarily large constructor IDs.
      match compareFields (AuroraOp.kernelFields op₁) (AuroraOp.kernelFields op₂) with
      | .eq => scopedKidsCmp ks₁ ks₂
      | o => o

  @[expose] def scopedKidsCmp :
      {ks₁ ks₂ : List Nat} → ScopedKids ks₁ → ScopedKids ks₂ → Ordering
    | _, _, .nil, .nil => .eq
    | _, _, .nil, .cons _ _ _ => .lt
    | _, _, .cons _ _ _, .nil => .gt
    | _, _, .cons _ b₁ r₁, .cons _ b₂ r₂ =>
      match abtCmp b₁ b₂ with
      | .eq => scopedKidsCmp r₁ r₂
      | o => o
end

/-- Purity survives polynomial expansion and cancellation by construction.
The proof field is erased by the compiler. -/
structure PrimAtom where
  term : ABT
  isPure : isPurePrim64Term term = true

@[expose] def PrimAtom.bvar (i : Nat) : PrimAtom := ⟨.bvar i, rfl⟩

/-- Monomial equality (`List PrimAtom`) using constructive `abtEq`. -/
@[expose] def monoEq : List PrimAtom → List PrimAtom → Bool
  | [], [] => true
  | a :: as, b :: bs => abtEq a.term b.term && monoEq as bs
  | _, _ => false

/-- Lexicographic monomial ordering for canonical polynomial sorting. -/
@[expose] def monoLt : List PrimAtom → List PrimAtom → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs =>
    match abtCmp a.term b.term with
    | .lt => true
    | .gt => false
    | .eq => monoLt as bs

/-- Insert an atom into a sorted monomial product list. -/
@[expose] def insertMonoAtom (a : PrimAtom) : List PrimAtom → List PrimAtom
  | [] => [a]
  | b :: bs =>
    match abtCmp a.term b.term with
    | .gt => b :: insertMonoAtom a bs
    | _ => a :: b :: bs

/-- Multiply two canonical monomials by sorted insertion. -/
@[expose] def mulMono : List PrimAtom → List PrimAtom → List PrimAtom
  | [], m₂ => m₂
  | a :: as, m₂ => insertMonoAtom a (mulMono as m₂)

/-- Canonical ring polynomial: list of `(coeff : UInt64, monomial : List PrimAtom)` terms. -/
abbrev PrimPoly := List (UInt64 × List PrimAtom)

/-- Add a single term `(c, m)` into a canonical polynomial, coalescing equal monomials and
dropping zero-coefficient terms. -/
@[expose] def addPolyTerm (c : UInt64) (m : List PrimAtom) : PrimPoly → PrimPoly
  | [] => if decide (c = 0) then [] else [(c, m)]
  | (c₀, m₀) :: rest =>
    if decide (c = 0) then
      (c₀, m₀) :: rest
    else if monoEq m m₀ then
      let c' := c + c₀
      if decide (c' = 0) then rest else (c', m₀) :: rest
    else if monoLt m m₀ then
      (c, m) :: (c₀, m₀) :: rest
    else
      (c₀, m₀) :: addPolyTerm c m rest

/-- Add two canonical polynomials. -/
@[expose] def addPoly : PrimPoly → PrimPoly → PrimPoly
  | [], p₂ => p₂
  | (c, m) :: rest, p₂ => addPolyTerm c m (addPoly rest p₂)

/-- Multiply a canonical polynomial by a single term `(c, m)`. -/
@[expose] def mulPolyTerm (c : UInt64) (m : List PrimAtom) : PrimPoly → PrimPoly
  | [] => []
  | (c₀, m₀) :: rest => addPolyTerm (c * c₀) (mulMono m m₀) (mulPolyTerm c m rest)

/-- Multiply two canonical polynomials. -/
@[expose] def mulPoly : PrimPoly → PrimPoly → PrimPoly
  | [], _ => []
  | (c, m) :: rest, p₂ => addPoly (mulPolyTerm c m p₂) (mulPoly rest p₂)

/-- Reify a monomial back into a `Prim64` product `ABT`. -/
@[expose] def monoToABT : List PrimAtom → ABT
  | [] => mkPrimLit 1
  | a :: ms => mkPrimBin .mul a.term (monoToABT ms)

/-- Reify a polynomial term `(c, m)` into `c * monoToABT m`. -/
@[expose] def polyTermToABT (c : UInt64) (m : List PrimAtom) : ABT :=
  mkPrimBin .mul (mkPrimLit c) (monoToABT m)

/-- Reify a canonical polynomial back into a `Prim64` sum-of-products `ABT`. -/
@[expose] def polyToABT : PrimPoly → ABT
  | [] => mkPrimLit 0
  | (c, m) :: rest => mkPrimBin .add (polyTermToABT c m) (polyToABT rest)

/-- Normalize a scalar word whose entire syntax has passed the purity check. -/
@[expose] def normPolyOfPure : (t : ABT) → isPurePrim64Term t = true → PrimPoly
  | .bvar i, _ => [(1, [.bvar i])]
  | .node op ks, ht =>
    match op with
    | .Prim64 (.lit w) => addPolyTerm w [] []
    | .Prim64 (.bin .add) =>
      match ks with
      | .cons _ a (.cons _ b .nil) =>
        addPoly (normPolyOfPure a (Bool.left_eq_true_of_and_eq_true ht))
          (normPolyOfPure b (Bool.right_eq_true_of_and_eq_true ht))
    | .Prim64 (.bin .mul) =>
      match ks with
      | .cons _ a (.cons _ b .nil) =>
        mulPoly (normPolyOfPure a (Bool.left_eq_true_of_and_eq_true ht))
          (normPolyOfPure b (Bool.right_eq_true_of_and_eq_true ht))
    | .Prim64 (.bin .sub) =>
      match ks with
      | .cons _ a (.cons _ b .nil) =>
        addPoly (normPolyOfPure a (Bool.left_eq_true_of_and_eq_true ht))
          (mulPolyTerm (0 - 1) [] (normPolyOfPure b (Bool.right_eq_true_of_and_eq_true ht)))
    | other => [(1, [⟨.node other ks, ht⟩])]

/-- Reject a non-word before evaluating any ring operations on it, including
cases where a zero coefficient would otherwise hide a forbidden operand. -/
@[expose] def normPoly (t : ABT) : Option PrimPoly :=
  if h : isPurePrim64Term t then some (normPolyOfPure t h) else none

/-- The acceptance domain is exactly the public scalar syntax. -/
theorem normPoly_isSome (t : ABT) : (normPoly t).isSome = isPurePrim64Term t := by
  unfold normPoly
  split
  · rename_i hp
    exact hp.symm
  · rename_i hp
    exact (Bool.eq_false_iff.mpr hp).symm

/-- Decidable equality on canonical `PrimPoly` values. -/
@[expose] def polyEq : PrimPoly → PrimPoly → Bool
  | [], [] => true
  | (c₁, m₁) :: p₁, (c₂, m₂) :: p₂ => decide (c₁ = c₂) && monoEq m₁ m₂ && polyEq p₁ p₂
  | _, _ => false

/-- Reflection succeeds only for a pair of normalized public words. -/
@[expose] def normPolyEq (lhs rhs : ABT) : Bool :=
  match normPoly lhs, normPoly rhs with
  | some p, some q => polyEq p q
  | _, _ => false

/-- Each supplied child index discharges one pair against an earlier tape slot.
An omitted suffix must be structurally reflexive, independently of binder counts. -/
@[expose] def checkConvTapeKids (A : CamArena) (verified : Array (Nat × Nat)) :
    {ks : List Nat} → ScopedKids ks → ScopedKids ks → List Nat → Bool
  | _, .nil, .nil, idxs => idxs.isEmpty
  | _, .cons _ b₁ r₁, .cons _ b₂ r₂, idxs =>
    match idxs with
    | [] => abtEq b₁ b₂ && checkConvTapeKids A verified r₁ r₂ []
    | idx :: restIdxs =>
      match verified[idx]? with
      | none => false
      | some (cL, cR) =>
        match arenaGet? A cL, arenaGet? A cR with
        | some tL, some tR =>
          (tL == b₁) && (tR == b₂) && checkConvTapeKids A verified r₁ r₂ restIdxs
        | _, _ => false

/-- Omitting child proofs checks precisely structural equality of the entire
remaining spine, for every binder shape. -/
theorem checkConvTapeKids_omitted (A : CamArena) (verified : Array (Nat × Nat)) :
    {ks : List Nat} → (xs ys : ScopedKids ks) →
      checkConvTapeKids A verified xs ys [] = scopedKidsEq xs ys
  | _, .nil, .nil => rfl
  | _, .cons _ a xs, .cons _ b ys =>
    congrArg (fun ok => abtEq a b && ok) (checkConvTapeKids_omitted A verified xs ys)

/-! ### Lazy scope projection for the zero-cutoff β fast path

Only the saturated depth field is observed. Compute that projection of the
packed summary directly, avoiding both hash computation and temporary child
lists. The same lift keeps overflow sticky under arbitrarily many binders. -/

mutual
  @[expose] def convDepth : ABT → Nat
    | .bvar i => CamSummary64v2.capFreeDepth16 (i + 1)
    | .node _ ks => convDepthKids ks

  @[expose] def convDepthKids : {ns : List Nat} → ScopedKids ns → Nat
    | _, .nil => 0
    | _, .cons k b rest =>
      CamSummary64.natMax (CamSummary64v2.liftFreeDepth k (convDepth b)) (convDepthKids rest)
end

mutual
  theorem convDepth_eq : (t : ABT) → convDepth t = (summaryV2Of t).freeDepth16
    | .bvar _ => rfl
    | .node _ ks => convDepthKids_eq ks

  theorem convDepthKids_eq : {ns : List Nat} → (ks : ScopedKids ns) →
      convDepthKids ks = (CamSummary64v2.foldChildrenV2 (summaryV2Kids ks)).1
    | _, .nil => rfl
    | _, .cons k b rest => by
      rw [convDepthKids, convDepth_eq b, convDepthKids_eq rest]
      rfl
end

/-- A certified lazy depth field per collision-resolved arena handle. -/
structure ConvHeaderBank (A : CamArena) where
  slots : Thunk (Array (Thunk Nat))
  size_eq : slots.get.size = A.size
  correct : ∀ i : Fin A.size,
    (slots.get[i.val]'(Nat.lt_of_lt_of_eq i.isLt size_eq.symm)).get = convDepth (A.nodeAt i)

/-- Allocate the shared array on the first β step. Each demanded slot is
filled once, even when many conversion steps reuse the same body. -/
@[expose] def convHeaders (A : CamArena) : ConvHeaderBank A :=
  let pack := fun i : Fin A.size => Thunk.mk fun _ => convDepth (A.nodeAt i)
  ⟨Thunk.mk (fun _ => Array.ofFn pack), Array.size_ofFn, by
    intro i
    change ((Array.ofFn pack)[i.val]'(by rw [Array.size_ofFn]; exact i.isLt)).get = _
    rw [Aurora.Prelude.arrayGetOfFn]
    rfl⟩

/-- Compare the three child slots directly. Reconstructing a fresh outer node
would obscure the pointer identities supplied by the arena. -/
@[expose] def checkBetaInput (lhs : ABT) (pol : SysDPolarity) (prod ty body : ABT) : Bool :=
  match lhs with
  | .node (.Cut p) ks =>
    let (a, b, c) := unpackCutKids ks
    decide (p = pol) && sharedChildEq a prod && sharedChildEq b ty && sharedChildEq c body
  | _ => false

theorem checkBetaInput_iff (lhs : ABT) (pol : SysDPolarity) (prod ty body : ABT) :
    checkBetaInput lhs pol prod ty body = true ↔
      lhs = .node (.Cut pol) (.cons 0 prod (.cons 0 ty (.cons 1 body .nil))) := by
  constructor
  · intro h
    cases lhs with
    | bvar => cases h
    | node op ks =>
      cases op with
      | Cut p =>
        match ks with
        | .cons _ a (.cons _ b (.cons _ c .nil)) =>
          simp only [checkBetaInput, unpackCutKids, Bool.and_eq_true, decide_eq_true_eq] at h
          rw [h.1.1.1, eq_of_abtEq h.1.1.2, eq_of_abtEq h.1.2, eq_of_abtEq h.2]
      | _ => cases h
  · rintro rfl
    simp only [checkBetaInput, unpackCutKids, sharedChildEq, withPtrEq, abtEq_refl,
      decide_true, Bool.and_self]

private theorem handle_beq (A : CamArena) (rhsH h : Nat) (rhs : ABT)
    (ok : arenaGet? A rhsH = some rhs) (hi : h < A.size) :
    (rhsH == h) = (rhs == A.nodeAt ⟨h, hi⟩) := by
  unfold arenaGet? at ok
  split at ok
  · rename_i hr
    cases Option.some.inj ok
    apply Bool.eq_iff_iff.mpr
    rw [beq_iff_eq]
    constructor
    · rintro rfl
      exact abtEq_refl _
    · intro eq
      exact congrArg Fin.val (A.noDupNodes ⟨rhsH, hr⟩ ⟨h, hi⟩ (eq_of_abtEq eq))
  · cases ok

/-- The zero cutoff reduces the packed test to a single zero comparison.
A closed result is the old handle itself. Open and saturated slots take
the ordinary substitution path with no second summary traversal. -/
@[expose] def checkBetaResult (A : CamArena) (bank : Option (ConvHeaderBank A))
    (h rhsH : Nat) (prod rhs : ABT) : Bool :=
  if hi : h < A.size then
    let i : Fin A.size := ⟨h, hi⟩
    match bank with
    | none => rhs == substAt 0 prod (A.nodeAt i)
    | some headers =>
      let depth := (headers.slots.get[i.val]'(Nat.lt_of_lt_of_eq i.isLt headers.size_eq.symm)).get
      if depth = 0 then rhsH == h
      else rhs == substAt 0 prod (A.nodeAt i)
  else false

theorem checkBetaResult_eq (A : CamArena) (bank : Option (ConvHeaderBank A))
    (h rhsH : Nat) (prod rhs body : ABT) (ok : arenaGet? A h = some body)
    (hr : arenaGet? A rhsH = some rhs) :
    checkBetaResult A bank h rhsH prod rhs = (rhs == substAt 0 prod body) := by
  unfold arenaGet? at ok
  split at ok
  · rename_i hi
    cases Option.some.inj ok
    cases bank with
    | none => simp only [checkBetaResult, hi, ↓reduceDIte]
    | some headers =>
      have hw : (headers.slots.get[h]'(Nat.lt_of_lt_of_eq hi headers.size_eq.symm)).get =
          convDepth (A.nodeAt ⟨h, hi⟩) := headers.correct ⟨h, hi⟩
      simp only [checkBetaResult, hi, ↓reduceDIte, hw]
      split
      · rename_i hz
        rw [convDepth_eq] at hz
        have closed := ((camSummary64v2_closed_iff_freeDepth_zero _).mp hz).1
        rw [substAt, closed_subst_bypass _ _ closed]
        exact handle_beq A rhsH h rhs hr hi
      · rfl
  · cases ok

/-- Check one `ConvTapeStep` in a single bottom-up pass against previously verified handles `verified`.
Note `.trans` compares intermediate `CamArena` handles `b1H == b2H` in $O(1)$ without deep `abtEq`,
`.sweepCong` runs 1-pass bottom-up union-find congruence closure, `.normEval` evaluates closed
`Prim64` trees reflectively, and `.normPolyEq` checks commutative-ring polynomial normal forms. -/
@[expose] def checkConvTapeStep (A : CamArena) (E : GlobalEnv) (U : UnfoldSet)
    (verified : Array (Nat × Nat)) (step : ConvTapeStep)
    (bank : Option (ConvHeaderBank A) := none) : Option (Nat × Nat) :=
  match step with
  | .refl nodeH =>
    match arenaGet? A nodeH with
    | some _ => some (nodeH, nodeH)
    | none => none
  | .symm prevIdx =>
    match verified[prevIdx]? with
    | some (aH, bH) => some (bH, aH)
    | none => none
  | .trans leftIdx rightIdx =>
    match verified[leftIdx]?, verified[rightIdx]? with
    | some (aH, b1H), some (b2H, cH) =>
      if b1H == b2H then some (aH, cH) else none
    | _, _ => none
  | .congKids op lhsH rhsH childTapeIdxs =>
    match arenaGet? A lhsH, arenaGet? A rhsH with
    | some (.node op₁ ks₁), some (.node op₂ ks₂) =>
      if h1 : op₁ = op then
        if h2 : op₂ = op then
          if checkConvTapeKids A verified (h1 ▸ ks₁) (h2 ▸ ks₂) childTapeIdxs then
            some (lhsH, rhsH)
          else
            none
        else none
      else none
    | _, _ => none
  | .betaCut pol lhsH rhsH prodH tyH consBodyH =>
    match arenaGet? A prodH, arenaGet? A tyH, arenaGet? A consBodyH,
          arenaGet? A lhsH, arenaGet? A rhsH with
    | some prod, some ty, some consBody, some lhs, some rhs =>
      if betaCutAllowed pol prod && checkBetaInput lhs pol prod ty consBody &&
          checkBetaResult A bank consBodyH rhsH prod rhs then
        some (lhsH, rhsH)
      else none
    | _, _, _, _, _ => none
  | .deltaUnfold sym lhsH rhsH =>
    match E sym.id, arenaGet? A lhsH, arenaGet? A rhsH with
    | some (body, envSealed), some lhs, some rhs =>
      let allowed := if envSealed then U sym.id else true
      if allowed && (lhs == .node (.Const sym) .nil) && (rhs == body) then
        some (lhsH, rhsH)
      else
        none
    | _, _, _ => none
  | .prim64Bin op w₁ w₂ lhsH rhsH =>
    match arenaGet? A lhsH, arenaGet? A rhsH with
    | some lhs, some rhs =>
      let expL : ABT :=
        .node (.Prim64 (.bin op))
          (.cons 0 (.node (.Prim64 (.lit w₁)) .nil)
            (.cons 0 (.node (.Prim64 (.lit w₂)) .nil) .nil))
      let expR : ABT := .node (.Prim64 (.lit (op.eval w₁ w₂))) .nil
      if (lhs == expL) && (rhs == expR) then some (lhsH, rhsH) else none
    | _, _ => none
  | .sweepCong lhsH rhsH =>
    if checkSweepCong A verified lhsH rhsH then some (lhsH, rhsH) else none
  | .normEval lhsH rhsH fuel =>
    match arenaGet? A lhsH, arenaGet? A rhsH with
    | some lhs, some rhs =>
      match evalPrim64 fuel lhs, evalPrim64 fuel rhs with
      | some w₁, some w₂ => if decide (w₁ = w₂) then some (lhsH, rhsH) else none
      | _, _ => none
    | _, _ => none
  | .normPolyEq lhsH rhsH =>
    match arenaGet? A lhsH, arenaGet? A rhsH with
    | some lhs, some rhs =>
      if normPolyEq lhs rhs then some (lhsH, rhsH) else none
    | _, _ => none

/-- Linear single-pass bottom-up loop over `tape : Array ConvTapeStep`, verifying step `i` once
and pushing its validated `(lhsH, rhsH)` handle pair onto `verified` (`0` fuel parameter). -/
@[expose] def runConvTapeCached (A : CamArena) (E : GlobalEnv) (U : UnfoldSet) (bank : ConvHeaderBank A)
    (tape : Array ConvTapeStep) : Nat → Array (Nat × Nat) → Option (Array (Nat × Nat))
  | 0, verified => some verified
  | rem + 1, verified =>
    let idx := tape.size - (rem + 1)
    match tape[idx]? with
    | none => none
    | some step =>
      match checkConvTapeStep A E U verified step (some bank) with
      | none => none
      | some pair => runConvTapeCached A E U bank tape rem (verified.push pair)

@[expose] def runConvTapeLoop (A : CamArena) (E : GlobalEnv) (U : UnfoldSet)
    (tape : Array ConvTapeStep) : Nat → Array (Nat × Nat) → Option (Array (Nat × Nat)) :=
  runConvTapeCached A E U (convHeaders A) tape

/-- **$O(|C|)$ Bottom-Up Memoized `Array` Conversion Tape Checker (`checkConvTape`):**
Verifies every tape instruction exactly once in bottom-up topological order (`j < i`), returning
the final `(lhsH, rhsH)` `CamArena` handle pair on acceptance. -/
@[expose] def checkConvTape (A : CamArena) (E : GlobalEnv) (U : UnfoldSet)
    (tape : Array ConvTapeStep) : Option (Nat × Nat) :=
  match runConvTapeLoop A E U tape tape.size #[] with
  | none => none
  | some verified => verified.back?

end Aurora.Core.Judge

end
