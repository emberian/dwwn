module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.OS.Kernel.CapSpace
public import Aurora.Core.Syntax

public section
namespace Aurora.OS

open Aurora.Core
open Aurora.Core.Umem
open Aurora.Core.Syntax

/-! ## 7. Signed multi-asset deltas, belt headers and framed term digests -/

/-- One signed multi-asset balance delta entry in a `DeltaVec`. -/
structure AssetDelta where
  assetId : Nat
  delta   : Int
  deriving DecidableEq, Repr, Inhabited

/-- Sorted multi-asset signed delta list carried by every `BeltHeader`. -/
abbrev DeltaVec := List AssetDelta

/-- Check whether `DeltaVec` is strictly sorted by ascending `assetId`. -/
@[expose] def deltaVecSorted : DeltaVec → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a.assetId < b.assetId) && deltaVecSorted (b :: rest)

/-- Lookup signed delta for `assetId` (`0` if absent). -/
@[expose] def deltaVecLookup (v : DeltaVec) (assetId : Nat) : Int :=
  match v with
  | [] => 0
  | e :: rest => if e.assetId == assetId then e.delta else deltaVecLookup rest assetId

/-- Sorted merge-addition of two multi-asset `DeltaVec`s, canceling exact zero-sum entries. -/
@[expose] def deltaVecAdd : DeltaVec → DeltaVec → DeltaVec
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys =>
    if x.assetId < y.assetId then
      x :: deltaVecAdd xs (y :: ys)
    else if y.assetId < x.assetId then
      y :: deltaVecAdd (x :: xs) ys
    else
      let s := x.delta + y.delta
      if s == 0 then deltaVecAdd xs ys
      else { assetId := x.assetId, delta := s } :: deltaVecAdd xs ys

abbrev AssetId := Nat

/-- Each participant presents a canonical vector. Balances are checked
independently in each asset's units across all participants. -/
@[expose] def DeltaVecsBalanced (vs : List DeltaVec) : Prop :=
  (∀ v ∈ vs, deltaVecSorted v = true) ∧
  ∀ a : AssetId, (vs.map (deltaVecLookup · a)).foldl (· + ·) 0 = 0

@[expose] def checkDeltaVecsBalanced (vs : List DeltaVec) : Bool :=
  vs.all deltaVecSorted && vs.flatten.all fun e =>
    (vs.map (deltaVecLookup · e.assetId)).foldl (· + ·) 0 == 0

private theorem lookup_absent (a : AssetId) (v : DeltaVec)
    (h : ∀ e ∈ v, e.assetId ≠ a) : deltaVecLookup v a = 0 := by
  induction v with
  | nil => rfl
  | cons e v ih =>
    rw [deltaVecLookup, ite_eq_right (fun he => h e (.head _) (beq_iff_eq.mp he))]
    exact ih (fun x hx => h x (.tail _ hx))

private theorem balance_absent (a : AssetId) (vs : List DeltaVec)
    (h : ¬∃ e ∈ vs.flatten, e.assetId = a) :
    (vs.map (deltaVecLookup · a)).foldl (· + ·) 0 = 0 := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    have h0 := lookup_absent a v fun e he ha =>
      h ⟨e, List.mem_flatten.mpr ⟨v, .head _, he⟩, ha⟩
    simp only [List.map_cons, List.foldl_cons, h0, Int.add_zero]
    apply ih
    rintro ⟨e, he, ha⟩
    exact h ⟨e, by rw [List.flatten_cons]; exact List.mem_append_right _ he, ha⟩

theorem checkDeltaVecsBalanced_iff (vs : List DeltaVec) :
    checkDeltaVecsBalanced vs = true ↔ DeltaVecsBalanced vs := by
  simp only [checkDeltaVecsBalanced, DeltaVecsBalanced, Bool.and_eq_true, List.all_eq_true,
    beq_iff_eq]
  constructor
  · rintro ⟨hs, h⟩
    refine ⟨hs, fun a => ?_⟩
    by_cases found : ∃ e ∈ vs.flatten, e.assetId = a
    · obtain ⟨e, he, rfl⟩ := found
      exact h e he
    · exact balance_absent a vs found
  · exact fun h => ⟨h.1, fun e _ => h.2 e.assetId⟩

theorem checkDeltaVecsBalanced_sound (vs : List DeltaVec)
    (h : checkDeltaVecsBalanced vs = true) : DeltaVecsBalanced vs :=
  (checkDeltaVecsBalanced_iff vs).mp h

theorem checkDeltaVecsBalanced_complete (vs : List DeltaVec) (h : DeltaVecsBalanced vs) :
    checkDeltaVecsBalanced vs = true := (checkDeltaVecsBalanced_iff vs).mpr h

theorem deltaVecsBalanced_closed_witness :
    DeltaVecsBalanced [[⟨0, 5⟩, ⟨1, -5⟩], [⟨0, -5⟩, ⟨1, 5⟩]] :=
  checkDeltaVecsBalanced_sound _ (by decide)

theorem deltaVecs_reject_cross_asset_burn :
    checkDeltaVecsBalanced [[⟨0, 5⟩, ⟨1, -5⟩]] = false := by decide

theorem deltaVecs_reject_noncanonical :
    checkDeltaVecsBalanced [[⟨0, 0⟩, ⟨0, 0⟩]] = false ∧
    checkDeltaVecsBalanced [[⟨1, 0⟩, ⟨0, 0⟩]] = false := by decide

/-- Settlement batches compose without mixing denominations. -/
theorem deltaVecsBalanced_append {xs ys : List DeltaVec}
    (hx : DeltaVecsBalanced xs) (hy : DeltaVecsBalanced ys) : DeltaVecsBalanced (xs ++ ys) := by
  constructor
  · intro v hv
    exact (List.mem_append.mp hv).elim (hx.1 v) (hy.1 v)
  · intro a
    rw [List.map_append, List.foldl_append, hx.2 a, hy.2 a]

/-- Escrow-bounded non-negativity predicate: no asset delta drives an account's escrow negative. -/
@[expose] def DeltaVecEscrowBounded (escrow : Nat → Int) (v : DeltaVec) : Prop :=
  ∀ e, e ∈ v → 0 ≤ escrow e.assetId + e.delta

/-- Closed non-vacuous witness establishing `DeltaVecEscrowBounded`. -/
theorem deltaVecEscrowBounded_closed_witness :
    DeltaVecEscrowBounded (fun _ => 10) [⟨0, 5⟩, ⟨1, -5⟩] := by
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl <;> decide

/-- Monotonic `BeltLatch` sequence header binding `(lairId, seq, stateDigest, deltaVec)`. -/
structure BeltHeader where
  lairId      : Nat
  seq         : Nat
  stateDigest : Digest256
  deltaVec    : DeltaVec
  deriving DecidableEq, Repr

/-- The host supplies verification against the trusted key for the lair.
The signed message is the entire typed header, including all asset deltas. -/
@[expose] def detectEquivocation {Signature : Type}
    (verify : BeltHeader → Signature → Bool)
    (h₁ h₂ : BeltHeader) (s₁ s₂ : Signature) : Bool :=
  verify h₁ s₁ && verify h₂ s₂ &&
  (h₁.lairId == h₂.lairId) && (h₁.seq == h₂.seq) &&
    !((h₁.stateDigest == h₂.stateDigest) && (h₁.deltaVec == h₂.deltaVec))

theorem detectEquivocation_rejects_unsigned {Signature : Type}
    (verify : BeltHeader → Signature → Bool)
    (a b : BeltHeader) (s t : Signature) (bad : verify a s = false ∨ verify b t = false) :
    detectEquivocation verify a b s t = false := by
  rcases bad with h | h <;> simp [detectEquivocation, h]

theorem detectEquivocation_never_slashes_honest {Signature : Type}
    (verify : BeltHeader → Signature → Bool) (sig₁ sig₂ : Signature)
    (lairId : Nat) (hist : Nat → Digest256 × DeltaVec) (s₁ s₂ : Nat) :
    let h₁ : BeltHeader := ⟨lairId, s₁, (hist s₁).1, (hist s₁).2⟩
    let h₂ : BeltHeader := ⟨lairId, s₂, (hist s₂).1, (hist s₂).2⟩
    detectEquivocation verify h₁ h₂ sig₁ sig₂ = false := by
  by_cases h : s₁ = s₂
  · subst s₂; simp [detectEquivocation]
  · simp [detectEquivocation, h]

/-- Authenticate all submissions before settlement. -/
@[expose] def checkBeltSettlement {Signature : Type}
    (verify : BeltHeader → Signature → Bool) (batch : List (BeltHeader × Signature)) : Bool :=
  batch.all (fun x => verify x.1 x.2) && checkDeltaVecsBalanced (batch.map (·.1.deltaVec))

theorem checkBeltSettlement_sound {Signature : Type}
    (verify : BeltHeader → Signature → Bool) (batch : List (BeltHeader × Signature))
    (h : checkBeltSettlement verify batch = true) :
    (∀ x ∈ batch, verify x.1 x.2 = true) ∧ DeltaVecsBalanced (batch.map (·.1.deltaVec)) := by
  rw [checkBeltSettlement, Bool.and_eq_true, List.all_eq_true, checkDeltaVecsBalanced_iff] at h
  exact h

/-- Non-negative cost weights combining dynamic WCET and static circuit metrics. -/
structure CostWeights where
  wWcet       : Nat
  wCells      : Nat
  wDegree     : Nat
  wLookups    : Nat
  wBridgeCuts : Nat
  deriving DecidableEq, Repr, Inhabited

@[expose] def canonicalCostWeights : CostWeights :=
  { wWcet := 1, wCells := 10, wDegree := 4, wLookups := 3, wBridgeCuts := 5 }

/-- Structural hashing needs a stable regime identifier even for two rings sharing
a challenge codec. The identifier is local to the trusted algebraic signature. -/
class DigestRegime (Sig : AlgSig) where
  id : Sig.Regime → Nat
  id_injective : ∀ a b, id a = id b → a = b

instance stdDigestRegime : DigestRegime stdAlgSig where
  id r := (stdAlgSig.challengeCodec r).tagWord.toNat
  id_injective := by
    intro a b h
    change StdRegime at a b
    cases a <;> cases b <;> first | rfl | cases h

/-- Absorb four words per call. The length in the initial block distinguishes
trailing zeros from padding, including an empty list from a zero word. -/
@[expose] def absorbDigestWords (H : Digest256 → Digest256 → Digest256) :
    Digest256 → List UInt64 → Digest256
  | acc, [] => acc
  | acc, [a] => H acc ⟨a, 0, 0, 0⟩
  | acc, [a,b] => H acc ⟨a, b, 0, 0⟩
  | acc, [a,b,c] => H acc ⟨a, b, c, 0⟩
  | acc, a :: b :: c :: d :: rest => absorbDigestWords H (H acc ⟨a,b,c,d⟩) rest

/-- Constructor domain and variable-width word count precede the payload. -/
@[expose] def foldWordsDigest256 (tag : UInt64) (ws : List UInt64)
    (H : Digest256 → Digest256 → Digest256 := defaultCompress256) : Digest256 :=
  absorbDigestWords H ⟨0x415354, tag, 0, 0⟩ (ABT.encodeCount ws.length ++ ws)

/-- The fixed-width leaf API uses the same framing as other AST payloads. -/
@[expose] def tagDigest256 (tag a b c : UInt64) : Digest256 :=
  foldWordsDigest256 tag [a,b,c]

/-- Exact de Bruijn index of a `PhiVar`. -/
@[expose] def phiVarIndex {Sig : AlgSig} {Φ : List (Ty Sig × SecrecyLabel)}
    {ty : Ty Sig} {sec : SecrecyLabel} : PhiVar Φ ty sec → Nat
  | .here _ => 0
  | .there v => 1 + phiVarIndex v

/-- Exact de Bruijn index of a `DeltaVar`. -/
@[expose] def deltaVarIndex {Sig : AlgSig} {Δ : List (BindEntry Sig)}
    {ty : Ty Sig} {sec : SecrecyLabel} : DeltaVar Δ ty sec → Nat
  | .here _ _ _ => 0
  | .there _ v => 1 + deltaVarIndex v

/-- Injectively tag each `BvBinOp` discriminant. -/
@[expose] def bvBinOpTag : BvBinOp → UInt64
  | .add    => 0
  | .sub    => 1
  | .mul    => 2
  | .bitXor => 3
  | .bitAnd => 4

/-- Injectively tag each `AlgBinOp` discriminant. -/
@[expose] def algBinOpTag : AlgBinOp → UInt64
  | .add => 0
  | .sub => 1
  | .mul => 2

/-- Injectively tag each `CommitHolder` discriminant. -/
@[expose] def commitHolderTag : CommitHolder → UInt64
  | .localProver     => 0
  | .blindedTwoParty => 1
  | .offlineDA       => 2

/-- Structural AST node count of an `Aurora.Core.Syntax.Expr`. -/
@[expose] def exprNodeCount {Sig : AlgSig} {Φ : List (Ty Sig × SecrecyLabel)}
    {Δ : List (BindEntry Sig)} {ty : Ty Sig} {sec : SecrecyLabel} :
    Expr Sig Φ Δ ty sec → Nat
  | .litUnit _ | .litBool _ _ | .litWord _ _ | .litAddr _ _ | .litCap _ _ | .litAlg _ _ _
  | .phiVar _ _ | .deltaVar _ => 1
  | .weakenSec _ e | .wordToAddr e | .addrOffset _ e | .algNeg e | .algScale _ e
  | .inl e | .inr e | .readCommitted e | .virtLift _ e | .virtPullbackLin _ e | .forceVirt e =>
    1 + exprNodeCount e
  | .bvBin _ _ a b | .bvUlt _ a b | .algBin _ _ a b | .pair _ a b | .virtAdd _ a b | .virtMul _ a b =>
    1 + exprNodeCount a + exprNodeCount b

/-- Structural AST node count of a `RegWriteBatch` (counting every `(regId, val)` entry). -/
@[expose] def regWriteBatchNodeCount {Sig : AlgSig} {Φ : List (Ty Sig × SecrecyLabel)} :
    {Δ : List (BindEntry Sig)} → RegWriteBatch Sig Φ Δ → Nat
  | _, .nil _ => 0
  | _, .cons _ _ val rest => 1 + exprNodeCount val + regWriteBatchNodeCount rest

/-- Structural AST node count of an `Aurora.Core.Syntax.Term` (strictly `≥ 1`). -/
@[expose] def termNodeCount {Sig : AlgSig} {Φ : List (Ty Sig × SecrecyLabel)}
    {Δ : List (BindEntry Sig)} {pIn pOut : Nat} {ty : Ty Sig} {sec : SecrecyLabel} :
    Term Sig Φ Δ pIn pOut ty sec → Nat
  | .ret _ e => 1 + exprNodeCount e
  | .letNeed _ _ _ rhs body => 1 + exprNodeCount rhs + termNodeCount body
  | .letPhi _ rhs body => 1 + termNodeCount rhs + termNodeCount body
  | .letPair _ _ _ _ _ scrut body => 1 + exprNodeCount scrut + termNodeCount body
  | .shiftCommit _ _ _ _ _ rhs body => 1 + exprNodeCount rhs + termNodeCount body
  | .squeezeChallenge _ _ _ body => 1 + termNodeCount body
  | .readReg _ _ _ body => 1 + termNodeCount body
  | .readPc _ _ body => 1 + termNodeCount body
  | .memLoad _ _ _ _ _ addr body => 1 + exprNodeCount addr + termNodeCount body
  | .memStore _ _ _ _ addr val body => 1 + exprNodeCount addr + exprNodeCount val + termNodeCount body
  | .specCapCheck _ _ _ cap onPass => 1 + exprNodeCount cap + termNodeCount onPass
  | .parCommit _ _ rw nextPc _ body =>
    let pcN := match nextPc with | none => 0 | some e => exprNodeCount e
    1 + regWriteBatchNodeCount rw + pcN + termNodeCount body
  | .gammaMux _ cond tBr eBr | .caseSum _ _ _ _ _ cond tBr eBr =>
    1 + exprNodeCount cond + termNodeCount tBr + termNodeCount eBr
  | .thetaLoop _ _ init step cont => 1 + exprNodeCount init + termNodeCount step + termNodeCount cont
  | .bridgeCut _ _ _ _ _ _ _ bits body => 1 + exprNodeCount bits + termNodeCount body
  | .parkCut _ _ _ _ _ _ _ posW => 1 + exprNodeCount posW
  | .fillCut _ _ _ _ _ _ half plug body => 1 + exprNodeCount half + exprNodeCount plug + termNodeCount body

theorem termNodeCount_pos {Sig : AlgSig} {Φ : List (Ty Sig × SecrecyLabel)}
    {Δ : List (BindEntry Sig)} {pIn pOut : Nat} {ty : Ty Sig} {sec : SecrecyLabel}
    (t : Term Sig Φ Δ pIn pOut ty sec) : 1 ≤ termNodeCount t := by
  cases t <;> simp only [termNodeCount] <;> omega

/-! The Merkle preimage records the constructor and all value fields, with a fixed
child arity per constructor. Proofs are erased. The typed environment is fixed by
the caller. We record the resource allocation at splits and types where they
cannot be inferred from the children (variables, sum injections, parked demands).
Use the same self-delimiting natural encoding as the arena, even inside plugs. -/

section
open Aurora.Core.ABT (encodeCount)

/-- Base-2^64 natural limbs, framed by their exact count. -/
@[expose] def framedNat (n : Nat) : List UInt64 :=
  let limbs := natToWords n
  encodeCount limbs.length ++ limbs

private theorem natToWordsAux_agrees (fuel n : Nat) (h : n < 2 ^ fuel) :
    natToWordsAux fuel n = ABT.natLimbs n := by
  induction fuel generalizing n with
  | zero =>
    have hn : n = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h)
    subst n
    rw [ABT.natLimbs]
    rfl
  | succ fuel ih =>
    rw [natToWordsAux, ABT.natLimbs]
    simp only [beq_iff_eq]
    split
    · rfl
    · apply congrArg (List.cons _)
      apply ih
      apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 18446744073709551616)).mpr
      rw [Nat.pow_succ] at h
      exact Nat.lt_of_lt_of_le h (Nat.mul_le_mul_left _ (by decide))

/-- The structurally recursive encoder used for reduction agrees with the
arena's variable-width identifier encoding, at every magnitude. -/
theorem framedNat_agrees (n : Nat) : framedNat n = ABT.encodeNatLimbs n := by
  have h : n < 2 ^ (n.log2 + 1) := by
    by_cases hz : n = 0
    · subst n; decide
    · exact (Nat.log2_lt hz).mp (Nat.lt_succ_self _)
  simp only [framedNat, natToWords, ABT.encodeNatLimbs, natToWordsAux_agrees _ _ h]

theorem framedNat_injective {a b : Nat} (h : framedNat a = framedNat b) : a = b := by
  rw [framedNat_agrees, framedNat_agrees] at h
  exact ABT.encodeNatLimbs_injective h

@[expose] def gradeTag : FIPGrade → UInt64
  | .zero => 0
  | .uniq => 1
  | .lin => 2
  | .linExact => 3
  | .omega => 4
  | .bot => 5

@[expose] def secTag : SecrecyLabel → UInt64
  | .pub => 0
  | .hid => 1

@[expose] def splitWords {Sig : AlgSig} {left right whole : List (BindEntry Sig)}
    (_ : SplitCtx left right whole) : List UInt64 :=
  encodeCount whole.length ++ left.map (gradeTag ·.grade) ++ right.map (gradeTag ·.grade)

@[expose] def capWords (c : CapVal) : List UInt64 :=
  framedNat c.nodeId ++ framedNat c.bankId ++
  [c.rightsBits.toUInt64] ++ framedNat c.guardBits ++ framedNat c.guardLen

variable {Sig : AlgSig} [DigestRegime Sig]

@[expose] def regimeWords (r : Sig.Regime) : List UInt64 :=
  framedNat (DigestRegime.id (Sig := Sig) r)

theorem regimeWords_injective {a b : Sig.Regime}
    (h : regimeWords a = regimeWords b) : a = b :=
  DigestRegime.id_injective (Sig := Sig) a b (framedNat_injective h)

/-- Prefix code for the type of a typed payload. Constructor arities determine
the end of each subtree, including the left operand of a product or sum. -/
@[expose] def structuralTypeWords : Ty Sig → List UInt64
  | .unit => [0]
  | .bool => [1]
  | .word w => 2 :: framedNat w
  | .addr => [3]
  | .cap => [4]
  | .alg r => 5 :: regimeWords r
  | .prod a b => 6 :: (structuralTypeWords a ++ structuralTypeWords b)
  | .sum a b => 7 :: (structuralTypeWords a ++ structuralTypeWords b)
  | .downPos a => 8 :: structuralTypeWords a
  | .upNeg r => 9 :: regimeWords r
  | .sharedNeed a => 10 :: structuralTypeWords a
  | .coCut a b => 11 :: (structuralTypeWords a ++ structuralTypeWords b)

/-- Typed, self-delimiting value encoding. In particular, the machine transcript's
word-sized capability and slot fields are insufficient for a structural digest. -/
@[expose] def structuralValueWords : (t : Ty Sig) → t.denote → List UInt64
  | .unit, () => []
  | .bool, b => match b with | true => [1] | false => [0]
  | .word _, v => framedNat v.toNat
  | .addr, v => [UInt64.ofBitVec v]
  | .cap, c => capWords c
  | .alg r, x => Ty.cutFrame [] (Sig.encodeWords r x)
  | .prod a b, (x, y) => structuralValueWords a x ++ structuralValueWords b y
  | .sum a _, .inl x => 0 :: structuralValueWords a x
  | .sum _ b, .inr y => 1 :: structuralValueWords b y
  | .downPos a, c => framedNat c.phase ++ structuralValueWords a c.val
  | .upNeg r, v => framedNat v.deg ++ Ty.cutFrame [] (Sig.encodeWords r v.val)
  | .sharedNeed a, x => structuralValueWords a x
  | .coCut a b, v =>
    framedNat v.slotIdx ++ framedNat v.gen ++ framedNat v.demandTag ++
    Ty.cutOption (v.expectedPlug.map (structuralValueWords b))
      (Ty.cutOption v.demandWords (Ty.cutOption (v.demandHandle.map fun h => [h.raw.toUInt64])
        (structuralValueWords a v.payload)))

@[expose] def exprStructuralDigestWith (H : Digest256 → Digest256 → Digest256)
    {Φ : List (Ty Sig × SecrecyLabel)} {Δ : List (BindEntry Sig)} {ty : Ty Sig} {sec : SecrecyLabel}
    (e : Expr Sig Φ Δ ty sec) : Digest256 :=
  let head := fun tag ws => foldWordsDigest256 tag (secTag sec :: ws) H
  match e with
  | .litUnit _ => head 1 []
  | .litBool b _ => head 2 [if b then 1 else 0]
  | .litWord (w := w) v _ => head 3 (framedNat w ++ framedNat v.toNat)
  | .litAddr a _ => head 4 [UInt64.ofBitVec a]
  | .litCap c _ => head 5 (capWords c)
  | .litAlg r x _ => head 6 (regimeWords r ++ Sig.encodeWords r x)
  | .phiVar v _ => head 7 (framedNat (phiVarIndex v) ++ structuralTypeWords ty)
  | .deltaVar v => head 8 (framedNat (deltaVarIndex v) ++ structuralTypeWords ty)
  | .weakenSec _ x => H (head 9 []) (exprStructuralDigestWith H x)
  | .bvBin op sp a b =>
    H (head 10 (bvBinOpTag op :: splitWords sp))
      (H (exprStructuralDigestWith H a) (exprStructuralDigestWith H b))
  | .bvUlt sp a b =>
    H (head 11 (splitWords sp)) (H (exprStructuralDigestWith H a) (exprStructuralDigestWith H b))
  | .addrOffset off base => H (head 12 [UInt64.ofBitVec off]) (exprStructuralDigestWith H base)
  | .algNeg x => H (head 13 []) (exprStructuralDigestWith H x)
  | .algScale (r := r) coeff x =>
    H (head 14 (regimeWords r ++ Sig.encodeWords r coeff)) (exprStructuralDigestWith H x)
  | .algBin op sp a b =>
    H (head 15 (algBinOpTag op :: splitWords sp))
      (H (exprStructuralDigestWith H a) (exprStructuralDigestWith H b))
  | .pair sp a b =>
    H (head 16 (splitWords sp)) (H (exprStructuralDigestWith H a) (exprStructuralDigestWith H b))
  | .inl (b := b) x => H (head 17 (structuralTypeWords b)) (exprStructuralDigestWith H x)
  | .inr (a := a) x => H (head 18 (structuralTypeWords a)) (exprStructuralDigestWith H x)
  | .readCommitted x => H (head 19 []) (exprStructuralDigestWith H x)
  | .virtLift deg x => H (head 20 (framedNat deg)) (exprStructuralDigestWith H x)
  | .virtPullbackLin (r := r) weight x =>
    H (head 21 (regimeWords r ++ Sig.encodeWords r weight)) (exprStructuralDigestWith H x)
  | .virtAdd sp u v =>
    H (head 22 (splitWords sp)) (H (exprStructuralDigestWith H u) (exprStructuralDigestWith H v))
  | .virtMul sp u v =>
    H (head 23 (splitWords sp)) (H (exprStructuralDigestWith H u) (exprStructuralDigestWith H v))
  | .forceVirt x => H (head 24 []) (exprStructuralDigestWith H x)
  | .wordToAddr x => H (head 25 []) (exprStructuralDigestWith H x)

@[expose] def exprStructuralDigest {Φ : List (Ty Sig × SecrecyLabel)} {Δ : List (BindEntry Sig)}
    {ty : Ty Sig} {sec : SecrecyLabel} (e : Expr Sig Φ Δ ty sec) : Digest256 :=
  exprStructuralDigestWith defaultCompress256 e

/-- Include every write in order, with its exact register ID and resource split. -/
@[expose] def regWriteBatchDigestWith {Φ : List (Ty Sig × SecrecyLabel)}
    (H : Digest256 → Digest256 → Digest256) :
    {Δ : List (BindEntry Sig)} → RegWriteBatch Sig Φ Δ → Digest256
  | _, .nil _ => foldWordsDigest256 200 [] H
  | _, .cons regId sp val rest =>
    H (foldWordsDigest256 201 (framedNat regId ++ splitWords sp) H)
      (H (exprStructuralDigestWith H val) (regWriteBatchDigestWith H rest))

@[expose] def regWriteBatchDigest {Φ : List (Ty Sig × SecrecyLabel)} {Δ : List (BindEntry Sig)}
    (rw : RegWriteBatch Sig Φ Δ) : Digest256 :=
  regWriteBatchDigestWith defaultCompress256 rw

@[expose] def termStructuralDigestWith (H : Digest256 → Digest256 → Digest256)
    {Φ : List (Ty Sig × SecrecyLabel)} {Δ : List (BindEntry Sig)}
    {pIn pOut : Nat} {ty : Ty Sig} {sec : SecrecyLabel}
    (t : Term Sig Φ Δ pIn pOut ty sec) : Digest256 :=
  let head := fun tag ws => foldWordsDigest256 tag
    (secTag sec :: (framedNat pIn ++ framedNat pOut ++ ws)) H
  match t with
  | .ret _ e => H (head 101 []) (exprStructuralDigestWith H e)
  | .letNeed g _ sp rhs body =>
    H (head 102 (gradeTag g :: splitWords sp))
      (H (exprStructuralDigestWith H rhs) (termStructuralDigestWith H body))
  | .letPhi sp rhs body =>
    H (head 103 (splitWords sp)) (H (termStructuralDigestWith H rhs) (termStructuralDigestWith H body))
  | .letPair g₁ g₂ _ _ sp scrut body =>
    H (head 104 (gradeTag g₁ :: gradeTag g₂ :: splitWords sp))
      (H (exprStructuralDigestWith H scrut) (termStructuralDigestWith H body))
  | .shiftCommit holder tagWord g _ sp rhs body =>
    H (head 105 (commitHolderTag holder :: tagWord :: gradeTag g :: splitWords sp))
      (H (exprStructuralDigestWith H rhs) (termStructuralDigestWith H body))
  | .squeezeChallenge r _ codec body =>
    H (head 106 (codec.val.tagWord :: (regimeWords r ++ framedNat (Sig.challengeWords r))))
      (termStructuralDigestWith H body)
  | .readReg regId g _ body =>
    H (head 107 (gradeTag g :: framedNat regId)) (termStructuralDigestWith H body)
  | .readPc g _ body => H (head 108 [gradeTag g]) (termStructuralDigestWith H body)
  | .memLoad space width g _ sp addr body =>
    H (head 109 ([UInt64.ofNat width.byteCount, gradeTag g] ++ framedNat space ++ splitWords sp))
      (H (exprStructuralDigestWith H addr) (termStructuralDigestWith H body))
  | .memStore space width sa sb addr val body =>
    H (head 110 (UInt64.ofNat width.byteCount ::
        (framedNat space ++ splitWords sa ++ splitWords sb)))
      (H (H (exprStructuralDigestWith H addr) (exprStructuralDigestWith H val))
        (termStructuralDigestWith H body))
  | .specCapCheck bank req sp cap onPass =>
    H (head 111 (req.toUInt64 :: (framedNat bank ++ splitWords sp)))
      (H (exprStructuralDigestWith H cap) (termStructuralDigestWith H onPass))
  | .parCommit sa sb rw nextPc _ body =>
    let pcDig := match nextPc with
      | none => foldWordsDigest256 1120 [] H
      | some e => H (foldWordsDigest256 1121 [] H) (exprStructuralDigestWith H e)
    H (head 112 (splitWords sa ++ splitWords sb))
      (H (regWriteBatchDigestWith H rw) (H pcDig (termStructuralDigestWith H body)))
  | .gammaMux sp cond tBr eBr =>
    H (head 113 (splitWords sp))
      (H (exprStructuralDigestWith H cond) (H (termStructuralDigestWith H tBr) (termStructuralDigestWith H eBr)))
  | .caseSum g₁ g₂ _ _ sp scrut left right =>
    H (head 118 (gradeTag g₁ :: gradeTag g₂ :: splitWords sp))
      (H (exprStructuralDigestWith H scrut)
        (H (termStructuralDigestWith H left) (termStructuralDigestWith H right)))
  | .thetaLoop (phaseStride := stride) fuel sp init step cont =>
    H (head 114 (framedNat fuel ++ framedNat stride ++ splitWords sp))
      (H (exprStructuralDigestWith H init)
        (H (termStructuralDigestWith H step) (termStructuralDigestWith H cont)))
  | .bridgeCut r₁ r₂ g₁ g₂ _ _ sp bits body =>
    H (head 115 ([gradeTag g₁, gradeTag g₂] ++ regimeWords r₁ ++ regimeWords r₂ ++ splitWords sp))
      (H (exprStructuralDigestWith H bits) (termStructuralDigestWith H body))
  | .parkCut slotIdx gen dTag negDemand expectedPlug demandWords _ posW =>
    H (head 116 (framedNat slotIdx ++ framedNat gen ++ framedNat dTag ++
        structuralTypeWords negDemand ++ Ty.cutOption (expectedPlug.map (structuralValueWords negDemand))
          (Ty.cutOption demandWords [])))
      (exprStructuralDigestWith H posW)
  | .fillCut g₁ g₂ _ _ sa sb half plug body =>
    H (head 117 ([gradeTag g₁, gradeTag g₂] ++ splitWords sa ++ splitWords sb))
      (H (H (exprStructuralDigestWith H half) (exprStructuralDigestWith H plug))
        (termStructuralDigestWith H body))

/-- Structural Merkle digest used by the upgrade gate. The production instantiation
uses Keccak for every leaf, field block, batch entry and internal node. -/
@[expose] def termStructuralDigest {Φ : List (Ty Sig × SecrecyLabel)}
    {Δ : List (BindEntry Sig)} {pIn pOut : Nat} {ty : Ty Sig} {sec : SecrecyLabel}
    (t : Term Sig Φ Δ pIn pOut ty sec) : Digest256 :=
  termStructuralDigestWith defaultCompress256 t

end

end Aurora.OS
end
