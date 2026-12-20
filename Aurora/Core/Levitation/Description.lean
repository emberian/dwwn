module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.Levitation.Codes
import all Aurora.Core.ABTAndCAM.Kernel
import all Aurora.Core.ABTAndCAM.Codec

/-! # Level-zero descriptions and syntax quotation

The first layer checks descriptions against their own finite code. The
second quotes arbitrary scoped kernel syntax as an object of level zero.
The last part uses the same kernel to encode polarized formulas, with a
partial inverse and an involution on the represented formulas. -/

public section

namespace Aurora.Core.Levitation

open Aurora.Core
open Aurora.Core.GIDesc
open Aurora.Core.ABT
open Aurora.Core.DependentTyping
open Aurora.Core.Judge (mkPrimLit mkPrimBin)
open Aurora.Core.Syntax

/-! ### 2b. Lossless Homoiconic `ABT(KernelOp) ⇄ RawLevTree Nat` Codec & Level-0 Quotation Inside `ABT` -/

/-- Level-0 `LevDescCode` describing `List Nat` (`1 + (Param(0) × Rec)`). -/
@[expose] def natListDescCode : LevDescCode :=
  .sumD .unitD (.prodD (.paramD 0) .recD)

@[expose] def encodeNatListRaw : List Nat → RawLevTree Nat
  | [] => .rInl .rUnit
  | n :: ns => .rInr (.rPair (.rParam n) (.rRoll (encodeNatListRaw ns)))

@[expose] def decodeNatListRaw : RawLevTree Nat → Option (List Nat)
  | .rInl .rUnit => some []
  | .rInr (.rPair (.rParam n) (.rRoll rest)) =>
    match decodeNatListRaw rest with
    | some ns => some (n :: ns)
    | none => none
  | _ => none

theorem decodeNatListRaw_encodeNatListRaw :
    (ns : List Nat) → decodeNatListRaw (encodeNatListRaw ns) = some ns
  | [] => rfl
  | n :: ns => by
    simp [encodeNatListRaw, decodeNatListRaw, decodeNatListRaw_encodeNatListRaw ns]

/-- Pack a flat `List ABT` back into `ScopedKids ks` when lengths match `ks`. -/
@[expose] def packScopedKids : (ks : List Nat) → List ABT → Option (ScopedKids ks)
  | [], [] => some .nil
  | k :: ks, b :: bs =>
    match packScopedKids ks bs with
    | some rest => some (.cons k b rest)
    | none => none
  | _, _ => none

mutual
  /-- Encode any `ABT(KernelOp)` AST losslessly into a Level-0 `RawLevTree Nat`, reusing
  `AuroraOp.kernelFields` single-source from `Aurora.Core.ABTAndCAM`. -/
  @[expose] def encodeABTToRaw : ABT → RawLevTree Nat
    | .bvar idx => .rInl (.rParam idx)
    | .node op kids =>
      .rInr (.rPair (encodeNatListRaw (AuroraOp.kernelFields op)) (encodeKidsToRaw kids))

  @[expose] def encodeKidsToRaw : {ks : List Nat} → ScopedKids ks → RawLevTree Nat
    | _, .nil => .rInl .rUnit
    | _, .cons _ body rest =>
      .rInr (.rPair (.rRoll (encodeABTToRaw body)) (.rRoll (encodeKidsToRaw rest)))
end

mutual
  /-- Decode a Level-0 `RawLevTree Nat` back into `ABT(KernelOp)` via `AuroraOp.readFields`. -/
  @[expose] def decodeRawToABT : RawLevTree Nat → Option ABT
    | .rInl (.rParam idx) => some (.bvar idx)
    | .rInr (.rPair hdr kidsTr) =>
      match decodeNatListRaw hdr, decodeRawToKidsList kidsTr with
      | some flds, some kidsList =>
        match AuroraOp.readFields flds with
        | some (.kernel op) =>
          match packScopedKids op.valence kidsList with
          | some kids => some (.node op kids)
          | none => none
        | _ => none
      | _, _ => none
    | _ => none

  @[expose] def decodeRawToKidsList : RawLevTree Nat → Option (List ABT)
    | .rInl .rUnit => some []
    | .rInr (.rPair (.rRoll hdTr) (.rRoll tlTr)) =>
      match decodeRawToABT hdTr, decodeRawToKidsList tlTr with
      | some hd, some tl => some (hd :: tl)
      | _, _ => none
    | _ => none
end

@[expose] def unpackScopedKidsList : {ks : List Nat} → ScopedKids ks → List ABT
  | _, .nil => []
  | _, .cons _ b r => b :: unpackScopedKidsList r

private theorem packScopedKids_unpackList :
    {ks : List Nat} → (kids : ScopedKids ks) →
    packScopedKids ks (unpackScopedKidsList kids) = some kids
  | _, .nil => rfl
  | _, .cons _ _ r => by
    simp [unpackScopedKidsList, packScopedKids, packScopedKids_unpackList r]

mutual
  /-- **Lossless Homoiconic `ABT(KernelOp) ⇄ RawLevTree Nat` Roundtrip (`decodeRawToABT_encodeABTToRaw`):**
  Every `ABT` term across all 16 node shapes (`bvar` + all 15 `KernelOp`s) encodes to a Level-0
  `RawLevTree Nat` and decodes back to `some t` without loss. -/
  theorem decodeRawToABT_encodeABTToRaw :
      (t : ABT) → decodeRawToABT (encodeABTToRaw t) = some t
    | .bvar _ => rfl
    | .node op kids => by
      have hHdr := decodeNatListRaw_encodeNatListRaw (AuroraOp.kernelFields op)
      have hKids := decodeRawToKids_encodeKidsToRaw kids
      have hOp : AuroraOp.readFields (AuroraOp.kernelFields op) = some (.kernel op) :=
        AuroraOp.readFields_fields (.kernel op)
      simp [encodeABTToRaw, decodeRawToABT, hHdr, hKids, hOp, packScopedKids_unpackList]

  theorem decodeRawToKids_encodeKidsToRaw :
      {ks : List Nat} → (kids : ScopedKids ks) →
      decodeRawToKidsList (encodeKidsToRaw kids) = some (unpackScopedKidsList kids)
    | _, .nil => rfl
    | _, .cons _ body rest => by
      simp [encodeKidsToRaw, decodeRawToKidsList, unpackScopedKidsList,
            decodeRawToABT_encodeABTToRaw body, decodeRawToKids_encodeKidsToRaw rest]
end

/-! ### Internal Level-0 Quotation Inside `ABT(KernelOp)` (`quoteABTToLevel0 : ABT → ABT`) -/

/-- Polish prefix serializer flattening any `RawLevTree Nat` into `List Nat`. -/
@[expose] def serializeRawTree : RawLevTree Nat → List Nat
  | .rUnit       => [0]
  | .rParam v    => [1, v]
  | .rInl t      => 2 :: serializeRawTree t
  | .rInr t      => 3 :: serializeRawTree t
  | .rPair t₁ t₂ => 4 :: (serializeRawTree t₁ ++ serializeRawTree t₂)
  | .rRoll t     => 5 :: serializeRawTree t

@[expose] def rawTreeNodes : RawLevTree Nat → Nat
  | .rUnit       => 1
  | .rParam _    => 1
  | .rInl t      => rawTreeNodes t + 1
  | .rInr t      => rawTreeNodes t + 1
  | .rPair t₁ t₂ => rawTreeNodes t₁ + rawTreeNodes t₂ + 1
  | .rRoll t     => rawTreeNodes t + 1

@[expose] def parseRawTree : Nat → List Nat → Option (RawLevTree Nat × List Nat)
  | 0, _ => none
  | _ + 1, 0 :: rest => some (.rUnit, rest)
  | _ + 1, 1 :: v :: rest => some (.rParam v, rest)
  | fuel + 1, 2 :: rest =>
    match parseRawTree fuel rest with
    | some (t, r') => some (.rInl t, r')
    | none => none
  | fuel + 1, 3 :: rest =>
    match parseRawTree fuel rest with
    | some (t, r') => some (.rInr t, r')
    | none => none
  | fuel + 1, 4 :: rest =>
    match parseRawTree fuel rest with
    | some (t₁, r₁) =>
      match parseRawTree fuel r₁ with
      | some (t₂, r₂) => some (.rPair t₁ t₂, r₂)
      | none => none
    | none => none
  | fuel + 1, 5 :: rest =>
    match parseRawTree fuel rest with
    | some (t, r') => some (.rRoll t, r')
    | none => none
  | _ + 1, _ => none

private theorem parseRawTree_serializeRawTree :
    (tr : RawLevTree Nat) → (tail : List Nat) → (fuel : Nat) →
    rawTreeNodes tr ≤ fuel →
    parseRawTree fuel (serializeRawTree tr ++ tail) = some (tr, tail)
  | .rUnit, tail, fuel + 1, _ => rfl
  | .rParam v, tail, fuel + 1, _ => rfl
  | .rInl t, tail, fuel + 1, hLe => by
    have ih := parseRawTree_serializeRawTree t tail fuel (by simp [rawTreeNodes] at hLe; omega)
    simp [serializeRawTree, parseRawTree, ih]
  | .rInr t, tail, fuel + 1, hLe => by
    have ih := parseRawTree_serializeRawTree t tail fuel (by simp [rawTreeNodes] at hLe; omega)
    simp [serializeRawTree, parseRawTree, ih]
  | .rPair t₁ t₂, tail, fuel + 1, hLe => by
    have ih1 := parseRawTree_serializeRawTree t₁ (serializeRawTree t₂ ++ tail) fuel
      (by simp [rawTreeNodes] at hLe; omega)
    have ih2 := parseRawTree_serializeRawTree t₂ tail fuel
      (by simp [rawTreeNodes] at hLe; omega)
    simp [serializeRawTree, List.append_assoc, parseRawTree, ih1, ih2]
  | .rRoll t, tail, fuel + 1, hLe => by
    have ih := parseRawTree_serializeRawTree t tail fuel (by simp [rawTreeNodes] at hLe; omega)
    simp [serializeRawTree, parseRawTree, ih]
  | .rUnit, _, 0, hLe => by simp [rawTreeNodes] at hLe
  | .rParam _, _, 0, hLe => by simp [rawTreeNodes] at hLe
  | .rInl _, _, 0, hLe => by simp [rawTreeNodes] at hLe
  | .rInr _, _, 0, hLe => by simp [rawTreeNodes] at hLe
  | .rPair _ _, _, 0, hLe => by simp [rawTreeNodes] at hLe
  | .rRoll _, _, 0, hLe => by simp [rawTreeNodes] at hLe

private theorem rawTreeNodes_le_serialize_len :
    (tr : RawLevTree Nat) → rawTreeNodes tr ≤ (serializeRawTree tr).length
  | .rUnit => Nat.le_refl 1
  | .rParam _ => by simp [rawTreeNodes, serializeRawTree]
  | .rInl t => by
    have ih := rawTreeNodes_le_serialize_len t
    simp [rawTreeNodes, serializeRawTree]; omega
  | .rInr t => by
    have ih := rawTreeNodes_le_serialize_len t
    simp [rawTreeNodes, serializeRawTree]; omega
  | .rPair t₁ t₂ => by
    have ih1 := rawTreeNodes_le_serialize_len t₁
    have ih2 := rawTreeNodes_le_serialize_len t₂
    simp [rawTreeNodes, serializeRawTree, List.length_append]; omega
  | .rRoll t => by
    have ih := rawTreeNodes_le_serialize_len t
    simp [rawTreeNodes, serializeRawTree]; omega

/- The unary numeral utilities are retained for clients that manipulate
literal Peano numerals. Quotation of arbitrary syntax uses the word fold
below, so it never materializes the resulting unary Gödel number. -/

/-- Base-3 self-delimiting injection `List Nat ↪ Nat` (`0` = `[]`, digit `2` = item delimiter,
digit `1` = unary successor). -/
@[expose] def pushUnary3 : Nat → Nat → Nat
  | 0, acc => 3 * acc + 2
  | k + 1, acc => 3 * (pushUnary3 k acc) + 1

@[expose] def popUnary3 : Nat → Nat → Option (Nat × Nat)
  | 0, _ => none
  | fuel + 1, z =>
    if z % 3 == 2 then
      some (0, z / 3)
    else if z % 3 == 1 then
      match popUnary3 fuel (z / 3) with
      | some (k, acc) => some (k + 1, acc)
      | none => none
    else none

private theorem pushUnary3_pos (n acc : Nat) : 0 < pushUnary3 n acc := by
  cases n <;> simp [pushUnary3] <;> omega

private theorem pushUnary3_ge (n acc : Nat) : n + 1 ≤ pushUnary3 n acc := by
  induction n with
  | zero => simp [pushUnary3]
  | succ k ih => simp [pushUnary3]; omega

private theorem popUnary3_pushUnary3 :
    (n acc fuel : Nat) → n + 1 ≤ fuel →
    popUnary3 fuel (pushUnary3 n acc) = some (n, acc)
  | 0, acc, fuel + 1, _ => by
    have hm : (3 * acc + 2) % 3 = 2 := by omega
    have hd : (3 * acc + 2) / 3 = acc := by omega
    simp [pushUnary3, popUnary3, hm, hd]
  | k + 1, acc, fuel + 1, hLe => by
    have hm : (3 * pushUnary3 k acc + 1) % 3 = 1 := by omega
    have hd : (3 * pushUnary3 k acc + 1) / 3 = pushUnary3 k acc := by omega
    have ih := popUnary3_pushUnary3 k acc fuel (by omega)
    simp [pushUnary3, popUnary3, hm, hd, ih]
  | _, _, 0, hLe => by omega

@[expose] def encodeNatList3 : List Nat → Nat
  | [] => 0
  | n :: ns => pushUnary3 n (encodeNatList3 ns)

@[expose] def decodeNatList3 : Nat → Nat → Option (List Nat)
  | 0, _ => none
  | _ + 1, 0 => some []
  | fuel + 1, z =>
    match popUnary3 z z with
    | some (n, z') =>
      match decodeNatList3 fuel z' with
      | some ns => some (n :: ns)
      | none => none
    | none => none

private theorem decodeNatList3_encodeNatList3 :
    (ns : List Nat) → (fuel : Nat) → ns.length < fuel →
    decodeNatList3 fuel (encodeNatList3 ns) = some ns
  | [], _ + 1, _ => rfl
  | n :: ns, fuel + 1, hLt => by
    have hPos : encodeNatList3 (n :: ns) ≠ 0 := by
      exact Nat.ne_of_gt (pushUnary3_pos n (encodeNatList3 ns))
    cases hZ : encodeNatList3 (n :: ns) with
    | zero => exact absurd hZ hPos
    | succ zm1 =>
      have hPop : popUnary3 (zm1 + 1) (zm1 + 1) = some (n, encodeNatList3 ns) := by
        rw [← hZ]
        exact popUnary3_pushUnary3 n (encodeNatList3 ns) (pushUnary3 n (encodeNatList3 ns))
          (pushUnary3_ge n (encodeNatList3 ns))
      have ih := decodeNatList3_encodeNatList3 ns fuel (by simp at hLt; omega)
      simp [decodeNatList3, hPop, ih]
  | _, 0, hLt => by omega

private theorem encodeNatList3_ge_len : (ns : List Nat) → ns.length ≤ encodeNatList3 ns
  | [] => Nat.le_refl 0
  | n :: ns => by
    have ih := encodeNatList3_ge_len ns
    dsimp only [List.length_cons, encodeNatList3]
    induction n with
    | zero => rw [pushUnary3]; omega
    | succ n h => rw [pushUnary3]; omega

@[expose] def quoteNatLevel0 : Nat → ABT
  | 0 => mkNatZero
  | k + 1 => mkNatSucc (quoteNatLevel0 k)

@[expose] def unquoteNatLevel0 : ABT → Option Nat
  | .node (.Con 4 0) .nil => some 0
  | .node (.Con 5 1) (.cons 0 sub .nil) =>
    match unquoteNatLevel0 sub with
    | some k => some (k + 1)
    | none => none
  | _ => none

private theorem unquoteNatLevel0_quoteNatLevel0 :
    (n : Nat) → unquoteNatLevel0 (quoteNatLevel0 n) = some n
  | 0 => rfl
  | k + 1 => by
    change (match unquoteNatLevel0 (quoteNatLevel0 k) with
              | some m => some (m + 1)
              | none => none) = some (k + 1)
    rw [unquoteNatLevel0_quoteNatLevel0 k]

private theorem quoteNatLevel0_hasType :
    (n : Nat) →
    HasType emptyGlobalEnv emptyUnfoldSet [] .one .M0 [] (quoteNatLevel0 n) mkNatTy
  | 0 => .natZero trivial (by decide)
  | k + 1 => .natSucc (quoteNatLevel0_hasType k)

/-- Code is a fold of a binary tree with 64-bit leaves. A client supplies
a binary operation, so the quoted body is a normal form at a fixed type.
The structural decoder reads this form without running the fold. -/
@[expose] def quoteAlgebraTy : ABT :=
  mkPi .omega mkWord64Ty (mkPi .omega mkWord64Ty mkWord64Ty)

@[expose] def mkQuotedABTTy : ABT := mkPi .omega quoteAlgebraTy mkWord64Ty

@[expose] def quoteSeq {α : Type} (put : α → ABT) : List α → ABT
  | [] => mkPrimLit 0
  | a :: as => mkApp .omega (mkApp .omega (.bvar 0) (put a)) (quoteSeq put as)

@[expose] def unquoteSeq {α : Type} (get : ABT → Option α) : ABT → Option (List α)
  | .node (.Prim64 (.lit 0)) .nil => some []
  | .node (.Obs 104 1) (.cons 0 (.node (.Obs 104 1) (.cons 0 (.bvar 0) (.cons 0 a .nil)))
      (.cons 0 as .nil)) => do
    return (← get a) :: (← unquoteSeq get as)
  | _ => none

private theorem unquoteSeq_quoteSeq {α : Type} (put : α → ABT) (get : ABT → Option α)
    (roundtrip : ∀ a, get (put a) = some a) (xs : List α) :
    unquoteSeq get (quoteSeq put xs) = some xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change ((get (put x)).bind fun y =>
      (unquoteSeq get (quoteSeq put xs)).bind fun ys => some (y :: ys)) = _
    rw [roundtrip, ih]
    rfl

@[expose] def encodeToken (n : Nat) : ABT := quoteSeq mkPrimLit (natLimbs n)

@[expose] def decodeToken (t : ABT) : Option Nat :=
  (unquoteSeq asPrimLit64? t).map (List.foldr (fun w n => w.toNat + 18446744073709551616 * n) 0)

theorem decodeToken_encodeToken (n : Nat) : decodeToken (encodeToken n) = some n := by
  have same (xs : List UInt64) :
      xs.foldr (fun w a => w.toNat + 18446744073709551616 * a) 0 = fromLimbs xs := by
    induction xs with
    | nil => rfl
    | cons w ws ih => rw [List.foldr_cons, ih, fromLimbs]
  unfold decodeToken encodeToken
  rw [unquoteSeq_quoteSeq mkPrimLit asPrimLit64? (fun _ => rfl), Option.map_some, same, fromLimbs_natLimbs]

/-- Exact quotation of arbitrary kernel syntax. Each token occupies one list
cell plus one further cell per nonempty 64-bit limb. -/
@[expose] def quoteABTToLevel0 (t : ABT) : ABT :=
  mkLam .omega quoteAlgebraTy (quoteSeq encodeToken (serializeRawTree (encodeABTToRaw t)))

@[expose] def quotePayload : ABT → Option ABT
  | .node (.Cocase [0,0,1]) (.cons 0 grade (.cons 0 dom (.cons 1 b .nil))) =>
    if grade == mkGradeTagNode 100 .omega && dom == quoteAlgebraTy then some b else none
  | _ => none

@[expose] def unquoteLevel0ABT (quoted : ABT) : Option ABT := do
  let toks ← unquoteSeq decodeToken (← quotePayload quoted)
  let (raw, []) ← parseRawTree toks.length toks | none
  decodeRawToABT raw

theorem unquoteLevel0ABT_quoteABT_roundtrip (t : ABT) :
    unquoteLevel0ABT (quoteABTToLevel0 t) = some t := by
  let raw := encodeABTToRaw t
  let toks := serializeRawTree raw
  have payload : quotePayload (quoteABTToLevel0 t) = some (quoteSeq encodeToken toks) := rfl
  have parse : parseRawTree toks.length toks = some (raw, []) := by
    simpa only [List.append_nil] using parseRawTree_serializeRawTree raw [] toks.length
      (rawTreeNodes_le_serialize_len raw)
  simp only [unquoteLevel0ABT, payload, Bind.bind, Option.bind_some,
    unquoteSeq_quoteSeq encodeToken decodeToken decodeToken_encodeToken, parse]
  exact decodeRawToABT_encodeABTToRaw t

private theorem quoteAlgebraTy_wf {Ξ : DepCtx} (h : NoCoVars Ξ) :
    HasType emptyGlobalEnv emptyUnfoldSet Ξ .zero .M0 (zeroFVec Ξ.length)
      quoteAlgebraTy (mkUniv 0 false) :=
  .pi (l₁ := 0) (l₂ := 0) (by decide) (.word64Ty h (by decide))
    (.pi (l₁ := 0) (l₂ := 0) (by decide) (.word64Ty h (by decide)) (.word64Ty h (by decide)))

private abbrev FoldBody (t : ABT) : Prop :=
  HasType emptyGlobalEnv emptyUnfoldSet [.valVar quoteAlgebraTy .M0 .omega]
    .one .M0 [.omega] t mkWord64Ty

private theorem quoteLeaf_typed (w : UInt64) : FoldBody (mkPrimLit w) :=
  .subUsage (.primLit (Ξ := [.valVar quoteAlgebraTy .M0 .omega]) trivial (by decide) w) (.cons rfl .nil)

private theorem quoteNil_typed : FoldBody (quoteSeq mkPrimLit []) :=
  quoteLeaf_typed 0

private theorem quoteSeq_typed {α : Type} (put : α → ABT) (typed : ∀ x, FoldBody (put x))
    (xs : List α) : FoldBody (quoteSeq put xs) := by
  induction xs with
  | nil => exact quoteNil_typed
  | cons x xs ih =>
    have fn : HasType emptyGlobalEnv emptyUnfoldSet [.valVar quoteAlgebraTy .M0 .omega]
        .one .M0 [.omega] (.bvar 0) quoteAlgebraTy :=
      .var (Ξ := [.valVar quoteAlgebraTy .M0 .omega]) (m := .M0) (σ := .one) (i := 0)
        (A₀ := quoteAlgebraTy) (q₀ := .omega) (g := .omega) (m₀ := .M0)
        (l := 0) (gProp := false) trivial (by decide) rfl rfl rfl (by decide) rfl
        (quoteAlgebraTy_wf (Ξ := [.valVar quoteAlgebraTy .M0 .omega]) trivial)
    have partialApp : HasType emptyGlobalEnv emptyUnfoldSet [.valVar quoteAlgebraTy .M0 .omega]
        .one .M0 [.omega] (mkApp .omega (.bvar 0) (put x)) (mkPi .omega mkWord64Ty mkWord64Ty) :=
      .app (A := mkWord64Ty) (B := mkPi .omega mkWord64Ty mkWord64Ty)
        (γ₁ := [.omega]) (γ₂ := [.omega]) (by decide) fn (typed x)
        (.cons rfl .nil) (.cons rfl .nil)
    exact HasType.app (A := mkWord64Ty) (B := mkWord64Ty) (q := .omega)
      (γ₁ := [.omega]) (γ₂ := [.omega]) (by decide) partialApp ih
      (.cons rfl .nil) (.cons rfl .nil)

theorem quoteABT_hasType_level0 (t : ABT) :
    HasType emptyGlobalEnv emptyUnfoldSet [] .one .M0 [] (quoteABTToLevel0 t) mkQuotedABTTy :=
  .lam (d := .omega) (l₁ := 0) (l₂ := 0) (g := false) (by decide) rfl
    (quoteAlgebraTy_wf trivial) (.word64Ty trivial (by decide))
    (quoteSeq_typed encodeToken (fun _ => quoteSeq_typed mkPrimLit quoteLeaf_typed _) _)

theorem quoteABTTy_level0 :
    HasType emptyGlobalEnv emptyUnfoldSet [] .zero .M0 [] mkQuotedABTTy (mkUniv 0 false) :=
  .pi (l₁ := 0) (l₂ := 0) (by decide) (quoteAlgebraTy_wf trivial) (.word64Ty trivial (by decide))

/-- Exercise a token requiring three limbs, independently of the full
roundtrip theorem. -/
theorem decodeToken_high_limb :
    decodeToken (encodeToken (2^130 + 2^64 + 17)) = some (2^130 + 2^64 + 17) := by
  decide +kernel

/-- **Why `M_0` Needs No $M_0 < M_1 < M_2 < \cdots$ Meta-Mode Tower (`level0_levitation_no_meta_tower`):**
For **any** universe level `ℓ : Nat` and **any** Ghost flag `isGhost : Bool` (including `mkUniv 99 true`),
while `mkUniv ℓ isGhost` itself has semantic type `mkUniv (ℓ + 1) false` at level `ℓ + 1`, its
homoiconic quotation `quoteABTToLevel0 (mkUniv ℓ isGhost)` is well-typed in mode `.M0` at
`mkQuotedABTTy : mkUniv 0 false` (**strictly Universe Level 0!**) and losslessly reflects back to
`some (mkUniv ℓ isGhost)`. Hence `M_0` inspects and metaprograms quoted syntax of arbitrary universe
levels at Level 0 without an infinite meta-mode hierarchy! -/
theorem level0_levitation_no_meta_tower (t : ABT) (ℓ : Nat) (isGhost : Bool) :
    HasType emptyGlobalEnv emptyUnfoldSet [] .zero .M0 [] mkQuotedABTTy (mkUniv 0 false) ∧
    HasType emptyGlobalEnv emptyUnfoldSet [] .one .M0 [] (quoteABTToLevel0 t) mkQuotedABTTy ∧
    HasType emptyGlobalEnv emptyUnfoldSet [] .one .M0 []
      (quoteABTToLevel0 (mkUniv ℓ isGhost)) mkQuotedABTTy ∧
    unquoteLevel0ABT (quoteABTToLevel0 (mkUniv ℓ isGhost)) = some (mkUniv ℓ isGhost) :=
  ⟨quoteABTTy_level0,
   quoteABT_hasType_level0 _,
   quoteABT_hasType_level0 _,
   unquoteLevel0ABT_quoteABT_roundtrip (mkUniv ℓ isGhost)⟩

/-! ## 3. Embedding Polarized `System D` (`SysDTy` / `PolFormula`, `ProdD`, `ConsD`, `CmdD`) Into `ABT(KernelOp)` -/

/-- Canonical alias confirming `Syntax.SysDTy` is the unified `System D` polarized formula algebra
retiring the former standalone `PolarizedMetatheory.PolFormula` island. -/
abbrev PolFormula := Aurora.Core.Syntax.SysDTy

/-- Classical Adjoint Logic (`CAL`) / Downen–Ariola `System D` De Morgan formula involution on `SysDTy`:
swaps `+ ↔ -` and `∧ ↔ ∨` (`unitPos ↔ botNeg`, `zeroPos ↔ topNeg`, `tensor ↔ parNeg`,
`plus ↔ withNeg`, `subPos ↔ notNeg`, `downShift s ↔ upShift s^⊥`, `liftPos s ↔ liftNeg s^⊥`). -/
@[expose] def sysDTyCalDual : SysDTy → SysDTy
  | .atom s id     => .atom s.calDual id
  | .unitPos       => .botNeg
  | .zeroPos       => .topNeg
  | .tensor a b    => .parNeg (sysDTyCalDual a) (sysDTyCalDual b)
  | .plus a b      => .withNeg (sysDTyCalDual a) (sysDTyCalDual b)
  | .subPos a      => .notNeg (sysDTyCalDual a)
  | .topNeg        => .zeroPos
  | .botNeg        => .unitPos
  | .withNeg a b   => .plus (sysDTyCalDual a) (sysDTyCalDual b)
  | .parNeg a b    => .tensor (sysDTyCalDual a) (sysDTyCalDual b)
  | .notNeg a      => .subPos (sysDTyCalDual a)
  | .downShift s a => .upShift s.calDual (sysDTyCalDual a)
  | .upShift s a   => .downShift s.calDual (sysDTyCalDual a)
  | .liftPos s a   => .liftNeg s.calDual (sysDTyCalDual a)
  | .liftNeg s a   => .liftPos s.calDual (sysDTyCalDual a)

theorem sysDTyCalDual_involutive : (A : SysDTy) → sysDTyCalDual (sysDTyCalDual A) = A
  | .atom s _      => by simp [sysDTyCalDual, SysDPolarity.calDual_involutive]
  | .unitPos       => rfl
  | .zeroPos       => rfl
  | .tensor a b    => by simp [sysDTyCalDual, sysDTyCalDual_involutive a, sysDTyCalDual_involutive b]
  | .plus a b      => by simp [sysDTyCalDual, sysDTyCalDual_involutive a, sysDTyCalDual_involutive b]
  | .subPos a      => by simp [sysDTyCalDual, sysDTyCalDual_involutive a]
  | .topNeg        => rfl
  | .botNeg        => rfl
  | .withNeg a b   => by simp [sysDTyCalDual, sysDTyCalDual_involutive a, sysDTyCalDual_involutive b]
  | .parNeg a b    => by simp [sysDTyCalDual, sysDTyCalDual_involutive a, sysDTyCalDual_involutive b]
  | .notNeg a      => by simp [sysDTyCalDual, sysDTyCalDual_involutive a]
  | .downShift s a => by simp [sysDTyCalDual, SysDPolarity.calDual_involutive, sysDTyCalDual_involutive a]
  | .upShift s a   => by simp [sysDTyCalDual, SysDPolarity.calDual_involutive, sysDTyCalDual_involutive a]
  | .liftPos s a   => by simp [sysDTyCalDual, SysDPolarity.calDual_involutive, sysDTyCalDual_involutive a]
  | .liftNeg s a   => by simp [sysDTyCalDual, SysDPolarity.calDual_involutive, sysDTyCalDual_involutive a]

theorem sysDTyCalDual_flips_kind : (A : SysDTy) → (sysDTyCalDual A).kind = A.kind.calDual
  | .atom _ _ | .unitPos | .zeroPos | .tensor _ _ | .plus _ _ | .subPos _
  | .topNeg | .botNeg | .withNeg _ _ | .parNeg _ _ | .notNeg _
  | .downShift _ _ | .upShift _ _ | .liftPos _ _ | .liftNeg _ _ => rfl

@[expose] def polOfTag? : Nat → Option SysDPolarity
  | 0 => some .pos
  | 1 => some .neg
  | 2 => some .need
  | 3 => some .coneed
  | _ => none

theorem polOfTag_polToCode (s : SysDPolarity) : polOfTag? (polToCode s) = some s := by
  cases s <;> rfl

/-- Embed every `SysDTy` (`PolFormula`) constructor losslessly into `ABT(KernelOp)`:
positive connectives map to `KernelOp.Data` (`500..`), negative connectives map to `KernelOp.Codata`
(`500..`), atoms store `(id, polToCode s)` at `Data (600 + 4 * id + polToCode s) 0`, and polarized
shifts carry their `SysDPolarity` index faithfully. -/
@[expose] def embedPolFormulaToABT : SysDTy → ABT
  | .atom s id     => .node (.Data (600 + 4 * id + polToCode s) 0) .nil
  | .unitPos       => .node (.Data 501 0) .nil
  | .zeroPos       => .node (.Data 500 0) .nil
  | .tensor a b    => .node (.Data 502 2) (.cons 0 (embedPolFormulaToABT a) (.cons 0 (embedPolFormulaToABT b) .nil))
  | .plus a b      => .node (.Data 503 2) (.cons 0 (embedPolFormulaToABT a) (.cons 0 (embedPolFormulaToABT b) .nil))
  | .subPos a      => .node (.Data 504 1) (.cons 0 (embedPolFormulaToABT a) .nil)
  | .topNeg        => .node (.Codata 500 0) .nil
  | .botNeg        => .node (.Codata 501 0) .nil
  | .withNeg a b   => .node (.Codata 503 2) (.cons 0 (embedPolFormulaToABT a) (.cons 0 (embedPolFormulaToABT b) .nil))
  | .parNeg a b    => .node (.Codata 502 2) (.cons 0 (embedPolFormulaToABT a) (.cons 0 (embedPolFormulaToABT b) .nil))
  | .notNeg a      => .node (.Codata 504 1) (.cons 0 (embedPolFormulaToABT a) .nil)
  | .downShift s a => .node (.Data (520 + polToCode s) 1) (.cons 0 (embedPolFormulaToABT a) .nil)
  | .upShift s a   => .node (.Codata (520 + polToCode s) 1) (.cons 0 (embedPolFormulaToABT a) .nil)
  | .liftPos s a   => .node (.Data (530 + polToCode s) 1) (.cons 0 (embedPolFormulaToABT a) .nil)
  | .liftNeg s a   => .node (.Codata (530 + polToCode s) 1) (.cons 0 (embedPolFormulaToABT a) .nil)

abbrev embedSysDTyToABT := embedPolFormulaToABT

@[expose] def decodePolShiftTag? (base tag : Nat) : Option SysDPolarity :=
  if decide (base ≤ tag) && decide (tag < base + 4) then polOfTag? (tag - base) else none

private theorem decodePolShiftTag_exact (base : Nat) (s : SysDPolarity) :
    decodePolShiftTag? base (base + polToCode s) = some s := by
  have hlt : polToCode s < 4 := by cases s <;> decide
  have h1 : base ≤ base + polToCode s := Nat.le_add_right _ _
  have h2 : base + polToCode s < base + 4 := Nat.add_lt_add_left hlt base
  have h3 : (base + polToCode s) - base = polToCode s := Nat.add_sub_cancel_left _ _
  simp [decodePolShiftTag?, h1, h2, h3, polOfTag_polToCode]

private theorem decodePolShiftTag_520_530 (s : SysDPolarity) :
    decodePolShiftTag? 520 (530 + polToCode s) = none := by
  cases s <;> rfl

/-- Partial inverse decoding `ABT` back to `SysDTy` (`PolFormula`). -/
@[expose] def unembedPolFormula? : ABT → Option SysDTy
  | .bvar _ => none
  | .node op kids =>
    match op with
    | .Data tag ar =>
      match ar with
      | 0 =>
        match kids with
        | .nil =>
          if tag == 500 then some .zeroPos
          else if tag == 501 then some .unitPos
          else if decide (600 ≤ tag) then
            match polOfTag? ((tag - 600) % 4) with
            | some s => some (.atom s ((tag - 600) / 4))
            | none => none
          else none
      | 1 =>
        match kids with
        | .cons 0 sub .nil =>
          if tag == 504 then
            match unembedPolFormula? sub with
            | some a => some (.subPos a)
            | none => none
          else
            match decodePolShiftTag? 520 tag with
            | some s =>
              match unembedPolFormula? sub with
              | some a => some (.downShift s a)
              | none => none
            | none =>
              match decodePolShiftTag? 530 tag with
              | some s =>
                match unembedPolFormula? sub with
                | some a => some (.liftPos s a)
                | none => none
              | none => none
      | 2 =>
        match kids with
        | .cons 0 l (.cons 0 r .nil) =>
          match unembedPolFormula? l, unembedPolFormula? r with
          | some a, some b =>
            if tag == 502 then some (.tensor a b)
            else if tag == 503 then some (.plus a b)
            else none
          | _, _ => none
      | _ => none
    | .Codata tag ar =>
      match ar with
      | 0 =>
        match kids with
        | .nil =>
          if tag == 500 then some .topNeg
          else if tag == 501 then some .botNeg
          else none
      | 1 =>
        match kids with
        | .cons 0 sub .nil =>
          if tag == 504 then
            match unembedPolFormula? sub with
            | some a => some (.notNeg a)
            | none => none
          else
            match decodePolShiftTag? 520 tag with
            | some s =>
              match unembedPolFormula? sub with
              | some a => some (.upShift s a)
              | none => none
            | none =>
              match decodePolShiftTag? 530 tag with
              | some s =>
                match unembedPolFormula? sub with
                | some a => some (.liftNeg s a)
                | none => none
              | none => none
      | 2 =>
        match kids with
        | .cons 0 l (.cons 0 r .nil) =>
          match unembedPolFormula? l, unembedPolFormula? r with
          | some a, some b =>
            if tag == 502 then some (.parNeg a b)
            else if tag == 503 then some (.withNeg a b)
            else none
          | _, _ => none
      | _ => none
    | _ => none

/-- **Lossless `SysDTy` (`PolFormula`) Embedding Roundtrip (`unembed_embedPolFormula_roundtrip`):** -/
theorem unembed_embedPolFormula_roundtrip :
    (A : SysDTy) → unembedPolFormula? (embedPolFormulaToABT A) = some A
  | .atom s id => by
    have hlt : polToCode s < 4 := by cases s <;> decide
    have h1 : (600 + 4 * id + polToCode s == 500) = false := by
      apply beq_false_of_ne; omega
    have h2 : (600 + 4 * id + polToCode s == 501) = false := by
      apply beq_false_of_ne; omega
    have h3 : decide (600 ≤ 600 + 4 * id + polToCode s) = true := by
      apply decide_eq_true; omega
    have hMod : (600 + 4 * id + polToCode s - 600) % 4 = polToCode s := by omega
    have hDiv : (600 + 4 * id + polToCode s - 600) / 4 = id := by omega
    simp [embedPolFormulaToABT, unembedPolFormula?, h1, h2, h3, hMod, hDiv, polOfTag_polToCode]
  | .unitPos => rfl
  | .zeroPos => rfl
  | .tensor a b => by
    simp [embedPolFormulaToABT, unembedPolFormula?,
          unembed_embedPolFormula_roundtrip a, unembed_embedPolFormula_roundtrip b]
  | .plus a b => by
    simp [embedPolFormulaToABT, unembedPolFormula?,
          unembed_embedPolFormula_roundtrip a, unembed_embedPolFormula_roundtrip b]
  | .subPos a => by
    simp [embedPolFormulaToABT, unembedPolFormula?, unembed_embedPolFormula_roundtrip a]
  | .topNeg => rfl
  | .botNeg => rfl
  | .withNeg a b => by
    simp [embedPolFormulaToABT, unembedPolFormula?,
          unembed_embedPolFormula_roundtrip a, unembed_embedPolFormula_roundtrip b]
  | .parNeg a b => by
    simp [embedPolFormulaToABT, unembedPolFormula?,
          unembed_embedPolFormula_roundtrip a, unembed_embedPolFormula_roundtrip b]
  | .notNeg a => by
    simp [embedPolFormulaToABT, unembedPolFormula?, unembed_embedPolFormula_roundtrip a]
  | .downShift s a => by
    have hNe : (520 + polToCode s == 504) = false := by cases s <;> rfl
    simp [embedPolFormulaToABT, unembedPolFormula?, hNe,
          decodePolShiftTag_exact 520 s, unembed_embedPolFormula_roundtrip a]
  | .upShift s a => by
    have hNe : (520 + polToCode s == 504) = false := by cases s <;> rfl
    simp [embedPolFormulaToABT, unembedPolFormula?, hNe,
          decodePolShiftTag_exact 520 s, unembed_embedPolFormula_roundtrip a]
  | .liftPos s a => by
    have hNe : (530 + polToCode s == 504) = false := by cases s <;> rfl
    simp [embedPolFormulaToABT, unembedPolFormula?, hNe, decodePolShiftTag_520_530 s,
          decodePolShiftTag_exact 530 s, unembed_embedPolFormula_roundtrip a]
  | .liftNeg s a => by
    have hNe : (530 + polToCode s == 504) = false := by cases s <;> rfl
    simp [embedPolFormulaToABT, unembedPolFormula?, hNe, decodePolShiftTag_520_530 s,
          decodePolShiftTag_exact 530 s, unembed_embedPolFormula_roundtrip a]

/-- **Injectivity of `embedPolFormulaToABT` (`embedPolFormulaToABT_injective`):** -/
theorem embedPolFormulaToABT_injective {A B : SysDTy}
    (h : embedPolFormulaToABT A = embedPolFormulaToABT B) : A = B := by
  have h1 := congrArg unembedPolFormula? h
  rw [unembed_embedPolFormula_roundtrip, unembed_embedPolFormula_roundtrip] at h1
  exact Option.some.inj h1

/-- Dualize a checked polarized formula. Other kernel syntax is unchanged. -/
@[expose] def calDualPolABT (t : ABT) : ABT :=
  match unembedPolFormula? t with
  | some a => embedPolFormulaToABT (sysDTyCalDual a)
  | none => t

theorem embedPolFormula_calDual_commutes (a : SysDTy) :
    embedPolFormulaToABT (sysDTyCalDual a) = calDualPolABT (embedPolFormulaToABT a) := by
  rw [calDualPolABT, unembed_embedPolFormula_roundtrip]

/-- Reflection checks the actual binder before reading any payload, even
when the same body would decode under the canonical algebra. -/
theorem quotePayload_wrong_binder (q : FIPGrade) (dom body : ABT)
    (bad : q ≠ .omega ∨ dom ≠ quoteAlgebraTy) :
    quotePayload (mkLam q dom body) = none := by
  change (if mkGradeTagNode 100 q == mkGradeTagNode 100 .omega && dom == quoteAlgebraTy
    then some body else none) = none
  apply ite_eq_right
  intro eq
  obtain ⟨grade, domain⟩ := Bool.and_eq_true_iff.mp eq
  rcases bad with h | h
  · have same := eq_of_abtEq grade
    cases q <;> first | exact h rfl | cases same
  · exact h (eq_of_abtEq domain)

theorem unquote_wrong_binder (q : FIPGrade) (dom body : ABT)
    (bad : q ≠ .omega ∨ dom ≠ quoteAlgebraTy) :
    unquoteLevel0ABT (mkLam q dom body) = none := by
  simp only [unquoteLevel0ABT, quotePayload_wrong_binder q dom body bad, Bind.bind, Option.bind_none]

end Aurora.Core.Levitation
end
