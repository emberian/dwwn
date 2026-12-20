module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Surface.SyntaxBase

public section

namespace Aurora.Surface.Core

open Aurora.Core
open Aurora.Core.Syntax

/-! ## 3. Named-to-de-Bruijn Scope, `tyAllowsGrade`, Secrecy, & `SplitCtx` Elaborator -/

/-- Elaborated expression result with exact substructural demand vector on `δs`. -/
structure ElabExprRes (φs : PhiScope) (δs : DeltaScope) where
  ty      : SurfTy
  sec     : SecrecyLabel
  demands : List FIPGrade
  expr    : Expr stdAlgSig (phiCtxOf φs) (withDemands δs demands) ty.toCore sec

/-- Lookup a named variable in `Φ` (persistent ambient scope). -/
@[expose] def lookupPhiScope (name : String) :
    (φs : PhiScope) → Option (Σ ty : SurfTy, Σ sec : SecrecyLabel, PhiVar (phiCtxOf φs) ty.toCore sec)
  | [] => none
  | (n, ty, sec) :: rest =>
    if n == name then
      some ⟨ty, sec, .here (SecrecyLabel.le_refl sec)⟩
    else
      match lookupPhiScope name rest with
      | none => none
      | some ⟨ty', sec', v⟩ => some ⟨ty', sec', .there v⟩

/-- Lookup a named variable in `Δ` (substructural scope) at requested demand grade `reqDemand`
(`.lin` for normal reads, `.uniq` for exclusive in-place consumption). -/
@[expose] def lookupDeltaScope (name : String) (reqDemand : FIPGrade)
    (hLinReq : FIPGrade.SubFIP .lin reqDemand) :
    (δs : DeltaScope) →
    Except String (Option (Σ ty : SurfTy, Σ sec : SecrecyLabel, Σ ds : List FIPGrade,
      DeltaVar (withDemands δs ds) ty.toCore sec))
  | [] => .ok none
  | (n, ty, supplyGrade, sec) :: rest =>
    if n == name then
      if !(gradeIsLive supplyGrade) then
        .error s!"cannot read erased/ill-moded binding '{name}' of grade {repr supplyGrade}"
      else if !(FIPGrade.subB reqDemand supplyGrade) then
        .error s!"exclusive demand {repr reqDemand} on '{name}' cannot be satisfied by supply {repr supplyGrade}"
      else
        .ok (some ⟨ty, sec, [reqDemand],
          .here hLinReq (SecrecyLabel.le_refl sec) (unusedEmptyDemands rest)⟩)
    else do
      match ← lookupDeltaScope name reqDemand hLinReq rest with
      | none => .ok none
      | some ⟨ty', sec', ds, v⟩ =>
        .ok (some ⟨ty', sec', .zero :: ds, .there rfl v⟩)

/-- Elaborate a named variable lookup against `(φs, δs)`. -/
@[expose] def elabSurfVar (φs : PhiScope) (δs : DeltaScope) (name : String) :
    Except String (ElabExprRes φs δs) := do
  match ← lookupDeltaScope name .lin (FIPGrade.sub_refl .lin) δs with
  | some ⟨ty, sec, ds, dv⟩ =>
    .ok ⟨ty, sec, ds, .deltaVar dv⟩
  | none =>
    match lookupPhiScope name φs with
    | some ⟨ty, sec, pv⟩ =>
      .ok ⟨ty, sec, [], .phiVar pv (unusedEmptyDemands δs)⟩
    | none =>
      .error s!"unbound variable '{name}'"

/-- The image of a natural number under the unique map from ℕ.
Only parity survives in binary fields, including their extensions. -/
@[expose] def scaleCoeff (r : StdRegime) (n : Nat) : stdAlgSig.Carrier r :=
  match r with
  | .gf2       => if n % 2 = 1 then true else false
  | .gf2_64    => if n % 2 = 1 then GF2_64.one else GF2_64.zero
  | .gf2_192   => if n % 2 = 1 then GF2_192.one else GF2_192.zero
  | .intRing   => Int.ofNat n
  | .fp61      => Fp61.ofNat n
  | .cycloModQ => CycloModQ.ofCoeffs n 0 0 0

theorem scaleCoeff_zero (r : StdRegime) :
    scaleCoeff r 0 = (stdAlgSig.ring r).zero := by cases r <;> rfl

private theorem binary_succ {R : Type} (C : CommRingModel R)
    (two : C.add C.one C.one = C.zero) (n : Nat) :
    (if (n + 1) % 2 = 1 then C.one else C.zero) =
      C.add (if n % 2 = 1 then C.one else C.zero) C.one := by
  rw [← Nat.mod_add_mod]
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · rw [h]
    exact (C.zero_add C.one).symm
  · rw [h]
    exact two.symm

private theorem mod_succ {q : Nat} {hq : 1 < q} (n : Nat) :
    ModRing.ofNat (hq := hq) (n + 1) =
      ModRing.add (ModRing.ofNat n) ModRing.one :=
  ModRing.mk_eq (Nat.mod_add_mod n q 1).symm

theorem scaleCoeff_succ (r : StdRegime) (n : Nat) :
    scaleCoeff r (n + 1) = (stdAlgSig.ring r).add (scaleCoeff r n) (stdAlgSig.ring r).one := by
  cases r with
  | gf2 => exact binary_succ Aurora.Proof.MBP.gf2RingModel rfl n
  | gf2_64 => exact binary_succ GF2_64.ringModel (GF2_64.char2_add_self _) n
  | gf2_192 => exact binary_succ GF2_192.ringModel (GF2_192.char2_add_self _) n
  | intRing => rfl
  | fp61 => exact mod_succ n
  | cycloModQ =>
    exact congrArg (fun x => CycloModQ.mk x ModRing.zero ModRing.zero ModRing.zero)
      (mod_succ n)

/-- Scaling by n computes repeated addition without allocating n syntax nodes. -/
theorem scaleCoeff_mul (r : StdRegime) (n : Nat) (x : stdAlgSig.Carrier r) :
    (stdAlgSig.ring r).mul (scaleCoeff r n) x =
      Nat.rec (motive := fun _ => stdAlgSig.Carrier r) (stdAlgSig.ring r).zero
        (fun _ y => (stdAlgSig.ring r).add y x) n := by
  induction n with
  | zero =>
    rw [scaleCoeff_zero]
    exact (stdAlgSig.ring r).zero_mul x
  | succ n ih =>
    rw [scaleCoeff_succ, (stdAlgSig.ring r).right_distrib, ih, (stdAlgSig.ring r).one_mul] <;> rfl

/-- Check a synthesized expression at the requested type. Demands and label are unchanged. -/
@[expose] def ElabExprRes.checkTy {φs δs} (e : ElabExprRes φs δs) (ty : SurfTy) :
    Except String (Expr stdAlgSig (phiCtxOf φs) (withDemands δs e.demands) ty.toCore e.sec) :=
  if h : e.ty = ty then .ok (h ▸ e.expr)
  else .error s!"expected {repr ty}, got {repr e.ty}"

/-- All binary forms split the context and join the labels exactly once. -/
@[expose] def elabBinary {φs δs} (a b : ElabExprRes φs δs) (l r out : SurfTy)
    (mk : ∀ {L R Δ s}, SplitCtx L R Δ →
      Expr stdAlgSig (phiCtxOf φs) L l.toCore s →
      Expr stdAlgSig (phiCtxOf φs) R r.toCore s →
      Expr stdAlgSig (phiCtxOf φs) Δ out.toCore s) :
    Except String (ElabExprRes φs δs) := do
  let x ← a.checkTy l
  let y ← b.checkTy r
  let sp ← buildSplitCtx δs a.demands b.demands
  .ok ⟨out, a.sec.join b.sec, addDemands a.demands b.demands,
    mk sp (.weakenSec (sec_le_join_left a.sec b.sec) x)
          (.weakenSec (sec_le_join_right a.sec b.sec) y)⟩

/-- Elaborate a named-variable `SurfExpr` against `(φs, δs)`. -/
@[expose] def elabSurfExpr (φs : PhiScope) (δs : DeltaScope) :
    SurfExpr → Except String (ElabExprRes φs δs)
  | .litUnit =>
    .ok ⟨.unit, .pub, [], .litUnit (unusedEmptyDemands δs)⟩
  | .litBool b =>
    .ok ⟨.bool, .pub, [], .litBool b (unusedEmptyDemands δs)⟩
  | .litWord64 v =>
    .ok ⟨.word64, .pub, [], .litWord v.toBitVec (unusedEmptyDemands δs)⟩
  | .litAddr a =>
    .ok ⟨.addr, .pub, [], .litAddr a.toBitVec (unusedEmptyDemands δs)⟩
  | .litCap nodeId bankId rights => do
    if nodeId >= 2 ^ 64 || bankId >= 2 ^ 64 then
      throw "cap node and bank identifiers must fit in UInt64"
    .ok ⟨.cap, .pub, [], .litCap
      { nodeId := nodeId, bankId := bankId, rightsBits := rights, guardBits := 0, guardLen := 0 }
      (unusedEmptyDemands δs)⟩
  | .litGf64 v =>
    .ok ⟨.gf2_64, .pub, [], .litAlg StdRegime.gf2_64 (GF2_64.mk v.toBitVec) (unusedEmptyDemands δs)⟩
  | .litGf192 c0 c1 c2 =>
    .ok ⟨.gf2_192, .pub, [],
      .litAlg StdRegime.gf2_192
        (GF2_192.mk (GF2_64.mk c0.toBitVec) (GF2_64.mk c1.toBitVec) (GF2_64.mk c2.toBitVec))
      (unusedEmptyDemands δs)⟩
  | .litFp61 n => do
    if n >= fp61Mod then throw "fp61 literal must be below the modulus"
    .ok ⟨.fp61, .pub, [], .litAlg StdRegime.fp61 (Fp61.ofNat n) (unusedEmptyDemands δs)⟩
  | .var name => elabSurfVar φs δs name
  | .consumeUniq name => do
    match ← lookupDeltaScope name .uniq (by decide) δs with
    | some ⟨ty, sec, ds, dv⟩ =>
      .ok ⟨ty, sec, ds, .deltaVar dv⟩
    | none =>
      .error s!"consume_uniq '{name}' requires a .uniq-graded binding in Δ"
  | .readCell name => do
    let res ← elabSurfVar φs δs name
    match res with
    | ⟨.downPos inner, sec, ds, e⟩ =>
      .ok ⟨inner, sec, ds, .readCommitted e⟩
    | ⟨otherTy, _, _, _⟩ =>
      .error s!"read_cell expects committed cell type (downPos A) on '{name}', got {repr otherTy}"
  | .bvBin op a b => do
    elabBinary (← elabSurfExpr φs δs a) (← elabSurfExpr φs δs b)
      .word64 .word64 .word64 (Expr.bvBin op)
  | .ult64 a b => do
    elabBinary (← elabSurfExpr φs δs a) (← elabSurfExpr φs δs b)
      .word64 .word64 .bool Expr.bvUlt
  | .wordToAddr e => do
    let arg ← elabSurfExpr φs δs e
    .ok ⟨.addr, arg.sec, arg.demands, .wordToAddr (← arg.checkTy .word64)⟩
  | .addrOffset e off => do
    let arg ← elabSurfExpr φs δs e
    .ok ⟨.addr, arg.sec, arg.demands, .addrOffset off.toBitVec (← arg.checkTy .addr)⟩
  | .ringBin op a b => do
    let x ← elabSurfExpr φs δs a
    let .alg r := x.ty | throw s!"ring operation on {repr x.ty}"
    elabBinary x (← elabSurfExpr φs δs b) (.alg r) (.alg r) (.alg r) (Expr.algBin op)
  | .ringNeg e => do
    match ← elabSurfExpr φs δs e with
    | ⟨.alg r, s, d, arg⟩ => .ok ⟨.alg r, s, d, .algNeg arg⟩
    | ⟨ty, _, _, _⟩ => .error s!"negation requires a ring, got {repr ty}"
  | .ringScale coeff e => do
    match ← elabSurfExpr φs δs e with
    | ⟨.alg r, s, d, arg⟩ => .ok ⟨.alg r, s, d, .algScale (scaleCoeff r coeff) arg⟩
    | ⟨ty, _, _, _⟩ => .error s!"scale requires a ring, got {repr ty}"
  | .gf64Scale bits e => do
    let x ← elabSurfExpr φs δs e
    .ok ⟨.gf2_64, x.sec, x.demands,
      .algScale (GF2_64.mk bits.toBitVec) (← x.checkTy .gf2_64)⟩
  | .pair a b => do
    let x ← elabSurfExpr φs δs a
    let y ← elabSurfExpr φs δs b
    elabBinary x y x.ty y.ty (.prod x.ty y.ty) Expr.pair
  | .inl e b => do
    let x ← elabSurfExpr φs δs e
    .ok ⟨.sum x.ty b, x.sec, x.demands, .inl x.expr⟩
  | .inr a e => do
    let y ← elabSurfExpr φs δs e
    .ok ⟨.sum a y.ty, y.sec, y.demands, .inr y.expr⟩
  | .virtLift e => do
    match ← elabSurfExpr φs δs e with
    | ⟨.alg r, s, d, arg⟩ => .ok ⟨.upNeg r, s, d, .virtLift (exprDegree arg) arg⟩
    | ⟨ty, _, _, _⟩ => .error s!"virt_lift requires a ring, got {repr ty}"
  | .virtAdd a b => do
    let x ← elabSurfExpr φs δs a
    let .upNeg r := x.ty | throw s!"virt_add requires a coterm, got {repr x.ty}"
    elabBinary x (← elabSurfExpr φs δs b) (.upNeg r) (.upNeg r) (.upNeg r) Expr.virtAdd
  | .virtMul a b => do
    let x ← elabSurfExpr φs δs a
    let .upNeg r := x.ty | throw s!"virt_mul requires a coterm, got {repr x.ty}"
    elabBinary x (← elabSurfExpr φs δs b) (.upNeg r) (.upNeg r) (.upNeg r) Expr.virtMul
  | .forceVirt e => do
    match ← elabSurfExpr φs δs e with
    | ⟨.upNeg r, s, d, arg⟩ => .ok ⟨.alg r, s, d, .forceVirt arg⟩
    | ⟨ty, _, _, _⟩ => .error s!"force_virt requires a coterm, got {repr ty}"

/-- The scalar written to a core expression implements the source natural
multiple on every assignment, including characteristic two. -/
theorem elabSurfExpr_scale {φs δs e} {d : List FIPGrade} {s : SecrecyLabel} {r : StdRegime}
    {arg : Expr stdAlgSig (phiCtxOf φs) (withDemands δs d) (.alg r) s}
    (h : elabSurfExpr φs δs e = .ok ⟨.alg r, s, d, arg⟩) (n : Nat)
    (φ : PhiEnv (phiCtxOf φs)) (δ : DeltaEnv (withDemands δs d)) :
    let scaled := Expr.algScale (scaleCoeff r n) arg
    elabSurfExpr φs δs (.ringScale n e) = .ok ⟨.alg r, s, d, scaled⟩ ∧
    evalExpr φ δ scaled = Nat.rec (motive := fun _ => stdAlgSig.Carrier r)
      (stdAlgSig.ring r).zero (fun _ y => (stdAlgSig.ring r).add y (evalExpr φ δ arg)) n := by
  refine ⟨?_, scaleCoeff_mul r n (evalExpr φ δ arg)⟩
  simp only [elabSurfExpr, h, Bind.bind, Except.bind]

/-- Negative scale syntax negates the scaled value, preserving the
single read of the operand. -/
theorem elabSurfExpr_negative_scale :
    (match elabSurfExpr [] [] (.ringNeg (.ringScale 3 (.litFp61 4))) with
      | .ok ⟨.alg .fp61, _, _, t⟩ => (evalExpr .nil .nil t : Fp61).val = fp61Mod - 12
      | _ => False) := by
  rfl

/-- A virtual binary operation accepts operands of the same regime only.
Its two inputs may carry different secrecy labels. -/
theorem virtual_operands_checked :
    let args : PhiScope := [("y", .gf2_64, .hid)]
    let x := SurfExpr.virtLift (.litGf64 5)
    let y := SurfExpr.virtLift (.var "y")
    let z := SurfExpr.virtLift (.litFp61 5)
    (match elabSurfExpr args [] (.forceVirt (.virtMul x y)) with
      | .ok e => e.ty = .gf2_64 ∧ e.sec = .hid
      | .error _ => False) ∧
    (elabSurfExpr args [] (.virtAdd x z)).isOk = false := by
  exact ⟨⟨rfl, rfl⟩, rfl⟩

end Aurora.Surface.Core
