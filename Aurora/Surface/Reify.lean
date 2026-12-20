module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/
public import Aurora.Core.Syntax
public meta import Aurora.Core.Syntax
public meta import Lean

/-!
# Constructor quotation for checked Aurora terms

The term elaborator has already resolved names, inferred phases and split
resources. Quote that derivation, including its actual context indices. The
kernel checks the local grade, phase and secrecy conditions by reduction on
closed values. No surface syntax, name search or demand inference survives.
-/

public section
namespace Aurora.Surface.Elab
open Aurora.Core Aurora.Core.Syntax

namespace Reify

theorem notBot (g : FIPGrade) (h : decide (g ≠ .bot) = true) : g ≠ .bot :=
  of_decide_eq_true h

theorem live (g : FIPGrade) (h : decide (g ≠ .zero ∧ g ≠ .bot) = true) :
    g ≠ .zero ∧ g ≠ .bot := of_decide_eq_true h

theorem admissible (a : Ty stdAlgSig) (g : FIPGrade) (h : g ≠ .zero ∧ g ≠ .bot)
    (ha : tyAllowsGrade a g = true) : (g ≠ .zero ∧ g ≠ .bot) ∧ tyAllowsGrade a g = true :=
  ⟨h, ha⟩

@[expose] def canonicalCodec (r : StdRegime) :
    { c : ChallengeCodec // c = stdAlgSig.challengeCodec r } :=
  ⟨_, rfl⟩

@[expose] def unusedWithoutPc (Φ : List (Ty stdAlgSig × SecrecyLabel)) (Δ : List (BindEntry stdAlgSig))
    (u : UnusedCtx Δ) : (none : Option (Expr stdAlgSig Φ Δ .addr .pub)).isNone = true → UnusedCtx Δ :=
  fun _ => u

@[expose] def unusedWithPc {Φ Δ} (e : Expr stdAlgSig Φ Δ .addr .pub) :
    (some e).isNone = true → UnusedCtx Δ := fun h => nomatch h

end Reify

meta section
open Lean hiding Expr
open Reify

private abbrev Q := Lean.Expr
private abbrev T := Ty stdAlgSig
private abbrev P := List (T × SecrecyLabel)
private abbrev D := List (BindEntry stdAlgSig)

private def sigQ := mkConst ``stdAlgSig
private def ctor (name : Name) (fields : Array Q) : Q :=
  mkAppN (mkApp (mkConst name) sigQ) fields
private def n := mkRawNatLit
private def bv {w : Nat} (v : BitVec w) := mkApp2 (mkConst ``BitVec.ofNat) (n w) (n v.toNat)
private def u64 (v : UInt64) := mkApp (mkConst ``UInt64.ofNat) (n v.toNat)
private def u8 (v : UInt8) := mkApp (mkConst ``UInt8.ofNat) (n v.toNat)

private def consQ (a x t : Q) := mkApp3 (mkConst ``List.cons [.zero]) a x t
private def qList {α : Type} (a : Q) (f : α → Q) (xs : List α) : Q :=
  xs.foldr (fun x t => consQ a (f x) t)
    (mkApp (mkConst ``List.nil [.zero]) a)
private def qOption {α : Type} (a : Q) (f : α → Q) : Option α → Q
  | none => mkApp (mkConst ``Option.none [.zero]) a
  | some x => mkApp2 (mkConst ``Option.some [.zero]) a (f x)
private def qProd (a b x y : Q) := mkApp4 (mkConst ``Prod.mk [.zero, .zero]) a b x y

private def sec : SecrecyLabel → Q
  | .pub => mkConst ``SecrecyLabel.pub
  | .hid => mkConst ``SecrecyLabel.hid

private def grade : FIPGrade → Q
  | .zero => mkConst ``FIPGrade.zero
  | .uniq => mkConst ``FIPGrade.uniq
  | .lin => mkConst ``FIPGrade.lin
  | .linExact => mkConst ``FIPGrade.linExact
  | .omega => mkConst ``FIPGrade.omega
  | .bot => mkConst ``FIPGrade.bot

private def regime : StdRegime → Q
  | .gf2 => mkConst ``StdRegime.gf2
  | .gf2_64 => mkConst ``StdRegime.gf2_64
  | .gf2_192 => mkConst ``StdRegime.gf2_192
  | .intRing => mkConst ``StdRegime.intRing
  | .fp61 => mkConst ``StdRegime.fp61
  | .cycloModQ => mkConst ``StdRegime.cycloModQ

private def ty : T → Q
  | .unit => ctor ``Ty.unit #[]
  | .bool => ctor ``Ty.bool #[]
  | .word w => ctor ``Ty.word #[n w]
  | .addr => ctor ``Ty.addr #[]
  | .cap => ctor ``Ty.cap #[]
  | .alg r => ctor ``Ty.alg #[regime r]
  | .prod a b => ctor ``Ty.prod #[ty a, ty b]
  | .sum a b => ctor ``Ty.sum #[ty a, ty b]
  | .downPos a => ctor ``Ty.downPos #[ty a]
  | .upNeg r => ctor ``Ty.upNeg #[regime r]
  | .sharedNeed a => ctor ``Ty.sharedNeed #[ty a]
  | .coCut a b => ctor ``Ty.coCut #[ty a, ty b]

private def denote (t : T) := ctor ``Ty.denote #[ty t]
private def cap (c : CapVal) : Q :=
  mkApp5 (mkConst ``CapVal.mk) (n c.nodeId) (n c.bankId) (u8 c.rightsBits) (n c.guardBits) (n c.guardLen)
private def gf (x : GF2_64) := mkApp (mkConst ``GF2_64.mk) (bv x.val)

private def scalar : (r : StdRegime) → stdAlgSig.Carrier r → Q
  | .gf2, x => toExpr (α := Bool) x
  | .gf2_64, x => gf x
  | .gf2_192, x => mkApp3 (mkConst ``GF2_192.mk) (gf x.c0) (gf x.c1) (gf x.c2)
  | .intRing, x => toExpr (α := Int) x
  | .fp61, x => mkApp (mkConst ``Fp61.ofNat) (n x.val)
  | .cycloModQ, x =>
    mkApp4 (mkConst ``CycloModQ.ofCoeffs) (n x.c0.val) (n x.c1.val) (n x.c2.val) (n x.c3.val)

private def wordsQ : Option (List UInt64) → Q :=
  qOption (mkApp (mkConst ``List [.zero]) (mkConst ``UInt64)) (qList (mkConst ``UInt64) u64)

/-- Quote a closed contract at its actual demand type, including nested sums and products. -/
private def value : (a : T) → a.denote → Q
  | .unit, _ => mkConst ``Unit.unit
  | .bool, x => toExpr (α := Bool) x
  | .word w, x => bv (w := w) x
  | .addr, x => bv (w := 64) x
  | .cap, x => cap x
  | .alg r, x => scalar r x
  | .prod a b, x => qProd (denote a) (denote b) (value a x.1) (value b x.2)
  | .sum a b, .inl x => mkApp3 (mkConst ``Sum.inl [.zero, .zero]) (denote a) (denote b) (value a x)
  | .sum a b, .inr y => mkApp3 (mkConst ``Sum.inr [.zero, .zero]) (denote a) (denote b) (value b y)
  | .downPos a, x => mkApp3 (mkConst ``CommittedCell.mk) (denote a) (value a x.val) (n x.phase)
  | .upNeg r, x => mkApp3 (mkConst ``VirtualWire.mk) (denote (.alg r)) (scalar r x.val) (n x.deg)
  | .sharedNeed a, x => value a x
  | .coCut a b, x =>
    mkAppN (mkConst ``PendingCutVal.mk) #[denote a, denote b, n x.slotIdx, n x.gen, value a x.payload,
      n x.demandTag, qOption (denote b) (value b) x.expectedPlug, wordsQ x.demandWords,
      qOption (mkConst ``CamHandle) (fun h => mkApp (mkConst ``Aurora.Core.ABT.CamHandle.ofNat) (n h.toNat)) x.demandHandle]

private def tyQ := ctor ``Ty #[]
private def secQ := mkConst ``SecrecyLabel
private def phiHead (h : T × SecrecyLabel) := qProd tyQ secQ (ty h.1) (sec h.2)
private def phiConsTy := mkApp2 (mkConst ``Prod [.zero, .zero]) tyQ secQ
private def phi : P → Q := qList phiConsTy phiHead
private def entry (e : BindEntry stdAlgSig) := ctor ``BindEntry.mk #[ty e.ty, grade e.grade, sec e.sec]
private def entryTy := ctor ``BindEntry #[]
private def delta : D → Q := qList entryTy entry

-- All closed Boolean obligations, including SubFIP and secrecy weakening,
-- reduce to the same equality. The kernel validates each instantiation.
private def yes := mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Bool) (mkConst ``Bool.true)
private def phase (p q : Nat) := mkApp3 (mkConst ``Nat.le_of_ble_eq_true) (n p) (n q) yes
private def liveQ (g : FIPGrade) := mkApp2 (mkConst ``live) (grade g) yes
private def notBotQ (g : FIPGrade) := mkApp2 (mkConst ``notBot) (grade g) yes

-- Reify the context suffix together with its derivation. Re-quoting each
-- suffix independently would make a single n-slot split quadratic.
private def unusedQ : {Δ : D} → UnusedCtx Δ → Q × Q
  | _, .nil => (delta [], ctor ``UnusedCtx.nil #[])
  | _, @UnusedCtx.cons _ h _ _ rest =>
    let (t, q) := unusedQ rest
    let x := entry h
    (consQ entryTy x t, ctor ``UnusedCtx.cons #[x, t, yes, q])

private def unused {Δ : D} (u : UnusedCtx Δ) := (unusedQ u).2

private def splitWithCtx : {l r d : D} → SplitCtx l r d → Q × Q × Q × Q
  | _, _, _, .nil => (delta [], delta [], delta [], ctor ``SplitCtx.nil #[])
  | _, _, _, @SplitCtx.cons _ a g₁ g₂ g s _ _ _ _ _ rest =>
    let (l, r, d, q) := splitWithCtx rest
    let push := fun i tail => consQ entryTy (entry ⟨a, i, s⟩) tail
    (push g₁ l, push g₂ r, push g d,
      ctor ``SplitCtx.cons #[ty a, grade g₁, grade g₂, grade g, sec s, l, r, d,
        notBotQ (g₁.add g₂), yes, q])

private def splitQ {l r d : D} (sp : SplitCtx l r d) := (splitWithCtx sp).2.2.2

private def pVarQ : {Φ : P} → {a : T} → {s : SecrecyLabel} → PhiVar Φ a s → Q × Q
  | _, _, _, @PhiVar.here _ a b s t _ =>
    let rest := phi t
    (consQ phiConsTy (phiHead (a,b)) rest, ctor ``PhiVar.here #[ty a, sec b, sec s, rest, yes])
  | _, _, _, @PhiVar.there _ h a s _ v =>
    let (rest, q) := pVarQ v
    let x := phiHead h
    (consQ phiConsTy x rest, ctor ``PhiVar.there #[x, ty a, sec s, rest, q])

private def dVarQ : {Δ : D} → {a : T} → {s : SecrecyLabel} → DeltaVar Δ a s → Q × Q
  | _, _, _, @DeltaVar.here _ a g b s _ _ _ u =>
    let (rest, q) := unusedQ u
    (consQ entryTy (entry ⟨a,g,b⟩) rest,
      ctor ``DeltaVar.here #[ty a, grade g, sec b, sec s, rest, yes, yes, q])
  | _, _, _, @DeltaVar.there _ h a s _ _ v =>
    let (rest, q) := dVarQ v
    let x := entry h
    (consQ entryTy x rest, ctor ``DeltaVar.there #[x, ty a, sec s, rest, yes, q])

private def bvOp : BvBinOp → Q
  | .add => mkConst ``BvBinOp.add
  | .sub => mkConst ``BvBinOp.sub
  | .mul => mkConst ``BvBinOp.mul
  | .bitXor => mkConst ``BvBinOp.bitXor
  | .bitAnd => mkConst ``BvBinOp.bitAnd

private def algOp : AlgBinOp → Q
  | .add => mkConst ``AlgBinOp.add
  | .sub => mkConst ``AlgBinOp.sub
  | .mul => mkConst ``AlgBinOp.mul

private def exprQ : {Φ : P} → {Δ : D} → {a : T} → {s : SecrecyLabel} →
    Expr stdAlgSig Φ Δ a s → Q
  | Φ, Δ, _, s, .litUnit u => ctor ``Expr.litUnit #[phi Φ, delta Δ, sec s, unused u]
  | Φ, Δ, _, s, .litBool b u => ctor ``Expr.litBool #[phi Φ, delta Δ, sec s, toExpr b, unused u]
  | Φ, Δ, _, s, .litWord (w := w) x u =>
    ctor ``Expr.litWord #[phi Φ, delta Δ, n w, sec s, bv x, unused u]
  | Φ, Δ, _, s, .litAddr x u => ctor ``Expr.litAddr #[phi Φ, delta Δ, sec s, bv x, unused u]
  | Φ, Δ, _, s, .litCap x u => ctor ``Expr.litCap #[phi Φ, delta Δ, sec s, cap x, unused u]
  | Φ, Δ, _, s, .litAlg r x u =>
    ctor ``Expr.litAlg #[phi Φ, delta Δ, sec s, regime r, scalar r x, unused u]
  | _, _, a, s, .phiVar v u =>
    let (p, x) := pVarQ v
    let (d, y) := unusedQ u
    ctor ``Expr.phiVar #[p, d, ty a, sec s, x, y]
  | Φ, _, a, s, .deltaVar v =>
    let (d, x) := dVarQ v
    ctor ``Expr.deltaVar #[phi Φ, d, ty a, sec s, x]
  | Φ, Δ, a, s, .weakenSec (s₁ := b) _ e =>
    ctor ``Expr.weakenSec #[phi Φ, delta Δ, ty a, sec b, sec s, yes, exprQ e]
  | Φ, Δ, _, s, .bvBin (Δ₁ := l) (Δ₂ := r) (w := w) op sp x y =>
    ctor ``Expr.bvBin #[phi Φ, delta l, delta r, delta Δ, n w, sec s, bvOp op, splitQ sp,
      exprQ x, exprQ y]
  | Φ, Δ, _, s, .bvUlt (Δ₁ := l) (Δ₂ := r) (w := w) sp x y =>
    ctor ``Expr.bvUlt #[phi Φ, delta l, delta r, delta Δ, n w, sec s, splitQ sp, exprQ x, exprQ y]
  | Φ, Δ, _, s, .wordToAddr e => ctor ``Expr.wordToAddr #[phi Φ, delta Δ, sec s, exprQ e]
  | Φ, Δ, _, s, .addrOffset off e => ctor ``Expr.addrOffset #[phi Φ, delta Δ, sec s, bv off, exprQ e]
  | Φ, Δ, _, s, .algNeg (r := r) e => ctor ``Expr.algNeg #[phi Φ, delta Δ, regime r, sec s, exprQ e]
  | Φ, Δ, _, s, .algScale (r := r) k e =>
    ctor ``Expr.algScale #[phi Φ, delta Δ, regime r, sec s, scalar r k, exprQ e]
  | Φ, Δ, _, s, .algBin (Δ₁ := l) (Δ₂ := r) (r := reg) op sp x y =>
    ctor ``Expr.algBin #[phi Φ, delta l, delta r, delta Δ, regime reg, sec s, algOp op, splitQ sp,
      exprQ x, exprQ y]
  | Φ, Δ, _, s, .pair (Δ₁ := l) (Δ₂ := r) (a := a) (b := b) sp x y =>
    ctor ``Expr.pair #[phi Φ, delta l, delta r, delta Δ, ty a, ty b, sec s, splitQ sp, exprQ x, exprQ y]
  | Φ, Δ, _, s, .inl (a := a) (b := b) e => ctor ``Expr.inl #[phi Φ, delta Δ, ty a, ty b, sec s, exprQ e]
  | Φ, Δ, _, s, .inr (a := a) (b := b) e => ctor ``Expr.inr #[phi Φ, delta Δ, ty a, ty b, sec s, exprQ e]
  | Φ, Δ, a, s, .readCommitted e => ctor ``Expr.readCommitted #[phi Φ, delta Δ, ty a, sec s, exprQ e]
  | Φ, Δ, _, s, .virtLift (r := r) d e => ctor ``Expr.virtLift #[phi Φ, delta Δ, regime r, sec s, n d, exprQ e]
  | Φ, Δ, _, s, .virtPullbackLin (r := r) k e =>
    ctor ``Expr.virtPullbackLin #[phi Φ, delta Δ, regime r, sec s, scalar r k, exprQ e]
  | Φ, Δ, _, s, .virtAdd (Δ₁ := l) (Δ₂ := r) (r := reg) sp x y =>
    ctor ``Expr.virtAdd #[phi Φ, delta l, delta r, delta Δ, regime reg, sec s, splitQ sp, exprQ x, exprQ y]
  | Φ, Δ, _, s, .virtMul (Δ₁ := l) (Δ₂ := r) (r := reg) sp x y =>
    ctor ``Expr.virtMul #[phi Φ, delta l, delta r, delta Δ, regime reg, sec s, splitQ sp, exprQ x, exprQ y]
  | Φ, Δ, _, s, .forceVirt (r := r) e => ctor ``Expr.forceVirt #[phi Φ, delta Δ, regime r, sec s, exprQ e]

private def holderQ : CommitHolder → Q
  | .localProver => mkConst ``CommitHolder.localProver
  | .blindedTwoParty => mkConst ``CommitHolder.blindedTwoParty
  | .offlineDA => mkConst ``CommitHolder.offlineDA

private def widthQ : ByteWidth → Q
  | .b1 => mkConst ``ByteWidth.b1
  | .b2 => mkConst ``ByteWidth.b2
  | .b4 => mkConst ``ByteWidth.b4
  | .b8 => mkConst ``ByteWidth.b8

private def writesQ {Φ : P} : {Δ : D} → RegWriteBatch stdAlgSig Φ Δ → Q
  | Δ, .nil u => ctor ``RegWriteBatch.nil #[phi Φ, delta Δ, unused u]
  | Δ, .cons (Δ₁ := l) (Δ₂ := r) i sp e ws =>
    ctor ``RegWriteBatch.cons #[phi Φ, delta l, delta r, delta Δ, n i, splitQ sp, exprQ e, writesQ ws]

private def pcQ {Φ : P} {Δ : D} (pc : Option (Expr stdAlgSig Φ Δ .addr .pub))
    (h : pc.isNone = true → UnusedCtx Δ) : Q × Q :=
  let a := ctor ``Expr #[phi Φ, delta Δ, ty .addr, sec .pub]
  let pc' := qOption a exprQ pc
  match pc with
  | none => (pc', mkApp3 (mkConst ``unusedWithoutPc) (phi Φ) (delta Δ) (unused (h rfl)))
  | some e => (pc', mkApp3 (mkConst ``unusedWithPc) (phi Φ) (delta Δ) (exprQ e))

private def termQ : {Φ : P} → {Δ : D} → {p q : Nat} → {a : T} → {s : SecrecyLabel} →
    Term stdAlgSig Φ Δ p q a s → Q
  | Φ, Δ, p, q, a, s, .ret _ e =>
    ctor ``Term.ret #[phi Φ, delta Δ, n p, n q, ty a, sec s, phase p q, exprQ e]
  | Φ, Δ, p, q, b, s, .letNeed (Δ₁ := l) (Δ₂ := r) (a := a) (secA := u) g _ sp e k =>
    ctor ``Term.letNeed #[phi Φ, delta l, delta r, delta Δ, n p, n q, ty a, ty b, sec u, sec s,
      grade g, mkApp4 (mkConst ``admissible) (ty a) (grade g) (liveQ g) yes, splitQ sp, exprQ e, termQ k]
  | Φ, Δ, p, q, b, s, .letPhi (Δ₁ := l) (Δ₂ := r) (pMid := m) (a := a) sp t k =>
    ctor ``Term.letPhi #[phi Φ, delta l, delta r, delta Δ, n p, n m, n q, ty a, ty b, sec s,
      splitQ sp, termQ t, termQ k]
  | Φ, Δ, p, q, b, s, .letPair (Δ₁ := l) (Δ₂ := r) (a₁ := a) (a₂ := c) (secP := u) g f _ _ sp e k =>
    ctor ``Term.letPair #[phi Φ, delta l, delta r, delta Δ, n p, n q, ty a, ty c, ty b, sec u, sec s,
      grade g, grade f, notBotQ g, notBotQ f, splitQ sp, exprQ e, termQ k]
  | Φ, Δ, p, q, b, s, .shiftCommit (Δ₁ := l) (Δ₂ := r) (a := a) (secA := u) h tag g _ sp e k =>
    ctor ``Term.shiftCommit #[phi Φ, delta l, delta r, delta Δ, n p, n q, ty a, ty b, sec u, sec s,
      holderQ h, u64 tag, grade g, liveQ g, splitQ sp, exprQ e, termQ k]
  | Φ, Δ, p, q, b, s, .squeezeChallenge (pMid := m) r _ _ k =>
    ctor ``Term.squeezeChallenge #[phi Φ, delta Δ, n p, n m, n q, ty b, sec s, regime r,
      phase (p+1) m, mkApp (mkConst ``canonicalCodec) (regime r), termQ k]
  | Φ, Δ, p, q, b, s, .readReg i g _ k =>
    ctor ``Term.readReg #[phi Φ, delta Δ, n p, n q, ty b, sec s, n i, grade g, liveQ g, termQ k]
  | Φ, Δ, p, q, b, s, .readPc g _ k =>
    ctor ``Term.readPc #[phi Φ, delta Δ, n p, n q, ty b, sec s, grade g, liveQ g, termQ k]
  | Φ, Δ, p, q, b, s, .memLoad (Δ₁ := l) (Δ₂ := r) i w g _ sp e k =>
    ctor ``Term.memLoad #[phi Φ, delta l, delta r, delta Δ, n p, n q, ty b, sec s,
      n i, widthQ w, grade g, liveQ g, splitQ sp, exprQ e, termQ k]
  | Φ, Δ, p, q, b, s, .memStore (Δ₁ := l) (Δ₂ := r) (Δ₁₂ := lr) (Δ₃ := d) i w sp sr e v k =>
    ctor ``Term.memStore #[phi Φ, delta l, delta r, delta lr, delta d, delta Δ, n p, n q, ty b, sec s,
      n i, widthQ w, splitQ sp, splitQ sr, exprQ e, exprQ v, termQ k]
  | Φ, Δ, p, q, b, s, .specCapCheck (Δ₁ := l) (Δ₂ := r) bank rights sp e k =>
    ctor ``Term.specCapCheck #[phi Φ, delta l, delta r, delta Δ, n p, n q, ty b, sec s,
      n bank, u8 rights, splitQ sp, exprQ e, termQ k]
  | Φ, Δ, p, q, b, s, .parCommit (Δ₁ := l) (Δ₂ := r) (Δ₁₂ := lr) (Δ₃ := d) sp sr ws pc h k =>
    let (next, u) := pcQ pc h
    ctor ``Term.parCommit #[phi Φ, delta l, delta r, delta lr, delta d, delta Δ, n p, n q, ty b, sec s,
      splitQ sp, splitQ sr, writesQ ws, next, u, termQ k]
  | Φ, Δ, p, q, b, s, .gammaMux (Δ₁ := l) (Δ₂ := r) (secCond := c) sp e x y =>
    ctor ``Term.gammaMux #[phi Φ, delta l, delta r, delta Δ, n p, n q, ty b, sec c, sec s,
      splitQ sp, exprQ e, termQ x, termQ y]
  | Φ, Δ, p, q, c, s, .thetaLoop (Δ₁ := l) (Δ₂ := r) (a := a) (b := b) (phaseStride := d) fuel sp e t k =>
    ctor ``Term.thetaLoop #[phi Φ, delta l, delta r, delta Δ, n p, n q, ty a, ty b, ty c, sec s,
      n d, n fuel, splitQ sp, exprQ e, termQ t, termQ k]
  | Φ, Δ, p, q, b, s, .bridgeCut (Δ₁ := l) (Δ₂ := r) (w := w) (secB := u) i j g f _ _ sp e k =>
    ctor ``Term.bridgeCut #[phi Φ, delta l, delta r, delta Δ, n p, n q, n w, ty b, sec u, sec s,
      regime i, regime j, grade g, grade f, liveQ g, liveQ f, splitQ sp, exprQ e, termQ k]
  | Φ, Δ, p, q, _, s, .parkCut (posA := a) i gen tag b plug ws _ e =>
    ctor ``Term.parkCut #[phi Φ, delta Δ, n p, n q, ty a, sec s, n i, n gen, n tag, ty b,
      qOption (denote b) (value b) plug, wordsQ ws, phase p q, exprQ e]
  | Φ, Δ, p, q, c, s, .fillCut (Δ₁ := l) (Δ₂ := r) (Δ₃ := d) (Δ₂₃ := rd) (posA := a) (negB := b)
      g f _ _ sp sr x y k =>
    ctor ``Term.fillCut #[phi Φ, delta l, delta r, delta d, delta rd, delta Δ, n p, n q,
      ty a, ty b, ty c, sec s, grade g, grade f, liveQ g, liveQ f, splitQ sp, splitQ sr, exprQ x, exprQ y, termQ k]
  | Φ, Δ, p, q, b, s, .caseSum (Δ₁ := l) (Δ₂ := r) (a₁ := a) (a₂ := c) (secP := u) g f _ _ sp e x y =>
    ctor ``Term.caseSum #[phi Φ, delta l, delta r, delta Δ, n p, n q, ty a, ty c, ty b, sec u, sec s,
      grade g, grade f, liveQ g, liveQ f, splitQ sp, exprQ e, termQ x, termQ y]

/-- Reify a closed derivation. Share repeated type and context indices before kernel checking. -/
def reifyCheckedTerm {Φ Δ p q a s} (t : Term stdAlgSig Φ Δ p q a s) : Lean.Elab.Term.TermElabM Lean.Expr :=
  pure (Lean.ShareCommon.shareCommon (termQ t))

end
end Aurora.Surface.Elab
