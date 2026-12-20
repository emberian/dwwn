module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.ArenaDecoder.Context
public import Aurora.Core.ArenaDecoder.Heads
public import Aurora.Core.ArenaDecoder.Values

/-!
# Lowering intrinsic terms to the annotated CAM

The two intrinsic contexts share one sequence of arena binders. Their renamings
advance together on every binding edge. Splitting a linear context only changes
the demands, so the positions survive a split unchanged. A leaf is marked from
the checked use label, including any permitted public-to-hidden promotion.

Word operators use the machine vocabulary directly. Other sorts carry their
own constructor fields from the arena wire codec. They remain available for
inspection even when the executable word decoder rejects their sort.
-/

@[expose] public section
namespace Aurora.Surface.Core

open Aurora.Core Aurora.Core.Syntax Aurora.Core.ABT Aurora.Core.ArenaDecoder

def camRaise (ρ : Nat → Nat) (n : Nat) := ρ n + 1

def camBind (ρ : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => ρ n + 1

def camTy : Ty stdAlgSig → Tree
  | .word 64 => Tree.node (.kernel (.Data 3 0)) []
  | a => packTy a

namespace CamField
export ExprField (con prim prim_roundtrip)
end CamField

/-- The data and algebraic cases retain the erased type indices, including
the unused summand and polynomial regime. Only a 64-bit word gets Prim64. -/
def lowerCamExpr {Φ D a s} (φ δ : Nat → Nat) : Expr stdAlgSig Φ D a s → Tree
  | .litUnit _ => CamField.con s 40 []
  | .litBool b _ => CamField.con s 41 [pack b]
  | .litWord (w := w) v _ =>
    if w = 64 then
      Tree.node (.kernel (.Prim64 (.lit (UInt64.ofNat v.toNat)))) [] (hidden := s == .hid)
    else CamField.con s 42 [pack w, pack v]
  | .litAddr x _ => CamField.con s 43 [pack x]
  | .litCap x _ => CamField.con s 44 [pack x]
  | .litAlg r x _ => CamField.con s 45 [pack r, pack x]
  | .phiVar v _ => Tree.var (φ (phiIdx v)) (s == .hid)
  | .deltaVar v => Tree.var (δ (deltaIdx v)) (s == .hid)
  | .weakenSec _ x =>
    if s == .hid then CamField.con s 48 [lowerCamExpr φ δ x] else lowerCamExpr φ δ x
  | .bvBin (w := w) op _ x y =>
    if w = 64 then
      Tree.node (.kernel (.Prim64 (.bin (CamField.prim op))))
        [(0, lowerCamExpr φ δ x), (0, lowerCamExpr φ δ y)] (hidden := s == .hid)
    else CamField.con s 65 [pack w, pack op, lowerCamExpr φ δ x, lowerCamExpr φ δ y]
  | .bvUlt (w := w) _ x y => CamField.con s 50 [pack w, lowerCamExpr φ δ x, lowerCamExpr φ δ y]
  | .wordToAddr x => CamField.con s 51 [lowerCamExpr φ δ x]
  | .addrOffset off x => CamField.con s 52 [pack off, lowerCamExpr φ δ x]
  | .algNeg (r := r) x => CamField.con s 53 [pack r, lowerCamExpr φ δ x]
  | .algScale (r := r) c x => CamField.con s 54 [pack r, pack c, lowerCamExpr φ δ x]
  | .algBin (r := r) op _ x y =>
    CamField.con s 55 [pack r, pack op, lowerCamExpr φ δ x, lowerCamExpr φ δ y]
  | .pair _ x y => CamField.con s 56 [lowerCamExpr φ δ x, lowerCamExpr φ δ y]
  | .inl (b := b) x => CamField.con s 57 [pack b, lowerCamExpr φ δ x]
  | .inr (a := a) y => CamField.con s 58 [pack a, lowerCamExpr φ δ y]
  | .readCommitted x => CamField.con s 59 [lowerCamExpr φ δ x]
  | .virtLift (r := r) d x => CamField.con s 60 [pack r, pack d, lowerCamExpr φ δ x]
  | .virtPullbackLin (r := r) c x => CamField.con s 61 [pack r, pack c, lowerCamExpr φ δ x]
  | .virtAdd (r := r) _ x y => CamField.con s 62 [pack r, lowerCamExpr φ δ x, lowerCamExpr φ δ y]
  | .virtMul (r := r) _ x y => CamField.con s 63 [pack r, lowerCamExpr φ δ x, lowerCamExpr φ δ y]
  | .forceVirt (r := r) x => CamField.con s 64 [pack r, lowerCamExpr φ δ x]

/-- Thread the PC and continuation directly into the terminal batch node. -/
def camRegs {Φ D} (φ δ : Nat → Nat) (tail : List Tree) : RegWriteBatch stdAlgSig Φ D → List Tree
  | .nil _ => tail
  | .cons _ _ v vs => lowerCamExpr φ δ v :: camRegs φ δ tail vs

theorem camRegs_length {Φ D} (φ δ : Nat → Nat) (tail : List Tree)
    (vs : RegWriteBatch stdAlgSig Φ D) :
    (camRegs φ δ tail vs).length = (regWriteIds vs).length + tail.length := by
  induction vs <;> simp [camRegs, regWriteIds, Nat.succ_add, *]

def camBatch {Φ D P} (φ δ : Nat → Nat) (writes : RegWriteBatch stdAlgSig Φ D)
    (pc : Option (Expr stdAlgSig Φ P .addr .pub)) (k : Tree) : Tree :=
  let fields := camRegs φ δ (match pc with
    | some x => [lowerCamExpr φ δ x,k]
    | none => [k]) writes
  Tree.node (.parCommit (regWriteIds writes) pc.isSome) (fields.map fun x => (0,x)) (by
    rw [List.map_map]
    have len : fields.length = (regWriteIds writes).length + pc.isSome.toNat + 1 := by
      cases pc <;> simp [fields, camRegs_length, Nat.add_assoc]
    exact (List.map_const' (l := fields) (b := 0)).trans (by rw [len]; rfl))

/-- Intrinsic word cuts specialize to the ordinary value cut. A need-bound
expression is pure, and its sharing shift survives as a separate unary edge.
An effectful right-hand side is always sequenced by a positive cut. -/
def lowerCamTerm {Φ D i j a s} (φ δ : Nat → Nat) : Term stdAlgSig Φ D i j a s → Tree
  | .ret _ e => lowerCamExpr φ δ e
  | .letNeed (a := t) (secA := l) _ _ _ rhs body =>
    Tree.node (.kernel (.Cut .pos))
      [(0, Tree.node (.kernel (.Shift .downNeed)) [(0, lowerCamExpr φ δ rhs)]),
       (0, camTy t), (1, lowerCamTerm (camRaise φ) (camBind δ) body)] (hidden := l == .hid)
  | .letPhi (a := t) _ rhs body =>
    Tree.node (.kernel (.Cut .pos))
      [(0, lowerCamTerm φ δ rhs), (0, camTy t), (1, lowerCamTerm (camBind φ) (camRaise δ) body)]
  | .letPair (secP := l) g h _ _ _ x k =>
    Tree.node (.kernel (.ElimPos .pos [2]))
      [(0, lowerCamExpr φ δ x), (1, pack (g,h)),
       (2, lowerCamTerm (camRaise (camRaise φ)) (camBind (camBind δ)) k)] (hidden := l == .hid)
  | .shiftCommit (secA := l) holder tag _ _ _ x k =>
    Tree.node (.shiftCommit holder.tagWord.toUInt8 tag (l == .hid))
      -- The transcript absorbs the static input phase plus the runtime offset.
      [(0, CamField.con .pub 74 [pack i, lowerCamExpr φ δ x]),
       (1, lowerCamTerm (camRaise φ) (camBind δ) k)]
  | .squeezeChallenge (pMid := m) _ _ codec k =>
    Tree.node (.squeezeChal codec.val (m - i)) [(1, lowerCamTerm (camBind φ) (camRaise δ) k)]
  | .readReg r _ _ k =>
    Tree.node (.kernel (.Cut .pos))
      [(0, Tree.node (.readReg r) []), (0, camTy (.word 64)),
       (1, lowerCamTerm (camRaise φ) (camBind δ) k)]
  | .readPc _ _ k =>
    Tree.node (.kernel (.Cut .pos))
      [(0, CamField.con .pub 70 []), (0, camTy .addr),
       (1, lowerCamTerm (camRaise φ) (camBind δ) k)]
  | .memLoad space width _ _ _ addr k =>
    Tree.node (.memLoad space width.byteCount)
      [(0, lowerCamExpr φ δ addr), (1, lowerCamTerm (camRaise φ) (camBind δ) k)]
  | .memStore space width _ _ addr x k =>
    CamField.con .pub 71 [pack space, pack width, lowerCamExpr φ δ addr, lowerCamExpr φ δ x,
      lowerCamTerm φ δ k]
  | .specCapCheck bank rights _ cap k =>
    CamField.con .pub 72 [pack bank, pack rights, lowerCamExpr φ δ cap, lowerCamTerm φ δ k]
  | .parCommit _ _ writes pc _ k => camBatch φ δ writes pc (lowerCamTerm φ δ k)
  | .gammaMux (secCond := l) _ cond t e =>
    Tree.node (.gammaMux (l == .hid))
      [(0, lowerCamExpr φ δ cond), (0, lowerCamTerm φ δ t), (0, lowerCamTerm φ δ e)]
  | .thetaLoop (phaseStride := stride) fuel _ x step k =>
    Tree.node (.thetaLoop fuel stride)
      [(0, lowerCamExpr φ δ x), (1, lowerCamTerm (camRaise φ) id step),
       (1, lowerCamTerm (camRaise φ) (camBind δ) k)] (hidden := s == .hid)
  | .bridgeCut (w := w) (secB := l) r t _ _ _ _ _ x k =>
    Tree.node (.bridgeCut (stdAlgSig.challengeCodec r) (stdAlgSig.challengeCodec t) w)
      [(0, lowerCamExpr φ δ x), (2, lowerCamTerm (camRaise (camRaise φ)) (camBind (camBind δ)) k)]
      (hidden := l == .hid)
  | .parkCut slot gen tag neg expected words _ x =>
    letI := denoteWire neg
    Tree.node (.coSubCut slot gen tag false)
      [(0, CamField.con s 73 [pack neg, pack expected, pack words, lowerCamExpr φ δ x])]
      (hidden := s == .hid)
  | .fillCut _ _ _ _ _ _ x y k =>
    Tree.node (.coSubCut 0 0 0 true)
      [(0, lowerCamExpr φ δ x), (0, lowerCamExpr φ δ y),
       (2, lowerCamTerm (camRaise (camRaise φ)) (camBind (camBind δ)) k)] (hidden := s == .hid)
  | .caseSum (secP := l) g h _ _ _ x left right =>
    Tree.node (.kernel (.ElimPos .pos [1,1]))
      [(0, lowerCamExpr φ δ x), (1, pack (g,h)),
       (1, lowerCamTerm (camRaise φ) (camBind δ) left),
       (1, lowerCamTerm (camRaise φ) (camBind δ) right)] (hidden := l == .hid)

/-- Open inputs are ordered Φ followed by Δ. Every new binder precedes both. -/
def termCamTree {Φ D i j a s} (t : Term stdAlgSig Φ D i j a s) :=
  lowerCamTerm id (· + Φ.length) t

def internTermToCam {Φ D i j a s} (A : HomoiconicArena) (t : Term stdAlgSig Φ D i j a s) :
    Option (HomoiconicArena × CamHandle) :=
  A.internAnnotatedNode (termCamTree t).val

end Aurora.Surface.Core
end
