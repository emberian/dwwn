module
public import Aurora.Core.ArenaDecoder.Batch
public import Aurora.Core.ArenaDecoder.Contract

/-! # Typed term layers

The outer constructor identifies the introduction rule. Its fields recover
indices forgotten by the result, including both sides of each split.
Machine instructions live on native operator nodes. The decoder checks
the entire annotated layer against the reconstructed term before export,
including the visibility and weight on every edge target.
-/

public section
namespace Aurora.Core.ArenaDecoder
open Aurora.Core.ABT Aurora.Core.Syntax
open ExprField (con)

@[expose] def holderByte (h : CommitHolder) : UInt8 := h.tagWord.toUInt8

variable {Sig : AlgSig} [Wire Sig.Regime] [∀ r, Wire (Sig.Carrier r)]

/-- Quotation is structural on the intrinsic derivation, independent of
readback. The read-register value has valence zero, so a separate scope
node binds it to its continuation. The fill instruction takes its ticket
from the first operand. The three static slot fields are reserved there. -/
@[expose] def packTerm {Φ D p q b s} : Term Sig Φ D p q b s → Tree
  | .ret _ e => con s 100 [pack e]
  | .letNeed (a := a) (secA := l) g _ sp x k =>
    con s 101 [pack (a,l,g), Tree.node (.kernel (.Cut .need))
      [(0,pack x),(0,packSplit sp),(1,packTerm k)]]
  | .letPhi (a := a) (pMid := m) sp x k =>
    con s 102 [pack (a,m), Tree.node (.kernel (.Cut .pos))
      [(0,packTerm x),(0,packSplit sp),(1,packTerm k)]]
  | .letPair (a₁ := a) (a₂ := c) (secP := l) g f _ _ sp x k =>
    con s 103 [pack (a,c,l,g,f), packSplit sp, Tree.node (.kernel (.Cocase [0,2]))
      [(0,pack x),(2,packTerm k)]]
  | .shiftCommit (a := a) (secA := l) h w g _ sp x k =>
    con s 104 [pack (a,l,h,w,g), packSplit sp,
      Tree.node (.shiftCommit (holderByte h) w (l == .hid)) [(0,pack x),(1,packTerm k)]]
  | .squeezeChallenge (pMid := m) r _ codec k =>
    con s 105 [pack (r,m), Tree.node (.squeezeChal codec.val (m-p)) [(1,packTerm k)]]
  | .readReg i g _ k =>
    con s 106 [pack g, Tree.node (.kernel (.Cocase [0,1]))
      [(0,Tree.node (.readReg i) []),(1,packTerm k)]]
  | .readPc g _ k =>
    con s 107 [pack g, Tree.node (.kernel (.Cocase [1])) [(1,packTerm k)]]
  | .memLoad space w g _ sp x k =>
    con s 108 [pack (w,g), packSplit sp,
      Tree.node (.memLoad space w.byteCount) [(0,pack x),(1,packTerm k)]]
  | .memStore space w u v x y k =>
    con s 109 [pack (space,w), packSplit v, packSplit u, pack x, pack y, packTerm k]
  | .specCapCheck bank rights sp x k =>
    con s 110 [pack (bank,rights), packSplit sp, pack x, packTerm k]
  | .parCommit u v w pc _ k =>
    con s 111 [packSplit v, packSplit u, packPar w pc (packTerm k)]
  | .gammaMux (secCond := l) sp c x y =>
    con s 112 [pack l, packSplit sp,
      Tree.node (.gammaMux (l == .hid)) [(0,pack c),(0,packTerm x),(0,packTerm y)]]
  | .thetaLoop (a := a) (b := c) (phaseStride := d) n sp x step k =>
    con s 113 [pack (a,c), packSplit sp,
      Tree.node (.thetaLoop n d) [(0,pack x),(1,packTerm step),(1,packTerm k)]]
  | .bridgeCut (w := w) (secB := l) r t g f _ _ sp x k =>
    con s 114 [pack (r,t,l,g,f), packSplit sp,
      Tree.node (.bridgeCut (Sig.challengeCodec r) (Sig.challengeCodec t) w)
        [(0,pack x),(2,packTerm k)]]
  | .parkCut i gen tag neg plug ws _ x =>
    letI := denoteWire neg
    con s 115 [pack (plug,ws), Tree.node (.coSubCut i gen tag false) [(0,pack x)]]
  | .fillCut (posA := a) (negB := c) g f _ _ u v x y k =>
    con s 116 [pack (a,c,g,f), packSplit u, packSplit v,
      Tree.node (.coSubCut 0 0 0 true) [(0,pack x),(0,pack y),(2,packTerm k)]]
  | .caseSum (a₁ := a) (a₂ := c) (secP := l) g f _ _ sp x left right =>
    con s 117 [pack (a,c,l,g,f), packSplit sp,
      Tree.node (.kernel (.ElimPos .pos [1,1]))
        [(0,pack x),(1,pack b),(1,packTerm left),(1,packTerm right)] (hidden := l == .hid)]

@[expose] def parsePark (Φ : List (Ty Sig × SecrecyLabel)) (D : List (BindEntry Sig))
    (p q : Nat) (s : SecrecyLabel) (i gen tag : Nat) (m x : UnfoldedNode24) :
    (b : Ty Sig) → Option (Term Sig Φ D p q b s)
  | .coCut a neg =>
    letI := denoteWire neg
    (unpack (α := Option neg.denote × Option (List UInt64)) m).bind fun z =>
      if hp : p ≤ q then
        (unpack (α := Expr Sig Φ D a s) x).map (.parkCut i gen tag neg z.1 z.2 hp)
      else none
  | _ => none

abbrev ParseTerm (Sig : AlgSig) := (Φ : List (Ty Sig × SecrecyLabel)) → (D : List (BindEntry Sig)) →
  (p q : Nat) → (b : Ty Sig) → (s : SecrecyLabel) →
  UnfoldedNode24 → Option (Term Sig Φ D p q b s)

@[expose] def parseBinding (child : ParseTerm Sig) (Φ : List (Ty Sig × SecrecyLabel)) (D : List (BindEntry Sig))
    (p q : Nat) (b : Ty Sig) (s : SecrecyLabel) :
    UnfoldedNode24 → Option (Term Sig Φ D p q b s)
  | .opNode (.kernel (.Con 100 1)) [(0,x)] _ _ => do
    if hp : p ≤ q then return .ret hp (← unpack x) else none
  | .opNode (.kernel (.Con 101 2)) [(0,m),(0,.opNode (.kernel (.Cut .need))
      [(0,x),(0,d),(1,k)] _ _)] _ _ => do
    let (a,l,g) ← unpack (α := Ty Sig × SecrecyLabel × FIPGrade) m
    let ⟨L,R,sp⟩ ← unpackSplit D d
    if hg : (g ≠ .zero ∧ g ≠ .bot) ∧ tyAllowsGrade a g = true then
      return .letNeed g hg sp (← unpack (α := Expr Sig Φ L a l) x)
        (← child Φ (⟨a,g,l⟩ :: R) p q b s k)
    else none
  | .opNode (.kernel (.Con 102 2)) [(0,m),(0,.opNode (.kernel (.Cut .pos))
      [(0,x),(0,d),(1,k)] _ _)] _ _ => do
    let (a,i) ← unpack (α := Ty Sig × Nat) m
    let ⟨L,R,sp⟩ ← unpackSplit D d
    return .letPhi sp (← child Φ L p i a .pub x) (← child ((a,.pub) :: Φ) R i q b s k)
  | .opNode (.kernel (.Con 103 3)) [(0,m),(0,d),(0,.opNode (.kernel (.Cocase [0,2]))
      [(0,x),(2,k)] _ _)] _ _ => do
    let (a,c,l,g,f) ← unpack (α := Ty Sig × Ty Sig × SecrecyLabel ×
      FIPGrade × FIPGrade) m
    let ⟨L,R,sp⟩ ← unpackSplit D d
    if hg : g ≠ .bot then
      if hf : f ≠ .bot then
        return .letPair g f hg hf sp (← unpack (α := Expr Sig Φ L (.prod a c) l) x)
          (← child Φ (⟨a,g,l⟩ :: ⟨c,f,l⟩ :: R) p q b s k)
      else none
    else none
  | _ => none

@[expose] def parseObservation (child : ParseTerm Sig) (Φ : List (Ty Sig × SecrecyLabel)) (D : List (BindEntry Sig))
    (p q : Nat) (b : Ty Sig) (s : SecrecyLabel) :
    UnfoldedNode24 → Option (Term Sig Φ D p q b s)
  | .opNode (.kernel (.Con 104 3)) [(0,m),(0,d),(0,.opNode (.shiftCommit i tag hide)
      [(0,x),(1,k)] _ _)] _ _ => do
    let (a,l,h,w,g) ← unpack (α := Ty Sig × SecrecyLabel × CommitHolder × UInt64 × FIPGrade) m
    if i = holderByte h ∧ tag = w ∧ hide = (l == .hid) then
      let ⟨L,R,sp⟩ ← unpackSplit D d
      if hg : g ≠ .zero ∧ g ≠ .bot then
        return .shiftCommit h w g hg sp (← unpack (α := Expr Sig Φ L a l) x)
          (← child Φ (⟨.downPos a,g,l⟩ :: R) p q b s k)
      else none
    else none
  | .opNode (.kernel (.Con 105 2)) [(0,d),(0,.opNode (.squeezeChal code step)
      [(1,k)] _ _)] _ _ => do
    let (r,m) ← unpack (α := Sig.Regime × Nat) d
    if hp : p < m then
      if hc : code = Sig.challengeCodec r then
        if step = m-p then
          return .squeezeChallenge r hp ⟨code,hc⟩
            (← child ((.alg r,.pub) :: Φ) D m q b s k)
        else none
      else none
    else none
  | .opNode (.kernel (.Con 106 2)) [(0,m),(0,.opNode (.kernel (.Cocase [0,1]))
      [(0,.opNode (.readReg i) [] _ _),(1,k)] _ _)] _ _ => do
    let g ← unpack (α := FIPGrade) m
    if hg : g ≠ .zero ∧ g ≠ .bot then
      return .readReg i g hg (← child Φ (⟨.word 64,g,.pub⟩ :: D) p q b s k)
    else none
  | .opNode (.kernel (.Con 107 2)) [(0,m),(0,.opNode (.kernel (.Cocase [1]))
      [(1,k)] _ _)] _ _ => do
    let g ← unpack (α := FIPGrade) m
    if hg : g ≠ .zero ∧ g ≠ .bot then
      return .readPc g hg (← child Φ (⟨.addr,g,.pub⟩ :: D) p q b s k)
    else none
  | _ => none

@[expose] def parseEffect (child : ParseTerm Sig) (Φ : List (Ty Sig × SecrecyLabel)) (D : List (BindEntry Sig))
    (p q : Nat) (b : Ty Sig) (s : SecrecyLabel) :
    UnfoldedNode24 → Option (Term Sig Φ D p q b s)
  | .opNode (.kernel (.Con 108 3)) [(0,m),(0,d),(0,.opNode (.memLoad space _)
      [(0,x),(1,k)] _ _)] _ _ => do
    let (w,g) ← unpack (α := ByteWidth × FIPGrade) m
    let ⟨L,R,sp⟩ ← unpackSplit D d
    if hg : g ≠ .zero ∧ g ≠ .bot then
      return .memLoad space w g hg sp (← unpack (α := Expr Sig Φ L .addr .pub) x)
        (← child Φ (⟨.word 64,g,.pub⟩ :: R) p q b s k)
    else none
  | .opNode (.kernel (.Con 109 6)) [(0,m),(0,d),(0,e),(0,x),(0,y),(0,k)] _ _ => do
    let (space,w) ← unpack (α := Nat × ByteWidth) m
    let ⟨LR,T,v⟩ ← unpackSplit D d
    let ⟨L,R,u⟩ ← unpackSplit LR e
    return .memStore space w u v (← unpack (α := Expr Sig Φ L .addr .pub) x)
      (← unpack (α := Expr Sig Φ R (.word 64) .pub) y) (← child Φ T p q b s k)
  | .opNode (.kernel (.Con 110 4)) [(0,m),(0,d),(0,x),(0,k)] _ _ => do
    let (bank,rights) ← unpack (α := Nat × UInt8) m
    let ⟨L,R,sp⟩ ← unpackSplit D d
    return .specCapCheck bank rights sp (← unpack (α := Expr Sig Φ L .cap .pub) x)
      (← child Φ R p q b s k)
  | .opNode (.kernel (.Con 111 3)) [(0,d),(0,e),(0,z)] _ _ => do
    let ⟨LR,T,v⟩ ← unpackSplit D d
    let ⟨L,R,u⟩ ← unpackSplit LR e
    let (w,pc,k) ← unpackPar Φ L R z
    return .parCommit u v w pc (← unusedPc? pc) (← child Φ T p q b s k)
  | _ => none

@[expose] def parseControl (child : ParseTerm Sig) (Φ : List (Ty Sig × SecrecyLabel)) (D : List (BindEntry Sig))
    (p q : Nat) (b : Ty Sig) (s : SecrecyLabel) :
    UnfoldedNode24 → Option (Term Sig Φ D p q b s)
  | .opNode (.kernel (.Con 112 3)) [(0,m),(0,d),(0,.opNode (.gammaMux _)
      [(0,c),(0,x),(0,y)] _ _)] _ _ => do
    let l ← unpack (α := SecrecyLabel) m
    let ⟨L,R,sp⟩ ← unpackSplit D d
    return .gammaMux sp (← unpack (α := Expr Sig Φ L .bool l) c)
      (← child Φ R p q b s x) (← child Φ R p q b s y)
  | .opNode (.kernel (.Con 113 3)) [(0,m),(0,d),(0,.opNode (.thetaLoop n stride)
      [(0,x),(1,step),(1,k)] _ _)] _ _ => do
    let (a,c) ← unpack (α := Ty Sig × Ty Sig) m
    let ⟨L,R,sp⟩ ← unpackSplit D d
    return .thetaLoop (phaseStride := stride) n sp (← unpack (α := Expr Sig Φ L a s) x)
      (← child Φ [⟨a,.lin,s⟩] p (p + stride) (.sum a c) s step)
      (← child Φ (⟨c,.lin,s⟩ :: R) (p + n * stride) q b s k)
  | .opNode (.kernel (.Con 114 3)) [(0,m),(0,d),(0,.opNode (.bridgeCut _ _ width)
      [(0,x),(2,k)] _ _)] _ _ => do
    let (r,t,l,g,f) ← unpack (α := Sig.Regime × Sig.Regime × SecrecyLabel ×
      FIPGrade × FIPGrade) m
    let ⟨L,R,sp⟩ ← unpackSplit D d
    if hg : g ≠ .zero ∧ g ≠ .bot then
      if hf : f ≠ .zero ∧ f ≠ .bot then
        return .bridgeCut r t g f hg hf sp (← unpack (α := Expr Sig Φ L (.word width) l) x)
          (← child Φ (⟨.alg r,g,l⟩ :: ⟨.alg t,f,l⟩ :: R) p q b s k)
      else none
    else none
  | .opNode (.kernel (.Con 115 2)) [(0,m),(0,.opNode (.coSubCut i gen tag false)
      [(0,x)] _ _)] _ _ => parsePark Φ D p q s i gen tag m x b
  | _ => none

@[expose] def parseProtocol (child : ParseTerm Sig) (Φ : List (Ty Sig × SecrecyLabel)) (D : List (BindEntry Sig))
    (p q : Nat) (b : Ty Sig) (s : SecrecyLabel) :
    UnfoldedNode24 → Option (Term Sig Φ D p q b s)
  | .opNode (.kernel (.Con 116 4)) [(0,m),(0,d),(0,e),(0,.opNode (.coSubCut 0 0 0 true)
      [(0,x),(0,y),(2,k)] _ _)] _ _ => do
    let (a,c,g,f) ← unpack (α := Ty Sig × Ty Sig × FIPGrade × FIPGrade) m
    let ⟨L,RT,u⟩ ← unpackSplit D d
    let ⟨R,T,v⟩ ← unpackSplit RT e
    if hg : g ≠ .zero ∧ g ≠ .bot then
      if hf : f ≠ .zero ∧ f ≠ .bot then
        return .fillCut g f hg hf u v (← unpack (α := Expr Sig Φ L (.coCut a c) s) x)
          (← unpack (α := Expr Sig Φ R c s) y)
          (← child Φ (⟨a,g,s⟩ :: ⟨c,f,s⟩ :: T) p q b s k)
      else none
    else none
  | .opNode (.kernel (.Con 117 3)) [(0,m),(0,d),(0,.opNode (.kernel (.ElimPos .pos [1,1]))
      [(0,x),(1,motive),(1,left),(1,right)] 1 hide)] _ _ => do
    let (a,c,l,g,f) ← unpack (α := Ty Sig × Ty Sig × SecrecyLabel ×
      FIPGrade × FIPGrade) m
    let out ← unpack (α := Ty Sig) motive
    let ⟨L,R,sp⟩ ← unpackSplit D d
    if out = b ∧ hide = (l == .hid) then
      if hg : g ≠ .zero ∧ g ≠ .bot then
        if hf : f ≠ .zero ∧ f ≠ .bot then
          return .caseSum g f hg hf sp (← unpack (α := Expr Sig Φ L (.sum a c) l) x)
            (← child Φ (⟨a,g,l⟩ :: R) p q b s left)
            (← child Φ (⟨c,f,l⟩ :: R) p q b s right)
        else none
      else none
    else none
  | _ => none

-- Generate the expensive match equations in their defining module.
-- The local attribute leaves downstream simplifier sets unchanged.
attribute [local simp] packTerm parseEffect

end Aurora.Core.ArenaDecoder
end
