module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Meta.PolarizedWords
public import Aurora.Core.ArenaDecoder.Context

/-!
# Compiling first-order programs to System D

`compileTermD` is a function of the term. It sees no environment and no
machine state, and calls no evaluator. An expression becomes a command that
eliminates its free variables and returns to covariable zero, so all word
arithmetic, comparisons and branches happen in the reducer. Values enter when
a command is loaded: `inputsD` encodes the environments, the program counter
and the readable registers, and `loadD` substitutes them.

The fragment is the decidable predicate `SupportedT`. Types are units, bits,
words, addresses, products and sums. Expressions are literals, variables,
word addition, subtraction, XOR, AND and unsigned comparison, address casts
and offsets, pairs and injections. Terms are returns, the three lets, both
branches, and reads of the program counter and of a declared register range.

System D has no store and its only terminal is `done : Nat → CmdD`. Whatever
writes machine state or depends on the transcript therefore has no
translation here: `shiftCommit`, `squeezeChallenge`, `parCommit`, memory
access, capability checks and parked cuts. Word multiplication, algebraic
regimes, capabilities, virtual wires and `thetaLoop` are not compiled either.
A let is evaluated once, by value, also when its binder is never read.
-/

public section
namespace Aurora.Meta.PolarizedMetatheory
open Aurora.Core Aurora.Core.Syntax
open Aurora.Core.ArenaDecoder (phiIdx deltaIdx)

set_option backward.match.sparseCases false

variable {S : AlgSig}

/-! ## Types and values -/

/-- Sorts whose values are finite trees of units. -/
@[expose] def Codable : Ty S → Bool
  | .unit | .bool | .word _ | .addr => true
  | .prod a b | .sum a b => Codable a && Codable b
  | _ => false

@[expose] def codeTy : Ty S → SysDTy
  | .bool => bitTy
  | .word w => wordTy w
  | .addr => wordTy 64
  | .prod a b => .tensor (codeTy a) (codeTy b)
  | .sum a b => .plus (codeTy a) (codeTy b)
  | _ => .unitPos

@[expose] def encD : (a : Ty S) → a.denote → ProdD
  | .bool, b => bitV b
  | .word _, v => wordV v
  | .addr, v => wordV (w := 64) v
  | .prod a b, (x, y) => .pairVal (encD a x) (encD b y)
  | .sum a _, .inl x => .inlVal (encD a x)
  | .sum _ b, .inr y => .inrVal (encD b y)
  | .unit, _ | .cap, _ | .alg _, _ | .downPos _, _ | .upNeg _, _ | .sharedNeed _, _
  | .coCut _ _, _ => .unitVal

theorem codeTy_kinded : (a : Ty S) → SysDTyKinded (codeTy a) .pos
  | .bool => bitTy_kinded
  | .word w => wordTy_kinded w
  | .addr => wordTy_kinded 64
  | .prod a b => .tensor (codeTy_kinded a) (codeTy_kinded b)
  | .sum a b => .plus (codeTy_kinded a) (codeTy_kinded b)
  | .unit | .cap | .alg _ | .downPos _ | .upNeg _ | .sharedNeed _ | .coCut _ _ => .unitPos

theorem encD_val : (a : Ty S) → (v : a.denote) → isSubstVal (encD a v) = true
  | .bool, b => bitV_val b
  | .word w, _ => bitsV_val w _
  | .addr, _ => bitsV_val 64 _
  | .prod _ _, (_, _) => rfl
  | .sum _ _, .inl _ | .sum _ _, .inr _ => rfl
  | .unit, _ | .cap, _ | .alg _, _ | .downPos _, _ | .upNeg _, _ | .sharedNeed _, _
  | .coCut _ _, _ => rfl

theorem encD_typed : (a : Ty S) → (v : a.denote) → {Γ Δ : List SysDTy} →
    SysDProdTyped Γ Δ true (encD a v) (codeTy a)
  | .bool, b, _, _ => bitV_typed b
  | .word w, _, _, _ => bitsV_typed w _
  | .addr, _, _, _ => bitsV_typed 64 _
  | .prod a b, (x, y), _, _ => .pairR (encD_typed a x) (encD_typed b y)
  | .sum a _, .inl x, _, _ => .inlR (encD_typed a x)
  | .sum _ b, .inr y, _, _ => .inrR (encD_typed b y)
  | .unit, _, _, _ | .cap, _, _, _ | .alg _, _, _, _ | .downPos _, _, _, _ | .upNeg _, _, _, _
  | .sharedNeed _, _, _, _ | .coCut _ _, _, _, _ => .unitR

/-- No information is lost on codable sorts. -/
theorem encD_inj : (a : Ty S) → Codable a = true → {v w : a.denote} → encD a v = encD a w → v = w
  | .unit, _, _, _, _ => rfl
  | .bool, _, _, _, h => bitV_inj h
  | .word _, _, _, _, h => wordV_inj h
  | .addr, _, _, _, h => wordV_inj (w := 64) h
  | .prod a b, c, (_, _), (_, _), h => by
    have c := Bool.and_eq_true_iff.mp c
    injection h with h1 h2
    rw [encD_inj a c.1 h1, encD_inj b c.2 h2]
  | .sum a b, c, .inl _, .inl _, h => by
    have c := Bool.and_eq_true_iff.mp c
    injection h with h1
    rw [encD_inj a c.1 h1]
  | .sum a b, c, .inr _, .inr _, h => by
    have c := Bool.and_eq_true_iff.mp c
    injection h with h1
    rw [encD_inj b c.2 h1]
  | .sum _ _, _, .inl _, .inr _, h | .sum _ _, _, .inr _, .inl _, h => by cases h

/-! ## Expressions -/

/-- Where the source variables live among the System D variables. -/
structure Slots where
  phi : Nat → Nat
  delta : Nat → Nat
  reg : Nat → Nat
  pc : Nat

/-- Move every slot past `k` new binders. -/
@[expose] def Slots.wk (ρ : Slots) (k : Nat) : Slots :=
  ⟨fun i => ρ.phi i + k, fun i => ρ.delta i + k, fun i => ρ.reg i + k, ρ.pc + k⟩

/-- Put a source binder in front. -/
@[expose] def consIx (n : Nat) (f : Nat → Nat) : Nat → Nat
  | 0 => n
  | i+1 => f i

@[expose] def Slots.bindDelta (ρ : Slots) (n : Nat) : Slots := { ρ with delta := consIx n ρ.delta }
@[expose] def Slots.bindPhi (ρ : Slots) (n : Nat) : Slots := { ρ with phi := consIx n ρ.phi }

@[expose] def SupportedE {Φ : List (Ty S × SecrecyLabel)} {Δ : List (BindEntry S)} {a : Ty S}
    {s : SecrecyLabel} : Expr S Φ Δ a s → Bool
  | .litUnit _ | .litBool _ _ | .litWord _ _ | .litAddr _ _ => true
  | .phiVar (ty := a) _ _ | .deltaVar (ty := a) _ => Codable a
  | .weakenSec _ e | .wordToAddr e | .addrOffset _ e => SupportedE e
  | .bvBin op _ x y => decide (op ≠ .mul) && (SupportedE x && SupportedE y)
  | .bvUlt _ x y | .pair _ x y => SupportedE x && SupportedE y
  | .inl (b := b) e => SupportedE e && Codable b
  | .inr (a := a) e => SupportedE e && Codable a
  | _ => false

/-- Compile an expression. Constructors outside `SupportedE` get a dummy. -/
@[expose] def compileE {Φ : List (Ty S × SecrecyLabel)} {Δ : List (BindEntry S)} {a : Ty S}
    {s : SecrecyLabel} (ρ : Slots) : Expr S Φ Δ a s → CmdD
  | .litUnit _ => giveD .unitVal .unitPos
  | .litBool b _ => giveD (bitV b) bitTy
  | .litWord (w := w) v _ => giveD (wordV v) (wordTy w)
  | .litAddr v _ => giveD (wordV v) (wordTy 64)
  | .phiVar (ty := a) v _ => giveD (.var (ρ.phi (phiIdx v))) (codeTy a)
  | .deltaVar (ty := a) v => giveD (.var (ρ.delta (deltaIdx v))) (codeTy a)
  | .weakenSec _ e | .wordToAddr e => compileE ρ e
  | .addrOffset off e =>
    seqD (compileE ρ e) (wordTy 64) <| seqD (giveD (wordV off) (wordTy 64)) (wordTy 64) <|
      wordOpD .add 64
  | .bvBin (w := w) op _ x y =>
    seqD (compileE ρ x) (wordTy w) <| seqD (compileE (ρ.wk 1) y) (wordTy w) <| wordOpD op w
  | .bvUlt (w := w) _ x y =>
    seqD (compileE ρ x) (wordTy w) <| seqD (compileE (ρ.wk 1) y) (wordTy w) <| ultD w
  | .pair (a := a) (b := b) _ x y =>
    seqD (compileE ρ x) (codeTy a) <| seqD (compileE (ρ.wk 1) y) (codeTy b) <|
      giveD (.pairVal (.var 1) (.var 0)) (.tensor (codeTy a) (codeTy b))
  | .inl (a := a) (b := b) e =>
    seqD (compileE ρ e) (codeTy a) <| giveD (.inlVal (.var 0)) (.plus (codeTy a) (codeTy b))
  | .inr (a := a) (b := b) e =>
    seqD (compileE ρ e) (codeTy b) <| giveD (.inrVal (.var 0)) (.plus (codeTy a) (codeTy b))
  | _ => .done 0

/-! ### Environments as valuations -/

/-- `t i` holds the value of persistent variable `i`. -/
@[expose] def PhiHolds (t : Nat → ProdD) : {Φ : List (Ty S × SecrecyLabel)} → PhiEnv Φ → Prop
  | _, .nil => True
  | _, @PhiEnv.cons _ ty _ _ v rest => t 0 = encD ty v ∧ PhiHolds (fun i => t (i+1)) rest

theorem entry_live {e : BindEntry S} (h : (e.grade == .zero) = false) : EntryDenote e = e.ty.denote := by
  unfold EntryDenote; rw [h]; rfl

/-- `t i` holds the value of every resource slot that has one. An erased slot
carries no value and constrains nothing. -/
@[expose] def DeltaHolds (t : Nat → ProdD) : {Δ : List (BindEntry S)} → DeltaEnv Δ → Prop
  | _, .nil => True
  | _, @DeltaEnv.cons _ e _ v rest =>
    (∀ h : (e.grade == .zero) = false, t 0 = encD e.ty (cast (entry_live h) v)) ∧
      DeltaHolds (fun i => t (i+1)) rest

theorem phiHolds_get {Φ : List (Ty S × SecrecyLabel)} {a : Ty S} {s : SecrecyLabel}
    (v : PhiVar Φ a s) : ∀ (t : Nat → ProdD) (φ : PhiEnv Φ), PhiHolds t φ →
      t (phiIdx v) = encD a (lookupPhi φ v) := by
  induction v with
  | here _ => intro t φ h; cases φ; exact h.1
  | there v ih => intro t φ h; cases φ; exact ih _ _ h.2

theorem deltaHolds_get {Δ : List (BindEntry S)} {a : Ty S} {s : SecrecyLabel}
    (v : DeltaVar Δ a s) : ∀ (t : Nat → ProdD) (δ : DeltaEnv Δ), DeltaHolds t δ →
      t (deltaIdx v) = encD a (lookupDelta δ v) := by
  induction v with
  | here hLin _ _ => intro t δ h; cases δ; exact h.1 (grade_ne_zero_of_sub_lin hLin)
  | there _ v ih => intro t δ h; cases δ; exact ih _ _ h.2

theorem split_entry {ty : Ty S} {g₁ g₂ g : FIPGrade} {sec : SecrecyLabel}
    (hNb : g₁.add g₂ ≠ .bot) (hSub : FIPGrade.SubFIP (g₁.add g₂) g)
    (v : EntryDenote (Sig := S) ⟨ty, g, sec⟩) :
    (∀ h : (g₁ == .zero) = false, ∃ k : (g == .zero) = false,
      cast (entry_live (e := ⟨ty, g₁, sec⟩) h) (splitEntryVal hNb hSub v).1 =
        cast (entry_live (e := ⟨ty, g, sec⟩) k) v) ∧
    (∀ h : (g₂ == .zero) = false, ∃ k : (g == .zero) = false,
      cast (entry_live (e := ⟨ty, g₂, sec⟩) h) (splitEntryVal hNb hSub v).2 =
        cast (entry_live (e := ⟨ty, g, sec⟩) k) v) := by
  cases g₁ <;> cases g₂ <;> cases g <;>
    first
    | exact absurd hSub (by decide)
    | exact absurd rfl hNb
    | (constructor <;> intro h <;> first | exact ⟨rfl, rfl⟩ | cases h)

theorem deltaHolds_split {Δ₁ Δ₂ Δ : List (BindEntry S)} (sp : SplitCtx Δ₁ Δ₂ Δ) :
    ∀ (t : Nat → ProdD) (δ : DeltaEnv Δ), DeltaHolds t δ →
      DeltaHolds t (splitDeltaEnv sp δ).1 ∧ DeltaHolds t (splitDeltaEnv sp δ).2 := by
  induction sp with
  | nil => intro t δ _; cases δ; exact ⟨trivial, trivial⟩
  | cons hNb hSub rest ih =>
    intro t δ h
    cases δ with
    | cons v env =>
      have tl := ih _ env h.2
      have sv := split_entry hNb hSub v
      refine ⟨⟨fun hz => ?_, tl.1⟩, ⟨fun hz => ?_, tl.2⟩⟩
      · obtain ⟨k, e⟩ := sv.1 hz
        exact (h.1 k).trans (congrArg (encD _) e.symm)
      · obtain ⟨k, e⟩ := sv.2 hz
        exact (h.1 k).trans (congrArg (encD _) e.symm)

theorem entry_mk {ty : Ty S} {g : FIPGrade} {sec : SecrecyLabel} (v : ty.denote)
    (h : (g == .zero) = false) :
    cast (entry_live (e := ⟨ty, g, sec⟩) h) (mkEntryVal (sec := sec) g v) = v := by
  cases g <;> first | rfl | cases h

variable {Φ : List (Ty S × SecrecyLabel)} {Δ : List (BindEntry S)} {a : Ty S} {s : SecrecyLabel}

/-- **Expressions compute.** The compiled command depends on the expression
alone, and returns the encoding of its value under every environment. -/
theorem compileE_returns (e : Expr S Φ Δ a s) : ∀ (ρ : Slots) (t : Nat → ProdD) (φ : PhiEnv Φ)
    (δ : DeltaEnv Δ), SupportedE e = true → PhiHolds (fun i => t (ρ.phi i)) φ →
      DeltaHolds (fun i => t (ρ.delta i)) δ →
      Returns (compileE ρ e) t (codeTy a) (encD a (evalExpr φ δ e)) := by
  induction e with
  | litUnit => intro ρ t φ δ _ _ _; exact returns_give fun _ => rfl
  | litBool b => intro ρ t φ δ _ _ _; exact returns_give fun _ => bitV_subst _ _
  | litWord v => intro ρ t φ δ _ _ _; exact returns_give fun _ => bitsV_subst _ _ _
  | litAddr v => intro ρ t φ δ _ _ _; exact returns_give fun _ => bitsV_subst _ _ _
  | phiVar v => intro ρ t φ δ _ hp _; exact returns_give fun _ => phiHolds_get v _ φ hp
  | deltaVar v => intro ρ t φ δ _ _ hd; exact returns_give fun _ => deltaHolds_get v _ δ hd
  | weakenSec _ _ ih => intro ρ t φ δ h hp hd; exact ih ρ t φ δ h hp hd
  | wordToAddr _ ih => intro ρ t φ δ h hp hd; exact ih ρ t φ δ h hp hd
  | addrOffset off _ ih =>
    intro ρ t φ δ h hp hd
    exact returns_seq (encD_val .addr _) (ih ρ t φ δ h hp hd) <|
      returns_seq (bitsV_val _ _) (returns_give fun _ => bitsV_subst _ _ _) <|
      wordOp_returns .add (by decide) _ off t
  | @bvBin _ _ _ w _ op sp x y ix iy =>
    intro ρ t φ δ h hp hd
    have h := Bool.and_eq_true_iff.mp h
    have hxy := Bool.and_eq_true_iff.mp h.2
    have hs := deltaHolds_split sp _ δ hd
    exact returns_seq (encD_val (.word w) _) (ix ρ t φ _ hxy.1 hp hs.1) <|
      returns_seq (encD_val (.word w) _) (iy (ρ.wk 1) _ φ _ hxy.2 hp hs.2) <|
      wordOp_returns op (of_decide_eq_true h.1) _ _ t
  | @bvUlt _ _ _ w _ sp x y ix iy =>
    intro ρ t φ δ h hp hd
    have hxy := Bool.and_eq_true_iff.mp h
    have hs := deltaHolds_split sp _ δ hd
    exact returns_seq (encD_val (.word w) _) (ix ρ t φ _ hxy.1 hp hs.1) <|
      returns_seq (encD_val (.word w) _) (iy (ρ.wk 1) _ φ _ hxy.2 hp hs.2) <|
      ult_returns _ _ t
  | pair sp x y ix iy =>
    intro ρ t φ δ h hp hd
    have hxy := Bool.and_eq_true_iff.mp h
    have hs := deltaHolds_split sp _ δ hd
    exact returns_seq (encD_val _ _) (ix ρ t φ _ hxy.1 hp hs.1) <|
      returns_seq (encD_val _ _) (iy (ρ.wk 1) _ φ _ hxy.2 hp hs.2) <|
      returns_give fun _ => rfl
  | inl _ ih | inr _ ih =>
    intro ρ t φ δ h hp hd
    exact returns_seq (encD_val _ _) (ih ρ t φ δ (Bool.and_eq_true_iff.mp h).1 hp hd) <|
      returns_give fun _ => rfl
  | _ => intro ρ t φ δ h; cases h

/-! ## Terms -/

/-- The compiled fragment. `n` bounds the registers the program may read. -/
@[expose] def SupportedT {Φ Δ p q a s} (n : Nat) (t : Term S Φ Δ p q a s) : Bool :=
  match t with
  | .ret _ e => SupportedE e
  | .letNeed _ _ _ e k => SupportedE e && SupportedT n k
  | .letPhi _ x k => SupportedT n x && SupportedT n k
  | .letPair _ _ _ _ _ e k => SupportedE e && SupportedT n k
  | .gammaMux _ c x y => SupportedE c && (SupportedT n x && SupportedT n y)
  | .caseSum _ _ _ _ _ e x y => SupportedE e && (SupportedT n x && SupportedT n y)
  | .readReg r _ _ k => decide (r < n) && SupportedT n k
  | .readPc _ _ k => SupportedT n k
  | _ => false
termination_by structural t

/-- Compile a term. A register or program-counter read emits no code: the
binder is an alias of the input slot. -/
@[expose] def compileT {Φ Δ p q a s} (ρ : Slots) (t : Term S Φ Δ p q a s) : CmdD :=
  match t with
  | .ret _ e => compileE ρ e
  | .letNeed (a := a) _ _ _ e k => seqD (compileE ρ e) (codeTy a) (compileT ((ρ.wk 1).bindDelta 0) k)
  | .letPhi (a := a) _ x k => seqD (compileT ρ x) (codeTy a) (compileT ((ρ.wk 1).bindPhi 0) k)
  | .letPair (a₁ := a₁) (a₂ := a₂) _ _ _ _ _ e k =>
    seqD (compileE ρ e) (.tensor (codeTy a₁) (codeTy a₂)) <|
      splitD 0 (codeTy a₁) (codeTy a₂) (compileT (((ρ.wk 3).bindDelta 1).bindDelta 0) k)
  | .gammaMux _ c x y =>
    seqD (compileE ρ c) bitTy <|
      caseD 0 .unitPos .unitPos (compileT (ρ.wk 2) x) (compileT (ρ.wk 2) y)
  | .caseSum (a₁ := a₁) (a₂ := a₂) _ _ _ _ _ e x y =>
    seqD (compileE ρ e) (.plus (codeTy a₁) (codeTy a₂)) <|
      caseD 0 (codeTy a₁) (codeTy a₂) (compileT ((ρ.wk 2).bindDelta 0) x)
        (compileT ((ρ.wk 2).bindDelta 0) y)
  | .readReg r _ _ k => compileT (ρ.bindDelta (ρ.reg r)) k
  | .readPc _ _ k => compileT (ρ.bindDelta ρ.pc) k
  | _ => .done 0
termination_by structural t

/-- The valuation supplies both environments, the program counter and the
first `n` registers. -/
structure Holds (n : Nat) (t : Nat → ProdD) (ρ : Slots) (φ : PhiEnv Φ) (δ : DeltaEnv Δ)
    (st : MachineState) : Prop where
  phi : PhiHolds (fun i => t (ρ.phi i)) φ
  delta : DeltaHolds (fun i => t (ρ.delta i)) δ
  reg : ∀ r, r < n → t (ρ.reg r) = wordV (st.regs r)
  pc : t ρ.pc = wordV st.pc

theorem returns_branch {A B C : SysDTy} {i : Nat} {c d : CmdD} {t : Nat → ProdD} (b : Bool)
    {p r : ProdD} (hs : t i = if b then .inlVal p else .inrVal p)
    (h : Returns (if b then c else d) (pushD p t) C r) : Returns (caseD i A B c d) t C r :=
  fun κ => (steps_case b hs).trans (h κ)

/-- **Terms compute.** A supported program never traps, leaves the machine
state alone, and its compiled command returns the encoding of its value. -/
theorem compileT_returns {p q : Nat} (n : Nat) (x : Term S Φ Δ p q a s) :
    ∀ (ρ : Slots) (t : Nat → ProdD) (φ : PhiEnv Φ) (δ : DeltaEnv Δ) (st : MachineState),
      SupportedT n x = true → Holds n t ρ φ δ st →
      ∃ v obs, evalSem φ δ st x = (.ok v st, obs) ∧ Returns (compileT ρ x) t (codeTy a) (encD a v) := by
  induction x with
  | ret _ e =>
    intro ρ t φ δ st h H
    exact ⟨_, _, rfl, compileE_returns e ρ t φ δ h H.phi H.delta⟩
  | letNeed g _ sp e k ih =>
    intro ρ t φ δ st h H
    have h := Bool.and_eq_true_iff.mp h
    have hs := deltaHolds_split sp _ δ H.delta
    have he := compileE_returns e ρ t φ _ h.1 H.phi hs.1
    obtain ⟨v, o, ev, rk⟩ := ih ((ρ.wk 1).bindDelta 0) (pushD (encD _ (evalExpr φ _ e)) t) φ
      (.cons (mkEntryVal g (evalExpr φ (splitDeltaEnv sp δ).1 e)) (splitDeltaEnv sp δ).2) st h.2
      ⟨H.phi, ⟨fun hz => congrArg (encD _) (entry_mk _ hz).symm, hs.2⟩, H.reg, H.pc⟩
    exact ⟨v, o, ev, returns_seq (encD_val _ _) he rk⟩
  | @letPhi _ _ _ _ _ _ _ ty _ _ sp e k ie ih =>
    intro ρ t φ δ st h H
    have h := Bool.and_eq_true_iff.mp h
    have hs := deltaHolds_split sp _ δ H.delta
    obtain ⟨u, o₁, e₁, r₁⟩ := ie ρ t φ _ st h.1 ⟨H.phi, hs.1, H.reg, H.pc⟩
    obtain ⟨v, o₂, e₂, r₂⟩ := ih ((ρ.wk 1).bindPhi 0) (pushD (encD ty u) t)
      (.cons (ty := ty) (sec := .pub) u φ) _ st h.2 ⟨⟨rfl, H.phi⟩, hs.2, H.reg, H.pc⟩
    exact ⟨v, o₁.append o₂, by simp only [evalSem, e₁, e₂], returns_seq (encD_val _ _) r₁ r₂⟩
  | @letPair _ _ _ _ _ _ t₁ t₂ _ l _ g₁ g₂ _ _ sp e k ih =>
    intro ρ t φ δ st h H
    have h := Bool.and_eq_true_iff.mp h
    have hs := deltaHolds_split sp _ δ H.delta
    have he := compileE_returns e ρ t φ _ h.1 H.phi hs.1
    let w := evalExpr φ (splitDeltaEnv sp δ).1 e
    obtain ⟨v, o, ev, rk⟩ := ih (((ρ.wk 3).bindDelta 1).bindDelta 0)
      (pushD (encD t₁ w.1) (pushD (encD t₂ w.2) (pushD (encD (.prod t₁ t₂) w) t))) φ
      (.cons (mkEntryVal (ty := t₁) (sec := l) g₁ w.1)
        (.cons (mkEntryVal (ty := t₂) (sec := l) g₂ w.2) (splitDeltaEnv sp δ).2)) st h.2
      ⟨H.phi, ⟨fun hz => congrArg (encD _) (entry_mk _ hz).symm,
        fun hz => congrArg (encD _) (entry_mk _ hz).symm, hs.2⟩, H.reg, H.pc⟩
    exact ⟨v, o, ev, returns_seq (encD_val _ _) he (returns_split rfl rk)⟩
  | @gammaMux _ _ _ _ _ _ _ l _ sp c x y ix iy =>
    intro ρ t φ δ st h H
    have h := Bool.and_eq_true_iff.mp h
    have hxy := Bool.and_eq_true_iff.mp h.2
    have hs := deltaHolds_split sp _ δ H.delta
    have hc := compileE_returns c ρ t φ _ h.1 H.phi hs.1
    cases b : evalExpr φ (splitDeltaEnv sp δ).1 c with
    | true =>
      rw [b] at hc
      obtain ⟨v, o, ev, rx⟩ := ix (ρ.wk 2) (pushD .unitVal (pushD (bitV true) t)) φ _ st hxy.1
        ⟨H.phi, hs.2, H.reg, H.pc⟩
      exact ⟨v, StepObs.append { StepObs.empty with secretDepBranch := l == SecrecyLabel.hid } o,
        by simp only [evalSem, b, ↓reduceIte, ev],
        returns_seq (bitV_val true) hc (returns_branch true rfl rx)⟩
    | false =>
      rw [b] at hc
      obtain ⟨v, o, ev, ry⟩ := iy (ρ.wk 2) (pushD .unitVal (pushD (bitV false) t)) φ _ st hxy.2
        ⟨H.phi, hs.2, H.reg, H.pc⟩
      exact ⟨v, StepObs.append { StepObs.empty with secretDepBranch := l == SecrecyLabel.hid } o,
        by simp only [evalSem, b, Bool.false_eq_true, ↓reduceIte, ev],
        returns_seq (bitV_val false) hc (returns_branch false rfl ry)⟩
  | @caseSum _ _ _ _ _ _ t₁ t₂ _ l _ g₁ g₂ _ _ sp e x y ix iy =>
    intro ρ t φ δ st h H
    have h := Bool.and_eq_true_iff.mp h
    have hxy := Bool.and_eq_true_iff.mp h.2
    have hs := deltaHolds_split sp _ δ H.delta
    have hc := compileE_returns e ρ t φ _ h.1 H.phi hs.1
    cases b : evalExpr φ (splitDeltaEnv sp δ).1 e with
    | inl u =>
      rw [b] at hc
      obtain ⟨v, o, ev, rx⟩ := ix ((ρ.wk 2).bindDelta 0)
        (pushD (encD t₁ u) (pushD (.inlVal (encD t₁ u)) t)) φ
        (.cons (mkEntryVal (ty := t₁) (sec := l) g₁ u) (splitDeltaEnv sp δ).2) st hxy.1
        ⟨H.phi, ⟨fun hz => congrArg (encD _) (entry_mk _ hz).symm, hs.2⟩, H.reg, H.pc⟩
      exact ⟨v, StepObs.append { StepObs.empty with secretDepBranch := l == SecrecyLabel.hid } o,
        by simp only [evalSem, b, ev], returns_seq rfl hc (returns_branch true rfl rx)⟩
    | inr u =>
      rw [b] at hc
      obtain ⟨v, o, ev, ry⟩ := iy ((ρ.wk 2).bindDelta 0)
        (pushD (encD t₂ u) (pushD (.inrVal (encD t₂ u)) t)) φ
        (.cons (mkEntryVal (ty := t₂) (sec := l) g₂ u) (splitDeltaEnv sp δ).2) st hxy.2
        ⟨H.phi, ⟨fun hz => congrArg (encD _) (entry_mk _ hz).symm, hs.2⟩, H.reg, H.pc⟩
      exact ⟨v, StepObs.append { StepObs.empty with secretDepBranch := l == SecrecyLabel.hid } o,
        by simp only [evalSem, b, ev], returns_seq rfl hc (returns_branch false rfl ry)⟩
  | readReg r g _ k ih =>
    intro ρ t φ δ st h H
    have h := Bool.and_eq_true_iff.mp h
    exact ih (ρ.bindDelta (ρ.reg r)) t φ
      (.cons (mkEntryVal (ty := .word 64) (sec := .pub) g (st.regs r)) δ) st h.2
      ⟨H.phi, ⟨fun hz => (H.reg r (of_decide_eq_true h.1)).trans
        (congrArg (encD (.word 64)) (entry_mk (S := S) (ty := .word 64) _ hz).symm), H.delta⟩, H.reg, H.pc⟩
  | readPc g _ k ih =>
    intro ρ t φ δ st h H
    exact ih (ρ.bindDelta ρ.pc) t φ
      (.cons (mkEntryVal (ty := .addr) (sec := .pub) g st.pc) δ) st h
      ⟨H.phi, ⟨fun hz => H.pc.trans
        (congrArg (encD .addr) (entry_mk (S := S) (ty := .addr) _ hz).symm), H.delta⟩, H.reg, H.pc⟩
  | _ => intro ρ t φ δ st h; cases h

/-! ## Loading inputs -/

/-- Input layout: program counter, registers, resource slots, persistent slots. -/
@[expose] def entrySlots (n resources : Nat) : Slots :=
  ⟨fun i => 1 + n + resources + i, fun i => 1 + n + i, fun r => 1 + r, 0⟩

/-- The compiler. `n` is the number of register inputs. -/
@[expose] def compileTermD {p q : Nat} (n : Nat) (t : Term S Φ Δ p q a s) : CmdD :=
  compileT (entrySlots n Δ.length) t

@[expose] def deltaInputs : {Δ : List (BindEntry S)} → DeltaEnv Δ → List ProdD
  | _, .nil => []
  | _, @DeltaEnv.cons _ e _ v rest =>
    (if h : (e.grade == .zero) = false then encD e.ty (cast (entry_live h) v) else .unitVal) ::
      deltaInputs rest

@[expose] def phiInputs : {Φ : List (Ty S × SecrecyLabel)} → PhiEnv Φ → List ProdD
  | _, .nil => []
  | _, @PhiEnv.cons _ ty _ _ v rest => encD ty v :: phiInputs rest

/-- The run-time inputs, as closed System D values. -/
@[expose] def inputsD (n : Nat) (φ : PhiEnv Φ) (δ : DeltaEnv Δ) (st : MachineState) : List ProdD :=
  (wordV st.pc :: (List.range n).map fun r => wordV (st.regs r)) ++ (deltaInputs δ ++ phiInputs φ)

/-- Plug inputs into the free variables and an observer into the output. -/
@[expose] def loadD (args : List ProdD) (e : ConsD) (c : CmdD) : CmdD :=
  substCmdD ⟨fun i => args[i]?.getD .unitVal, fun _ => e⟩ c

theorem deltaInputs_length : {Δ : List (BindEntry S)} → (δ : DeltaEnv Δ) →
    (deltaInputs δ).length = Δ.length
  | _, .nil => rfl
  | _, .cons _ rest => congrArg Nat.succ (deltaInputs_length rest)

theorem phiInputs_holds : {Φ : List (Ty S × SecrecyLabel)} → (φ : PhiEnv Φ) →
    PhiHolds (fun i => (phiInputs φ)[i]?.getD .unitVal) φ
  | _, .nil => trivial
  | _, .cons _ rest => ⟨rfl, phiInputs_holds rest⟩

theorem deltaInputs_holds : {Δ : List (BindEntry S)} → (δ : DeltaEnv Δ) → (more : List ProdD) →
    DeltaHolds (fun i => (deltaInputs δ ++ more)[i]?.getD .unitVal) δ
  | _, .nil, _ => trivial
  | _, .cons _ rest, more => ⟨fun h => dite_eq_left h, deltaInputs_holds rest more⟩

theorem inputsD_holds (n : Nat) (φ : PhiEnv Φ) (δ : DeltaEnv Δ) (st : MachineState) :
    Holds n (fun i => (inputsD n φ δ st)[i]?.getD .unitVal) (entrySlots n Δ.length) φ δ st := by
  have len : (wordV st.pc :: (List.range n).map fun r => wordV (st.regs r)).length = 1 + n := by
    simp [Nat.add_comm]
  refine ⟨?_, ?_, ?_, rfl⟩
  · refine Eq.mp (congrArg (fun t => PhiHolds t φ) (funext fun i => ?_)) (phiInputs_holds φ)
    show _ = Option.getD (inputsD n φ δ st)[1 + n + Δ.length + i]? .unitVal
    rw [inputsD, List.getElem?_append_right (by rw [len]; omega), len,
      List.getElem?_append_right (by rw [deltaInputs_length]; omega), deltaInputs_length]
    congr 2
    omega
  · refine Eq.mp (congrArg (fun t => DeltaHolds t δ) (funext fun i => ?_))
      (deltaInputs_holds δ (phiInputs φ))
    show _ = Option.getD (inputsD n φ δ st)[1 + n + i]? .unitVal
    symm
    rw [inputsD, List.getElem?_append_right (by rw [len]; omega), len]
    congr 2
    omega
  · intro r hr
    show Option.getD (inputsD n φ δ st)[1 + r]? .unitVal = _
    rw [inputsD, List.getElem?_append_left (by rw [len]; omega), Nat.add_comm 1 r]
    simp [hr]

/-- **Compilation is correct for every input.** `compileTermD n t` is fixed
before the environments and the machine state are chosen. Loading any of them
and running against any observer `e` reaches the cut of `e` with the encoding
of the value that the reference semantics returns. -/
theorem compileTermD_sound {p q : Nat} (n : Nat) (t : Term S Φ Δ p q a s)
    (h : SupportedT n t = true) (φ : PhiEnv Φ) (δ : DeltaEnv Δ) (st : MachineState) :
    ∃ v obs, evalSem φ δ st t = (.ok v st, obs) ∧ ∀ e : ConsD,
      StepsD (loadD (inputsD n φ δ st) e (compileTermD n t)) (.cut (encD a v) (codeTy a) .pos e) := by
  obtain ⟨v, o, ev, ret⟩ := compileT_returns n t _ _ φ δ st h (inputsD_holds n φ δ st)
  exact ⟨v, o, ev, fun e => ret fun _ => e⟩

/-! ## Reading the answer

An observer of a codable sort is a finite decision tree. It eliminates the
returned value down to units and ends in the tag the client chose for it.
Written out, the tree has one leaf per value, so running one is practical only
at small widths. `compileTermD_sound` holds against any other observer. -/

/-- Read `n` bits from variable `i`. `k` also receives the number of binders
that the walk has introduced. -/
@[expose] def walkBits : (n : Nat) → (i : Nat) → (BitVec n → Nat → CmdD) → CmdD
  | 0, _, k => k 0#0 0
  | n+1, i, k => splitD i bitTy (wordTy n) <| bitCaseD 0 fun b =>
      walkBits n 2 fun v j => k (v.concat b) (j+3)

@[expose] def walkD : (a : Ty S) → (i : Nat) → (a.denote → Nat → CmdD) → CmdD
  | .unit, _, k => k () 0
  | .bool, i, k => bitCaseD i fun b => k b 1
  | .word w, i, k => walkBits w i k
  | .addr, i, k => walkBits 64 i k
  | .prod a b, i, k => splitD i (codeTy a) (codeTy b) <| walkD a 0 fun x j =>
      walkD b (1+j) fun y l => k (x, y) (2+j+l)
  | .sum a b, i, k => caseD i (codeTy a) (codeTy b)
      (walkD a 0 fun x j => k (.inl x) (1+j)) (walkD b 0 fun y j => k (.inr y) (1+j))
  | .cap, _, _ | .alg _, _, _ | .downPos _, _, _ | .upNeg _, _, _ | .sharedNeed _, _, _
  | .coCut _ _, _, _ => .done 0

@[expose] def observerD (a : Ty S) (f : a.denote → Nat) : ConsD :=
  .muTilde (walkD a 0 fun v _ => .done (f v))

theorem wordV_succ {n : Nat} (v : BitVec (n+1)) :
    ∃ (u : BitVec n) (b : Bool), v = u.concat b ∧ wordV v = .pairVal (bitV b) (wordV u) := by
  refine ⟨BitVec.ofNat n (v.toNat / 2), v.getLsbD 0, ?_, ?_⟩
  · apply BitVec.eq_of_getLsbD_eq
    intro i hi
    cases i with
    | zero => rw [BitVec.getLsbD_concat_zero]
    | succ i =>
      rw [BitVec.getLsbD_concat_succ, BitVec.getLsbD_ofNat, decide_eq_true (Nat.lt_of_succ_lt_succ hi),
        Bool.true_and, Nat.testBit_div_two]
      rfl
  · refine congrArg (ProdD.pairVal _) (bitsV_congr n fun i hi => ?_)
    rw [BitVec.getLsbD_ofNat, decide_eq_true hi, Bool.true_and, Nat.testBit_div_two]
    rfl

theorem walkBits_steps {κ : Nat → ConsD} {T : CmdD} : (n : Nat) → {i : Nat} →
    {k : BitVec n → Nat → CmdD} → {t : Nat → ProdD} → (v : BitVec n) → t i = wordV v →
    (∀ (j : Nat) (t' : Nat → ProdD), (∀ m, t' (m+j) = t m) →
      StepsD (substCmdD ⟨t', κ⟩ (k v j)) T) →
    StepsD (substCmdD ⟨t, κ⟩ (walkBits n i k)) T
  | 0, _, _, t, v, _, hk => by
    rw [walkBits, BitVec.eq_nil v] at *
    exact hk 0 t fun _ => rfl
  | n+1, i, k, t, v, hi, hk => by
    obtain ⟨u, b, rfl, e⟩ := wordV_succ v
    refine (steps_split (hi.trans e)).trans <| (steps_bitCase (b := b) rfl).trans <|
      walkBits_steps n u rfl fun j t' ht => hk (j+3) t' fun m => ?_
    rw [show m + (j+3) = (m+3) + j by omega, ht]
    rfl

theorem walkD_steps {κ : Nat → ConsD} {T : CmdD} : (a : Ty S) → Codable a = true → {i : Nat} →
    {k : a.denote → Nat → CmdD} → {t : Nat → ProdD} → (v : a.denote) → t i = encD a v →
    (∀ (j : Nat) (t' : Nat → ProdD), (∀ m, t' (m+j) = t m) →
      StepsD (substCmdD ⟨t', κ⟩ (k v j)) T) →
    StepsD (substCmdD ⟨t, κ⟩ (walkD a i k)) T
  | .unit, _, _, _, t, (), _, hk => hk 0 t fun _ => rfl
  | .bool, _, _, _, _, _, hi, hk => (steps_bitCase hi).trans (hk 1 _ fun _ => rfl)
  | .word w, _, _, _, _, v, hi, hk => walkBits_steps w v hi hk
  | .addr, _, _, _, _, v, hi, hk => walkBits_steps 64 v hi hk
  | .prod a b, c, _, _, t, (x, y), hi, hk => by
    have c := Bool.and_eq_true_iff.mp c
    refine (steps_split hi).trans <| walkD_steps a c.1 x rfl fun j t' ht =>
      walkD_steps b c.2 y ?_ fun l t'' ht' => hk (2+j+l) t'' fun m => ?_
    · rw [ht]; rfl
    · rw [show m + (2+j+l) = (m+2+j)+l by omega, ht', ht]; rfl
  | .sum a b, c, _, _, t, .inl x, hi, hk => by
    have c := Bool.and_eq_true_iff.mp c
    refine (steps_case true hi).trans <| walkD_steps a c.1 x rfl fun j t' ht =>
      hk (1+j) t' fun m => ?_
    rw [show m + (1+j) = (m+1)+j by omega, ht]; rfl
  | .sum a b, c, _, _, t, .inr y, hi, hk => by
    have c := Bool.and_eq_true_iff.mp c
    refine (steps_case false hi).trans <| walkD_steps b c.2 y rfl fun j t' ht =>
      hk (1+j) t' fun m => ?_
    rw [show m + (1+j) = (m+1)+j by omega, ht]; rfl

/-- An observer applied to an encoded value ends in the client's tag. -/
theorem observerD_reads (a : Ty S) (h : Codable a = true) (f : a.denote → Nat) (v : a.denote) :
    StepsD (.cut (encD a v) (codeTy a) .pos (observerD a f)) (.done (f v)) := by
  refine .step (step_bind (encD_val a v) _ _) ?_
  have e : ∀ c : CmdD, substVarCmdD 0 (encD a v) c =
      substCmdD ⟨pushD (encD a v) .var, .covar⟩ c := fun c =>
    congrArg (substCmdD · c) (DSub.ext' (fun | 0 => rfl | _+1 => rfl) (fun _ => rfl))
  rw [e]
  exact walkD_steps a h v rfl fun _ _ _ => .refl

theorem supportedE_codable (e : Expr S Φ Δ a s) : SupportedE e = true → Codable a = true := by
  induction e with
  | phiVar | deltaVar => exact id
  | weakenSec _ _ ih => exact ih
  | pair _ _ _ ix iy =>
    intro h
    have h := Bool.and_eq_true_iff.mp h
    exact Bool.and_eq_true_iff.mpr ⟨ix h.1, iy h.2⟩
  | inl _ ih =>
    intro h
    have h := Bool.and_eq_true_iff.mp h
    exact Bool.and_eq_true_iff.mpr ⟨ih h.1, h.2⟩
  | inr _ ih =>
    intro h
    have h := Bool.and_eq_true_iff.mp h
    exact Bool.and_eq_true_iff.mpr ⟨h.2, ih h.1⟩
  | litUnit | litBool | litWord | litAddr | bvBin | bvUlt | wordToAddr | addrOffset =>
    exact fun _ => rfl
  | _ => intro h; cases h

theorem supportedT_codable {p q : Nat} (n : Nat) (t : Term S Φ Δ p q a s) :
    SupportedT n t = true → Codable a = true := by
  induction t with
  | ret _ e => exact supportedE_codable e
  | letNeed _ _ _ _ _ ih | letPair _ _ _ _ _ _ _ ih | readReg _ _ _ _ ih =>
    exact fun h => ih (Bool.and_eq_true_iff.mp h).2
  | letPhi _ _ _ _ ih => exact fun h => ih (Bool.and_eq_true_iff.mp h).2
  | readPc _ _ _ ih => exact ih
  | gammaMux _ _ _ _ ih _ | caseSum _ _ _ _ _ _ _ _ ih _ =>
    exact fun h => ih (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).2).1
  | _ => intro h; cases h

/-- The compiled program, loaded with inputs and a decision-tree observer. -/
@[expose] def runTermD {p q : Nat} (n : Nat) (t : Term S Φ Δ p q a s) (φ : PhiEnv Φ)
    (δ : DeltaEnv Δ) (st : MachineState) (f : a.denote → Nat) : CmdD :=
  loadD (inputsD n φ δ st) (observerD a f) (compileTermD n t)

/-- The run ends in exactly one tag, the client's reading of the source value. -/
theorem runTermD_iff {p q : Nat} (n : Nat) (t : Term S Φ Δ p q a s) (h : SupportedT n t = true)
    (φ : PhiEnv Φ) (δ : DeltaEnv Δ) (st : MachineState) (f : a.denote → Nat) (m : Nat) :
    StepsD (runTermD n t φ δ st f) (.done m) ↔
      ∃ v, (evalSem φ δ st t).1 = .ok v st ∧ m = f v := by
  obtain ⟨v, o, ev, run⟩ := compileTermD_sound n t h φ δ st
  have hs := (run _).trans (observerD_reads a (supportedT_codable n t h) f v)
  constructor
  · intro hm
    exact ⟨v, by rw [ev], CmdD.done.inj (hm.unique hs ⟨_, rfl⟩ ⟨_, rfl⟩)⟩
  · rintro ⟨u, eu, rfl⟩
    rw [ev] at eu
    injection eu with eu
    exact eu ▸ hs

/-! ## Typing of compiled commands -/

/-- Persistent variable `i` has its coded type at `T i`. -/
@[expose] def PhiTyped (T : Nat → Option SysDTy) : List (Ty S × SecrecyLabel) → Prop
  | [] => True
  | e :: rest => T 0 = some (codeTy e.1) ∧ PhiTyped (fun i => T (i+1)) rest

@[expose] def DeltaTyped (T : Nat → Option SysDTy) : List (BindEntry S) → Prop
  | [] => True
  | e :: rest => ((e.grade == .zero) = false → T 0 = some (codeTy e.ty)) ∧
      DeltaTyped (fun i => T (i+1)) rest

theorem phiTyped_get (v : PhiVar Φ a s) : ∀ T, PhiTyped T Φ → T (phiIdx v) = some (codeTy a) := by
  induction v with
  | here _ => exact fun _ h => h.1
  | there _ ih => exact fun _ h => ih _ h.2

theorem deltaTyped_get (v : DeltaVar Δ a s) :
    ∀ T, DeltaTyped T Δ → T (deltaIdx v) = some (codeTy a) := by
  induction v with
  | here h => exact fun _ H => H.1 (grade_ne_zero_of_sub_lin h)
  | there _ _ ih => exact fun _ h => ih _ h.2

theorem deltaTyped_split {Δ₁ Δ₂ Δ : List (BindEntry S)} (sp : SplitCtx Δ₁ Δ₂ Δ) :
    ∀ T, DeltaTyped T Δ → DeltaTyped T Δ₁ ∧ DeltaTyped T Δ₂ := by
  induction sp with
  | nil => exact fun _ _ => ⟨trivial, trivial⟩
  | cons hNb hSub _ ih =>
    intro T h
    have tl := ih _ h.2
    exact ⟨⟨fun hz => h.1 (split_left_nonzero hz hNb hSub), tl.1⟩,
      ⟨fun hz => h.1 (split_right_nonzero hz hNb hSub), tl.2⟩⟩

theorem compileE_gives (e : Expr S Φ Δ a s) : ∀ (ρ : Slots) (Γ : List SysDTy),
    PhiTyped (fun i => Γ[ρ.phi i]?) Φ → DeltaTyped (fun i => Γ[ρ.delta i]?) Δ →
    Gives Γ (compileE ρ e) (codeTy a) := by
  induction e with
  | litUnit => exact fun _ _ _ _ => gives_give .unitPos fun _ => .unitR
  | litBool b => exact fun _ _ _ _ => gives_give bitTy_kinded fun _ => bitV_typed b
  | litWord v => exact fun _ _ _ _ => gives_give (wordTy_kinded _) fun _ => bitsV_typed _ _
  | litAddr v => exact fun _ _ _ _ => gives_give (wordTy_kinded _) fun _ => bitsV_typed _ _
  | phiVar v =>
    exact fun _ _ hp _ => gives_give (codeTy_kinded _) fun _ => .varR (phiTyped_get v _ hp)
  | deltaVar v =>
    exact fun _ _ _ hd => gives_give (codeTy_kinded _) fun _ => .varR (deltaTyped_get v _ hd)
  | weakenSec _ _ ih | wordToAddr _ ih => exact ih
  | addrOffset off _ ih =>
    exact fun ρ Γ hp hd => gives_seq (wordTy_kinded 64) (ih ρ Γ hp hd) <|
      gives_seq (wordTy_kinded 64) (gives_give (wordTy_kinded 64) fun _ => bitsV_typed _ _) <|
      wordOp_gives .add 64 Γ
  | bvBin op sp _ _ ix iy =>
    intro ρ Γ hp hd
    have hs := deltaTyped_split sp _ hd
    exact gives_seq (wordTy_kinded _) (ix ρ Γ hp hs.1) <|
      gives_seq (wordTy_kinded _) (iy (ρ.wk 1) (_ :: Γ) hp hs.2) (wordOp_gives op _ Γ)
  | bvUlt sp _ _ ix iy =>
    intro ρ Γ hp hd
    have hs := deltaTyped_split sp _ hd
    exact gives_seq (wordTy_kinded _) (ix ρ Γ hp hs.1) <|
      gives_seq (wordTy_kinded _) (iy (ρ.wk 1) (_ :: Γ) hp hs.2) (ult_gives _ Γ)
  | pair sp _ _ ix iy =>
    intro ρ Γ hp hd
    have hs := deltaTyped_split sp _ hd
    exact gives_seq (codeTy_kinded _) (ix ρ Γ hp hs.1) <|
      gives_seq (codeTy_kinded _) (iy (ρ.wk 1) (_ :: Γ) hp hs.2) <|
      gives_give (.tensor (codeTy_kinded _) (codeTy_kinded _)) fun _ => .pairR (.varR rfl) (.varR rfl)
  | inl _ ih =>
    exact fun ρ Γ hp hd => gives_seq (codeTy_kinded _) (ih ρ Γ hp hd) <|
      gives_give (.plus (codeTy_kinded _) (codeTy_kinded _)) fun _ => .inlR (.varR rfl)
  | inr _ ih =>
    exact fun ρ Γ hp hd => gives_seq (codeTy_kinded _) (ih ρ Γ hp hd) <|
      gives_give (.plus (codeTy_kinded _) (codeTy_kinded _)) fun _ => .inrR (.varR rfl)
  | _ => exact fun _ _ _ _ _ => .done

/-- The input context gives every live source variable its coded type. -/
structure SlotsTyped (n : Nat) (Γ : List SysDTy) (ρ : Slots) (Φ : List (Ty S × SecrecyLabel))
    (Δ : List (BindEntry S)) : Prop where
  phi : PhiTyped (fun i => Γ[ρ.phi i]?) Φ
  delta : DeltaTyped (fun i => Γ[ρ.delta i]?) Δ
  reg : ∀ r, r < n → Γ[ρ.reg r]? = some (wordTy 64)
  pc : Γ[ρ.pc]? = some (wordTy 64)

theorem compileT_gives {p q : Nat} (n : Nat) (x : Term S Φ Δ p q a s) :
    ∀ (ρ : Slots) (Γ : List SysDTy), SupportedT n x = true → SlotsTyped n Γ ρ Φ Δ →
      Gives Γ (compileT ρ x) (codeTy a) := by
  induction x with
  | ret _ e => exact fun ρ Γ _ H => compileE_gives e ρ Γ H.phi H.delta
  | letNeed _ _ sp e _ ih =>
    intro ρ Γ h H
    have hs := deltaTyped_split sp _ H.delta
    exact gives_seq (codeTy_kinded _) (compileE_gives e ρ Γ H.phi hs.1) <|
      ih ((ρ.wk 1).bindDelta 0) (_ :: Γ) (Bool.and_eq_true_iff.mp h).2
        ⟨H.phi, ⟨fun _ => rfl, hs.2⟩, H.reg, H.pc⟩
  | letPhi sp _ _ ie ih =>
    intro ρ Γ h H
    have h := Bool.and_eq_true_iff.mp h
    have hs := deltaTyped_split sp _ H.delta
    exact gives_seq (codeTy_kinded _) (ie ρ Γ h.1 ⟨H.phi, hs.1, H.reg, H.pc⟩) <|
      ih ((ρ.wk 1).bindPhi 0) (_ :: Γ) h.2 ⟨⟨rfl, H.phi⟩, hs.2, H.reg, H.pc⟩
  | letPair _ _ _ _ sp e _ ih =>
    intro ρ Γ h H
    have hs := deltaTyped_split sp _ H.delta
    exact gives_seq (.tensor (codeTy_kinded _) (codeTy_kinded _)) (compileE_gives e ρ Γ H.phi hs.1) <|
      gives_split (codeTy_kinded _) (codeTy_kinded _) rfl <|
      ih (((ρ.wk 3).bindDelta 1).bindDelta 0) (_ :: _ :: _ :: Γ) (Bool.and_eq_true_iff.mp h).2
        ⟨H.phi, ⟨fun _ => rfl, fun _ => rfl, hs.2⟩, H.reg, H.pc⟩
  | gammaMux sp c _ _ ix iy =>
    intro ρ Γ h H
    have h := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).2
    have hs := deltaTyped_split sp _ H.delta
    have K : SlotsTyped n (.unitPos :: bitTy :: Γ) (ρ.wk 2) _ _ := ⟨H.phi, hs.2, H.reg, H.pc⟩
    exact gives_seq bitTy_kinded (compileE_gives c ρ Γ H.phi hs.1) fun D =>
      .cut bitTy_kinded (.varR rfl) (.plusL (ix _ _ h.1 K D) (iy _ _ h.2 K D))
  | @caseSum _ _ _ _ _ _ t₁ t₂ _ _ _ _ _ _ _ sp e _ _ ix iy =>
    intro ρ Γ h H
    have h := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).2
    have hs := deltaTyped_split sp _ H.delta
    have hk : SysDTyKinded (codeTy (.sum t₁ t₂)) .pos := codeTy_kinded _
    exact gives_seq hk (compileE_gives e ρ Γ H.phi hs.1) fun D =>
      .cut hk (.varR rfl) (.plusL
        (ix ((ρ.wk 2).bindDelta 0) (_ :: _ :: Γ) h.1 ⟨H.phi, ⟨fun _ => rfl, hs.2⟩, H.reg, H.pc⟩ D)
        (iy ((ρ.wk 2).bindDelta 0) (_ :: _ :: Γ) h.2 ⟨H.phi, ⟨fun _ => rfl, hs.2⟩, H.reg, H.pc⟩ D))
  | readReg r _ _ _ ih =>
    intro ρ Γ h H
    have h := Bool.and_eq_true_iff.mp h
    exact ih (ρ.bindDelta (ρ.reg r)) Γ h.2
      ⟨H.phi, ⟨fun _ => H.reg r (of_decide_eq_true h.1), H.delta⟩, H.reg, H.pc⟩
  | readPc _ _ _ ih =>
    exact fun ρ Γ h H => ih (ρ.bindDelta ρ.pc) Γ h ⟨H.phi, ⟨fun _ => H.pc, H.delta⟩, H.reg, H.pc⟩
  | _ => intro ρ Γ h; cases h

/-- Types of the inputs, in the layout of `inputsD`. -/
@[expose] def inputTys (n : Nat) (Φ : List (Ty S × SecrecyLabel)) (Δ : List (BindEntry S)) :
    List SysDTy :=
  List.replicate (1+n) (wordTy 64) ++
    ((Δ.map fun e => if (e.grade == .zero) = false then codeTy e.ty else .unitPos) ++
      Φ.map fun e => codeTy e.1)

private theorem phiTys (Φ : List (Ty S × SecrecyLabel)) :
    PhiTyped (fun i => (Φ.map fun e => codeTy e.1)[i]?) Φ := by
  induction Φ with
  | nil => trivial
  | cons _ _ ih => exact ⟨rfl, ih⟩

private theorem deltaTys (Δ : List (BindEntry S)) (more : List SysDTy) :
    DeltaTyped (fun i => ((Δ.map fun e =>
      if (e.grade == .zero) = false then codeTy e.ty else .unitPos) ++ more)[i]?) Δ := by
  induction Δ with
  | nil => trivial
  | cons _ _ ih => exact ⟨fun h => congrArg some (ite_eq_left h), ih⟩

theorem inputTys_slots (n : Nat) (Φ : List (Ty S × SecrecyLabel)) (Δ : List (BindEntry S)) :
    SlotsTyped n (inputTys n Φ Δ) (entrySlots n Δ.length) Φ Δ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine Eq.mp (congrArg (fun T => PhiTyped T Φ) (funext fun i => ?_)) (phiTys Φ)
    show _ = (inputTys n Φ Δ)[1 + n + Δ.length + i]?
    symm
    rw [inputTys, List.getElem?_append_right (by simp; omega), List.getElem?_append_right (by simp; omega)]
    congr 1
    simp; omega
  · refine Eq.mp (congrArg (fun T => DeltaTyped T Δ) (funext fun i => ?_))
      (deltaTys Δ (Φ.map fun e => codeTy e.1))
    show _ = (inputTys n Φ Δ)[1 + n + i]?
    symm
    rw [inputTys, List.getElem?_append_right (by simp)]
    simp
  · intro r hr
    show (inputTys n Φ Δ)[1 + r]? = _
    rw [inputTys, List.getElem?_append_left (by simp; omega), List.getElem?_replicate_of_lt (by omega)]
  · show (inputTys n Φ Δ)[0]? = _
    rw [inputTys, List.getElem?_append_left (by simp; omega), List.getElem?_replicate_of_lt (by omega)]

/-- The compiled command is typed in the context of its inputs, with the
coded result type as its only output. -/
theorem compileTermD_typed {p q : Nat} (n : Nat) (t : Term S Φ Δ p q a s)
    (h : SupportedT n t = true) :
    SysDCmdTyped (inputTys n Φ Δ) [codeTy a] (compileTermD n t) :=
  compileT_gives n t _ _ h (inputTys_slots n Φ Δ) []

theorem compileTermD_focalized {p q : Nat} (n : Nat) (t : Term S Φ Δ p q a s)
    (h : SupportedT n t = true) : IsFocalizedD (compileTermD n t) :=
  sysD_focalization (compileTermD_typed n t h)

/-! ## One command, many inputs -/

/-- If the flag is set add the words, otherwise subtract. Then mask with the
fourth register when the result is below the first word. -/
@[expose] def maskedD :
    Term stdAlgSig [(.bool, .pub), (.word 64, .pub), (.word 64, .pub)] [] 0 0 (.word 64) .pub :=
  let x : Expr stdAlgSig [(.bool, .pub), (.word 64, .pub), (.word 64, .pub)] [] (.word 64) .pub :=
    .phiVar (sec := .pub) (.there (.here rfl)) .nil
  let y : Expr stdAlgSig [(.bool, .pub), (.word 64, .pub), (.word 64, .pub)] [] (.word 64) .pub :=
    .phiVar (sec := .pub) (.there (.there (.here rfl))) .nil
  .letPhi (a := .word 64) .nil
    (.gammaMux .nil (.phiVar (sec := .pub) (.here rfl) .nil)
      (.ret (Nat.le_refl 0) (.bvBin .add .nil x y))
      (.ret (Nat.le_refl 0) (.bvBin .sub .nil x y)))
    (.gammaMux (secCond := .pub) .nil
      (.bvUlt (w := 64) .nil (.phiVar (sec := .pub) (.here rfl) .nil)
        (.phiVar (sec := .pub) (.there (.there (.here rfl))) .nil))
      (.readReg 3 .lin (by decide) (.ret (Nat.le_refl 0)
        (.bvBin .bitAnd (.cons (g₁ := .zero) (g₂ := .lin) (by decide) (by decide) .nil)
          (.phiVar (sec := .pub) (.here rfl) (.cons (by decide) .nil))
          (.deltaVar (.here (by decide) rfl .nil)))))
      (.ret (Nat.le_refl 0) (.phiVar (sec := .pub) (.here rfl) .nil)))

@[expose] def maskedInputs (b : Bool) (x y : BitVec 64) :
    PhiEnv (Sig := stdAlgSig) [(.bool, .pub), (.word 64, .pub), (.word 64, .pub)] :=
  .cons (ty := .bool) b (.cons (ty := .word 64) x (.cons (ty := .word 64) y .nil))

theorem maskedD_supported : SupportedT 4 maskedD = true := rfl

private theorem maskedD_value (b : Bool) (x y : BitVec 64) (st : MachineState) :
    let r := if b then x + y else x - y
    (evalSem (maskedInputs b x y) .nil st maskedD).1 =
      .ok (if r.ult x then r &&& st.regs 3 else r) st := by
  intro r
  have e : (evalSem (maskedInputs b x y) .nil st maskedD).1 =
      (if r.ult x = true then
        ((.ok (evalBvBin .bitAnd r (st.regs 3)) st, .empty) : StepOutcome (BitVec 64) × StepObs)
      else (.ok r st, .empty)).1 := by cases b <;> rfl
  rw [e, evalBvBin_bitAnd]
  cases r.ult x <;> rfl

/-- The one command `compileTermD 4 maskedD`, loaded with any flag, words and
machine state, reads back the right number. -/
theorem maskedD_runs (b : Bool) (x y : BitVec 64) (st : MachineState) :
    let r := if b then x + y else x - y
    StepsD (loadD (inputsD 4 (maskedInputs b x y) .nil st)
        (observerD (S := stdAlgSig) (.word 64) BitVec.toNat) (compileTermD 4 maskedD))
      (.done (if r.ult x then r &&& st.regs 3 else r).toNat) :=
  (runTermD_iff 4 maskedD maskedD_supported (maskedInputs b x y) .nil st BitVec.toNat _).mpr
    ⟨_, maskedD_value b x y st, rfl⟩

/-- Two loadings of the same command with different answers. -/
theorem maskedD_two_answers (st : MachineState) :
    let run (b : Bool) (x y : BitVec 64) := loadD (inputsD 4 (maskedInputs b x y) .nil st)
      (observerD (S := stdAlgSig) (.word 64) BitVec.toNat) (compileTermD 4 maskedD)
    StepsD (run true 40 2) (.done 42) ∧ StepsD (run false 7 7) (.done (0 &&& st.regs 3).toNat) ∧
      StepsD (run true 5 6) (.done 11) :=
  ⟨maskedD_runs true 40 2 st, maskedD_runs false 7 7 st, maskedD_runs true 5 6 st⟩

end Aurora.Meta.PolarizedMetatheory
end
