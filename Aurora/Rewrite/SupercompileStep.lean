module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/
public import Aurora.Rewrite.Supercompile
public import Aurora.Target.TwoStratumReceiver

/-! # The step language of the loop supercompiler

`Step` is the control tree of one loop iteration over symbolic 64-bit words:
public comparisons, capability checks, metered loads and stores, and a result
that either continues with a new state or leaves the loop. The same type
holds the step read from a `Syntax.Term`, the specialized body of a residual
loop, and the unrolled residual code, which additionally contains residual
loops (`loop`), the end of the fuel (`fuelOut`) and iteration marks (`iter`).

* `Step.run` is the reference semantics over the untyped value domain `UVal`.
* `readExpr`, `readTerm` read typed expressions and terms in arbitrary
  contexts. Administrative binders (`letNeed`, `letPair`, `letPhi` of a
  returned expression) are substituted away during reading.
* `readTerm_sound`: for every environment related to the reading maps, the
  encoded `evalSem` result of the term is the `Step.run` result of its reading.
-/

public section
namespace Aurora.Rewrite.Drive
open Aurora.Prelude Aurora.Core Aurora.Core.Syntax Aurora.Rewrite

set_option backward.match.sparseCases false

/-! ## Symbolic words, conditions and values -/

abbrev W := SymExpr UInt64

/-- Value of a symbolic word. -/
@[expose] def ev (ρ : Nat → UInt64) (e : W) : UInt64 :=
  evalSymExpr Aurora.Target.Receiver.u64RingModel ρ e

@[simp] theorem ev_var (ρ : Nat → UInt64) (x : Nat) : ev ρ (.var x) = ρ x := rfl
@[simp] theorem ev_const (ρ : Nat → UInt64) (c : UInt64) : ev ρ (.const c) = c := rfl
@[simp] theorem ev_add (ρ : Nat → UInt64) (a b : W) : ev ρ (.add a b) = ev ρ a + ev ρ b := rfl
@[simp] theorem ev_mul (ρ : Nat → UInt64) (a b : W) : ev ρ (.mul a b) = ev ρ a * ev ρ b := rfl

/-- A public Boolean test. -/
inductive Cond where
  | lit (b : Bool)
  | ult (l r : W)
  deriving DecidableEq

@[expose] def Cond.eval (ρ : Nat → UInt64) : Cond → Bool
  | .lit b => b
  | .ult l r => (ev ρ l).toBitVec.ult (ev ρ r).toBitVec

/-- Untyped runtime values of the fragment. -/
inductive UVal where
  | unit
  | word (w : UInt64)
  | bool (b : Bool)
  | cap (c : CapVal)
  | pair (a b : UVal)
  | inl (a : UVal)
  | inr (a : UVal)
  | junk
  deriving DecidableEq

/-- Symbolic values. -/
inductive SymVal where
  | unit
  | word (e : W)
  | bool (c : Cond)
  | cap (c : CapVal)
  | pair (a b : SymVal)
  | inl (a : SymVal)
  | inr (a : SymVal)
  deriving DecidableEq

@[expose] def SymVal.eval (ρ : Nat → UInt64) : SymVal → UVal
  | .unit => .unit
  | .word e => .word (ev ρ e)
  | .bool c => .bool (c.eval ρ)
  | .cap c => .cap c
  | .pair a b => .pair (a.eval ρ) (b.eval ρ)
  | .inl a => .inl (a.eval ρ)
  | .inr a => .inr (a.eval ρ)

/-- The words of a value, left to right. -/
@[expose] def UVal.words : UVal → List UInt64
  | .word w => [w]
  | .pair a b => a.words ++ b.words
  | _ => []

/-- Encoding of typed values. Types outside the fragment go to `junk`. -/
@[expose] def enc {Sig : AlgSig} : (ty : Ty Sig) → ty.denote → UVal
  | .unit => fun _ => .unit
  | .bool => fun b => .bool b
  | .word _ => fun v => .word (UInt64.ofNat v.toNat)
  | .addr => fun v => .word (UInt64.ofBitVec v)
  | .cap => fun c => .cap c
  | .prod a b => fun v => .pair (enc a v.1) (enc b v.2)
  | .sum a b => fun v =>
    match v with
    | .inl x => .inl (enc a x)
    | .inr y => .inr (enc b y)
  | _ => fun _ => .junk

private theorem ofNat_toNat64 (v : BitVec 64) : UInt64.ofNat v.toNat = UInt64.ofBitVec v := by
  apply UInt64.toBitVec_inj.1
  simp

theorem enc_word64 {Sig : AlgSig} (v : (Ty.word (Sig := Sig) 64).denote) :
    enc (.word 64) v = .word (UInt64.ofBitVec v) :=
  congrArg UVal.word (ofNat_toNat64 v)

theorem enc_word_eq {Sig : AlgSig} {v : (Ty.word (Sig := Sig) 64).denote} {x : UInt64}
    (h : enc (.word 64) v = .word x) : v = x.toBitVec := by
  have h' := UVal.word.inj ((enc_word64 v).symm.trans h)
  rw [← h']

theorem enc_addr_eq {Sig : AlgSig} {v : (Ty.addr (Sig := Sig)).denote} {x : UInt64}
    (h : enc .addr v = .word x) : v = x.toBitVec := by
  have h' : UInt64.ofBitVec v = x := UVal.word.inj h
  rw [← h']

/-- Types on which `enc` is injective. -/
@[expose] def plainTy {Sig : AlgSig} : Ty Sig → Bool
  | .unit | .bool | .addr | .cap => true
  | .word w => w == 64
  | .prod a b | .sum a b => plainTy a && plainTy b
  | _ => false

theorem enc_inj {Sig : AlgSig} : (ty : Ty Sig) → plainTy ty = true →
    ∀ x y : ty.denote, enc ty x = enc ty y → x = y
  | .unit, _, _, _, _ => rfl
  | .bool, _, x, y, h => UVal.bool.inj h
  | .addr, _, x, y, h => by
    have := UVal.word.inj h
    exact UInt64.ofBitVec.inj this
  | .cap, _, x, y, h => UVal.cap.inj h
  | .word w, hp, x, y, h => by
    have hw : w = 64 := by simpa [plainTy] using hp
    subst hw
    exact UInt64.ofBitVec.inj (UVal.word.inj ((enc_word64 x).symm.trans (h.trans (enc_word64 y))))
  | .prod a b, hp, x, y, h => by
    have hp' := Bool.and_eq_true_iff.mp hp
    have h' := UVal.pair.inj h
    exact Prod.ext (enc_inj a hp'.1 _ _ h'.1) (enc_inj b hp'.2 _ _ h'.2)
  | .sum a b, hp, x, y, h => by
    have hp' := Bool.and_eq_true_iff.mp hp
    cases x with
    | inl x =>
      cases y with
      | inl y => exact congrArg Sum.inl (enc_inj a hp'.1 _ _ (UVal.inl.inj h))
      | inr y => exact absurd h (by simp [enc])
    | inr x =>
      cases y with
      | inl y => exact absurd h (by simp [enc])
      | inr y => exact congrArg Sum.inr (enc_inj b hp'.2 _ _ (UVal.inr.inj h))

/-! ## Observations -/

theorem obs_empty_append (o : Aurora.Prelude.StepObs) : Aurora.Prelude.StepObs.append Aurora.Prelude.StepObs.empty o = o := by
  cases o
  simp [Aurora.Prelude.StepObs.append, Aurora.Prelude.StepObs.empty]

theorem obs_append_empty (o : Aurora.Prelude.StepObs) : Aurora.Prelude.StepObs.append o Aurora.Prelude.StepObs.empty = o := by
  cases o
  simp [Aurora.Prelude.StepObs.append, Aurora.Prelude.StepObs.empty]

theorem obs_append_assoc (a b c : Aurora.Prelude.StepObs) :
    Aurora.Prelude.StepObs.append (Aurora.Prelude.StepObs.append a b) c = Aurora.Prelude.StepObs.append a (Aurora.Prelude.StepObs.append b c) := by
  simp [Aurora.Prelude.StepObs.append, Nat.add_assoc, Bool.or_assoc]

/-! ## Steps -/

inductive Step where
  /-- The result of the step: `inl` of the next state or `inr` of the exit value. -/
  | ret (v : SymVal)
  | ite (c : Cond) (yes no : Step)
  /-- A check of a known capability against a bank and a rights mask. -/
  | capCheck (c : CapVal) (bank : Nat) (rights : UInt8) (k : Step)
  /-- A metered load. The loaded word is bound to variable `x`. -/
  | load (x : Nat) (space : Nat) (width : ByteWidth) (addr : W) (k : Step)
  | store (space : Nat) (width : ByteWidth) (addr val : W) (k : Step)
  /-- The source loop has no fuel left: trap in the current state. -/
  | fuelOut
  /-- Mark of an unrolled iteration boundary. No code. -/
  | iter (k : Step)
  /-- A residual loop over the whole source state, entered at `init`. Its
  header knowledge (`known`, `facts`) is the certificate the checker
  validates and has no effect on the run. -/
  | loop (fuel : Nat) (init : SymVal) (known : List (Option W))
      (facts : List (Cond × Bool)) (body : Step)
  deriving DecidableEq

abbrev Res := Aurora.Core.Syntax.StepOutcome UVal × Aurora.Prelude.StepObs

/-- Update one variable. -/
@[expose] def upd (ρ : Nat → UInt64) (x : Nat) (v : UInt64) : Nat → UInt64 :=
  fun y => if y = x then v else ρ y

/-- Environment inside a loop body: the parameters, then the words of the state. -/
@[expose] def envOf (P : Nat) (ρ : Nat → UInt64) (a : UVal) : Nat → UInt64 :=
  fun x => if x < P then ρ x else (a.words[x - P]?).getD 0

/-- The parameter prefix stays in the enclosing environment. The remaining
variables address one materialized frame, with a total out-of-range read. -/
@[noinline, expose] def wordFrame {α : Type} (P : Nat) (base : Nat → α)
    (words : Array α) (fallback : α) (x : Nat) : α :=
  if x < P then base x else words[x - P]?.getD fallback

@[expose] def UVal.pushWords : UVal → Array UInt64 → Array UInt64
  | .word w, acc => acc.push w
  | .pair a b, acc => b.pushWords (a.pushWords acc)
  | _, acc => acc

private theorem UVal.pushWords_eq (a : UVal) (acc : Array UInt64) :
    (a.pushWords acc).toList = acc.toList ++ a.words := by
  induction a generalizing acc with
  | pair a b ha hb => rw [pushWords, hb, ha, words, List.append_assoc]
  | word w => exact Array.toList_push
  | _ => simp only [pushWords, words, List.append_nil]

/-- Flatten once per loop iteration, including for left-nested products.
Macro inlining keeps the array construction outside the reader lambda
when the compiler eta-expands partially applied definitions. -/
@[macro_inline, expose] def envOfFast (P : Nat) (ρ : Nat → UInt64) (a : UVal) : Nat → UInt64 :=
  wordFrame P ρ (a.pushWords #[]) 0

@[csimp] theorem envOf_csimp : envOf = envOfFast := by
  funext P ρ a x
  have h : a.pushWords #[] = a.words.toArray := by
    apply Array.toList_inj.mp
    rw [UVal.pushWords_eq, Array.toList_empty, List.nil_append, List.toList_toArray]
  simp only [envOf, envOfFast, h, wordFrame, List.getElem?_toArray]

/-- Iterate a step function. One unit of fuel pays for one call. -/
@[expose] def loopRun (stepRun : UVal → MachineState → Res) (wrap : UVal → UVal) :
    Nat → UVal → MachineState → Res
  | 0, _, st => (.trapped .outOfFuel st, Aurora.Prelude.StepObs.empty)
  | k + 1, a, st =>
    match stepRun a st with
    | (.trapped r s, o) => (.trapped r s, o)
    | (.ok (.inl a') s, o) =>
      let r := loopRun stepRun wrap k a' s
      (r.1, Aurora.Prelude.StepObs.append o r.2)
    | (.ok (.inr b) s, o) => (.ok (wrap b) s, Aurora.Prelude.StepObs.append o Aurora.Prelude.StepObs.empty)
    | (.ok _ s, o) => (.trapped .outOfFuel s, o)

@[expose] def loadObs (space : Nat) (width : ByteWidth) (a : BitVec 64) (isWrite : Bool) : Aurora.Prelude.StepObs :=
  { Aurora.Prelude.StepObs.empty with
    memAccesses := [{ space := space, addr := a, byteCount := width.byteCount, isWrite := isWrite }] }

/-- Reference semantics. `P` is the number of parameter variables. -/
@[expose] def Step.run (P : Nat) : Step → (Nat → UInt64) → MachineState → Res
  | .ret v, ρ, st => (.ok (v.eval ρ) st, Aurora.Prelude.StepObs.empty)
  | .ite c y n, ρ, st => if c.eval ρ then y.run P ρ st else n.run P ρ st
  | .capCheck c bank rights k, ρ, st =>
    if c.bankId == bank && decide (u8And c.rightsBits rights = rights) then k.run P ρ st
    else (.trapped .capFault st, Aurora.Prelude.StepObs.empty)
  | .load x space width addr k, ρ, st =>
    if st.meter == 0 then (.trapped .outOfMeter st, Aurora.Prelude.StepObs.empty)
    else
      let a := (ev ρ addr).toBitVec
      let loaded := width.maskWord64 (st.mem space a)
      let r := k.run P (upd ρ x (UInt64.ofBitVec loaded)) { st with meter := st.meter - 1 }
      (r.1, Aurora.Prelude.StepObs.append (loadObs space width a false) r.2)
  | .store space width addr val k, ρ, st =>
    if st.meter == 0 then (.trapped .outOfMeter st, Aurora.Prelude.StepObs.empty)
    else
      let a := (ev ρ addr).toBitVec
      let wVal := width.maskWord64 (ev ρ val).toBitVec
      let mem' : Nat → BitVec 64 → BitVec 64 :=
        fun spc adr => if spc == space && decide (adr.toNat = BitVec.toNat a) then wVal else st.mem spc adr
      let r := k.run P ρ { st with mem := mem', meter := st.meter - 1 }
      (r.1, Aurora.Prelude.StepObs.append (loadObs space width a true) r.2)
  | .fuelOut, _, st => (.trapped .outOfFuel st, Aurora.Prelude.StepObs.empty)
  | .iter k, ρ, st => k.run P ρ st
  | .loop fuel init _ _ body, ρ, st =>
    loopRun (fun a s => body.run P (envOf P ρ a) s) UVal.inr fuel (init.eval ρ) st

/-! ## Reading expressions -/

/-- Symbolic values of the variables of a context, by position. `none` marks
a variable the fragment cannot name. -/
abbrev VMap := List (Option SymVal)

@[expose] def VMap.get (m : VMap) (i : Nat) : Option SymVal := (m[i]?).bind id

@[expose] def phiIdx {Sig : AlgSig} {Φ : List (Ty Sig × SecrecyLabel)} {ty : Ty Sig}
    {sec : SecrecyLabel} : PhiVar Φ ty sec → Nat
  | .here _ => 0
  | .there v => phiIdx v + 1

@[expose] def deltaIdx {Sig : AlgSig} {Δ : List (BindEntry Sig)} {ty : Ty Sig}
    {sec : SecrecyLabel} : DeltaVar Δ ty sec → Nat
  | .here _ _ _ => 0
  | .there _ v => deltaIdx v + 1

/-- Read an expression over 64-bit words, addresses, Booleans, capabilities,
pairs and injections. -/
@[expose] def readExpr {Sig : AlgSig} {Φ : List (Ty Sig × SecrecyLabel)}
    {Δ : List (BindEntry Sig)} {ty : Ty Sig} {sec : SecrecyLabel} (pm dm : VMap) :
    Expr Sig Φ Δ ty sec → Option SymVal
  | .litUnit _ => some .unit
  | .litBool b _ => some (.bool (.lit b))
  | .litWord (w := w) v _ =>
    if w = 64 then some (.word (.const (UInt64.ofNat v.toNat))) else none
  | .litAddr a _ => some (.word (.const (UInt64.ofBitVec a)))
  | .litCap c _ => some (.cap c)
  | .phiVar v _ => pm.get (phiIdx v)
  | .deltaVar v => dm.get (deltaIdx v)
  | .weakenSec _ e => readExpr pm dm e
  | .bvBin (w := w) op _ a b =>
    if w = 64 then
      match op, readExpr pm dm a, readExpr pm dm b with
      | .add, some (.word x), some (.word y) => some (.word (.add x y))
      | .mul, some (.word x), some (.word y) => some (.word (.mul x y))
      | _, _, _ => none
    else none
  | .bvUlt (w := w) _ a b =>
    if w = 64 then
      match readExpr pm dm a, readExpr pm dm b with
      | some (.word x), some (.word y) => some (.bool (.ult x y))
      | _, _ => none
    else none
  | .wordToAddr e =>
    match readExpr pm dm e with
    | some (.word x) => some (.word x)
    | _ => none
  | .addrOffset off base =>
    match readExpr pm dm base with
    | some (.word x) => some (.word (.add x (.const (UInt64.ofBitVec off))))
    | _ => none
  | .pair _ a b =>
    match readExpr pm dm a, readExpr pm dm b with
    | some x, some y => some (.pair x y)
    | _, _ => none
  | .inl e => (readExpr pm dm e).map .inl
  | .inr e => (readExpr pm dm e).map .inr
  | _ => none

/-! ## Environments related to reading maps -/

/-- The value of a context entry, unless it is erased. -/
@[expose] def entryVal? {Sig : AlgSig} : (e : BindEntry Sig) → EntryDenote e → Option e.ty.denote
  | ⟨ty, g, sec⟩, v =>
    if h : (g == .zero) = true then none
    else
      have hf : (g == .zero) = false := Bool.eq_false_iff.mpr h
      some (cast (by unfold EntryDenote; rw [hf]; rfl) v)

@[expose] def PhiRel {Sig : AlgSig} (ρ : Nat → UInt64) :
    {Φ : List (Ty Sig × SecrecyLabel)} → VMap → PhiEnv Φ → Prop
  | _, s? :: m, @PhiEnv.cons _ ty _ _ v rest =>
    (∀ s, s? = some s → enc ty v = s.eval ρ) ∧ PhiRel ρ m rest
  | _, _, _ => True

@[expose] def DeltaRel {Sig : AlgSig} (ρ : Nat → UInt64) :
    {Δ : List (BindEntry Sig)} → VMap → DeltaEnv Δ → Prop
  | _, s? :: m, @DeltaEnv.cons _ e _ v rest =>
    (∀ s x, s? = some s → entryVal? e v = some x → enc e.ty x = s.eval ρ) ∧ DeltaRel ρ m rest
  | _, _, _ => True

private theorem phiDeltaRel_singleton_witness :
    PhiRel (Sig := stdAlgSig) (fun _ => 7) [some (.word (.const 7))]
      (@PhiEnv.cons stdAlgSig (.word 64) .pub [] 7#64 .nil) ∧
    DeltaRel (Sig := stdAlgSig) (fun _ => 7) [some (.word (.const 7))]
      (@DeltaEnv.cons stdAlgSig ⟨.word 64, .lin, .pub⟩ [] 7#64 .nil) := by
  refine ⟨⟨?_, trivial⟩, ⟨?_, trivial⟩⟩
  · intro s hs
    cases Option.some.inj hs
    rfl
  · intro s x hs hx
    cases Option.some.inj hs
    cases Option.some.inj hx
    rfl

theorem phiRel_get {Sig : AlgSig} {ρ : Nat → UInt64} {Φ : List (Ty Sig × SecrecyLabel)}
    {ty : Ty Sig} {sec : SecrecyLabel} (v : PhiVar Φ ty sec) :
    ∀ (pm : VMap) (φ : PhiEnv Φ) (s : SymVal), PhiRel ρ pm φ → pm.get (phiIdx v) = some s →
      enc ty (lookupPhi φ v) = s.eval ρ := by
  induction v with
  | here _ =>
    intro pm φ s rel get
    cases φ with
    | cons val rest =>
      cases pm with
      | nil => simp [VMap.get, phiIdx] at get
      | cons s? m =>
        have hs : s? = some s := by simpa [VMap.get, phiIdx] using get
        exact rel.1 s hs
  | there v ih =>
    intro pm φ s rel get
    cases φ with
    | cons val rest =>
      cases pm with
      | nil => simp [VMap.get, phiIdx] at get
      | cons s? m =>
        exact ih m rest s rel.2 (by simpa [VMap.get, phiIdx] using get)

theorem entryVal?_here {Sig : AlgSig} {ty : Ty Sig} {g : FIPGrade} {sEntry sUse : SecrecyLabel}
    {Δ : List (BindEntry Sig)} (val : EntryDenote (Sig := Sig) ⟨ty, g, sEntry⟩)
    (rest : DeltaEnv Δ) (hLin : FIPGrade.SubFIP .lin g) (hSec : sEntry.le sUse = true)
    (u : UnusedCtx Δ) :
    entryVal? ⟨ty, g, sEntry⟩ val =
      some (lookupDelta (.cons val rest) (DeltaVar.here (sUse := sUse) hLin hSec u)) := by
  cases g <;> first | rfl | (exact absurd hLin (by decide))

theorem deltaRel_get {Sig : AlgSig} {ρ : Nat → UInt64} {Δ : List (BindEntry Sig)}
    {ty : Ty Sig} {sec : SecrecyLabel} (v : DeltaVar Δ ty sec) :
    ∀ (dm : VMap) (δ : DeltaEnv Δ) (s : SymVal), DeltaRel ρ dm δ → dm.get (deltaIdx v) = some s →
      enc ty (lookupDelta δ v) = s.eval ρ := by
  induction v with
  | here hLin hSec u =>
    intro dm δ s rel get
    cases δ with
    | cons val rest =>
      cases dm with
      | nil => simp [VMap.get, deltaIdx] at get
      | cons s? m =>
        have hs : s? = some s := by simpa [VMap.get, deltaIdx] using get
        exact rel.1 s _ hs (entryVal?_here val rest hLin hSec u)
  | there _ v ih =>
    intro dm δ s rel get
    cases δ with
    | cons val rest =>
      cases dm with
      | nil => simp [VMap.get, deltaIdx] at get
      | cons s? m =>
        exact ih m rest s rel.2 (by simpa [VMap.get, deltaIdx] using get)

theorem entryVal?_split {Sig : AlgSig} {ty : Ty Sig} {g₁ g₂ g : FIPGrade} {sec : SecrecyLabel}
    (hNb : g₁.add g₂ ≠ .bot) (hSub : FIPGrade.SubFIP (g₁.add g₂) g)
    (v : EntryDenote (Sig := Sig) ⟨ty, g, sec⟩) (x : ty.denote) :
    (entryVal? ⟨ty, g₁, sec⟩ (splitEntryVal hNb hSub v).1 = some x →
      entryVal? ⟨ty, g, sec⟩ v = some x) ∧
    (entryVal? ⟨ty, g₂, sec⟩ (splitEntryVal hNb hSub v).2 = some x →
      entryVal? ⟨ty, g, sec⟩ v = some x) := by
  cases g₁ <;> cases g₂ <;> cases g <;>
    first
    | exact absurd hSub (by decide)
    | exact absurd rfl hNb
    | (constructor <;> intro h <;> first | exact h | (simp [entryVal?] at h))

theorem deltaRel_split {Sig : AlgSig} {ρ : Nat → UInt64} {Δ₁ Δ₂ Δ : List (BindEntry Sig)}
    (sp : SplitCtx Δ₁ Δ₂ Δ) :
    ∀ (dm : VMap) (δ : DeltaEnv Δ), DeltaRel ρ dm δ →
      DeltaRel ρ dm (splitDeltaEnv sp δ).1 ∧ DeltaRel ρ dm (splitDeltaEnv sp δ).2 := by
  induction sp with
  | nil =>
    intro dm δ _
    cases δ
    cases dm <;> exact ⟨trivial, trivial⟩
  | cons hNb hSub rest ih =>
    intro dm δ rel
    cases δ with
    | cons v env =>
      cases dm with
      | nil => exact ⟨trivial, trivial⟩
      | cons s? m =>
        have tl := ih m env rel.2
        refine ⟨⟨fun s x hs hx => rel.1 s x hs ((entryVal?_split hNb hSub v x).1 hx), tl.1⟩,
          ⟨fun s x hs hx => rel.1 s x hs ((entryVal?_split hNb hSub v x).2 hx), tl.2⟩⟩

theorem entryVal?_mk {Sig : AlgSig} {ty : Ty Sig} {sec : SecrecyLabel} (g : FIPGrade)
    (v x : ty.denote) (h : entryVal? (Sig := Sig) ⟨ty, g, sec⟩ (mkEntryVal g v) = some x) :
    x = v := by
  cases g <;> cases h <;> rfl

/-- A relation that survives every change of the variables from `next` on. -/
@[expose] def Agree (b : Nat) (ρ ρ' : Nat → UInt64) : Prop := ∀ x, x < b → ρ x = ρ' x

theorem Agree.refl (b : Nat) (ρ : Nat → UInt64) : Agree b ρ ρ := fun _ _ => rfl

theorem agree_upd {b : Nat} {ρ ρ' : Nat → UInt64} (v : UInt64)
    (h : Agree (b + 1) (upd ρ b v) ρ') : Agree b ρ ρ' := fun x hx => by
  have := h x (Nat.lt_succ_of_lt hx)
  simpa [upd, Nat.ne_of_lt hx] using this

/-- Reading an expression is sound for every related environment. -/
theorem readExpr_sound {Sig : AlgSig} {ρ : Nat → UInt64} {Φ : List (Ty Sig × SecrecyLabel)}
    {Δ : List (BindEntry Sig)} {ty : Ty Sig} {sec : SecrecyLabel} (e : Expr Sig Φ Δ ty sec) :
    ∀ (pm dm : VMap) (φ : PhiEnv Φ) (δ : DeltaEnv Δ) (s : SymVal),
      PhiRel ρ pm φ → DeltaRel ρ dm δ → readExpr pm dm e = some s →
      enc ty (evalExpr φ δ e) = s.eval ρ := by
  induction e with
  | litUnit _ => intro pm dm φ δ s _ _ h; cases h; rfl
  | litBool b _ => intro pm dm φ δ s _ _ h; cases h; rfl
  | litWord v _ =>
    intro pm dm φ δ s _ _ h
    simp only [readExpr] at h
    split at h
    · cases h; rfl
    · cases h
  | litAddr a _ => intro pm dm φ δ s _ _ h; cases h; rfl
  | litCap c _ => intro pm dm φ δ s _ _ h; cases h; rfl
  | litAlg _ _ _ => intro pm dm φ δ s _ _ h; cases h
  | phiVar v _ => intro pm dm φ δ s pr _ h; exact phiRel_get v pm φ s pr h
  | deltaVar v => intro pm dm φ δ s _ dr h; exact deltaRel_get v dm δ s dr h
  | weakenSec _ e ih => intro pm dm φ δ s pr dr h; exact ih pm dm φ δ s pr dr h
  | bvBin op sp a b iha ihb =>
    intro pm dm φ δ s pr dr h
    simp only [readExpr] at h
    split at h
    · rename_i hw
      subst hw
      have drs := deltaRel_split sp dm δ dr
      split at h
      · rename_i x y hx hy
        cases h
        have ea := enc_word_eq (iha pm dm φ _ _ pr drs.1 hx)
        have eb := enc_word_eq (ihb pm dm φ _ _ pr drs.2 hy)
        refine (enc_word64 _).trans ?_
        show UVal.word (UInt64.ofBitVec (evalBvBin .add (evalExpr φ (splitDeltaEnv sp δ).1 a)
          (evalExpr φ (splitDeltaEnv sp δ).2 b))) = UVal.word (ev ρ x + ev ρ y)
        rw [ea, eb]
        rfl
      · rename_i x y hx hy
        cases h
        have ea := enc_word_eq (iha pm dm φ _ _ pr drs.1 hx)
        have eb := enc_word_eq (ihb pm dm φ _ _ pr drs.2 hy)
        refine (enc_word64 _).trans ?_
        show UVal.word (UInt64.ofBitVec (evalBvBin .mul (evalExpr φ (splitDeltaEnv sp δ).1 a)
          (evalExpr φ (splitDeltaEnv sp δ).2 b))) = UVal.word (ev ρ x * ev ρ y)
        rw [ea, eb]
        rfl
      · cases h
    · cases h
  | bvUlt sp a b iha ihb =>
    intro pm dm φ δ s pr dr h
    simp only [readExpr] at h
    split at h
    · rename_i hw
      subst hw
      have drs := deltaRel_split sp dm δ dr
      split at h
      · rename_i x y hx hy
        cases h
        have ea := enc_word_eq (iha pm dm φ _ _ pr drs.1 hx)
        have eb := enc_word_eq (ihb pm dm φ _ _ pr drs.2 hy)
        show UVal.bool (BitVec.ult (evalExpr φ (splitDeltaEnv sp δ).1 a)
          (evalExpr φ (splitDeltaEnv sp δ).2 b)) =
            UVal.bool ((ev ρ x).toBitVec.ult (ev ρ y).toBitVec)
        rw [ea, eb]
      · cases h
    · cases h
  | wordToAddr e ih =>
    intro pm dm φ δ s pr dr h
    simp only [readExpr] at h
    split at h
    · rename_i x hx
      cases h
      have ea := enc_word_eq (ih pm dm φ δ _ pr dr hx)
      show UVal.word (UInt64.ofBitVec (evalExpr φ δ e)) = UVal.word (ev ρ x)
      rw [ea]
    · cases h
  | addrOffset off base ih =>
    intro pm dm φ δ s pr dr h
    simp only [readExpr] at h
    split at h
    · rename_i x hx
      cases h
      have ea := enc_addr_eq (ih pm dm φ δ _ pr dr hx)
      show UVal.word (UInt64.ofBitVec (BitVec.add (evalExpr φ δ base) off)) =
        UVal.word (ev ρ x + UInt64.ofBitVec off)
      rw [ea]
      rfl
    · cases h
  | algNeg _ _ => intro pm dm φ δ s _ _ h; cases h
  | algScale _ _ _ => intro pm dm φ δ s _ _ h; cases h
  | algBin _ _ _ _ _ _ => intro pm dm φ δ s _ _ h; cases h
  | pair sp a b iha ihb =>
    intro pm dm φ δ s pr dr h
    simp only [readExpr] at h
    have drs := deltaRel_split sp dm δ dr
    split at h
    · rename_i x y hx hy
      cases h
      simp only [evalExpr, enc, SymVal.eval]
      rw [iha pm dm φ _ _ pr drs.1 hx, ihb pm dm φ _ _ pr drs.2 hy]
    · cases h
  | inl e ih =>
    intro pm dm φ δ s pr dr h
    simp only [readExpr, Option.map_eq_some_iff] at h
    obtain ⟨x, hx, rfl⟩ := h
    simp only [evalExpr, enc, SymVal.eval]
    rw [ih pm dm φ δ _ pr dr hx]
  | inr e ih =>
    intro pm dm φ δ s pr dr h
    simp only [readExpr, Option.map_eq_some_iff] at h
    obtain ⟨x, hx, rfl⟩ := h
    simp only [evalExpr, enc, SymVal.eval]
    rw [ih pm dm φ δ _ pr dr hx]
  | readCommitted _ _ => intro pm dm φ δ s _ _ h; cases h
  | virtLift _ _ _ => intro pm dm φ δ s _ _ h; cases h
  | virtPullbackLin _ _ _ => intro pm dm φ δ s _ _ h; cases h
  | virtAdd _ _ _ _ _ => intro pm dm φ δ s _ _ h; cases h
  | virtMul _ _ _ _ _ => intro pm dm φ δ s _ _ h; cases h
  | forceVirt _ _ => intro pm dm φ δ s _ _ h; cases h

/-! ## Reading terms -/

/-- The reading of a term that only returns an expression. -/
@[expose] def readRet {Sig : AlgSig} {Φ : List (Ty Sig × SecrecyLabel)} {Δ : List (BindEntry Sig)}
    {p q : Nat} {ty : Ty Sig} {sec : SecrecyLabel} (pm dm : VMap) :
    Term Sig Φ Δ p q ty sec → Option (Option SymVal)
  | .ret _ e => some (readExpr pm dm e)
  | _ => none

/-- Read a term as a step. `next` is the first unused variable: each load
binds the next one. Binders of pure expressions are substituted away, and a
binder whose expression is outside the fragment only makes its variable
unnameable. -/
@[expose] def readTerm {Sig : AlgSig} {Φ : List (Ty Sig × SecrecyLabel)} {Δ : List (BindEntry Sig)}
    {p q : Nat} {ty : Ty Sig} {sec : SecrecyLabel} (pm dm : VMap) (next : Nat) :
    Term Sig Φ Δ p q ty sec → Option Step
  | .ret _ e => (readExpr pm dm e).map Step.ret
  | .letNeed _ _ _ rhs body => readTerm pm (readExpr pm dm rhs :: dm) next body
  | .letPhi _ rhs body =>
    match readRet pm dm rhs with
    | some s? => readTerm (s? :: pm) dm next body
    | none => none
  | .letPair _ _ _ _ _ scrut body =>
    match readExpr pm dm scrut with
    | some (.pair x y) => readTerm pm (some x :: some y :: dm) next body
    | _ => readTerm pm (none :: none :: dm) next body
  | .gammaMux (secCond := .pub) _ cond yes no =>
    match readExpr pm dm cond, readTerm pm dm next yes, readTerm pm dm next no with
    | some (.bool c), some sy, some sn => some (.ite c sy sn)
    | _, _, _ => none
  | .specCapCheck bank rights _ cap k =>
    match readExpr pm dm cap, readTerm pm dm next k with
    | some (.cap c), some sk => some (.capCheck c bank rights sk)
    | _, _ => none
  | .memLoad space width _ _ _ addr body =>
    match readExpr pm dm addr, readTerm pm (some (.word (.var next)) :: dm) (next + 1) body with
    | some (.word a), some sk => some (.load next space width a sk)
    | _, _ => none
  | .memStore space width _ _ addr val body =>
    match readExpr pm dm addr, readExpr pm dm val, readTerm pm dm next body with
    | some (.word a), some (.word v), some sk => some (.store space width a v sk)
    | _, _, _ => none
  | _ => none

/-- Encode the value of a typed outcome. -/
@[expose] def encOut {Sig : AlgSig} (ty : Ty Sig)
    (r : Aurora.Core.Syntax.StepOutcome ty.denote × Aurora.Prelude.StepObs) : Res :=
  (match r.1 with
    | .ok v s => .ok (enc ty v) s
    | .trapped x s => .trapped x s, r.2)

theorem readRet_sound {Sig : AlgSig} {Φ : List (Ty Sig × SecrecyLabel)} {Δ : List (BindEntry Sig)}
    {p q : Nat} {ty : Ty Sig} {sec : SecrecyLabel} (t : Term Sig Φ Δ p q ty sec)
    (pm dm : VMap) (s? : Option SymVal) (h : readRet pm dm t = some s?)
    (φ : PhiEnv Φ) (δ : DeltaEnv Δ) (st : MachineState) :
    ∃ v, evalSem φ δ st t = (.ok v st, Aurora.Prelude.StepObs.empty) ∧
      ∀ ρ s, PhiRel ρ pm φ → DeltaRel ρ dm δ → s? = some s → enc ty v = s.eval ρ := by
  cases t <;> first
    | (rename_i e
       cases h
       exact ⟨_, rfl, fun ρ s pr dr hs => readExpr_sound e pm dm φ δ s pr dr hs⟩)
    | cases h

theorem evalSem_mux_pub {Sig : AlgSig} {Φ : List (Ty Sig × SecrecyLabel)}
    {Δ₁ Δ₂ Δ : List (BindEntry Sig)} {p q : Nat} {ty : Ty Sig} {sec : SecrecyLabel}
    (sp : SplitCtx Δ₁ Δ₂ Δ) (cond : Expr Sig Φ Δ₁ .bool .pub)
    (yes no : Term Sig Φ Δ₂ p q ty sec) (φ : PhiEnv Φ) (δ : DeltaEnv Δ) (st : MachineState) :
    evalSem φ δ st (.gammaMux sp cond yes no) =
      @ite _ (@Eq Bool (evalExpr φ (splitDeltaEnv sp δ).1 cond) true) (instDecidableEqBool _ _)
        (evalSem φ (splitDeltaEnv sp δ).2 st yes) (evalSem φ (splitDeltaEnv sp δ).2 st no) := by
  simp only [evalSem]
  split <;> exact Prod.ext rfl (obs_empty_append _)

/-- **Soundness of reading.** If the reading maps describe the environments
for every assignment of the variables from `next` on, the encoded result of
the term is the run of its reading. -/
theorem readTerm_sound {Sig : AlgSig} (P : Nat) {Φ : List (Ty Sig × SecrecyLabel)}
    {Δ : List (BindEntry Sig)} {p q : Nat} {ty : Ty Sig} {sec : SecrecyLabel}
    (t : Term Sig Φ Δ p q ty sec) :
    ∀ (pm dm : VMap) (next : Nat) (S : Step) (ρ : Nat → UInt64) (φ : PhiEnv Φ) (δ : DeltaEnv Δ)
      (st : MachineState), readTerm pm dm next t = some S →
      (∀ ρ', Agree next ρ ρ' → PhiRel ρ' pm φ ∧ DeltaRel ρ' dm δ) →
      encOut ty (evalSem φ δ st t) = S.run P ρ st := by
  induction t with
  | ret hp e =>
    intro pm dm next S ρ φ δ st h rel
    simp only [readTerm, Option.map_eq_some_iff] at h
    obtain ⟨s, hs, rfl⟩ := h
    have r := rel ρ (Agree.refl _ _)
    show (StepOutcome.ok (enc _ (evalExpr φ δ e)) st, Aurora.Prelude.StepObs.empty) = _
    rw [readExpr_sound e pm dm φ δ s r.1 r.2 hs]
    rfl
  | letNeed g hg sp rhs body ih =>
    intro pm dm next S ρ φ δ st h rel
    simp only [readTerm] at h
    refine ih pm _ next S ρ φ _ st h ?_
    intro ρ' ag
    have r := rel ρ' ag
    have drs := deltaRel_split sp dm δ r.2
    refine ⟨r.1, ⟨fun s x hs hx => ?_, drs.2⟩⟩
    rw [entryVal?_mk g _ x hx]
    exact readExpr_sound rhs pm dm φ _ s r.1 drs.1 hs
  | letPhi sp rhs body _ ih =>
    intro pm dm next S ρ φ δ st h rel
    simp only [readTerm] at h
    split at h
    · rename_i s? hr
      obtain ⟨v, hv, sound⟩ := readRet_sound rhs pm dm s? hr φ (splitDeltaEnv sp δ).1 st
      have step : evalSem φ δ st (.letPhi sp rhs body) =
          evalSem (PhiEnv.cons v φ) (splitDeltaEnv sp δ).2 st body := by
        simp only [evalSem, hv]
        exact Prod.ext rfl (obs_empty_append _)
      rw [step]
      refine ih _ dm next S ρ _ _ st h ?_
      intro ρ' ag
      have r := rel ρ' ag
      have drs := deltaRel_split sp dm δ r.2
      exact ⟨⟨fun s hs => sound ρ' s r.1 drs.1 hs, r.1⟩, drs.2⟩
    · cases h
  | letPair g₁ g₂ hg₁ hg₂ sp scrut body ih =>
    intro pm dm next S ρ φ δ st h rel
    simp only [readTerm] at h
    split at h
    · rename_i x y hx
      refine ih pm _ next S ρ φ _ st h ?_
      intro ρ' ag
      have r := rel ρ' ag
      have drs := deltaRel_split sp dm δ r.2
      have e := UVal.pair.inj (readExpr_sound scrut pm dm φ _ _ r.1 drs.1 hx)
      refine ⟨r.1, ⟨fun s z hs hz => ?_, ⟨fun s z hs hz => ?_, drs.2⟩⟩⟩
      · cases hs
        rw [entryVal?_mk g₁ _ z hz]
        exact e.1
      · cases hs
        rw [entryVal?_mk g₂ _ z hz]
        exact e.2
    · refine ih pm _ next S ρ φ _ st h ?_
      intro ρ' ag
      have r := rel ρ' ag
      have drs := deltaRel_split sp dm δ r.2
      exact ⟨r.1, ⟨fun s z hs _ => (by cases hs), ⟨fun s z hs _ => (by cases hs), drs.2⟩⟩⟩
  | shiftCommit _ _ _ _ _ _ _ _ => intro pm dm next S ρ φ δ st h _; cases h
  | squeezeChallenge _ _ _ _ _ => intro pm dm next S ρ φ δ st h _; cases h
  | readReg _ _ _ _ _ => intro pm dm next S ρ φ δ st h _; cases h
  | readPc _ _ _ _ => intro pm dm next S ρ φ δ st h _; cases h
  | memLoad space width g hg sp addr body ih =>
    intro pm dm next S ρ φ δ st h rel
    simp only [readTerm] at h
    split at h
    · rename_i a sk ha hk
      cases h
      have r := rel ρ (Agree.refl _ _)
      have drs := deltaRel_split sp dm δ r.2
      have ea := enc_addr_eq (readExpr_sound addr pm dm φ _ _ r.1 drs.1 ha)
      by_cases hm : (st.meter == 0) = true
      · simp only [evalSem, Step.run, hm, ↓reduceIte]
        rfl
      · have body_eq := ih pm _ (next + 1) sk
          (upd ρ next (UInt64.ofBitVec (width.maskWord64 (st.mem space (ev ρ a).toBitVec))))
          φ (.cons (mkEntryVal (ty := .word 64) (sec := .pub) g
            (width.maskWord64 (st.mem space (ev ρ a).toBitVec))) (splitDeltaEnv sp δ).2)
          { st with meter := st.meter - 1 } hk (by
            intro ρ' ag
            have r' := rel ρ' (agree_upd _ ag)
            have drs' := deltaRel_split sp dm δ r'.2
            refine ⟨r'.1, ⟨fun s x hs hx => ?_, drs'.2⟩⟩
            cases hs
            rw [entryVal?_mk g _ x hx]
            refine (enc_word64 _).trans ?_
            show UVal.word _ = UVal.word (ρ' next)
            rw [← ag next (Nat.lt_succ_self _)]
            simp [upd])
        simp only [evalSem, Step.run, hm, ↓reduceIte, Bool.false_eq_true]
        rw [← ea] at body_eq ⊢
        rw [← body_eq]
        rfl
    · cases h
  | memStore space width spAV spRest addr val body ih =>
    intro pm dm next S ρ φ δ st h rel
    simp only [readTerm] at h
    split at h
    · rename_i a v sk ha hv hk
      cases h
      have r := rel ρ (Agree.refl _ _)
      have drs := deltaRel_split spRest dm δ r.2
      have drs2 := deltaRel_split spAV dm _ drs.1
      have ea := enc_addr_eq (readExpr_sound addr pm dm φ _ _ r.1 drs2.1 ha)
      have evv := enc_word_eq (readExpr_sound val pm dm φ _ _ r.1 drs2.2 hv)
      by_cases hm : (st.meter == 0) = true
      · simp only [evalSem, Step.run, hm, ↓reduceIte]
        rfl
      · have body_eq := fun st' => ih pm dm next sk ρ φ (splitDeltaEnv spRest δ).2 st' hk (by
            intro ρ' ag
            have r' := rel ρ' ag
            exact ⟨r'.1, (deltaRel_split spRest dm δ r'.2).2⟩)
        simp only [evalSem, Step.run, hm, ↓reduceIte, Bool.false_eq_true]
        rw [← ea, ← evv]
        rw [← body_eq]
        rfl
    · cases h
  | specCapCheck bank rights sp cap onPass ih =>
    intro pm dm next S ρ φ δ st h rel
    simp only [readTerm] at h
    split at h
    · rename_i c sk hc hk
      cases h
      have r := rel ρ (Agree.refl _ _)
      have drs := deltaRel_split sp dm δ r.2
      have ec : evalExpr φ (splitDeltaEnv sp δ).1 cap = c :=
        UVal.cap.inj (readExpr_sound cap pm dm φ _ _ r.1 drs.1 hc)
      have body_eq := ih pm dm next sk ρ φ (splitDeltaEnv sp δ).2 st hk (by
        intro ρ' ag
        have r' := rel ρ' ag
        exact ⟨r'.1, (deltaRel_split sp dm δ r'.2).2⟩)
      simp only [evalSem, Step.run, ec]
      split
      · exact body_eq
      · rfl
    · cases h
  | parCommit _ _ _ _ _ _ _ => intro pm dm next S ρ φ δ st h _; cases h
  | gammaMux sp cond yes no ihy ihn =>
    intro pm dm next S ρ φ δ st h rel
    rename_i secCond _
    cases secCond with
    | hid => cases h
    | pub =>
      simp only [readTerm] at h
      split at h
      · rename_i c sy sn hc hy hn
        cases h
        have r := rel ρ (Agree.refl _ _)
        have drs := deltaRel_split sp dm δ r.2
        have ec : evalExpr φ (splitDeltaEnv sp δ).1 cond = c.eval ρ :=
          UVal.bool.inj (readExpr_sound cond pm dm φ _ _ r.1 drs.1 hc)
        have rel2 : ∀ ρ', Agree next ρ ρ' → PhiRel ρ' pm φ ∧ DeltaRel ρ' dm (splitDeltaEnv sp δ).2 :=
          fun ρ' ag => ⟨(rel ρ' ag).1, (deltaRel_split sp dm δ (rel ρ' ag).2).2⟩
        rw [evalSem_mux_pub, ec]
        simp only [Step.run]
        cases c.eval ρ
        · exact ihn pm dm next sn ρ φ _ st hn rel2
        · exact ihy pm dm next sy ρ φ _ st hy rel2
      · cases h
  | thetaLoop _ _ _ _ _ _ _ => intro pm dm next S ρ φ δ st h _; cases h
  | bridgeCut _ _ _ _ _ _ _ _ _ _ => intro pm dm next S ρ φ δ st h _; cases h
  | parkCut _ _ _ _ _ _ _ _ => intro pm dm next S ρ φ δ st h _; cases h
  | fillCut _ _ _ _ _ _ _ _ _ _ => intro pm dm next S ρ φ δ st h _; cases h
  | caseSum _ _ _ _ _ _ _ _ _ _ => intro pm dm next S ρ φ δ st h _; cases h

end Aurora.Rewrite.Drive

end
