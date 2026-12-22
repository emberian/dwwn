module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/
public import Aurora.Core.SpatialCells

/-!
# Symbolic words, pure side conditions and symbolic heaps

Assertions are written over logical variables. A valuation `ρ : Nat → BitVec 64`
gives every variable a machine word. A points-to atom `SCell` has an address and
a value that are word terms. A symbolic heap is a list of atoms, read as their
separating conjunction (`Aurora.Core.Spatial.Owns` after evaluation under `ρ`).
Continuation slots are owned as concrete tokens beside it.

Side conditions are `SProp`s over the same terms: equalities and unsigned
comparisons of words, and their negations. They never mention a heap.
-/
@[expose] public section
namespace Aurora.Lithium.Sym
open Aurora.Core Aurora.Core.Syntax Aurora.Core.Spatial Aurora.Core.Umem

/-- A valuation of the logical variables. -/
abbrev Val := Nat → BitVec 64

/-! ## Word terms -/

inductive SWord where
  | lit (v : BitVec 64)
  | var (i : Nat)
  | bin (op : BvBinOp) (a b : SWord)
  | mask (w : ByteWidth) (a : SWord)
  deriving DecidableEq, Repr

namespace SWord

def den (ρ : Val) : SWord → BitVec 64
  | .lit v => v
  | .var i => ρ i
  | .bin op a b => evalBvBin op (a.den ρ) (b.den ρ)
  | .mask w a => w.maskWord64 (a.den ρ)

/-- Fold constants and reassociate a constant offset onto its base. -/
def mkBin (op : BvBinOp) (a b : SWord) : SWord :=
  match a, b with
  | .lit x, .lit y => .lit (evalBvBin op x y)
  | .bin .add x (.lit c), .lit d =>
    if op = .add then .bin .add x (.lit (c + d)) else .bin op a b
  | _, .lit d => if op = .add ∧ d = 0 then a else .bin op a b
  | _, _ => .bin op a b

theorem mkBin_den (ρ : Val) (op : BvBinOp) (a b : SWord) :
    (mkBin op a b).den ρ = evalBvBin op (a.den ρ) (b.den ρ) := by
  unfold mkBin
  split
  · rfl
  · split
    · next h =>
      subst h
      simp only [den, evalBvBin]
      exact (BitVec.add_assoc _ _ _).symm
    · rfl
  · split
    · next h =>
      obtain ⟨h₁, h₂⟩ := h
      subst h₁ h₂
      simp only [den, evalBvBin]
      exact (BitVec.add_zero _).symm
    · rfl
  · rfl

def mkMask (w : ByteWidth) (a : SWord) : SWord :=
  match w, a with
  | .b8, a => a
  | w, .lit x => .lit (w.maskWord64 x)
  | w, a => .mask w a

theorem mkMask_den (ρ : Val) (w : ByteWidth) (a : SWord) :
    (mkMask w a).den ρ = w.maskWord64 (a.den ρ) := by
  unfold mkMask
  split <;> rfl

def norm : SWord → SWord
  | .lit v => .lit v
  | .var i => .var i
  | .bin op a b => mkBin op a.norm b.norm
  | .mask w a => mkMask w a.norm

theorem norm_den (ρ : Val) (e : SWord) : e.norm.den ρ = e.den ρ := by
  induction e with
  | lit v => rfl
  | var i => rfl
  | bin op a b iha ihb => simp only [norm, mkBin_den, den, iha, ihb]
  | mask w a ih => simp only [norm, mkMask_den, den, ih]

end SWord

/-- Instantiation of logical variables by terms. -/
abbrev Subst := List (Nat × SWord)

/-- The valuation that reads an instantiated variable through its term. -/
def override (ρ : Val) (θ : Subst) : Val :=
  fun i => ((θ.lookup i).map (SWord.den ρ)).getD (ρ i)

def Agree (n : Nat) (ρ ρ' : Val) : Prop := ∀ i, i < n → ρ i = ρ' i

theorem Agree.refl (n : Nat) (ρ : Val) : Agree n ρ ρ := fun _ _ => rfl

theorem Agree.trans {n m : Nat} {ρ₁ ρ₂ ρ₃ : Val} (h₁ : Agree n ρ₁ ρ₂) (h₂ : Agree m ρ₂ ρ₃)
    (le : n ≤ m) : Agree n ρ₁ ρ₃ :=
  fun i hi => (h₁ i hi).trans (h₂ i (Nat.lt_of_lt_of_le hi le))

theorem Agree.mono {n m : Nat} {ρ ρ' : Val} (h : Agree m ρ ρ') (le : n ≤ m) : Agree n ρ ρ' :=
  fun i hi => h i (Nat.lt_of_lt_of_le hi le)

/-- An instantiation whose keys all lie at or above `base`. -/
def Subst.above (base : Nat) (θ : Subst) : Bool := θ.all fun kv => decide (base ≤ kv.1)

theorem lookup_none_of_above {base i : Nat} : (θ : Subst) → θ.above base = true → i < base →
    θ.lookup i = none
  | [], _, _ => rfl
  | (k, e) :: rest, h, hi => by
    simp only [Subst.above, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    have ne : (i == k) = false := by
      apply beq_false_of_ne
      omega
    simp only [List.lookup, ne]
    exact lookup_none_of_above rest h.2 hi

theorem override_agree {base : Nat} (ρ : Val) {θ : Subst} (h : θ.above base = true) :
    Agree base ρ (override ρ θ) := by
  intro i hi
  simp only [override, lookup_none_of_above θ h hi, Option.map_none, Option.getD_none]

namespace SWord

def subst (θ : Subst) : SWord → SWord
  | .lit v => .lit v
  | .var i => (θ.lookup i).getD (.var i)
  | .bin op a b => .bin op (a.subst θ) (b.subst θ)
  | .mask w a => .mask w (a.subst θ)

theorem subst_den (ρ : Val) (θ : Subst) (e : SWord) :
    (e.subst θ).den ρ = e.den (override ρ θ) := by
  induction e with
  | lit v => rfl
  | var i =>
    simp only [subst, den, override]
    cases θ.lookup i <;> rfl
  | bin op a b iha ihb => simp only [subst, den, iha, ihb]
  | mask w a ih => simp only [subst, den, ih]

def bounded (n : Nat) : SWord → Bool
  | .lit _ => true
  | .var i => decide (i < n)
  | .bin _ a b => a.bounded n && b.bounded n
  | .mask _ a => a.bounded n

theorem den_congr {n : Nat} {ρ ρ' : Val} (h : Agree n ρ ρ') (e : SWord)
    (hb : e.bounded n = true) : e.den ρ = e.den ρ' := by
  induction e with
  | lit v => rfl
  | var i => exact h i (of_decide_eq_true hb)
  | bin op a b iha ihb =>
    simp only [bounded, Bool.and_eq_true] at hb
    simp only [den, iha hb.1, ihb hb.2]
  | mask w a ih =>
    simp only [bounded] at hb
    simp only [den, ih hb]

end SWord

/-! ## Booleans computed by programs -/

inductive SBool where
  | lit (b : Bool)
  | ult (a b : SWord)
  deriving DecidableEq, Repr

namespace SBool

def den (ρ : Val) : SBool → Bool
  | .lit b => b
  | .ult a b => BitVec.ult (a.den ρ) (b.den ρ)

def mkUlt (a b : SWord) : SBool :=
  match a, b with
  | .lit x, .lit y => .lit (BitVec.ult x y)
  | _, _ => .ult a b

theorem mkUlt_den (ρ : Val) (a b : SWord) :
    (mkUlt a b).den ρ = BitVec.ult (a.den ρ) (b.den ρ) := by
  unfold mkUlt
  split <;> rfl

def bounded (n : Nat) : SBool → Bool
  | .lit _ => true
  | .ult a b => a.bounded n && b.bounded n

theorem den_congr {n : Nat} {ρ ρ' : Val} (h : Agree n ρ ρ') (b : SBool)
    (hb : b.bounded n = true) : b.den ρ = b.den ρ' := by
  cases b with
  | lit c => rfl
  | ult x y =>
    simp only [bounded, Bool.and_eq_true] at hb
    simp only [den, SWord.den_congr h x hb.1, SWord.den_congr h y hb.2]

end SBool

/-! ## Pure side conditions -/

inductive SProp where
  | tt
  | ff
  | eq (a b : SWord)
  | ult (a b : SWord)
  | not (p : SProp)
  deriving DecidableEq, Repr

namespace SProp

def den (ρ : Val) : SProp → Prop
  | .tt => True
  | .ff => False
  | .eq a b => a.den ρ = b.den ρ
  | .ult a b => BitVec.ult (a.den ρ) (b.den ρ) = true
  | .not p => ¬ p.den ρ

/-- Evaluation under one concrete valuation. Used only to refute. -/
def eval (ρ : Val) : SProp → Bool
  | .tt => true
  | .ff => false
  | .eq a b => a.den ρ == b.den ρ
  | .ult a b => BitVec.ult (a.den ρ) (b.den ρ)
  | .not p => !p.eval ρ

def subst (θ : Subst) : SProp → SProp
  | .tt => .tt
  | .ff => .ff
  | .eq a b => .eq (a.subst θ) (b.subst θ)
  | .ult a b => .ult (a.subst θ) (b.subst θ)
  | .not p => .not (p.subst θ)

theorem subst_den (ρ : Val) (θ : Subst) (p : SProp) :
    (p.subst θ).den ρ ↔ p.den (override ρ θ) := by
  induction p with
  | tt => exact Iff.rfl
  | ff => exact Iff.rfl
  | eq a b => simp only [subst, den, SWord.subst_den]
  | ult a b => simp only [subst, den, SWord.subst_den]
  | not p ih => simp only [subst, den, ih]

def bounded (n : Nat) : SProp → Bool
  | .tt => true
  | .ff => true
  | .eq a b => a.bounded n && b.bounded n
  | .ult a b => a.bounded n && b.bounded n
  | .not p => p.bounded n

theorem den_congr {n : Nat} {ρ ρ' : Val} (h : Agree n ρ ρ') (p : SProp)
    (hb : p.bounded n = true) : p.den ρ ↔ p.den ρ' := by
  induction p with
  | tt => exact Iff.rfl
  | ff => exact Iff.rfl
  | eq a b =>
    simp only [bounded, Bool.and_eq_true] at hb
    simp only [den, SWord.den_congr h a hb.1, SWord.den_congr h b hb.2]
  | ult a b =>
    simp only [bounded, Bool.and_eq_true] at hb
    simp only [den, SWord.den_congr h a hb.1, SWord.den_congr h b hb.2]
  | not p ih =>
    simp only [bounded] at hb
    simp only [den, ih hb]

end SProp

def SBool.holds : SBool → SProp
  | .lit true => .tt
  | .lit false => .ff
  | .ult a b => .ult a b

def SBool.fails : SBool → SProp
  | .lit true => .ff
  | .lit false => .tt
  | .ult a b => .not (.ult a b)

theorem SBool.holds_den (ρ : Val) (b : SBool) (h : b.den ρ = true) : b.holds.den ρ := by
  cases b with
  | lit c => cases c <;> first | exact trivial | cases h
  | ult x y => exact h

theorem SBool.fails_den (ρ : Val) (b : SBool) (h : b.den ρ = false) : b.fails.den ρ := by
  cases b with
  | lit c => cases c <;> first | exact trivial | cases h
  | ult x y =>
    intro yes
    have yes' : BitVec.ult (x.den ρ) (y.den ρ) = true := yes
    have no' : BitVec.ult (x.den ρ) (y.den ρ) = false := h
    rw [no'] at yes'
    cases yes'

def PathHolds (ρ : Val) (path : List SProp) : Prop := ∀ p ∈ path, p.den ρ

theorem PathHolds.congr {n : Nat} {ρ ρ' : Val} {path : List SProp} (h : Agree n ρ ρ')
    (hb : path.all (fun p => p.bounded n) = true) (hp : PathHolds ρ path) : PathHolds ρ' path :=
  fun p hin => (SProp.den_congr h p (List.all_eq_true.mp hb p hin)).mp (hp p hin)

/-! ## Obligations: what the procedure could not decide -/

/-- `hyps ⊢ goal`, for every valuation. Hypotheses are the pure facts on the path. -/
structure Obl where
  hyps : List SProp
  goal : SProp
  deriving DecidableEq, Repr

def Obl.Holds (o : Obl) : Prop := ∀ ρ : Val, (∀ h ∈ o.hyps, h.den ρ) → o.goal.den ρ

def AllHold (os : List Obl) : Prop := ∀ o ∈ os, o.Holds

theorem allHold_nil : AllHold [] := fun _ h => by cases h

theorem allHold_append {xs ys : List Obl} : AllHold (xs ++ ys) ↔ AllHold xs ∧ AllHold ys := by
  simp only [AllHold, List.mem_append, or_imp, forall_and]

/-- Decided without a solver: a hypothesis, a contradiction among the hypotheses,
or a syntactic identity. -/
def Obl.trivial (o : Obl) : Bool :=
  decide (o.goal ∈ o.hyps) || decide (SProp.ff ∈ o.hyps) ||
    match o.goal with
    | .tt => true
    | .eq a b => decide (a = b)
    | _ => false

theorem Obl.trivial_holds (o : Obl) (h : o.trivial = true) : o.Holds := by
  intro ρ hy
  unfold Obl.trivial at h
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with (hin | hff) | hg
  · exact hy _ hin
  · exact (hy _ hff).elim
  · split at hg
    · next e => rw [e]; exact True.intro
    · next a b e =>
      rw [e]
      have same : a = b := of_decide_eq_true hg
      subst same
      rfl
    · cases hg

/-- Five fixed valuations. An obligation whose hypotheses hold and whose goal
fails under one of them is false, and the procedure rejects instead of returning it. -/
def samples : List Val :=
  [fun _ => 0, fun i => BitVec.ofNat 64 (i + 1), fun i => BitVec.ofNat 64 (8 * i + 16),
    fun i => BitVec.ofNat 64 (0x9E3779B97F4A7C15 * (i + 1)), fun i => BitVec.ofNat 64 (100 - i)]

def Obl.refuted (o : Obl) : Bool :=
  samples.any fun ρ => o.hyps.all (fun h => h.eval ρ) && !o.goal.eval ρ

/-- Reject a refuted obligation, drop a trivial one, return the rest. -/
def discharge (o : Obl) : Option (List Obl) :=
  if o.refuted then none else if o.trivial then some [] else some [o]

theorem discharge_sound {o : Obl} {os : List Obl} (h : discharge o = some os)
    (all : AllHold os) : o.Holds := by
  unfold discharge at h
  split at h
  · cases h
  · split at h
    · next t => exact o.trivial_holds t
    · cases h
      exact all o (List.mem_singleton.mpr rfl)

def dischargeAll (path : List SProp) : List SProp → Option (List Obl)
  | [] => some []
  | g :: gs => (discharge ⟨path, g⟩).bind fun a => (dischargeAll path gs).bind fun b => some (a ++ b)

theorem dischargeAll_sound {path : List SProp} : {gs : List SProp} → {os : List Obl} →
    dischargeAll path gs = some os → AllHold os → ∀ g ∈ gs, Obl.Holds ⟨path, g⟩
  | [], _, _, _, _, hin => by cases hin
  | g :: gs, os, h, all, x, hin => by
    obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b, hb, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    have both := allHold_append.mp all
    rcases List.mem_cons.mp hin with rfl | tl
    · exact discharge_sound ha both.1
    · exact dischargeAll_sound hb both.2 x tl

/-! ## Symbolic cells -/

structure SCell where
  space : Nat
  addr : SWord
  val : SWord
  deriving DecidableEq, Repr

namespace SCell

def den (ρ : Val) (c : SCell) : Cell := ⟨c.space, c.addr.den ρ, c.val.den ρ⟩

def bounded (n : Nat) (c : SCell) : Bool := c.addr.bounded n && c.val.bounded n

theorem den_congr {n : Nat} {ρ ρ' : Val} (h : Agree n ρ ρ') (c : SCell)
    (hb : c.bounded n = true) : c.den ρ = c.den ρ' := by
  simp only [bounded, Bool.and_eq_true] at hb
  simp only [den, SWord.den_congr h c.addr hb.1, SWord.den_congr h c.val hb.2]

def norm (c : SCell) : SCell := ⟨c.space, c.addr.norm, c.val.norm⟩

theorem norm_den (ρ : Val) (c : SCell) : c.norm.den ρ = c.den ρ := by
  simp only [norm, den, SWord.norm_den]

end SCell

/-- A symbolic heap under a valuation. -/
def heapDen (ρ : Val) (H : List SCell) : List Cell := H.map (SCell.den ρ)

theorem heapDen_congr {n : Nat} {ρ ρ' : Val} (h : Agree n ρ ρ') : (H : List SCell) →
    H.all (fun c => c.bounded n) = true → heapDen ρ H = heapDen ρ' H
  | [], _ => rfl
  | c :: cs, hb => by
    simp only [List.all_cons, Bool.and_eq_true] at hb
    simp only [heapDen, List.map_cons, SCell.den_congr h c hb.1]
    exact congrArg _ (heapDen_congr h cs hb.2)

/-- Everything a path owns: its symbolic cells and its slot tokens. -/
def ownDen (ρ : Val) (H : List SCell) (slots : List SlotToken) : List Atom :=
  (heapDen ρ H).map .word ++ slots.map .slot

theorem ownDen_perm {ρ : Val} {H : List SCell} {slots : List SlotToken} {cs : List Cell}
    (h : (heapDen ρ H).Perm cs) :
    (ownDen ρ H slots).Perm (cs.map .word ++ slots.map .slot) :=
  (h.map _).append_right _

theorem heapDen_norm (ρ : Val) (H : List SCell) : heapDen ρ (H.map SCell.norm) = heapDen ρ H := by
  simp only [heapDen, List.map_map]
  apply List.map_congr_left
  intro c _
  exact SCell.norm_den ρ c

def findCell (H : List SCell) (space : Nat) (a : SWord) : Option SCell :=
  H.find? fun c => c.space == space && c.addr == a

theorem findCell_some {H : List SCell} {space : Nat} {a : SWord} {c : SCell}
    (h : findCell H space a = some c) : c ∈ H ∧ c.space = space ∧ c.addr = a := by
  have hin := List.mem_of_find?_eq_some h
  have hp := List.find?_some h
  simp only [Bool.and_eq_true, beq_iff_eq] at hp
  exact ⟨hin, hp.1, hp.2⟩

/-! ## Checking a heap pattern against a symbolic heap

`findSubst` proposes an instantiation of the pattern's free variables at or
above `base`. It carries no proof obligation: `matchCells` then checks the
pattern under that instantiation and is the only part the soundness proof reads. -/

def findSubst (base : Nat) (H : List SCell) : List SCell → Subst → Subst
  | [], θ => θ
  | p :: ps, θ =>
    match findCell H p.space (p.addr.subst θ).norm with
    | some c =>
      match p.val with
      | .var j =>
        findSubst base H ps (if base ≤ j ∧ (θ.lookup j).isNone then (j, c.val) :: θ else θ)
      | _ => findSubst base H ps θ
    | none => findSubst base H ps θ

/-- Consume one heap cell per pattern cell. The address must agree
syntactically after instantiation and normalization. A value that differs is
an obligation. The cells left over are returned. -/
def matchCells (θ : Subst) (path : List SProp) : List SCell → List SCell →
    Option (List SCell × List Obl)
  | [], H => some (H, [])
  | p :: ps, H =>
    match findCell H p.space (p.addr.subst θ).norm with
    | none => none
    | some c =>
      (discharge ⟨path, .eq (p.val.subst θ).norm c.val⟩).bind fun o =>
        (matchCells θ path ps (H.erase c)).bind fun r => some (r.1, o ++ r.2)

theorem matchCells_sound {θ : Subst} {path : List SProp} {ρ : Val} :
    {ps H left : List SCell} → {os : List Obl} →
    matchCells θ path ps H = some (left, os) → AllHold os → PathHolds ρ path →
    (heapDen ρ H).Perm (heapDen (override ρ θ) ps ++ heapDen ρ left)
  | [], H, left, os, h, _, _ => by
    simp only [matchCells, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, _⟩ := h
    exact List.Perm.refl _
  | p :: ps, H, left, os, h, all, hp => by
    simp only [matchCells] at h
    split at h
    · cases h
    · next c hc =>
      obtain ⟨o, ho, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨r, hr, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      obtain ⟨hin, hsp, had⟩ := findCell_some hc
      have both := allHold_append.mp all
      have value : (p.val.subst θ).norm.den ρ = c.val.den ρ := discharge_sound ho both.1 ρ hp
      have e₂ : c.addr.den ρ = p.addr.den (override ρ θ) := by
        rw [had, SWord.norm_den, SWord.subst_den]
      have e₃ : c.val.den ρ = p.val.den (override ρ θ) := by
        rw [← value, SWord.norm_den, SWord.subst_den]
      have cellEq : c.den ρ = p.den (override ρ θ) := by
        unfold SCell.den
        rw [hsp, e₂, e₃]
      have tail := matchCells_sound hr both.2 hp
      have first : (heapDen ρ H).Perm (c.den ρ :: heapDen ρ (H.erase c)) :=
        (List.perm_cons_erase hin).map _
      refine first.trans ?_
      rw [cellEq]
      exact List.Perm.cons _ tail

/-! ## Typed symbolic values and environments -/

inductive SVal : Ty stdAlgSig → Type where
  | unit : SVal .unit
  | bool (b : SBool) : SVal .bool
  | word (e : SWord) : SVal (.word 64)
  | addr (e : SWord) : SVal .addr
  | cap (c : CapVal) : SVal .cap
  | pair {a b : Ty stdAlgSig} (x : SVal a) (y : SVal b) : SVal (.prod a b)
  | inl {a b : Ty stdAlgSig} (x : SVal a) : SVal (.sum a b)
  | inr {a b : Ty stdAlgSig} (y : SVal b) : SVal (.sum a b)
  | cut {a b : Ty stdAlgSig} (slot gen tag : Nat) (payload : SVal a)
      (expected : Option b.denote) (words : Option (List UInt64)) : SVal (.coCut a b)

namespace SVal

def den (ρ : Val) : {t : Ty stdAlgSig} → SVal t → t.denote
  | _, .unit => ()
  | _, .bool b => b.den ρ
  | _, .word e => e.den ρ
  | _, .addr e => e.den ρ
  | _, .cap c => c
  | _, .pair x y => (x.den ρ, y.den ρ)
  | _, .inl x => Sum.inl (x.den ρ)
  | _, .inr y => Sum.inr (y.den ρ)
  | _, .cut slot gen tag payload expected words =>
    PendingCutVal.mk slot gen (payload.den ρ) tag expected words none

def bounded (n : Nat) : {t : Ty stdAlgSig} → SVal t → Bool
  | _, .unit => true
  | _, .bool b => b.bounded n
  | _, .word e => e.bounded n
  | _, .addr e => e.bounded n
  | _, .cap _ => true
  | _, .pair x y => x.bounded n && y.bounded n
  | _, .inl x => x.bounded n
  | _, .inr y => y.bounded n
  | _, .cut _ _ _ payload _ _ => payload.bounded n

theorem den_congr {n : Nat} {ρ ρ' : Val} (h : Agree n ρ ρ') : {t : Ty stdAlgSig} →
    (v : SVal t) → v.bounded n = true → v.den ρ = v.den ρ'
  | _, .unit, _ => rfl
  | _, .bool b, hb => SBool.den_congr h b hb
  | _, .word e, hb => SWord.den_congr h e hb
  | _, .addr e, hb => SWord.den_congr h e hb
  | _, .cap _, _ => rfl
  | _, .pair x y, hb => by
    simp only [bounded, Bool.and_eq_true] at hb
    show (x.den ρ, y.den ρ) = (x.den ρ', y.den ρ')
    rw [den_congr h x hb.1, den_congr h y hb.2]
  | _, .inl x, hb => by
    simp only [bounded] at hb
    show Sum.inl (x.den ρ) = Sum.inl (x.den ρ')
    rw [den_congr h x hb]
  | _, .inr y, hb => by
    simp only [bounded] at hb
    show Sum.inr (y.den ρ) = Sum.inr (y.den ρ')
    rw [den_congr h y hb]
  | _, .cut slot gen tag payload expected words, hb => by
    simp only [bounded] at hb
    show PendingCutVal.mk slot gen (payload.den ρ) tag expected words none =
      PendingCutVal.mk slot gen (payload.den ρ') tag expected words none
    rw [den_congr h payload hb]

/-- The term of a word-sorted value. The sort index forces width 64. -/
def asWord : {w : Nat} → SVal (.word w) → SWord
  | _, .word e => e

def asAddr : SVal .addr → SWord
  | .addr e => e

def asBool : SVal .bool → SBool
  | .bool b => b

def asCap : SVal .cap → CapVal
  | .cap c => c

theorem den_word (ρ : Val) (v : SVal (.word 64)) : v.den ρ = v.asWord.den ρ := by
  cases v; rfl

theorem den_addr (ρ : Val) (v : SVal .addr) : v.den ρ = v.asAddr.den ρ := by
  cases v; rfl

theorem den_bool (ρ : Val) (v : SVal .bool) : v.den ρ = v.asBool.den ρ := by
  cases v; rfl

theorem den_cap (ρ : Val) (v : SVal .cap) : v.den ρ = v.asCap := by
  cases v; rfl

end SVal

/-- Equality of the sorts that have symbolic values, as a computation that
reduces in the kernel without the derived instance of `Ty`. -/
def tyCast? : (a b : Ty stdAlgSig) → Option (PLift (a = b))
  | .unit, .unit => some ⟨rfl⟩
  | .bool, .bool => some ⟨rfl⟩
  | .word w, .word v => if h : w = v then some ⟨congrArg Ty.word h⟩ else none
  | .addr, .addr => some ⟨rfl⟩
  | .cap, .cap => some ⟨rfl⟩
  | .prod a b, .prod c d =>
    match tyCast? a c, tyCast? b d with
    | some ⟨h₁⟩, some ⟨h₂⟩ => some ⟨by rw [h₁, h₂]⟩
    | _, _ => none
  | .sum a b, .sum c d =>
    match tyCast? a c, tyCast? b d with
    | some ⟨h₁⟩, some ⟨h₂⟩ => some ⟨by rw [h₁, h₂]⟩
    | _, _ => none
  | .coCut a b, .coCut c d =>
    match tyCast? a c, tyCast? b d with
    | some ⟨h₁⟩, some ⟨h₂⟩ => some ⟨by rw [h₁, h₂]⟩
    | _, _ => none
  | _, _ => none

/-- A sort-tagged value read at an expected sort. -/
def castVal (p : Σ t : Ty stdAlgSig, SVal t) (a : Ty stdAlgSig) : Option (SVal a) :=
  match tyCast? p.1 a with
  | some ⟨h⟩ => some (h ▸ p.2)
  | none => none

/-- Equate a pattern, under an instantiation, with a symbolic value. Words
become obligations. Tags, capabilities and literal booleans must coincide. -/
def valObls (θ : Subst) (path : List SProp) : {t : Ty stdAlgSig} → SVal t → SVal t →
    Option (List Obl)
  | _, .unit, .unit => some []
  | _, .bool (.lit c), .bool (.lit d) => if c = d then some [] else none
  | _, .word p, .word e => discharge ⟨path, .eq (p.subst θ).norm e⟩
  | _, .addr p, .addr e => discharge ⟨path, .eq (p.subst θ).norm e⟩
  | _, .cap c, .cap d =>
    if c.nodeId = d.nodeId ∧ c.bankId = d.bankId ∧ c.rightsBits = d.rightsBits ∧
        c.guardBits = d.guardBits ∧ c.guardLen = d.guardLen then some [] else none
  | _, .pair p₁ p₂, .pair x y =>
    (valObls θ path p₁ x).bind fun a => (valObls θ path p₂ y).bind fun b => some (a ++ b)
  | _, .inl p, .inl x => valObls θ path p x
  | _, .inr p, .inr y => valObls θ path p y
  | _, .cut slot gen tag p ex ws, .cut slot' gen' tag' x ex' ws' =>
    if slot = slot' ∧ gen = gen' ∧ tag = tag' ∧ (ex.isNone ∧ ws.isNone) ∧
        ex'.isNone ∧ ws'.isNone then valObls θ path p x else none
  | _, _, _ => none

theorem valObls_sound {θ : Subst} {path : List SProp} {ρ : Val} (hp : PathHolds ρ path) :
    {t : Ty stdAlgSig} → (pat v : SVal t) → {os : List Obl} →
    valObls θ path pat v = some os → AllHold os → pat.den (override ρ θ) = v.den ρ
  | _, .unit, .unit, _, _, _ => rfl
  | _, .bool (.lit c), .bool (.lit d), _, h, _ => by
    simp only [valObls] at h
    split at h
    · next e => subst e; rfl
    · cases h
  | _, .bool (.lit _), .bool (.ult _ _), _, h, _ => by simp only [valObls, reduceCtorEq] at h
  | _, .bool (.ult _ _), .bool _, _, h, _ => by simp only [valObls, reduceCtorEq] at h
  | _, .word p, .word e, _, h, all => by
    simp only [valObls] at h
    have value : (p.subst θ).norm.den ρ = e.den ρ := discharge_sound h all ρ hp
    simp only [SVal.den]
    rw [← value, SWord.norm_den, SWord.subst_den]
  | _, .addr p, .addr e, _, h, all => by
    simp only [valObls] at h
    have value : (p.subst θ).norm.den ρ = e.den ρ := discharge_sound h all ρ hp
    simp only [SVal.den]
    rw [← value, SWord.norm_den, SWord.subst_den]
  | _, .cap c, .cap d, _, h, _ => by
    simp only [valObls] at h
    split at h
    · next e =>
      obtain ⟨c₁, c₂, c₃, c₄, c₅⟩ := c
      obtain ⟨d₁, d₂, d₃, d₄, d₅⟩ := d
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := e
      rfl
    · cases h
  | _, .pair p₁ p₂, .pair x y, _, h, all => by
    simp only [valObls] at h
    obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b, hb, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    have both := allHold_append.mp all
    show (p₁.den (override ρ θ), p₂.den (override ρ θ)) = (x.den ρ, y.den ρ)
    rw [valObls_sound hp p₁ x ha both.1, valObls_sound hp p₂ y hb both.2]
  | _, .inl p, .inl x, _, h, all => by
    simp only [valObls] at h
    show Sum.inl (p.den (override ρ θ)) = Sum.inl (x.den ρ)
    rw [valObls_sound hp p x h all]
  | _, .inr p, .inr y, _, h, all => by
    simp only [valObls] at h
    show Sum.inr (p.den (override ρ θ)) = Sum.inr (y.den ρ)
    rw [valObls_sound hp p y h all]
  | _, .cut slot gen tag p ex ws, .cut slot' gen' tag' x ex' ws', _, h, all => by
    simp only [valObls] at h
    split at h
    · next e =>
      obtain ⟨rfl, rfl, rfl, ⟨e₁, e₂⟩, e₃, e₄⟩ := e
      rw [Option.isNone_iff_eq_none] at e₁ e₂ e₃ e₄
      subst e₁ e₂ e₃ e₄
      show PendingCutVal.mk slot gen (p.den (override ρ θ)) tag none none none =
        PendingCutVal.mk slot gen (x.den ρ) tag none none none
      rw [valObls_sound hp p x h all]
    · cases h
  | _, .inl _, .inr _, _, h, _ => by simp only [valObls, reduceCtorEq] at h
  | _, .inr _, .inl _, _, h, _ => by simp only [valObls, reduceCtorEq] at h

/-- Propose bindings for pattern variables at or above `base`. Untrusted. -/
def matchVal (base : Nat) : {t : Ty stdAlgSig} → SVal t → SVal t → Subst → Subst
  | _, .word (.var j), .word e, θ =>
    if base ≤ j ∧ (θ.lookup j).isNone then (j, e) :: θ else θ
  | _, .addr (.var j), .addr e, θ =>
    if base ≤ j ∧ (θ.lookup j).isNone then (j, e) :: θ else θ
  | _, .pair p₁ p₂, .pair x y, θ => matchVal base p₂ y (matchVal base p₁ x θ)
  | _, .inl p, .inl x, θ => matchVal base p x θ
  | _, .inr p, .inr y, θ => matchVal base p y θ
  | _, .cut _ _ _ p _ _, .cut _ _ _ x _ _, θ => matchVal base p x θ
  | _, _, _, θ => θ

inductive SPhi : List (Ty stdAlgSig × SecrecyLabel) → Type where
  | nil : SPhi []
  | cons {ty : Ty stdAlgSig} {sec : SecrecyLabel} {Φ : List (Ty stdAlgSig × SecrecyLabel)}
      (v : SVal ty) (rest : SPhi Φ) : SPhi ((ty, sec) :: Φ)

namespace SPhi

def den (ρ : Val) : {Φ : List (Ty stdAlgSig × SecrecyLabel)} → SPhi Φ → PhiEnv Φ
  | _, .nil => .nil
  | _, .cons v rest => .cons (v.den ρ) (rest.den ρ)

def lookup : {Φ : List (Ty stdAlgSig × SecrecyLabel)} → {ty : Ty stdAlgSig} →
    {sec : SecrecyLabel} → SPhi Φ → PhiVar Φ ty sec → SVal ty
  | _, _, _, .cons v _, .here _ => v
  | _, _, _, .cons _ rest, .there x => rest.lookup x

theorem lookup_den (ρ : Val) : {Φ : List (Ty stdAlgSig × SecrecyLabel)} → {ty : Ty stdAlgSig} →
    {sec : SecrecyLabel} → (sφ : SPhi Φ) → (x : PhiVar Φ ty sec) →
    lookupPhi (sφ.den ρ) x = (sφ.lookup x).den ρ
  | _, _, _, .cons _ _, .here _ => rfl
  | _, _, _, .cons _ rest, .there x => lookup_den ρ rest x

def bounded (n : Nat) : {Φ : List (Ty stdAlgSig × SecrecyLabel)} → SPhi Φ → Bool
  | _, .nil => true
  | _, .cons v rest => v.bounded n && rest.bounded n

theorem den_congr {n : Nat} {ρ ρ' : Val} (h : Agree n ρ ρ') :
    {Φ : List (Ty stdAlgSig × SecrecyLabel)} → (sφ : SPhi Φ) → sφ.bounded n = true →
    sφ.den ρ = sφ.den ρ'
  | _, .nil, _ => rfl
  | _, .cons v rest, hb => by
    simp only [bounded, Bool.and_eq_true] at hb
    simp only [den, SVal.den_congr h v hb.1, den_congr h rest hb.2]

end SPhi

inductive SDelta : List (BindEntry stdAlgSig) → Type where
  | nil : SDelta []
  | cons {e : BindEntry stdAlgSig} {Δ : List (BindEntry stdAlgSig)}
      (v : SVal e.ty) (rest : SDelta Δ) : SDelta (e :: Δ)

theorem splitEntryVal_mk {ty : Ty stdAlgSig} {sec : SecrecyLabel} {g₁ g₂ g : FIPGrade}
    (hNb : g₁.add g₂ ≠ .bot) (hSub : FIPGrade.SubFIP (g₁.add g₂) g) (x : ty.denote) :
    splitEntryVal (ty := ty) (sec := sec) hNb hSub (mkEntryVal g x) =
      (mkEntryVal g₁ x, mkEntryVal g₂ x) := by
  cases g₁ <;> cases g₂ <;> cases g <;>
    first | rfl | exact absurd hSub (by decide) | exact absurd rfl hNb

namespace SDelta

def den (ρ : Val) : {Δ : List (BindEntry stdAlgSig)} → SDelta Δ → DeltaEnv Δ
  | _, .nil => .nil
  | _, .cons (e := e) v rest =>
    .cons (mkEntryVal (ty := e.ty) (sec := e.sec) e.grade (v.den ρ)) (rest.den ρ)

def lookup : {Δ : List (BindEntry stdAlgSig)} → {ty : Ty stdAlgSig} → {sec : SecrecyLabel} →
    SDelta Δ → DeltaVar Δ ty sec → SVal ty
  | _, _, _, .cons v _, .here _ _ _ => v
  | _, _, _, .cons _ rest, .there _ x => rest.lookup x

theorem lookup_den (ρ : Val) : {Δ : List (BindEntry stdAlgSig)} → {ty : Ty stdAlgSig} →
    {sec : SecrecyLabel} → (sδ : SDelta Δ) → (x : DeltaVar Δ ty sec) →
    lookupDelta (sδ.den ρ) x = (sδ.lookup x).den ρ
  | _, _, _, @SDelta.cons ⟨_, g, _⟩ _ v _, .here hLin _ _ => by
    cases g <;> first | rfl | exact absurd hLin (by decide)
  | _, _, _, .cons _ rest, .there _ x => lookup_den ρ rest x

/-- Symbolic values are descriptions, so both sides of a split keep them. -/
def split : {Δ₁ Δ₂ Δ : List (BindEntry stdAlgSig)} → SplitCtx Δ₁ Δ₂ Δ → SDelta Δ →
    SDelta Δ₁ × SDelta Δ₂
  | _, _, _, .nil, .nil => (.nil, .nil)
  | _, _, _, .cons _ _ rest, .cons v r =>
    (.cons v (split rest r).1, .cons v (split rest r).2)

theorem split_den (ρ : Val) : {Δ₁ Δ₂ Δ : List (BindEntry stdAlgSig)} →
    (sp : SplitCtx Δ₁ Δ₂ Δ) → (sδ : SDelta Δ) →
    splitDeltaEnv sp (sδ.den ρ) = ((sδ.split sp).1.den ρ, (sδ.split sp).2.den ρ)
  | _, _, _, .nil, .nil => rfl
  | _, _, _, .cons hNb hSub rest, .cons v r => by
    have ih := split_den ρ rest r
    simp only [den, split, splitDeltaEnv, splitEntryVal_mk, ih]

def bounded (n : Nat) : {Δ : List (BindEntry stdAlgSig)} → SDelta Δ → Bool
  | _, .nil => true
  | _, .cons v rest => v.bounded n && rest.bounded n

theorem den_congr {n : Nat} {ρ ρ' : Val} (h : Agree n ρ ρ') :
    {Δ : List (BindEntry stdAlgSig)} → (sδ : SDelta Δ) → sδ.bounded n = true →
    sδ.den ρ = sδ.den ρ'
  | _, .nil, _ => rfl
  | _, .cons v rest, hb => by
    simp only [bounded, Bool.and_eq_true] at hb
    simp only [den, SVal.den_congr h v hb.1, den_congr h rest hb.2]

end SDelta

/-! ## Symbolic evaluation of pure expressions -/

def SVal.ofWord (w : Nat) (h : w = 64) (e : SWord) : SVal (.word w) := h ▸ SVal.word e

/-- Words, addresses, comparisons, pairs, tags and literal capabilities.
Ring and commitment expressions are refused. -/
def seval : {Φ : List (Ty stdAlgSig × SecrecyLabel)} → {Δ : List (BindEntry stdAlgSig)} →
    {ty : Ty stdAlgSig} → {sec : SecrecyLabel} →
    Expr stdAlgSig Φ Δ ty sec → SPhi Φ → SDelta Δ → Option (SVal ty)
  | _, _, _, _, .litUnit _, _, _ => some .unit
  | _, _, _, _, .litBool b _, _, _ => some (.bool (.lit b))
  | _, _, _, _, .litWord (w := w) v _, _, _ =>
    if h : w = 64 then some (SVal.ofWord w h (.lit (BitVec.cast h v))) else none
  | _, _, _, _, .litAddr a _, _, _ => some (.addr (.lit a))
  | _, _, _, _, .litCap c _, _, _ => some (.cap c)
  | _, _, _, _, .phiVar x _, sφ, _ => some (sφ.lookup x)
  | _, _, _, _, .deltaVar x, _, sδ => some (sδ.lookup x)
  | _, _, _, _, .weakenSec _ e, sφ, sδ => seval e sφ sδ
  | _, _, _, _, .bvBin (w := w) op sp a b, sφ, sδ =>
    if h : w = 64 then
      (seval a sφ (sδ.split sp).1).bind fun x => (seval b sφ (sδ.split sp).2).bind fun y =>
        some (SVal.ofWord w h (SWord.mkBin op x.asWord y.asWord))
    else none
  | _, _, _, _, .bvUlt sp a b, sφ, sδ =>
    (seval a sφ (sδ.split sp).1).bind fun x => (seval b sφ (sδ.split sp).2).bind fun y =>
      some (.bool (SBool.mkUlt x.asWord y.asWord))
  | _, _, _, _, .wordToAddr e, sφ, sδ =>
    (seval e sφ sδ).bind fun x => some (.addr x.asWord)
  | _, _, _, _, .addrOffset off base, sφ, sδ =>
    (seval base sφ sδ).bind fun x => some (.addr (SWord.mkBin .add x.asAddr (.lit off)))
  | _, _, _, _, .pair sp a b, sφ, sδ =>
    (seval a sφ (sδ.split sp).1).bind fun x => (seval b sφ (sδ.split sp).2).bind fun y =>
      some (.pair x y)
  | _, _, _, _, .inl e, sφ, sδ => (seval e sφ sδ).bind fun x => some (.inl x)
  | _, _, _, _, .inr e, sφ, sδ => (seval e sφ sδ).bind fun x => some (.inr x)
  | _, _, _, _, .litAlg .., _, _ => none
  | _, _, _, _, .algNeg .., _, _ => none
  | _, _, _, _, .algScale .., _, _ => none
  | _, _, _, _, .algBin .., _, _ => none
  | _, _, _, _, .readCommitted .., _, _ => none
  | _, _, _, _, .virtLift .., _, _ => none
  | _, _, _, _, .virtPullbackLin .., _, _ => none
  | _, _, _, _, .virtAdd .., _, _ => none
  | _, _, _, _, .virtMul .., _, _ => none
  | _, _, _, _, .forceVirt .., _, _ => none

theorem seval_sound (ρ : Val) : {Φ : List (Ty stdAlgSig × SecrecyLabel)} →
    {Δ : List (BindEntry stdAlgSig)} → {ty : Ty stdAlgSig} → {sec : SecrecyLabel} →
    (e : Expr stdAlgSig Φ Δ ty sec) → (sφ : SPhi Φ) → (sδ : SDelta Δ) → (v : SVal ty) →
    seval e sφ sδ = some v → evalExpr (sφ.den ρ) (sδ.den ρ) e = v.den ρ := by
  intro Φ Δ ty sec e
  induction e with
  | litUnit u => intro sφ sδ v h; cases v; rfl
  | litBool b u =>
    intro sφ sδ v h
    simp only [seval, Option.some.injEq] at h
    subst h
    rfl
  | litWord x u =>
    intro sφ sδ v h
    simp only [seval] at h
    split at h
    · next hw =>
      subst hw
      simp only [Option.some.injEq] at h
      subst h
      rfl
    · cases h
  | litAddr a u =>
    intro sφ sδ v h
    simp only [seval, Option.some.injEq] at h
    subst h
    rfl
  | litCap c u =>
    intro sφ sδ v h
    simp only [seval, Option.some.injEq] at h
    subst h
    rfl
  | phiVar x u =>
    intro sφ sδ v h
    simp only [seval, Option.some.injEq] at h
    subst h
    exact SPhi.lookup_den ρ sφ x
  | deltaVar x =>
    intro sφ sδ v h
    simp only [seval, Option.some.injEq] at h
    subst h
    exact SDelta.lookup_den ρ sδ x
  | weakenSec hLe e ih =>
    intro sφ sδ v h
    simp only [seval] at h
    simp only [evalExpr]
    exact ih sφ sδ v h
  | bvBin op sp a b iha ihb =>
    intro sφ sδ v h
    simp only [seval] at h
    split at h
    · next hw =>
      subst hw
      obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨y, hy, h⟩ := Option.bind_eq_some_iff.mp h
      simp only [Option.some.injEq] at h
      subst h
      simp only [evalExpr, SDelta.split_den, iha _ _ _ hx, ihb _ _ _ hy, SVal.den_word]
      exact (SWord.mkBin_den ρ op x.asWord y.asWord).symm
    · cases h
  | bvUlt sp a b iha ihb =>
    intro sφ sδ v h
    rename_i w _
    simp only [seval] at h
    obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨y, hy, h⟩ := Option.bind_eq_some_iff.mp h
    simp only [Option.some.injEq] at h
    subst h
    cases x
    cases y
    simp only [evalExpr, SDelta.split_den, iha _ _ _ hx, ihb _ _ _ hy]
    exact (SBool.mkUlt_den ρ _ _).symm
  | wordToAddr e ih =>
    intro sφ sδ v h
    simp only [seval] at h
    obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.mp h
    simp only [Option.some.injEq] at h
    subst h
    simp only [evalExpr, ih _ _ _ hx]
    exact SVal.den_word ρ x
  | addrOffset off base ih =>
    intro sφ sδ v h
    simp only [seval] at h
    obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.mp h
    simp only [Option.some.injEq] at h
    subst h
    simp only [evalExpr, ih _ _ _ hx, SVal.den_addr]
    exact (SWord.mkBin_den ρ .add x.asAddr (.lit off)).symm
  | pair sp a b iha ihb =>
    intro sφ sδ v h
    simp only [seval] at h
    obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨y, hy, h⟩ := Option.bind_eq_some_iff.mp h
    simp only [Option.some.injEq] at h
    subst h
    simp only [evalExpr, SDelta.split_den, iha _ _ _ hx, ihb _ _ _ hy]
    rfl
  | inl e ih =>
    intro sφ sδ v h
    simp only [seval] at h
    obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.mp h
    simp only [Option.some.injEq] at h
    subst h
    simp only [evalExpr, ih _ _ _ hx]
    rfl
  | inr e ih =>
    intro sφ sδ v h
    simp only [seval] at h
    obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.mp h
    simp only [Option.some.injEq] at h
    subst h
    simp only [evalExpr, ih _ _ _ hx]
    rfl
  | _ => intro sφ sδ v h; simp only [seval, reduceCtorEq] at h

end Aurora.Lithium.Sym
