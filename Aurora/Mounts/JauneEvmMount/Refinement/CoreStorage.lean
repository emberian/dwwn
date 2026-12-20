module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Mounts.JauneEvmMount.Runtime.StepAndFrame

/-!
A Cancun operand is a single Core word of width 256, including storage keys.
The input context exposes the stack and finite maps as ordinary Core variables.
A newer write shadows an older one even when their keys alias only at run time.
Gas is computed in Core, including both EIP-2200 and EIP-2929 tests.
-/

set_option autoImplicit false
set_option maxRecDepth 4096

public section

namespace Aurora.Mounts.JauneEvmMount.CancunCore

open Aurora.Core.Syntax

abbrev Context (σ : AlgSig) := List (Ty σ × SecrecyLabel)
variable {σ : AlgSig}

abbrev V (Φ : Context σ) := PhiVar Φ (.word 256) .pub
abbrev W (Φ : Context σ) := Expr σ Φ [] (.word 256) .pub
abbrev T (Φ : Context σ) (a : Ty σ) := Term σ Φ [] 0 0 a .pub
abbrev Grow (Φ : Context σ) : Context σ := (.word 256, .pub) :: Φ

variable {Φ : Context σ} {a b : Ty σ}

abbrev top : V (Grow Φ) := .here rfl
abbrev up (x : V Φ) : V (Grow Φ) := .there x
abbrev ref (x : V Φ) : W Φ := .phiVar x .nil
abbrev val (φ : PhiEnv Φ) (x : V Φ) : EvmWord := lookupPhi φ x
abbrev extend (φ : PhiEnv Φ) (v : EvmWord) : PhiEnv (Grow Φ) := .cons v φ
abbrev ret (e : Expr σ Φ [] a .pub) : T Φ a := .ret (Nat.le_refl _) e
abbrev fee (n : Nat) : T Φ (.word 64) := ret (.litWord (BitVec.ofNat 64 n) .nil)

@[expose] def Runs (φ : PhiEnv Φ) (st : MachineState)
    (t : T Φ a) (x : a.denote) (st' : MachineState) : Prop :=
  (evalSem φ .nil st t).1 = .ok x st'

theorem Runs.bind {φ : PhiEnv Φ} {st mid fin : MachineState}
    {t : T Φ a} {k : T ((a,.pub)::Φ) b} {x : a.denote} {y : b.denote}
    (h : Runs φ st t x mid) (hk : Runs (.cons (ty := a) (sec := .pub) x φ) mid k y fin) :
    Runs φ st (.letPhi .nil t k) y fin := by
  unfold Runs at *
  simp only [evalSem, splitDeltaEnv]
  cases he : evalSem φ .nil st t with
  | mk o obs =>
    rw [he] at h
    change o = _ at h
    subst o
    exact hk

/-- Newest first. The same layout describes input names, SSA temporaries and
the decoded output. The original map remains unchanged across writes. -/
structure Rows (α : Type) where
  stack : List α
  slots : List (α × α)
  orig  : List (α × α)
  warm  : List α

@[expose] def Rows.map {α β : Type} (f : α → β) (r : Rows α) : Rows β :=
  ⟨r.stack.map f, r.slots.map (Prod.map f f), r.orig.map (Prod.map f f), r.warm.map f⟩

@[expose] def readSlots : List (EvmWord × EvmWord) → EvmWord → EvmWord
  | [], _ => 0#256
  | (k,v)::xs, q => if q.toNat == k.toNat then v else readSlots xs q

@[expose] def warmed : List EvmWord → EvmWord → Bool
  | [], _ => false
  | k::ks, q => if q.toNat == k.toNat then true else warmed ks q

private theorem sameKey (x y : EvmWord) : (x.toNat == y.toNat) = (x == y) := by
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, BitVec.toNat_inj]

theorem readSlots_cons (xs : List (EvmWord × EvmWord)) (k v : EvmWord) :
    readSlots ((k,v)::xs) = storageSet (readSlots xs) k v := by
  funext q
  rw [readSlots, sameKey]
  rfl

theorem warmed_cons (xs : List EvmWord) (k : EvmWord) :
    warmed (k::xs) = warmSlotAdd (warmed xs) k := by
  funext q
  rw [warmed, sameKey]
  rfl

theorem val_up (φ : PhiEnv Φ) (v : EvmWord) (x : V Φ) :
    val (extend φ v) (up x) = val φ x := rfl

theorem val_map_up (φ : PhiEnv Φ) (v : EvmWord) (xs : List (V Φ)) :
    (xs.map up).map (val (extend φ v)) = xs.map (val φ) := by
  rw [List.map_map]; rfl

theorem slots_up (φ : PhiEnv Φ) (v : EvmWord) (xs : List (V Φ × V Φ)) :
    (xs.map (Prod.map up up)).map (Prod.map (val (extend φ v)) (val (extend φ v))) =
    xs.map (Prod.map (val φ) (val φ)) := by
  rw [List.map_map]; rfl

/-- A single comparison against the modular difference, so the miss
continuation occurs just once per row. -/
@[expose] def ifEq (x y : W Φ) (yes no : T Φ a) : T Φ a :=
  .gammaMux .nil (.bvUlt .nil (.litWord 0#256 .nil) (.bvBin .sub .nil x y)) no yes

private theorem diff (x y : EvmWord) :
    (0#256).ult (x - y) = !(x == y) := by
  apply Bool.eq_iff_iff.mpr
  rw [BitVec.ult_iff_toNat_lt, BitVec.toNat_zero, Nat.pos_iff_ne_zero,
    Bool.not_eq_true', beq_eq_false_iff_ne]
  constructor
  · intro h he
    exact h (by rw [he, BitVec.sub_self]; rfl)
  · intro h he
    have hz : x - y = 0#256 := BitVec.eq_of_toNat_eq he
    exact h (by rw [← BitVec.sub_add_cancel x y, hz, BitVec.zero_add])

theorem runs_ifEq (φ : PhiEnv Φ) (st : MachineState) (x y : W Φ) (yes no : T Φ a)
    (v : a.denote) :
    Runs φ st (ifEq x y yes no) v st ↔
    Runs φ st (if BEq.beq (α := EvmWord) (evalExpr φ .nil x) (evalExpr φ .nil y) then yes else no) v st := by
  unfold Runs ifEq
  simp only [evalSem, splitDeltaEnv, evalExpr, evalBvBin]
  erw [diff (evalExpr φ .nil x) (evalExpr φ .nil y)]
  cases BEq.beq (α := EvmWord) (evalExpr φ .nil x) (evalExpr φ .nil y) <;> rfl

@[expose] def lookup (key : V Φ) : List (V Φ × V Φ) → T Φ (.word 256)
  | [] => ret (.litWord 0#256 .nil)
  | (k,v)::xs => ifEq (ref key) (ref k) (ret (ref v)) (lookup key xs)

theorem lookup_runs (φ : PhiEnv Φ) (st : MachineState) (key : V Φ)
    (xs : List (V Φ × V Φ)) :
    Runs φ st (lookup key xs)
      (readSlots (xs.map (Prod.map (val φ) (val φ))) (val φ key)) st := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨k,v⟩
    erw [lookup, runs_ifEq]
    rw [List.map_cons, readSlots_cons]
    change Runs φ st (if val φ key == val φ k then ret (ref v) else lookup key xs)
      (storageSet (readSlots (xs.map (Prod.map (val φ) (val φ)))) (val φ k) (val φ v) (val φ key)) st
    unfold storageSet
    split
    · rfl
    · exact ih

@[expose] def ifWarm (key : V Φ) (yes no : T Φ a) : List (V Φ) → T Φ a
  | [] => no
  | k::ks => ifEq (ref key) (ref k) yes (ifWarm key yes no ks)

theorem runs_ifWarm (φ : PhiEnv Φ) (st : MachineState) (key : V Φ)
    (yes no : T Φ a) (ks : List (V Φ)) (v : a.denote) :
    Runs φ st (ifWarm key yes no ks) v st ↔
    Runs φ st (if warmed (ks.map (val φ)) (val φ key) then yes else no) v st := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    rw [ifWarm, runs_ifEq]
    rw [List.map_cons, warmed_cons]
    change Runs φ st (if val φ key == val φ k then _ else _) v st ↔
      Runs φ st (if warmSlotAdd (warmed (ks.map (val φ))) (val φ k) (val φ key) then yes else no) v st
    unfold warmSlotAdd
    split
    · rfl
    · exact ih

@[expose] def loadFee (key : V Φ) (warm : List (V Φ)) : T Φ (.word 64) :=
  ifWarm key (fee gasWarmStorageRead) (fee gasColdSload) warm

theorem loadFee_runs (φ : PhiEnv Φ) (st : MachineState) (key : V Φ) (warm : List (V Φ)) :
    Runs φ st (loadFee key warm)
      (BitVec.ofNat 64 (sloadGas (warmed (warm.map (val φ)) (val φ key)))) st := by
  erw [loadFee, runs_ifWarm]
  cases warmed (warm.map (val φ)) (val φ key) <;> rfl

@[expose] def writeFee (orig cur newVal : V Φ) (cold : Nat) : T Φ (.word 64) :=
  let small := fee (cold + gasWarmStorageRead) (Φ := Φ)
  ifEq (ref orig) (ref cur) (ifEq (ref cur) (ref newVal) small
    (ifEq (ref orig) (.litWord 0#256 .nil)
      (fee (cold + gasSstoreSet)) (fee (cold + gasSstoreBerlinReset)))) small

theorem writeFee_runs (φ : PhiEnv Φ) (st : MachineState) (a b c : V Φ) (warm : Bool) :
    Runs φ st (writeFee a b c (if warm then 0 else gasColdSload))
      (BitVec.ofNat 64 (sstoreGas warm (val φ a) (val φ b) (val φ c))) st := by
  unfold writeFee sstoreGas
  erw [runs_ifEq]
  change Runs φ st (if val φ a == val φ b then _ else _) _ _
  cases hab : val φ a == val φ b
  · rfl
  · simp only [↓reduceIte, Bool.true_and]
    erw [runs_ifEq]
    change Runs φ st (if val φ b == val φ c then _ else _) _ _
    rw [bne]
    cases hbc : val φ b == val φ c
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false]
      erw [runs_ifEq]
      change Runs φ st (if val φ a == 0#256 then _ else _) _ _
      cases val φ a == 0#256 <;> rfl
    · rfl

/-- Bind both reads before computing the charge. Shadowing a key in the
current map must leave the transaction's original value available. -/
@[expose] def storeFee (key newVal : V Φ) (r : Rows (V Φ)) : T Φ (.word 64) :=
  .letPhi .nil (lookup key r.orig) <|
  .letPhi .nil (lookup (up key) (r.slots.map (Prod.map up up))) <|
    ifWarm (up (up key))
      (writeFee (up top) top (up (up newVal)) 0)
      (writeFee (up top) top (up (up newVal)) gasColdSload)
      (r.warm.map up |>.map up)

theorem storeFee_runs (φ : PhiEnv Φ) (st : MachineState) (key newVal : V Φ) (r : Rows (V Φ)) :
    let m := r.map (val φ)
    Runs φ st (storeFee key newVal r) (BitVec.ofNat 64
      (sstoreGas (warmed m.warm (val φ key))
        (readSlots m.orig (val φ key)) (readSlots m.slots (val φ key)) (val φ newVal))) st := by
  let m := r.map (val φ)
  let orig := readSlots m.orig (val φ key)
  let cur := readSlots m.slots (val φ key)
  have hr := lookup_runs (extend φ orig) st (up key) (r.slots.map (Prod.map up up))
  rw [slots_up] at hr
  refine (lookup_runs φ st key r.orig).bind (hr.bind ?_)
  change Runs (extend (extend φ orig) cur) st (ifWarm _ _ _ _) _ _
  erw [runs_ifWarm, val_map_up, val_map_up, val_up, val_up]
  change Runs (a := .word 64) (extend (extend φ orig) cur) st (if warmed m.warm (val φ key) then _ else _)
    (BitVec.ofNat 64 (sstoreGas (warmed m.warm (val φ key)) orig cur (val φ newVal))) st
  cases warmed m.warm (val φ key)
  · exact writeFee_runs (extend (extend φ orig) cur) st (up top) top (up (up newVal)) false
  · exact writeFee_runs (extend (extend φ orig) cur) st (up top) top (up (up newVal)) true

end Aurora.Mounts.JauneEvmMount.CancunCore
