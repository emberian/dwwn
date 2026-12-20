module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.OpenHypergraph.Net

/-! # Compiling exact natural-number constraints into open word circuits

Each row takes three data ports, computes an addition and an XOR, and exposes
a zero residual. Bounds use saturating subtraction for the slack witness.
The compiler picks a width that covers both sides including the carry.
The same rows drive the executable Term and the segmented CSR edge list. -/

public section

namespace Aurora.Lithium.ZkCircuit

open Aurora.Core Aurora.Core.Syntax Aurora.Core.OpenHypergraph

structure Row where
  left : Nat
  slack : Nat
  right : Nat
  deriving Repr, DecidableEq

@[expose] def eqRow (x y : Nat) : Row := ⟨x, 0, y⟩
@[expose] def leRow (x y : Nat) : Row := ⟨x, y - x, y⟩
@[expose] def requireRow (b : Bool) : Row := eqRow (if b then 1 else 0) 1
@[expose] def Row.Valid (r : Row) : Prop := r.left + r.slack = r.right

@[simp] theorem eqRow_valid (x y : Nat) : (eqRow x y).Valid ↔ x = y := Iff.rfl

@[simp] theorem leRow_valid (x y : Nat) : (leRow x y).Valid ↔ x ≤ y := by
  change x + (y - x) = y ↔ _
  omega

@[simp] theorem requireRow_valid (b : Bool) : (requireRow b).Valid ↔ b = true := by
  cases b <;> simp [requireRow]

@[expose] def Valid (rows : List Row) : Prop := ∀ r ∈ rows, r.Valid

@[simp] theorem valid_nil : Valid [] := by simp [Valid]
@[simp] theorem valid_cons (r : Row) (rs : List Row) :
    Valid (r :: rs) ↔ r.Valid ∧ Valid rs := by simp [Valid]
@[simp] theorem valid_append (xs ys : List Row) :
    Valid (xs ++ ys) ↔ Valid xs ∧ Valid ys := by simp [Valid, or_imp, forall_and]

@[expose] def Row.width (r : Row) : Nat := (max (r.left + r.slack) r.right).log2 + 1

@[expose] def Row.residual (r : Row) : BitVec r.width :=
  (BitVec.ofNat r.width r.left + BitVec.ofNat r.width r.slack) ^^^
    BitVec.ofNat r.width r.right

theorem Row.residual_zero_iff (r : Row) : r.residual = 0#(r.width) ↔ r.Valid := by
  have fits : max (r.left + r.slack) r.right < 2 ^ r.width := Nat.lt_log2_self
  rw [residual, BitVec.xor_eq_zero_iff, BitVec.ofNat_add_ofNat]
  constructor
  · intro h
    have hn := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) fits),
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) fits)] at hn
    exact hn
  · intro h
    exact congrArg (BitVec.ofNat r.width) h

abbrev Ports := List (Ty stdAlgSig × SecrecyLabel)
abbrev Program (Φ : Ports) := Term stdAlgSig Φ [] 0 0 .bool .pub

@[expose] def ports : List Row → Ports
  | [] => []
  | r :: rs => (.word r.width, .pub) :: (.word r.width, .pub) ::
      (.word r.width, .pub) :: ports rs

@[expose] def serialize : (rs : List Row) → PhiEnv (ports rs)
  | [] => .nil
  | r :: rs =>
    .cons (ty := .word r.width) (sec := .pub) (BitVec.ofNat r.width r.left)
      (.cons (ty := .word r.width) (sec := .pub) (BitVec.ofNat r.width r.slack)
        (.cons (ty := .word r.width) (sec := .pub) (BitVec.ofNat r.width r.right)
          (serialize rs)))

abbrev Wiring (rs : List Row) (Φ : Ports) :=
  ∀ {w : Nat}, PhiVar (ports rs) (.word w) .pub → PhiVar Φ (.word w) .pub

variable {Φ : Ports} {r : Row} {rs : List Row}

@[expose] def skipRow (f : Wiring (r :: rs) Φ) : Wiring rs Φ :=
  fun v => f (.there (.there (.there v)))

@[expose] def gate (f : Wiring (r :: rs) Φ) : Expr stdAlgSig Φ [] .bool .pub :=
  .bvUlt .nil
    (.bvBin .bitXor .nil
      (.bvBin .add .nil
        (.phiVar (f (.here rfl)) .nil)
        (.phiVar (f (.there (.here rfl))) .nil))
      (.phiVar (f (.there (.there (.here rfl)))) .nil))
    (.litWord (1#(r.width)) .nil)

@[expose] def compileAt : (rows : List Row) → Wiring rows Φ → Program Φ
  | [], _ => .ret (Nat.le_refl _) (.litBool true .nil)
  | _ :: tail, f =>
    .gammaMux .nil (gate f) (compileAt tail (skipRow f))
      (.ret (Nat.le_refl _) (.litBool false .nil))

@[expose] def compile (rows : List Row) : Program (ports rows) :=
  compileAt rows (fun v => v)

@[expose] def Connected (φ : PhiEnv Φ) (f : Wiring rs Φ) : Prop :=
  ∀ {w : Nat} (v : PhiVar (ports rs) (.word w) .pub), lookupPhi φ (f v) = lookupPhi (serialize rs) v

theorem serialize_connected (rows : List Row) :
    Connected (rs := rows) (serialize rows) (fun v => v) :=
  fun _ => rfl

/-- The second gate reads its three ports past the first row. -/
theorem offset_wiring_witness :
    let a : Row := ⟨2, 3, 5⟩
    let b : Row := ⟨1000, 24, 1024⟩
    Connected (rs := [b]) (serialize [a, b])
      (skipRow (r := a) (rs := [b]) (fun v => v)) :=
  fun _ => rfl

theorem gate_iff (φ : PhiEnv Φ) (f : Wiring (r :: rs) Φ) (h : Connected φ f) :
    evalExpr φ .nil (gate f) = true ↔ r.Valid := by
  simp only [gate, evalExpr]
  erw [h (w := r.width) (.here rfl), h (w := r.width) (.there (.here rfl)),
    h (w := r.width) (.there (.there (.here rfl)))]
  try erw [evalBvBin_bitXor]
  change r.residual.ult (1#(r.width)) = true ↔ _
  rw [BitVec.ult_iff_lt, BitVec.lt_one_iff (show 0 < r.width from Nat.succ_pos _)]
  exact r.residual_zero_iff

theorem compileAt_iff (rows : List Row) (φ : PhiEnv Φ) (f : Wiring rows Φ)
    (h : Connected φ f) (st : MachineState) :
    (evalSem φ .nil st (compileAt rows f)).1 = .ok true st ↔ Valid rows := by
  induction rows with
  | nil => exact iff_of_true rfl valid_nil
  | cons x xs ih =>
    have hs : Connected φ (skipRow f) := fun v => h (.there (.there (.there v)))
    have hg := gate_iff φ f h
    rw [valid_cons, ← hg, compileAt]
    cases he : evalExpr φ .nil (gate f) with
    | false =>
      simp only [evalSem, splitDeltaEnv, he, evalExpr]
      constructor
      · intro bad; cases bad
      · intro bad; cases bad.1
    | true =>
      simp only [evalSem, splitDeltaEnv, he, ↓reduceIte]
      exact (ih (skipRow f) hs).trans ⟨fun v => ⟨rfl, v⟩, And.right⟩

theorem compileAt_pure (rows : List Row) (φ : PhiEnv Φ) (f : Wiring rows Φ)
    (st : MachineState) : ∃ v : Bool, (evalSem φ .nil st (compileAt rows f)).1 = .ok v st := by
  induction rows with
  | nil => exact ⟨true, rfl⟩
  | cons x xs ih =>
    rw [compileAt]
    cases he : evalExpr φ .nil (gate f) with
    | false =>
      refine ⟨false, ?_⟩
      simp only [evalSem, splitDeltaEnv, he, evalExpr]
      rfl
    | true =>
      simp only [evalSem, splitDeltaEnv, he, ↓reduceIte]
      exact ih (skipRow f)

theorem evalSem_iff (rows : List Row) (st : MachineState) :
    (evalSem (serialize rows) .nil st (compile rows)).1 = .ok true st ↔ Valid rows :=
  compileAt_iff rows (serialize rows) (fun v => v) (serialize_connected rows) st

/-- Three external inputs per row. Each residual is a public output of the net.
Both internal wires have exactly one producer. -/
@[expose] def netAt : List Row → Nat → HNet stdAlgSig
  | [], _ => ⟨[], [], [], [], []⟩
  | r :: tail, i =>
    let n := netAt tail (i + 5)
    { wires := List.replicate 5 ⟨.word r.width, .linExact, .pub⟩ ++ n.wires
      edges := ⟨.bvPrim r.width .add, [i, i+1], [i+3]⟩ ::
               ⟨.bvPrim r.width .bitXor, [i+3, i+2], [i+4]⟩ :: n.edges
      inputs := i :: (i+1) :: (i+2) :: n.inputs
      padInputs := []
      outputs := (i+4) :: n.outputs }

@[expose] def net (rs : List Row) : HNet stdAlgSig := netAt rs 0
@[expose] def csr (rs : List Row) : HHg stdAlgSig := toHg (net rs)

theorem csr_preserves_net (rows : List Row) : ofHg (csr rows) = some (net rows) :=
  ofHg_toHg _

theorem evalSem_iff_zero_residuals (rows : List Row) (st : MachineState) :
    (evalSem (serialize rows) .nil st (compile rows)).1 = .ok true st ↔
      ∀ r ∈ rows, r.residual = 0#(r.width) := by
  simp only [evalSem_iff, Valid, Row.residual_zero_iff]

end Aurora.Lithium.ZkCircuit
end
