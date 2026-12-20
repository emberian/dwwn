module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Target.EvmStackSched

set_option autoImplicit false
public section
namespace Aurora.Target.ChainPackage

open Aurora.Core.Syntax Aurora.Target.Receiver
open Aurora.Target.JauneEvm

theorem u64_lt_p (x : UInt64) : x.toNat < p251 :=
  Nat.lt_trans x.toNat_lt (by decide)

/-- Canonical residue interpretation of the scheduler's Nat coefficients. -/
@[expose] def p251Alg : ReceiverAlg Nat Nat where
  zero := 0
  ofConst k := k % p251
  add x y := (x + y) % p251
  sub x y := (x + (p251 - y)) % p251
  mul x y := (x * y) % p251
  neg x := (p251 - x) % p251
  scale k x := ((k % p251) * x) % p251
  isZero x := decide (x = 0)

@[expose] def residues (xs : List Nat) := xs.map (· % p251)

private theorem get_residue (xs : List Nat) (i : Nat) :
    algTapeGet p251Alg (residues xs) i = p251TapeGet xs i := by
  unfold residues algTapeGet p251TapeGet
  rw [List.getElem?_map]
  cases xs[i]? <;> rfl

private theorem step_residue (inputs tape : List Nat) (ok : Bool) (op : VOp Nat) :
    evalVOpAlg p251Alg (residues inputs) (residues tape, ok) op =
      Prod.map residues id (evalVOpModP251 inputs (tape, ok) op) := by
  cases op <;> simp only [evalVOpAlg, evalVOpModP251, get_residue, Prod.map, id_eq]
    <;> simp only [p251Alg, residues, List.map_append, List.map_cons, List.map_nil,
      Nat.mod_mod, Nat.mod_eq_of_lt (p251TapeGet_lt_p251 _ _)]

theorem p251Alg_agrees (inputs : List Nat) (ops : List (VOp Nat)) :
    evalVProgAlg p251Alg (residues inputs) ops =
      Prod.map residues id (evalVProgModP251 inputs ops) := by
  suffices h : ∀ t : List Nat × Bool,
      ops.foldl (evalVOpAlg p251Alg (residues inputs)) (Prod.map residues id t) =
        Prod.map residues id (ops.foldl (evalVOpModP251 inputs) t) from h ([], true)
  induction ops with
  | nil => intro; rfl
  | cons op ops ih =>
    rintro ⟨tape, ok⟩
    rw [List.foldl_cons, List.foldl_cons, Prod.map, id_eq, step_residue, ih]

end Aurora.Target.ChainPackage
end
