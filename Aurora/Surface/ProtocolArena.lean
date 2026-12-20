module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.ArenaDecoder

/-! # Calling open protocols from an arena

The fast word decoder uses a compact executable fragment. For public
protocols the standard scoped decoder preserves the entire derivation,
including the external parameter types, grades, phases, effects and traces.
The caller supplies a decoding budget separately from the machine meter.
-/

@[expose] public section
namespace Aurora.Surface.Core
open Aurora.Core Aurora.Core.Syntax Aurora.Core.ABT Aurora.Core.ArenaDecoder

variable {Φ : List (Ty stdAlgSig × SecrecyLabel)} {i j : Nat} {a : Ty stdAlgSig}

def publicScope (_ : Term stdAlgSig Φ [] i j a .pub) : Scope stdAlgSig :=
  ⟨Φ, [], i, j, a, .pub⟩

/-- Export a public surface derivation. The returned object contains
only a resident graph and its root index. -/
def quotePublicTerm (t : Term stdAlgSig Φ [] i j a .pub) (arena : HomoiconicArena := .empty) :
    Option (HomoiconicArena × Nat) :=
  if checkAdmit (publicScope t) t then quoteBody (publicScope t) t arena else none

theorem quotePublicTerm_total (t : Term stdAlgSig Φ [] i j a .pub)
    (ok : Admit (publicScope t) t) (room : Fits .empty (publicScope t) t) :
    ∃ arena idx, quotePublicTerm t = some (arena,idx) := by
  obtain ⟨b,h,ins,_⟩ := quoteBody_total (publicScope t) t .empty HomoiconicArena.empty_valid room
  exact ⟨b,h.val,by rw [quotePublicTerm, ite_eq_left ((checkAdmit_iff _ _).mpr ok), ins]⟩

theorem quotePublicTerm_sound {t : Term stdAlgSig Φ [] i j a .pub}
    {base arena : HomoiconicArena} {idx : Nat}
    (ok : quotePublicTerm t base = some (arena,idx)) :
    arena.Valid ∧ ∃ h : RefIn arena, h.val = idx ∧
      ∀ (φ : PhiEnv Φ) (st : MachineState) (budget : Nat),
        nodeCount24 (quoteTree (publicScope t) t).val ≤ budget →
        runPublic arena h (publicScope t) budget φ .nil st = some (evalSem φ .nil st t) := by
  unfold quotePublicTerm at ok
  split at ok
  · rename_i admitted
    obtain ⟨v,_,lt,rep⟩ := quoteBody_sound ok
    refine ⟨v,⟨idx,lt⟩,rfl,?_⟩
    intro φ st budget enough
    exact (runPublic_iff _ _ _ _ _ _ _ _).mpr
      ⟨rfl,t,rep,(checkAdmit_iff _ _).mp admitted,enough,rfl⟩
  · contradiction

end Aurora.Surface.Core
end
