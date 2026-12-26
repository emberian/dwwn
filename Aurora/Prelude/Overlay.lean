module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Std.Data.TreeMap.Lemmas

/-! # Finite overlays on total functions

Machine states hold their memories and stores as total functions, so a run of
writes builds a chain of closures and every read walks it. An overlay keeps the
written entries in an ordered map over the original function. `view_refresh`
turns any later function back into a flat view, given the keys on which it may
differ from the current one. -/

set_option autoImplicit false
public section
namespace Aurora.Prelude

open Std

/-- The entries written so far, over an unchanged base function. -/
abbrev Overlay (κ α : Type) [Ord κ] := TreeMap κ α

namespace Overlay
variable {κ α : Type} [Ord κ]

/-- Read the overlay first. The base is consulted only for an unwritten key. -/
@[expose] def view (m : Overlay κ α) (base : κ → α) : κ → α := fun k =>
  match m[k]? with
  | some v => v
  | none => base k

/-- Store the current values of `f` at the given keys. -/
@[expose] def refresh (m : Overlay κ α) (f : κ → α) (keys : List κ) : Overlay κ α :=
  keys.foldl (fun m k => m.insert k (f k)) m

variable [TransOrd κ] [LawfulEqOrd κ]

omit [LawfulEqOrd κ] in
theorem view_empty (base : κ → α) : view (∅ : TreeMap κ α) base = base := by
  funext k
  rw [view, TreeMap.getElem?_emptyc]

theorem view_insert [DecidableEq κ] (m : Overlay κ α) (base : κ → α) (k : κ) (v : α) :
    view (m.insert k v) base = fun q => if q = k then v else view m base q := by
  funext q
  rw [view, TreeMap.getElem?_insert]
  by_cases h : q = k
  · rw [ite_eq_left (LawfulEqOrd.compare_eq_iff_eq.mpr h.symm), ite_eq_left h]
  · rw [ite_eq_right (fun e => h (LawfulEqOrd.compare_eq_iff_eq.mp e).symm), ite_eq_right h, view]

theorem view_refresh [DecidableEq κ] (base f : κ → α) (keys : List κ) (m : Overlay κ α)
    (h : ∀ q, q ∉ keys → f q = view m base q) : view (refresh m f keys) base = f := by
  induction keys generalizing m with
  | nil => exact funext fun q => (h q List.not_mem_nil).symm
  | cons k keys ih =>
    refine ih _ fun q hq => ?_
    rw [view_insert]
    dsimp only
    by_cases e : q = k
    · rw [ite_eq_left e, e]
    · rw [ite_eq_right e]
      exact h q fun hm => (List.mem_cons.mp hm).elim e hq

end Overlay
end Aurora.Prelude
end
