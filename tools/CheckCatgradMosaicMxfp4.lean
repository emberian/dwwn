/-
Released under the GNU Affero General Public License v3.0 (AGPL-3.0).
-/
import Aurora.Exec.CatgradMosaicMxfp4
/-!
A closed application of the completeness theorem. The two kernel
reductions execute both SSA schedules on all 32 lanes. Keep this
expensive regression separate from the library and timed verifier.
-/
namespace Aurora.Exec.CatgradMosaicMxfp4.Fixture

set_option autoImplicit false
set_option maxRecDepth 4096
set_option exponentiation.threshold 576

private theorem first_run : (compute req weight 3).isSome = true := by decide +kernel

private theorem second_run : (compute req weight 11).isSome = true := by decide +kernel

/-- Every salt source gives an accepting proof of the two selected rows. -/
theorem accepts (salts : Scaled384.SaltSource) :
    verify req (modelTree req weight).root coins (prove req weight coins salts) = true := by
  apply verify_complete _ _ _ _ (by decide) route_checked.1 _ table_dimensions.2.2.2.2.2
    (by decide) (by decide)
  intro i hi
  have h : i.val ∈ [3, 11] := route_checked.2.1 ▸ List.mem_map_of_mem (f := Fin.val) hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h
  · rw [h]; exact first_run
  · rw [h]; exact second_run

end Aurora.Exec.CatgradMosaicMxfp4.Fixture
