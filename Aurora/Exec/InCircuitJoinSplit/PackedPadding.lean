module
/-
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Exec.InCircuitJoinSplit.PackedCall
import all Aurora.Exec.InCircuitJoinSplit.PackedCall
import all Aurora.Exec.InCircuitJoinSplit.Footprint

/-!
# Canonical final cells of packed permutation records

The bit reduction reads exactly fifty lanes. Its final symbol contains
output lanes 23 and 24 followed by an unused limb. Rebuilding that symbol
from two checked 64-bit words forces the unused limb to zero, so extraction
can recover the complete packed record.
-/

set_option autoImplicit false
public section
namespace Aurora.Exec.InCircuitJoinSplit.AuthenticatedPacked

open Aurora.Prelude Aurora.Exec.FieldsSoA Aurora.Exec.Circuit384
open Aurora.Exec.PrivateWorkloads Aurora.Proof.ProvableCircuit
open Aurora.Exec.KeccakGkr384 (port pack GoodBatch bankRecords bankRecords_get)
open Footprint

@[expose] def padRow (u j : Nat) : GateRow W :=
  eqRow (affWire (768+17*j+16))
    (triple (affWire (u+2*j)) (affWire (u+(2*j+1))) affZero)

@[expose] def padRows (p u : Nat) : Rows :=
  List.ofFn fun j : Fin (2^p) => padRow u j.val

@[expose] def padData (xs : List KState) : Array W :=
  Array.ofFn fun i : Fin (2*xs.length) =>
    let x := xs[i.val/2]'(by omega)
    laneWord (port x (keccakF1600 x) (48+i.val%2))

theorem padData_size (xs : List KState) : (padData xs).size = 2*xs.length := Array.size_ofFn

theorem padData_low (xs : List KState) : ∀ a ∈ padData xs, ∃ x, a = laneWord x := by
  intro a ha
  obtain ⟨i,hi,rfl⟩ := Array.mem_iff_getElem.mp ha
  simp only [padData, Array.getElem_ofFn]
  exact ⟨_,rfl⟩

private theorem padRow_iff {pub w : Array W} {u j : Nat} {x y : UInt64}
    (hx : w[u+2*j]?.getD gf192Zero = laneWord x)
    (hy : w[u+(2*j+1)]?.getD gf192Zero = laneWord y) :
    rowHolds (padRow u j) pub w ↔ w[768+17*j+16]?.getD gf192Zero = ⟨x,y,0⟩ := by
  have hz : evalAff affZero pub w = laneWord 0 := rfl
  rw [padRow, eqRow_iff, evalAff_wire, triple_eval ((evalAff_wire _ pub w).trans hx)
    ((evalAff_wire _ pub w).trans hy) hz]

private theorem pad_get (xs : List KState) (j k : Nat) (hj : j < xs.length) (hk : k < 2) :
    (padData xs)[2*j+k]?.getD gf192Zero =
      laneWord (port xs[j] (keccakF1600 xs[j]) (48+k)) := by
  rw [padData, Array.getElem?_ofFn, dite_eq_left (by omega), Option.getD_some]
  simp only [show (2*j+k)/2 = j by omega, show (2*j+k)%2 = k by omega]

theorem pad_complete {p u : Nat} {pub w : Array W} {xs : List KState} (len : xs.length = 2^p)
    (seg : Segment w 768 (packedPorts xs)) (aux : Segment w u (padData xs)) :
    Holds pub w (padRows p u) := by
  intro g hg
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hg
  have hj : j.val < xs.length := by rw [len]; exact j.isLt
  have part (k : Nat) (hk : k < 2) :=
    (aux (2*j.val+k) (by rw [padData_size]; omega)).trans (pad_get xs j.val k hj hk)
  apply (padRow_iff (pub := pub) (u := u) (j := j.val) (part 0 (by decide)) (part 1 (by decide))).mpr
  rw [Nat.add_assoc 768, seg _ (by rw [packedPorts_size]; omega),
    packedPorts_get _ _ _ hj (by decide), pack, Array.getElem?_ofFn, dite_eq_left (by decide)]
  rfl

theorem pad_sound {p u : Nat} {pub w : Array W} (ok : Holds pub w (padRows p u))
    (low : Low w u (2*2^p)) (good : GoodBatch (bankRecords p 768 w)) :
    Perms w 768 (2^p) := by
  intro i hi
  obtain ⟨j,rfl⟩ := cubeIndex_surjective i hi
  refine ⟨good j,?_⟩
  obtain ⟨x,hx⟩ := low (2*cubeIndex j) (by omega)
  obtain ⟨y,hy⟩ := low (2*cubeIndex j+1) (by omega)
  have h := (padRow_iff (pub := pub) hx hy).mp (ok _ (List.mem_ofFn.mpr ⟨⟨cubeIndex j,hi⟩,rfl⟩))
  change ((bankRecords p 768 w j)[16]?.getD gf192Zero).w2 = 0
  rw [bankRecords_get _ _ _ _ (by decide), h]

theorem pad_bound {p u n : Nat} (hb : 768+17*2^p ≤ n) (hu : u+2*2^p ≤ n) :
    Footprint.Bound n (2^p) (27*2^p) (padRows p u) := by
  apply Bound.of_rows (m := 27) List.length_ofFn
  intro g hg
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hg
  have cell := wire (show 768+17*j.val+16 < n by omega)
  have x := wire (show u+2*j.val < n by omega)
  have y := wire (show u+(2*j.val+1) < n by omega)
  exact fit (cell.add (x.add ((y.scale ⟨0,1,0⟩).add ((zero n).scale ⟨0,0,1⟩)))) (one n) (zero n)

end Aurora.Exec.InCircuitJoinSplit.AuthenticatedPacked
end
