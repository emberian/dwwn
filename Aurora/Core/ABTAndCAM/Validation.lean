module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.ABTAndCAM.Digest
public import Aurora.Core.ABTAndCAM.Radix

public section
namespace Aurora.Core.ABT
open Aurora.Prelude

/-- A sparse radix table keyed by the entire 40-bit summary hash. Each
collision chain contains arena positions, newest first. -/
abbrev CamBuckets := NatIndex (List Nat)

namespace CamBuckets

@[expose] def addSlot (b : CamBuckets) (key : UInt64) (i : Nat) : CamBuckets :=
  b.insert key.toNat (i :: b[key.toNat]?.getD [])

/-- Reconstruct the canonical index for external validation only. Interning
uses one incremental update and never runs this fold. -/
@[expose] def rebuild (ss : Array CamSummary64v2) : CamBuckets :=
  ss.toList.zipIdx.foldl (fun b p => addSlot b p.1.hash40 p.2) ∅

theorem rebuild_push (ss : Array CamSummary64v2) (s : CamSummary64v2) :
    rebuild (ss.push s) = addSlot (rebuild ss) s.hash40 ss.size := by
  simp [rebuild, List.zipIdx_append]

private theorem fold_contains (s : CamSummary64v2) (i : Nat)
    (xs : List (CamSummary64v2 × Nat)) (b : CamBuckets)
    (h : i ∈ b[s.hash40.toNat]?.getD [] ∨ (s,i) ∈ xs) :
    i ∈ (xs.foldl (fun m p => addSlot m p.1.hash40 p.2) b)[s.hash40.toNat]?.getD [] := by
  induction xs generalizing b with
  | nil => simpa using h
  | cons p ps ih =>
    rw [List.foldl_cons]
    apply ih
    rw [List.mem_cons] at h
    rcases h with old | eq | rest
    · left
      rw [addSlot, NatIndex.getElem?_insert]
      split
      · rename_i same
        simp [beq_iff_eq.mp same, old]
      · exact old
    · subst p
      left
      simp [addSlot]
    · exact .inr rest

theorem contains_slot {ss : Array CamSummary64v2} {i : Nat} {s : CamSummary64v2}
    (hs : ss[i]? = some s) : i ∈ (rebuild ss)[s.hash40.toNat]?.getD [] := by
  apply fold_contains
  exact .inr (List.mk_mem_zipIdx_iff_getElem?.mpr (by simpa using hs))

/-- Even an identical cached summary at the next position must not
displace the previous candidate in a reconstructed chain. -/
theorem duplicate_summary_slots (ss : Array CamSummary64v2) (s : CamSummary64v2) :
    let chain := (rebuild ((ss.push s).push s))[s.hash40.toNat]?.getD []
    ss.size ∈ chain ∧ (ss.push s).size ∈ chain :=
  ⟨contains_slot (by
      rw [Array.getElem?_push_lt (by simp), Array.getElem_push_eq]),
    contains_slot Array.getElem?_push_size⟩

end CamBuckets

/-- Collision-resolved 24-tag `HomoiconicArena` (`CamArena(AuroraOp)`):
stores deduplicated `ArenaNode24` entries paired with their packed `CamSummary64v2` fast-filters
and canonical 384-bit Merkle digests (`Digest384`). -/
structure HomoiconicArena where
  nodes     : Array ArenaNode24
  summaries : Array CamSummary64v2
  digests   : Array Digest384
  buckets   : CamBuckets := ∅
  deriving DecidableEq, Repr

namespace HomoiconicArena

@[expose] def empty : HomoiconicArena where
  nodes     := #[]
  summaries := #[]
  digests   := #[]

/-- Scopes and strict back-edges, checked together for every stored node. -/
@[expose] def ScopedBelow (bound : Nat) : ArenaNode24 → Prop
  | .bvar .. => True
  | .opNode op kids _ _ => kids.map Prod.fst = op.valence ∧ ∀ p ∈ kids, p.2 < bound

theorem scopedBelow_witness : ScopedBelow 1 (.opNode (.kernel (.Shift .downPos)) [(0, 0)]) :=
  ⟨rfl, by simp⟩

theorem scoped_mono {n m : Nat} {node : ArenaNode24} (h : ScopedBelow n node)
    (hle : n ≤ m) : ScopedBelow m node := by
  cases node with
  | bvar => trivial
  | opNode => exact ⟨h.1, fun p hp => Nat.lt_of_lt_of_le (h.2 p hp) hle⟩

/-- The two parallel caches are derived from the same exact, scoped DAG. -/
structure ValidFor (A : HomoiconicArena) (H : Digest384 → Digest384 → Digest384) : Prop where
  sumSize : A.summaries.size = A.nodes.size
  digSize : A.digests.size = A.nodes.size
  capacity : A.nodes.size < 2147483648
  unique : ∀ i j (hi : i < A.nodes.size) (hj : j < A.nodes.size), A.nodes[i] = A.nodes[j] → i = j
  scopes : ∀ i (hi : i < A.nodes.size), ScopedBelow i A.nodes[i]
  summary : ∀ i (hi : i < A.nodes.size),
    A.summaries[i]? = some (computeNodeSummaryV2 A.summaries A.nodes[i])
  digest : ∀ i (hi : i < A.nodes.size),
    A.digests[i]? = some (computeNodeDigest384 H A.digests A.nodes[i])
  indexed : A.buckets = CamBuckets.rebuild A.summaries

@[expose] def Valid (A : HomoiconicArena) : Prop := A.ValidFor defaultCompress384

theorem empty_validFor (H : Digest384 → Digest384 → Digest384) : ValidFor empty H := by
  refine ⟨rfl, rfl, by decide, ?_, ?_, ?_, ?_, rfl⟩
  · intro i _ hi; cases hi
  all_goals intro i hi; cases hi

theorem empty_valid : Valid empty := empty_validFor _

@[expose] def NodeClosedIn (A : HomoiconicArena) (node : ArenaNode24) : Prop :=
  ScopedBelow A.nodes.size node

theorem nodeClosedIn_bvar_witness : NodeClosedIn empty (.bvar 0 false) := trivial

/-- A structural sort key. The outer list distinguishes a variable (one field)
from an operator (four). Child handles are local to the arena being checked. -/
@[expose] def nodeOrderKey : ArenaNode24 → List (List Nat)
  | .bvar i hidden => [[i, hidden.toNat]]
  | .opNode op kids weight hidden =>
    let (binders, refs) := kids.unzip
    [[weight.toNat, hidden.toNat], op.fields, binders, refs]

private theorem nodeOrderKey_injective {a b : ArenaNode24} (h : nodeOrderKey a = nodeOrderKey b) :
    a = b := by
  have secret {x y : Bool} (he : x.toNat = y.toNat) : x = y := by
    cases x <;> cases y <;> simp_all
  cases a <;> cases b <;> simp [nodeOrderKey] at h
  · rw [h.1, secret h.2]
  · obtain ⟨⟨hw, hs⟩, ho, hk, hi⟩ := h
    have keys {x y : List (Nat × Nat)} (hx : x.map Prod.fst = y.map Prod.fst)
        (hy : x.map Prod.snd = y.map Prod.snd) : x = y := by
      calc x = (x.map Prod.fst).zip (x.map Prod.snd) := by simp [List.zip_map']
           _ = y := by rw [hx, hy]; simp [List.zip_map']
    rw [UInt64.toNat_inj.mp hw, secret hs, AuroraOp.fields_injective ho, keys hk hi]

@[expose] def adjacentDistinct : List (List (List Nat)) → Bool
  | a :: b :: rest => a != b && adjacentDistinct (b :: rest)
  | _ => true

private theorem adjacentDistinct_sorted : ∀ (xs : List (List (List Nat))),
    xs.Pairwise (· ≤ ·) → (adjacentDistinct xs = true ↔ xs.Nodup)
  | [], _ => by simp [adjacentDistinct]
  | [_], _ => by simp [adjacentDistinct]
  | a :: b :: rest, h => by
    obtain ⟨ha, ht⟩ := List.pairwise_cons.mp h
    rw [adjacentDistinct, Bool.and_eq_true, bne_iff_ne,
      adjacentDistinct_sorted (b :: rest) ht, List.nodup_cons (a := a)]
    constructor
    · rintro ⟨hne, nd⟩
      refine ⟨fun hm => hne ?_, nd⟩
      apply List.le_antisymm (ha b List.mem_cons_self)
      rcases List.mem_cons.mp hm with rfl | hr
      · exact List.le_refl _
      · exact (List.pairwise_cons.mp ht).1 a hr
    · exact fun ⟨hnot, nd⟩ => ⟨fun he => hnot (List.mem_cons.mpr (.inl he)), nd⟩

/-- Sort once, then test neighbors. No digest or summary equality is used
as evidence that two nodes are identical. -/
@[expose] def checkUniqueNodes (ns : Array ArenaNode24) : Bool :=
  adjacentDistinct ((ns.toList.map nodeOrderKey).mergeSort)

private theorem checkUniqueNodes_iff (ns : Array ArenaNode24) :
    checkUniqueNodes ns = true ↔
      ∀ i j (hi : i < ns.size) (hj : j < ns.size), ns[i] = ns[j] → i = j := by
  let le := fun a b : List (List Nat) => decide (a ≤ b)
  have sorted : ((ns.toList.map nodeOrderKey).mergeSort le).Pairwise (· ≤ ·) := by
    have trans : ∀ a b c, le a b → le b c → le a c := by
      simp only [le, decide_eq_true_eq]
      exact fun _ _ _ => List.le_trans
    have total : ∀ a b, le a b || le b a := by
      simp only [le, Bool.or_eq_true, decide_eq_true_eq]
      exact List.le_total
    simpa only [le, decide_eq_true_eq] using
      List.pairwise_mergeSort trans total (ns.toList.map nodeOrderKey)
  have same : ∀ a b, nodeOrderKey a = nodeOrderKey b ↔ a = b :=
    fun _ _ => ⟨nodeOrderKey_injective, congrArg nodeOrderKey⟩
  unfold checkUniqueNodes
  rw [adjacentDistinct_sorted _ sorted, (List.mergeSort_perm _ _).nodup_iff,
    List.nodup_iff_eq_of_getElem_eq]
  simp only [List.length_map, Array.length_toList, List.getElem_map, Array.getElem_toList, same]

/-- Check lengths before evaluating any valence that expands an arbitrary
natural into a list of zero binders. -/
@[expose] def arityFits (n : Nat) : AuroraOp → Bool
  | .kernel (.Coh k) | .kernel (.Data _ k) | .kernel (.Con _ k)
  | .kernel (.Codata _ k) => n == k
  | .kernel (.Obs _ k) => n == k + 1
  | _ => true

private theorem arityFits_valence (op : AuroraOp) : arityFits op.valence.length op = true := by
  cases op with
  | kernel k => cases k <;> simp [arityFits, AuroraOp.valence, KernelOp.valence]
  | _ => rfl

@[expose] def checkScopedBelow (i : Nat) : ArenaNode24 → Bool
  | .bvar .. => true
  | .opNode op kids _ _ =>
    arityFits kids.length op && kids.map Prod.fst == op.valence &&
      kids.all (fun p => p.2 < i)

theorem checkScopedBelow_iff (i : Nat) (n : ArenaNode24) :
    checkScopedBelow i n = true ↔ ScopedBelow i n := by
  cases n with
  | bvar => exact iff_of_true rfl trivial
  | opNode op kids w s =>
    simp only [checkScopedBelow, ScopedBelow, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
      decide_eq_true_eq]
    constructor
    · exact fun h => ⟨h.1.2, h.2⟩
    · intro h
      have he : kids.length = op.valence.length := by
        simpa only [List.length_map] using congrArg List.length h.1
      exact ⟨⟨he.symm ▸ arityFits_valence op, h.1⟩, h.2⟩

theorem check_shift_after_extension (n : Nat) :
    checkScopedBelow (1+n) (.opNode (.kernel (.Shift .downPos)) [(0,0)]) = true :=
  (checkScopedBelow_iff _ _).mpr (scoped_mono scopedBelow_witness (Nat.le_add_right _ _))

/-- Validate serialized arenas, including both caches and exact uniqueness.
The bound on every edge is checked before using that edge to read caches. -/
@[expose] def checkHomoiconicArenaValid (A : HomoiconicArena) : Bool :=
  A.summaries.size == A.nodes.size && A.digests.size == A.nodes.size &&
    A.nodes.size < 2147483648 && checkUniqueNodes A.nodes &&
    A.buckets == CamBuckets.rebuild A.summaries &&
    Nat.all A.nodes.size (fun i hi =>
      checkScopedBelow i A.nodes[i] &&
      A.summaries[i]? == some (computeNodeSummaryV2 A.summaries A.nodes[i]) &&
      A.digests[i]? == some (computeNodeDigest384 defaultCompress384 A.digests A.nodes[i]))

theorem checkHomoiconicArenaValid_iff (A : HomoiconicArena) :
    A.checkHomoiconicArenaValid = true ↔ A.Valid := by
  simp only [checkHomoiconicArenaValid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    checkUniqueNodes_iff, Nat.all_eq_finRange_all, List.all_eq_true, List.mem_finRange,
    true_implies, Fin.forall_iff, checkScopedBelow_iff]
  constructor
  · rintro ⟨⟨⟨⟨⟨hs, hd⟩, hc⟩, hu⟩, hb⟩, h⟩
    exact ⟨hs, hd, hc, hu, fun i hi => (h i hi).1.1, fun i hi => (h i hi).1.2,
      fun i hi => (h i hi).2, hb⟩
  · intro v
    exact ⟨⟨⟨⟨⟨v.sumSize, v.digSize⟩, v.capacity⟩, v.unique⟩, v.indexed⟩, fun i hi =>
      ⟨⟨v.scopes i hi, v.summary i hi⟩, v.digest i hi⟩⟩

end HomoiconicArena
end Aurora.Core.ABT
end
