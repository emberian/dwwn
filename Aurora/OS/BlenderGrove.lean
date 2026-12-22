module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.OS.SoonvarAndMembrane
public import Aurora.OS.Blender.SceneAndAffordance
public import Aurora.OS.Blender.GroveCalculus
public import Aurora.OS.Blender.GroveHistory
public import Aurora.OS.Blender.GroveAuthority
public import Aurora.OS.Blender.Decomposition
public import Aurora.OS.Blender.Marking
public import Aurora.OS.Blender.GroveWire
public import Aurora.OS.Blender.AsyncRattAndSupportSheaf
public import Aurora.OS.Blender.FrustumAndHobEnchant

/-!
# Scene editing and Grove

* `SceneAndAffordance` connects arena handles, schema tags, lenses,
  recorded dependency logs and capability-checked operators.
* `GroveCalculus` joins edge histories and detects conflicts.
* `GroveHistory` links blocks by digest. What a block observed is found by
  following those pointers, so no clock declared by a sender takes part in any
  decision (`observes_pinned_by_digest`).
* `GroveAuthority` decides who may do what. Grants are blocks naming a grantee
  key, narrower rights and their parent grant. An operation is admitted when its
  author holds the grant it names through an attenuating chain from the scene's
  genesis block, and every revocation in force against that chain observes it
  (`revoked_holder_cannot_act`, `powerless_revocation_ignored`,
  `rejection_permanent`, `admitted_within_every_grant`, `GroveReplica.converge`).
* `Decomposition` projects a requested vertex or a whole forest. It
  preserves local alternatives, detaches shared subtrees and uses the
  least edge UID to cut each remaining cycle. `recompose_decompose` reads
  the live edges back out of the forest.
* `GroveWire` fixes the digest to Keccak-384 of the block key and the
  signature check to the Jorts wire verifier. It answers admission, liveness and
  placement over a line protocol for host programs, and signs for them.
* `Marking` checks or synthesizes scene sorts, retains unresolved placements
  and records the expected sort at each reference. Use
  `GroveReplica.markRoot` or `markForest` for the authorized view.
-/

public section
namespace Aurora.OS.BlenderGrove

open Aurora.Core.Umem Aurora.OS.OpenWorld
open Aurora.Prelude (MerkleStep384)

/-- The caller supplies the scene schema's word decoder. Authorize every
read, including dynamic reads below an invalidated prefix. -/
@[expose] def FrustumMembrane.readWord (m : FrustumMembrane) (v : UmemView)
    (decode : NibPath → Option (ByteArray ⊕ ByteArray) → UInt64) (p : NibPath) : UInt64 :=
  if m.allowsRead p then decode p (observableCell (guardedReads p v)) else 0

/-- Renderers and quotation checking have the same read boundary.
An inaccessible cell contributes neither an annotation nor a value. -/
theorem frustum_observations (s : FactStore) (p : NibPath)
    (decode : NibPath → Option (ByteArray ⊕ ByteArray) → UInt64) :
    let word := s.membrane.readWord s.live decode p
    let fact := s.resolve (.umem p)
    (s.membrane.allowsRead p = false → word = 0 ∧ fact = none) ∧
    (s.membrane.allowsRead p = true → ∀ d,
      (guardedExclAt p s.live = some (.anchoredCell d) →
        word = decode p (some (.inl d)) ∧ fact = some d) ∧
      (guardedSensoryAt p s.live = some d →
        word = decode p (some (.inr d)) ∧ fact = some d)) := by
  dsimp only [FrustumMembrane.readWord, FactStore.resolve]
  constructor
  · intro deny
    simp [deny]
  · intro read d
    rw [ite_eq_left read, ite_eq_left read]
    constructor
    · intro h
      rw [guardedReads_excl h]
      exact ⟨rfl, rfl⟩
    · intro h
      rw [guardedReads_sensory h]
      exact ⟨rfl, rfl⟩

/-- One event segment per journal turn. Never run the scheduler on an
empty visible change set. The incoming cache belongs to this frustum. -/
@[expose] def pushJournal (m : FrustumMembrane) (s : SupportSheaf)
    (old new : UmemView) (touched : SupportSet)
    (decode : NibPath → Option (ByteArray ⊕ ByteArray) → UInt64)
    (streamId cursor : Nat) : EventStream NibPath × Option SupportSheaf.Turn :=
  let xs := EventStream.ofDiff streamId cursor m.allowsRead old new touched
  (xs, if xs.events.isEmpty then none else some (s.turn xs.events (m.readWord new decode)))

theorem dark_journal_sleeps (m : FrustumMembrane) (s : SupportSheaf)
    (old new : UmemView) (touched : SupportSet)
    (decode : NibPath → Option (ByteArray ⊕ ByteArray) → UInt64)
    (streamId cursor : Nat) (hidden : ∀ p ∈ touched, m.allowsRead p = false) :
    (pushJournal m s old new touched decode streamId cursor).2 = none := by
  have empty : diffSince m.allowsRead old new touched = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro p hp
    obtain ⟨inLog, read, _⟩ := (diffSince_exact _ _ _ _ _).mp hp
    rw [hidden p inLog] at read
    contradiction
  simp only [pushJournal, EventStream.ofDiff, empty, List.isEmpty_nil, ↓reduceIte]

/-- A successful, value-changing anchored edit reaches the same refresh
path as a sensory change, even though neither value is a sensory leaf. -/
theorem anchored_edit_pushes (H : Compress384) (m : FrustumMembrane)
    (s : SupportSheaf) (old new : UmemView) (a : ReanchoredFPU)
    (decode : NibPath → Option (ByteArray ⊕ ByteArray) → UInt64)
    (streamId cursor : Nat) (changed : a.before ≠ a.after)
    (ok : patchPushout m old a = some new) :
    let result := pushJournal m s old new [a.path] decode streamId cursor
    result.1.events = [a.path] ∧
      result.2 = some (s.turn [a.path] (m.readWord new decode)) := by
  have admit := ok
  unfold patchPushout at admit
  split at admit
  case isFalse => contradiction
  rename_i pre
  obtain ⟨auth, live⟩ := pre
  obtain ⟨_, _, _, patch, reads⟩ :=
    reanchoredFpu_blind_sibling_confidential_and_valid H m old a auth live
  rw [patch] at ok
  obtain ⟨eq, _⟩ := Option.filter_eq_some_iff.mp ok
  cases eq
  have read := (Bool.and_eq_true _ _).mp auth |>.1
  have delta := reads a.path
  rw [ite_eq_left rfl] at delta
  simp [pushJournal, EventStream.ofDiff, diffSince, read, guardedReads_excl live,
    delta, observableCell, changed]

/-- Authenticate against exactly the pair of roots stamped on agent
proposals. The renderer supplies indexed paths only for recorded reads. -/
theorem journal_cell_verified (H : Compress384) (g : HobGate) (s : SupportSheaf)
    (old new : UmemView) (touched : SupportSet)
    (decode : NibPath → Option (ByteArray ⊕ ByteArray) → UInt64)
    (streamId cursor : Nat) (t : SupportSheaf.Turn)
    (run : (pushJournal g.membrane s old new touched decode streamId cursor).2 = some t)
    (proof : ViewKey → List MerkleStep384) (e : ViewEntry) (he : e ∈ t.graph.evalCache)
    (paths : ∀ k ∈ e.readKeys, DerivedCell.opens H g.supportRoot k
      ⟨t.graph.origGraph k, proof k⟩ = true) :
    let physical := (frustumDarken H g.membrane new).root H
    DerivedCell.verifyAtScene H (viewSupportDigest H (umemRoot H new) g.supportRoot)
      physical g.supportRoot e.projId e.spec.tree
      (DerivedCell.emit t.graph.origGraph proof e) = true := by
  intro physical
  rw [DerivedCell.verifyAtScene_iff]
  refine ⟨congrArg (fun d => H d g.supportRoot)
    (frustumDarken_preserves_merkle_root H g.membrane new).symm, ?_⟩
  simp only [pushJournal] at run
  split at run
  · contradiction
  · cases run
    exact DerivedCell.turn_emits_verified_cell H g.supportRoot s _ _ proof e he paths

end Aurora.OS.BlenderGrove
end
