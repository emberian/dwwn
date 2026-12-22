module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.OS.Blender.GroveHistory

/-!
# Who may do what in a Grove scene

A grant is a block. It names the grantee by public key, the rights, and by
digest the grant it is issued under. Every chain of grants starts at the
scene's genesis block, whose author owns the scene. An operation (an edit, or
the issuing of a further grant) names the grant it acts under by digest and is
admitted iff

* its author is the grantee of that grant, whose rights permit the operation,
* the same holds of each grant on the chain and its parent, up to the genesis
  block of this scene, and
* every revocation in force against a grant on the chain observes the operation.

A revocation is in force iff its author issued the grant it names or one above
it. It names its target, so the target and its chain are in the revocation's
own history. Nothing undoes a revocation: access is restored by a new grant.
Hence the revocations in force only grow with the store, and a revocation
concurrent with the revocation of its author cannot reauthorize anything
(the anomaly described by Jacob, Stuber and Hartenstein 2026, §3).

An operation the revocation does not observe is rejected whether it was made
later or concurrently (their revocation safety).
-/

@[expose] public section

namespace Aurora.OS.BlenderGrove

open Std
open Aurora.Protocol.CustodyAndSettlement (AuthmeshScope AuthmeshObject)

/-! ## Scenes, holdings and requests -/

/-- The digest of the genesis block identifies the scene. -/
structure GroveScene where
  owner : Nat
  nonce : Nat
  deriving DecidableEq

def GroveScene.genesis (s : GroveScene) : GroveBlock := ⟨s.owner, .genesis s.nonce, []⟩

/-- What a genesis or grant block gives, and to which key. -/
structure GroveHolding where
  holder : Nat
  rights : GroveRights
  depth  : Nat
  deriving DecidableEq

namespace GroveBlock

def holding? (b : GroveBlock) : Option GroveHolding :=
  match b.payload with
  | .genesis _ => some ⟨b.author, .all, 0⟩
  | .grant g => some ⟨g.grantee, g.rights, g.depth⟩
  | _ => none

def isGrant (b : GroveBlock) : Bool :=
  match b.payload with
  | .grant _ => true
  | _ => false

def depth (b : GroveBlock) : Nat :=
  match b.payload with
  | .grant g => g.depth
  | _ => 0

/-- The digest of the grant an operation acts under, and what it needs of it. -/
def request? (b : GroveBlock) : Option (Nat × GroveNeed) :=
  match b.payload with
  | .edit op => some (op.grant, if op.remove then .remove op.edge.uid else .insert op.edge.uid)
  | .grant g => some (g.parent, .issue g.rights)
  | _ => none

/-- A new grant declares a depth one below the grant it is issued under. -/
def depthFits (b : GroveBlock) (h : GroveHolding) : Bool :=
  match b.payload with
  | .grant g => g.depth == h.depth + 1
  | _ => true

/-- `p` is the grant `b` names, `b`'s author holds it, and its rights permit
the operation. This is the only way a grant is ever used. -/
def actsUnder (H : GroveBlock → Nat) (b p : GroveBlock) : Bool :=
  match b.request?, p.holding? with
  | some (d, need), some h =>
    b.author == h.holder && b.depthFits h && h.rights.permits need && H p == d
  | _, _ => false

theorem actsUnder_iff {H : GroveBlock → Nat} {b p : GroveBlock} :
    b.actsUnder H p = true ↔ ∃ need h, b.request? = some (H p, need) ∧ p.holding? = some h ∧
      b.author = h.holder ∧ b.depthFits h = true ∧ h.rights.permits need = true := by
  unfold actsUnder
  cases hr : b.request? with
  | none => simp
  | some q =>
    cases hh : p.holding? with
    | none => simp
    | some h =>
      obtain ⟨d, need⟩ := q
      simp only [Bool.and_eq_true, beq_iff_eq, Option.some.injEq, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨⟨ha, hf⟩, hp⟩, hd⟩
        exact ⟨need, h, ⟨hd.symm, rfl⟩, rfl, ha, hf, hp⟩
      · rintro ⟨_, _, ⟨hd, rfl⟩, rfl, ha, hf, hp⟩
        exact ⟨⟨⟨ha, hf⟩, hp⟩, hd.symm⟩

theorem request?_named {b : GroveBlock} {d : Nat} {need : GroveNeed}
    (h : b.request? = some (d, need)) : d ∈ b.refs := by
  unfold request? at h
  unfold refs named
  split at h <;> cases h <;> rename_i hp <;> simp [hp]

/-- Acting under a grant is a causal pointer to it. -/
theorem pointsTo_of_actsUnder {H : GroveBlock → Nat} {b p : GroveBlock}
    (h : b.actsUnder H p = true) : b.pointsTo H p = true := by
  obtain ⟨_, _, hr, _⟩ := actsUnder_iff.mp h
  exact decide_eq_true (request?_named hr)

theorem holding?_depth {b : GroveBlock} {h : GroveHolding} (hb : b.holding? = some h) :
    h.depth = b.depth := by
  unfold holding? at hb
  unfold depth
  split at hb <;> cases hb <;> rename_i hp <;> simp [hp]

theorem isGrant_iff {b : GroveBlock} : b.isGrant = true ↔ ∃ g, b.payload = .grant g := by
  unfold isGrant
  cases b.payload <;> simp

end GroveBlock

/-! ## Chains of grants -/

/-- `GrantChain H scene S g ch`: `ch` lists the grants from `g` up to the
genesis block of the scene, all held in `S`, each issued under the next. -/
inductive GrantChain (H : GroveBlock → Nat) (scene : GroveScene) (S : List GroveBlock) :
    GroveBlock → List GroveBlock → Prop where
  | root : scene.genesis ∈ S → GrantChain H scene S scene.genesis [scene.genesis]
  | link {g p : GroveBlock} {ch : List GroveBlock} : g ∈ S → g.isGrant = true →
      g.actsUnder H p = true → GrantChain H scene S p ch → GrantChain H scene S g (g :: ch)

namespace GrantChain

variable {H : GroveBlock → Nat} {scene : GroveScene} {S S' : List GroveBlock}
  {g : GroveBlock} {ch : List GroveBlock}

theorem head_mem (h : GrantChain H scene S g ch) : g ∈ ch := by
  cases h <;> exact .head _

/-- Every chain ends at the genesis block, whose author owns the scene. -/
theorem genesis_mem (h : GrantChain H scene S g ch) : scene.genesis ∈ ch := by
  induction h with
  | root _ => exact .head _
  | link _ _ _ _ ih => exact .tail _ ih

theorem subset (h : GrantChain H scene S g ch) : ∀ c ∈ ch, c ∈ S := by
  induction h with
  | root hm => intro c hc; cases List.mem_singleton.mp hc; exact hm
  | link hg _ _ _ ih =>
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact hg
    · exact ih c hc

theorem restrict (h : GrantChain H scene S' g ch) (held : ∀ c ∈ ch, c ∈ S) :
    GrantChain H scene S g ch := by
  induction h with
  | root _ => exact .root (held _ (.head _))
  | link _ gr act _ ih =>
    exact .link (held _ (.head _)) gr act (ih fun c hc => held c (.tail _ hc))

theorem mono (sub : ∀ x ∈ S, x ∈ S') (h : GrantChain H scene S g ch) :
    GrantChain H scene S' g ch :=
  h.restrict fun c hc => sub c (h.subset c hc)

/-- A grant's own history contains its whole chain. -/
theorem observed (h : GrantChain H scene S g ch) : ∀ c ∈ ch, Observes H S g c := by
  induction h with
  | root _ => intro c hc; cases List.mem_singleton.mp hc; exact .refl
  | link _ _ act up ih =>
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact .refl
    · exact (Observes.step .refl (up.subset _ up.head_mem)
        (GroveBlock.pointsTo_of_actsUnder act)).trans (ih c hc)

/-- What the last grant permits, every grant above it permits. -/
theorem permits_above (h : GrantChain H scene S g ch) {need : GroveNeed} :
    ∀ {hd : GroveHolding}, g.holding? = some hd → hd.rights.permits need = true →
      ∀ c ∈ ch, ∃ hc, c.holding? = some hc ∧ hc.rights.permits need = true := by
  induction h with
  | root _ =>
    intro hd hh hp c hc
    cases List.mem_singleton.mp hc
    exact ⟨hd, hh, hp⟩
  | @link g p ch _ gr act _ ih =>
    intro hd hh hp c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨hd, hh, hp⟩
    · obtain ⟨need', h', hr, hh', _, _, hperm⟩ := GroveBlock.actsUnder_iff.mp act
      obtain ⟨d, hd'⟩ := GroveBlock.isGrant_iff.mp gr
      simp only [GroveBlock.request?, hd', Option.some.injEq, Prod.mk.injEq] at hr
      simp only [GroveBlock.holding?, hd', Option.some.injEq] at hh
      rw [← hr.2] at hperm
      subst hh
      exact ih hh' (GroveRights.permits_mono ((Bool.and_eq_true _ _).mp hperm).2 hp) c hc

/-- Walk up from a grant held by `k` past every grant `k` issued to itself.
Unless `k` owns the scene, the walk ends at a grant someone else issued to
`k`, which permits at least as much. -/
theorem issued_by_other {k : Nat} (outsider : k ≠ scene.owner)
    (h : GrantChain H scene S g ch) {need : GroveNeed} :
    ∀ {hd : GroveHolding}, g.holding? = some hd → hd.holder = k →
      hd.rights.permits need = true →
      ∃ g' ch' hd', GrantChain H scene S g' ch' ∧ (∀ c ∈ ch', c ∈ ch) ∧ g'.author ≠ k ∧
        g'.holding? = some hd' ∧ hd'.holder = k ∧ hd'.rights.permits need = true := by
  induction h with
  | root _ =>
    intro hd hh hk _
    simp only [GroveScene.genesis, GroveBlock.holding?, Option.some.injEq] at hh
    subst hh
    exact absurd hk.symm outsider
  | @link g p ch hg gr act up ih =>
    intro hd hh hk hp
    by_cases self : g.author = k
    · obtain ⟨need', h', hr, hh', ha, _, hperm⟩ := GroveBlock.actsUnder_iff.mp act
      have above := (GrantChain.link hg gr act up).permits_above hh hp p (.tail _ up.head_mem)
      obtain ⟨hc, e, hpc⟩ := above
      rw [hh'] at e
      cases e
      obtain ⟨g', ch', hd', c, sub, rest⟩ := ih hh' (ha.symm.trans self) hpc
      exact ⟨g', ch', hd', c, fun x hx => .tail _ (sub x hx), rest⟩
    · exact ⟨g, _, hd, .link hg gr act up, fun _ hx => hx, self, hh, hk, hp⟩

end GrantChain

/-- Every chain of length `n` above `g`. More than one exists only if two
held blocks share a digest. -/
def chainsAt (H : GroveBlock → Nat) (scene : GroveScene) (S : List GroveBlock) :
    Nat → GroveBlock → List (List GroveBlock)
  | 0, g => if g = scene.genesis ∧ g ∈ S then [[g]] else []
  | n + 1, g =>
    if g.isGrant = true ∧ g.depth = n + 1 ∧ g ∈ S then
      (S.filter fun p => p.depth == n && g.actsUnder H p).flatMap fun p =>
        (chainsAt H scene S n p).map (g :: ·)
    else []

def chains (H : GroveBlock → Nat) (scene : GroveScene) (S : List GroveBlock) (g : GroveBlock) :
    List (List GroveBlock) :=
  chainsAt H scene S g.depth g

private theorem chainsAt_sound {H : GroveBlock → Nat} {scene : GroveScene} {S : List GroveBlock} :
    ∀ {n : Nat} {g : GroveBlock} {ch : List GroveBlock}, ch ∈ chainsAt H scene S n g →
      GrantChain H scene S g ch
  | 0, g, ch, h => by
    unfold chainsAt at h
    split at h
    next c =>
      obtain ⟨rfl, hm⟩ := c
      cases List.mem_singleton.mp h
      exact .root hm
    next => cases h
  | n + 1, g, ch, h => by
    unfold chainsAt at h
    split at h
    next c =>
      obtain ⟨p, hp, hch⟩ := List.mem_flatMap.mp h
      obtain ⟨up, hup, rfl⟩ := List.mem_map.mp hch
      have act := ((Bool.and_eq_true _ _).mp (List.mem_filter.mp hp).2).2
      exact .link c.2.2 c.1 act (chainsAt_sound hup)
    next => cases h

/-- The executable search finds exactly the chains. -/
theorem mem_chains {H : GroveBlock → Nat} {scene : GroveScene} {S : List GroveBlock}
    {g : GroveBlock} {ch : List GroveBlock} :
    ch ∈ chains H scene S g ↔ GrantChain H scene S g ch := by
  refine ⟨chainsAt_sound, fun h => ?_⟩
  induction h with
  | root hm =>
    have e : chains H scene S scene.genesis = [[scene.genesis]] := ite_eq_left ⟨rfl, hm⟩
    exact e ▸ .head _
  | @link g p ch hg gr act up ih =>
    have hd : g.depth = p.depth + 1 := by
      obtain ⟨_, h', _, hh', _, hf, _⟩ := GroveBlock.actsUnder_iff.mp act
      obtain ⟨d, hd⟩ := GroveBlock.isGrant_iff.mp gr
      simp only [GroveBlock.depthFits, hd, beq_iff_eq] at hf
      rw [← GroveBlock.holding?_depth hh', ← hf]
      simp only [GroveBlock.depth, hd]
    unfold chains
    rw [hd, chainsAt, ite_eq_left ⟨gr, hd, hg⟩]
    refine List.mem_flatMap.mpr ⟨p, List.mem_filter.mpr ⟨up.subset _ up.head_mem, ?_⟩,
      List.mem_map.mpr ⟨ch, ih, rfl⟩⟩
    rw [act, beq_self_eq_true, Bool.and_self]

/-! ## Revocations in force -/

/-- `r` names the grant `c`, and the author of `r` issued `c` or a grant above
it, or owns the scene. -/
def Revokes (H : GroveBlock → Nat) (scene : GroveScene) (S : List GroveBlock)
    (r c : GroveBlock) : Prop :=
  c.isGrant = true ∧ r.payload = .revoke (H c) ∧
    ∃ ch, GrantChain H scene S c ch ∧ ∃ i ∈ ch, i.author = r.author

def revokes (H : GroveBlock → Nat) (scene : GroveScene) (S : List GroveBlock)
    (r c : GroveBlock) : Bool :=
  match r.payload with
  | .revoke d => c.isGrant && H c == d &&
      (chains H scene S c).any fun ch => ch.any fun i => i.author == r.author
  | _ => false

theorem revokes_iff {H : GroveBlock → Nat} {scene : GroveScene} {S : List GroveBlock}
    {r c : GroveBlock} : revokes H scene S r c = true ↔ Revokes H scene S r c := by
  unfold revokes Revokes
  cases r.payload with
  | revoke d =>
    simp only [Bool.and_eq_true, beq_iff_eq, List.any_eq_true, mem_chains,
      GrovePayload.revoke.injEq, and_assoc, eq_comm (a := d)]
  | _ => simp

/-- Receiving more blocks never lifts a revocation. -/
theorem Revokes.mono {H : GroveBlock → Nat} {scene : GroveScene} {S S' : List GroveBlock}
    {r c : GroveBlock} (sub : ∀ x ∈ S, x ∈ S') (h : Revokes H scene S r c) :
    Revokes H scene S' r c := by
  obtain ⟨gr, hp, ch, hch, hi⟩ := h
  exact ⟨gr, hp, ch, hch.mono sub, hi⟩

theorem Revokes.target_mem {H : GroveBlock → Nat} {scene : GroveScene} {S : List GroveBlock}
    {r c : GroveBlock} (h : Revokes H scene S r c) : c ∈ S := by
  obtain ⟨_, _, _, hch, _⟩ := h
  exact hch.subset c hch.head_mem

/-- The authority of a revocation is found in its own history: it observes the
grant it names and that grant's whole chain. -/
theorem Revokes.observes {H : GroveBlock → Nat} {scene : GroveScene} {S : List GroveBlock}
    {r c : GroveBlock} (h : Revokes H scene S r c) : Observes H S r c :=
  .step .refl h.target_mem (decide_eq_true (by simp [GroveBlock.refs, GroveBlock.named, h.2.1]))

/-- For each revocation in force: the grants it cuts off and what it observes. -/
def revocations (H : GroveBlock → Nat) (scene : GroveScene) (S : List GroveBlock) :
    List (List GroveBlock × List GroveBlock) :=
  S.filterMap fun r =>
    let cut := S.filter (revokes H scene S r)
    if cut.isEmpty then none else some (cut, ancestry H S r)

/-- Every listed revocation of a grant on the chain observes `b`. -/
def stands (revs : List (List GroveBlock × List GroveBlock)) (b : GroveBlock)
    (ch : List GroveBlock) : Bool :=
  ch.all fun c => revs.all fun r => decide (c ∉ r.1) || decide (b ∈ r.2)

theorem stands_iff {H : GroveBlock → Nat} {scene : GroveScene} {S : List GroveBlock}
    {b : GroveBlock} {ch : List GroveBlock} :
    stands (revocations H scene S) b ch = true ↔
      ∀ c ∈ ch, ∀ r ∈ S, Revokes H scene S r c → Observes H S r b := by
  unfold stands revocations
  simp only [List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · intro h c hc r hr rev
    have hcut : c ∈ S.filter (revokes H scene S r) :=
      List.mem_filter.mpr ⟨rev.target_mem, revokes_iff.mpr rev⟩
    have entry := h c hc (S.filter (revokes H scene S r), ancestry H S r)
      (List.mem_filterMap.mpr ⟨r, hr, ite_eq_right fun e => by
        rw [List.isEmpty_iff.mp e] at hcut; cases hcut⟩)
    rcases entry with hn | ho
    · exact absurd hcut hn
    · exact mem_ancestry.mp ho
  · intro h c hc e he
    obtain ⟨r, hr, heq⟩ := List.mem_filterMap.mp he
    split at heq
    · cases heq
    · cases heq
      by_cases hcut : c ∈ S.filter (revokes H scene S r)
      · exact .inr (mem_ancestry.mpr (h c hc r hr (revokes_iff.mp (List.mem_filter.mp hcut).2)))
      · exact .inl hcut

/-! ## Admission -/

/-- `b` is authorized by the grant `p` with chain `ch`. -/
structure AdmittedUnder (H : GroveBlock → Nat) (scene : GroveScene) (S : List GroveBlock)
    (b p : GroveBlock) (ch : List GroveBlock) : Prop where
  acts  : b.actsUnder H p = true
  chain : GrantChain H scene S p ch
  live  : ∀ c ∈ ch, ∀ r ∈ S, Revokes H scene S r c → Observes H S r b

/-- Admission, given the revocations in force. -/
def admitsWith (H : GroveBlock → Nat) (scene : GroveScene) (S : List GroveBlock)
    (revs : List (List GroveBlock × List GroveBlock)) (b : GroveBlock) : Bool :=
  match b.payload with
  | .genesis _ => decide (b = scene.genesis)
  | .revoke _ => S.any (revokes H scene S b)
  | _ => S.any fun p => b.actsUnder H p && (chains H scene S p).any (stands revs b)

/-- Whether a replica holding `S` lets `b` take effect in the scene. For a
revocation this says that it is in force. -/
def admits (H : GroveBlock → Nat) (scene : GroveScene) (S : List GroveBlock)
    (b : GroveBlock) : Bool :=
  admitsWith H scene S (revocations H scene S) b

theorem admits_iff {H : GroveBlock → Nat} {scene : GroveScene} {S : List GroveBlock}
    {b : GroveBlock} : admits H scene S b = true ↔
      b = scene.genesis ∨ (∃ c, Revokes H scene S b c) ∨ ∃ p ch, AdmittedUnder H scene S b p ch := by
  have op : (S.any fun p => b.actsUnder H p &&
      (chains H scene S p).any (stands (revocations H scene S) b)) = true ↔
      ∃ p ch, AdmittedUnder H scene S b p ch := by
    simp only [List.any_eq_true, Bool.and_eq_true, mem_chains, stands_iff]
    constructor
    · rintro ⟨p, _, act, ch, hch, live⟩
      exact ⟨p, ch, act, hch, live⟩
    · rintro ⟨p, ch, act, hch, live⟩
      exact ⟨p, hch.subset p hch.head_mem, act, ch, hch, live⟩
  have noRequest : b.request? = none → ¬ ∃ p ch, AdmittedUnder H scene S b p ch := by
    rintro hn ⟨p, ch, adm⟩
    obtain ⟨_, _, hr, _⟩ := GroveBlock.actsUnder_iff.mp adm.acts
    rw [hn] at hr
    cases hr
  have notGenesis : (∀ n, b.payload ≠ .genesis n) → b ≠ scene.genesis := by
    rintro hn rfl
    exact hn _ rfl
  have notRevoke : (∀ d, b.payload ≠ .revoke d) → ¬ ∃ c, Revokes H scene S b c := by
    rintro hn ⟨c, _, hp, _⟩
    exact hn _ hp
  unfold admits admitsWith
  split
  next n hp =>
    have h₁ := notRevoke (by simp [hp])
    have h₂ := noRequest (by simp [GroveBlock.request?, hp])
    simp only [decide_eq_true_eq, h₁, h₂, or_false]
  next d hp =>
    have h₁ := notGenesis (by simp [hp])
    have h₂ := noRequest (by simp [GroveBlock.request?, hp])
    simp only [h₁, h₂, false_or, or_false, List.any_eq_true, revokes_iff]
    exact ⟨fun ⟨c, _, h⟩ => ⟨c, h⟩, fun ⟨c, h⟩ => ⟨c, h.target_mem, h⟩⟩
  next h₁ h₂ =>
    rw [op]
    have h₁ := notGenesis h₁
    have h₂ := notRevoke h₂
    simp only [h₁, h₂, false_or]

/-- **Every admitted grant can be revoked**, by its issuer and by the scene
owner. Naming the grant is enough: no field of the grant can prevent it. -/
theorem admitted_grant_revocable {H : GroveBlock → Nat} {scene : GroveScene}
    {S : List GroveBlock} {r c : GroveBlock} (hc : c ∈ S) (gr : c.isGrant = true)
    (adm : admits H scene S c = true) (hr : r.payload = .revoke (H c))
    (by_ : r.author = c.author ∨ r.author = scene.owner) : Revokes H scene S r c := by
  obtain ⟨g, hg⟩ := GroveBlock.isGrant_iff.mp gr
  rcases admits_iff.mp adm with rfl | ⟨_, _, hp, _⟩ | ⟨p, ch, act, hch, _⟩
  · cases hg
  · rw [hg] at hp
    cases hp
  · refine ⟨gr, hr, c :: ch, .link hc gr act hch, ?_⟩
    rcases by_ with h | h
    · exact ⟨c, .head _, h.symm⟩
    · exact ⟨scene.genesis, .tail _ hch.genesis_mem, h.symm⟩

/-- An edit or a new grant is admitted only under a grant. -/
theorem admits_request_iff {H : GroveBlock → Nat} {scene : GroveScene} {S : List GroveBlock}
    {b : GroveBlock} {q : Nat × GroveNeed} (hq : b.request? = some q) :
    admits H scene S b = true ↔ ∃ p ch, AdmittedUnder H scene S b p ch := by
  rw [admits_iff]
  constructor
  · rintro (rfl | ⟨c, _, hp, _⟩ | h)
    · cases hq
    · simp [GroveBlock.request?, hp] at hq
    · exact h
  · exact fun h => .inr (.inr h)

private theorem admits_of_subset {H : GroveBlock → Nat} {scene : GroveScene}
    {S S' : List GroveBlock} (h : ∀ x, x ∈ S ↔ x ∈ S') {b : GroveBlock}
    (adm : admits H scene S b = true) : admits H scene S' b = true := by
  have fwd : ∀ x ∈ S, x ∈ S' := fun x => (h x).mp
  have back : ∀ x ∈ S', x ∈ S := fun x => (h x).mpr
  rw [admits_iff] at adm ⊢
  rcases adm with e | ⟨c, rev⟩ | ⟨p, ch, act, hch, live⟩
  · exact .inl e
  · exact .inr (.inl ⟨c, rev.mono fwd⟩)
  · exact .inr (.inr ⟨p, ch, act, hch.mono fwd, fun c hc r hr rev =>
      (live c hc r (back r hr) (rev.mono back)).mono fwd⟩)

/-- Admission is a function of the *set* of blocks held. -/
theorem admits_congr {H : GroveBlock → Nat} {scene : GroveScene} {S S' : List GroveBlock}
    (h : ∀ x, x ∈ S ↔ x ∈ S') (b : GroveBlock) : admits H scene S b = admits H scene S' b :=
  Bool.eq_iff_iff.mpr ⟨admits_of_subset h, admits_of_subset fun x => (h x).symm⟩

/-- The blocks of the store that are admitted. The revocations in force and
their histories are computed once. -/
def admittedBlocks (H : GroveBlock → Nat) (scene : GroveScene) (S : List GroveBlock) :
    List GroveBlock :=
  let revs := revocations H scene S
  S.filter (admitsWith H scene S revs)

theorem mem_admittedBlocks {H : GroveBlock → Nat} {scene : GroveScene} {S : List GroveBlock}
    {b : GroveBlock} : b ∈ admittedBlocks H scene S ↔ b ∈ S ∧ admits H scene S b = true :=
  List.mem_filter

/-- The graph an editor works on: the edits of admitted blocks. -/
def effectiveGraph (H : GroveBlock → Nat) (scene : GroveScene) (S : List GroveBlock) :
    GroveGraphCrdt :=
  .ofEdits ((admittedBlocks H scene S).filterMap GroveBlock.edit?)

theorem mem_effectiveGraph {H : GroveBlock → Nat} {scene : GroveScene} {S : List GroveBlock}
    {op : GroveEdit} : op ∈ (effectiveGraph H scene S).edits ↔
      ∃ b ∈ S, b.payload = .edit op ∧ admits H scene S b = true := by
  simp only [effectiveGraph, GroveGraphCrdt.mem_ofEdits, List.mem_filterMap,
    mem_admittedBlocks, GroveBlock.edit?_eq_some]
  constructor
  · rintro ⟨b, ⟨hb, adm⟩, hp⟩
    exact ⟨b, hb, hp, adm⟩
  · rintro ⟨b, hb, hp, adm⟩
    exact ⟨b, ⟨hb, adm⟩, hp⟩

/-- Two stores holding the same blocks, received in any order and with any
repetition, yield the same editor graph. -/
theorem effectiveGraph_congr {H : GroveBlock → Nat} {scene : GroveScene} {S S' : List GroveBlock}
    (h : ∀ x, x ∈ S ↔ x ∈ S') : effectiveGraph H scene S = effectiveGraph H scene S' := by
  apply GroveGraphCrdt.ext_mem
  intro op
  rw [mem_effectiveGraph, mem_effectiveGraph]
  exact ⟨fun ⟨b, hb, hp, adm⟩ => ⟨b, (h b).mp hb, hp, (admits_congr h b).symm.trans adm⟩,
    fun ⟨b, hb, hp, adm⟩ => ⟨b, (h b).mpr hb, hp, (admits_congr h b).trans adm⟩⟩

/-! ## What admission guarantees -/

/-- **No amplification.** An admitted edit or grant names, by digest, a grant
its author holds, and every grant from there up to the genesis block permits
the operation. -/
theorem admitted_within_every_grant {H : GroveBlock → Nat} {scene : GroveScene}
    {S : List GroveBlock} {b : GroveBlock} {d : Nat} {need : GroveNeed}
    (hq : b.request? = some (d, need)) (adm : admits H scene S b = true) :
    ∃ p ch h, H p = d ∧ GrantChain H scene S p ch ∧ p.holding? = some h ∧ h.holder = b.author ∧
      ∀ c ∈ ch, ∃ hc, c.holding? = some hc ∧ hc.rights.permits need = true := by
  obtain ⟨p, ch, act, hch, _⟩ := (admits_request_iff hq).mp adm
  obtain ⟨need', h, hr, hh, ha, _, hp⟩ := GroveBlock.actsUnder_iff.mp act
  rw [hq] at hr
  cases hr
  exact ⟨p, ch, h, rfl, hch, hh, ha.symm, hch.permits_above hh hp⟩

/-- **No backdating.** `S₀` is the store in which `r` was created and `S` is
any store holding `r`, with any blocks built after seeing it. If `r` is in force
against a grant on the chain that admits `b`, then `b` was already in the
history `r` committed to, or the two histories contain a collision. -/
theorem no_backdating {H : GroveBlock → Nat} {scene : GroveScene} {S₀ S : List GroveBlock}
    {r b c p : GroveBlock} {ch : List GroveBlock} (closed : HistoryClosed H S₀ r) (hr : r ∈ S)
    (adm : AdmittedUnder H scene S b p ch) (hc : c ∈ ch) (rev : Revokes H scene S r c) :
    Observes H S₀ r b ∨ HistoryCollision H S₀ S r :=
  observes_pinned_by_digest closed (adm.live c hc r hr rev)

/-- A closed store decides for good which of its own blocks are rejected:
if a later store admits a held block, the earlier one did, unless a delivered
block collides with a held one. -/
theorem admits_reflect {H : GroveBlock → Nat} {scene : GroveScene} {S S' : List GroveBlock}
    (closed : PointerClosed H S) (sub : ∀ x ∈ S, x ∈ S') (fresh : ¬ FreshCollision H S S')
    {b : GroveBlock} (hb : b ∈ S) (adm : admits H scene S' b = true) :
    admits H scene S b = true := by
  have chainBack : ∀ {g ch}, g ∈ S → GrantChain H scene S' g ch → GrantChain H scene S g ch :=
    fun hg h => h.restrict fun c hc => (closed.observes_reflect fresh hg (h.observed c hc)).2
  rw [admits_iff] at adm ⊢
  rcases adm with e | ⟨c, rev⟩ | ⟨p, ch, act, hch, live⟩
  · exact .inl e
  · have hc := (closed.observes_reflect fresh hb rev.observes).2
    obtain ⟨gr, hp, up, hup, hi⟩ := rev
    exact .inr (.inl ⟨c, gr, hp, up, chainBack hc hup, hi⟩)
  · have hp : p ∈ S := (closed.observes_reflect fresh hb
      (.step .refl (hch.subset p hch.head_mem) (GroveBlock.pointsTo_of_actsUnder act))).2
    exact .inr (.inr ⟨p, ch, act, chainBack hp hch, fun c hc r hr rev =>
      (closed.observes_reflect fresh hr (live c hc r (sub r hr) (rev.mono sub))).1⟩)

/-- **Rejection is permanent.** Once a replica with a closed store rejects a
block it holds, no further deliveries make it admitted. -/
theorem rejection_permanent {H : GroveBlock → Nat} {scene : GroveScene} {S S' : List GroveBlock}
    (closed : PointerClosed H S) (sub : ∀ x ∈ S, x ∈ S') {b : GroveBlock} (hb : b ∈ S)
    (rej : admits H scene S b = false) :
    admits H scene S' b = false ∨ FreshCollision H S S' := by
  by_cases fresh : FreshCollision H S S'
  · exact .inr fresh
  · exact .inl (Bool.eq_false_iff.mpr fun adm => Bool.false_ne_true
      (rej.symm.trans (admits_reflect closed sub fresh hb adm)))

/-- **A revoked holder cannot act.** `S₀` is the closed store of an honest
replica and `S` any store that extends it: `k` may add any blocks with any
fields. Suppose every grant that somebody else issued to `k` and that permits
`need` has, itself or somewhere above it, been revoked in `S₀`. Then no new
operation of `k` that needs `need` is admitted, whatever grant digest it names:
the digest of a revoked grant, of a grant `k` issued to itself, of another
principal's grant, or of nothing at all.

Grants `k` issued to itself are not mentioned by the premise: they cannot
help. The premise fails when somebody with authority grants `k` the capability
again, and then `k` is authorized. -/
theorem revoked_holder_cannot_act {H : GroveBlock → Nat} {scene : GroveScene}
    {S₀ S : List GroveBlock} (closed : PointerClosed H S₀) (sub : ∀ x ∈ S₀, x ∈ S)
    {k : Nat} (outsider : k ≠ scene.owner) {need : GroveNeed}
    (revoked : ∀ g ch h, GrantChain H scene S g ch → g.author ≠ k → g.holding? = some h →
      h.holder = k → h.rights.permits need = true → ∃ c ∈ ch, ∃ r ∈ S₀, Revokes H scene S r c)
    {b : GroveBlock} {d : Nat} (hk : b.author = k) (hq : b.request? = some (d, need))
    (new : b ∉ S₀) : admits H scene S b = false ∨ FreshCollision H S₀ S := by
  by_cases fresh : FreshCollision H S₀ S
  · exact .inr fresh
  refine .inl (Bool.eq_false_iff.mpr fun adm => new ?_)
  obtain ⟨p, ch, act, hch, live⟩ := (admits_request_iff hq).mp adm
  obtain ⟨need', h, hr, hh, ha, _, hp⟩ := GroveBlock.actsUnder_iff.mp act
  rw [hq] at hr
  cases hr
  obtain ⟨g', ch', h', hch', up, other, hh', hk', hp'⟩ :=
    hch.issued_by_other outsider hh (ha.symm.trans hk) hp
  obtain ⟨c, hc, r, hr, rev⟩ := revoked g' ch' h' hch' other hh' hk' hp'
  exact (closed.observes_reflect fresh hr (live c (up c hc) r (sub r hr) rev)).2

/-- **A revocation without authority has no effect.** If the replica does
not find `r` in force, adding `r` changes no decision about any block held. -/
theorem powerless_revocation_ignored {H : GroveBlock → Nat} {scene : GroveScene}
    {S : List GroveBlock} (closed : PointerClosed H S) {r b : GroveBlock} {d : Nat}
    (hr : r.payload = .revoke d) (powerless : admits H scene (r :: S) r = false) (hb : b ∈ S) :
    admits H scene (r :: S) b = admits H scene S b ∨ FreshCollision H S (r :: S) := by
  have sub : ∀ x ∈ S, x ∈ r :: S := fun _ h => .tail _ h
  by_cases fresh : FreshCollision H S (r :: S)
  · exact .inr fresh
  refine .inl (Bool.eq_iff_iff.mpr ⟨admits_reflect closed sub fresh hb, fun adm => ?_⟩)
  have none : ∀ c, ¬ Revokes H scene (r :: S) r c := fun c rev =>
    Bool.false_ne_true (powerless.symm.trans (admits_iff.mpr (.inr (.inl ⟨c, rev⟩))))
  rw [admits_iff] at adm ⊢
  rcases adm with e | ⟨c, rev⟩ | ⟨p, ch, act, hch, live⟩
  · exact .inl e
  · exact .inr (.inl ⟨c, rev.mono sub⟩)
  · refine .inr (.inr ⟨p, ch, act, hch.mono sub, fun c hc r' hr' rev => ?_⟩)
    rcases List.mem_cons.mp hr' with rfl | hr'
    · exact absurd rev (none c)
    · have hcS := hch.subset c hc
      obtain ⟨gr, hp, up, hup, hi⟩ := rev
      have back : GrantChain H scene S c up := hup.restrict fun x hx =>
        (closed.observes_reflect fresh hcS (hup.observed x hx)).2
      exact (live c hc r' hr' ⟨gr, hp, up, back, hi⟩).mono sub

/-- **No over-rejection.** `b` was admitted in `S₀`. A replica that has
received the history of `b`, and the history of each revocation it holds against
a grant of that history, admits `b` too, provided those revocations had seen it. -/
theorem pre_revocation_admitted {H : GroveBlock → Nat} {scene : GroveScene}
    {S₀ S : List GroveBlock} {b : GroveBlock} (adm : admits H scene S₀ b = true)
    (recv : ∀ x, Observes H S₀ b x → x ∈ S₀ → x ∈ S)
    (seen : ∀ r ∈ S, ∀ c, Observes H S₀ b c → Revokes H scene S r c →
      Observes H S₀ r b ∧ ∀ x, Observes H S₀ r x → x ∈ S₀ → x ∈ S) :
    admits H scene S b = true := by
  rw [admits_iff] at adm ⊢
  rcases adm with e | ⟨c, rev⟩ | ⟨p, ch, act, hch, _⟩
  · exact .inl e
  · have hobs := rev.observes
    obtain ⟨gr, hp, up, hup, hi⟩ := rev
    exact .inr (.inl ⟨c, gr, hp, up, hup.restrict fun x hx =>
      recv x (hobs.trans (hup.observed x hx)) (hup.subset x hx), hi⟩)
  · have hobs : ∀ x ∈ ch, Observes H S₀ b x := fun x hx =>
      (Observes.step .refl (hch.subset p hch.head_mem)
        (GroveBlock.pointsTo_of_actsUnder act)).trans (hch.observed x hx)
    refine .inr (.inr ⟨p, ch, act, hch.restrict fun x hx => recv x (hobs x hx) (hch.subset x hx),
      fun c hc r hr rev => ?_⟩)
    obtain ⟨ho, hrecv⟩ := seen r hr c (hobs c hc) rev
    exact ho.of_history_received hrecv

/-- An admitted block stays admitted under any further deliveries that bring
no revocation in force against its grants failing to observe it. -/
theorem admitted_while_observed {H : GroveBlock → Nat} {scene : GroveScene}
    {S S' : List GroveBlock} (sub : ∀ x ∈ S, x ∈ S') {b : GroveBlock}
    (adm : admits H scene S b = true)
    (seen : ∀ r ∈ S', ∀ c, Observes H S' b c → Revokes H scene S' r c → Observes H S' r b) :
    admits H scene S' b = true := by
  rw [admits_iff] at adm ⊢
  rcases adm with e | ⟨c, rev⟩ | ⟨p, ch, act, hch, _⟩
  · exact .inl e
  · exact .inr (.inl ⟨c, rev.mono sub⟩)
  · have hch' := hch.mono sub
    exact .inr (.inr ⟨p, ch, act, hch', fun c hc r hr rev => seen r hr c
      ((Observes.step .refl (hch'.subset p hch'.head_mem)
        (GroveBlock.pointsTo_of_actsUnder act)).trans (hch'.observed c hc)) rev⟩)

/-- In particular a deletion made before every revocation stays in force, and
no edge with that UID can appear in the decomposer's live input. -/
theorem observed_tombstone_permanent {H : GroveBlock → Nat} {scene : GroveScene}
    {S S' : List GroveBlock} (sub : ∀ x ∈ S, x ∈ S') {b : GroveBlock} {op : GroveEdit}
    (hm : b ∈ S) (hb : b.payload = .edit op) (hd : op.remove = true)
    (adm : admits H scene S b = true)
    (seen : ∀ r ∈ S', ∀ c, Observes H S' b c → Revokes H scene S' r c → Observes H S' r b)
    (e : GroveEdge) (hu : e.uid = op.edge.uid) : e ∉ (effectiveGraph H scene S').liveEdges := by
  have keep : op ∈ (effectiveGraph H scene S').edits :=
    mem_effectiveGraph.mpr ⟨b, sub b hm, hb, admitted_while_observed sub adm seen⟩
  intro h
  exact Bool.false_ne_true ((GroveGraphCrdt.tombstone_blocks _ _ keep hd e hu).symm.trans
    ((GroveGraphCrdt.mem_liveEdges _ _).mp h))

/-! ## Honest replicas -/

/-- `revoked_holder_cannot_act` at a replica that checks signatures and
pointers. It received `past`, including the revocations. Then `later` arrives:
any blocks, in any order. Nothing is assumed about the signature check. A
block of `k` that passes it was signed for `k`'s key (`receiveAll_signed`). -/
theorem revoked_holder_cannot_act_after_delivery {σ : Type} (V : GroveBlock → σ → Bool)
    (H : GroveBlock → Nat) (scene : GroveScene) (past later : List (GroveBlock × σ))
    {k : Nat} (outsider : k ≠ scene.owner) {need : GroveNeed}
    (revoked : ∀ g ch h, GrantChain H scene (receiveAll V H (receiveAll V H [] past) later) g ch →
      g.author ≠ k → g.holding? = some h → h.holder = k → h.rights.permits need = true →
      ∃ c ∈ ch, ∃ r ∈ receiveAll V H [] past,
        Revokes H scene (receiveAll V H (receiveAll V H [] past) later) r c)
    {b : GroveBlock} {d : Nat} (hk : b.author = k) (hq : b.request? = some (d, need))
    (new : b ∉ receiveAll V H [] past) :
    admits H scene (receiveAll V H (receiveAll V H [] past) later) b = false ∨
      FreshCollision H (receiveAll V H [] past)
        (receiveAll V H (receiveAll V H [] past) later) :=
  revoked_holder_cannot_act (pointerClosed_of_deliveries V H past)
    (fun _ h => receiveAll_keeps h) outsider revoked hk hq new

/-- No backdating against an honest revoker, with every premise about the
revoker a check the revoker runs itself: it authored `r` naming blocks it held. -/
theorem no_backdating_against_honest_revoker {σ : Type} (V : GroveBlock → σ → Bool)
    (H : GroveBlock → Nat) (scene : GroveScene) (ds : List (GroveBlock × σ))
    {S : List GroveBlock} {r b c p : GroveBlock} {ch : List GroveBlock}
    (own : holdsRefs H (receiveAll V H [] ds) r = true) (hr : r ∈ S)
    (adm : AdmittedUnder H scene S b p ch) (hc : c ∈ ch) (rev : Revokes H scene S r c) :
    Observes H (receiveAll V H [] ds) r b ∨ HistoryCollision H (receiveAll V H [] ds) S r :=
  no_backdating (honest_author_history_closed V H ds r own) hr adm hc rev

/-- A replica's state is the set of blocks it holds. Everything an editor
sees is a function of that set. -/
structure GroveReplica where
  blocks : ExtTreeSet GroveBlock (compareOn GroveBlock.key)

namespace GroveReplica

def ofBlocks (xs : List GroveBlock) : GroveReplica :=
  ⟨.ofList xs (compareOn GroveBlock.key)⟩

def merge (a b : GroveReplica) : GroveReplica := ⟨a.blocks ∪ b.blocks⟩

def store (r : GroveReplica) : List GroveBlock := r.blocks.toList

theorem mem_store {r : GroveReplica} {b : GroveBlock} : b ∈ r.store ↔ b ∈ r.blocks :=
  ExtTreeSet.mem_toList

theorem mem_ofBlocks {xs : List GroveBlock} {b : GroveBlock} :
    b ∈ (ofBlocks xs).blocks ↔ b ∈ xs := by
  simp only [ofBlocks, ExtTreeSet.mem_ofList, List.contains_iff_mem]

theorem mem_merge {a b : GroveReplica} {x : GroveBlock} :
    x ∈ (a.merge b).blocks ↔ x ∈ a.blocks ∨ x ∈ b.blocks :=
  ExtTreeSet.mem_union_iff

private theorem ext {a b : GroveReplica} (h : ∀ x, x ∈ a.blocks ↔ x ∈ b.blocks) : a = b := by
  cases a
  cases b
  exact congrArg GroveReplica.mk (ExtTreeSet.ext_mem h)

theorem merge_comm (a b : GroveReplica) : a.merge b = b.merge a :=
  ext fun _ => by simp only [mem_merge, or_comm]

theorem merge_assoc (a b c : GroveReplica) : (a.merge b).merge c = a.merge (b.merge c) :=
  ext fun _ => by simp only [mem_merge, or_assoc]

theorem merge_idem (a : GroveReplica) : a.merge a = a :=
  ext fun _ => by simp only [mem_merge, or_self]

/-- Replicas that hold the same blocks are equal, whatever the order
of delivery and however often a block was repeated. -/
theorem ofBlocks_congr {xs ys : List GroveBlock} (h : ∀ b, b ∈ xs ↔ b ∈ ys) :
    ofBlocks xs = ofBlocks ys :=
  ext fun b => by rw [mem_ofBlocks, mem_ofBlocks, h]

theorem ofBlocks_append (xs ys : List GroveBlock) :
    ofBlocks (xs ++ ys) = (ofBlocks xs).merge (ofBlocks ys) :=
  ext fun _ => by simp only [mem_ofBlocks, mem_merge, List.mem_append]

def admits (H : GroveBlock → Nat) (scene : GroveScene) (r : GroveReplica) (b : GroveBlock) :
    Bool :=
  BlenderGrove.admits H scene r.store b

def effectiveGraph (H : GroveBlock → Nat) (scene : GroveScene) (r : GroveReplica) :
    GroveGraphCrdt :=
  BlenderGrove.effectiveGraph H scene r.store

theorem effectiveGraph_ofBlocks (H : GroveBlock → Nat) (scene : GroveScene)
    (xs : List GroveBlock) :
    (ofBlocks xs).effectiveGraph H scene = BlenderGrove.effectiveGraph H scene xs :=
  effectiveGraph_congr fun _ => mem_store.trans mem_ofBlocks

/-- Merging two replicas gives the graph of one pass over the union of
both delivery histories. -/
theorem effectiveGraph_merge_ofBlocks (H : GroveBlock → Nat) (scene : GroveScene)
    (xs ys : List GroveBlock) :
    ((ofBlocks xs).merge (ofBlocks ys)).effectiveGraph H scene =
      BlenderGrove.effectiveGraph H scene (xs ++ ys) := by
  rw [← ofBlocks_append, effectiveGraph_ofBlocks]

/-- **Convergence.** Two replicas that hold the same blocks, received in any
order, admit the same blocks and compute the same graph. -/
theorem converge (H : GroveBlock → Nat) (scene : GroveScene) {xs ys : List GroveBlock}
    (h : xs.Perm ys) :
    (∀ b, (ofBlocks xs).admits H scene b = (ofBlocks ys).admits H scene b) ∧
    (ofBlocks xs).effectiveGraph H scene = (ofBlocks ys).effectiveGraph H scene := by
  rw [ofBlocks_congr fun _ => h.mem_iff]
  exact ⟨fun _ => rfl, rfl⟩

end GroveReplica

/-! ## Executable regressions -/

namespace GroveExamples

/-- A positional fold of the block key. It stands in for a cryptographic
hash in the closed examples of this section and nowhere else. -/
def demoDigest (b : GroveBlock) : Nat :=
  b.key.foldl (fun acc x => acc * 1000003 + x + 1) 0

/-- Key 10 owns the scene. Keys 11, 12 and 13 are Alice, Bob and a stranger. -/
def demoScene : GroveScene := ⟨10, 0⟩

/-- The owner lets Alice insert, remove and delegate, anywhere. -/
def grantAlice : GroveBlock :=
  ⟨10, .grant ⟨demoDigest demoScene.genesis, 1, 11, ⟨.any, 7⟩⟩, []⟩

/-- Alice passes the same rights on to Bob. -/
def grantBob : GroveBlock := ⟨11, .grant ⟨demoDigest grantAlice, 2, 12, ⟨.any, 7⟩⟩, []⟩

/-- Alice inserts the edge. -/
def insertBlock : GroveBlock := ⟨11, .edit ⟨leftEdge, false, demoDigest grantAlice⟩, []⟩

/-- Bob deletes it, having seen the insertion. -/
def deleteBlock : GroveBlock :=
  ⟨12, .edit ⟨leftEdge, true, demoDigest grantBob⟩, [demoDigest insertBlock]⟩

/-- Alice revokes Bob's grant after seeing his deletion. -/
def revokeAfterDelete : GroveBlock :=
  ⟨11, .revoke (demoDigest grantBob), [demoDigest deleteBlock]⟩

/-- Alice revokes Bob's grant having seen only her own insertion. -/
def revokeConcurrent : GroveBlock :=
  ⟨11, .revoke (demoDigest grantBob), [demoDigest insertBlock]⟩

def demoGrants : List GroveBlock := [demoScene.genesis, grantAlice, grantBob]

def demoHistory : List GroveBlock := demoGrants ++ [insertBlock, deleteBlock, revokeAfterDelete]

set_option exponentiation.threshold 500 in
/-- A deletion the revocation observes stays in force. One it does not
observe is annulled, in either delivery order, and so is one made after it. -/
theorem grove_causal_removal_arbitration :
    let late : GroveBlock :=
      ⟨12, .edit ⟨leftEdge, true, demoDigest grantBob⟩, [demoDigest revokeConcurrent]⟩
    let live := fun S => (effectiveGraph demoDigest demoScene S).liveEdge leftEdge
    live (demoGrants ++ [insertBlock]) = true ∧
      live (demoGrants ++ [insertBlock, deleteBlock]) = false ∧
      live demoHistory = false ∧
      live (demoGrants ++ [insertBlock, deleteBlock, revokeConcurrent]) = true ∧
      live ([revokeConcurrent, deleteBlock, insertBlock] ++ demoGrants) = true ∧
      live (demoGrants ++ [insertBlock, revokeConcurrent, late]) = true := by decide +kernel

/-- Bob, revoked, tries every field. New edits under his own grant with old,
no, or copied pointers. Edits naming Alice's grant or the genesis block. A grant
to himself under his revoked grant, under Alice's and under the genesis block,
and an edit under each. -/
def bobsAttempts : List GroveBlock :=
  let edit := fun uid grant preds => GroveBlock.mk 12 (.edit ⟨⟨uid, 1, 0, 4⟩, false, grant⟩) preds
  let self := fun parent depth =>
    GroveBlock.mk 12 (.grant ⟨parent, depth, 12, ⟨.any, 7⟩⟩) [demoDigest revokeAfterDelete]
  let selfGrants := [self (demoDigest grantBob) 3, self (demoDigest grantAlice) 2,
    self (demoDigest demoScene.genesis) 1]
  [edit 3 (demoDigest grantBob) [demoDigest insertBlock], edit 4 (demoDigest grantBob) [],
    edit 5 (demoDigest grantBob) [demoDigest deleteBlock], edit 6 (demoDigest grantAlice) [],
    edit 7 (demoDigest demoScene.genesis) []] ++ selfGrants ++
    selfGrants.map fun g => edit 8 (demoDigest g) []

set_option exponentiation.threshold 500 in
theorem revoked_holder_attempts_rejected :
    (∀ b ∈ bobsAttempts, admits demoDigest demoScene (demoHistory ++ bobsAttempts) b = false) ∧
      (∀ b ∈ demoHistory, admits demoDigest demoScene (demoHistory ++ bobsAttempts) b = true) := by
  decide +kernel

set_option exponentiation.threshold 500 in
/-- Neither a stranger nor the grantee below can revoke Alice's grant, and
nothing changes when they try. The owner can, and that cuts off Bob as well. -/
theorem revocation_needs_authority :
    let by_ := fun k => GroveBlock.mk k (.revoke (demoDigest grantAlice)) []
    let S := demoGrants ++ [insertBlock, deleteBlock]
    let adm := fun k => (by_ k :: S).map (admits demoDigest demoScene (by_ k :: S))
    adm 13 = [false, true, true, true, true, true] ∧
      adm 12 = [false, true, true, true, true, true] ∧
      adm 10 = [true, true, true, false, false, false] := by decide +kernel

set_option exponentiation.threshold 500 in
/-- A grant cannot exceed its parent, and a grant without the delegation bit
cannot be passed on. An edit outside the granted identifiers is rejected. -/
theorem attenuation_enforced :
    let g := fun author parent depth grantee rights =>
      GroveBlock.mk author (.grant ⟨parent, depth, grantee, rights⟩) []
    let narrow := g 11 (demoDigest grantAlice) 2 12 ⟨.bushel 0, 1⟩
    let wider := g 12 (demoDigest narrow) 3 13 ⟨.any, 1⟩
    let onward := g 12 (demoDigest narrow) 3 13 ⟨.bushel 0, 1⟩
    let inside : GroveBlock := ⟨12, .edit ⟨leftEdge, false, demoDigest narrow⟩, []⟩
    let outside : GroveBlock :=
      ⟨12, .edit ⟨⟨2 ^ 400, 1, 0, 2⟩, false, demoDigest narrow⟩, []⟩
    let removal : GroveBlock := ⟨12, .edit ⟨leftEdge, true, demoDigest narrow⟩, []⟩
    let S := [demoScene.genesis, grantAlice, narrow, wider, onward, inside, outside, removal]
    S.map (admits demoDigest demoScene S) =
      [true, true, true, false, false, true, false, false] := by decide +kernel

set_option exponentiation.threshold 500 in
/-- `revoked_holder_cannot_act` at the history above, for every store that
extends it. If nobody else issues Bob another grant, no new operation of his is
ever admitted. -/
theorem demo_revoked_bob_cannot_act (S : List GroveBlock) (sub : ∀ x ∈ demoHistory, x ∈ S)
    (noOther : ∀ g ∈ S, g.author ≠ 12 → ∀ d, g.payload = .grant d → d.grantee = 12 → g = grantBob)
    {b : GroveBlock} {d : Nat} {need : GroveNeed} (hk : b.author = 12)
    (hq : b.request? = some (d, need)) (new : b ∉ demoHistory) :
    admits demoDigest demoScene S b = false ∨ FreshCollision demoDigest demoHistory S := by
  have closed : PointerClosed demoDigest demoHistory := by
    unfold PointerClosed
    decide +kernel
  have rev : Revokes demoDigest demoScene demoHistory revokeAfterDelete grantBob :=
    admitted_grant_revocable (by decide +kernel) rfl (by decide +kernel) rfl (.inl rfl)
  refine revoked_holder_cannot_act closed sub (by decide) ?_ hk hq new
  intro g ch h hch other hh hk' _
  have hg : g = grantBob := by
    cases hch with
    | root _ =>
      cases hh
      cases hk'
    | link hm gr _ _ =>
      obtain ⟨d, hd⟩ := GroveBlock.isGrant_iff.mp gr
      simp only [GroveBlock.holding?, hd, Option.some.injEq] at hh
      subst hh
      exact noOther _ hm other d hd hk'
  exact ⟨g, hch.head_mem, revokeAfterDelete, by simp [demoHistory], hg ▸ rev.mono sub⟩

/-- The collision alternative is not empty: under a constant digest a
second store can resolve the revocation's pointer to a different block. -/
theorem constant_digest_gives_history_collision :
    HistoryCollision (fun _ => 0) [insertBlock] [deleteBlock] ⟨11, .revoke 0, []⟩ :=
  ⟨insertBlock, deleteBlock, .step .refl (.head _) (by decide),
    .step .refl (.head _) (by decide), by decide, rfl⟩

end GroveExamples

end Aurora.OS.BlenderGrove

end
