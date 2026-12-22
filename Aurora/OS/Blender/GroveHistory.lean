module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.OS.Blender.GroveCalculus
public import Aurora.Protocol.Custody.AuthmeshGrant

/-!
# Hash-linked history of Grove operations

Causal order is never declared by a sender. Each operation travels in a block
that names its causal predecessors by digest (Almeida–Shapiro, the blocklace,
§2), and "`a` happened before `b`" means that `a` is reached from `b` through
pointers that resolve in the reader's own store. Grants and revocations are
blocks too, and a block that names a grant points at it: the grant an edit
acts under, the parent of a new grant and the target of a revocation are all
part of the history of the block that names them.

The digest function `H` is a parameter. Every security statement either holds
outright or exhibits two distinct blocks with the same digest, one from each of
the two histories being compared.

The rights a grant carries reuse the scope order and the operation mask of
`AuthmeshGrant`. The objects they range over are edge identifiers, because the
graph decides liveness per identifier: a tombstone, and an insertion that
reuses an identifier for other coordinates, both block that identifier and no
other (`GroveGraphCrdt.liveEdge_merge_of_uid_ne`).
-/

@[expose] public section

namespace Aurora.OS.BlenderGrove

open Std
open Aurora.Protocol.CustodyAndSettlement (AuthmeshScope AuthmeshObject)

/-! ## Rights -/

/-- Which edge identifiers, and which of the operations insert (bit 0),
remove (bit 1) and issue a further grant (bit 2). -/
structure GroveRights where
  scope : AuthmeshScope
  mask  : BitVec 64
  deriving DecidableEq

/-- What an operation needs of the grant it is made under. -/
inductive GroveNeed where
  | insert (uid : Nat)
  | remove (uid : Nat)
  | issue (rights : GroveRights)
  deriving DecidableEq

/-- An edge identifier as a scope object. The high 64 of its 464 bits are
the namespace a `bushel` scope selects. -/
def edgeObject (uid : Nat) : AuthmeshObject :=
  ⟨UInt64.ofNat (uid / 2 ^ 400), BitVec.ofNat 400 uid⟩

set_option exponentiation.threshold 500 in
/-- Within the range `permits` accepts, two identifiers never share an object. -/
theorem edgeObject_injective {x y : Nat} (hx : x < 2 ^ 464) (hy : y < 2 ^ 464)
    (h : edgeObject x = edgeObject y) : x = y := by
  have hb := congrArg (fun o => o.bushel.toNat) h
  have hn := congrArg (fun o => o.name.toNat) h
  simp only [edgeObject, UInt64.toNat_ofNat', BitVec.toNat_ofNat] at hb hn
  have dx : x / 2 ^ 400 < 2 ^ 64 := Nat.div_lt_of_lt_mul (by rw [← Nat.pow_add]; exact hx)
  have dy : y / 2 ^ 400 < 2 ^ 64 := Nat.div_lt_of_lt_mul (by rw [← Nat.pow_add]; exact hy)
  rw [Nat.mod_eq_of_lt dx, Nat.mod_eq_of_lt dy] at hb
  rw [← Nat.div_add_mod x (2 ^ 400), ← Nat.div_add_mod y (2 ^ 400), hb, hn]

namespace GroveRights

/-- The rights of the scene owner. -/
def all : GroveRights := ⟨.any, BitVec.allOnes 64⟩

/-- `c` allows nothing that `p` does not. -/
def narrows (c p : GroveRights) : Bool :=
  c.scope.narrows p.scope && decide (c.mask &&& p.mask = c.mask)

def permits (r : GroveRights) : GroveNeed → Bool
  | .insert uid => r.mask.getLsbD 0 && decide (uid < 2 ^ 464) && r.scope.covers (edgeObject uid)
  | .remove uid => r.mask.getLsbD 1 && decide (uid < 2 ^ 464) && r.scope.covers (edgeObject uid)
  | .issue q => r.mask.getLsbD 2 && q.narrows r

private theorem mask_bit {c p : GroveRights} (h : c.narrows p = true) (i : Nat)
    (hi : c.mask.getLsbD i = true) : p.mask.getLsbD i = true := by
  simp only [narrows, Bool.and_eq_true, decide_eq_true_eq] at h
  have eq := congrArg (fun w : BitVec 64 => w.getLsbD i) h.2
  simpa only [BitVec.getLsbD_and, hi, Bool.true_and] using eq

theorem narrows_trans {a b c : GroveRights} (hab : a.narrows b = true) (hbc : b.narrows c = true) :
    a.narrows c = true := by
  simp only [narrows, Bool.and_eq_true, decide_eq_true_eq] at hab hbc ⊢
  refine ⟨(AuthmeshScope.narrows_iff _ _).mpr fun t ht =>
    AuthmeshScope.narrows_sound _ _ hbc.1 t (AuthmeshScope.narrows_sound _ _ hab.1 t ht), ?_⟩
  rw [← hab.2, BitVec.and_assoc, hbc.2]

/-- Whatever the narrower rights permit, the wider rights permit. -/
theorem permits_mono {c p : GroveRights} (h : c.narrows p = true) {n : GroveNeed}
    (hn : c.permits n = true) : p.permits n = true := by
  have scope := AuthmeshScope.narrows_sound _ _ ((Bool.and_eq_true _ _).mp h).1
  cases n with
  | insert uid =>
    simp only [permits, Bool.and_eq_true] at hn ⊢
    exact ⟨⟨mask_bit h 0 hn.1.1, hn.1.2⟩, scope _ hn.2⟩
  | remove uid =>
    simp only [permits, Bool.and_eq_true] at hn ⊢
    exact ⟨⟨mask_bit h 1 hn.1.1, hn.1.2⟩, scope _ hn.2⟩
  | issue q =>
    simp only [permits, Bool.and_eq_true] at hn ⊢
    exact ⟨mask_bit h 2 hn.1, narrows_trans hn.2 h⟩

end GroveRights

/-! ## Blocks -/

/-- A delegation. `parent` is the digest of the grant it is issued under, or of
the scene's genesis block. `depth` is one more than the parent's, which makes
the walk up a chain a recursion on a number. `grantee` is a public key. -/
structure GroveGrant where
  parent  : Nat
  depth   : Nat
  grantee : Nat
  rights  : GroveRights
  deriving DecidableEq

inductive GrovePayload where
  | genesis (nonce : Nat)
  | grant (g : GroveGrant)
  | edit (op : GroveEdit)
  | revoke (grant : Nat)
  deriving DecidableEq

/-- The author is a public key. The author, the payload and the predecessor
digests are all part of what is hashed. The signature is not: it signs the
digest, and travels beside the block. -/
structure GroveBlock where
  author  : Nat
  payload : GrovePayload
  preds   : List Nat
  deriving DecidableEq

/-- Three fields for every scope, so the key of a grant has a fixed width. -/
def scopeKey : AuthmeshScope → Nat × Nat × Nat
  | .any => (0, 0, 0)
  | .bushel b => (1, b.toNat, 0)
  | .named t => (2, t.bushel.toNat, t.name.toNat)

theorem scopeKey_injective {x y : AuthmeshScope} (h : scopeKey x = scopeKey y) : x = y := by
  cases x <;> cases y <;> simp only [scopeKey, Prod.mk.injEq] at h
  case any.any => rfl
  case bushel.bushel => exact congrArg _ (UInt64.toNat_inj.mp h.2.1)
  case named.named s t =>
    cases s
    cases t
    simp only at h
    rw [UInt64.toNat_inj.mp h.2.1, BitVec.toNat_inj.mp h.2.2]
  all_goals exact absurd h.1 (by decide)

namespace GroveBlock

/-- A prefix-free serialization: the tag fixes the width before `preds`. -/
def key (b : GroveBlock) : List Nat :=
  match b.payload with
  | .edit op =>
    b.author :: 0 :: op.edge.uid :: op.edge.parent :: op.edge.position :: op.edge.child ::
      op.remove.toNat :: op.grant :: b.preds
  | .revoke g => b.author :: 1 :: g :: b.preds
  | .genesis n => b.author :: 2 :: n :: b.preds
  | .grant g =>
    b.author :: 3 :: g.parent :: g.depth :: g.grantee :: (scopeKey g.rights.scope).1 ::
      (scopeKey g.rights.scope).2.1 :: (scopeKey g.rights.scope).2.2 ::
      g.rights.mask.toNat :: b.preds

theorem key_injective {x y : GroveBlock} (h : x.key = y.key) : x = y := by
  rcases x with ⟨ax, px, psx⟩
  rcases y with ⟨ay, py, psy⟩
  cases px <;> cases py <;> simp only [key, List.cons.injEq] at h
  case edit.edit ox oy =>
    rcases ox with ⟨⟨_, _, _, _⟩, d, _⟩
    rcases oy with ⟨⟨_, _, _, _⟩, e, _⟩
    simp only [true_and] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, hde, rfl, rfl⟩
    cases d <;> cases e <;> first | rfl | contradiction
  case revoke.revoke =>
    rcases h with ⟨rfl, -, rfl, rfl⟩
    rfl
  case genesis.genesis =>
    rcases h with ⟨rfl, -, rfl, rfl⟩
    rfl
  case grant.grant gx gy =>
    rcases gx with ⟨_, _, _, ⟨sx, mx⟩⟩
    rcases gy with ⟨_, _, _, ⟨sy, my⟩⟩
    simp only [true_and] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, h₁, h₂, h₃, hm, rfl⟩
    rw [scopeKey_injective (Prod.ext h₁ (Prod.ext h₂ h₃)), BitVec.toNat_inj.mp hm]
  all_goals exact absurd h.2.1 (by decide)

instance : LawfulEqCmp (compareOn GroveBlock.key) where
  eq_of_compare {x y} h := by
    change compare x.key y.key = .eq at h
    rw [compare_eq_iff_eq] at h
    exact key_injective h

/-- The edit a block proposes, if it is one. -/
def edit? (b : GroveBlock) : Option GroveEdit :=
  match b.payload with
  | .edit op => some op
  | _ => none

theorem edit?_eq_some {b : GroveBlock} {op : GroveEdit} :
    b.edit? = some op ↔ b.payload = .edit op := by
  unfold edit?
  cases b.payload <;> simp

/-- The digest a block names in its payload. -/
def named (b : GroveBlock) : List Nat :=
  match b.payload with
  | .genesis _ => []
  | .grant g => [g.parent]
  | .edit op => [op.grant]
  | .revoke d => [d]

/-- Every digest a block commits to. Naming a grant is a causal pointer. -/
def refs (b : GroveBlock) : List Nat := b.named ++ b.preds

/-- `b` commits to `a`. The reader computes the digest of `a` itself.
Nothing `a` says about its own position is consulted. -/
def pointsTo (H : GroveBlock → Nat) (b a : GroveBlock) : Bool :=
  decide (H a ∈ b.refs)

end GroveBlock

/-! ## Observation -/

/-- `Observes H S b a`: `a` is `b`, or `a` is reached from `b` by following
pointers that resolve to blocks held in the store `S`. -/
inductive Observes (H : GroveBlock → Nat) (S : List GroveBlock) (b : GroveBlock) :
    GroveBlock → Prop where
  | refl : Observes H S b b
  | step {a c : GroveBlock} : Observes H S b a → c ∈ S → a.pointsTo H c = true →
      Observes H S b c

namespace Observes

variable {H : GroveBlock → Nat} {S S' : List GroveBlock} {b a : GroveBlock}

/-- Receiving more blocks never removes an observation. -/
theorem mono (sub : ∀ x ∈ S, x ∈ S') (h : Observes H S b a) : Observes H S' b a := by
  induction h with
  | refl => exact .refl
  | step _ hc hp ih => exact .step ih (sub _ hc) hp

/-- Only membership in the store matters, not delivery order or duplicates. -/
theorem congr (h : ∀ x, x ∈ S ↔ x ∈ S') : Observes H S b a ↔ Observes H S' b a :=
  ⟨mono fun x hx => (h x).mp hx, mono fun x hx => (h x).mpr hx⟩

theorem trans {c : GroveBlock} (h : Observes H S b a) (k : Observes H S a c) :
    Observes H S b c := by
  induction k with
  | refl => exact h
  | step _ hc hp ih => exact .step ih hc hp

/-- It is enough to have received the blocks of the history itself. -/
theorem of_history_received (recv : ∀ x, Observes H S b x → x ∈ S → x ∈ S')
    (h : Observes H S b a) : Observes H S' b a := by
  induction h with
  | refl => exact .refl
  | step hab hc hp ih => exact .step ih (recv _ (.step hab hc hp) hc) hp

end Observes

/-! ### Executable ancestry -/

/-- Blocks of the store not yet collected that some collected block points to. -/
def freshPreds (H : GroveBlock → Nat) (S seen : List GroveBlock) : List GroveBlock :=
  S.filter fun c => decide (c ∉ seen) && seen.any fun a => a.pointsTo H c

theorem mem_freshPreds {H : GroveBlock → Nat} {S seen : List GroveBlock} {c : GroveBlock} :
    c ∈ freshPreds H S seen ↔ c ∈ S ∧ c ∉ seen ∧ ∃ a ∈ seen, a.pointsTo H c = true := by
  simp only [freshPreds, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true]

/-- Saturate under the pointer relation. Each productive round moves at
least one block of the store into the collected set, so `S.length` rounds
always reach the fixed point, even if the pointers form a cycle. -/
def closeUnder (H : GroveBlock → Nat) (S : List GroveBlock) :
    Nat → List GroveBlock → List GroveBlock
  | 0, seen => seen
  | fuel + 1, seen =>
    if (freshPreds H S seen).isEmpty then seen
    else closeUnder H S fuel (seen ++ freshPreds H S seen)

/-- Everything `b` observes in `S`, starting with `b` itself. -/
def ancestry (H : GroveBlock → Nat) (S : List GroveBlock) (b : GroveBlock) : List GroveBlock :=
  closeUnder H S S.length [b]

private theorem closeUnder_sound (H : GroveBlock → Nat) (S : List GroveBlock) (b : GroveBlock) :
    ∀ (fuel : Nat) (seen : List GroveBlock), (∀ x ∈ seen, Observes H S b x) →
      ∀ c ∈ closeUnder H S fuel seen, Observes H S b c
  | 0, _, hs, c, hc => hs c hc
  | fuel + 1, seen, hs, c, hc => by
    rw [closeUnder] at hc
    split at hc
    · exact hs c hc
    · refine closeUnder_sound H S b fuel _ ?_ c hc
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact hs x hx
      · obtain ⟨hxS, _, a, ha, hp⟩ := mem_freshPreds.mp hx
        exact .step (hs a ha) hxS hp

private theorem filter_length_le {α : Type} (p q : α → Bool)
    (sub : ∀ x, q x = true → p x = true) (S : List α) :
    (S.filter q).length ≤ (S.filter p).length := by
  induction S with
  | nil => exact Nat.le_refl _
  | cons a as ih =>
    cases hq : q a with
    | true =>
      have hp := sub a hq
      simp only [List.filter_cons, hq, hp, ↓reduceIte, List.length_cons]
      omega
    | false =>
      cases hp : p a with
      | true =>
        simp only [List.filter_cons, hq, hp, Bool.false_eq_true, ↓reduceIte, List.length_cons]
        omega
      | false =>
        simp only [List.filter_cons, hq, hp, Bool.false_eq_true, ↓reduceIte]
        exact ih

private theorem filter_length_lt {α : Type} (p q : α → Bool)
    (sub : ∀ x, q x = true → p x = true) (S : List α)
    (strict : ∃ x ∈ S, p x = true ∧ q x = false) :
    (S.filter q).length < (S.filter p).length := by
  induction S with
  | nil =>
    obtain ⟨x, hx, _⟩ := strict
    cases hx
  | cons a as ih =>
    have le := filter_length_le p q sub as
    cases hq : q a with
    | true =>
      have hp := sub a hq
      have tail : ∃ x ∈ as, p x = true ∧ q x = false := by
        obtain ⟨x, hx, hpx, hqx⟩ := strict
        rcases List.mem_cons.mp hx with heq | hx
        · rw [heq, hq] at hqx
          cases hqx
        · exact ⟨x, hx, hpx, hqx⟩
      have lt := ih tail
      simp only [List.filter_cons, hq, hp, ↓reduceIte, List.length_cons]
      omega
    | false =>
      cases hp : p a with
      | true =>
        simp only [List.filter_cons, hq, hp, Bool.false_eq_true, ↓reduceIte, List.length_cons]
        omega
      | false =>
        have tail : ∃ x ∈ as, p x = true ∧ q x = false := by
          obtain ⟨x, hx, hpx, hqx⟩ := strict
          rcases List.mem_cons.mp hx with heq | hx
          · rw [heq, hp] at hpx
            cases hpx
          · exact ⟨x, hx, hpx, hqx⟩
        have lt := ih tail
        simp only [List.filter_cons, hq, hp, Bool.false_eq_true, ↓reduceIte]
        exact lt

private theorem closeUnder_closed (H : GroveBlock → Nat) (S : List GroveBlock) :
    ∀ (fuel : Nat) (seen : List GroveBlock),
      (S.filter fun c => decide (c ∉ seen)).length ≤ fuel →
      (∀ x ∈ seen, x ∈ closeUnder H S fuel seen) ∧
      ∀ a ∈ closeUnder H S fuel seen, ∀ c ∈ S, a.pointsTo H c = true →
        c ∈ closeUnder H S fuel seen
  | 0, seen, hm => by
    have all : ∀ c ∈ S, c ∈ seen := by
      intro c hc
      apply Decidable.byContradiction
      intro hn
      have mem : c ∈ S.filter fun c => decide (c ∉ seen) :=
        List.mem_filter.mpr ⟨hc, decide_eq_true hn⟩
      have pos := List.length_pos_of_mem mem
      omega
    exact ⟨fun _ hx => hx, fun _ _ c hc _ => all c hc⟩
  | fuel + 1, seen, hm => by
    generalize hR : closeUnder H S (fuel + 1) seen = R
    rw [closeUnder] at hR
    split at hR
    next empty =>
      subst hR
      refine ⟨fun _ hx => hx, fun a ha c hc hp => ?_⟩
      apply Decidable.byContradiction
      intro hn
      have mem : c ∈ freshPreds H S seen := mem_freshPreds.mpr ⟨hc, hn, a, ha, hp⟩
      rw [List.isEmpty_iff.mp empty] at mem
      cases mem
    next nonempty =>
      subst hR
      have lt : (S.filter fun c => decide (c ∉ seen ++ freshPreds H S seen)).length <
          (S.filter fun c => decide (c ∉ seen)).length := by
        apply filter_length_lt
        · intro x hx
          have hx' := of_decide_eq_true hx
          exact decide_eq_true fun hm => hx' (List.mem_append_left _ hm)
        · cases hf : freshPreds H S seen with
          | nil =>
            rw [hf] at nonempty
            exact absurd rfl nonempty
          | cons x xs =>
            have hx : x ∈ freshPreds H S seen := by
              rw [hf]
              exact .head _
            obtain ⟨hxS, hxn, _⟩ := mem_freshPreds.mp hx
            exact ⟨x, hxS, decide_eq_true hxn,
              decide_eq_false fun hn => hn (List.mem_append_right _ (.head _))⟩
      have ⟨keep, closed⟩ :=
        closeUnder_closed H S fuel (seen ++ freshPreds H S seen) (by omega)
      exact ⟨fun x hx => keep x (List.mem_append_left _ hx), closed⟩

/-- The executable ancestry is exactly the observation relation. -/
theorem mem_ancestry {H : GroveBlock → Nat} {S : List GroveBlock} {b c : GroveBlock} :
    c ∈ ancestry H S b ↔ Observes H S b c := by
  constructor
  · refine closeUnder_sound H S b S.length [b] (fun x hx => ?_) c
    cases List.mem_singleton.mp hx
    exact .refl
  · intro h
    have ⟨keep, closed⟩ :=
      closeUnder_closed H S S.length [b] (List.length_filter_le _ _)
    induction h with
    | refl => exact keep b (.head _)
    | step _ hc hp ih => exact closed _ ih _ hc hp

/-! ### What a revocation commits to -/

/-- The store holds the whole history `r` commits to: every pointer met
while walking back from `r` resolves to a held block with that digest. An
honest author's own store has this property for the block it creates. -/
def HistoryClosed (H : GroveBlock → Nat) (S : List GroveBlock) (r : GroveBlock) : Prop :=
  ∀ a, Observes H S r a → ∀ d ∈ a.refs, ∃ c ∈ S, H c = d

/-- Two distinct blocks with one digest: `x` from the history of `r` in the
first store and `y` from the history of `r` in the second. -/
def HistoryCollision (H : GroveBlock → Nat) (S₁ S₂ : List GroveBlock) (r : GroveBlock) : Prop :=
  ∃ x y, Observes H S₁ r x ∧ Observes H S₂ r y ∧ x ≠ y ∧ H x = H y

theorem HistoryCollision.symm {H : GroveBlock → Nat} {S₁ S₂ : List GroveBlock} {r : GroveBlock}
    (h : HistoryCollision H S₁ S₂ r) : HistoryCollision H S₂ S₁ r := by
  obtain ⟨x, y, hx, hy, ne, e⟩ := h
  exact ⟨y, x, hy, hx, ne.symm, e.symm⟩

/-- The blocklace closure axiom: every pointer of every held block
resolves to a held block. -/
def PointerClosed (H : GroveBlock → Nat) (S : List GroveBlock) : Prop :=
  ∀ a ∈ S, ∀ d ∈ a.refs, ∃ c ∈ S, H c = d

theorem Observes.eq_or_mem {H : GroveBlock → Nat} {S : List GroveBlock} {b a : GroveBlock}
    (h : Observes H S b a) : a = b ∨ a ∈ S := by
  cases h with
  | refl => exact .inl rfl
  | step _ hc _ => exact .inr hc

/-- An author who holds a closed store and points a new block only at
blocks it holds has, in that store, the whole history of the new block. -/
theorem historyClosed_of_pointerClosed {H : GroveBlock → Nat} {S : List GroveBlock}
    {r : GroveBlock} (closed : PointerClosed H S) (own : ∀ d ∈ r.refs, ∃ c ∈ S, H c = d) :
    HistoryClosed H S r := by
  intro a ha d hd
  rcases ha.eq_or_mem with heq | hm
  · exact own d (heq ▸ hd)
  · exact closed a hm d hd

/-- Whether the store holds a block for every pointer of `b`. -/
def holdsRefs (H : GroveBlock → Nat) (S : List GroveBlock) (b : GroveBlock) : Bool :=
  b.refs.all fun d => S.any fun c => H c == d

theorem holdsRefs_iff {H : GroveBlock → Nat} {S : List GroveBlock} {b : GroveBlock} :
    holdsRefs H S b = true ↔ ∀ d ∈ b.refs, ∃ c ∈ S, H c = d := by
  unfold holdsRefs
  simp only [List.all_eq_true, List.any_eq_true, beq_iff_eq]

/-- How an honest replica receives a block: it keeps the block only once
it holds every block the new one points at, and otherwise waits for a
redelivery (the blocklace's buffering rule). -/
def incorporate (H : GroveBlock → Nat) (S : List GroveBlock) (b : GroveBlock) : List GroveBlock :=
  if holdsRefs H S b then b :: S else S

theorem PointerClosed.incorporate {H : GroveBlock → Nat} {S : List GroveBlock}
    (closed : PointerClosed H S) (b : GroveBlock) : PointerClosed H (incorporate H S b) := by
  unfold BlenderGrove.incorporate
  split
  next holds =>
    intro a ha d hd
    rcases List.mem_cons.mp ha with heq | ha
    · obtain ⟨c, hc, hH⟩ := holdsRefs_iff.mp holds d (heq ▸ hd)
      exact ⟨c, .tail _ hc, hH⟩
    · obtain ⟨c, hc, hH⟩ := closed a ha d hd
      exact ⟨c, .tail _ hc, hH⟩
  next => exact closed

/-- The delivery rule of an honest replica: check the signature, then the
pointers. `V` is the signature check. A block that fails either is not kept. -/
def receive {σ : Type} (V : GroveBlock → σ → Bool) (H : GroveBlock → Nat) (S : List GroveBlock)
    (d : GroveBlock × σ) : List GroveBlock :=
  if V d.1 d.2 then incorporate H S d.1 else S

/-- Process a list of deliveries on top of a store. -/
def receiveAll {σ : Type} (V : GroveBlock → σ → Bool) (H : GroveBlock → Nat)
    (S : List GroveBlock) (ds : List (GroveBlock × σ)) : List GroveBlock :=
  ds.foldl (receive V H) S

section Receive

variable {σ : Type} {V : GroveBlock → σ → Bool} {H : GroveBlock → Nat} {S : List GroveBlock}

theorem mem_receive {d : GroveBlock × σ} {x : GroveBlock} (h : x ∈ receive V H S d) :
    x ∈ S ∨ x = d.1 ∧ V d.1 d.2 = true := by
  unfold receive incorporate at h
  split at h
  next sig =>
    split at h
    · exact (List.mem_cons.mp h).symm.imp_right fun e => ⟨e, sig⟩
    · exact .inl h
  next => exact .inl h

theorem receive_keeps (d : GroveBlock × σ) {x : GroveBlock} (h : x ∈ S) :
    x ∈ receive V H S d := by
  unfold receive incorporate
  split
  · split
    · exact .tail _ h
    · exact h
  · exact h

/-- Deliveries never remove a held block. -/
theorem receiveAll_keeps {ds : List (GroveBlock × σ)} :
    ∀ {S : List GroveBlock} {x : GroveBlock}, x ∈ S → x ∈ receiveAll V H S ds := by
  induction ds with
  | nil => exact fun h => h
  | cons d ds ih => exact fun h => ih (receive_keeps d h)

/-- **Authorship is checked.** Every block an honest replica holds beyond
its starting store arrived with a signature that verified. -/
theorem receiveAll_signed {ds : List (GroveBlock × σ)} :
    ∀ {S : List GroveBlock} {x : GroveBlock}, x ∈ receiveAll V H S ds →
      x ∈ S ∨ ∃ s, (x, s) ∈ ds ∧ V x s = true := by
  induction ds with
  | nil => exact fun h => .inl h
  | cons d ds ih =>
    intro S x h
    rcases ih h with h | ⟨s, hm, hs⟩
    · rcases mem_receive h with h | ⟨rfl, hs⟩
      · exact .inl h
      · exact .inr ⟨d.2, .head _, hs⟩
    · exact .inr ⟨s, .tail _ hm, hs⟩

theorem PointerClosed.receiveAll {ds : List (GroveBlock × σ)} :
    ∀ {S : List GroveBlock}, PointerClosed H S → PointerClosed H (receiveAll V H S ds) := by
  induction ds with
  | nil => exact fun h => h
  | cons d ds ih =>
    intro S h
    refine ih ?_
    unfold receive
    split
    · exact h.incorporate d.1
    · exact h

end Receive

/-- Whatever is delivered to it, in whatever order, an honest replica's
store is pointer-closed. -/
theorem pointerClosed_of_deliveries {σ : Type} (V : GroveBlock → σ → Bool)
    (H : GroveBlock → Nat) (ds : List (GroveBlock × σ)) :
    PointerClosed H (receiveAll V H [] ds) :=
  PointerClosed.receiveAll fun _ ha => by cases ha

/-- Closed stores stay closed when two honest replicas merge. -/
theorem PointerClosed.append {H : GroveBlock → Nat} {S T : List GroveBlock}
    (hS : PointerClosed H S) (hT : PointerClosed H T) : PointerClosed H (S ++ T) := by
  intro a ha d hd
  rcases List.mem_append.mp ha with ha | ha
  · obtain ⟨c, hc, hH⟩ := hS a ha d hd
    exact ⟨c, List.mem_append_left _ hc, hH⟩
  · obtain ⟨c, hc, hH⟩ := hT a ha d hd
    exact ⟨c, List.mem_append_right _ hc, hH⟩

/-- A block an honest replica authors, naming only blocks it holds, has its
whole history in that replica's store. -/
theorem honest_author_history_closed {σ : Type} (V : GroveBlock → σ → Bool)
    (H : GroveBlock → Nat) (ds : List (GroveBlock × σ)) (r : GroveBlock)
    (own : holdsRefs H (receiveAll V H [] ds) r = true) :
    HistoryClosed H (receiveAll V H [] ds) r :=
  historyClosed_of_pointerClosed (pointerClosed_of_deliveries V H ds) (holdsRefs_iff.mp own)

/-- A replica can check that it holds the whole history of a block. -/
def historyClosed (H : GroveBlock → Nat) (S : List GroveBlock) (r : GroveBlock) : Bool :=
  (ancestry H S r).all fun a => a.refs.all fun d => S.any fun c => H c == d

theorem historyClosed_iff {H : GroveBlock → Nat} {S : List GroveBlock} {r : GroveBlock} :
    historyClosed H S r = true ↔ HistoryClosed H S r := by
  unfold historyClosed HistoryClosed
  simp only [List.all_eq_true, List.any_eq_true, mem_ancestry, beq_iff_eq]

/-- The digest of `r` pins its history. Whatever any other store `S`
resolves the pointers below `r` to was already in the closed history, or the
two histories contain an explicit collision. `S` is unconstrained: it may
hold any blocks an adversary constructs after seeing `r`. -/
theorem observes_pinned_by_digest {H : GroveBlock → Nat} {S₀ S : List GroveBlock}
    {r b : GroveBlock} (closed : HistoryClosed H S₀ r) (h : Observes H S r b) :
    Observes H S₀ r b ∨ HistoryCollision H S₀ S r := by
  induction h with
  | refl => exact .inl .refl
  | @step a c hab hc hp ih =>
    rcases ih with ha | hcol
    · obtain ⟨x, hx, hH⟩ := closed a ha (H c) (of_decide_eq_true hp)
      have hpx : a.pointsTo H x = true := by
        unfold GroveBlock.pointsTo at hp ⊢
        rw [hH]
        exact hp
      have hox : Observes H S₀ r x := .step ha hx hpx
      by_cases e : x = c
      · exact .inl (e ▸ hox)
      · exact .inr ⟨x, c, hox, .step hab hc hp, e, hH⟩
    · exact .inr hcol

/-- Some block of `S'` that `S` does not hold has the digest of a block `S`
does hold. `S` is what a replica held and `S'` what it holds later. -/
def FreshCollision (H : GroveBlock → Nat) (S S' : List GroveBlock) : Prop :=
  ∃ x ∈ S, ∃ y ∈ S', y ∉ S ∧ H x = H y

/-- A closed store already contains everything its blocks will ever be
found to observe, unless a delivered block collides with a held one. -/
theorem PointerClosed.observes_reflect {H : GroveBlock → Nat} {S S' : List GroveBlock}
    (closed : PointerClosed H S) (fresh : ¬ FreshCollision H S S') {x y : GroveBlock}
    (hx : x ∈ S) (h : Observes H S' x y) : Observes H S x y ∧ y ∈ S := by
  induction h with
  | refl => exact ⟨.refl, hx⟩
  | @step a c _ hc hp ih =>
    have hcS : c ∈ S := by
      apply Decidable.byContradiction
      intro hn
      obtain ⟨z, hz, hH⟩ := closed a ih.2 (H c) (of_decide_eq_true hp)
      exact fresh ⟨z, hz, c, hc, hn, hH⟩
    exact ⟨.step ih.1 hcS hp, hcS⟩

/-- Two stores that each hold the whole history of `r` agree on it. If
some block is in one history and not the other, the proof produces the
colliding pair. -/
theorem history_differs_only_by_collision {H : GroveBlock → Nat} {S₁ S₂ : List GroveBlock}
    {r b : GroveBlock} (closed₂ : HistoryClosed H S₂ r)
    (h₁ : Observes H S₁ r b) (h₂ : ¬ Observes H S₂ r b) : HistoryCollision H S₁ S₂ r := by
  rcases observes_pinned_by_digest closed₂ h₁ with h | hcol
  · exact absurd h h₂
  · exact hcol.symm

theorem history_determined_by_digest {H : GroveBlock → Nat} {S₁ S₂ : List GroveBlock}
    {r : GroveBlock} (closed₁ : HistoryClosed H S₁ r) (closed₂ : HistoryClosed H S₂ r) :
    (∀ b, Observes H S₁ r b ↔ Observes H S₂ r b) ∨ HistoryCollision H S₁ S₂ r := by
  by_cases hcol : HistoryCollision H S₁ S₂ r
  · exact .inr hcol
  · refine .inl fun b => ⟨fun h => ?_, fun h => ?_⟩
    · rcases observes_pinned_by_digest closed₂ h with k | k
      · exact k
      · exact absurd k.symm hcol
    · rcases observes_pinned_by_digest closed₁ h with k | k
      · exact k
      · exact absurd k hcol

end Aurora.OS.BlenderGrove

end
