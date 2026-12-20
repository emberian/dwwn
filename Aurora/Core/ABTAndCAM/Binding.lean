module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.ABTAndCAM.Intern

public section
namespace Aurora.Core.ABT
open Aurora.Prelude
namespace HomoiconicArena

@[expose] def nodeInputs (H : Digest384 → Digest384 → Digest384)
    (ds : Array Digest384) (n : ArenaNode24) : List (Digest384 × Digest384) :=
  let ws := nodePreimage384 ds n
  blockInputs H (foldWordsDigest384 0xA024 ws) ws

@[expose] def arenaInputs (A : HomoiconicArena) (H : Digest384 → Digest384 → Digest384) :=
  A.nodes.toList.flatMap (nodeInputs H A.digests)

/-- Children retain their binder counts even when the operator has other
variable-length payloads. -/
@[expose] def nodeEdges24 : ArenaNode24 → List (Nat × Nat)
  | .bvar .. => []
  | .opNode _ kids _ _ => kids

theorem ScopedBelow.edge_lt {n : ArenaNode24} {bound : Nat} (sc : ScopedBelow bound n)
    {p : Nat × Nat} (hp : p ∈ nodeEdges24 n) : p.2 < bound := by
  cases n with
  | bvar => cases hp
  | opNode => exact sc.2 p hp

/-- Trace restricted to the root's descendants. No input from an unreachable
slot is admissible. This list occurs only in the specification of the evidence. -/
@[expose] def rootInputs (A : HomoiconicArena) (H : Digest384 → Digest384 → Digest384) :
    Nat → Nat → List (Digest384 × Digest384)
  | 0, _ => []
  | fuel + 1, i =>
    match A.nodes[i]? with
    | none => []
    | some n => nodeInputs H A.digests n ++
        (nodeEdges24 n).flatMap (fun p => rootInputs A H fuel p.2)

theorem rootInputs_mem_arenaInputs (A : HomoiconicArena) (H : Digest384 → Digest384 → Digest384)
    (fuel i : Nat) (p : Digest384 × Digest384) (hp : p ∈ A.rootInputs H fuel i) :
    p ∈ A.arenaInputs H := by
  induction fuel generalizing i with
  | zero => cases hp
  | succ fuel ih =>
    rw [rootInputs] at hp
    split at hp
    · cases hp
    · rename_i n hn
      rcases List.mem_append.mp hp with hHere | hKids
      · exact List.mem_flatMap.mpr ⟨n, Array.mem_toList_iff.mpr (Array.mem_of_getElem? hn), hHere⟩
      · obtain ⟨q, _, hq⟩ := List.mem_flatMap.mp hKids
        exact ih q.2 hq

/-- Resolve children by slot number within one arena or by recursive
readback across arenas. The aligned-child premises follow from framing. -/
@[expose] def childEvidence24 {α C : Type} (ds es : Array Digest384)
    (f g : Nat → α) (xs ys : List (Nat × Nat))
    (hl : xs.length = ys.length) (h : childWords ds xs = childWords es ys)
    (sub : ∀ p ∈ xs, ∀ q ∈ ys, digestAt ds p.2 = digestAt es q.2 → PSum (f p.2 = g q.2) C) :
    PSum (xs.map (fun (k, i) => (k, f i)) = ys.map (fun (k, i) => (k, g i))) C := by
  cases xs with
  | nil => cases ys with
    | nil => exact .inl rfl
    | cons => cases hl
  | cons p xs =>
    cases ys with
    | nil => cases hl
    | cons q ys =>
      simp only [childWords] at h
      obtain ⟨hk, ht⟩ := encodeNatLimbs_append_injective h
      simp only [List.cons.injEq] at ht
      obtain ⟨h0, h1, h2, h3, h4, h5, hr⟩ := ht
      have hd : digestAt ds p.2 = digestAt es q.2 := by
        generalize digestAt ds p.2 = a, digestAt es q.2 = b at h0 h1 h2 h3 h4 h5 ⊢
        cases a; cases b
        rw [Digest384.mk.injEq]
        exact ⟨h0, h1, h2, h3, h4, h5⟩
      match sub p List.mem_cons_self q List.mem_cons_self hd with
      | .inr col => exact .inr col
      | .inl head =>
        match childEvidence24 ds es f g xs ys (Nat.succ.inj hl) hr
            (fun a ha b hb => sub a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)) with
        | .inr col => exact .inr col
        | .inl tail => exact .inl (by simp only [List.map_cons, hk, head, tail])
termination_by structural xs

@[expose] def layerEvidence24 {α β C : Type} (H : Digest384 → Digest384 → Digest384)
    (leaf : Nat → Bool → β) (app : AuroraOp → List (Nat × α) → UInt64 → Bool → β)
    (ds es : Array Digest384) (f g : Nat → α) (x y : ArenaNode24)
    (h : computeNodeDigest384 H ds x = computeNodeDigest384 H es y)
    (here : CompressionWitness384 H (nodeInputs H ds x) (nodeInputs H es y) → C)
    (sub : ∀ p ∈ nodeEdges24 x, ∀ q ∈ nodeEdges24 y, digestAt ds p.2 = digestAt es q.2 →
      PSum (f p.2 = g q.2) C) :
    PSum (mapLayer24 leaf app f x = mapLayer24 leaf app g y) C := by
  have visibility_eq {a b : Bool}
      (h : (if a then (1 : UInt64) else 0) = (if b then 1 else 0)) : a = b := by
    cases a <;> cases b <;> simp_all
  if hw : nodePreimage384 ds x = nodePreimage384 es y then
    cases x <;> cases y <;> simp only [nodePreimage384, List.cons.injEq] at hw
    · exact .inl (by rw [mapLayer24, mapLayer24, encodeNatLimbs_injective hw.2.2, visibility_eq hw.2.1])
    · exact False.elim ((by decide : (0 : UInt64) ≠ 1) hw.1)
    · exact False.elim ((by decide : (1 : UInt64) ≠ 0) hw.1)
    · obtain ⟨_, hb, weight, rest⟩ := hw
      obtain ⟨hl, ho⟩ := encodeNatLimbs_append_injective rest
      obtain ⟨hop, hkids⟩ := encodeNatList_append_injective ho
      match childEvidence24 ds es f g _ _ hl hkids sub with
      | .inl hk =>
        exact .inl (by rw [mapLayer24, mapLayer24, AuroraOp.fields_injective hop, visibility_eq hb, weight, hk])
      | .inr c => exact .inr c
  else
    unfold computeNodeDigest384 at h
    match bindWordBlocks_evidence H _ _ _ _ h with
    | .inl same => exact False.elim (hw same)
    | .inr conflict => exact .inr (here conflict)

theorem ValidFor.digestAt_eq {H : Digest384 → Digest384 → Digest384}
    {A : HomoiconicArena} (v : A.ValidFor H) {i : Nat} (hi : i < A.nodes.size) :
    digestAt A.digests i = computeNodeDigest384 H A.digests A.nodes[i] := by
  rw [digestAt, v.digest i hi]; rfl

@[expose] def compareLayer24 {H : Digest384 → Digest384 → Digest384}
    (A B : HomoiconicArena) (va : A.ValidFor H) (vb : B.ValidFor H)
    (fa fb i j : Nat) (hi : i < A.nodes.size) (hj : j < B.nodes.size)
    (fi : i < fa + 1) (fj : j < fb + 1) (h : digestAt A.digests i = digestAt B.digests j)
    (next : ∀ u v, u < A.nodes.size → v < B.nodes.size → u < fa → v < fb →
      digestAt A.digests u = digestAt B.digests v →
      PSum (A.unfoldNode24 fa u = B.unfoldNode24 fb v)
        (CompressionWitness384 H (A.rootInputs H fa u) (B.rootInputs H fb v))) :
    PSum (A.unfoldNode24 (fa+1) i = B.unfoldNode24 (fb+1) j)
      (CompressionWitness384 H (A.rootInputs H (fa+1) i) (B.rootInputs H (fb+1) j)) := by
  have he := (ValidFor.digestAt_eq va hi).symm.trans (h.trans (ValidFor.digestAt_eq vb hj))
  simp only [unfoldNode24, rootInputs, Array.getElem?_eq_getElem hi,
    Array.getElem?_eq_getElem hj, Option.bind_some, unfoldLayer24]
  refine layerEvidence24 H _ _ _ _ _ _ _ _ he ?_ ?_
  · exact fun c => c.lift (fun _ hm => List.mem_append_left _ hm)
      (fun _ hm => List.mem_append_left _ hm)
  · intro p hp q hq hd
    have left := ScopedBelow.edge_lt (va.scopes i hi) hp
    have right := ScopedBelow.edge_lt (vb.scopes j hj) hq
    match next p.2 q.2 (Nat.lt_trans left hi)
        (Nat.lt_trans right hj) (Nat.lt_of_lt_of_le left (Nat.le_of_lt_succ fi))
        (Nat.lt_of_lt_of_le right (Nat.le_of_lt_succ fj)) hd with
    | .inl same => exact .inl same
    | .inr c =>
      exact .inr (c.lift
        (fun _ hm => List.mem_append_right _ (List.mem_flatMap.mpr ⟨p, hp, hm⟩))
        (fun _ hm => List.mem_append_right _ (List.mem_flatMap.mpr ⟨q, hq, hm⟩)))

/-- Descend only through aligned children whose equality is justified by
the parent's framed input. The two fuels and indices are independent. -/
@[expose] def crossEvidenceAt {H : Digest384 → Digest384 → Digest384}
    (A B : HomoiconicArena) (va : A.ValidFor H) (vb : B.ValidFor H)
    : (fa fb i j : Nat) → i < A.nodes.size → j < B.nodes.size → i < fa → j < fb →
      digestAt A.digests i = digestAt B.digests j →
      PSum (A.unfoldNode24 fa i = B.unfoldNode24 fb j)
        (CompressionWitness384 H (A.rootInputs H fa i) (B.rootInputs H fb j))
  | 0, _, _, _, _, _, fi, _, _ => False.elim (Nat.not_lt_zero _ fi)
  | _ + 1, 0, _, _, _, _, _, fj, _ => False.elim (Nat.not_lt_zero _ fj)
  | fa + 1, fb + 1, i, j, hi, hj, fi, fj, h =>
    compareLayer24 A B va vb fa fb i j hi hj fi fj h
      (fun u v hu hv fu fv eq => crossEvidenceAt A B va vb fa fb u v hu hv fu fv eq)
termination_by structural fa => fa

/-- A checked equality is the input to this reduction. On the right branch
the two compression operands are data, with proofs tying them to these roots. -/
@[expose] def extractCrossArenaCollision {H : Digest384 → Digest384 → Digest384}
    (A B : HomoiconicArena) (va : A.ValidFor H) (vb : B.ValidFor H) (a b : CamHandle)
    (ha : a.toNat < A.nodes.size) (hb : b.toNat < B.nodes.size)
    (h : A.digests[a.toNat]? = B.digests[b.toNat]?) :
    PSum (A.unfoldNode24 A.nodes.size a.toNat = B.unfoldNode24 B.nodes.size b.toNat)
      (CompressionWitness384 H (A.rootInputs H A.nodes.size a.toNat)
        (B.rootInputs H B.nodes.size b.toNat)) :=
  crossEvidenceAt A B va vb _ _ _ _ ha hb ha hb
    (by unfold digestAt; rw [h])

/-- Equal digests give identical readback or the actual evidence returned
by the reduction. The pair belongs to the two rooted evaluation traces. -/
theorem arenaNodeDigest_crossArena_binding_pointed {H : Digest384 → Digest384 → Digest384}
    (A B : HomoiconicArena) (va : A.ValidFor H) (vb : B.ValidFor H) (a b : CamHandle)
    (ha : a.toNat < A.nodes.size) (hb : b.toNat < B.nodes.size)
    (h : A.digests[a.toNat]? = B.digests[b.toNat]?) :
    A.unfoldNode24 A.nodes.size a.toNat = B.unfoldNode24 B.nodes.size b.toNat ∨
      ∃ c, extractCrossArenaCollision A B va vb a b ha hb h = .inr c ∧
        c.pre₁ ∈ A.rootInputs H A.nodes.size a.toNat ∧
        c.pre₂ ∈ B.rootInputs H B.nodes.size b.toNat ∧
        c.pre₁ ≠ c.pre₂ ∧ H c.pre₁.1 c.pre₁.2 = H c.pre₂.1 c.pre₂.2 := by
  cases he : extractCrossArenaCollision A B va vb a b ha hb h with
  | inl eq => exact .inl eq
  | inr c => exact .inr ⟨c, rfl, c.left_mem, c.right_mem, c.distinct, c.same⟩

/-- The default compressor specialization uses the existing Valid invariant.
Even the equality branch supplies a successfully decoded tree. -/
theorem arenaNodeDigest_crossArena_binding (A B : HomoiconicArena) (va : A.Valid) (vb : B.Valid)
    (a b : CamHandle) (ha : a.toNat < A.nodes.size) (hb : b.toNat < B.nodes.size)
    (h : A.digests[a.toNat]? = B.digests[b.toNat]?) :
    (∃ t, A.unfoldNode24 A.nodes.size a.toNat = some t ∧ B.unfoldNode24 B.nodes.size b.toNat = some t) ∨
      CollisionBetween defaultCompress384 (A.arenaInputs defaultCompress384)
        (B.arenaInputs defaultCompress384) := by
  rcases arenaNodeDigest_crossArena_binding_pointed A B va vb a b ha hb h with eq | ⟨c, _⟩
  · obtain ⟨t, ht⟩ := unfoldNode24_present A va _ _ ha ha
    exact .inl ⟨t, ht, eq.symm.trans ht⟩
  · exact .inr (c.pointed.mono (rootInputs_mem_arenaInputs A _ _ _)
      (rootInputs_mem_arenaInputs B _ _ _))

private theorem layer_id (n : ArenaNode24) :
    mapLayer24 (fun i b => ArenaNode24.bvar i b)
      (fun op kids w b => ArenaNode24.opNode op kids w b) id n = n := by
  cases n <;> simp [mapLayer24]

private def sameLayer24 {H : Digest384 → Digest384 → Digest384}
    {A : HomoiconicArena} (v : A.ValidFor H) (i j : Nat)
    (hi : i < A.nodes.size) (hj : j < A.nodes.size)
    (h : digestAt A.digests i = digestAt A.digests j)
    (next : ∀ p ∈ nodeEdges24 A.nodes[i], ∀ q ∈ nodeEdges24 A.nodes[j],
      digestAt A.digests p.2 = digestAt A.digests q.2 →
      PSum (p.2 = q.2) (CompressionWitness384 H (A.arenaInputs H) (A.arenaInputs H))) :
    PSum (i = j) (CompressionWitness384 H (A.arenaInputs H) (A.arenaInputs H)) := by
  have subset (k : Nat) (hk : k < A.nodes.size) :
      ∀ p ∈ nodeInputs H A.digests A.nodes[k], p ∈ A.arenaInputs H :=
    fun _ hp => List.mem_flatMap.mpr ⟨_, Array.getElem_mem_toList hk, hp⟩
  have he := (ValidFor.digestAt_eq v hi).symm.trans (h.trans (ValidFor.digestAt_eq v hj))
  match layerEvidence24 H (fun i b => ArenaNode24.bvar i b)
      (fun op kids w b => ArenaNode24.opNode op kids w b) _ _ id id _ _ he
      (fun c => c.lift (subset i hi) (subset j hj))
      next with
  | .inl eq => exact .inl (v.unique i j hi hj (by simpa only [layer_id] using eq))
  | .inr c => exact .inr c

/-- In one arena use the same comparison with identity labels. Exact
interning makes these labels unique, so equality also implies the same slot. -/
private def sameEvidenceAt {H : Digest384 → Digest384 → Digest384}
    {A : HomoiconicArena} (v : A.ValidFor H) (i j : Nat)
    (hi : i < A.nodes.size) (hj : j < A.nodes.size)
    (h : digestAt A.digests i = digestAt A.digests j) :
    PSum (i = j) (CompressionWitness384 H (A.arenaInputs H) (A.arenaInputs H)) :=
  sameLayer24 v i j hi hj h
      (fun p hp q hq hd =>
        sameEvidenceAt v p.2 q.2 (Nat.lt_trans (ScopedBelow.edge_lt (v.scopes i hi) hp) hi)
          (Nat.lt_trans (ScopedBelow.edge_lt (v.scopes j hj) hq) hj) hd)
termination_by i
decreasing_by exact ScopedBelow.edge_lt (v.scopes i hi) hp

private theorem digest_binding_at {H : Digest384 → Digest384 → Digest384}
    {A : HomoiconicArena} (hV : A.ValidFor H) (i j : Nat)
    (hi : i < A.nodes.size) (hj : j < A.nodes.size)
    (h : digestAt A.digests i = digestAt A.digests j) :
    i = j ∨ CollisionBetween H (A.arenaInputs H) (A.arenaInputs H) := by
  cases sameEvidenceAt hV i j hi hj h with
  | inl eq => exact .inl eq
  | inr c => exact .inr c.pointed

/-- Exact interning makes handle equality stronger than equality of unfolded
trees. Each recursive step uses a strict back-edge and all six child lanes.
The alternative is a collision at an actual binary compression in this DAG. -/
theorem arenaNodeDigest_binding_on_inputs {H : Digest384 → Digest384 → Digest384}
    (A : HomoiconicArena) (hV : A.ValidFor H) (a b : CamHandle)
    (ha : a.toNat < A.nodes.size) (hb : b.toNat < A.nodes.size)
    (h : A.arenaStructuralDigest384 a = A.arenaStructuralDigest384 b) :
    a = b ∨ CollisionBetween H (A.arenaInputs H) (A.arenaInputs H) := by
  exact (digest_binding_at hV _ _ ha hb h).imp_left fun he =>
    CamHandle.ext (UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq he))

theorem arenaNodeDigest_injective_or_collision {H : Digest384 → Digest384 → Digest384}
    (A : HomoiconicArena) (hV : A.ValidFor H) (a b : CamHandle)
    (ha : a.toNat < A.nodes.size) (hb : b.toNat < A.nodes.size)
    (h : A.arenaStructuralDigest384 a = A.arenaStructuralDigest384 b) :
    a = b ∨ Digest384Collision H :=
  (arenaNodeDigest_binding_on_inputs A hV a b ha hb h).imp_right CollisionBetween.forget

end HomoiconicArena
end Aurora.Core.ABT
end
