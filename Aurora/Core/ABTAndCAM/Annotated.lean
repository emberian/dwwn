module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.ABTAndCAM.Binding
public import Aurora.Core.ABTAndCAM.KernelIntern

public import Aurora.Core.ABTAndCAM.DigestVariables
public import Aurora.Core.ABTAndCAM.DigestPrimitives
public import Aurora.Core.ABTAndCAM.DigestPayload
public import Aurora.Core.ABTAndCAM.DigestEffects
public import Aurora.Core.ABTAndCAM.DigestBinders

public section
namespace Aurora.Core.ABT
open Aurora.Prelude
namespace HomoiconicArena

/-! ## 9. Lossless interning and readback for all annotated operators -/

private theorem unfoldLayer24_congr (n : ArenaNode24) (f g : Nat → Option UnfoldedNode24)
    (same : ∀ p ∈ nodeEdges24 n, f p.2 = g p.2) :
    unfoldLayer24 f n = unfoldLayer24 g n := by
  cases n with
  | bvar => rfl
  | opNode op kids w b =>
    have eq : kids.map (fun (k,i) => (k, f i)) = kids.map (fun (k,i) => (k, g i)) := by
      apply List.map_congr_left
      intro p hp
      exact congrArg (fun t => (p.1, t)) (same p hp)
    simp only [unfoldLayer24, mapLayer24, eq]

/-- Existing reads survive extension. Sharing and the choice of any
sufficient fuel are immaterial. -/
theorem unfoldNode24_extends {A B : HomoiconicArena} (v : A.Valid) (ext : A.Extends B)
    (fa fb i : Nat) (hi : i < A.nodes.size) (fi : i < fa) (fj : i < fb) :
    A.unfoldNode24 fa i = B.unfoldNode24 fb i := by
  induction fa generalizing fb i with
  | zero => cases fi
  | succ fa ih =>
    cases fb with
    | zero => cases fj
    | succ fb =>
      rw [unfoldNode24, unfoldNode24, ext.slots i hi, Array.getElem?_eq_getElem hi]
      apply unfoldLayer24_congr
      intro p hp
      have lt := ScopedBelow.edge_lt (v.scopes i hi) hp
      exact ih fb p.2 (Nat.lt_trans lt hi) (Nat.lt_of_lt_of_le lt (Nat.le_of_lt_succ fi))
        (Nat.lt_of_lt_of_le lt (Nat.le_of_lt_succ fj))

/-- For every admissible slot, reuse or allocation preserves exactly its
annotated layer with all existing child references expanded. -/
theorem unfoldNode24_internNode24_roundtrip (A : HomoiconicArena) (v : A.Valid)
    (n : ArenaNode24) (closed : A.NodeClosedIn n) (cap : A.nodes.size + 1 < 2147483648) :
    let (B, h) := A.internNode24 n
    B.Valid ∧ A.Extends B ∧ h.toNat < B.nodes.size ∧
      B.unfoldNode24 B.nodes.size h.toNat = unfoldLayer24 (A.unfoldNode24 A.nodes.size) n := by
  obtain ⟨vb, lt, atB, old⟩ := internNode24_spec A v n closed cap
  let B := (A.internNode24 n).1
  let h := (A.internNode24 n).2
  have ext : A.Extends B := ⟨(intern_bounds A n).1, old⟩
  have scope : ScopedBelow h.toNat n := (stored_at vb (A := B) ⟨Nat.le_refl _, fun _ _ => rfl⟩ lt atB).2.1
  refine ⟨vb, ext, lt, ?_⟩
  change B.unfoldNode24 B.nodes.size h.toNat = _
  have enough : ∀ f, h.toNat < f → B.unfoldNode24 f h.toNat =
      unfoldLayer24 (A.unfoldNode24 A.nodes.size) n := by
    intro f hf
    cases f with
    | zero => cases hf
    | succ f =>
      rw [unfoldNode24, show B.nodes[h.toNat]? = some n from atB]
      apply unfoldLayer24_congr
      intro p hp
      have oldLt := ScopedBelow.edge_lt closed hp
      have newLt := ScopedBelow.edge_lt scope hp
      exact (unfoldNode24_extends v ext _ f _ oldLt oldLt
        (Nat.lt_of_lt_of_le newLt (Nat.le_of_lt_succ hf))).symm
  exact enough _ lt

mutual
  /-- Intern a fully annotated tree, validating the actual references
  produced for each parent. No conversion through the plain ABT is used. -/
  @[expose] def internAnnotatedNode (A : HomoiconicArena) :
      UnfoldedNode24 → Option (HomoiconicArena × CamHandle)
    | .bvar i b => A.internNode24? (.bvar i b)
    | .opNode op ts w b =>
      (internAnnotatedKids A ts).bind fun pair =>
        pair.1.internNode24? (.opNode op pair.2 w b)

  @[expose] def internAnnotatedKids (A : HomoiconicArena) :
      List (Nat × UnfoldedNode24) → Option (HomoiconicArena × List (Nat × Nat))
    | [] => some (A, [])
    | (k,t) :: ts =>
      (internAnnotatedNode A t).bind fun p =>
        (internAnnotatedKids p.1 ts).map fun q => (q.1, (k, p.2.toNat) :: q.2)
end

private theorem checkedLayer {A B : HomoiconicArena} (v : A.Valid) (n : ArenaNode24)
    {h : CamHandle} (ok : A.internNode24? n = some (B,h)) :
    B.Valid ∧ A.Extends B ∧ h.toNat < B.nodes.size ∧
      B.unfoldNode24 B.nodes.size h.toNat = unfoldLayer24 (A.unfoldNode24 A.nodes.size) n := by
  obtain ⟨⟨sc, cap⟩, res⟩ := (internNode24?_spec _ _ _).mp ok
  have hs := unfoldNode24_internNode24_roundtrip A v n sc cap
  rw [res] at hs
  exact hs

mutual
  theorem internAnnotatedNode_roundtrip (t : UnfoldedNode24) {A B : HomoiconicArena}
      (v : A.Valid) {h : CamHandle} (ok : A.internAnnotatedNode t = some (B,h)) :
      B.Valid ∧ A.Extends B ∧ h.toNat < B.nodes.size ∧
        B.unfoldNode24 B.nodes.size h.toNat = some t := by
    cases t with
    | bvar i b => exact checkedLayer v (.bvar i b) ok
    | opNode op ts w b =>
      rw [internAnnotatedNode, Option.bind_eq_some_iff] at ok
      obtain ⟨⟨D, refs⟩, kids, top⟩ := ok
      obtain ⟨vd, ad, read⟩ := internAnnotatedKids_roundtrip ts v kids
      obtain ⟨vb, db, lt, atB⟩ := checkedLayer vd (.opNode op refs w b) top
      have hd := read D ⟨Nat.le_refl _, fun _ _ => rfl⟩
      exact ⟨vb, ad.trans db, lt, by
        rw [atB]; simp only [unfoldLayer24, mapLayer24, hd, Option.map_some]⟩

  private theorem internAnnotatedKids_roundtrip (ts : List (Nat × UnfoldedNode24))
      {A B : HomoiconicArena} (v : A.Valid) {refs : List (Nat × Nat)}
      (ok : internAnnotatedKids A ts = some (B, refs)) :
      B.Valid ∧ A.Extends B ∧
      ∀ C : HomoiconicArena, B.Extends C →
        gatherKids24 (refs.map fun p => (p.1, C.unfoldNode24 C.nodes.size p.2)) = some ts := by
    cases ts with
    | nil =>
      simp only [internAnnotatedKids, Option.some.injEq, Prod.mk.injEq] at ok
      obtain ⟨rfl, rfl⟩ := ok
      exact ⟨v, ⟨Nat.le_refl _, fun _ _ => rfl⟩, fun _ _ => rfl⟩
    | cons p ts =>
      rcases p with ⟨k,t⟩
      rw [internAnnotatedKids, Option.bind_eq_some_iff] at ok
      obtain ⟨⟨D,h⟩, first, rest⟩ := ok
      obtain ⟨vd, ad, lt, atD⟩ := internAnnotatedNode_roundtrip t v first
      simp only [Option.map_eq_some_iff, Prod.exists, Prod.mk.injEq] at rest
      obtain ⟨_, tail, okTail, rfl, rfl⟩ := rest
      obtain ⟨vb, db, read⟩ := internAnnotatedKids_roundtrip ts vd okTail
      refine ⟨vb, ad.trans db, ?_⟩
      intro C bc
      have dc := db.trans bc
      have he := (unfoldNode24_extends vd dc _ _ _ lt lt (Nat.lt_of_lt_of_le lt dc.size)).symm.trans atD
      simp only [List.map_cons, he, gatherKids24, read C bc, Option.map_some]
end

private theorem reuseSlot {A : HomoiconicArena} (v : A.Valid)
    (room : A.nodes.size + 1 < 2147483648) {i : Nat} (hi : i < A.nodes.size) :
    A.internNode24? A.nodes[i] = some (A, CamHandle.ofNat i) := by
  rw [internNode24?_spec]
  refine ⟨⟨scoped_mono (v.scopes i hi) (Nat.le_of_lt hi), room⟩, ?_⟩
  unfold internNode24
  dsimp only
  split
  · rename_i j hj
    obtain ⟨lt, same⟩ := findExactAux_some A _ _ _ hj
    rw [Array.getElem?_eq_getElem lt] at same
    rw [v.unique j i lt hi (Option.some.inj same)]
  · rename_i hn
    exact False.elim (findExactAux_none A _ _ _ v.indexed hn i hi _ _
      (v.summary i hi) (Array.getElem?_eq_getElem hi) rfl rfl)

private theorem reinsertKids (A : HomoiconicArena) (v : A.Valid)
    (read : Nat → Option UnfoldedNode24) (refs : List (Nat × Nat))
    (h : ∀ p ∈ refs, p.2 < A.nodes.size ∧ ∃ t,
      read p.2 = some t ∧ A.internAnnotatedNode t = some (A, CamHandle.ofNat p.2)) :
    ∃ ts, gatherKids24 (refs.map fun (k,i) => (k, read i)) = some ts ∧
      internAnnotatedKids A ts = some (A, refs) := by
  induction refs with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons p ps ih =>
    rcases p with ⟨k,i⟩
    obtain ⟨hi, t, rt, it⟩ := h (k,i) List.mem_cons_self
    obtain ⟨ts, rs, ins⟩ := ih fun p hp => h p (List.mem_cons_of_mem _ hp)
    have he : (CamHandle.ofNat i).toNat = i := by
      unfold CamHandle.toNat CamHandle.ofNat
      rw [UInt32.toNat_ofNat']
      exact Nat.mod_eq_of_lt (Nat.lt_trans (Nat.lt_trans hi v.capacity) (by decide))
    refine ⟨(k,t) :: ts, ?_, ?_⟩
    · simp only [List.map_cons, rt, gatherKids24, rs, Option.map_some]
    · simp only [internAnnotatedKids, it, Option.bind_some, ins, Option.map_some, he]

/-- Re-interning a decoded resident tree is a no-op, including on shared
or hidden subgraphs. The checked API reserves one slot before each lookup. -/
theorem internAnnotatedNode_unfoldNode24_roundtrip (A : HomoiconicArena) (v : A.Valid)
    (room : A.nodes.size + 1 < 2147483648) (fuel i : Nat) (hi : i < A.nodes.size)
    (hf : i < fuel) :
    ∃ t, A.unfoldNode24 fuel i = some t ∧ A.internAnnotatedNode t = some (A, CamHandle.ofNat i) := by
  induction fuel generalizing i with
  | zero => cases hf
  | succ fuel ih =>
    have same := reuseSlot v room hi
    have scope := v.scopes i hi
    rw [unfoldNode24, Array.getElem?_eq_getElem hi]
    cases hn : A.nodes[i] with
    | bvar n b =>
      rw [hn] at same
      exact ⟨.bvar n b, rfl, same⟩
    | opNode op refs w b =>
      rw [hn] at scope same
      obtain ⟨ts, read, ins⟩ := reinsertKids A v (A.unfoldNode24 fuel) refs fun p hp =>
        let child := Nat.lt_trans (scope.2 p hp) hi
        ⟨child, ih p.2 child (Nat.lt_of_lt_of_le (scope.2 p hp) (Nat.le_of_lt_succ hf))⟩
      refine ⟨.opNode op ts w b, ?_, ?_⟩
      · simp only [Option.bind_some, unfoldLayer24, mapLayer24, read, Option.map_some]
      · simp only [internAnnotatedNode, ins, Option.bind_some, same]

/-- Untrusted input boundary. Failure includes either malformed arena,
a missing handle, or different digests. A successful comparison returns
the same proof-carrying result as the typed reduction. -/
@[expose] def compareArenaRoots (A B : HomoiconicArena) (a b : CamHandle) :
    Option (PSum (A.unfoldNode24 A.nodes.size a.toNat = B.unfoldNode24 B.nodes.size b.toNat)
      (CompressionWitness384 defaultCompress384
        (A.rootInputs defaultCompress384 A.nodes.size a.toNat)
        (B.rootInputs defaultCompress384 B.nodes.size b.toNat))) :=
  if ok : A.checkHomoiconicArenaValid = true ∧ B.checkHomoiconicArenaValid = true ∧
      a.toNat < A.nodes.size ∧ b.toNat < B.nodes.size ∧ A.digests[a.toNat]? = B.digests[b.toNat]? then
    some (extractCrossArenaCollision A B ((checkHomoiconicArenaValid_iff _).mp ok.1)
      ((checkHomoiconicArenaValid_iff _).mp ok.2.1) a b ok.2.2.1 ok.2.2.2.1 ok.2.2.2.2)
  else none

theorem compareArenaRoots_isSome (A B : HomoiconicArena) (a b : CamHandle) :
    (compareArenaRoots A B a b).isSome = true ↔
      A.Valid ∧ B.Valid ∧ a.toNat < A.nodes.size ∧ b.toNat < B.nodes.size ∧
      A.digests[a.toNat]? = B.digests[b.toNat]? := by
  unfold compareArenaRoots
  rw [← checkHomoiconicArenaValid_iff, ← checkHomoiconicArenaValid_iff]
  split
  · exact iff_of_true rfl (by assumption)
  · exact iff_of_false (by intro hk; cases hk) (by assumption)

/-- The checked API returns exactly the certificate established by the
two-root binding proof on accepted inputs. -/
theorem compareArenaRoots_spec (A B : HomoiconicArena) (a b : CamHandle)
    (r : PSum (A.unfoldNode24 A.nodes.size a.toNat = B.unfoldNode24 B.nodes.size b.toNat)
      (CompressionWitness384 defaultCompress384 (A.rootInputs defaultCompress384 A.nodes.size a.toNat)
        (B.rootInputs defaultCompress384 B.nodes.size b.toNat))) :
    compareArenaRoots A B a b = some r ↔
      ∃ (va : A.Valid) (vb : B.Valid) (ha : a.toNat < A.nodes.size) (hb : b.toNat < B.nodes.size)
        (h : A.digests[a.toNat]? = B.digests[b.toNat]?),
        extractCrossArenaCollision A B va vb a b ha hb h = r := by
  constructor
  · intro ok
    obtain ⟨va, vb, ha, hb, h⟩ := (compareArenaRoots_isSome A B a b).mp (by rw [ok]; rfl)
    refine ⟨va, vb, ha, hb, h, ?_⟩
    unfold compareArenaRoots at ok
    split at ok
    · exact Option.some.inj ok
    · cases ok
  · rintro ⟨va, vb, ha, hb, h, rfl⟩
    unfold compareArenaRoots
    split
    · rfl
    · rename_i bad
      exact False.elim (bad ⟨(checkHomoiconicArenaValid_iff A).mpr va,
        (checkHomoiconicArenaValid_iff B).mpr vb, ha, hb, h⟩)

/-- Even an open hidden variable with an unbounded index is always
admissible given space, and its visibility bit survives readback. -/
theorem internAnnotatedNode_hidden_bvar (A : HomoiconicArena) (v : A.Valid)
    (i : Nat) (room : A.nodes.size + 1 < 2147483648) :
    ∃ B h, A.internAnnotatedNode (.bvar i true) = some (B, h) ∧
      B.Valid ∧ B.unfoldNode24 B.nodes.size h.toNat = some (.bvar i true) := by
  have ok : A.internAnnotatedNode (.bvar i true) = some (A.internNode24 (.bvar i true)) := by
    rw [internAnnotatedNode, internNode24?_spec]
    exact ⟨⟨trivial, room⟩, rfl⟩
  obtain ⟨vb, _, _, read⟩ := internAnnotatedNode_roundtrip (.bvar i true) v ok
  exact ⟨_, _, ok, vb, read⟩

/-- End-to-end binding for independently interned annotated trees. -/
theorem internAnnotatedNode_binding {A B A' B' : HomoiconicArena} (va : A.Valid) (vb : B.Valid)
    (s t : UnfoldedNode24) (a b : CamHandle)
    (hs : A.internAnnotatedNode s = some (A', a)) (ht : B.internAnnotatedNode t = some (B', b))
    (h : A'.digests[a.toNat]? = B'.digests[b.toNat]?) :
    s = t ∨ CollisionBetween defaultCompress384
      (A'.rootInputs defaultCompress384 A'.nodes.size a.toNat)
      (B'.rootInputs defaultCompress384 B'.nodes.size b.toNat) := by
  obtain ⟨va', _, ha, ra⟩ := internAnnotatedNode_roundtrip s va hs
  obtain ⟨vb', _, hb, rb⟩ := internAnnotatedNode_roundtrip t vb ht
  rcases arenaNodeDigest_crossArena_binding_pointed A' B' va' vb' a b ha hb h with eq | ⟨c,_⟩
  · exact .inl (Option.some.inj (ra.symm.trans (eq.trans rb)))
  · exact .inr c.pointed

/-- Nine field-specific regression pairs, all evaluated by the kernel. -/
theorem arenaDigest384_distinguishes_all_9_classes :
    let d := computeNodeDigest384 defaultCompress384 #[⟨1, 2, 3, 4, 5, 6⟩, ⟨7, 8, 9, 10, 11, 12⟩]
    let bin := fun b w => d (.opNode (.kernel (.Prim64 (.bin b))) [(0, 0), (0, 1)] w)
    d (.bvar 0) ≠ d (.bvar 1) ∧
    bin .add 1 ≠ bin .mul 1 ∧
    d (.opNode (.kernel (.Prim64 (.lit 1))) []) ≠ d (.opNode (.kernel (.Prim64 (.lit 2))) []) ∧
    bin .add 1 ≠ bin .add 2 ∧
    d (.opNode (.parCommit [1] false) [(0, 0), (0, 1)]) ≠
      d (.opNode (.parCommit [2] false) [(0, 0), (0, 1)]) ∧
    d (.bvar 0) ≠ d (.bvar 0 true) ∧
    d (.opNode (.kernel (.Shift .downPos)) [(0, 0)]) ≠
      d (.opNode (.kernel (.Shift .upNeg)) [(0, 0)]) ∧
    d (.opNode (.squeezeChal .gf2_64 1) [(1, 0)]) ≠
      d (.opNode (.squeezeChal .fp61 1) [(1, 0)]) ∧
    d (.opNode (.kernel (.Cocase [1])) [(1, 0)]) ≠
      d (.opNode (.kernel (.Cocase [2])) [(2, 0)]) := by
  exact ⟨arenaDigestVariables.1,
    arenaDigestPrimitives.1,
    arenaDigestPrimitives.2,
    arenaDigestPayload.1,
    arenaDigestPayload.2,
    arenaDigestVariables.2,
    arenaDigestEffects.1,
    arenaDigestEffects.2,
    arenaDigestBinders⟩

end HomoiconicArena
end Aurora.Core.ABT
end
