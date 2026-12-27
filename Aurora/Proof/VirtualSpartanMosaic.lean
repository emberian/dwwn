module
/-
Copyright (c) 2026. Released under the GNU Affero General Public License v3.0.
-/
public import Aurora.Proof.VirtualReduction
public import Aurora.Proof.TensorCarryKeyWeight
public import Aurora.Proof.MosaicOpening
import all Aurora.Exec.JaggedOpening

/-!
# A virtual router with one Mosaic opening

The public statement fixes the routing progression, layout, coefficients,
evaluation claim, and commitment to the packed inputs. The wire format
contains pairs of field elements followed by a single scheduled opening.
Each pair is absorbed before its challenge is used. The matrix and input
tables occur only in the specification and prover.
-/

set_option autoImplicit false
public section
namespace Aurora.Proof.VirtualSpartanMosaic

open Aurora.Prelude Aurora.Exec Aurora.Exec.FieldsSoA
open Aurora.Exec.Scaled (W limbs)
open Aurora.Proof.MBP Aurora.Proof.JaggedRound Aurora.Proof.MosaicHolography
open Aurora.Proof.TensorCarryKeyWeight
open Aurora.Exec.JaggedOpening (natWords replay)
open Aurora.Exec.Circuit384 (gf192_cancel)

variable {L : MosaicSubcubeLayout} {k : Nat}
local notation "F" => gf192RingModel

/-- The key and all relation parameters come from the verifier. -/
structure RootStatement (L : MosaicSubcubeLayout) (k : Nat) where
  segment : VirtualDerivedSegment W L k
  off : Nat
  base : Nat
  count : Nat
  strideX : Nat
  strideY : Nat
  mono : Bool
  α : Fin k → W
  value : W

namespace RootStatement

variable (s : RootStatement L k)

@[expose] def router : Matrix W k :=
  progressionMatrix F k s.off s.base s.count s.strideX s.strideY s.mono

@[expose] def checkHolo (h : HoloStructureClaim W k) : Bool :=
  hash256EqB h.vk s.segment.vk &&
  decide (evalStridedCarryFast F h.alpha h.beta s.off s.base s.count
    s.strideX s.strideY s.mono = h.gamma)

theorem checkHolo_iff (h : HoloStructureClaim W k) :
    s.checkHolo h = true ↔ h.vk = s.segment.vk ∧ h.Holds F s.router := by
  rw [checkHolo, Bool.and_eq_true, hash256EqB_eq_true_iff, decide_eq_true_eq,
    evalStridedCarryFast_eq_mle2 F h.alpha h.beta s.off s.base s.count s.strideX s.strideY s.mono]
  rfl

/-- The words absorbed before the first message. They bind every
coordinate, including offsets and counts that exceed a machine word. -/
@[expose] def frame : List UInt64 :=
  let vk := s.segment.vk
  let layout := L.segments.toList.flatMap fun a =>
    natWords a.numVars ++ natWords a.suffix.size ++
      a.suffix.toList.map fun b => (if b then 1 else 0 : UInt64)
  let sources := s.segment.sources.flatMap fun a => natWords a.i.val ++ limbs a.coeff
  [vk.w0,vk.w1,vk.w2,vk.w3] ++ natWords L.ambientVars ++ natWords L.segments.size ++
    layout ++ natWords s.segment.sources.length ++ sources ++
    [k, s.off, s.base, s.count, s.strideX, s.strideY].flatMap natWords ++
    [if s.mono then 1 else 0] ++ (List.ofFn s.α).flatMap limbs ++ limbs s.value

@[expose] def seed (root : Digest384) : Digest384 :=
  CircuitFS.step root 0x4d4f535649525431 s.frame

@[expose] def receiver := reduceVirtualToMosaicAndHolo F s.segment s.α

private theorem limbs_append_inj (x y : W) (xs ys : List UInt64)
    (h : Aurora.Exec.Scaled.limbs x ++ xs = Aurora.Exec.Scaled.limbs y ++ ys) :
    x = y ∧ xs = ys := by
  obtain ⟨x0, x1, x2⟩ := x
  obtain ⟨y0, y1, y2⟩ := y
  simp only [Aurora.Exec.Scaled.limbs, List.cons_append, List.nil_append, List.cons.injEq] at h
  obtain ⟨rfl, rfl, rfl, rfl⟩ := h
  exact ⟨rfl, rfl⟩

private theorem source_append_inj (a b : Source W L k) (xs ys : List UInt64)
    (h : (natWords a.i.val ++ Aurora.Exec.Scaled.limbs a.coeff) ++ xs =
      (natWords b.i.val ++ Aurora.Exec.Scaled.limbs b.coeff) ++ ys) : a = b ∧ xs = ys := by
  rw [List.append_assoc, List.append_assoc] at h
  obtain ⟨index, tail⟩ := Aurora.Exec.JaggedOpening.natWords_append_inj _ _ _ _ h
  obtain ⟨coeff, rest⟩ := limbs_append_inj _ _ _ _ tail
  obtain ⟨ai, aw, ac⟩ := a
  obtain ⟨bi, bw, bc⟩ := b
  have slot : ai = bi := Fin.ext index
  subst slot
  have same : ac = bc := coeff
  subst same
  exact ⟨rfl, rest⟩

private theorem flatMap_append_inj {α : Type} (f : α → List UInt64)
    (inj : ∀ a b xs ys, f a ++ xs = f b ++ ys → a = b ∧ xs = ys) :
    ∀ (as bs : List α) (xs ys : List UInt64), as.length = bs.length →
      as.flatMap f ++ xs = bs.flatMap f ++ ys → as = bs ∧ xs = ys
  | [], [], _, _, _, h => ⟨rfl, h⟩
  | [], _ :: _, _, _, len, _ => by simp at len
  | _ :: _, [], _, _, len, _ => by simp at len
  | a :: as, b :: bs, xs, ys, len, h => by
    rw [List.flatMap_cons, List.flatMap_cons, List.append_assoc, List.append_assoc] at h
    obtain ⟨head, tail⟩ := inj a b _ _ h
    obtain ⟨rest, out⟩ := flatMap_append_inj f inj as bs xs ys (Nat.succ.inj len) tail
    exact ⟨by rw [head, rest], out⟩

/-- The absorbed frame determines the statement. For one layout and one
width, two statements with different keys, sources, coefficients,
progressions, modes, row points or claimed values are absorbed as different
word lists, so they reach the first challenge through different queries. -/
theorem frame_injective (s t : RootStatement L k) (h : s.frame = t.frame) : s = t := by
  obtain ⟨⟨⟨a0,a1,a2,a3⟩, sv, ss⟩, soff, sbase, scount, sx, sy, smono, sα, sval⟩ := s
  obtain ⟨⟨⟨b0,b1,b2,b3⟩, tv, ts⟩, toff, tbase, tcount, tx, ty, tmono, tα, tval⟩ := t
  simp only [frame, List.append_assoc, List.cons_append, List.nil_append, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.cons.injEq] at h
  obtain ⟨w0, w1, w2, w3, h⟩ := h
  have h := List.append_cancel_left (List.append_cancel_left (List.append_cancel_left h))
  obtain ⟨len, h⟩ := Aurora.Exec.JaggedOpening.natWords_append_inj _ _ _ _ h
  obtain ⟨sources, h⟩ := flatMap_append_inj _ source_append_inj ss ts _ _ len h
  obtain ⟨-, h⟩ := Aurora.Exec.JaggedOpening.natWords_append_inj _ _ _ _ h
  obtain ⟨off, h⟩ := Aurora.Exec.JaggedOpening.natWords_append_inj _ _ _ _ h
  obtain ⟨base, h⟩ := Aurora.Exec.JaggedOpening.natWords_append_inj _ _ _ _ h
  obtain ⟨count, h⟩ := Aurora.Exec.JaggedOpening.natWords_append_inj _ _ _ _ h
  obtain ⟨strideX, h⟩ := Aurora.Exec.JaggedOpening.natWords_append_inj _ _ _ _ h
  obtain ⟨strideY, h⟩ := Aurora.Exec.JaggedOpening.natWords_append_inj _ _ _ _ h
  obtain ⟨mono, h⟩ := List.cons.inj h
  obtain ⟨point, value⟩ := flatMap_append_inj _ limbs_append_inj (List.ofFn sα) (List.ofFn tα)
    _ _ (by rw [List.length_ofFn, List.length_ofFn]) h
  have hm : smono = tmono := by
    cases smono <;> cases tmono <;> first | rfl | simp at mono
  have ha : sα = tα := by
    funext i
    have e := congrArg (fun l : List W => l[i.val]?) point
    simpa [i.isLt] using e
  have hv : sval = tval :=
    (limbs_append_inj sval tval [] [] (by rw [List.append_nil, List.append_nil]; exact value)).1
  subst w0 w1 w2 w3 sources off base count strideX strideY hm ha hv
  rfl

/-- Statements with different frames have different seeds unless the
sponge step itself collides on the two word lists. -/
theorem seed_binding (s t : RootStatement L k) (root : Digest384)
    (h : s.seed root = t.seed root) :
    s = t ∨ (s.frame ≠ t.frame ∧
      CircuitFS.step root 0x4d4f535649525431 s.frame =
        CircuitFS.step root 0x4d4f535649525431 t.frame) := by
  by_cases same : s.frame = t.frame
  · exact .inl (frame_injective s t same)
  · exact .inr ⟨same, h⟩

private theorem boolWords_append_inj :
    ∀ (as bs : List Bool) (xs ys : List UInt64),
      as.length = bs.length →
      as.map (fun b => (if b then 1 else 0 : UInt64)) ++ xs =
        bs.map (fun b => (if b then 1 else 0 : UInt64)) ++ ys →
      as = bs ∧ xs = ys
  | [], [], _, _, _, h => ⟨rfl, h⟩
  | [], _ :: _, _, _, len, _ => by simp at len
  | _ :: _, [], _, _, len, _ => by simp at len
  | a :: as, b :: bs, xs, ys, len, h => by
    simp only [List.map_cons, List.cons_append, List.cons.injEq] at h
    have hab : a = b := by cases a <;> cases b <;> first | rfl | simp at h
    obtain ⟨rest, out⟩ := boolWords_append_inj as bs xs ys (Nat.succ.inj len) h.2
    exact ⟨by rw [hab, rest], out⟩

private theorem segSpec_append_inj (a b : MosaicSegmentSpec) (xs ys : List UInt64)
    (h : (natWords a.numVars ++ (natWords a.suffix.size ++
           a.suffix.toList.map fun bit => (if bit then 1 else 0 : UInt64))) ++ xs =
         (natWords b.numVars ++ (natWords b.suffix.size ++
           b.suffix.toList.map fun bit => (if bit then 1 else 0 : UInt64))) ++ ys) :
    a = b ∧ xs = ys := by
  simp only [List.append_assoc] at h
  obtain ⟨hVars, h⟩ := Aurora.Exec.JaggedOpening.natWords_append_inj _ _ _ _ h
  obtain ⟨hSz, h⟩ := Aurora.Exec.JaggedOpening.natWords_append_inj _ _ _ _ h
  have hLen : a.suffix.toList.length = b.suffix.toList.length := by
    rw [Array.length_toList, Array.length_toList]
    exact hSz
  obtain ⟨hSufList, hRest⟩ := boolWords_append_inj a.suffix.toList b.suffix.toList xs ys hLen h
  rcases a with ⟨av, asuf⟩
  rcases b with ⟨bv, bsuf⟩
  dsimp only at hVars hSufList
  subst hVars
  have hArr : asuf = bsuf := by
    rw [← Array.toArray_toList (xs := asuf), ← Array.toArray_toList (xs := bsuf), hSufList]
  subst hArr
  exact ⟨rfl, hRest⟩

private theorem rawSource_append_inj (a b : Nat × W) (xs ys : List UInt64)
    (h : (natWords a.1 ++ Aurora.Exec.Scaled.limbs a.2) ++ xs =
         (natWords b.1 ++ Aurora.Exec.Scaled.limbs b.2) ++ ys) :
    a = b ∧ xs = ys := by
  rw [List.append_assoc, List.append_assoc] at h
  obtain ⟨hIdx, h⟩ := Aurora.Exec.JaggedOpening.natWords_append_inj _ _ _ _ h
  obtain ⟨hCoeff, hRest⟩ := limbs_append_inj _ _ _ _ h
  rcases a with ⟨ai, ac⟩
  rcases b with ⟨bi, bc⟩
  dsimp only at hIdx hCoeff
  subst hIdx hCoeff
  exact ⟨rfl, hRest⟩

/-- Full cross-layout, cross-width injectivity of `RootStatement.frame`: two statements with
potentially different `MosaicSubcubeLayout`s `L₁, L₂` and widths `k₁, k₂` share a frame word list
iff `L₁ = L₂`, `k₁ = k₂`, and `HEq s₁ s₂`. -/
theorem frame_full_injective {L₁ L₂ : MosaicSubcubeLayout} {k₁ k₂ : Nat}
    (s₁ : RootStatement L₁ k₁) (s₂ : RootStatement L₂ k₂)
    (h : s₁.frame = s₂.frame) :
    L₁ = L₂ ∧ k₁ = k₂ ∧ HEq s₁ s₂ := by
  have hRaw := h
  simp only [frame, List.append_assoc, List.cons_append, List.nil_append,
    List.flatMap_cons, List.flatMap_nil, List.cons.injEq] at hRaw
  obtain ⟨_, _, _, _, hRaw⟩ := hRaw
  obtain ⟨hAmb, hRaw⟩ := Aurora.Exec.JaggedOpening.natWords_append_inj _ _ _ _ hRaw
  obtain ⟨hSegCnt, hRaw⟩ := Aurora.Exec.JaggedOpening.natWords_append_inj _ _ _ _ hRaw
  have hSegLen : L₁.segments.toList.length = L₂.segments.toList.length := by
    rw [Array.length_toList, Array.length_toList]
    exact hSegCnt
  obtain ⟨hSegs, hRaw⟩ := flatMap_append_inj _ segSpec_append_inj
    L₁.segments.toList L₂.segments.toList _ _ hSegLen hRaw
  have hLayout : L₁ = L₂ := by
    rcases L₁ with ⟨amb₁, segs₁⟩
    rcases L₂ with ⟨amb₂, segs₂⟩
    dsimp only at hAmb hSegs
    subst hAmb
    have hArr : segs₁ = segs₂ := by
      rw [← Array.toArray_toList (xs := segs₁), ← Array.toArray_toList (xs := segs₂), hSegs]
    subst hArr
    rfl
  subst hLayout
  obtain ⟨hSrcLen, hRaw⟩ := Aurora.Exec.JaggedOpening.natWords_append_inj _ _ _ _ hRaw
  have hMapEq : ∀ {k' : Nat} (ss : List (Source W L₁ k')),
      ss.flatMap (fun a => natWords a.i.val ++ Aurora.Exec.Scaled.limbs a.coeff) =
      (ss.map fun a => (a.i.val, a.coeff)).flatMap
        (fun p => natWords p.1 ++ Aurora.Exec.Scaled.limbs p.2) := by
    intro k' ss
    induction ss with
    | nil => rfl
    | cons _ _ ih => simp only [List.flatMap_cons, List.map_cons, ih]
  rw [hMapEq s₁.segment.sources, hMapEq s₂.segment.sources] at hRaw
  obtain ⟨_, hRaw⟩ := flatMap_append_inj _ rawSource_append_inj
    (s₁.segment.sources.map fun a => (a.i.val, a.coeff))
    (s₂.segment.sources.map fun a => (a.i.val, a.coeff))
    _ _ (by rw [List.length_map, List.length_map]; exact hSrcLen) hRaw
  obtain ⟨hk, _⟩ := Aurora.Exec.JaggedOpening.natWords_append_inj k₁ k₂ _ _ hRaw
  subst hk
  exact ⟨rfl, rfl, heq_of_eq (frame_injective s₁ s₂ h)⟩

private theorem rootWords_append_inj (a b : Digest384) (xs ys : List UInt64)
    (h : CircuitFS.words a ++ xs = CircuitFS.words b ++ ys) : a = b ∧ xs = ys := by
  rcases a with ⟨a0, a1, a2, a3, a4, a5⟩
  rcases b with ⟨b0, b1, b2, b3, b4, b5⟩
  simp only [CircuitFS.words, List.cons_append, List.nil_append, List.cons.injEq] at h
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
  exact ⟨rfl, rfl⟩

/-- Cross-root, cross-layout, cross-width Fiat–Shamir seed binding: any two distinct
`(root, L, k, s)` tuples reach distinct initial sponge digests unless `CircuitFS.step`
collides on two distinct duplex input frames. -/
theorem seed_full_binding {L₁ L₂ : MosaicSubcubeLayout} {k₁ k₂ : Nat}
    (s₁ : RootStatement L₁ k₁) (s₂ : RootStatement L₂ k₂)
    (root₁ root₂ : Digest384)
    (h : s₁.seed root₁ = s₂.seed root₂) :
    (root₁ = root₂ ∧ L₁ = L₂ ∧ k₁ = k₂ ∧ HEq s₁ s₂) ∨
    (CircuitFS.words root₁ ++ s₁.frame ≠ CircuitFS.words root₂ ++ s₂.frame ∧
     CircuitFS.step root₁ 0x4d4f535649525431 s₁.frame =
       CircuitFS.step root₂ 0x4d4f535649525431 s₂.frame) := by
  by_cases hSame : CircuitFS.words root₁ ++ s₁.frame = CircuitFS.words root₂ ++ s₂.frame
  · obtain ⟨hRoot, hFrame⟩ := rootWords_append_inj root₁ root₂ _ _ hSame
    obtain ⟨hL, hk, hS⟩ := frame_full_injective s₁ s₂ hFrame
    exact .inl ⟨hRoot, hL, hk, hS⟩
  · exact .inr ⟨hSame, h⟩

/-- The receiver determines the header length. -/
@[expose] def readProof (raw : ByteArray) : Option (List (W × W) × ByteArray) := do
  let n := s.receiver.N
  if k ≤ 18 ∧ 0 < L.ambientVars ∧ L.ambientVars ≤ 18 ∧ s.strideX ≤ 32 ∧
      s.strideY ≤ 32 ∧ 48*n ≤ raw.size ∧ raw.size ≤ 48*n + mosaicOpeningByteCap then
    let header ← WitnessFree.bytesToWordsLEArray (raw.extract 0 (48*n))
    let (pairs, []) ← Circuit384.Wire.many Circuit384.Wire.readPair n header | none
    return (pairs, raw.extract (48*n) raw.size)
  else none

@[expose] def verifyPairs (root : Digest384) (pairs : List (W × W)) (opening : ByteArray) : Bool :=
  let tr := replay (s.seed root) pairs
  if tr.length = s.receiver.N then
    match s.receiver.run s.value tr with
    | none => false
    | some out =>
      s.checkHolo out.holo && verifyMosaicOpening384 opening root out.pointG out.valueG
  else false

end RootStatement

/-- No witness tables, claimed challenges or external callbacks enter the verifier. -/
@[expose] def verifyRootMosaicDecider384 (raw : ByteArray) (root : Digest384)
    (s : RootStatement L k) : Bool :=
  match s.readProof raw with
  | some (pairs, opening) => s.verifyPairs root pairs opening
  | none => false

/-- An accepting byte stream pins both evaluations to the same replay. -/
theorem verifyRootMosaicDecider384_replay (raw : ByteArray) (root : Digest384)
    (s : RootStatement L k) (ok : verifyRootMosaicDecider384 raw root s = true) :
    ∃ pairs opening out, s.readProof raw = some (pairs, opening) ∧
      (replay (s.seed root) pairs).length = s.receiver.N ∧
      s.receiver.run s.value (replay (s.seed root) pairs) = some out ∧
      out.holo.vk = s.segment.vk ∧ out.holo.Holds F s.router ∧
      verifyMosaicOpening384 opening root out.pointG out.valueG = true := by
  unfold verifyRootMosaicDecider384 at ok
  cases read : s.readProof raw with
  | none => rw [read] at ok; contradiction
  | some pair =>
    obtain ⟨pairs,opening⟩ := pair
    rw [read] at ok
    dsimp only [RootStatement.verifyPairs] at ok
    split at ok
    · rename_i len
      cases ran : s.receiver.run s.value (replay (s.seed root) pairs) with
      | none => rw [ran] at ok; contradiction
      | some out =>
        rw [ran, Bool.and_eq_true, s.checkHolo_iff] at ok
        exact ⟨pairs, opening, out, rfl, len, ran, ok.1.1, ok.1.2, ok.2⟩
    · contradiction


/-- One dead-to-live transition at a challenge sampled from the actual
prefix. For any fixed prefix and message, at most two distinct coins
can revive the assertion, and neither value-only message can do so. -/
@[expose] def RootFlip (s : RootStatement L k) (tables : Tables W)
    (root : Digest384) (pairs : List (W × W)) : Prop :=
  let g := virtualSpartan_rbrGhost F gf192_cancel s.segment s.α tables s.router
  ∃ (p : Transcript W) (msg : W × W) (coin : W) (rest : Transcript W),
    replay (s.seed root) pairs = p ++ (msg,coin) :: rest ∧
    coin = CircuitFS.sample (JaggedOpening.nextRound
      ((p.map Prod.fst).foldl JaggedOpening.nextRound (s.seed root)) msg) ∧
    p.length < s.receiver.N ∧ ¬ g.Live s.value p ∧ g.Live s.value (p ++ [(msg,coin)]) ∧
    ∀ cs : List W, PresSquares.ListNodup cs →
      (∀ c ∈ cs, g.Live s.value (p ++ [(msg,c)])) →
      cs.length ≤ g.badCard p.length ∧ g.badCard p.length ≤ 2

private theorem flip_of_not_clean (s : RootStatement L k) (tables : Tables W)
    (root : Digest384) (pairs : List (W × W))
    (len : (replay (s.seed root) pairs).length = s.receiver.N)
    (bad : ¬ NoRbrRoundFlip
      ((virtualSpartan_rbrGhost F gf192_cancel s.segment s.α tables s.router).Live s.value)
      (replay (s.seed root) pairs)) : RootFlip s tables root pairs := by
  let g := virtualSpartan_rbrGhost F gf192_cancel s.segment s.α tables s.router
  apply Classical.byContradiction
  intro no
  apply bad
  intro p mc rest cut live
  obtain ⟨msg,c⟩ := mc
  apply Classical.byContradiction
  intro dead
  have lt : p.length < s.receiver.N := by
    rw [cut, List.length_append, List.length_cons] at len
    omega
  refine no ⟨p, msg, c, rest, cut, JaggedOpening.replay_at _ _ _ _ _ _ cut,
    lt, dead, live, ?_⟩
  intro cs nd revive
  refine ⟨g.flip_bound s.value p msg lt dead cs nd (fun x hx h => h (revive x hx)), ?_⟩
  change BridgeCut.cospanBadCard (k+1) (fun i => if i < k then 2 else 0)
    (BridgeCut.cospanBadCard L.ambientVars (fun _ => 2)
      (fun i => if i < k+k then 2 else 0)) p.length ≤ 2
  simp only [BridgeCut.cospanBadCard]
  split <;> split <;> first | decide | split <;> decide

/-- An accepted false statement entails a charged transition on the actual
Fiat–Shamir replay, a WHIR event, or a pointed collision on the parsed opening.
The table, salts and child decoders below are quantified for the theorem.
The verifier has only the public commitment and the statement. -/
theorem verifyRootMosaicDecider384_sound (raw : ByteArray) (s : RootStatement L k)
    (tables : Tables W) (salt : Nat → Digest384) (decode : Scaled384.Decoder)
    (decodeSalt : Nat → Digest384 → Nat → Digest384)
    (ok : verifyRootMosaicDecider384 raw
      (commitMosaic384 (packMosaicTable F L tables) salt) s = true) :
    let G := packMosaicTable F L tables
    let root := commitMosaic384 G salt
    mle F (derived F s.segment tables s.router) s.α = s.value ∨
      ∃ pairs opening out, s.readProof raw = some (pairs, opening) ∧
        s.receiver.run s.value (replay (s.seed root) pairs) = some out ∧
        (RootFlip s tables root pairs ∨
         MosaicOpeningEvent false opening G salt out.pointG out.valueG decode decodeSalt ∨
         MosaicOpeningEvent true opening G salt out.pointG out.valueG decode decodeSalt) := by
  intro G root
  obtain ⟨pairs, opening, out, read, len, ran, key, hm, opened⟩ :=
    verifyRootMosaicDecider384_replay raw root s ok
  rcases verifyMosaicOpening384_sound opening G salt out.pointG out.valueG decode decodeSalt
      opened with eq | event
  · by_cases correct : mle F (derived F s.segment tables s.router) s.α = s.value
    · exact .inl correct
    · refine .inr ⟨pairs, opening, out, read, ran, .inl
        (flip_of_not_clean s tables root pairs len ?_)⟩
      exact fun clean => correct (reduceVirtual_sound F gf192_cancel s.segment s.α tables
        s.router s.value _ out len ran eq.symm key hm clean)
  · exact .inr ⟨pairs, opening, out, read, ran, .inr event⟩


open Aurora.Exec.JaggedOpening (nextRound sendRounds)
open Aurora.Exec.Circuit384.Wire (pairWords readPair many_read flat_size)

/-- The fixed-size pair header and the variable-size opening are recovered
separately, including when the proof contains zero routing rounds. -/
theorem RootStatement.readProof_roundtrip (s : RootStatement L k)
    (pairs : List (W × W)) (opening : ByteArray)
    (hk : k ≤ 18) (lo : 0 < L.ambientVars) (hi : L.ambientVars ≤ 18)
    (sx : s.strideX ≤ 32) (sy : s.strideY ≤ 32)
    (len : pairs.length = s.receiver.N) (cap : opening.size ≤ mosaicOpeningByteCap) :
    s.readProof ((wordsLE (pairs.flatMap pairWords)).toByteArray ++ opening) =
      some (pairs, opening) := by
  let header := (wordsLE (pairs.flatMap pairWords)).toByteArray
  have size : header.size = 48 * s.receiver.N := by
    unfold header
    rw [List.size_toByteArray, wordsLE_len, flat_size pairWords 6 pairs (fun _ _ => rfl), len]
    omega
  have total : (header ++ opening).size = 48 * s.receiver.N + opening.size := by
    rw [ByteArray.size_append, size]
  have lower : 48 * s.receiver.N ≤ (header ++ opening).size := by omega
  have upper : (header ++ opening).size ≤ 48 * s.receiver.N + mosaicOpeningByteCap := by omega
  have pre : (header ++ opening).extract 0 (48 * s.receiver.N) = header :=
    ByteArray.extract_append_eq_left size.symm
  have post : (header ++ opening).extract (48 * s.receiver.N) (header ++ opening).size =
      opening := ByteArray.extract_append_eq_right size.symm ByteArray.size_append
  have read := many_read readPair pairWords pairs (fun _ _ _ => rfl) []
  rw [List.append_nil, len] at read
  change s.readProof (header ++ opening) = _
  simp only [RootStatement.readProof, hk, lo, hi, sx, sy, lower, upper, and_self,
    ↓reduceIte, pre, post, header, WitnessFree.bytesToWordsLEArray_wordsLE,
    Option.bind_eq_bind, Option.bind_some, read]
  rfl

private theorem replay_append (seed : Digest384) (xs ys : List (W × W)) :
    replay seed (xs ++ ys) = replay seed xs ++ replay (xs.foldl nextRound seed) ys := by
  induction xs generalizing seed with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append, List.foldl_cons, replay, ih]

private theorem replay_length (seed : Digest384) (xs : List (W × W)) :
    (replay seed xs).length = xs.length := by
  induction xs generalizing seed with
  | nil => rfl
  | cons x xs ih => rw [replay, List.length_cons, ih, List.length_cons]

/-- The actual Fiat–Shamir tape gives exactly the honest product equation.
No condition on the challenge distribution is needed for completeness. -/
private theorem replay_product {n : Nat} (f g : Table W n)
    (fast : (Fin n → W) → W) (correct : ∀ z, fast z = mle F g z) (seed : Digest384) :
    let tr := replay seed (sendRounds (honest F f g) n seed [])
    tr.length = n ∧ gf192RingModel.mul (mle F f (point F tr)) (fast (point F tr)) =
      claim F (productSum F f g) tr := by
  intro tr
  have spec : tr.length = n ∧ PresSquares.play (honest F f g) (tr.map Prod.snd) = tr :=
    JaggedOpening.replay_send _ _ _ []
  have h := jaggedPcs_sumcheck_complete F f g fast correct (tr.map Prod.snd)
    ((List.length_map _).trans spec.1)
  dsimp only at h
  rw [spec.2] at h
  exact of_decide_eq_true h

/-- The sender retains the three challenge points so both terminal
weights can be tested before serializing the opening. Only the pairs
and the opening enter the proof. -/
structure RootMessages (L : MosaicSubcubeLayout) (k : Nat) where
  pairs : List (W × W)
  routing : HoloStructureClaim W k
  z : Fin L.ambientVars → W
  w : Fin (k+k) → W

@[expose] def RootMessages.Nondegenerate (r : RootMessages L k)
    (d : VirtualDerivedSegment W L k) : Prop :=
  mosaicBatchEqFast F L (lifted F d r.routing.beta) r.z ≠ gf192Zero ∧
  holoBatchEqFast F d.vk [(gf192One, r.routing)] r.w ≠ gf192Zero

instance (r : RootMessages L k) (d : VirtualDerivedSegment W L k) :
    Decidable (r.Nondegenerate d) := by
  unfold RootMessages.Nondegenerate
  infer_instance

private theorem product_nonzero (a b : W) (ha : a ≠ gf192Zero) (hb : b ≠ gf192Zero) :
    gf192RingModel.mul a b ≠ gf192Zero := by
  intro h
  exact ha (gf192_cancel _ _ _ hb (h.trans (gf192RingModel.zero_mul b).symm))

/-- In characteristic two the equality factor vanishes exactly on the
coordinate hyperplane a + b = 1. -/
private theorem coordinate_zero (a b : W) :
    eqCoordFactor F a b = gf192Zero ↔ gf192RingModel.add a b = gf192One := by
  let D := gf192RingModel
  have double (x : W) : D.add x x = D.zero := D.add_left_neg x
  change D.add (D.mul (D.add D.one a) (D.add D.one b)) (D.mul a b) = D.zero ↔ _
  rw [D.left_distrib,D.mul_one,D.right_distrib,D.one_mul,
    D.add_assoc _ _ (D.mul a b),D.add_assoc b,double,D.add_zero,D.add_assoc]
  exact ⟨fun h => (D.neg_unique h).symm,fun h => by rw [h]; exact double _⟩

private theorem eqPoint_nonzero {n : Nat} (x y : Fin n → W)
    (avoid : ∀ i, gf192RingModel.add (x i) (y i) ≠ gf192One) :
    evalPointEqFast F x y ≠ gf192Zero := by
  have loop (m i : Nat) (u : W) (hu : u ≠ gf192Zero) :
      evalPointEqLoop F n x y m i u ≠ gf192Zero := by
    induction m generalizing i u with
    | zero => exact hu
    | succ m ih =>
      rw [evalPointEqLoop]
      split
      · exact ih _ _ (product_nonzero _ _ hu (fun h => avoid _ ((coordinate_zero _ _).mp h)))
      · exact hu
  exact loop n 0 gf192One (gf192_ne_zero_of_w0 (x := gf192One) (by decide))

/-- For a single nonzero source, it suffices to exclude explicit
coordinate hyperplanes at the two terminal points. This applies equally
to the points actually generated by the sender. -/
theorem RootMessages.single_source_nondegenerate (r : RootMessages L k)
    (d : VirtualDerivedSegment W L k) (src : Source W L k)
    (one : d.sources = [src]) (coeff : src.coeff ≠ gf192Zero)
    (key : r.routing.vk = d.vk)
    (packed : ∀ i, gf192RingModel.add (liftMosaicEvalPoint F L.ambientVars
      L.segments[src.i.val] (Array.ofFn r.routing.beta) i) (r.z i) ≠ gf192One)
    (structurePoint : ∀ i, gf192RingModel.add (packPairVec r.routing.alpha r.routing.beta i)
      (r.w i) ≠ gf192One) : r.Nondegenerate d := by
  constructor
  · simp only [lifted, one, List.map_cons,List.map_nil,mosaicBatchEqFast,
      Array.getElem?_eq_getElem src.i.isLt, gf192RingModel.add_zero]
    exact product_nonzero _ _ coeff (eqPoint_nonzero _ _ packed)
  · have same := (hash256EqB_eq_true_iff _ _).mpr key
    simp only [holoBatchEqFast, same, ↓reduceIte, gf192RingModel.add_zero]
    exact product_nonzero _ _ (gf192_ne_zero_of_w0 (x := gf192One) (by decide)) (eqPoint_nonzero _ _ structurePoint)

/-- Generate the three product transcripts in order. Each new phase
continues the preceding phase's sponge state. -/
@[expose] def RootStatement.send (s : RootStatement L k) (tables : Tables W)
    (root : Digest384) : RootMessages L k :=
  let G := packMosaicTable F L tables
  let X := mixture F s.segment tables
  let seed := s.seed root
  let ps := sendRounds (honest F X (rowWeight F s.router s.α)) k seed []
  let β := point F (m := k) (replay seed ps)
  let γ := evalStridedCarryFast F s.α β s.off s.base s.count s.strideX s.strideY s.mono
  let split := (mle F X β, γ)
  let sg := nextRound (ps.foldl nextRound seed) split
  let qs := sendRounds (honest F G
    (mosaicBatchEqWeight F L (lifted F s.segment β))) L.ambientVars sg []
  let z := point F (m := L.ambientVars) (replay sg qs)
  let sh := qs.foldl nextRound sg
  let cl : HoloStructureClaim W k := ⟨s.segment.vk, s.α, β, γ⟩
  let hs := sendRounds (honest F (flattenHoloMatrix s.router)
    (holoBatchEqWeight F s.segment.vk [(gf192One, cl)])) (k+k) sh []
  let w := point F (m := k+k) (replay sh hs)
  let val := evalStridedCarryFast F (splitHoloAlpha w) (splitHoloBeta w)
    s.off s.base s.count s.strideX s.strideY s.mono
  ⟨ps ++ [split] ++ qs ++ hs ++ [(mle F G z, val)], cl, z, w⟩

/-- Reference sender for the entire wire format. It enumerates Boolean
tables for the sumcheck messages. The verifier does no such work.
Zero terminal weights require retrying with a fresh commitment, provided
the layout and coefficients permit nonzero weights. -/
@[expose] def proveRootMosaic384 (s : RootStatement L k) (tables : Tables W)
    (salts : Scaled384.SaltSource) : ByteArray :=
  let G := packMosaicTable F L tables
  let r := s.send tables (commitMosaic384 G (salts 0))
  (wordsLE (r.pairs.flatMap pairWords)).toByteArray ++ proveMosaicOpening384 G salts r.z

/-- The two value messages carry no algebraic challenge. At the phase
boundaries the receiver selects exactly the transcripts used to derive
the three terminal equations. -/
private theorem receive_products (s : RootStatement L k) (p q h : Transcript W)
    (a b v δ x y : W) (lp : p.length = k) (lq : q.length = L.ambientVars)
    (lh : h.length = k+k) (splitEq : gf192RingModel.mul a b = claim F s.value p) :
    let β := point F (m := k) p
    let z := point F (m := L.ambientVars) q
    let w := point F (m := k+k) h
    let cl : HoloStructureClaim W k := ⟨s.segment.vk, s.α, β, b⟩
    let cs := [(gf192One, cl)]
    let u := mosaicBatchEqFast F L (lifted F s.segment β) z
    let t := holoBatchEqFast F s.segment.vk cs w
    gf192RingModel.mul v u = claim F a q →
    gf192RingModel.mul δ t = claim F (holoBatchTarget F s.segment.vk cs) h →
    s.receiver.run s.value ((p ++ [((a, b), x)]) ++ (q ++ (h ++ [((v, δ), y)]))) =
      if u ≠ gf192Zero ∧ t ≠ gf192Zero then
        some ⟨z, v, ⟨s.segment.vk, splitHoloAlpha w, splitHoloBeta w, δ⟩⟩
      else none := by
  intro β z w cl cs u t batchEq holoEq
  exact reduceVirtual_run_structured F s.segment s.α s.value p q h a b v δ x y lp lq lh
    splitEq batchEq holoEq

/-- For a true input the receiver either returns the honest pair of
evaluations or refuses a zero terminal weight. The points and weights are
computed from the transcript under the supplied commitment. -/
theorem RootStatement.send_spec (s : RootStatement L k) (tables : Tables W) (root : Digest384)
    (correct : s.value = mle F (derived F s.segment tables s.router) s.α) :
    let r := s.send tables root
    let tr := replay (s.seed root) r.pairs
    tr.length = s.receiver.N ∧
    ∃ c : HoloStructureClaim W k, c.vk = s.segment.vk ∧ c.Holds F s.router ∧
      s.receiver.run s.value tr = if r.Nondegenerate s.segment then
        some ⟨r.z, mle F (packMosaicTable F L tables) r.z, c⟩ else none := by
  intro r tr
  let G := packMosaicTable F L tables
  let X := mixture F s.segment tables
  let seed := s.seed root
  let row := rowWeight F s.router s.α
  let ps := sendRounds (honest F X row) k seed []
  let p := replay seed ps
  let β := point F (m := k) p
  let a := mle F X β
  let b := evalStridedCarryFast F s.α β s.off s.base s.count s.strideX s.strideY s.mono
  have hb : mle2 F s.router s.α β = b :=
    (evalStridedCarryFast_eq_mle2 F _ _ _ _ _ _ _ s.mono).symm
  obtain ⟨lp, hp⟩ := replay_product X row (mle F row) (fun _ => rfl) seed
  have splitEq : gf192RingModel.mul a b = claim F s.value p := by
    rw [correct, virtual_mle, ← hb, JaggedPcsReduction.mle2_split]
    exact hp
  let sg := nextRound (ps.foldl nextRound seed) (a,b)
  let m := lifted F s.segment β
  let qs := sendRounds (honest F G (mosaicBatchEqWeight F L m)) L.ambientVars sg []
  let q := replay sg qs
  let z := point F (m := L.ambientVars) q
  let v := mle F G z
  obtain ⟨lq, hq⟩ := replay_product G (mosaicBatchEqWeight F L m)
    (mosaicBatchEqFast F L m) (mosaicBatchEqFast_eq_mle F L m) sg
  have batchEq : gf192RingModel.mul v (mosaicBatchEqFast F L m z) = claim F a q := by
    have source : productSum F G (mosaicBatchEqWeight F L m) = a :=
      source_product F s.segment tables β
    rw [source] at hq
    exact hq
  let sh := qs.foldl nextRound sg
  let cl : HoloStructureClaim W k := ⟨s.segment.vk, s.α, β, b⟩
  let cs := [(gf192One, cl)]
  let f := flattenHoloMatrix s.router
  let g := holoBatchEqWeight F s.segment.vk cs
  let hs := sendRounds (honest F f g) (k+k) sh []
  let h := replay sh hs
  let w := point F (m := k+k) h
  let δ := evalStridedCarryFast F (splitHoloAlpha w) (splitHoloBeta w)
    s.off s.base s.count s.strideX s.strideY s.mono
  have hd : mle2 F s.router (splitHoloAlpha w) (splitHoloBeta w) = δ :=
    (evalStridedCarryFast_eq_mle2 F _ _ _ _ _ _ _ s.mono).symm
  obtain ⟨lh, hh⟩ := replay_product f g (holoBatchEqFast F s.segment.vk cs)
    (holoBatchEqFast_eq_mle F s.segment.vk cs) sh
  have holoEq : gf192RingModel.mul δ (holoBatchEqFast F s.segment.vk cs w) =
      claim F (holoBatchTarget F s.segment.vk cs) h := by
    have source : productSum F f g = holoBatchTarget F s.segment.vk cs := by
      apply holoBatchTarget_eq_productSum F s.segment.vk s.router cs
      intro pair mem _
      obtain rfl := List.mem_singleton.mp mem
      exact hb
    rw [source] at hh
    rw [← hd, ← mle_flattenHoloMatrix]
    exact hh
  let x := CircuitFS.sample sg
  let y := CircuitFS.sample (nextRound (hs.foldl nextRound sh) (v, δ))
  have tape : tr = (p ++ [((a,b),x)]) ++ (q ++ (h ++ [((v,δ),y)])) := by
    change replay seed (ps ++ [(a,b)] ++ qs ++ hs ++ [(v,δ)]) = _
    rw [List.append_assoc _ hs, List.append_assoc _ qs, replay_append,
      replay_append seed ps, List.foldl_append, replay_append _ qs, replay_append _ hs]
    rfl
  rw [tape]
  constructor
  · change p.length = k at lp
    change q.length = L.ambientVars at lq
    change h.length = k+k at lh
    rw [List.length_append, List.length_append, lp, List.length_singleton,
      List.length_append, lq, List.length_append, lh, List.length_singleton]
    rfl
  · refine ⟨⟨s.segment.vk, splitHoloAlpha w, splitHoloBeta w, δ⟩, rfl, hd, ?_⟩
    exact receive_products s p q h a b v δ x y lp lq lh splitEq batchEq holoEq

/-- On an admitted true statement, these two terminal weights are the
exact acceptance condition. Subcube dimensions and disjointness already
come from `s.segment.valid`. The opening itself works for every salt supply. -/
theorem verifyRootMosaicDecider384_honest_iff (s : RootStatement L k) (tables : Tables W)
    (salts : Scaled384.SaltSource) (hk : k ≤ 18) (lo : 0 < L.ambientVars)
    (hi : L.ambientVars ≤ 18) (sx : s.strideX ≤ 32) (sy : s.strideY ≤ 32)
    (correct : s.value = mle F (derived F s.segment tables s.router) s.α) :
    let root := commitMosaic384 (packMosaicTable F L tables) (salts 0)
    verifyRootMosaicDecider384 (proveRootMosaic384 s tables salts) root s = true ↔
      (s.send tables root).Nondegenerate s.segment := by
  intro root
  let r := s.send tables root
  let G := packMosaicTable F L tables
  let opening := proveMosaicOpening384 G salts r.z
  obtain ⟨len, c, key, holds, ran⟩ := s.send_spec tables root correct
  have size : r.pairs.length = s.receiver.N := (replay_length (s.seed root) r.pairs).symm.trans len
  have opened : verifyMosaicOpening384 opening root r.z (mle F G r.z) = true :=
    verifyMosaicOpening384_complete G salts r.z lo hi
  have cap : opening.size ≤ mosaicOpeningByteCap := by
    obtain ⟨stages, read, _⟩ := verifyMosaicOpening384_stages _ _ _ _ opened
    unfold decodeMosaicOpening384 at read
    split at read
    · rename_i admitted
      exact admitted.2.2
    · contradiction
  have read := s.readProof_roundtrip r.pairs opening hk lo hi sx sy size cap
  change verifyRootMosaicDecider384
    ((wordsLE (r.pairs.flatMap pairWords)).toByteArray ++ opening) root s = true ↔ _
  rw [verifyRootMosaicDecider384, read]
  dsimp only [RootStatement.verifyPairs]
  rw [ite_eq_left len, ran]
  by_cases valid : r.Nondegenerate s.segment
  · rw [ite_eq_left valid]
    exact iff_of_true (Bool.and_eq_true_iff.mpr ⟨(s.checkHolo_iff c).mpr ⟨key, holds⟩, opened⟩) valid
  · rw [ite_eq_right valid]
    exact iff_of_false Bool.false_ne_true valid

/-- Completeness of the reference byte prover, including the scheduled
opening, against the public commitment to the packed source tables. -/
theorem verifyRootMosaicDecider384_complete (s : RootStatement L k) (tables : Tables W)
    (salts : Scaled384.SaltSource) (hk : k ≤ 18) (lo : 0 < L.ambientVars)
    (hi : L.ambientVars ≤ 18) (sx : s.strideX ≤ 32) (sy : s.strideY ≤ 32)
    (correct : s.value = mle F (derived F s.segment tables s.router) s.α)
    (weights : (s.send tables (commitMosaic384 (packMosaicTable F L tables) (salts 0))).Nondegenerate
      s.segment) :
    verifyRootMosaicDecider384 (proveRootMosaic384 s tables salts)
      (commitMosaic384 (packMosaicTable F L tables) (salts 0)) s = true :=
  (verifyRootMosaicDecider384_honest_iff s tables salts hk lo hi sx sy correct).mpr weights

/-- Out-of-range dimension/stride parameters or proofs outside `[48*N, 48*N + mosaicOpeningByteCap]`
are unconditionally rejected by `verifyRootMosaicDecider384`. -/
theorem verifyRootMosaicDecider384_rejects_caps (raw : ByteArray) (root : Digest384)
    (s : RootStatement L k)
    (hOut : 18 < k ∨ L.ambientVars = 0 ∨ 18 < L.ambientVars ∨ 32 < s.strideX ∨ 32 < s.strideY ∨
      raw.size < 48 * s.receiver.N ∨ 48 * s.receiver.N + mosaicOpeningByteCap < raw.size) :
    verifyRootMosaicDecider384 raw root s = false := by
  unfold verifyRootMosaicDecider384 RootStatement.readProof
  have hFalse : ¬ (k ≤ 18 ∧ 0 < L.ambientVars ∧ L.ambientVars ≤ 18 ∧ s.strideX ≤ 32 ∧
      s.strideY ≤ 32 ∧ 48 * s.receiver.N ≤ raw.size ∧
      raw.size ≤ 48 * s.receiver.N + mosaicOpeningByteCap) := by
    rcases hOut with h | h | h | h | h | h | h <;> omega
  rw [ite_eq_right hFalse]

/-- What acceptance gives: the verifier's caps hold; the replay is seeded from
`CircuitFS.step root _ s.frame`, and another `(root₀, L₀, k₀, s₀)` reaching the same seed is the same
statement or a sponge-step collision on distinct frames (this part does not depend on acceptance);
and either the claim is true, in which case for `s.mono = false` the value is the `count`-term copy
sum of `mle_derived_progression`, or a `RootFlip` or `MosaicOpeningEvent` occurred on the parsed proof. -/
theorem verifyRootMosaicDecider384_statement_bound_sound (raw : ByteArray) (s : RootStatement L k)
    (tables : Tables W) (salt : Nat → Digest384) (decode : Scaled384.Decoder)
    (decodeSalt : Nat → Digest384 → Nat → Digest384)
    (ok : verifyRootMosaicDecider384 raw
      (commitMosaic384 (packMosaicTable F L tables) salt) s = true) :
    let G := packMosaicTable F L tables
    let root := commitMosaic384 G salt
    let fsSeed := CircuitFS.step root 0x4d4f535649525431 s.frame
    (k ≤ 18 ∧ 0 < L.ambientVars ∧ L.ambientVars ≤ 18 ∧ s.strideX ≤ 32 ∧ s.strideY ≤ 32 ∧
      48 * s.receiver.N ≤ raw.size ∧ raw.size ≤ 48 * s.receiver.N + mosaicOpeningByteCap) ∧
    (∀ {L₀ : MosaicSubcubeLayout} {k₀ : Nat} (s₀ : RootStatement L₀ k₀) (root₀ : Digest384),
      s₀.seed root₀ = fsSeed →
      (root₀ = root ∧ L₀ = L ∧ k₀ = k ∧ HEq s₀ s) ∨
      (CircuitFS.words root₀ ++ s₀.frame ≠ CircuitFS.words root ++ s.frame ∧
       CircuitFS.step root₀ 0x4d4f535649525431 s₀.frame = fsSeed)) ∧
    ((mle F (derived F s.segment tables s.router) s.α = s.value ∧
      (s.mono = false →
        s.value = Aurora.Proof.JaggedLayout.sumRange F (fun t =>
          gf192RingModel.mul (eqBasis F s.α (bits k (s.off + t * s.strideX)))
                (mixture F s.segment tables (bits k (s.base + t * s.strideY)))) s.count)) ∨
      ∃ pairs opening out, s.readProof raw = some (pairs, opening) ∧
        s.receiver.run s.value (replay fsSeed pairs) = some out ∧
        (RootFlip s tables root pairs ∨
         MosaicOpeningEvent false opening G salt out.pointG out.valueG decode decodeSalt ∨
         MosaicOpeningEvent true opening G salt out.pointG out.valueG decode decodeSalt)) := by
  intro G root fsSeed
  obtain ⟨pairs, opening, out, read, _, _, _, _, _⟩ := verifyRootMosaicDecider384_replay raw root s ok
  have hCaps : k ≤ 18 ∧ 0 < L.ambientVars ∧ L.ambientVars ≤ 18 ∧ s.strideX ≤ 32 ∧ s.strideY ≤ 32 ∧
      48 * s.receiver.N ≤ raw.size ∧ raw.size ≤ 48 * s.receiver.N + mosaicOpeningByteCap := by
    unfold RootStatement.readProof at read
    by_cases hC : k ≤ 18 ∧ 0 < L.ambientVars ∧ L.ambientVars ≤ 18 ∧ s.strideX ≤ 32 ∧ s.strideY ≤ 32 ∧
        48 * s.receiver.N ≤ raw.size ∧ raw.size ≤ 48 * s.receiver.N + mosaicOpeningByteCap
    · exact hC
    · rw [ite_eq_right hC] at read
      cases read
  refine ⟨hCaps, fun s₀ root₀ hSeed => RootStatement.seed_full_binding s₀ s root₀ root hSeed, ?_⟩
  rcases verifyRootMosaicDecider384_sound raw s tables salt decode decodeSalt ok with hTrue | hEv
  · left
    refine ⟨hTrue, fun hMono => ?_⟩
    rw [← hTrue]
    unfold RootStatement.router
    rw [hMono]
    exact mle_derived_progression F s.segment tables s.off s.base s.count s.strideX s.strideY s.α
  · exact .inr hEv

/-- `GF192Word`, two sources, `k = 1`: the empty proof and stride `33` are refused, and changing the
value, the mode or the layout changes the frame. -/
theorem rootMosaic_caps_and_frame_gf192_witness :
    let L : MosaicSubcubeLayout := ⟨2, #[⟨1, #[false]⟩, ⟨1, #[true]⟩]⟩
    let LAlt : MosaicSubcubeLayout := ⟨3, #[⟨1, #[false, false]⟩, ⟨1, #[true, false]⟩]⟩
    let seg : VirtualDerivedSegment W L 1 :=
      ⟨⟨0x101, 0x202, 0x303, 0x404⟩, by decide,
        [⟨⟨0, by decide⟩, rfl, gf192One⟩, ⟨⟨1, by decide⟩, rfl, ⟨3, 0, 0⟩⟩]⟩
    let segAlt : VirtualDerivedSegment W LAlt 1 :=
      ⟨⟨0x101, 0x202, 0x303, 0x404⟩, by decide,
        [⟨⟨0, by decide⟩, rfl, gf192One⟩, ⟨⟨1, by decide⟩, rfl, ⟨3, 0, 0⟩⟩]⟩
    let tables : Tables W := fun i n y =>
      if h0 : 0 < n then
        if i = 0 then (if y ⟨0, h0⟩ then ⟨5, 1, 0⟩ else ⟨2, 0, 0⟩)
        else (if y ⟨0, h0⟩ then ⟨11, 2, 0⟩ else ⟨7, 0, 0⟩)
      else gf192Zero
    let salts : Scaled384.SaltSource := fun st r =>
      ⟨UInt64.ofNat (st + 1), UInt64.ofNat (r + 17), 3, 4, 5, 6⟩
    let α : Fin 1 → W := fun _ => ⟨2, 1, 0⟩
    let router := progressionMatrix F 1 1 0 2 1 1 false
    let v := mle F (derived F seg tables router) α
    let s : RootStatement L 1 := ⟨seg, 1, 0, 2, 1, 1, false, α, v⟩
    let sAltLayout : RootStatement LAlt 1 := ⟨segAlt, 1, 0, 2, 1, 1, false, α, v⟩
    let G := packMosaicTable F L tables
    let root := commitMosaic384 G (salts 0)
    v ≠ gf192Zero ∧
    verifyRootMosaicDecider384 ByteArray.empty root s = false ∧
    verifyRootMosaicDecider384 (proveRootMosaic384 s tables salts) root { s with strideX := 33 } = false ∧
    s.frame ≠ ({ s with value := gf192Zero } : RootStatement L 1).frame ∧
    s.frame ≠ ({ s with mono := true } : RootStatement L 1).frame ∧
    s.frame ≠ sAltLayout.frame := by
  intro L LAlt seg segAlt tables salts α router v s sAltLayout G root
  have hVNe : v ≠ gf192Zero := gf192_ne_zero_of_w0 (by decide +kernel)
  have hEmpty : verifyRootMosaicDecider384 ByteArray.empty root s = false :=
    verifyRootMosaicDecider384_rejects_caps ByteArray.empty root s
      (.inr (.inr (.inr (.inr (.inr (.inl (by decide)))))))
  have hStride :
      verifyRootMosaicDecider384 (proveRootMosaic384 s tables salts) root { s with strideX := 33 } = false :=
    verifyRootMosaicDecider384_rejects_caps _ root { s with strideX := 33 }
      (.inr (.inr (.inr (.inl (by decide)))))
  have hFrameVal : s.frame ≠ ({ s with value := gf192Zero } : RootStatement L 1).frame := by
    intro hEq
    exact hVNe (congrArg RootStatement.value (RootStatement.frame_injective _ _ hEq))
  have hFrameMono : s.frame ≠ ({ s with mono := true } : RootStatement L 1).frame := by
    intro hEq
    have hM := congrArg RootStatement.mono (RootStatement.frame_injective _ _ hEq)
    cases hM
  have hFrameLayout : s.frame ≠ sAltLayout.frame := by
    intro hEq
    have hL := (RootStatement.frame_full_injective s sAltLayout hEq).1
    exact absurd (congrArg MosaicSubcubeLayout.ambientVars hL) (by decide)
  exact ⟨hVNe, hEmpty, hStride, hFrameVal, hFrameMono, hFrameLayout⟩

end Aurora.Proof.VirtualSpartanMosaic
end
