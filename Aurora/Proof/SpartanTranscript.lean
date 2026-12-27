module
/-
Copyright (c) 2026. Released under the GNU Affero General Public License v3.0.
-/
public import Aurora.Proof.SpartanStatement
public import Aurora.Exec.CircuitTranscript
import all Aurora.Exec.CircuitTranscript
import all Aurora.Proof.VirtualSpartanMosaic

/-!
# Transcript for a committed rank-one leaf

The separation vector follows the commitment and complete statement. Each
cubic message fixes the input of its own squeeze. Only after receiving the
three evaluations does the verifier draw the linear combination challenge.
-/
public section
set_option autoImplicit false
namespace Aurora.Proof.VirtualSpartanMosaic
open Aurora.Prelude Aurora.Exec Aurora.Proof.MosaicHolography
open Aurora.Exec.Scaled (W limbs)
open Aurora.Exec.JaggedOpening (natWords natWords_append_inj)
open Aurora.Proof.ProvableCircuit
open Aurora.Proof.PresSquares (play)
open Aurora.Exec.FieldsSoA (gf192RingModel)
local notation "F" => gf192RingModel

/-- Only the messages and the three evaluations go on the wire.
The remaining fields retain the honest sender's state for the inner proof. -/
structure OuterMessages (n : Nat) where
  ms : List (Words W)
  tau : Fin n → W
  tr : RoundLog W
  hats : Words W
  eta : W
  seed : Digest384

namespace LeafStatement
variable {L : MosaicSubcubeLayout} {n : Nat}

@[expose] def sourceWords (xs : List (Source W L n)) : List UInt64 :=
  natWords xs.length ++ xs.flatMap fun x => natWords x.i.val ++ limbs x.coeff

private theorem sourceWords_append_inj (xs ys : List (Source W L n)) (a b : List UInt64)
    (h : sourceWords xs ++ a = sourceWords ys ++ b) : xs = ys ∧ a = b := by
  rw [sourceWords, sourceWords, List.append_assoc, List.append_assoc] at h
  obtain ⟨len, h⟩ := natWords_append_inj _ _ _ _ h
  exact RootStatement.flatMap_append_inj _ RootStatement.source_append_inj xs ys _ _ len h

@[expose] def leafFrame (s : LeafStatement L n) (p : LeafPorts) : List UInt64 :=
  let layout := L.segments.toList.flatMap fun a =>
    natWords a.numVars ++ (natWords a.suffix.size ++
      a.suffix.toList.map fun b => (if b then 1 else 0 : UInt64))
  let v := p.semVk
  let k := s.implVk
  [v.w0,v.w1,v.w2,v.w3] ++ natWords p.inputs.length ++ p.inputs ++
    natWords p.ram.length ++ p.ram.flatMap ramSlotWords ++
    natWords n ++ natWords L.ambientVars ++ natWords L.segments.size ++ layout ++
    natWords s.start ++ sourceWords s.a ++ sourceWords s.b ++ sourceWords s.c ++
    [k.w0,k.w1,k.w2,k.w3]

@[expose] def leafSeed (s : LeafStatement L n) (p : LeafPorts) (root : Digest384) : Digest384 :=
  CircuitFS.step root 0x53504152544c4631 (s.leafFrame p)

/-- The ordered public ports, both keys, the layout, port offset and each
linear projection are recoverable even across different widths. -/
theorem leafFrame_injective {L₁ L₂ : MosaicSubcubeLayout} {n₁ n₂ : Nat}
    (s : LeafStatement L₁ n₁) (t : LeafStatement L₂ n₂) (p q : LeafPorts)
    (h : s.leafFrame p = t.leafFrame q) :
    p = q ∧ L₁ = L₂ ∧ n₁ = n₂ ∧ HEq s t := by
  obtain ⟨⟨a,b,c,d⟩, xs, ram⟩ := p
  obtain ⟨⟨a',b',c',d'⟩, ys, ram'⟩ := q
  simp only [leafFrame, List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq] at h
  obtain ⟨rfl, rfl, rfl, rfl, h₀⟩ := h
  obtain ⟨len, h₁⟩ := natWords_append_inj _ _ _ _ h₀
  obtain ⟨rfl, h₂⟩ := u64_list_append_inj xs ys _ _ len h₁
  obtain ⟨lenRam, h₃⟩ := natWords_append_inj _ _ _ _ h₂
  obtain ⟨rfl, h₄⟩ := RootStatement.flatMap_append_inj _ ramSlotWords_append_inj ram ram' _ _ lenRam h₃
  obtain ⟨rfl, h₅⟩ := natWords_append_inj n₁ n₂ _ _ h₄
  obtain ⟨ha, h₆⟩ := natWords_append_inj _ _ _ _ h₅
  obtain ⟨lenLayout, h₇⟩ := natWords_append_inj _ _ _ _ h₆
  obtain ⟨hs, h₈⟩ := RootStatement.flatMap_append_inj _ RootStatement.segSpec_append_inj
    L₁.segments.toList L₂.segments.toList _ _
      (by rw [Array.length_toList, Array.length_toList]; exact lenLayout) h₇
  have hl : L₁ = L₂ := by
    rcases L₁ with ⟨u, segs⟩
    rcases L₂ with ⟨v, segs'⟩
    dsimp only at ha hs
    subst v
    have he : segs = segs' := by
      rw [← Array.toArray_toList (xs := segs), ← Array.toArray_toList (xs := segs'), hs]
    subst segs'
    rfl
  subst L₂
  obtain ⟨⟨_,_,_,_⟩,_,_,_,_,_⟩ := s
  obtain ⟨⟨_,_,_,_⟩,_,_,_,_,_⟩ := t
  dsimp only at h₈
  obtain ⟨rfl, h₉⟩ := natWords_append_inj _ _ _ _ h₈
  obtain ⟨rfl, h₁₀⟩ := sourceWords_append_inj _ _ _ _ h₉
  obtain ⟨rfl, h₁₁⟩ := sourceWords_append_inj _ _ _ _ h₁₀
  obtain ⟨rfl, h₁₂⟩ := sourceWords_append_inj _ _ _ _ h₁₁
  simp only [List.cons.injEq, and_true] at h₁₂
  obtain ⟨rfl, rfl, rfl, rfl⟩ := h₁₂
  exact ⟨rfl,rfl,rfl,HEq.rfl⟩

theorem leafSeed_binding {L₁ L₂ : MosaicSubcubeLayout} {n₁ n₂ : Nat}
    (s : LeafStatement L₁ n₁) (t : LeafStatement L₂ n₂) (p q : LeafPorts) (r u : Digest384)
    (h : s.leafSeed p r = t.leafSeed q u) :
    (r = u ∧ p = q ∧ L₁ = L₂ ∧ n₁ = n₂ ∧ HEq s t) ∨
      (CircuitFS.words r ++ s.leafFrame p ≠ CircuitFS.words u ++ t.leafFrame q ∧
        CircuitFS.step r 0x53504152544c4631 (s.leafFrame p) =
          CircuitFS.step u 0x53504152544c4631 (t.leafFrame q)) := by
  by_cases e : CircuitFS.words r ++ s.leafFrame p = CircuitFS.words u ++ t.leafFrame q
  · obtain ⟨roots, frames⟩ := RootStatement.rootWords_append_inj r u _ _ e
    exact .inl ⟨roots, leafFrame_injective s t p q frames⟩
  · exact .inr ⟨e,h⟩

/-- Commit the separation point to the chain before the first cubic message. -/
@[expose] def outerSeed (seed : Digest384) (tau : Fin n → W) : Digest384 :=
  CircuitFS.step seed 0x53504152544f5554 ((List.ofFn tau).flatMap limbs)

@[expose] def hatsSeed (seed : Digest384) (hats : Words W) : Digest384 :=
  CircuitFS.step seed 0x5350415254484154 (Circuit384.tripleWords hats)

@[expose] def innerSeed (batch : Digest384) : Digest384 :=
  CircuitFS.step batch 0x5350415254494e4e []

/-- Ordered domain-separation tags for the four Spartan Fiat–Shamir phase
transitions (`leafSeed`, `outerSeed`, `hatsSeed`, `innerSeed`). -/
@[expose] def spartanPhaseTags : List UInt64 :=
  [0x53504152544c4631, 0x53504152544f5554, 0x5350415254484154, 0x5350415254494e4e]

/-- All four Spartan Fiat–Shamir phase-transition domain tags are pairwise distinct. -/
theorem spartanPhaseTags_nodup :
    spartanPhaseTags.Nodup ∧
      spartanPhaseTags = [0x53504152544c4631, 0x53504152544f5554,
        0x5350415254484154, (0x5350415254494e4e : UInt64)] :=
  ⟨by decide, rfl⟩

/-- Equal outer seeds for fixed width `n` identify both the prior seed and the
separation vector `τ`, or yield an explicit sponge-step collision on distinct inputs. -/
theorem outerSeed_binding (s₁ s₂ : Digest384) (τ₁ τ₂ : Fin n → W)
    (h : outerSeed s₁ τ₁ = outerSeed s₂ τ₂) :
    (s₁ = s₂ ∧ τ₁ = τ₂) ∨
      (CircuitFS.words s₁ ++ (List.ofFn τ₁).flatMap limbs ≠
          CircuitFS.words s₂ ++ (List.ofFn τ₂).flatMap limbs ∧
        CircuitFS.step s₁ 0x53504152544f5554 ((List.ofFn τ₁).flatMap limbs) =
          CircuitFS.step s₂ 0x53504152544f5554 ((List.ofFn τ₂).flatMap limbs)) := by
  by_cases e : CircuitFS.words s₁ ++ (List.ofFn τ₁).flatMap limbs =
      CircuitFS.words s₂ ++ (List.ofFn τ₂).flatMap limbs
  · obtain ⟨hs, hτ⟩ := RootStatement.rootWords_append_inj s₁ s₂ _ _ e
    have hPad : (List.ofFn τ₁).flatMap limbs ++ [] = (List.ofFn τ₂).flatMap limbs ++ [] := by
      rw [List.append_nil, List.append_nil]
      exact hτ
    obtain ⟨hList, _⟩ := RootStatement.flatMap_append_inj limbs RootStatement.limbs_append_inj
      (List.ofFn τ₁) (List.ofFn τ₂) [] [] (by rw [List.length_ofFn, List.length_ofFn]) hPad
    have hFun : τ₁ = τ₂ := by
      funext i
      have hi := congrArg (fun l : List W => l[i.val]?) hList
      simpa only [List.getElem?_ofFn, i.isLt, ↓reduceDIte, Option.some.injEq] using hi
    exact .inl ⟨hs, hFun⟩
  · exact .inr ⟨e, h⟩

/-- Equal batch seeds identify both the post-outer transcript digest and the
claimed evaluation triple `hats`, or yield an explicit sponge-step collision. -/
theorem hatsSeed_binding (s₁ s₂ : Digest384) (h₁ h₂ : Words W)
    (h : hatsSeed s₁ h₁ = hatsSeed s₂ h₂) :
    (s₁ = s₂ ∧ h₁ = h₂) ∨
      (CircuitFS.words s₁ ++ Circuit384.tripleWords h₁ ≠
          CircuitFS.words s₂ ++ Circuit384.tripleWords h₂ ∧
        CircuitFS.step s₁ 0x5350415254484154 (Circuit384.tripleWords h₁) =
          CircuitFS.step s₂ 0x5350415254484154 (Circuit384.tripleWords h₂)) := by
  by_cases e : CircuitFS.words s₁ ++ Circuit384.tripleWords h₁ =
      CircuitFS.words s₂ ++ Circuit384.tripleWords h₂
  · obtain ⟨hs, ht⟩ := RootStatement.rootWords_append_inj s₁ s₂ _ _ e
    rcases h₁ with ⟨a₁, b₁, c₁⟩
    rcases h₂ with ⟨a₂, b₂, c₂⟩
    simp only [Circuit384.tripleWords, List.append_assoc] at ht
    obtain ⟨rfl, ht1⟩ := RootStatement.limbs_append_inj a₁ a₂ _ _ ht
    obtain ⟨rfl, ht2⟩ := RootStatement.limbs_append_inj b₁ b₂ _ _ ht1
    have ht3 : limbs c₁ ++ [] = limbs c₂ ++ [] := by
      rw [List.append_nil, List.append_nil]
      exact ht2
    obtain ⟨rfl, _⟩ := RootStatement.limbs_append_inj c₁ c₂ [] [] ht3
    exact .inl ⟨hs, rfl⟩
  · exact .inr ⟨e, h⟩

/-- Equal inner Mosaic seeds identify the pre-inner batch digest, or yield an
explicit sponge-step collision on distinct digest word lists. -/
theorem innerSeed_binding (b₁ b₂ : Digest384)
    (h : innerSeed b₁ = innerSeed b₂) :
    b₁ = b₂ ∨
      (CircuitFS.words b₁ ≠ CircuitFS.words b₂ ∧
        CircuitFS.step b₁ 0x5350415254494e4e [] =
          CircuitFS.step b₂ 0x5350415254494e4e []) := by
  by_cases e : CircuitFS.words b₁ = CircuitFS.words b₂
  · have e' : CircuitFS.words b₁ ++ [] = CircuitFS.words b₂ ++ [] := by
      rw [List.append_nil, List.append_nil]
      exact e
    exact .inl (RootStatement.rootWords_append_inj b₁ b₂ [] [] e').1
  · exact .inr ⟨e, h⟩

@[expose] def fsTrace (s : LeafStatement L n) (ports : LeafPorts) (root : Digest384)
    (raw : LeafProof) : LeafTrace n :=
  let seed := s.leafSeed ports root
  let tau := Circuit384.separation n seed
  let r := Circuit384.replayRounds (outerSeed seed tau) raw.outer
  let batch := hatsSeed r.1 raw.hats
  ⟨tau, r.2, raw.hats, CircuitFS.sample batch,
    JaggedOpening.replay (innerSeed batch) raw.pairs, raw.opening, raw.ports⟩

private theorem replay_coin (seed : Digest384) (ms : List (Words W))
    (p : RoundLog W) (m : Words W) (x : W) (rest : RoundLog W)
    (h : (Circuit384.replayRounds seed ms).2 = p ++ (m,x) :: rest) :
    x = CircuitFS.sample (Circuit384.nextRound
      ((p.map Prod.fst).foldl Circuit384.nextRound seed) m) := by
  induction p generalizing seed ms with
  | nil =>
    cases ms with
    | nil => cases h
    | cons a ms =>
      simp only [Circuit384.replayRounds, List.nil_append, List.cons.injEq, Prod.mk.injEq] at h
      exact h.1.2.symm.trans (congrArg (fun b => CircuitFS.sample (Circuit384.nextRound seed b)) h.1.1)
  | cons a p ih =>
    cases ms with
    | nil => cases h
    | cons b ms =>
      simp only [Circuit384.replayRounds, List.cons_append, List.cons.injEq] at h
      rw [List.map_cons, List.foldl_cons, ← h.1]
      exact ih _ _ h.2

/-- Each coordinate of the outer evaluation point is the squeeze after
absorbing precisely the preceding cubic messages and the current message. -/
theorem fsTrace_coin (s : LeafStatement L n) (ports : LeafPorts) (root : Digest384)
    (raw : LeafProof) (p : RoundLog W) (m : Words W) (x : W) (rest : RoundLog W)
    (h : (s.fsTrace ports root raw).tr = p ++ (m,x) :: rest) :
    let seed := s.leafSeed ports root
    let start := outerSeed seed (Circuit384.separation n seed)
    x = CircuitFS.sample (Circuit384.nextRound
      ((p.map Prod.fst).foldl Circuit384.nextRound start) m) :=
  replay_coin _ raw.outer p m x rest h

/-- Unmasked cubic sender. The existing array implementation folds all four
columns after each challenge and supplies the same messages as nextWords. -/
@[expose] def sendOuter (s : LeafStatement L n) (ports : LeafPorts) (root : Digest384)
    (cols : (Fin n → W) → Columns W n) : OuterMessages n :=
  let seed := s.leafSeed ports root
  let tau := Circuit384.separation n seed
  let start := outerSeed seed tau
  let zero := (gf192RingModel.zero, gf192RingModel.zero, gf192RingModel.zero)
  let ms := Circuit384.sendRounds ⟨fun _ => zero, zero⟩ n (0, ⟨n,cols tau⟩) start
  let r := Circuit384.replayRounds start ms
  let hats := atColumns F (cols tau) (atPoint F r.2)
  let batch := hatsSeed r.1 hats
  ⟨ms, tau, r.2, hats, CircuitFS.sample batch, innerSeed batch⟩

theorem sendOuter_spec (s : LeafStatement L n) (ports : LeafPorts) (root : Digest384)
    (cols : (Fin n → W) → Columns W n) :
    let r := s.sendOuter ports root cols
    (r.tr.map Prod.snd).length = n ∧
    play (nextWords F (cols r.tau)) (r.tr.map Prod.snd) = r.tr ∧
    r.hats = atColumns F (cols r.tau) (atPoint F r.tr) := by
  intro r
  let start := outerSeed (s.leafSeed ports root) r.tau
  let zero := (gf192RingModel.zero, gf192RingModel.zero, gf192RingModel.zero)
  let pads : Pads W := ⟨fun _ => zero, zero⟩
  let st : ColumnState W := (0, ⟨n,cols r.tau⟩)
  have hp : playColumns F (cols r.tau) pads (r.tr.map Prod.snd) = r.tr :=
    Circuit384.send_play pads n st start []
  have he : sendWords F (cols r.tau) pads = nextWords F (cols r.tau) := by
    funext p
    simp only [sendWords, pads, plus, zero, gf192RingModel.add_zero]
  rw [playColumns_eq, he] at hp
  have len := congrArg List.length (Circuit384.replay_messages start r.ms)
  rw [List.length_map] at len
  exact ⟨(List.length_map _).trans (len.trans (Circuit384.send_length pads n st start)), hp, rfl⟩

theorem fsTrace_sendOuter (s : LeafStatement L n) (ports : LeafPorts) (root : Digest384)
    (cols : (Fin n → W) → Columns W n) (pairs : List (W × W)) (opening : ByteArray)
    (portBytes : List ByteArray) :
    let r := s.sendOuter ports root cols
    s.fsTrace ports root ⟨r.ms, r.hats, pairs, opening, portBytes⟩ =
      ⟨r.tau, r.tr, r.hats, r.eta, JaggedOpening.replay r.seed pairs, opening, portBytes⟩ := by
  rfl

end LeafStatement
end Aurora.Proof.VirtualSpartanMosaic
end
