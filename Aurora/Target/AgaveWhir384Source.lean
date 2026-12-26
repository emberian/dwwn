module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Target.AgaveWhir384
public import Aurora.Exec.CircuitStageCodec
public import Aurora.Exec.AprofWords

/-! The two-variable invocation specializes the ordinary Scaled384 verifier
and Circuit384 stage codec. Its opening occupies 122 words for every accepted
proof, four six-word leaf salts included. Four selected indices lie in
disjoint aligned pairs, hence exactly four siblings are consumed, before the
two complete frontiers. -/

set_option autoImplicit false
public section
namespace Aurora.Target.ChainPackage.WhirSource
open Aurora.Prelude Aurora.Exec Aurora.Exec.FieldsSoA Aurora.Exec.Circuit384
open Aurora.Exec.Scaled (W Tab limbs total weighted_one fits_iff)
open Aurora.Exec.Scaled384
open Aurora.Exec.WitnessFree (bytesToWordsLEArray bytesToWordsLE_wordsLE)
open Aurora.Exec.KeccakDuplexMerkle Steiner384

private theorem unpaired (p k : Nat) (d root : Digest384) (xs next : List Entry)
    (aux : List Digest384) (hp : p/2 = k) (alone : paired p xs = false)
    (ok : (run keccakCompress384 root false 3 ((p,d)::xs) next aux []).1 = true) :
    ∃ y rest, aux.length = rest.length+1 ∧
      (run keccakCompress384 root false 3 xs ((k,y)::next) rest []).1 = true := by
  rw [run.eq_def] at ok
  simp only [alone, Bool.false_eq_true, ↓reduceIte] at ok
  cases aux with
  | nil => contradiction
  | cons a aux =>
    simp only [parent, record, hp, Bool.false_eq_true, ↓reduceIte] at ok
    exact ⟨_, aux, rfl, ok⟩

private theorem closed (root a b c d : Digest384) (aux : List Digest384)
    (ok : (run keccakCompress384 root false 3 [] [(7,d),(6,c),(5,b),(4,a)] aux []).1 = true) :
    aux.length = 0 := by
  simp (config := {ground := true}) only [run.eq_def, List.reverse_cons, List.reverse_nil,
    List.cons_append, List.nil_append, paired, List.headD_cons, List.tail_cons, parent,
    Bool.true_and, record, Bool.false_eq_true, ↓reduceIte] at ok
  exact List.length_eq_zero_iff.mpr (List.isEmpty_iff.mp (Bool.and_eq_true_iff.mp ok).1)

private theorem four_siblings (root a b c d : Digest384) (draw : Nat → Nat)
    (aux : List Digest384)
    (ok : (run keccakCompress384 root false 3
      [(8+pick 2 draw 0,a),(8+pick 2 draw 1,b),(8+pick 2 draw 2,c),(8+pick 2 draw 3,d)]
      [] aux []).1 = true) :
    aux.length = 4 := by
  have h (i : Nat) : (8+pick 2 draw i) / 2 = 4+i := by unfold pick; omega
  have hp (i : Nat) (z : Digest384) (zs : List Entry) :
      paired (8 + pick 2 draw i) ((8 + pick 2 draw (i+1),z)::zs) = false := by
    rw [paired, List.headD_cons, Bool.eq_false_iff, Ne, Bool.and_eq_true, beq_iff_eq,
      beq_iff_eq, pick, pick]
    dsimp only
    omega
  obtain ⟨a', l₁, e₁, o₁⟩ := unpaired _ _ _ _ _ _ _ (h 0) (hp 0 b _) ok
  obtain ⟨b', l₂, e₂, o₂⟩ := unpaired _ _ _ _ _ _ _ (h 1) (hp 1 c _) o₁
  obtain ⟨c', l₃, e₃, o₃⟩ := unpaired _ _ _ _ _ _ _ (h 2) (hp 2 d _) o₂
  have last : paired (8 + pick 2 draw 3) [] = false := by
    rw [paired, Bool.eq_false_iff, Ne, Bool.and_eq_true]
    exact fun bad => Nat.succ_ne_zero _ (beq_iff_eq.mp bad.2).symm
  obtain ⟨d', l₄, e₄, o₄⟩ := unpaired _ _ _ _ _ _ _ (h 3) last o₃
  rw [e₁,e₂,e₃,e₄,closed _ a' b' c' d' _ o₄]

private theorem aux_size (s root : Digest384) (a : Stage)
    (ok : authentic 2 3 1 root (indices 0 3 4 s a.root a.ood) a.opening = true) :
    a.opening.path.auxHashes.size = 4 := by
  have len : a.opening.rows.length = 4 ∧ a.opening.salts.length = 4 := by
    rw [authentic] at ok
    have lens := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1
    obtain ⟨lr, ls⟩ := Bool.and_eq_true_iff.mp lens
    have hr := (fits_iff _ _).mp lr
    have hs := (fits_iff _ _).mp ls
    rw [indices_length] at hr hs
    exact ⟨hr, hs⟩
  simp only [authentic, leafDigests, checkSteiner384, verifySteiner384SinglePass, beq_iff_eq,
    Bool.and_eq_true, queue] at ok
  obtain ⟨_,⟨hh,hi⟩,_,check⟩ := ok
  rw [hh, hi, List.toList_toArray, List.toList_toArray] at check
  have list4 {α : Type} (xs : List α) (e : xs.length = 4) :
      ∃ a b c d, xs = [a,b,c,d] := by
    cases xs with | nil => simp at e | cons a xs =>
      cases xs with | nil => simp at e | cons b xs =>
        cases xs with | nil => simp at e | cons c xs =>
          cases xs with | nil => simp at e | cons d xs =>
            simp only [List.length_cons, Nat.succ.injEq, List.length_eq_zero_iff] at e
            exact ⟨a,b,c,d,by rw [e]⟩
  obtain ⟨l₀,l₁,l₂,l₃,el⟩ := list4 _ len.1
  obtain ⟨s₀,s₁,s₂,s₃,es⟩ := list4 _ len.2
  rw [el, es] at check
  rw [← Array.length_toList]
  exact four_siblings root (rowHashSalted s₀ l₀) (rowHashSalted s₁ l₁)
    (rowHashSalted s₂ l₂) (rowHashSalted s₃ l₃)
    (queryWord (querySeed s a.root a.ood)) _ check

private theorem stage_length (a : Stage) (s : Wire.Shape 2 3 4 a)
    (aux : a.opening.path.auxHashes.size = 4) :
    (Wire.stageWords a).length = Whir384.proofWords := by
  have rows : ∀ r ∈ a.opening.rows, (Wire.rowWords r).length = 12 := by
    intro r hr
    obtain ⟨rlen,clen⟩ := s.rows r hr
    obtain ⟨vs,rfl⟩ := List.length_eq_one_iff.mp rlen
    rw [Wire.rowWords, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      Wire.flat_size limbs 3 vs (fun _ _ => rfl), clen vs (.head _)]
  simp only [Wire.stageWords, List.length_append,
    Wire.flat_size Wire.pairWords 6 a.messages (fun _ _ => rfl),
    Wire.flat_size Wire.rowWords _ _ rows,
    Wire.flat_size CircuitFS.words 6 a.opening.salts (fun _ _ => rfl),
    Wire.flat_size Wire.indexWords 1 a.opening.path.indices.toList (fun _ _ => rfl),
    Wire.flat_size CircuitFS.words 6 a.opening.path.auxHashes.toList (fun _ _ => rfl),
    s.msgs,s.opened,s.salted,s.indices,Array.length_toList,aux]
  rfl

/-- The executable's fixed-size check admits every serialization accepted
by the verifier for this public geometry. It cannot lose an opening merely
because the Steiner witness has a different compressed size. -/
theorem accepted_geometry (seed root : Digest384) (ws : Scaled.Weights) (v : W)
    (as : List Stage)
    (ok : verifyScheduled 2 2 3 4 seed ws v [gf192One] root as = true) :
    (as.flatMap Wire.stageWords).length = Whir384.proofWords := by
  cases as with
  | nil => contradiction
  | cons a rest =>
    rw [verifyScheduled] at ok
    cases hs : replaySC (Scaled.width 2) seed ws v a.messages with
    | none => rw [hs] at ok; contradiction
    | some out =>
      obtain ⟨s,w,u,rs⟩ := out
      rw [hs] at ok
      obtain ⟨ha,hf⟩ := Bool.and_eq_true_iff.mp ok
      have h : authentic 2 3 1 root (indices 0 3 4 s a.root a.ood) a.opening = true := ha
      have shape := Wire.shape 2 3 4 root _ a (replaySC_trace hs).1 (indices_length _ _ _ _ _ _) h
      have emp : rest = [] := List.isEmpty_iff.mp (Bool.and_eq_true_iff.mp hf).1
      rw [emp, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      exact stage_length a shape (aux_size s root a h)

@[expose] def seed (root : Digest384) (x y claim : W) : Digest384 :=
  CircuitFS.step root Whir384.domain (limbs x ++ limbs y ++ limbs claim)

@[expose] def stagesFor (f : Tab) (o : Oracle) (x y v : W) : List Stage :=
  proveScheduled 2 2 3 4 (seed o.tree.root x y v) [(gf192One,[x,y])] v [gf192One] o f

@[expose] def stages (f : Tab) (x y : W) : List Stage :=
  stagesFor f (commit 2 3 [f]) x y (total [(gf192One,[x,y])] f)

theorem stages_complete (f : Tab) (x y : W) :
    let root := (commit 2 3 [f]).tree.root
    let ws := [(gf192One, [x,y])]
    let v := total ws f
    let as := stages f x y
    verifyScheduled 2 2 3 4 (seed root x y v) ws v [gf192One] root as = true ∧
    Wire.readStages 4 2 2 3 (as.flatMap Wire.stageWords) = some (as, []) := by
  intro root ws v as
  have lengths : ∀ z ∈ ws, z.2.length = 2 := by
    intro z hz
    obtain rfl := List.mem_singleton.mp hz
    rfl
  have ok := steps_complete 2 2 3 4 (seed root x y v) ws [gf192One] [f] (by decide)
    (by decide) rfl lengths (by decide) (by decide)
  dsimp only at ok
  rw [weighted_one] at ok
  exact ⟨ok, (Wire.read_stages 4 2 2 3 1 (seed root x y v) ws v root as
    (by decide) (by decide) (by decide) (by decide) ok).1⟩

/-- Byte packet for transaction builders. The first 120 bytes are pinned
by the account creator. The remaining 976 bytes are supplied at verification. -/
@[expose] def packet (f : Tab) (x y : W) : ByteArray :=
  let o := commit 2 3 [f]
  let v := total [(gf192One,[x,y])] f
  let payload := (stagesFor f o x y v).flatMap Wire.stageWords
  ByteArray.mk (wordsLE (CircuitFS.words o.tree.root ++ limbs x ++ limbs y ++ limbs v ++ payload)).toArray

/-- All inputs to the transaction builder have the exact profile length.
No extra bytes follow the canonical proof. The opened terminal rows
contain the four evaluation-table entries, so this profile is public. -/
theorem packet_size (f : Tab) (x y : W) :
    (packet f x y).size = 8 * (Whir384.publicWords + Whir384.proofWords) := by
  have h := accepted_geometry _ _ _ _ _ (stages_complete f x y).1
  unfold stages at h
  simp only [packet, ByteArray.size, List.size_toArray, wordsLE_len, List.length_append, h]
  simp only [CircuitFS.words, limbs, List.length_cons, List.length_nil]
  rfl

/-- Decode the entire stage and pin the root, coordinates and evaluation
to the public prefix. Used as the independent Lean reference by the signed
transaction gate. The executable verifier receives no reference decisions. -/
@[expose] def packetDecision (raw : ByteArray) : Bool := Id.run do
  if raw.size != 8 * (Whir384.publicWords + Whir384.proofWords) then return false
  let some ws := bytesToWordsLEArray raw | return false
  let some (root,ws) := Wire.readHash ws | return false
  let some (x,ws) := Wire.readField ws | return false
  let some (y,ws) := Wire.readField ws | return false
  let some (v,ws) := Wire.readField ws | return false
  let some (as,[]) := Wire.readStages 4 2 2 3 ws | return false
  return verifyScheduled 2 2 3 4 (seed root x y v) [(gf192One,[x,y])] v [gf192One] root as

theorem packetDecision_packet (f : Tab) (x y : W) :
    packetDecision (packet f x y) = true := by
  have h (ws : List UInt64) :
      bytesToWordsLEArray ⟨(wordsLE ws).toArray⟩ = some ws := bytesToWordsLE_wordsLE ws
  obtain ⟨accept,parse⟩ := stages_complete f x y
  unfold stages at parse accept
  simp only [packetDecision, packet_size, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  simp only [packet, h, List.append_assoc, Wire.readHash_words, Wire.readField_limbs, parse, accept]
  rfl

theorem packet_trace (f : Tab) (x y : W) :
    let root := (commit 2 3 [f]).tree.root
    let ws := [(gf192One, [x,y])]
    let v := total ws f
    let as := stages f x y
    Wire.readStages 4 2 2 3 (as.flatMap Wire.stageWords) = some (as, []) ∧
      StageTrace 4 2 3 (seed root x y v) ws v [gf192One] root as :=
  ⟨(stages_complete f x y).2,verifyScheduled_trace _ _ _ _ _ _ _ _ _ _ (stages_complete f x y).1⟩

end Aurora.Target.ChainPackage.WhirSource
end
