module
/-
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Exec.KeccakGkr384.Sumcheck
public import Aurora.Exec.CircuitCodec
public import Aurora.Exec.AprofWords

/-!
# Packed Keccak GKR transcript

The caller supplies the batch exponent, public statement digest and Stage-0
root. All counts follow from the exponent. A byte string can decode for only
one exponent, statement digest and root. The final linear reduction uses the
eleven position coordinates after the instance point has been fixed.
-/

set_option autoImplicit false
set_option backward.match.sparseCases false
public section
namespace Aurora.Exec.KeccakGkr384

open Aurora.Prelude
open Aurora.Exec.Scaled (W limbs)
open Aurora.Exec.Circuit384 (tripleWords)
open Aurora.Exec.Circuit384.Wire (Stream Reader readHash readField readTriple many
  triple_read many_read flat_size readHash_words readField_limbs)

structure Proof where
  output : W
  layers : List LayerProof
  finish : LayerProof
  deriving DecidableEq, Repr, Inhabited

@[expose] def Proof.Shape (π : Proof) (p : Nat) : Prop :=
  π.layers.length = 24 ∧ (∀ l ∈ π.layers, l.messages.length = 11+p) ∧
    π.finish.messages.length = 11

/-- Sixteen header and output words. Each cubic message and each terminal
triple occupies nine words. Counts exclude the external WHIR opening. -/
@[expose] def proofBytes (p : Nat) : Nat :=
  (16 + (9 * (11+p) + 9) * 24 + (9 * 11 + 9)) * 8

theorem proofBytes_profiles : proofBytes 5 = 30368 ∧ proofBytes 6 = 32096 := by decide

namespace Codec

/-- Little-endian ASCII AURKGKR1. -/
@[expose] def tag : UInt64 := 0x31524b474b525541

@[expose] def layerWords (l : LayerProof) : Stream :=
  l.messages.flatMap tripleWords ++ tripleWords l.terminal

@[expose] def bodyWords (π : Proof) : Stream :=
  limbs π.output ++ (π.layers.flatMap layerWords ++ layerWords π.finish)

@[expose] def frameWords (st root : Digest384) (π : Proof) : Stream :=
  tag :: (CircuitFS.words st ++ (CircuitFS.words root ++ bodyWords π))

@[expose] def readHeader (xs : Stream) : Option (Digest384 × Digest384 × Stream) := do
  let magic :: xs := xs | none
  guard (magic = tag)
  let (st, xs) ← readHash xs
  let (root, xs) ← readHash xs
  return (st,root,xs)

@[expose] def readLayer (n : Nat) : Reader LayerProof := fun xs => do
  let (msg,xs) ← many readTriple n xs
  let (t,xs) ← readTriple xs
  return (⟨msg,t⟩,xs)

@[expose] def readBody (p : Nat) (xs : Stream) : Option Proof := do
  let (output,xs) ← readField xs
  let (layers,xs) ← many (readLayer (11+p)) 24 xs
  let (finish,xs) ← readLayer 11 xs
  guard xs.isEmpty
  return ⟨output,layers,finish⟩

theorem layer_size (n : Nat) (l : LayerProof) (h : l.messages.length = n) :
    (layerWords l).length = 9*n + 9 := by
  rw [layerWords, List.length_append, flat_size tripleWords 9 l.messages (fun _ _ => rfl), h]
  rfl

theorem frame_size (p : Nat) (st root : Digest384) (π : Proof) (h : π.Shape p) :
    (frameWords st root π).length * 8 = proofBytes p := by
  simp only [frameWords, bodyWords, List.length_cons, List.length_append,
    flat_size layerWords (9*(11+p)+9) π.layers (fun l hl => layer_size _ l (h.2.1 l hl)),
    h.1, layer_size 11 π.finish h.2.2, CircuitFS.words, limbs, List.length_nil, proofBytes]
  omega

theorem header_read (st root : Digest384) (π : Proof) :
    readHeader (frameWords st root π) = some (st,root,bodyWords π) := by
  simp only [readHeader, frameWords, guard, ↓reduceIte,
    readHash_words, Option.bind_eq_bind, Option.bind_some]
  rfl

theorem layer_read (n : Nat) (l : LayerProof) (h : l.messages.length = n) (xs : Stream) :
    readLayer n (layerWords l ++ xs) = some (l,xs) := by
  have msg := many_read readTriple tripleWords l.messages (fun t _ => triple_read t)
  rw [h] at msg
  simp only [readLayer, layerWords, List.append_assoc, msg, triple_read,
    Option.bind_eq_bind, Option.bind_some]
  rfl

theorem body_read (p : Nat) (π : Proof) (h : π.Shape p) :
    readBody p (bodyWords π) = some π := by
  have layers := many_read (readLayer (11+p)) layerWords π.layers
    (fun l hl => layer_read _ l (h.2.1 l hl))
  rw [h.1] at layers
  have finish := layer_read 11 π.finish h.2.2 []
  rw [List.append_nil] at finish
  simp only [readBody, bodyWords, readField_limbs, layers, finish, guard, List.isEmpty_nil,
    ↓reduceIte, Option.bind_eq_bind, Option.bind_some]
  rfl

private theorem read_many_shape {α : Type} (get : Reader α) {n : Nat} {xs rest : Stream}
    {ys : List α} (h : many get n xs = some (ys,rest)) :
    ys.length = n ∧ ∀ y ∈ ys, ∃ a b, get a = some (y,b) := by
  induction n generalizing xs ys with
  | zero =>
    rw [many] at h
    cases h
    exact ⟨rfl, fun _ h => nomatch h⟩
  | succ n ih =>
    rw [many] at h
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists, Option.pure_def,
      Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨y,z,hy,tail,r,ht,rfl,rfl⟩ := h
    obtain ⟨len,each⟩ := ih ht
    exact ⟨congrArg Nat.succ len, List.forall_mem_cons.mpr ⟨⟨xs,z,hy⟩,each⟩⟩

private theorem read_layer_shape {n : Nat} {xs rest : Stream} {l : LayerProof}
    (h : readLayer n xs = some (l,rest)) : l.messages.length = n := by
  simp only [readLayer, Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists,
    Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨ms,ys,hm,_,_,_,_,_,rfl,_⟩ := h
  exact (read_many_shape readTriple hm).1

theorem read_body_shape {p : Nat} {xs : Stream} {π : Proof}
    (h : readBody p xs = some π) : π.Shape p := by
  simp only [readBody, Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists,
    Option.pure_def, Option.some.injEq] at h
  obtain ⟨_,_,_,_,_,hl,_,_,hf,_,_,rfl⟩ := h
  obtain ⟨len,each⟩ := read_many_shape _ hl
  refine ⟨len, ?_, read_layer_shape hf⟩
  intro l hit
  obtain ⟨_,_,ok⟩ := each l hit
  exact read_layer_shape ok

end Codec

@[expose] def encodeProof (st root : Digest384) (π : Proof) : ByteArray :=
  (wordsLE (Codec.frameWords st root π)).toByteArray

/-- Check exact byte length before any parse, then check both complete
digests before reading a single cubic message. -/
@[expose] def decodeProof (p : Nat) (st root : Digest384) (raw : ByteArray) : Option Proof :=
  if raw.size = proofBytes p then
    match (WitnessFree.bytesToWordsLEArray raw).bind Codec.readHeader with
    | some (a,b,xs) => if a = st ∧ b = root then Codec.readBody p xs else none
    | none => none
  else none

theorem encodeProof_size (p : Nat) (st root : Digest384) (π : Proof) (shape : π.Shape p) :
    (encodeProof st root π).size = proofBytes p := by
  rw [encodeProof, List.size_toByteArray, wordsLE_len, Codec.frame_size p st root π shape]

theorem decodeProof_encodeProof (p : Nat) (st root : Digest384) (π : Proof) (shape : π.Shape p) :
    decodeProof p st root (encodeProof st root π) = some π := by
  rw [decodeProof, ite_eq_left (encodeProof_size p st root π shape), encodeProof,
    WitnessFree.bytesToWordsLEArray_wordsLE, Option.bind_some, Codec.header_read]
  exact (ite_eq_left (And.intro rfl rfl)).trans (Codec.body_read p π shape)

theorem decodeProof_spec {p : Nat} {st root : Digest384} {raw : ByteArray} {π : Proof}
    (h : decodeProof p st root raw = some π) :
    raw.size = proofBytes p ∧ π.Shape p ∧
      ∃ xs, (WitnessFree.bytesToWordsLEArray raw).bind Codec.readHeader = some (st,root,xs) ∧
        Codec.readBody p xs = some π := by
  unfold decodeProof at h
  split at h
  · rename_i len
    split at h
    · rename_i a b xs read
      split at h
      · rename_i eq
        obtain ⟨rfl,rfl⟩ := eq
        exact ⟨len,Codec.read_body_shape h,xs,read,h⟩
      · contradiction
    · contradiction
  · contradiction

theorem decodeProof_unique {p q : Nat} {st root st' root' : Digest384}
    {raw : ByteArray} {π π' : Proof}
    (a : decodeProof p st root raw = some π) (b : decodeProof q st' root' raw = some π') :
    p = q ∧ st = st' ∧ root = root' ∧ π = π' := by
  obtain ⟨ha,_,xs,hx,ba⟩ := decodeProof_spec a
  obtain ⟨hb,_,ys,hy,bb⟩ := decodeProof_spec b
  have dim : p = q := by unfold proofBytes at ha hb; omega
  subst q
  obtain ⟨rfl,rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (hx.symm.trans hy)) |>.imp_right Prod.mk.inj
  exact ⟨rfl,rfl,rfl,Option.some.inj (ba.symm.trans bb)⟩

theorem decodeProof_trailing (p : Nat) (st root : Digest384) (π : Proof) (shape : π.Shape p)
    (suffix : ByteArray) (pos : 0 < suffix.size) :
    decodeProof p st root (encodeProof st root π ++ suffix) = none := by
  rw [decodeProof, ByteArray.size_append, encodeProof_size p st root π shape, ite_eq_right]
  exact Nat.ne_of_gt (Nat.lt_add_of_pos_right pos)

end Aurora.Exec.KeccakGkr384
end
