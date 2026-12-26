module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Exec.CircuitInstance
public import Aurora.Exec.CircuitStageCodec

/-!
# Statement word codec

`CircuitDynamicStatement.words` is the preimage of the statement digest: the
payload of the first transcript frame and the byte string a freestanding
receiver parses. It is the only variable-length payload of the circuit
transcript whose length is not fixed by an earlier frame, so its unique
readability is what makes the digest name one statement.

`Wire.readStatement` reads the words back with one cursor. Two theorems
relate it to `words`:

* `readStatement_words`: every admitted statement is read back exactly, so
  `words` is injective on admitted statements (`words_injective`);
* `readStatement_exact`: whatever the reader accepts is the canonical
  encoding of the statement it returns, so a receiver that hashes the raw
  words and one that hashes `words` of the parsed statement compute the same
  digest.

Counts are compared with their caps before any read at that length. A
Merkle direction is the word 0 or 1 and nothing else.
-/

set_option autoImplicit false
set_option backward.match.sparseCases false

public section
namespace Aurora.Exec.Circuit384

open Aurora.Prelude Aurora.Exec.FieldsSoA Aurora.Proof.ProvableCircuit
open Aurora.Core.Syntax
open Aurora.Exec.Scaled (W limbs)

/-! ## Word counts -/

@[expose] def affineWordCount (a : SparseAffine W) : Nat :=
  5 + 4 * a.inputs.length + 4 * a.wires.length

@[expose] def rowsWordCount (rows : List (GateRow W)) : Nat :=
  rows.foldr (fun g acc =>
    affineWordCount g.left + affineWordCount g.right + affineWordCount g.out + acc) 0

/-- One sparse term: its index word and three coefficient limbs. -/
@[expose] def termWords (t : Nat × W) : List UInt64 := UInt64.ofNat t.1 :: limbs t.2

/-- One Merkle step: four sibling limbs and the direction word. -/
@[expose] def stepWords (p : MerkleStep256) : List UInt64 :=
  Scaled.digest p.sibling ++ [if p.isRight then 1 else 0]

@[expose] def gateWords (g : GateRow W) : List UInt64 :=
  affineWords g.left ++ affineWords g.right ++ affineWords g.out

theorem affineWords_eq (a : SparseAffine W) :
    affineWords a = limbs a.offset ++
      [UInt64.ofNat a.inputs.length, UInt64.ofNat a.wires.length] ++
      a.inputs.flatMap termWords ++ a.wires.flatMap termWords := rfl

theorem CircuitDynamicStatement.words_eq (s : CircuitDynamicStatement) :
    s.words = [0x33534D54525541, UInt64.ofNat s.numWires, UInt64.ofNat s.pubInputs.size,
       UInt64.ofNat s.circuit.rows.length, UInt64.ofNat s.shell.length,
       UInt64.ofNat s.logQueries] ++
      s.pubInputs.toList.flatMap limbs ++ s.shell.flatMap publicOpWords ++
      s.circuit.rows.flatMap gateWords := rfl

theorem flatMap_limbs_length (xs : List W) : (xs.flatMap limbs).length = 3 * xs.length :=
  Wire.flat_size limbs 3 xs (fun _ _ => rfl)

theorem flatMap_termWords_length (ts : List (Nat × W)) :
    (ts.flatMap termWords).length = 4 * ts.length :=
  Wire.flat_size termWords 4 ts (fun _ _ => rfl)

theorem affineWords_length (a : SparseAffine W) :
    (affineWords a).length = affineWordCount a := by
  rw [affineWords_eq]
  simp only [List.length_append, flatMap_termWords_length, affineWordCount]
  change 3 + 2 + 4 * a.inputs.length + 4 * a.wires.length = _
  omega

theorem gateWords_length (g : GateRow W) :
    (gateWords g).length =
      affineWordCount g.left + affineWordCount g.right + affineWordCount g.out := by
  rw [gateWords, List.length_append, List.length_append, affineWords_length,
    affineWords_length, affineWords_length]

theorem rowsWords_length :
    ∀ (rows : List (GateRow W)), (rows.flatMap gateWords).length = rowsWordCount rows
  | [] => rfl
  | g :: rows => by
    rw [List.flatMap_cons, List.length_append, gateWords_length, rowsWords_length rows]
    rfl

theorem CircuitDynamicStatement.words_length (s : CircuitDynamicStatement) :
    s.words.length =
      6 + 3 * s.pubInputs.size + (s.shell.flatMap publicOpWords).length +
        rowsWordCount s.circuit.rows := by
  rw [s.words_eq]
  simp only [List.length_append, flatMap_limbs_length, Array.length_toList, rowsWords_length]
  rfl

theorem rowsWordCount_mem {rows : List (GateRow W)} {g : GateRow W} (h : g ∈ rows) :
    affineWordCount g.left + affineWordCount g.right + affineWordCount g.out ≤
      rowsWordCount rows := by
  induction rows with
  | nil => cases h
  | cons x xs ih =>
    change _ ≤ affineWordCount x.left + affineWordCount x.right + affineWordCount x.out +
      rowsWordCount xs
    cases h with
    | head => omega
    | tail _ h => have := ih h; omega

theorem shell_length_le (shell : List ShellOp)
    (allowed : ∀ op ∈ shell, publicOpAllowed op = true) :
    shell.length ≤ (shell.flatMap publicOpWords).length := by
  induction shell with
  | nil => exact Nat.le_refl 0
  | cons op ops ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons]
    have one : 1 ≤ (publicOpWords op).length := by
      have a := allowed op (.head _)
      cases op <;> first
        | exact absurd a Bool.false_ne_true
        | exact Nat.succ_le_succ (Nat.zero_le _)
    have := ih (fun o ho => allowed o (.tail _ ho))
    omega

namespace Wire

/-! ## Readers -/

/-- A count word, refused above its public cap before anything is read at that length. -/
@[expose] def readCount (cap : Nat) : Reader Nat
  | x :: rest => if x.toNat ≤ cap then some (x.toNat,rest) else none
  | [] => none

@[expose] def readHash256 : Reader Hash256
  | a :: b :: c :: d :: rest => some (⟨a,b,c,d⟩,rest)
  | _ => none

/-- The direction word is 0 or 1. Any other value is refused. -/
@[expose] def readStep : Reader MerkleStep256
  | a :: b :: c :: d :: bit :: rest =>
    if bit = 0 then some (⟨⟨a,b,c,d⟩,false⟩,rest)
    else if bit = 1 then some (⟨⟨a,b,c,d⟩,true⟩,rest)
    else none
  | _ => none

@[expose] def boundaryOfTag (t : UInt64) : Option BoundaryKind :=
  if t = 1 then some .committedCell
  else if t = 3 then some .authenticatedInput
  else if t = 4 then some .virtualWire
  else if t = 5 then some .sharedNode
  else none

/-- Tag 2 is a Merkle check with at most 64 steps. Tags 1, 3, 4 and 5 are
the four boundary kinds. No other shell operation has a public encoding. -/
@[expose] def readShellOp : Reader ShellOp
  | [] => none
  | tag :: xs =>
    if tag = 2 then do
      let (leaf,xs) ← readHash256 xs
      let (root,xs) ← readHash256 xs
      let (n,xs) ← readCount 64 xs
      let (path,xs) ← many readStep n xs
      return (.verifyMerkle256 leaf root path,xs)
    else do
      let kind ← boundaryOfTag tag
      let (a,xs) ← readHash256 xs
      let (b,xs) ← readHash256 xs
      return (.checkBoundary kind a b,xs)

@[expose] def readTerm : Reader (Nat × W)
  | i :: x :: y :: z :: rest => some ((i.toNat,⟨x,y,z⟩),rest)
  | _ => none

@[expose] def readAffine : Reader (SparseAffine W) := fun xs => do
  let (offset,xs) ← readField xs
  let (ni,xs) ← readIndex xs
  let (nw,xs) ← readIndex xs
  let (inputs,xs) ← many readTerm ni xs
  let (wires,xs) ← many readTerm nw xs
  return (⟨offset,inputs,wires⟩,xs)

@[expose] def readGate : Reader (GateRow W) := fun xs => do
  let (l,xs) ← readAffine xs
  let (r,xs) ← readAffine xs
  let (o,xs) ← readAffine xs
  return (⟨l,r,o⟩,xs)

/-- Header, public inputs, shell and rows, then the end of the stream. The
three bank counts and the query exponent are capped as in `admitted`. -/
@[expose] def readStatement (ws : Stream) : Option CircuitDynamicStatement := do
  let tag :: xs := ws | none
  guard (tag = 0x33534D54525541)
  let (n,xs) ← readCount CircuitDynamicStatement.maxBank xs
  let (p,xs) ← readCount CircuitDynamicStatement.maxBank xs
  let (r,xs) ← readCount CircuitDynamicStatement.maxBank xs
  let (h,xs) ← readIndex xs
  let (k,xs) ← readCount shippedLogQueries xs
  let (pub,xs) ← many readField p xs
  let (shell,xs) ← many readShellOp h xs
  let (rows,xs) ← many readGate r xs
  guard xs.isEmpty
  return { circuit := ⟨rows,p⟩, pubInputs := pub.toArray, numWires := n, shell := shell,
           logQueries := k }

/-! ## Reading what was written -/

theorem readCount_word (cap n : Nat) (h : n ≤ cap) (small : n < UInt64.size) (rest : Stream) :
    readCount cap (UInt64.ofNat n :: rest) = some (n,rest) := by
  rw [readCount, UInt64.toNat_ofNat_of_lt' small, ite_eq_left h]

theorem readIndex_word (n : Nat) (small : n < UInt64.size) (rest : Stream) :
    readIndex (UInt64.ofNat n :: rest) = some (n,rest) := by
  rw [readIndex, UInt64.toNat_ofNat_of_lt' small]

theorem readHash256_digest (h : Hash256) (rest : Stream) :
    readHash256 (Scaled.digest h ++ rest) = some (h,rest) := rfl

theorem readStep_words (p : MerkleStep256) (rest : Stream) :
    readStep (stepWords p ++ rest) = some (p,rest) := by
  obtain ⟨⟨a,b,c,d⟩,right⟩ := p
  cases right <;> rfl

theorem readTerm_words (t : Nat × W) (small : t.1 < UInt64.size) (rest : Stream) :
    readTerm (termWords t ++ rest) = some (t,rest) := by
  obtain ⟨i,⟨x,y,z⟩⟩ := t
  change some ((((UInt64.ofNat i).toNat,(⟨x,y,z⟩ : W)) : Nat × W),rest) = _
  rw [UInt64.toNat_ofNat_of_lt' small]

theorem readShellOp_words (op : ShellOp) (allowed : publicOpAllowed op = true) (rest : Stream) :
    readShellOp (publicOpWords op ++ rest) = some (op,rest) := by
  cases op with
  | checkBoundary kind a b => cases kind <;> rfl
  | verifyMerkle256 leaf root path =>
    have short : path.length ≤ 64 := of_decide_eq_true allowed
    have steps := many_read readStep stepWords path (fun p _ => readStep_words p) rest
    change readShellOp (2 :: (Scaled.digest leaf ++ (Scaled.digest root ++
      (UInt64.ofNat path.length :: (path.flatMap stepWords ++ rest))))) = _
    simp only [readShellOp, ↓reduceIte, readHash256_digest,
      readCount_word 64 path.length short (Nat.lt_of_le_of_lt short (by decide)), steps,
      Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  | absorbWords _ => exact absurd allowed Bool.false_ne_true
  | squeezeChallenge _ => exact absurd allowed Bool.false_ne_true
  | verifyAjtaiModuleSis _ _ _ _ _ _ => exact absurd allowed Bool.false_ne_true
  | verifyVoleItMac _ _ _ _ => exact absurd allowed Bool.false_ne_true
  | runAlgebraicOps _ => exact absurd allowed Bool.false_ne_true

/-- Every count and index of a sparse affine form fits one word. -/
structure AffineFits (a : SparseAffine W) : Prop where
  inputs : a.inputs.length < UInt64.size
  wires : a.wires.length < UInt64.size
  inputIndex : ∀ t ∈ a.inputs, t.1 < UInt64.size
  wireIndex : ∀ t ∈ a.wires, t.1 < UInt64.size

theorem readAffine_words (a : SparseAffine W) (fits : AffineFits a) (rest : Stream) :
    readAffine (affineWords a ++ rest) = some (a,rest) := by
  have ins := many_read readTerm termWords a.inputs
    (fun t ht => readTerm_words t (fits.inputIndex t ht))
  have ws := many_read readTerm termWords a.wires
    (fun t ht => readTerm_words t (fits.wireIndex t ht)) rest
  rw [affineWords_eq]
  simp only [readAffine, List.append_assoc, List.cons_append, List.nil_append, readField_limbs,
    readIndex_word _ fits.inputs, readIndex_word _ fits.wires, ins, ws,
    Option.bind_eq_bind, Option.bind_some, Option.pure_def]

theorem readGate_words (g : GateRow W) (l : AffineFits g.left) (r : AffineFits g.right)
    (o : AffineFits g.out) (rest : Stream) :
    readGate (gateWords g ++ rest) = some (g,rest) := by
  simp only [readGate, gateWords, List.append_assoc, readAffine_words _ l,
    readAffine_words _ r, readAffine_words _ o, Option.bind_eq_bind, Option.bind_some,
    Option.pure_def]

/-- The hypotheses are the size facts of an admitted statement, stated
separately so that the word bound is used once. -/
theorem readStatement_words_of (s : CircuitDynamicStatement)
    (inputs : s.pubInputs.size = s.circuit.numInputs)
    (wires : s.numWires ≤ CircuitDynamicStatement.maxBank)
    (pubs : s.pubInputs.size ≤ CircuitDynamicStatement.maxBank)
    (rows : s.circuit.rows.length ≤ CircuitDynamicStatement.maxBank)
    (profile : s.logQueries ≤ shippedLogQueries)
    (ops : s.shell.length < UInt64.size)
    (allowed : ∀ op ∈ s.shell, publicOpAllowed op = true)
    (fits : ∀ g ∈ s.circuit.rows, AffineFits g.left ∧ AffineFits g.right ∧ AffineFits g.out) :
    readStatement s.words = some s := by
  obtain ⟨⟨gates,ni⟩,pub,n,shell,k⟩ := s
  have bank : CircuitDynamicStatement.maxBank < UInt64.size := by decide
  have rp := many_read readField limbs pub.toList (fun x _ => readField_limbs x)
  have rs := many_read readShellOp publicOpWords shell
    (fun op h => readShellOp_words op (allowed op h))
  have rg := many_read readGate gateWords gates
    (fun g h => readGate_words g (fits g h).1 (fits g h).2.1 (fits g h).2.2) []
  rw [Array.length_toList] at rp
  rw [List.append_nil] at rg
  dsimp only at inputs wires pubs rows profile ops
  subst inputs
  rw [CircuitDynamicStatement.words_eq]
  dsimp only
  simp only [readStatement, List.cons_append, List.nil_append, List.append_assoc, guard,
    ↓reduceIte, readCount_word _ n wires (Nat.lt_of_le_of_lt wires bank),
    readCount_word _ pub.size pubs (Nat.lt_of_le_of_lt pubs bank),
    readCount_word _ gates.length rows (Nat.lt_of_le_of_lt rows bank),
    readIndex_word _ ops,
    readCount_word _ k profile (Nat.lt_of_le_of_lt profile (by decide)),
    rp, rs, rg, List.isEmpty_nil, Array.toArray_toList,
    Option.bind_eq_bind, Option.bind_some, Option.pure_def]


/-- Every admitted statement is read back from its own words. -/
theorem readStatement_words (s : CircuitDynamicStatement) (ok : s.admitted = true) :
    readStatement s.words = some s := by
  obtain ⟨h4,profile⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨h3,short⟩ := Bool.and_eq_true_iff.mp h4
  obtain ⟨h2,shell⟩ := Bool.and_eq_true_iff.mp h3
  obtain ⟨dims,fit⟩ := Bool.and_eq_true_iff.mp h2
  obtain ⟨inputs,wires,pubs,rows⟩ := of_decide_eq_true dims
  have profile := of_decide_eq_true profile
  have short := of_decide_eq_true short
  have allowed : ∀ op ∈ s.shell, publicOpAllowed op = true :=
    List.all_eq_true.mp (Bool.and_eq_true_iff.mp shell).1
  have total := s.words_length
  have opsLe := shell_length_le s.shell allowed
  have mw : CircuitDynamicStatement.maxWords = 1048576 := rfl
  have mb : CircuitDynamicStatement.maxBank = 16384 := rfl
  have sz : UInt64.size = 18446744073709551616 := rfl
  have index (a : SparseAffine W)
      (h : ((a.inputs.all fun t => decide (t.1 < s.pubInputs.size)) &&
        (a.wires.all fun t => decide (t.1 < s.numWires))) = true)
      (len : affineWordCount a ≤ CircuitDynamicStatement.maxWords) : AffineFits a := by
    obtain ⟨hi,hw⟩ := Bool.and_eq_true_iff.mp h
    have hi := List.all_eq_true.mp hi
    have hw := List.all_eq_true.mp hw
    unfold affineWordCount at len
    exact ⟨by omega, by omega,
      fun t ht => Nat.lt_trans (of_decide_eq_true (hi t ht)) (by omega),
      fun t ht => Nat.lt_trans (of_decide_eq_true (hw t ht)) (by omega)⟩
  refine readStatement_words_of s inputs wires pubs rows profile (by omega) allowed ?_
  intro g hg
  have cnt := rowsWordCount_mem hg
  obtain ⟨hlr,ho⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp fit g hg)
  obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp hlr
  exact ⟨index g.left hl (by omega), index g.right hr (by omega), index g.out ho (by omega)⟩

/-! ## Writing what was read -/

/-- `get` consumes exactly the words `put` writes for the value it returns. -/
@[expose] def Exact {α : Type} (get : Reader α) (put : α → Stream) : Prop :=
  ∀ xs v rest, get xs = some (v,rest) → xs = put v ++ rest

theorem many_exact {α : Type} {get : Reader α} {put : α → Stream} (ex : Exact get put) :
    ∀ (n : Nat) (xs : Stream) (vs : List α) (rest : Stream),
      many get n xs = some (vs,rest) → xs = vs.flatMap put ++ rest ∧ vs.length = n
  | 0, xs, vs, rest, h => by
    simp only [many, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl,rfl⟩ := h
    exact ⟨rfl,rfl⟩
  | n+1, xs, vs, rest, h => by
    simp only [many, Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists,
      Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨v,ys,hv,us,zs,hu,rfl,rfl⟩ := h
    obtain ⟨e,len⟩ := many_exact ex n ys us zs hu
    rw [ex xs v ys hv, e, List.flatMap_cons, List.append_assoc, List.length_cons, len]
    exact ⟨rfl,rfl⟩

theorem many_forall {α : Type} {get : Reader α} {P : α → Prop}
    (hp : ∀ xs v rest, get xs = some (v,rest) → P v) :
    ∀ (n : Nat) (xs : Stream) (vs : List α) (rest : Stream),
      many get n xs = some (vs,rest) → ∀ v ∈ vs, P v
  | 0, xs, vs, rest, h => by
    simp only [many, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl,rfl⟩ := h
    intro v hv
    cases hv
  | n+1, xs, vs, rest, h => by
    simp only [many, Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists,
      Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨v,ys,hv,us,zs,hu,rfl,rfl⟩ := h
    intro u hu'
    cases hu' with
    | head => exact hp xs v ys hv
    | tail _ m => exact many_forall hp n ys us zs hu u m

theorem readField_exact : Exact readField limbs := by
  intro xs v rest h
  unfold readField at h
  split at h
  · cases h; rfl
  · cases h

theorem readHash256_exact : Exact readHash256 Scaled.digest := by
  intro xs v rest h
  unfold readHash256 at h
  split at h
  · cases h; rfl
  · cases h

theorem readIndex_exact (xs : Stream) (n : Nat) (rest : Stream)
    (h : readIndex xs = some (n,rest)) : xs = UInt64.ofNat n :: rest := by
  unfold readIndex at h
  split at h
  · cases h; rw [UInt64.ofNat_toNat]
  · cases h

theorem readCount_exact (cap : Nat) (xs : Stream) (n : Nat) (rest : Stream)
    (h : readCount cap xs = some (n,rest)) : xs = UInt64.ofNat n :: rest ∧ n ≤ cap := by
  unfold readCount at h
  split at h
  · split at h
    · next le => cases h; rw [UInt64.ofNat_toNat]; exact ⟨rfl,le⟩
    · cases h
  · cases h

theorem readStep_exact : Exact readStep stepWords := by
  intro xs v rest h
  unfold readStep at h
  split at h
  · split at h
    · next zero => cases h; rw [zero]; rfl
    · split at h
      · next one => cases h; rw [one]; rfl
      · cases h
  · cases h

theorem readTerm_exact : Exact readTerm termWords := by
  intro xs v rest h
  unfold readTerm at h
  split at h
  · cases h
    change _ = UInt64.ofNat _ :: _
    rw [UInt64.ofNat_toNat]
    rfl
  · cases h

theorem boundaryTag_of (t : UInt64) (k : BoundaryKind) (h : boundaryOfTag t = some k) :
    boundaryTag k = t := by
  unfold boundaryOfTag at h
  split at h
  next ht => cases h; exact ht.symm
  split at h
  next ht => cases h; exact ht.symm
  split at h
  next ht => cases h; exact ht.symm
  split at h
  next ht => cases h; exact ht.symm
  cases h

/-- The reader returns only operations with a public encoding, and only
from that encoding. -/
theorem readShellOp_exact (xs : Stream) (op : ShellOp) (rest : Stream)
    (h : readShellOp xs = some (op,rest)) :
    xs = publicOpWords op ++ rest ∧ publicOpAllowed op = true := by
  unfold readShellOp at h
  split at h
  · cases h
  · rename_i tag ys
    split at h
    · rename_i two
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists,
        Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨leaf,x1,h1,root,x2,h2,n,x3,h3,path,x4,h4,rfl,rfl⟩ := h
      obtain ⟨e3,short⟩ := readCount_exact 64 _ _ _ h3
      obtain ⟨e4,len⟩ := many_exact readStep_exact _ _ _ _ h4
      subst len
      refine ⟨?_,decide_eq_true short⟩
      change _ = [2] ++ Scaled.digest leaf ++ Scaled.digest root ++
        [UInt64.ofNat path.length] ++ path.flatMap stepWords ++ x4
      rw [two, readHash256_exact _ _ _ h1, readHash256_exact _ _ _ h2, e3, e4]
      simp only [List.append_assoc, List.cons_append, List.nil_append]
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists,
        Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨kind,hk,a,x1,h1,b,x2,h2,rfl,rfl⟩ := h
      refine ⟨?_,rfl⟩
      change _ = boundaryTag kind :: (Scaled.digest a ++ Scaled.digest b) ++ x2
      rw [boundaryTag_of _ _ hk, readHash256_exact _ _ _ h1, readHash256_exact _ _ _ h2]
      simp only [List.append_assoc, List.cons_append]

theorem readAffine_exact : Exact readAffine affineWords := by
  intro xs a rest h
  simp only [readAffine, Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists,
    Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨off,x1,h1,ni,x2,h2,nw,x3,h3,ins,x4,h4,ws,x5,h5,rfl,rfl⟩ := h
  obtain ⟨e4,l4⟩ := many_exact readTerm_exact _ _ _ _ h4
  obtain ⟨e5,l5⟩ := many_exact readTerm_exact _ _ _ _ h5
  subst l4 l5
  rw [affineWords_eq, readField_exact _ _ _ h1, readIndex_exact _ _ _ h2,
    readIndex_exact _ _ _ h3, e4, e5]
  simp only [List.append_assoc, List.cons_append, List.nil_append]

theorem readGate_exact : Exact readGate gateWords := by
  intro xs g rest h
  simp only [readGate, Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists,
    Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨l,x1,h1,r,x2,h2,o,x3,h3,rfl,rfl⟩ := h
  rw [gateWords, readAffine_exact _ _ _ h1, readAffine_exact _ _ _ h2,
    readAffine_exact _ _ _ h3]
  simp only [List.append_assoc]

/-- Whatever the reader accepts is the canonical encoding of the statement
it returns: no second word string decodes to the same statement, and the
digest of the parsed statement is the digest of the words read. The three
bank counts, the query exponent, the public arity and every shell
operation already satisfy their part of `admitted`. -/
theorem readStatement_exact (ws : Stream) (s : CircuitDynamicStatement)
    (h : readStatement ws = some s) :
    s.words = ws ∧ s.pubInputs.size = s.circuit.numInputs ∧
      s.numWires ≤ CircuitDynamicStatement.maxBank ∧
      s.pubInputs.size ≤ CircuitDynamicStatement.maxBank ∧
      s.circuit.rows.length ≤ CircuitDynamicStatement.maxBank ∧
      s.logQueries ≤ shippedLogQueries ∧ s.shell.all publicOpAllowed = true := by
  cases ws with
  | nil => cases h
  | cons tag xs =>
    by_cases magic : tag = 0x33534D54525541
    · simp only [readStatement, guard, magic, ↓reduceIte, Option.bind_eq_bind,
        Option.bind_eq_some_iff, Prod.exists, Option.pure_def, Option.some.injEq] at h
      obtain ⟨_,_,n,x1,h1,p,x2,h2,r,x3,h3,c,x4,h4,k,x5,h5,pub,x6,h6,shell,x7,h7,
        rows,x8,h8,_,fin,rfl⟩ := h
      have done : x8 = [] := by
        cases x8 with
        | nil => rfl
        | cons _ _ => cases fin
      obtain ⟨e1,wires⟩ := readCount_exact _ _ _ _ h1
      obtain ⟨e2,pubs⟩ := readCount_exact _ _ _ _ h2
      obtain ⟨e3,gates⟩ := readCount_exact _ _ _ _ h3
      have e4 := readIndex_exact _ _ _ h4
      obtain ⟨e5,profile⟩ := readCount_exact _ _ _ _ h5
      obtain ⟨e6,l6⟩ := many_exact readField_exact _ _ _ _ h6
      obtain ⟨e7,l7⟩ := many_exact
        (fun ys v rest hv => (readShellOp_exact ys v rest hv).1) _ _ _ _ h7
      obtain ⟨e8,l8⟩ := many_exact readGate_exact _ _ _ _ h8
      have allowed := many_forall
        (fun ys v rest hv => (readShellOp_exact ys v rest hv).2) _ _ _ _ h7
      subst l6 l7 l8 done
      refine ⟨?_,rfl,wires,pubs,gates,profile,List.all_eq_true.mpr allowed⟩
      change [0x33534D54525541, UInt64.ofNat n, UInt64.ofNat pub.length,
        UInt64.ofNat rows.length, UInt64.ofNat shell.length, UInt64.ofNat k] ++
        pub.flatMap limbs ++ shell.flatMap publicOpWords ++ rows.flatMap gateWords = tag :: xs
      rw [magic, e1, e2, e3, e4, e5, e6, e7, e8]
      simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil]
    · simp only [readStatement, guard, magic, ↓reduceIte, Option.bind_eq_bind,
        Option.bind_eq_some_iff, Prod.exists, Option.pure_def, Option.some.injEq] at h
      obtain ⟨_,bad,_⟩ := h
      cases bad

end Wire

/-- The digest preimage names one admitted statement. -/
theorem CircuitDynamicStatement.words_injective {s t : CircuitDynamicStatement}
    (hs : s.admitted = true) (ht : t.admitted = true) (same : s.words = t.words) : s = t := by
  have a := Wire.readStatement_words s hs
  rw [same, Wire.readStatement_words t ht] at a
  exact (Option.some.inj a).symm

end Aurora.Exec.Circuit384
end
