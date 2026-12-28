module
/-
Copyright (c) 2026. Released under the GNU Affero General Public License v3.0.
-/
public import Aurora.Proof.CompactTree
public import Aurora.Exec.CircuitCodec
public import Aurora.Exec.ByteCursor
import all Aurora.Proof.ArbitraryVkTreePcd
import all Aurora.Proof.VirtualSpartanMosaic

/-!
# Transport for the arbitrary-key tree

The receiver owns the registry and the ordered public tree, including its
commitments. The proof contains a format tag, one length and one leaf wire
per occurrence in left-to-right order, then the merge and root streams.
-/
set_option autoImplicit false
public section
namespace Aurora.Proof.ArbitraryVkTreePcd
open Aurora.Prelude Aurora.Exec Aurora.Exec.FieldsSoA
open Aurora.Proof.VirtualSpartanMosaic Aurora.Proof.VirtualSpartanMosaic.Spartan
open Aurora.Proof.MosaicHolography Aurora.Proof.FoldCore
open Aurora.Exec.Scaled (W limbs)
open Aurora.Exec.Circuit384.Wire (readField readPair readTriple many pairWords readIndex)
variable {nu : Nat} {P : Type}

abbrev PublicTree := ProofTree Unit

namespace TreeWire

/-- A merge always has 2ν messages and one terminal field value. -/
@[expose] def rootBytes (r : RootProof) :=
  (wordsLE (r.merges.length.toUInt64 ::
    (r.merges.flatMap (fun m => m.rounds.flatMap pairWords ++ limbs m.gamma) ++
      r.rounds.length.toUInt64 :: r.rounds.flatMap pairWords))).toByteArray

private def readMerge (n : Nat) (ws : List UInt64) : Option (Message W × List UInt64) := do
  let (rounds,ws) ← many readPair (n+n) ws
  let (v,ws) ← readField ws
  return (⟨rounds,v⟩,ws)

private def readRoot (n leaves : Nat) (c : ByteCursor) : Option RootProof := do
  let ws ← WitnessFree.bytesToWordsLEArray (c.raw.extract c.byteOff c.raw.size)
  let (count,ws) ← readIndex ws
  guard (count < leaves)
  let (ms,ws) ← many (readMerge n) count ws
  let (k,ws) ← readIndex ws
  guard (k = 0 ∨ k = n+n)
  let (rs,[]) ← many readPair k ws | none
  return ⟨ms,rs⟩

private def block (c : ByteCursor) : Option (ByteArray × ByteCursor) := do
  let (n,d) ← readU64LE c
  let stop := d.byteOff + n.toNat
  guard (stop ≤ d.raw.size)
  return (d.raw.extract d.byteOff stop,⟨d.raw,stop⟩)

private def ports : Nat → ByteCursor → Option (List ByteArray × ByteCursor)
  | 0, c => some ([],c)
  | n+1, c => do
    let (raw,d) ← block c
    let (xs,e) ← ports n d
    return (raw :: xs,e)

/-- The proof type fixes the tag, sender and parser together. -/
structure Codec (P : Type) where
  tag : UInt64
  write : P → ByteArray
  read : {n : Nat} → Packet Unit n → ByteArray → Option P

private def header (n k extra : Nat) (bs : ByteArray) := do
  let inner := 3*n + k + 2
  let size := 72*(n+1) + 48*(inner+extra)
  guard (size ≤ bs.size)
  let ws ← WitnessFree.bytesToWordsLEArray (bs.extract 0 size)
  let (outer,ws) ← many readTriple n ws
  let (hats,ws) ← readTriple ws
  let (pairs,ws) ← many readPair inner ws
  let (fold,[]) ← many readPair extra ws | none
  return (outer,hats,pairs,fold,bs.extract size bs.size)

def compact : Codec CompactLeafProof where
  tag := 0x3143534552544341
  write := CompactLeafProof.wire
  read := fun {n} l bs => do
    let k := l.layout.ambientVars
    let (outer,hats,pairs,fold,opening) ← header n k k bs
    guard (opening.size ≤ mosaicOpeningByteCap + 24)
    return ⟨outer,hats,pairs,fold,opening⟩

def perWord : Codec LeafProof where
  tag := 0x3157534552544341
  write := LeafProof.wire
  read := fun {n} l bs => do
    let (outer,hats,pairs,_,tail) ← header n l.layout.ambientVars 0 bs
    let (xs,c) ← ports (portWords l.ports).length ⟨tail,0⟩
    return ⟨outer,hats,pairs,tail.extract c.byteOff tail.size,xs⟩

private def appendLeaf (codec : Codec P) (pre : ByteArray) (l : Packet P nu) :=
  let bs := codec.write l.raw
  pre ++ (wordsLE [bs.size.toUInt64]).toByteArray ++ bs

def encode (codec : Codec P) (t : ProofTree P nu) (proof : RootProof) : ByteArray :=
  let start := (wordsLE [codec.tag]).toByteArray
  let body := t.leaves.foldl (appendLeaf codec) start
  body ++ rootBytes proof

def readTree (codec : Codec P) : PublicTree nu → ByteCursor → Option (ProofTree P nu × ByteCursor)
  | .leaf l,c => do
    guard (nu ≤ 18 ∧ 0 < l.layout.ambientVars ∧ l.layout.ambientVars ≤ 18)
    let (bs,c) ← block c
    let raw ← codec.read l bs
    return (.leaf (l.replace raw),c)
  | .join a b,c => do
    let (x,c) ← readTree codec a c
    let (y,c) ← readTree codec b c
    return (.join x y,c)

def decode (codec : Codec P) (publicTree : PublicTree nu) (bytes : ByteArray) :
    Option (ProofTree P nu × RootProof) := do
  let (tag,c) ← readU64LE ⟨bytes,0⟩
  guard (tag = codec.tag)
  let (tree,c) ← readTree codec publicTree c
  let proof ← readRoot nu publicTree.leaves.length c
  return (tree,proof)

def verify (reg : Registry nu) (t : PublicTree nu) (bytes : ByteArray) :=
  (decode compact t bytes).bind fun data => Shared.decideRoot reg data.1 data.2

theorem readTree_public (codec : Codec P) (t : PublicTree nu) (c : ByteCursor)
    (tree : ProofTree P nu) (rest : ByteCursor) (ok : readTree codec t c = some (tree,rest)) :
    tree.publicData = t := by
  induction t generalizing c tree rest with
  | leaf l =>
    rw [readTree] at ok
    simp only [bind,Option.bind_eq_some_iff] at ok
    obtain ⟨_,_,⟨_,_⟩,_,_,_,ok⟩ := ok
    cases ok
    cases l
    rfl
  | join a b ia ib =>
    rw [readTree] at ok
    obtain ⟨⟨x,d⟩,hx,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨⟨y,e⟩,hy,ok⟩ := Option.bind_eq_some_iff.mp ok
    cases ok
    exact congr (congrArg ProofTree.join (ia _ _ _ hx)) (ib _ _ _ hy)

theorem verify_sound (reg : Registry nu) (t : PublicTree nu) (bytes : ByteArray)
    (z : Checked W nu) (ok : verify reg t bytes = some z)
    (dec : Scaled384.Decoder) (salt : Nat → Digest384 → Nat → Digest384) :
    ∃ tree proof, decode compact t bytes = some (tree,proof) ∧
      tree.publicData = t ∧ Shared.decideRoot reg tree proof = some z ∧
      z.front.inputs = t.span ∧ t.boundary = some z.front.acc.ramBoundary ∧
      z.front.pending = [] ∧ z.rest = [] ∧
      ((∀ l ∈ tree.leaves, CompactLeaf.Meaning l reg dec salt) ∨
        Shared.TreeEvent reg tree proof z) := by
  obtain ⟨⟨tree,proof⟩,parsed,checked⟩ := Option.bind_eq_some_iff.mp ok
  have same : tree.publicData = t := by
    unfold decode at parsed
    obtain ⟨⟨_,_⟩,_,h⟩ := Option.bind_eq_some_iff.mp parsed
    obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨u,c⟩,hu,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    exact readTree_public compact t _ _ _ hu
  obtain ⟨pending,empty,span,ram,_,_,_,result⟩ :=
    CompactTree.semantic_sound reg tree proof z checked dec salt
  refine ⟨tree,proof,parsed,same,checked,?_,?_,pending,empty,result⟩
  · rw [← same,ProofTree.publicData,ProofTree.map_span,span]
  · rw [← same,ProofTree.publicData,ProofTree.map_boundary,ram]

/-! ## Round trip for accepted packets -/
open Aurora.Exec.Circuit384.Wire (many_read flat_size)
open Aurora.Exec.Circuit384 (tripleWords)

private theorem read_pairs (ps : List (W × W)) (tail : List UInt64) :
    many readPair ps.length (ps.flatMap pairWords ++ tail) = some (ps,tail) :=
  many_read readPair pairWords ps (fun _ _ _ => rfl) tail

private theorem read_head (n k : Nat) (r : CompactLeafProof)
    (a : r.outer.length = n) (b : r.pairs.length = 3*n+k+2) (f : r.portFold.length = k) :
    header n k k r.wire = some (r.outer,r.hats,r.pairs,r.portFold,r.opening) ∧
    r.wire.size = 72*(n+1) + 48*(3*n+k+2+k) + r.opening.size := by
  let ws := r.outer.flatMap tripleWords ++ tripleWords r.hats ++
    r.pairs.flatMap pairWords ++ r.portFold.flatMap pairWords
  let size := 72*(n+1) + 48*(3*n+k+2+k)
  have ser : r.wire = (wordsLE ws).toByteArray ++ r.opening := by
    simp only [CompactLeafProof.wire,leafHeader,ws,wordsLE,List.flatMap_append,
      List.toByteArray_append]
  have len : (wordsLE ws).toByteArray.size = size := by
    simp only [ws,size,List.size_toByteArray,wordsLE_len,List.length_append,
      flat_size tripleWords 9 r.outer (fun _ _ => rfl),
      flat_size pairWords 6 r.pairs (fun _ _ => rfl),
      flat_size pairWords 6 r.portFold (fun _ _ => rfl),a,b,f,
      show (tripleWords r.hats).length = 9 from rfl]
    omega
  rw [ser]
  refine ⟨?_,by rw [ByteArray.size_append,len]⟩
  have lo : size ≤ ((wordsLE ws).toByteArray ++ r.opening).size := by
    rw [ByteArray.size_append,len]
    exact Nat.le_add_right _ _
  have h := many_read readTriple tripleWords r.outer (fun _ _ _ => rfl)
    (tripleWords r.hats ++ (r.pairs.flatMap pairWords ++ r.portFold.flatMap pairWords))
  rw [a] at h
  have hp := read_pairs r.pairs (r.portFold.flatMap pairWords)
  rw [b] at hp
  have hf := read_pairs r.portFold []
  rw [f,List.append_nil] at hf
  have ht (xs : List UInt64) : readTriple (tripleWords r.hats ++ xs) = some (r.hats,xs) := rfl
  unfold size at len lo
  simp only [header,lo,guard,↓reduceIte,bind,pure,Option.bind_some,
    ByteArray.extract_append_eq_left len.symm,
    ByteArray.extract_append_eq_right len.symm ByteArray.size_append,
    WitnessFree.bytesToWordsLEArray_wordsLE]
  simp only [ws,List.append_assoc,h,ht,hp,hf,Option.bind_some]

private theorem accepted_leaf (reg : Registry nu) (l : CompactLeaf nu) (claim : Claim W nu)
    (ok : l.receive reg = some claim) :
    (nu ≤ 18 ∧ 0 < l.layout.ambientVars ∧ l.layout.ambientVars ≤ 18) ∧
    compact.read (l.replace ()) (compact.write l.raw) = some l.raw ∧
    (compact.write l.raw).size < UInt64.size := by
  change l.verify reg = some claim at ok
  obtain ⟨g,_,h⟩ := Option.bind_eq_some_iff.mp ok
  split at h
  case isFalse => cases h
  obtain ⟨vw,un,acc⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at acc
  rw [verifySingleTrace] at acc
  split at acc
  case isFalse => cases acc
  rename_i valid
  obtain ⟨n,lo,hi,_,outer,inner⟩ := valid
  obtain ⟨out,_,ok⟩ := Option.bind_eq_some_iff.mp acc
  dsimp only at ok
  split at ok
  case isFalse => cases ok
  rename_i good
  obtain ⟨g,opened⟩ := Bool.and_eq_true_iff.mp good
  have rounds := (of_decide_eq_true (Bool.and_eq_true_iff.mp g).2).1
  let head := l.raw.replayHead l.s l.ports l.root vw.2
  have outerLen : head.1.tr.map Prod.fst = l.raw.outer := Circuit384.replay_messages _ _
  have a := (of_decide_eq_true outer).1
  rw [← List.length_map (f := Prod.fst),outerLen] at a
  have b : l.raw.pairs.length = 3*nu+l.layout.ambientVars+2 := by
    change (JaggedOpening.replay _ l.raw.pairs).length =
      nu+1+(l.layout.ambientVars+(nu+nu+1)) at inner
    rw [replay_length] at inner
    omega
  have f : l.raw.portFold.length = l.layout.ambientVars := by
    change (JaggedOpening.replay _ l.raw.portFold).length = _ at rounds
    rwa [replay_length] at rounds
  obtain ⟨parsed,len⟩ := read_head nu _ l.raw a b f
  have cap : vw.2.size ≤ mosaicOpeningByteCap := by
    obtain ⟨stages,read,_⟩ := verifyMosaicOpening384_stages _ _ _ _ opened
    unfold decodeMosaicOpening384 at read
    split at read
    · exact (by assumption : 0 < l.layout.ambientVars ∧ l.layout.ambientVars ≤ 18 ∧
        vw.2.size ≤ mosaicOpeningByteCap).2.2
    · cases read
  have size : l.raw.opening.size ≤ mosaicOpeningByteCap + 24 := by
    unfold unpackOpening at un
    obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp un
    obtain ⟨v,_,h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    simp only [ByteArray.size_extract,Nat.min_self] at cap
    omega
  refine ⟨⟨n,lo,hi⟩,?_,?_⟩
  · simp only [compact,Packet.replace,parsed,bind,Option.bind_some,guard,size,↓reduceIte,pure]
  · change l.raw.wire.size < UInt64.size
    have small : mosaicOpeningByteCap < 2^32 := by decide
    change _ < 2^64
    omega

private theorem read_root (n leaves : Nat) (r : RootProof) (pre : ByteArray)
    (count : r.merges.length < leaves) (fit : leaves ≤ UInt64.size)
    (shape : ∀ m ∈ r.merges, m.rounds.length = n+n)
    (rounds : r.rounds.length = 0 ∨ r.rounds.length = n+n) (hn : n ≤ 18) :
    readRoot n leaves ⟨pre ++ rootBytes r,pre.size⟩ = some r := by
  have mr : ∀ m ∈ r.merges, ∀ rest : List UInt64,
      readMerge n ((m.rounds.flatMap pairWords ++ limbs m.gamma) ++ rest) = some (m,rest) := by
    intro m mem rest
    have read := read_pairs m.rounds (limbs m.gamma ++ rest)
    rw [shape m mem] at read
    rw [readMerge,List.append_assoc,read]
    rfl
  have ms := many_read (readMerge n) _ r.merges mr
    (r.rounds.length.toUInt64 :: r.rounds.flatMap pairWords)
  have rs := read_pairs r.rounds []
  rw [List.append_nil] at rs
  have small : r.rounds.length < UInt64.size := by
    change _ < 2^64
    omega
  simp only [readRoot,ByteArray.extract_append_eq_right rfl ByteArray.size_append,
    rootBytes,WitnessFree.bytesToWordsLEArray_wordsLE,bind,Option.bind_some,
    readIndex,UInt64.toNat_ofNat_of_lt' (Nat.lt_of_lt_of_le count fit),
    UInt64.toNat_ofNat_of_lt' small,ms,rs,guard,count,rounds,↓reduceIte,pure]

private theorem extends_prefix (xs : List (CompactLeaf nu)) (pre : ByteArray) :
    ∃ tail, xs.foldl (appendLeaf compact) pre = pre ++ tail := by
  induction xs generalizing pre with
  | nil => exact ⟨.empty,ByteArray.append_empty.symm⟩
  | cons l ls ih =>
    obtain ⟨tail,h⟩ := ih (appendLeaf compact pre l)
    exact ⟨_,by rw [List.foldl_cons,h,appendLeaf,ByteArray.append_assoc,ByteArray.append_assoc]⟩

private theorem block_read (pre bs tail : ByteArray) (fit : bs.size < UInt64.size) :
    let front := pre ++ (wordsLE [bs.size.toUInt64]).toByteArray
    let raw := front ++ bs ++ tail
    block ⟨raw,pre.size⟩ = some (bs,⟨raw,(front ++ bs).size⟩) := by
  intro front raw
  have h := readU64LE_writeU64LE ⟨pre⟩ bs.size.toUInt64 (bs ++ tail)
  dsimp only at h
  rw [writeU64LE_bytes,← ByteArray.append_assoc] at h
  have len : pre.size + 8 = front.size := by
    unfold front
    rw [ByteArray.size_append,List.size_toByteArray,wordsLE_len]
    rfl
  change readU64LE ⟨raw,pre.size⟩ = some (_,⟨raw,pre.size+8⟩) at h
  have slice : raw.extract front.size (front.size + bs.size) = bs := by
    unfold raw
    rw [ByteArray.append_assoc]
    have cut := ByteArray.extract_append_size_add' (a := front) (b := bs ++ tail)
      (i := 0) (j := bs.size) rfl
    rw [Nat.add_zero] at cut
    rw [cut,ByteArray.extract_append_eq_left rfl]
  have bound : front.size + bs.size ≤ raw.size := by
    simp only [raw,ByteArray.size_append]
    omega
  simp only [block,h,bind,Option.bind_some,UInt64.toNat_ofNat_of_lt' fit,len,
    guard,bound,↓reduceIte,pure,slice,ByteArray.size_append]

private def LeavesFit (t : CompactTree nu) :=
  ∀ l ∈ t.leaves, (nu ≤ 18 ∧ 0 < l.layout.ambientVars ∧ l.layout.ambientVars ≤ 18) ∧
    compact.read (l.replace ()) (compact.write l.raw) = some l.raw ∧
    (compact.write l.raw).size < UInt64.size

private theorem read_blocks (t : CompactTree nu) (pre tail : ByteArray) (fit : LeavesFit t) :
    let body := t.leaves.foldl (appendLeaf compact) pre
    readTree compact t.publicData ⟨body ++ tail,pre.size⟩ =
      some (t,⟨body ++ tail,body.size⟩) := by
  intro body
  induction t generalizing pre tail with
  | leaf l =>
    obtain ⟨dims,read,small⟩ := fit l (.head _)
    have cut := block_read pre _ tail small
    change block ⟨body ++ tail,pre.size⟩ = some (_,⟨body ++ tail,body.size⟩) at cut
    change readTree compact (.leaf (l.replace ())) _ = _
    rw [readTree]
    have ok : nu ≤ 18 ∧ 0 < (l.replace ()).layout.ambientVars ∧
        (l.replace ()).layout.ambientVars ≤ 18 := dims
    simp only [guard,ok,pure,bind,Option.bind_some,cut,read]
    rfl
  | join a b ia ib =>
    let mid := a.leaves.foldl (appendLeaf compact) pre
    have ha : LeavesFit a := fun l hl => fit l (List.mem_append_left _ hl)
    have hb : LeavesFit b := fun l hl => fit l (List.mem_append_right _ hl)
    have eq : body = b.leaves.foldl (appendLeaf compact) mid := List.foldl_append
    have h := ib mid tail hb
    obtain ⟨suffix,hs⟩ := extends_prefix b.leaves mid
    let rest := suffix ++ tail
    have hr : body ++ tail = mid ++ rest := by rw [eq,hs,ByteArray.append_assoc]
    have g := ia pre rest ha
    change readTree compact a.publicData ⟨mid ++ rest,pre.size⟩ = some (a,⟨mid ++ rest,mid.size⟩) at g
    rw [← hr] at g
    change readTree compact (.join a.publicData b.publicData) _ = _
    rw [readTree]
    simp only [bind,Option.bind_some,g]
    rw [eq,h]
    rfl

private theorem jobs_shape (p : NodePath) (seed : Digest384)
    (js : List (Job W nu)) (ms : Receipt W) (z : Replay W nu)
    (ok : checkJobsFS384 p seed js ms = some z)
    (tail : ∀ m ∈ z.rest, m.rounds.length = nu+nu) :
    ms.length = z.events.length + z.rest.length ∧ (js ≠ [] → z.pending ≠ []) ∧
    ∀ m ∈ ms, m.rounds.length = nu+nu := by
  unfold checkJobsFS384 at ok
  induction js generalizing seed ms z with
  | nil =>
    rw [checkJobsWithCoins] at ok
    cases ok
    exact ⟨(Nat.zero_add _).symm,fun h => False.elim (h rfl),tail⟩
  | cons j js ih =>
    obtain ⟨a,_ | b⟩ := j
    · rw [checkJobsWithCoins] at ok
      obtain ⟨_,run,rfl⟩ := Option.map_eq_some_iff.mp ok
      obtain ⟨len,_,shape⟩ := ih _ _ _ run tail
      exact ⟨len,fun _ => List.cons_ne_nil _ _,shape⟩
    cases ms with
    | nil => contradiction
    | cons m ms =>
      rw [checkJobsWithCoins] at ok
      split at ok
      · rename_i h
        obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
        obtain ⟨s,run,rfl⟩ := Option.map_eq_some_iff.mp ok
        obtain ⟨len,_,shape⟩ := ih _ _ _ run tail
        refine ⟨?_,fun _ => List.cons_ne_nil _ _,List.forall_mem_cons.mpr ⟨h.2,shape⟩⟩
        simp only [List.length_cons,len,Nat.add_right_comm s.events.length 1]
      · contradiction

private theorem replay_shape (reg : Registry nu) (p : NodePath) (t : CompactTree nu)
    (ms : Receipt W) (z : Checked W nu)
    (run : Shared.replayTreeFS384 reg p t ms = some z)
    (tail : ∀ m ∈ z.rest, m.rounds.length = nu+nu) :
    LeavesFit t ∧ nu ≤ 18 ∧ z.front.pending ≠ [] ∧
    ms.length = z.events.length + z.rest.length ∧ (∀ m ∈ ms, m.rounds.length = nu+nu) := by
  unfold Shared.replayTreeFS384 at run
  induction t generalizing p ms z with
  | leaf l =>
    rw [Shared.replayTreeWithCoins,Shared.checkLeafWithCoins] at run
    split at run
    · obtain ⟨c,h,rfl⟩ := Option.map_eq_some_iff.mp run
      have leaf := accepted_leaf reg l c h
      exact ⟨fun a ha => by obtain rfl := List.mem_singleton.mp ha; exact leaf,
        leaf.1.1,List.cons_ne_nil _ _,(Nat.zero_add _).symm,tail⟩
    · contradiction
  | join a b ia ib =>
    rw [Shared.replayTreeWithCoins] at run
    obtain ⟨x,hx,run⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨y,hy,run⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨here,hj,rfl⟩ := Option.map_eq_some_iff.mp run
    rw [checkJoinWithCoins] at hj
    split at hj
    · contradiction
    obtain ⟨_,_,hj⟩ := Option.bind_eq_some_iff.mp hj
    obtain ⟨localRun,jobs,rfl⟩ := Option.map_eq_some_iff.mp hj
    obtain ⟨nj,nonempty,sj⟩ := jobs_shape p _ _ _ localRun jobs tail
    obtain ⟨right,_,_,ny,sy⟩ := ib _ _ _ hy sj
    obtain ⟨left,hn,ne,nx,sx⟩ := ia _ _ _ hx sy
    refine ⟨List.forall_mem_append.mpr ⟨left,right⟩,hn,nonempty ?_,?_,sx⟩
    · cases h : x.front.pending with
      | nil => exact False.elim (ne h)
      | cons => rw [align]; exact List.cons_ne_nil _ _
    · simp only [List.length_append]
      omega

private theorem read_all (reg : Registry nu) (t : CompactTree nu) (proof : RootProof)
    (z : Checked W nu) (ok : Shared.decideRoot reg t proof = some z)
    (fits : t.leaves.length ≤ UInt64.size) :
    LeavesFit t ∧ ∀ pre, readRoot nu t.leaves.length
      ⟨pre ++ rootBytes proof,pre.size⟩ = some proof := by
  rw [Shared.decideRoot_fs] at ok
  obtain ⟨r,run,h⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨xs,_,h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  case isFalse => cases h
  rename_i checked
  obtain ⟨empty,good⟩ := Bool.and_eq_true_iff.mp checked
  have rest := List.isEmpty_iff.mp empty
  obtain ⟨fit,hn,ne,len,shape⟩ := replay_shape reg [] t proof.merges r run (by simp [rest])
  have count := (Shared.replayTreeFS384_sound _ _ _ _ _ run).1.count
  have pos := List.length_pos_iff.mpr ne
  rw [rest,List.length_nil] at len
  refine ⟨fit,fun pre => read_root nu _ _ pre (by omega) fits shape ?_ hn⟩
  rw [MultiVk.verify] at good
  split at good
  · exact .inl (List.length_eq_zero_iff.mpr (List.isEmpty_iff.mp good))
  · have eq := (of_decide_eq_true good).1
    rw [replay_len_fs] at eq
    exact .inr eq

/-- A successful typed verification determines every record length. The
one global size condition ensures the merge count fits a single word. -/
theorem decode_encode (reg : Registry nu) (t : CompactTree nu) (proof : RootProof)
    (z : Checked W nu) (ok : Shared.decideRoot reg t proof = some z)
    (fits : t.leaves.length ≤ UInt64.size) :
    decode compact t.publicData (encode compact t proof) = some (t,proof) := by
  obtain ⟨fit,root⟩ := read_all reg t proof z ok fits
  let tag := (wordsLE [compact.tag]).toByteArray
  let body := t.leaves.foldl (appendLeaf compact) tag
  let raw := body ++ rootBytes proof
  obtain ⟨tail,h⟩ := extends_prefix t.leaves tag
  change body = tag ++ tail at h
  have first : readU64LE ⟨raw,0⟩ = some (compact.tag,⟨raw,tag.size⟩) := by
    have r := readU64LE_writeU64LE ⟨.empty⟩ compact.tag (tail ++ rootBytes proof)
    dsimp only at r
    rw [writeU64LE_bytes, ByteArray.empty_append] at r
    unfold raw
    rw [h,ByteArray.append_assoc]
    exact r
  have tree : readTree compact t.publicData ⟨raw,tag.size⟩ = some (t,⟨raw,body.size⟩) :=
    read_blocks t tag _ fit
  have count : t.publicData.leaves.length = t.leaves.length := by
    rw [ProofTree.publicData, ProofTree.map_leaves, List.length_map]
  change decode compact t.publicData raw = _
  simp only [decode,first,bind,Option.bind_some,guard,pure,tree,count,↓reduceIte]
  have final : readRoot nu t.leaves.length ⟨raw,body.size⟩ = some proof := root body
  rw [final]
  rfl

theorem verify_complete (reg : Registry nu) (t : SourceTree nu) (ram : List RamSlotVal)
    (valid : ∀ l ∈ t.leaves, SourceTree.Admitted reg l) (boundary : t.boundary = some ram)
    (nz : (Shared.proposeTreeFS384 reg [] t.prove).1.nonzero = true)
    (fits : t.leaves.length ≤ UInt64.size) :
    let proof := Shared.proveTree reg t.prove
    ∃ z, verify reg t.publicData (encode compact t.prove proof) = some z ∧
      z.front.inputs = t.span ∧ z.front.acc.ramBoundary = ram ∧ z.front.pending = [] := by
  intro proof
  obtain ⟨z,h,span,bd,done⟩ := SourceTree.complete reg t ram valid boundary nz
  have size : t.prove.leaves.length ≤ UInt64.size := by
    rw [SourceTree.prove,ProofTree.map_leaves,List.length_map]
    exact fits
  refine ⟨z,?_,span,bd,done⟩
  have read := decode_encode reg t.prove proof z h size
  have pub : t.prove.publicData = t.publicData := t.public_map _
  rw [pub] at read
  rw [verify,read]
  exact h

end TreeWire
end Aurora.Proof.ArbitraryVkTreePcd
end
