module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.OS.Blender.Decomposition
public import Aurora.OS.Blender.GroveAuthority
public import Aurora.Protocol.Custody.JortsSigner
public import Std.Data.String.ToNat

/-!
# Digest, signature check and line protocol for Grove replicas

`digest` instantiates the digest parameter of the model with Keccak-384 of the
block key, and `verifySignature` instantiates its signature check with the Jorts
wire verifier. An author is a 64-byte Standard128 public key, read as a number.

`run` answers one request for a replica that receives the given signed blocks in
the given order: which blocks it admits, which edges are live in its graph, and
where the decomposition places each vertex. The `aurora-grove` executable is
`run` on standard input, so a host program takes these decisions from here
instead of computing them again.

One line is one block. Fields are separated by spaces. `<sig>` is the signature
in hexadecimal, keys are 128 hexadecimal digits, everything else is decimal. A
line names another block by the index of an earlier line, and the reader replaces
the index by the digest of the block it built there, so a client never supplies
a digest. The depth of a grant is likewise read off its parent.

    <sig> G <author> <nonce>
    <sig> D <author> <parent> <grantee> <scope> <a> <b> <mask> <pred>...
    <sig> E <author> <grant> <remove> <uid> <parent> <position> <child> <pred>...
    <sig> R <author> <grant> <pred>...
    V <index>...

Scopes are `0 0 0` (any edge identifier), `1 <namespace> 0` and
`2 <namespace> <name>`. The first line is the genesis block and fixes the scene.
An optional last line `V` restricts the graph to the edits on the lines it
names. Every block still counts for admission, revocations included.

The reply has one line `A <index> <0|1>` per block, one line
`L <uid> <parent> <position> <child>` per live edge and one line
`P <vertex> <placement>` per vertex of the live graph.

`sign` completes a request in which the author's new blocks still carry `-` for
a signature.
-/

@[expose] public section

namespace Aurora.OS.BlenderGrove.GroveWire

open Aurora.Prelude (Hash256 Digest384)
open Aurora.Exec.KeccakDuplexMerkle (keccak256Bytes keccak384Bytes)
open Aurora.Protocol.CustodyAndSettlement

/-! ## The digest -/

/-- The block key as decimal fields separated by commas. -/
def keyText (b : GroveBlock) : String :=
  ",".intercalate (b.key.map Nat.repr)

private theorem joined_injective {xs ys : List Nat} (hx : xs ≠ []) (hy : ys ≠ [])
    (h : ",".intercalate (xs.map Nat.repr) = ",".intercalate (ys.map Nat.repr)) : xs = ys := by
  have fields : ∀ zs : List Nat, ∀ l ∈ (zs.map Nat.repr).map String.toList, ',' ∉ l := by
    intro zs l hl hc
    simp only [List.map_map, List.mem_map, Function.comp_apply, Nat.toList_repr] at hl
    obtain ⟨n, _, rfl⟩ := hl
    exact absurd (Nat.isDigit_of_mem_toDigits (by decide) (by decide) hc) (by decide)
  have split : ∀ zs : List Nat, zs ≠ [] →
      (",".intercalate (zs.map Nat.repr)).toList.splitOn ',' =
        (zs.map Nat.repr).map String.toList := by
    intro zs hz
    rw [String.toList_intercalate]
    exact List.splitOn_intercalate ',' (fields zs) (by simpa using hz)
  have e := split xs hx
  rw [h, split ys hy, List.map_map, List.map_map] at e
  exact ((List.map_inj_right fun a b hab => Nat.repr_injective (String.toList_inj.mp hab)).mp e).symm

/-- The hashed text determines the block. -/
theorem keyText_injective {x y : GroveBlock} (h : keyText x = keyText y) : x = y := by
  have ne : ∀ b : GroveBlock, b.key ≠ [] := by
    intro b
    unfold GroveBlock.key
    split <;> exact List.cons_ne_nil _ _
  exact GroveBlock.key_injective (joined_injective (ne x) (ne y) h)

/-- Two different inputs with one hash. -/
def ByteCollision {α : Type} (hash : ByteArray → α) (x y : ByteArray) : Prop :=
  x ≠ y ∧ hash x = hash y

/-- Published Keccak-384 answers for the empty message and `abc`, and one
message longer than the 104-byte rate. -/
theorem keccak384_known_answers :
    keccak384Bytes .empty = ⟨0xcf9aa2636a14232c, 0xaa4ec2f8883be799, 0xcc0c7871a70ac67d,
      0x9b47e28ffafb6a00, 0x4174336213b2d22d, 0xff57199115b512ac⟩ ∧
    keccak384Bytes ([97, 98, 99] : List UInt8).toByteArray = ⟨0x7b3333f06511dff7,
      0x2f6aad88d2e798e0, 0x369cb4607a9d4074, 0x991f1b16de182264, 0xa331afafe481c6f8,
      0x8ec2e363b79fb24d⟩ ∧
    keccak384Bytes (List.replicate 200 (97 : UInt8)).toByteArray = ⟨0x26cf6d7396dab9d3,
      0xb2132fa594759421, 0x78ab22487c54d8dd, 0x4b5bf670e127c068, 0xf7342c90ed3e13ee,
      0x0478945cbe7c2233⟩ := by
  simp only [← Aurora.Prelude.digest384Eq_eq_true_iff]
  decide +kernel

/-- Six 64-bit words read as one number. -/
def digestNat (d : Digest384) : Nat :=
  ((((d.w5.toNat * 2 ^ 64 + d.w4.toNat) * 2 ^ 64 + d.w3.toNat) * 2 ^ 64 + d.w2.toNat) * 2 ^ 64 +
    d.w1.toNat) * 2 ^ 64 + d.w0.toNat

theorem digestNat_injective {x y : Digest384} (h : digestNat x = digestNat y) : x = y := by
  unfold digestNat at h
  have b := fun w : UInt64 => w.toNat_lt
  have h0 := b x.w0; have h1 := b x.w1; have h2 := b x.w2
  have h3 := b x.w3; have h4 := b x.w4; have h5 := b x.w5
  have k0 := b y.w0; have k1 := b y.w1; have k2 := b y.w2
  have k3 := b y.w3; have k4 := b y.w4; have k5 := b y.w5
  cases x
  cases y
  simp only at *
  congr 1 <;> apply UInt64.toNat_inj.mp <;> omega

/-- Keccak-384 of the block key, read as one number. -/
def digest (b : GroveBlock) : Nat :=
  digestNat (keccak384Bytes (keyText b).toUTF8)

/-- A digest collision between blocks is a Keccak-384 collision between their
key texts. This is what the collision alternatives of `GroveAuthority` amount to
for the deployed digest. -/
theorem keccak_collision_of_digest {x y : GroveBlock} (ne : x ≠ y) (h : digest x = digest y) :
    ByteCollision keccak384Bytes (keyText x).toUTF8 (keyText y).toUTF8 :=
  ⟨fun e => ne (keyText_injective (String.toByteArray_inj.mp e)), digestNat_injective h⟩

/-! ## The signature check -/

/-- The signed message is a tagged Keccak-256 of the block digest. -/
def messageText (b : GroveBlock) : String :=
  "aurora-grove block " ++ Nat.repr (digest b)

def signedMessage (b : GroveBlock) : Hash256 :=
  keccak256Bytes (messageText b).toUTF8

/-- A signature carries over from one block to another only through a
collision of one of the two hashes. -/
theorem signedMessage_binds {x y : GroveBlock} (h : signedMessage x = signedMessage y) :
    x = y ∨ ByteCollision keccak384Bytes (keyText x).toUTF8 (keyText y).toUTF8 ∨
      ByteCollision keccak256Bytes (messageText x).toUTF8 (messageText y).toUTF8 := by
  by_cases e : x = y
  · exact .inl e
  by_cases d : digest x = digest y
  · exact .inr (.inl (keccak_collision_of_digest e d))
  · refine .inr (.inr ⟨fun t => d (Nat.repr_injective ?_), h⟩)
    have t := congrArg String.toList (String.toByteArray_inj.mp t)
    simp only [messageText, String.toList_append, List.append_cancel_left_eq] at t
    exact String.toList_inj.mp t

/-- `n` big-endian bytes. -/
def natBytes (n k : Nat) : ByteArray :=
  ((List.range n).map fun i => UInt8.ofNat (k >>> (8 * (n - 1 - i)))).toByteArray

def bytesNat (b : ByteArray) : Nat :=
  b.foldl (fun acc x => acc * 256 + x.toNat) 0

/-- A public key as a number: 32 bytes of seed, then 32 bytes of root. -/
def keyNat (seed root : ByteArray) : Nat := bytesNat (seed ++ root)

/-- The signature verifies over the block's digest under the block's author. -/
def verifySignature (b : GroveBlock) (sig : ByteArray) : Bool :=
  decide (b.author < 2 ^ 512) &&
    verifyJortsKeccakWire std128Jorts (natBytes 32 (b.author >>> 256)) (natBytes 32 b.author)
      (signedMessage b) sig

/-- Every block a replica admits arrived with a signature that verifies
under its author's key. -/
theorem admitted_block_signed {scene : GroveScene} {ds : List (GroveBlock × ByteArray)}
    {b : GroveBlock} (h : b ∈ admittedBlocks digest scene (receiveAll verifySignature digest [] ds)) :
    ∃ sig, (b, sig) ∈ ds ∧ verifySignature b sig = true := by
  rcases receiveAll_signed (mem_admittedBlocks.mp h).1 with hn | hs
  · cases hn
  · exact hs

/-! ## Requests -/

/-- Each block is hashed once, when it is built. Later questions about
its digest are answered from the table. -/
def lookupDigest (table : List (GroveBlock × Nat)) (b : GroveBlock) : Nat :=
  match table.find? fun p => p.1 == b with
  | some p => p.2
  | none => digest b

/-- The table is a cache: it does not change the digest function. -/
theorem lookupDigest_eq {table : List (GroveBlock × Nat)}
    (h : ∀ p ∈ table, p.2 = digest p.1) : lookupDigest table = digest := by
  funext b
  unfold lookupDigest
  cases hf : table.find? (fun p => p.1 == b) with
  | none => rfl
  | some p =>
    have found := List.find?_some hf
    have hb : p.1 = b := beq_iff_eq.mp found
    rw [← hb]
    exact h p (List.mem_of_find?_eq_some hf)

def hexDigit (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - 48)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 87)
  else none

def hexBytes (s : String) : Option ByteArray :=
  let rec go : List Char → ByteArray → Option ByteArray
    | [], acc => some acc
    | [_], _ => none
    | h :: l :: rest, acc => do
      let hi ← hexDigit h
      let lo ← hexDigit l
      go rest (acc.push (.ofNat (16 * hi + lo)))
  go s.toList .empty

def hexText (b : ByteArray) : String :=
  let digit := fun n : Nat => Char.ofNat (if n < 10 then 48 + n else 87 + n)
  b.foldl (fun s x => (s.push (digit (x.toNat / 16))).push (digit (x.toNat % 16))) ""

def parseKey (s : String) : Option Nat := do
  let b ← hexBytes s
  if b.size = 64 then some (bytesNat b) else none

/-- One parsed line: the block, the signature shown with it, and its digest. -/
structure Entry where
  block  : GroveBlock
  sig    : ByteArray
  digest : Nat

/-- The digests of the blocks built at the given earlier lines. -/
def refDigests (built : Array Entry) (indices : List Nat) : Option (List Nat) :=
  indices.mapM fun k => built[k]?.map (·.digest)

def parseScope : Nat → Nat → Nat → Option AuthmeshScope
  | 0, 0, 0 => some .any
  | 1, b, 0 => if b < 2 ^ 64 then some (.bushel (.ofNat b)) else none
  | 2, b, n => if b < 2 ^ 64 ∧ n < 2 ^ 400 then some (.named ⟨.ofNat b, .ofNat 400 n⟩) else none
  | _, _, _ => none

def parseBlock (built : Array Entry) : List String → Option GroveBlock
  | ["G", author, nonce] => do
    return ⟨← parseKey author, .genesis (← nonce.toNat?), []⟩
  | "D" :: author :: parent :: grantee :: fields => do
    let above ← built[← parent.toNat?]?
    match ← fields.mapM String.toNat? with
    | tag :: a :: b :: mask :: preds =>
      if mask < 2 ^ 64 then
        return ⟨← parseKey author, .grant ⟨above.digest, above.block.depth + 1, ← parseKey grantee,
          ⟨← parseScope tag a b, .ofNat 64 mask⟩⟩, ← refDigests built preds⟩
      else none
    | _ => none
  | "E" :: author :: fields => do
    match ← fields.mapM String.toNat? with
    | grant :: remove :: uid :: parent :: position :: child :: preds =>
      return ⟨← parseKey author, .edit ⟨⟨uid, parent, position, child⟩, remove != 0,
        (← built[grant]?).digest⟩, ← refDigests built preds⟩
    | _ => none
  | "R" :: author :: fields => do
    match ← fields.mapM String.toNat? with
    | grant :: preds =>
      return ⟨← parseKey author, .revoke (← built[grant]?).digest, ← refDigests built preds⟩
    | _ => none
  | _ => none

/-- The blocks of a request, and the lines its graph is restricted to. -/
structure Request where
  built : Array Entry := #[]
  view  : Option (List Nat) := none

/-- `-` stands for a missing signature. -/
def parseSignature (s : String) : Option ByteArray :=
  if s = "-" then some .empty else hexBytes s

/-- Extend a request by one line. -/
def parseLine (req : Request) (line : String) : Option Request :=
  match (line.splitOn " ").filter (· ≠ ""), req.view with
  | "V" :: indices, none => do
    return { req with view := some (← indices.mapM String.toNat?) }
  | sig :: fields, none => do
    let sig ← parseSignature sig
    let b ← parseBlock req.built fields
    return { req with built := req.built.push ⟨b, sig, digest b⟩ }
  | _, _ => none

def parse (input : String) : Option Request :=
  ((input.splitOn "\n").filter (· ≠ "")).foldlM parseLine {}

namespace Request

def table (req : Request) : List (GroveBlock × Nat) :=
  req.built.toList.map fun e => (e.block, e.digest)

def deliveries (req : Request) : List (GroveBlock × ByteArray) :=
  req.built.toList.map fun e => (e.block, e.sig)

/-- The first line fixes the scene. -/
def scene? (req : Request) : Option GroveScene :=
  (req.built[0]?).bind fun e =>
    match e.block with
    | ⟨owner, .genesis nonce, []⟩ => some ⟨owner, nonce⟩
    | _ => none

/-- The blocks whose edits the graph shows. -/
def shown (req : Request) : List GroveBlock :=
  match req.view with
  | none => req.built.toList.map (·.block)
  | some lines => lines.filterMap fun k => req.built[k]?.map (·.block)

end Request

private theorem parseLine_table {req req' : Request} {line : String}
    (inv : ∀ p ∈ req.table, p.2 = digest p.1) (h : parseLine req line = some req') :
    ∀ p ∈ req'.table, p.2 = digest p.1 := by
  unfold parseLine at h
  split at h
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨_, _, rfl⟩ := h
    exact inv
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨_, _, b, _, rfl⟩ := h
    intro p hp
    simp only [Request.table, Array.toList_push, List.map_append, List.mem_append, List.map_cons,
      List.map_nil, List.mem_singleton] at hp
    rcases hp with hp | rfl
    · exact inv p hp
    · rfl
  · cases h

/-- Every entry of a parsed request carries the digest of its block. -/
theorem parse_table {input : String} {req : Request} (h : parse input = some req) :
    ∀ p ∈ req.table, p.2 = digest p.1 := by
  have run : ∀ (lines : List String) (acc : Request), (∀ p ∈ acc.table, p.2 = digest p.1) →
      ∀ req, lines.foldlM parseLine acc = some req → ∀ p ∈ req.table, p.2 = digest p.1 := by
    intro lines
    induction lines with
    | nil => intro acc inv req h; cases h; exact inv
    | cons line lines ih =>
      intro acc inv req h
      rw [List.foldlM_cons] at h
      obtain ⟨acc', hs, h⟩ := Option.bind_eq_some_iff.mp h
      exact ih acc' (parseLine_table inv hs) req h
  exact run _ {} (fun _ hp => by cases hp) req h

/-! ## Replies -/

def placementText : GroveIndex.Placement → String
  | .orphan => "orphan"
  | .ordinary => "ordinary"
  | .shared => "shared"
  | .unicycle uid => s!"unicycle {uid}"

/-- The decisions a host needs, for the replica that received `ds`. The graph
shows the admitted edits among `shown`. -/
def replyLines (H : GroveBlock → Nat) (scene : GroveScene) (ds : List (GroveBlock × ByteArray))
    (shown : List GroveBlock) : List String :=
  let admitted := admittedBlocks H scene (receiveAll verifySignature H [] ds)
  let graph := GroveGraphCrdt.ofEdits ((shown.filter (admitted.contains ·)).filterMap GroveBlock.edit?)
  let live := graph.liveEdges
  let index := GroveIndex.build live
  let vertices := (live.flatMap fun e => [e.parent, e.child]).eraseDups
  ds.zipIdx.map (fun p => s!"A {p.2} {if admitted.contains p.1.1 then 1 else 0}") ++
    live.map (fun e => s!"L {e.uid} {e.parent} {e.position} {e.child}") ++
    vertices.map (fun v => s!"P {v} {placementText (index.placement v)}")

/-- With no `V` line the graph shown is the replica's effective graph. -/
theorem unrestricted_graph {H : GroveBlock → Nat} {scene : GroveScene}
    (ds : List (GroveBlock × ByteArray)) :
    let S := receiveAll verifySignature H [] ds
    GroveGraphCrdt.ofEdits (((ds.map (·.1)).filter
      ((admittedBlocks H scene S).contains ·)).filterMap GroveBlock.edit?) =
      effectiveGraph H scene S := by
  intro S
  apply GroveGraphCrdt.ofEdits_congr
  intro op
  simp only [List.mem_filterMap, List.mem_filter, List.contains_iff_mem]
  constructor
  · rintro ⟨b, ⟨_, h⟩, he⟩
    exact ⟨b, h, he⟩
  · rintro ⟨b, h, he⟩
    refine ⟨b, ⟨?_, h⟩, he⟩
    rcases receiveAll_signed (mem_admittedBlocks.mp h).1 with hn | ⟨s, hs, _⟩
    · cases hn
    · exact List.mem_map.mpr ⟨_, hs, rfl⟩

def refusal : String := "X malformed request\n"

def reply (req : Request) : String :=
  match req.scene? with
  | some scene => "\n".intercalate
      (replyLines (lookupDigest req.table) scene req.deliveries req.shown) ++ "\n"
  | none => refusal

/-- What the executable prints for a parsed request is computed with the
Keccak digest itself. -/
theorem reply_eq {input : String} {req : Request} {scene : GroveScene}
    (h : parse input = some req) (hs : req.scene? = some scene) :
    reply req = "\n".intercalate (replyLines digest scene req.deliveries req.shown) ++ "\n" := by
  rw [reply, hs, lookupDigest_eq (parse_table h)]

def run (input : String) : String :=
  match parse input with
  | some req => reply req
  | none => refusal

/-! ## Keys and signing -/

/-- From a 32-byte secret in hexadecimal: the public key, then all leaf
commitments, which `sign` needs and which are not secret. -/
def keygen (input : String) : String :=
  match hexBytes (input.trimAscii.toString) with
  | some secret =>
    if secret.size = 32 then
      let leaves := jortsLeaves std128Jorts secret
      let seed := jortsPublicSeed std128Jorts secret
      let root := jortsTreeRoot (jortsTree std128Jorts seed leaves)
      hexText (seed ++ root) ++ "\n" ++ hexText (leaves.foldl (· ++ ·) .empty) ++ "\n"
    else refusal
  | none => refusal

/-- Sign the unsigned blocks of a request. The first line is
`<secret> <leaves> <next>`: the secret, the commitments from `keygen` and the
first unused leaf. The reply is one line `<index> <sig>` for each line that
carried `-`, in order, each using the next leaf. Refuses blocks of any other
author, and refuses when the leaves run out. -/
def sign (input : String) : String :=
  (do
    let first :: rest := input.splitOn "\n" | none
    let [secret, leaves, next] := first.splitOn " " | none
    let secret ← hexBytes secret
    let leaves ← hexBytes leaves
    let next ← next.toNat?
    let req ← parse ("\n".intercalate rest)
    let p := std128Jorts
    let seed := jortsPublicSeed p secret
    let tree := jortsTree p seed ((Array.range (leaves.size / p.nBytes)).map fun i =>
      leaves.extract (i * p.nBytes) ((i + 1) * p.nBytes))
    let author := keyNat seed (jortsTreeRoot tree)
    let todo := req.built.toList.zipIdx.filter fun (e : Entry × Nat) => e.1.sig.isEmpty
    guard (todo.all fun e => e.1.block.author == author)
    guard (next + todo.length ≤ 2 ^ p.height)
    let lines ← todo.zipIdx.mapM fun ((e, i) : (Entry × Nat) × Nat) => do
      let sig ← jortsSign p secret tree (next + i) (signedMessage e.1.block)
      return s!"{e.2} {hexText sig}"
    return "\n".intercalate lines ++ "\n").getD refusal

end Aurora.OS.BlenderGrove.GroveWire

end
