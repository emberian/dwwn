module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Protocol.Custody.JortsAndPir
public import Aurora.Protocol.Custody.MlKem
public import Aurora.OS.Soonvar.LVarAndWheel
public import Aurora.Proof.LatticeBackends.ModuleSis

/-!
# Authenticated directory and onboarding transitions

The one-server kernel works in split cyclotomic coordinates. Its exact arithmetic
theorem is conditional on key-switch phases and the packed input phase. It does
not prove noise bounds or computational privacy. The alternative XOR protocol
requires two non-colluding mirrors. Both terminate in the same gap verifier.
-/

public section

namespace Aurora.Protocol.Naming

open Aurora.Core.Syntax Aurora.Prelude Aurora.Proof.MBP Aurora.Proof.LatticeBackends
open Aurora.Protocol.CustodyAndSettlement Aurora.Exec.KeccakDuplexMerkle Aurora.OS.Soonvar

set_option autoImplicit false

inductive MirrorTrust where
  | oneServerModuleLwe
  | twoServerNonColludingXor
  deriving DecidableEq

/-- Coordinates of a generator orbit in the split subring, with conjugate
slots identified. A generator step is addition with carry in base d. -/
abbrev Slot (d : Nat) := Fin d × Fin d
abbrev Packed (κ d : Nat) := Slot d → Fin (κ + 1) → Fp61

variable {κ d : Nat}

@[expose] def galois (i h : Slot d) : Slot d :=
  (if i.2.val + h.2.val < d then i.1 + h.1 else
    ⟨(i.1.val + h.1.val + 1) % d, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le i.1.val) i.1.isLt)⟩,
   i.2 + h.2)

local notation "F" => Fp61.ringModel

/-- The last coordinate is the affine component, whose secret weight is one. -/
@[expose] def phase (s c : Packed κ d) (i : Slot d) :=
  finSum F fun j => Fp61.ringModel.mul (c i j) (s i j)

/-- Evaluation key columns are encryptions of the rotated secret components.
Only baby and giant strides are requested by the server. -/
structure BsgsSubringEngine (κ d : Nat) where
  rank : ModuleRankSafe κ
  logSide : Nat
  side : d = 2 ^ logSide
  splits : 4 * d * d ∣ fp61Mod - 1
  switchKey : Slot d → Fin (κ + 1) → Packed κ d

namespace BsgsSubringEngine

@[expose] def zeroIndex (e : BsgsSubringEngine κ d) : Fin d :=
  ⟨0, by rw [e.side]; exact Nat.pow_pos (by decide)⟩

@[expose] def ValidKeys (e : BsgsSubringEngine κ d) (s : Packed κ d) : Prop :=
  (∀ i, s i (Fin.last κ) = Fp61.ringModel.one) ∧
  ∀ h j i, phase s (e.switchKey h j) i = s (galois i h) j

@[expose] def combine {n : Nat} (x : Fin n → Packed κ d)
    (a : Fin n → Fp61) : Packed κ d :=
  fun i j => finSum F fun k => Fp61.ringModel.mul (x k i j) (a k)

theorem phase_combine {n : Nat} (s : Packed κ d) (x : Fin n → Packed κ d)
    (a : Fin n → Fp61) (i : Slot d) :
    phase s (combine x a) i = finSum F (fun k => Fp61.ringModel.mul (phase s (x k) i) (a k)) := by
  unfold phase combine
  simp only [finSum_mul_right]
  rw [finSum_swap]
  apply congrArg (finSum F)
  funext k
  apply congrArg (finSum F)
  funext j
  rw [Fp61.ringModel.mul_assoc, Fp61.ringModel.mul_assoc, Fp61.ringModel.mul_comm (a k)]

@[expose] def rotate (e : BsgsSubringEngine κ d) (h : Slot d)
    (q : Packed κ d) : Packed κ d :=
  fun i => combine (e.switchKey h) (q (galois i h)) i

theorem phase_rotate (e : BsgsSubringEngine κ d) (s : Packed κ d)
    (keys : e.ValidKeys s) (h : Slot d) (q : Packed κ d) (i : Slot d) :
    phase s (e.rotate h q) i = phase s q (galois i h) := by
  have congr (x y : Packed κ d) (h : x i = y i) : phase s x i = phase s y i := by
    unfold phase
    rw [h]
  rw [congr (e.rotate h q) (combine (e.switchKey h) (q (galois i h))) rfl]
  rw [phase_combine]
  unfold phase
  apply congrArg (finSum F)
  funext j
  have hk := keys.2 h j i
  unfold phase at hk
  rw [hk, Fp61.ringModel.mul_comm]

/-- Reuse baby rotations across the rows, apply giant rotations to row
sums. The database consists of d² records, each with w field limbs. -/
@[expose] def epochPir {w : Nat} (e : BsgsSubringEngine κ d) (q : Packed κ d)
    (db : Slot d → Fin w → Fp61) : Fin w → Packed κ d :=
  let babies := Vector.ofFn fun b : Fin d => e.rotate (e.zeroIndex, b) q
  fun l => combine (fun g : Fin d =>
    e.rotate (g, e.zeroIndex)
      (combine (fun b : Fin d => babies[b.val]) (fun b => db (g,b) l)))
    (fun _ => Fp61.ringModel.one)

private theorem shift (e : BsgsSubringEngine κ d) (g b : Fin d) :
    galois (galois (e.zeroIndex, e.zeroIndex) (g, e.zeroIndex)) (e.zeroIndex, b) = (g,b) := by
  have hz : e.zeroIndex.val = 0 := rfl
  have hl (x : Fin d) : e.zeroIndex + x = x := by
    apply Fin.ext
    simp only [Fin.val_add, hz, Nat.zero_add, Nat.mod_eq_of_lt x.isLt]
  have hr (x : Fin d) : x + e.zeroIndex = x := by
    apply Fin.ext
    simp only [Fin.val_add, hz, Nat.add_zero, Nat.mod_eq_of_lt x.isLt]
  have hd : 0 < d := e.zeroIndex.isLt
  simp only [galois, hz, Nat.zero_add, hd, b.isLt, ↓reduceIte, hl, hr]

theorem epochPir_decode_target {w : Nat} (e : BsgsSubringEngine κ d)
    (s q : Packed κ d) (keys : e.ValidKeys s) (t : Slot d)
    (query : ∀ i, phase s q i = if i = t then Fp61.ringModel.one else Fp61.ringModel.zero)
    (db : Slot d → Fin w → Fp61) (l : Fin w) :
    phase s (e.epochPir q db l) (e.zeroIndex, e.zeroIndex) = db t l := by
  obtain ⟨x,y⟩ := t
  unfold epochPir
  simp only [Vector.getElem_ofFn, Fin.eta, phase_combine, phase_rotate e s keys,
    shift, query, Fp61.ringModel.mul_one, Prod.mk.injEq]
  have row (g : Fin d) :
      finSum F (fun b : Fin d =>
        Fp61.ringModel.mul (if g = x ∧ b = y then Fp61.ringModel.one else Fp61.ringModel.zero) (db (g,b) l)) =
      if g = x then db (g,y) l else Fp61.ringModel.zero := by
    by_cases h : g = x
    · subst g
      rw [ite_eq_left rfl]
      refine Eq.trans ?_ (finSum_delta F y (fun b => db (x,b) l))
      apply congrArg (finSum F)
      funext b
      by_cases hb : b = y <;> simp [hb, Fp61.ringModel.one_mul, Fp61.ringModel.zero_mul]
    · simp only [h, false_and, ↓reduceIte, Fp61.ringModel.zero_mul, finSum_zero]
  simp only [row]
  exact finSum_delta F x (fun g => db (g,y) l)

end BsgsSubringEngine

/-! ## Resolver

The pinned book is local. Reject non-ASCII rather than guessing a Unicode
normalization. Even a skeleton match never authorizes a different spelling.
The transcript and lease are evidence about a name, not part of its key.
-/

inductive Provider where
  | domain | github | bluesky
  deriving DecidableEq

inductive ObliviousNaming where
  | scopedSecret (salt256 : Hash256) (label : String)
  | scopedPublic (scope : Hash256) (label : String)
  | webAttested (provider : Provider) (label : String)
  | globalHandle (label : String)
  deriving DecidableEq

@[expose] def ObliviousNaming.label : ObliviousNaming → String
  | .scopedSecret _ l | .scopedPublic _ l | .webAttested _ l | .globalHandle l => l

@[expose] def nameKey (n : ObliviousNaming) : Hash256 :=
  let tag : ByteArray := match n with
    | .scopedSecret salt _ => ⟨#[1]⟩ ++ hash256ToBytes salt
    | .scopedPublic scope _ => ⟨#[2]⟩ ++ hash256ToBytes scope
    | .webAttested p _ => ⟨#[3, match p with | .domain => 0 | .github => 1 | .bluesky => 2]⟩
    | .globalHandle _ => ⟨#[4]⟩
  sha3_256Bytes ("Aurora/name/v1".toUTF8 ++ tag ++ n.label.toUTF8)

@[expose] def skeleton (s : String) : String :=
  let xs := s.toList.filter (fun c => c.isAlphanum)
  let ys := xs.map fun c => match c.toLower with
    | '0' => 'o' | '1' | 'l' => 'i' | '5' => 's' | '3' => 'e' | '4' => 'a' | x => x
  ((String.ofList ys).replace "rn" "m").replace "vv" "w"

structure PetnameBook where
  pinned : String → Option ObliviousNaming
  owner : Hash256 → Option Hash256 := fun _ => none

@[expose] def PetnameBook.allows (b : PetnameBook) (n : ObliviousNaming) : Bool :=
  let k := skeleton n.label
  !k.isEmpty && n.label.toList.all (fun c => c.isAlphanum || "-_.@".toList.contains c) &&
    decide (b.pinned k = some n)

structure Authority where
  wheel : ClockWheel Hash256
  deadline : Hash256 → Option Nat
  verifyAttestation : Provider → String → Hash256 → Bool

@[expose] def Authority.admit (a : Authority) (receipt : Hash256) (n : ObliviousNaming) : Bool :=
  match n with
  | .webAttested p l => a.verifyAttestation p l receipt
  | .globalHandle _ => ((a.deadline (nameKey n)).any fun t => a.wheel.nowTick < t)
  | .scopedSecret salt _ => salt != ⟨0,0,0,0⟩
  | _ => true

@[expose] def Authority.lease (a : Authority) (label : String) (expiry : Nat) :
    Option Authority := do
  let k := nameKey (.globalHandle label)
  guard (!((a.deadline k).any fun t => a.wheel.nowTick < t))
  let wheel ← a.wheel.schedule expiry k
  return {a with wheel, deadline := fun x => if x = k then some expiry else a.deadline x}

abbrev Bytes (n : Nat) := Vector UInt8 n
abbrev Ek := Bytes 1568

@[expose] def ordinal (h : Hash256) : Nat :=
  (((h.w3.toNat * 2^64 + h.w2.toNat) * 2^64 + h.w1.toNat) * 2^64 + h.w0.toNat)

/-- A gap leaf commits to its own key, its immediate successor and its
owner's encapsulation key. Supplying two independent paths is insufficient. -/
structure GapLeaf where
  lo : Hash256
  hi : Hash256
  ek : Ek

@[expose] def GapLeaf.digest (g : GapLeaf) : Hash256 :=
  sha3_256Bytes ("Aurora/gap/v1".toUTF8 ++ hash256ToBytes g.lo ++
    hash256ToBytes g.hi ++ ⟨g.ek.toArray⟩)

structure Opening where
  leaf : GapLeaf
  path : List MerkleStep256

structure ObliviousDirectory where
  root : Hash256
  depth : Nat
  /-- Trusted shape of the public epoch tree, indexed leaf-to-root. -/
  active : List Bool → Bool

@[expose] def Opening.dirs (o : Opening) := o.path.map MerkleStep256.isRight

@[expose] def ObliviousDirectory.auth (dir : ObliviousDirectory) (o : Opening) : Bool :=
  decide (o.path.length ≤ dir.depth) && dir.active o.dirs &&
    verifyMerklePath256 defaultCompress256 o.leaf.digest dir.root o.path

inductive Answer where
  | hit (ek : Ek) (leafProof : Opening)
  | miss (gapProof : Opening)

@[expose] def checkAnswer (dir : ObliviousDirectory) (k : Hash256) (o : Opening) :
    Option Answer :=
  if dir.auth o then
    if o.leaf.lo = k then some (.hit o.leaf.ek o)
    else if ordinal o.leaf.lo < ordinal k ∧ ordinal k < ordinal o.leaf.hi then
      some (.miss o)
    else none
  else none

theorem miss_exact (dir : ObliviousDirectory) (k : Hash256) (o p : Opening) :
    checkAnswer dir k o = some (.miss p) ↔
    dir.auth o = true ∧ ordinal o.leaf.lo < ordinal k ∧ ordinal k < ordinal o.leaf.hi ∧ o = p := by
  unfold checkAnswer
  split
  · split
    · rename_i h
      simp [h]
    · split <;> simp_all <;> omega
  · simp_all

/-- If the committed leaves form a sorted partition, a purported miss for
a registered name produces an authenticated opening outside that partition.
This isolates the exact Merkle/leaf binding obligation (per supplied path). -/
theorem false_miss_requires_forgery (dir : ObliviousDirectory) (k : Hash256)
    (leaves : List GapLeaf) (ordered : ∀ g ∈ leaves, ∀ r ∈ leaves,
      ordinal g.lo < ordinal r.lo → ordinal g.hi ≤ ordinal r.lo)
    (registered : ∃ g ∈ leaves, g.lo = k) (o p : Opening)
    (miss : checkAnswer dir k o = some (.miss p)) :
    dir.auth o = true ∧ o.leaf ∉ leaves := by
  obtain ⟨ok,lo,hi,_⟩ := (miss_exact dir k o p).mp miss
  obtain ⟨r,hr,rfl⟩ := registered
  exact ⟨ok, fun h => Nat.not_le_of_gt hi (ordered o.leaf h r hr lo)⟩

/-- For each active path the publisher supplies the committed opening.
Any accepted false miss then exposes either a leaf digest conflict or two
distinct inputs with the same output on the actual compression traces. -/
theorem false_miss_collision (dir : ObliviousDirectory) (k : Hash256)
    (leaves : List GapLeaf) (ordered : ∀ g ∈ leaves, ∀ r ∈ leaves,
      ordinal g.lo < ordinal r.lo → ordinal g.hi ≤ ordinal r.lo)
    (published : ∀ ds, dir.active ds = true → ∃ q : Opening, q.dirs = ds ∧
      q.leaf ∈ leaves ∧ dir.auth q = true)
    (registered : ∃ g ∈ leaves, g.lo = k) (o p : Opening)
    (miss : checkAnswer dir k o = some (.miss p)) :
    ∃ q : Opening, dir.auth q = true ∧ q.dirs = o.dirs ∧
      ((o.leaf ≠ q.leaf ∧ o.leaf.digest = q.leaf.digest) ∨
       CollisionBetween defaultCompress256
        (merkleInputs MerkleStep256.isRight MerkleStep256.sibling defaultCompress256 o.leaf.digest o.path)
        (merkleInputs MerkleStep256.isRight MerkleStep256.sibling defaultCompress256 q.leaf.digest q.path)) := by
  have ⟨auth, absent⟩ := false_miss_requires_forgery dir k leaves ordered registered o p miss
  obtain ⟨q, dirs, mem, valid⟩ := published o.dirs
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp auth).1).2
  refine ⟨q, valid, dirs, ?_⟩
  have collision := verifyMerklePath_binding_on_paths MerkleStep256.isRight MerkleStep256.sibling
    (fun a b : Hash256 => a == b) (fun _ _ => beq_iff_eq) defaultCompress256
    o.leaf.digest q.leaf.digest dir.root o.path q.path dirs.symm
    (Bool.and_eq_true_iff.mp auth).2 (Bool.and_eq_true_iff.mp valid).2
  exact collision.imp_left fun h => ⟨fun eq => absent (eq.symm ▸ mem), h⟩

/-- Client-side query preparation and reply decoding are inside the thunk.
No name or target index is passed as a cleartext server argument. -/
@[expose] def resolve (b : PetnameBook) (a : Authority) (receipt : Hash256)
    (n : ObliviousNaming) (dir : ObliviousDirectory) (query : Hash256 → Option Opening) :
    Option Answer :=
  if b.allows n && a.admit receipt n then
    let k := nameKey n
    (query k).bind fun o =>
      match checkAnswer dir k o with
      | some (.hit ek proof) =>
        if MlKem.validKey ek.toList &&
            (b.owner k).all (fun pin => pin == sha3_256Bytes ⟨ek.toArray⟩) then
          some (.hit ek proof)
        else none
      | result => result
  else none

theorem unpinned_before_lookup (b : PetnameBook) (a : Authority) (receipt : Hash256)
    (n : ObliviousNaming) (dir : ObliviousDirectory) (query : Hash256 → Option Opening)
    (h : b.pinned (skeleton n.label) ≠ some n) : resolve b a receipt n dir query = none := by
  simp [resolve, PetnameBook.allows, h]

theorem homograph_regression :
    let b : PetnameBook := ⟨fun _ => some (.globalHandle "alice"), fun _ => none⟩
    skeleton "a1ice" = skeleton "alice" ∧ b.allows (.globalHandle "a1ice") = false := by
  constructor
  · unfold skeleton
    apply congrArg (fun s : String => (s.replace "rn" "m").replace "vv" "w")
    decide_cbv
  · simp [PetnameBook.allows]

/-- The codec and query preparation stay with the client. -/
@[expose] def BsgsSubringEngine.retrieve {w : Nat} (e : BsgsSubringEngine κ d)
    (s : Packed κ d) (db : Slot d → Fin w → Fp61) (prepare : Hash256 → Packed κ d)
    (decode : (Fin w → Fp61) → Option Opening) (k : Hash256) : Option Opening :=
  let answer := e.epochPir (prepare k) db
  decode (fun l => phase s (answer l) (e.zeroIndex, e.zeroIndex))

@[expose] def retrieveXor {n w : Nat} (db : Fin n → BitVec w)
    (prepare : Hash256 → Fin n × (Fin n → Bool))
    (decode : BitVec w → Option Opening) (k : Hash256) : Option Opening :=
  let input := prepare k
  let q := epochPirGenQueries input.1 input.2
  decode (epochPirClientDecode (epochPirServerAnswer db q.1) (epochPirServerAnswer db q.2))

inductive Retrieval : MirrorTrust → Type where
  | single {κ d w : Nat} (e : BsgsSubringEngine κ d) (s : Packed κ d)
      (db : Slot d → Fin w → Fp61) (prepare : Hash256 → Packed κ d)
      (decode : (Fin w → Fp61) → Option Opening) : Retrieval .oneServerModuleLwe
  | two {m w : Nat} (db : Fin m → BitVec w)
      (prepare : Hash256 → Fin m × (Fin m → Bool)) (decode : BitVec w → Option Opening) :
      Retrieval .twoServerNonColludingXor

@[expose] def retrieve {trust : MirrorTrust} (b : PetnameBook) (a : Authority)
    (receipt : Hash256) (n : ObliviousNaming) (dir : ObliviousDirectory)
    (mode : Retrieval trust) : Option Answer :=
  match mode with
  | .single e s db prepare decode => resolve b a receipt n dir (e.retrieve s db prepare decode)
  | .two db prepare decode => resolve b a receipt n dir (retrieveXor db prepare decode)

/-! ## Online profiles and the external crypto boundary

FIPS 203 encapsulation uses the custody implementation. The provider
supplies key generation, decapsulation and authenticated encryption. The multi-recipient primitive
requires a common matrix seed. It is a separate operation from FIPS encapsulation.
-/

abbrev Seed64 := Hash256 × Hash256

@[expose] def encapsulate (ek : Ek) (coins : Hash256) : Option (Bytes 1568 × Hash256) :=
  match h : MlKem.encaps1024 ek.toList (hash256ToBytes coins).toList with
  | none => none
  | some (secret, ct) =>
    let len := (MlKem.encaps1024_sound h).2.2.2.1
    some (⟨ct.toArray, by simpa using len⟩, hash256OfBytes secret.toByteArray)

theorem encapsulate_present_iff (ek : Ek) (coins : Hash256) :
    (encapsulate ek coins).isSome =
      (MlKem.encaps1024 ek.toList (hash256ToBytes coins).toList).isSome := by
  unfold encapsulate
  split <;> rename_i h <;> exact (congrArg Option.isSome h).symm

structure MlKem1024 where
  keygen : Seed64 → Ek
  decaps : Seed64 → Bytes 1568 → Option Hash256
  sealMemo : {n : Nat} → Hash256 → Hash256 → Bytes n → Bytes (n + 16)
  unsealMemo : {n : Nat} → Hash256 → Hash256 → Bytes (n + 16) → Option (Bytes n)
  sealCorrect : ∀ {n : Nat} k a (m : Bytes n), unsealMemo (n := n) k a (sealMemo k a m) = some m

@[expose] def passkeyEk (kem : MlKem1024) (prf : ByteArray → Hash256) : Ek :=
  kem.keygen (prf "Aurora/stealth/d".toUTF8, prf "Aurora/stealth/z".toUTF8)

structure StealthKem where
  ct : Bytes 1568
  memo : Bytes 528

@[expose] def stealth (kem : MlKem1024) (ek : Ek) (coins aad : Hash256)
    (memo : Bytes 512) : Option StealthKem := do
  let c ← encapsulate ek coins
  return ⟨c.1, kem.sealMemo c.2 aad memo⟩

@[expose] def openStealth (kem : MlKem1024) (seed : Seed64) (aad : Hash256)
    (note : StealthKem) : Option (Bytes 512) := do
  let k ← kem.decaps seed note.ct
  kem.unsealMemo (n := 512) k aad note.memo

theorem stealth_roundtrip (kem : MlKem1024) (seed : Seed64) (r aad : Hash256)
    (m : Bytes 512) (ct : Bytes 1568) (k : Hash256)
    (enc : encapsulate (kem.keygen seed) r = some (ct,k))
    (dec : kem.decaps seed ct = some k) :
    (stealth kem (kem.keygen seed) r aad m).bind (openStealth kem seed aad) = some m := by
  simp [openStealth, stealth, enc, dec, kem.sealCorrect]

structure BroadcastKem where
  matrix : Ek → Hash256
  header : Hash256 → Hash256 → Bytes 1408
  wrap : Ek → Hash256 → Hash256 → Bytes 162
  unwrap : Seed64 → Bytes 1408 → Bytes 162 → Option Hash256
  kem : MlKem1024
  correct : ∀ seed r k, let ek := kem.keygen seed; unwrap seed (header (matrix ek) r) (wrap ek r k) = some k

structure MultiRecipientKem (count : Nat) where
  u : Bytes 1408
  delegates : Fin count → Bytes 162

@[expose] def broadcast {count : Nat} (b : BroadcastKem) (ek : Fin count → Ek)
    (matrix coins k : Hash256) : Option (MultiRecipientKem count) :=
  if 1 ≤ count ∧ count ≤ 12 ∧ ∀ i, b.matrix (ek i) = matrix then
    some ⟨b.header matrix coins, fun i => b.wrap (ek i) coins k⟩
  else none

theorem all_delegates_open {count : Nat} (b : BroadcastKem) (ek : Fin count → Ek)
    (matrix coins k : Hash256) (out : MultiRecipientKem count)
    (ok : broadcast b ek matrix coins k = some out) (i : Fin count)
    (seed : Seed64) (owner : ek i = b.kem.keygen seed) :
    b.unwrap seed out.u (out.delegates i) = some k := by
  unfold broadcast at ok
  split at ok
  · rename_i h
    cases ok
    dsimp only
    rw [← h.2.2 i, owner]
    exact b.correct seed coins k
  · contradiction

/-! ## Witness-KEM

The prover relation computes u = A r_c + e_u mod p61. The public
verifier checks a proof bound to that u and gate. Witnesses stay private.
-/

variable {n : Nat}

structure ThresholdWitnessKem (κ d n : Nat) where
  rank : ModuleRankSafe κ
  degree : 0 < d
  seatsFit : n ≤ 2^64
  threshold : Nat
  allowed : 0 < threshold ∧ threshold ≤ n
  matrix : ModuleSisMatrix κ κ d
  bound : Nat
  noWrap : 2 * bound < fp61Mod
  gateId : Hash256
  target : Hash256
  claimant : Ek
  ephemeral : Fin n → Ek

abbrev RingVec (κ d : Nat) := Fin κ → NegacyclicElem d

structure Witness (κ d : Nat) where
  rc : RingVec κ d
  eu : RingVec κ d

@[expose] def Witness.image (p : ThresholdWitnessKem κ d n) (w : Witness κ d) : RingVec κ d :=
  fun j i => centerMod fp61Mod (rawSis p.matrix w.rc j i + w.eu j i)

@[expose] def Witness.short (p : ThresholdWitnessKem κ d n) (w : Witness κ d) : Prop :=
  vecInfNorm w.rc ≤ p.bound ∧ vecInfNorm w.eu ≤ p.bound

@[expose] def uHash (u : RingVec κ d) : Hash256 :=
  let words := (List.finRange κ).flatMap fun j =>
    (List.finRange d).map fun i => toString (centerMod fp61Mod (u j i))
  sha3_256Bytes ("Aurora/wibe/u/" ++ String.intercalate "/" words).toUTF8

structure PiWf (κ d n : Nat) where
  verify : ThresholdWitnessKem κ d n → RingVec κ d → ByteArray → Bool
  sound : ∀ p u proof, verify p u proof = true →
    ∃ w : Witness κ d, Witness.short p w ∧ Witness.image p w = u

theorem long_witness_rejected (v : PiWf κ d n) (p : ThresholdWitnessKem κ d n)
    (u : RingVec κ d) (proof : ByteArray)
    (long : ∀ w : Witness κ d, Witness.image p w = u →
      p.bound < vecInfNorm w.rc ∨ p.bound < vecInfNorm w.eu) :
    v.verify p u proof = false := by
  cases h : v.verify p u proof with
  | false => rfl
  | true =>
    obtain ⟨w, ⟨hr, he⟩, eq⟩ := v.sound p u proof h
    rcases long w eq with h' | h' <;> omega

structure BlindedShare where
  ct : Bytes 1568
  sealedShare : Bytes 2186

abbrev SeatTag (n : Nat) := Hash256 × Hash256 × Fin n

@[expose] def seatAAD (tag : SeatTag n) : Hash256 :=
  defaultCompress256 (defaultCompress256 tag.1 tag.2.1)
    ⟨UInt64.ofNat tag.2.2.val,0,0,0x57494245⟩

@[expose] def blind (kem : MlKem1024) (ek : Ek) (coins aad : Hash256)
    (m : Bytes 2170) : Option BlindedShare := do
  let c ← encapsulate ek coins
  return ⟨c.1, kem.sealMemo c.2 aad m⟩

@[expose] def recover (kem : MlKem1024) (seed : Seed64) (aad : Hash256)
    (b : BlindedShare) : Option (Bytes 2170) := do
  let k ← kem.decaps seed b.ct
  kem.unsealMemo (n := 2170) k aad b.sealedShare

@[expose] def shareCommit (m : Bytes 2170) : Hash256 :=
  sha3_256Bytes ⟨m.toArray⟩

/-- ek and expected are pinned before delivery. The dispute supplies only
the two 32-byte pieces of the seed, against the recorded seat ciphertext. -/
@[expose] def slashBadWitnessKemSeed (kem : MlKem1024) (ek : Ek) (aad expected : Hash256)
    (b : BlindedShare) (seed : Seed64) : Bool :=
  decide (kem.keygen seed = ek) &&
    decide ((recover kem seed aad b).map shareCommit ≠ some expected)

theorem slashBadWitnessKemSeed_exact (kem : MlKem1024) (ek : Ek) (aad expected : Hash256)
    (b : BlindedShare) (seed : Seed64) :
    slashBadWitnessKemSeed kem ek aad expected b seed = true ↔
    kem.keygen seed = ek ∧
    (recover kem seed aad b = none ∨
      ∃ m, recover kem seed aad b = some m ∧ shareCommit m ≠ expected) := by
  unfold slashBadWitnessKemSeed
  cases recover kem seed aad b <;> simp

theorem honest_seat_not_slashed (kem : MlKem1024) (seed : Seed64) (coins aad : Hash256)
    (m : Bytes 2170) (ct : Bytes 1568) (k : Hash256)
    (enc : encapsulate (kem.keygen seed) coins = some (ct,k))
    (dec : kem.decaps seed ct = some k) (b : BlindedShare)
    (ok : blind kem (kem.keygen seed) coins aad m = some b) :
    slashBadWitnessKemSeed kem (kem.keygen seed) aad (shareCommit m) b seed = false := by
  simp [blind, enc] at ok
  subst b
  simp [slashBadWitnessKemSeed, recover, dec, kem.sealCorrect]

/-- Seat-local smudged inner product before packing into the share envelope. -/
@[expose] def partialDecrypt (u secret : RingVec κ d) (smudge : NegacyclicElem d) :
    NegacyclicElem d :=
  fun i => centerMod fp61Mod
    (finSum intRingModel (fun j => negacyclicMul (u j) (secret j) i) + smudge i)

structure Delivery (n : Nat) where
  tag : SeatTag n
  expected : Hash256
  packet : BlindedShare

/-- One gate pins a unique target, claimant and per-seat key bundle when the
claimant authenticates. The log is durable across requests and never truncated. -/
structure Gate (κ d n : Nat) where
  policy : ThresholdWitnessKem κ d n
  u : RingVec κ d
  released : List (Delivery n)
  claimed : Bool

@[expose] def Gate.tag (g : Gate κ d n) (i : Fin n) : SeatTag n :=
  (g.policy.gateId, uHash g.u, i)

@[expose] def Gate.issue (g : Gate κ d n) (v : PiWf κ d n) (proof : ByteArray)
    (kem : MlKem1024) (i : Fin n) (secret : RingVec κ d) (smudge : NegacyclicElem d)
    (pack : NegacyclicElem d → Bytes 2170) (coins : Hash256) : Option (Gate κ d n) :=
  if !g.claimed && v.verify g.policy g.u proof &&
      !(g.released.any fun r => decide (r.tag = g.tag i)) then
    let m := pack (partialDecrypt g.u secret smudge)
    (blind kem (g.policy.ephemeral i) coins (seatAAD (g.tag i)) m).map fun b =>
      {g with released := ⟨g.tag i, shareCommit m, b⟩ :: g.released}
  else none

theorem release_once (g g' : Gate κ d n) (v : PiWf κ d n) (proof : ByteArray)
    (kem : MlKem1024) (i : Fin n) (secret : RingVec κ d) (smudge : NegacyclicElem d)
    (pack : NegacyclicElem d → Bytes 2170) (coins : Hash256)
    (ok : g.issue v proof kem i secret smudge pack coins = some g') :
    (∃ w : Witness κ d, Witness.short g.policy w ∧ Witness.image g.policy w = g.u) ∧
    ∀ proof' secret' smudge' coins',
      g'.issue v proof' kem i secret' smudge' pack coins' = none := by
  unfold Gate.issue at ok
  split at ok
  · rename_i h
    obtain ⟨b,_,rfl⟩ := Option.map_eq_some_iff.mp ok
    exact ⟨v.sound _ _ _ (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).2,
      by intros; simp [Gate.issue, Gate.tag]⟩
  · contradiction

@[expose] def Gate.dispute (g : Gate κ d n) (kem : MlKem1024) (i : Fin n)
    (verifySeat : ThresholdWitnessKem κ d n → Delivery n → Bool)
    (seed : Seed64) : Bool :=
  g.released.any fun r => decide (r.tag = g.tag i) && verifySeat g.policy r &&
    slashBadWitnessKemSeed kem (g.policy.ephemeral i) (seatAAD r.tag) r.expected r.packet seed

/-- Count only distinct seats for this gate and this exact query. -/
@[expose] def Gate.quorum (g : Gate κ d n) : Bool :=
  let seats := g.released.filterMap fun r =>
    if r.tag = g.tag r.tag.2.2 then some r.tag.2.2 else none
  decide (g.policy.threshold ≤ seats.eraseDups.length)

/-- A registration replaces one authenticated gap by a binary fork. The
path of the upper child is the old path prefixed by its new left sibling. -/
@[expose] def splitGap (o : Opening) (k : Hash256) (ek : Ek) : Opening :=
  let left := {o.leaf with hi := k}
  ⟨⟨k, o.leaf.hi, ek⟩, ⟨left.digest, false⟩ :: o.path⟩

@[expose] def install (dir : ObliviousDirectory) (o : Opening) : ObliviousDirectory :=
  ⟨computeMerkleRoot256 defaultCompress256 o.leaf.digest o.path, max dir.depth o.path.length,
   fun xs => decide (xs = o.dirs) || decide (xs = true :: o.dirs.drop 1) ||
     (dir.active xs && decide (xs ≠ o.dirs.drop 1))⟩

theorem splitGap_hit (dir : ObliviousDirectory) (o : Opening) (k : Hash256) (ek : Ek) :
    let p := splitGap o k ek
    checkAnswer (install dir p) k p = some (.hit ek p) := by
  intro p
  have ok : (install dir p).auth p = true := by
    simp [ObliviousDirectory.auth, install, verifyMerklePath256, verifyMerklePath,
      computeMerkleRoot256, Nat.le_max_right]
  rw [checkAnswer, ok, ite_eq_left rfl]
  exact ite_eq_left (show p.leaf.lo = k from rfl)

structure Graduation (κ d n : Nat) where
  gate : Gate κ d n
  directory : ObliviousDirectory
  inclusion : Opening

/-- Spend verification is the external threshold opening/escrow check. It
receives the pinned policy, u, all seat receipts and the claimant proof. -/
@[expose] def graduate (g : Gate κ d n) (dir : ObliviousDirectory) (o : Opening)
    (verifySpend : Gate κ d n → ByteArray → Bool) (proof : ByteArray) :
    Option (Graduation κ d n) :=
  if !g.claimed && g.quorum && (MlKem.validKey g.policy.claimant.toList && verifySpend g proof) then
    match checkAnswer dir g.policy.target o with
    | some (.miss gap) =>
      let p := splitGap gap g.policy.target g.policy.claimant
      some ⟨{g with claimed := true}, install dir p, p⟩
    | _ => none
  else none

theorem graduate_verified_miss (g : Gate κ d n) (dir : ObliviousDirectory) (o gap : Opening)
    (verify : Gate κ d n → ByteArray → Bool) (proof : ByteArray)
    (unclaimed : g.claimed = false) (ready : g.quorum = true)
    (canonical : MlKem.validKey g.policy.claimant.toList = true)
    (spend : verify g proof = true) (miss : checkAnswer dir g.policy.target o = some (.miss gap)) :
    let p := splitGap gap g.policy.target g.policy.claimant
    graduate g dir o verify proof = some ⟨{g with claimed := true},install dir p,p⟩ := by
  simp [graduate, unclaimed, ready, canonical, spend, miss]

theorem first_claim_atomic (g : Gate κ d n) (dir : ObliviousDirectory) (o : Opening)
    (verify : Gate κ d n → ByteArray → Bool) (proof : ByteArray) (r : Graduation κ d n)
    (ok : graduate g dir o verify proof = some r) :
    g.quorum = true ∧
    checkAnswer r.directory g.policy.target r.inclusion =
      some (.hit g.policy.claimant r.inclusion) ∧
    ∀ d' o' proof', graduate r.gate d' o' verify proof' = none := by
  unfold graduate at ok
  split at ok
  · rename_i h
    split at ok
    · rename_i gap _
      cases ok
      exact ⟨(Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).2,
        splitGap_hit dir gap _ _, by intros; simp [graduate]⟩
    · contradiction
  · contradiction

/-! ## Air-gapped sender

Three independent domain tags select slots in a static power-of-two
registry. Kicks are transactional. A repeated path, a full registry or an
exhausted budget returns none without publishing any displaced table.
-/

abbrev Index (depth : Nat) := Fin (2^depth)
abbrev Table (depth : Nat) := Index depth → Option Hash256

/-- Keep the permutation opaque to conversion while checking symbolic slots. -/
@[expose, irreducible] def bucketHash (recipient : Hash256) (choice : Fin 3) : Hash256 :=
  defaultCompress256 ⟨UInt64.ofNat choice.val,0,0,0x524245⟩ recipient

@[expose] def bucket (depth : Nat) (recipient : Hash256) (choice : Fin 3) : Index depth :=
  let h := bucketHash recipient choice
  ⟨ordinal h % 2^depth, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩

@[expose] def positions (depth : Nat) (r : Hash256) : List (Index depth) :=
  [bucket depth r 0, bucket depth r 1, bucket depth r 2]

@[expose] def placeAt (t : Table d) (i : Index d) (r : Hash256) : Table d :=
  fun j => if j = i then some r else t j

@[expose] def kick : Nat → List (Index d) → Table d → Hash256 → Option (Table d)
  | 0, _, _, _ => none
  | fuel+1, seen, t, r => do
    let candidates := (positions d r).filter fun i => !seen.contains i
    match candidates.find? (fun i => (t i).isNone) with
    | some i => some (placeAt t i r)
    | none =>
      let i ← candidates.head?
      let victim ← t i
      kick fuel (i :: seen) (placeAt t i r) victim

private theorem unseen_self (xs : List (Index d)) :
    (xs.filter fun i => !xs.contains i) = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro i hi
  simp [hi]

theorem cycle_refused (fuel : Nat) (t : Table d) (r : Hash256) :
    kick (fuel+1) (positions d r) t r = none := by
  rw [kick]
  dsimp only
  rw [unseen_self]
  rfl

@[expose] def locate (t : Table d) (r : Hash256) : Option (Index d) :=
  (positions d r).find? fun i => decide (t i = some r)

structure Registry (depth : Nat) where
  slots : Table depth
  members : List Hash256
  placed : ∀ r ∈ members, (locate slots r).isSome = true

@[expose] def Registry.empty (depth : Nat) : Registry depth :=
  ⟨fun _ => none, [], by simp⟩

@[expose] def Registry.insert (db : Registry d) (r : Hash256) (budget : Nat) :
    Option (Registry d) := do
  guard (budget ≤ 512 ∧ r ∉ db.members)
  let t ← kick budget [] db.slots r
  if h : (r :: db.members).all (fun x => (locate t x).isSome) then
    some ⟨t, r :: db.members, List.all_eq_true.mp h⟩
  else none

theorem insert_preserves (db next : Registry d) (r : Hash256) (budget : Nat)
    (ok : db.insert r budget = some next) :
    ∀ x ∈ r :: db.members, (locate next.slots x).isSome = true := by
  simp only [Registry.insert, guard, Option.bind_eq_bind] at ok
  split at ok
  · simp only [pure, Option.bind] at ok
    split at ok
    · contradiction
    dsimp only at ok
    split at ok
    · cases ok
      rename_i good
      exact List.all_eq_true.mp good
    · contradiction
  · contradiction

/-- 48-byte ciphertext commitment plus 48-byte DA root. -/
structure RbeAnchor where
  cm : Digest384
  daRoot : Digest384
  deriving DecidableEq

/-- Static subregistry parameters, published without online lookup.
The module primitive has to agree only on the mask shared by a valid
registered recipient and the sender. -/
structure CuckooRbe (κ d : Nat) where
  rank : ModuleRankSafe κ
  depth : 12 ≤ d ∧ d ≤ 14
  registry : Registry d
  directoryRoot : Hash256
  publicMask : Hash256 → Index d → Hash256 → Hash256
  header : Index d → Hash256 → Fin κ → Fp61
  commit : Hash256 → (Fin 3 → (Fin κ → Fp61) × Hash256) → Digest384
  da : (Fin 3 → (Fin κ → Fp61) × Hash256) → Digest384

/-- The decryption key is never present in the air-gapped sender API. -/
structure RecipientKey (p : CuckooRbe κ d) (r : Hash256) where
  privateMask : Index d → (Fin κ → Fp61) → Hash256
  agree : ∀ i coins, p.registry.slots i = some r →
    privateMask i (p.header i coins) = p.publicMask r i coins

@[expose] def maskKey (k m : Hash256) : Hash256 :=
  ⟨k.w0 ^^^ m.w0, k.w1 ^^^ m.w1, k.w2 ^^^ m.w2, k.w3 ^^^ m.w3⟩

theorem maskKey_twice (k m : Hash256) : maskKey (maskKey k m) m = k := by
  cases k
  simp [maskKey, UInt64.xor_assoc]

abbrev Capsule (κ : Nat) := Fin 3 → (Fin κ → Fp61) × Hash256

@[expose] def CuckooRbe.encaps (p : CuckooRbe κ d) (r k : Hash256)
    (coins : Fin 3 → Hash256) : Capsule κ :=
  fun j =>
    let i := bucket d r j
    (p.header i (coins j), maskKey k (p.publicMask r i (coins j)))

@[expose] def CuckooRbe.anchor (p : CuckooRbe κ d) (c : Capsule κ) : RbeAnchor :=
  ⟨p.commit p.directoryRoot c, p.da c⟩

@[expose] def CuckooRbe.openAt (p : CuckooRbe κ d) (r : Hash256)
    (sk : RecipientKey p r) (c : Capsule κ) (a : RbeAnchor) (j : Fin 3) : Option Hash256 :=
  let i := bucket d r j
  if p.anchor c = a ∧ p.registry.slots i = some r then
    some (maskKey (c j).2 (sk.privateMask i (c j).1))
  else none

theorem cuckooRbe_placed_recipient_decrypts_exact (p : CuckooRbe κ d) (r k : Hash256)
    (sk : RecipientKey p r) (coins : Fin 3 → Hash256) (member : r ∈ p.registry.members) :
    let c := p.encaps r k coins
    ∃ j, p.openAt r sk c (p.anchor c) j = some k := by
  intro c
  have placed := p.registry.placed r member
  have slot : ∃ j : Fin 3, p.registry.slots (bucket d r j) = some r := by
    simp only [locate, List.isSome_find?, positions, List.any_cons, List.any_nil,
      Bool.or_false, Bool.or_eq_true, decide_eq_true_eq] at placed
    rcases placed with h | h | h
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩
  obtain ⟨j,h⟩ := slot
  exact ⟨j, by simp [CuckooRbe.openAt, c, CuckooRbe.encaps, h,
    sk.agree _ _ h, maskKey_twice]⟩

theorem anchor_substitution_rejected (p : CuckooRbe κ d) (r : Hash256)
    (sk : RecipientKey p r) (c : Capsule κ) (a : RbeAnchor) (j : Fin 3) (wrong : p.anchor c ≠ a) :
    p.openAt r sk c a j = none := by simp [CuckooRbe.openAt, wrong]

/-! ## Sender dispatch

The pending note binds a target before any claimant has enrolled. An
authenticated claimant supplies ephemeral keys only when opening the gate.
The caller must persist one gate per identifier and transact graduation
against the current gate and root.
-/

structure PendingNote (κ d n : Nat) where
  target : Hash256
  gateId : Hash256
  u : RingVec κ d
  threshold : Nat
  allowed : 0 < threshold ∧ threshold ≤ n
  escrow : Hash256

inductive Payment where
  | registered (note : StealthKem)
  | group {count : Nat} (note : MultiRecipientKem count)
  | pending {κ d n : Nat} (note : PendingNote κ d n)
  | offline {κ : Nat} (depth : Nat) (anchor : RbeAnchor) (capsule : Capsule κ)

@[expose] def Payment.profile : Payment → AuthmeshProfile
  | .registered _ => .stealthKem
  | .group (count := count) _ => .multiRecipientKem count
  | .pending (n := n) p => .thresholdWitnessKem p.threshold n
  | .offline depth _ _ => .cuckooRbe depth

/-- In particular a network failure or invalid inclusion proof never
triggers payment to a witness gate. Only a verified absence can do so. -/
@[expose] def payNamed {trust : MirrorTrust} (b : PetnameBook) (a : Authority)
    (receipt : Hash256) (name : ObliviousNaming) (dir : ObliviousDirectory)
    (mode : Retrieval trust) (kem : MlKem1024) (coins : Hash256) (memo : Bytes 512)
    (pending : PendingNote κ d n) : Option Payment :=
  match retrieve b a receipt name dir mode with
  | some (.hit ek _) =>
    (stealth kem ek coins (nameKey name) memo).map Payment.registered
  | some (.miss _) =>
    if pending.target = nameKey name then some (.pending pending) else none
  | none => none

@[expose] def payDelegates {count : Nat} (b : BroadcastKem) (ek : Fin count → Ek)
    (matrix coins k : Hash256) : Option Payment :=
  (broadcast b ek matrix coins k).map Payment.group

@[expose] def payOffline (p : CuckooRbe κ d) (r k : Hash256) (coins : Fin 3 → Hash256) :
    Payment :=
  let c := p.encaps r k coins
  .offline d (p.anchor c) c

/-- The eligibility check must authenticate the complete claim, including
the attested name, escrow commitment, policy parameters and ephemeral keys. -/
@[expose] def PendingNote.beginClaim (note : PendingNote κ d n)
    (p : ThresholdWitnessKem κ d n)
    (eligible : PendingNote κ d n → ThresholdWitnessKem κ d n → ByteArray → Bool)
    (evidence : ByteArray) : Option (Gate κ d n) :=
  if p.gateId = note.gateId ∧ p.threshold = note.threshold ∧
     p.target = note.target ∧ eligible note p evidence = true then
    some ⟨p,note.u,[],false⟩
  else none

theorem wrong_claim_target_rejected (note : PendingNote κ d n)
    (p : ThresholdWitnessKem κ d n) (eligible : PendingNote κ d n →
      ThresholdWitnessKem κ d n → ByteArray → Bool) (evidence : ByteArray)
    (wrong : p.target ≠ note.target) :
    note.beginClaim p eligible evidence = none := by
  simp [PendingNote.beginClaim, wrong]

/-- A concrete arithmetic witness for the exact phase contract. Only for
testing the linear kernel. No confidentiality claim for this plaintext encoding. -/
theorem exact_phase_inhabited :
    ∃ (e : BsgsSubringEngine 2 2) (s : Packed 2 2),
      e.ValidKeys s ∧ ∀ t : Slot 2, ∃ q : Packed 2 2, ∀ i,
        phase s q i = if i = t then Fp61.one else Fp61.zero := by
  let s : Packed 2 2 := fun _ _ => Fp61.ringModel.one
  let embed (v : Slot 2 → Fp61) : Packed 2 2 :=
    fun i j => if j = Fin.last 2 then v i else Fp61.ringModel.zero
  have embed_ok (v : Slot 2 → Fp61) (i : Slot 2) : phase s (embed v) i = v i := by
    simp only [phase, s, embed, Fp61.ringModel.mul_one]
    exact finSum_delta F (Fin.last 2) (fun _ => v i)
  let e : BsgsSubringEngine 2 2 :=
    ⟨Nat.le_refl 2, 1, rfl, by decide, fun _ _ => embed (fun _ => Fp61.ringModel.one)⟩
  exact ⟨e,s,⟨fun _ => rfl, fun _ _ i => embed_ok (fun _ => Fp61.ringModel.one) i⟩,
    fun t => ⟨embed (fun i => if i = t then Fp61.one else Fp61.zero),
      embed_ok (fun i => if i = t then Fp61.one else Fp61.zero)⟩⟩

end Aurora.Protocol.Naming
end
