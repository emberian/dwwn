module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.Syntax
import all Aurora.Prelude.Basic
import all Aurora.Exec.KeccakBytes
public import Aurora.Exec.KeccakBytes
public import Aurora.Proof.QromDuplex
public import Aurora.Exec.FieldsSoA

/-!
# `Aurora.Exec.KeccakDuplexMerkle` — Unboxed FIPS-202 `Keccak-256`, `WordDuplex` Sponge, & Steiner Merkle Engine

Provides Brick C-Prove Layer 1's unboxed 25-lane `Keccak-f[1600]` permutation, FIPS-202 `Keccak-256`
/ `SHA3-256` hashers, fast incremental `ExecDuplex` refining `Aurora.Proof.QromDuplex` &
`Aurora.Core.Syntax.evalShellProg`, flat `Array Hash256` Merkle trees with proved path-verification
soundness, and Steiner-deduplicated Merkle multiproofs (`0` `Lean` imports, `0 sorry`,
`0 native_decide`, `0 partial`, `0 Classical.choice` in `Type`):

1. **Unboxed 25-Lane `KState` & 24-Round `keccakF1600`:**
   - 25 flat `UInt64` fields (`a00..a24`), `thetaS`, `rhoPiS`, `chiS`, `iotaS`, and unrolled
     24-round `keccakF1600` (`0` per-round array allocations or bounds checks);
   - Standard `keccak256Bytes` (`0x01` pad, 136-byte rate = 17 lanes) and `sha3_256Bytes` (`0x06` pad)
     with kernel-verified NIST/Ethereum KAT theorems (`""` and `"abc"`).

2. **Bridge to `Aurora.Proof.QromDuplex` & `Aurora.Core.Syntax.ShellOp`:**
   - Proved bijection `KState ↔ PermState25` and `keccakPerm25`;
   - Incremental `ExecDuplex` squeezing `UInt64`, `Hash256`, `GF192Word`, `GF256Word`, and canonical
     `Fp61` challenges, proved to refine `QromDuplex.stepDuplex keccakPerm25`;
   - `keccakDuplexSponge : List UInt64 → Nat → UInt64` matching `evalShellProg` / `evalTwoStratum`.

3. **Domain-Separated `keccakCompress256`, Flat `ExecMerkleTree256`, & `SteinerMultiproof256`:**
   - Domain `0x00` `keccakLeafHash256` and domain `0x01` 1-block `keccakCompress256`;
   - Flat 1-indexed `Array Hash256` tree (`buildMerkleTree256`, `merkleRoot`, `extractMerklePath256`)
     with proved **`extractMerklePath256_verifies`** against `Aurora.Core.Syntax.verifyMerklePath256`;
   - Steiner-deduplicated multi-query `SteinerMultiproof256` (`packMultiproof256`,
     `verifySteinerMultiproof256`, `unpackMultiproof256`) with proved sharp sibling-deduplication
     bound `auxHashes.size + q ≤ 2^k + (h - k) * q` (keeping `q = 24..32` openings at `h = 16`
     well under `15 KiB`).
-/

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

public section

namespace Aurora.Exec.KeccakDuplexMerkle

open Aurora.Core.Syntax
open Aurora.Proof.QromDuplex
open Aurora.Exec.FieldsSoA

/-- Kernel-verified Keccak-256(`""`) Known-Answer Test (`c5d2460186f7233c...`). -/
theorem keccak256Bytes_empty_kat :
    keccak256Bytes ByteArray.empty =
      { w0 := 0x3c23f7860146d2c5
        w1 := 0xc003c7dcb27d7e92
        w2 := 0x3b2782ca53b600e5
        w3 := 0x70a4855d04d8fa7b } := by
  decide +kernel

/-- Kernel-verified Keccak-256(`"abc"`) Known-Answer Test (`4e03657aea45a94f...`). -/
theorem keccak256Bytes_abc_kat :
    keccak256Bytes (ByteArray.mk #[0x61, 0x62, 0x63]) =
      { w0 := 0x4fa945ea7a65034e
        w1 := 0x67d6c826a87bd4c7
        w2 := 0x36a0643ae3e6d1c0
        w3 := 0x456c2da18ff544ec } := by
  decide +kernel

/-- Kernel-verified FIPS-202 SHA3-256(`""`) Known-Answer Test (`a7ffc6f8bf1ed766...`). -/
theorem sha3_256Bytes_empty_kat :
    sha3_256Bytes ByteArray.empty =
      { w0 := 0x66d71ebff8c6ffa7
        w1 := 0x62d661a05647c151
        w2 := 0xfa493be44dff80f5
        w3 := 0x4a43f8804b0ad882 } := by
  decide +kernel

/-- Kernel-verified FIPS-202 SHA3-256(`"abc"`) Known-Answer Test (`3a985da74fe225b2...`). -/
theorem sha3_256Bytes_abc_kat :
    sha3_256Bytes (ByteArray.mk #[0x61, 0x62, 0x63]) =
      { w0 := 0xb225e24fa75d983a
        w1 := 0xbd90d36b2d175c04
        w2 := 0x5b529d3e6e085f85
        w3 := 0x3215431145e2bf46 } := by
  decide +kernel

/-! ## 2. Bridge to `Aurora.Proof.QromDuplex` & `Aurora.Core.Syntax.ShellOp` Sponge -/

/-- Convert unboxed `KState` to `Aurora.Proof.QromDuplex.PermState25`. -/
@[expose] def kStateToPermState25 (s : KState) : PermState25 where
  rate := fun i =>
    match i.val with
    | 0  => s.a00 | 1  => s.a01 | 2  => s.a02 | 3  => s.a03
    | 4  => s.a04 | 5  => s.a05 | 6  => s.a06 | 7  => s.a07
    | 8  => s.a08 | 9  => s.a09 | 10 => s.a10 | 11 => s.a11
    | 12 => s.a12 | 13 => s.a13 | 14 => s.a14 | 15 => s.a15
    | _  => s.a16
  cap := fun i =>
    match i.val with
    | 0 => s.a17 | 1 => s.a18 | 2 => s.a19 | 3 => s.a20
    | 4 => s.a21 | 5 => s.a22 | 6 => s.a23 | _ => s.a24

/-- Convert `Aurora.Proof.QromDuplex.PermState25` to unboxed `KState`. -/
@[expose] def permState25ToKState (p : PermState25) : KState :=
  ⟨p.rate ⟨0, by decide⟩,  p.rate ⟨1, by decide⟩,  p.rate ⟨2, by decide⟩,  p.rate ⟨3, by decide⟩,
   p.rate ⟨4, by decide⟩,  p.rate ⟨5, by decide⟩,  p.rate ⟨6, by decide⟩,  p.rate ⟨7, by decide⟩,
   p.rate ⟨8, by decide⟩,  p.rate ⟨9, by decide⟩,  p.rate ⟨10, by decide⟩, p.rate ⟨11, by decide⟩,
   p.rate ⟨12, by decide⟩, p.rate ⟨13, by decide⟩, p.rate ⟨14, by decide⟩, p.rate ⟨15, by decide⟩,
   p.rate ⟨16, by decide⟩,
   p.cap ⟨0, by decide⟩,   p.cap ⟨1, by decide⟩,   p.cap ⟨2, by decide⟩,   p.cap ⟨3, by decide⟩,
   p.cap ⟨4, by decide⟩,   p.cap ⟨5, by decide⟩,   p.cap ⟨6, by decide⟩,   p.cap ⟨7, by decide⟩⟩

theorem permState25ToKState_kStateToPermState25 (s : KState) :
    permState25ToKState (kStateToPermState25 s) = s := by
  cases s; rfl

theorem kStateToPermState25_permState25ToKState (p : PermState25) :
    kStateToPermState25 (permState25ToKState p) = p := by
  rcases p with ⟨r, c⟩
  unfold kStateToPermState25 permState25ToKState
  dsimp only
  congr 1
  · funext i
    rcases i with ⟨v, hv⟩
    match v with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 => rfl
    | _+17 => omega
  · funext i
    rcases i with ⟨v, hv⟩
    match v with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl
    | _+8 => omega

/-- Real `Keccak-f[1600]` lifted to `Aurora.Proof.QromDuplex.PermState25`. -/
@[expose] def keccakPerm25 (p : PermState25) : PermState25 :=
  kStateToPermState25 (keccakF1600 (permState25ToKState p))

theorem keccakPerm25_kStateToPermState25 (s : KState) :
    keccakPerm25 (kStateToPermState25 s) = kStateToPermState25 (keccakF1600 s) := by
  unfold keccakPerm25
  rw [permState25ToKState_kStateToPermState25]

/-- Fast incremental word-aligned Keccak duplex sponge (`rate = 17` `UInt64` lanes,
`capacity = 8` `UInt64` lanes = `512` bits). -/
structure ExecDuplex where
  st  : KState
  pos : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Well-formedness invariant: cursor `pos < 17`. -/
@[expose] def ExecDuplex.wf (d : ExecDuplex) : Prop := d.pos < 17

@[inline, expose] def execDuplexInit : ExecDuplex := ⟨zeroKState, 0⟩

/-- Closed zero-premise witness for `ExecDuplex.wf`. -/
theorem execDuplex_wf_witness : execDuplexInit.wf := Nat.zero_lt_succ 16

/-- Convert a well-formed `ExecDuplex` to `Aurora.Proof.QromDuplex.WordDuplexState`. -/
@[expose] def execDuplexToQrom (d : ExecDuplex) (hwf : d.wf) : WordDuplexState where
  permState := kStateToPermState25 d.st
  cursor    := ⟨d.pos, hwf⟩

/-- Absorb one `UInt64` word at rate 17, permuting with `keccakF1600` when the rate fills. -/
@[inline, expose] def execDuplexAbsorbWord (d : ExecDuplex) (w : UInt64) : ExecDuplex :=
  let s' := xorRateLaneK d.st d.pos w
  if d.pos + 1 < 17 then
    ⟨s', d.pos + 1⟩
  else
    ⟨keccakF1600 s', 0⟩

@[expose] def execDuplexAbsorbWordsLoop (ws : Array UInt64) (i : Nat) (d : ExecDuplex) : ExecDuplex :=
  if h : i < ws.size then
    execDuplexAbsorbWordsLoop ws (i + 1) (execDuplexAbsorbWord d ws[i])
  else
    d
termination_by ws.size - i

@[expose] def execDuplexAbsorbWords (d : ExecDuplex) (ws : Array UInt64) : ExecDuplex :=
  execDuplexAbsorbWordsLoop ws 0 d

@[expose] def execDuplexAbsorbList : ExecDuplex → List UInt64 → ExecDuplex
  | d, [] => d
  | d, w :: rest => execDuplexAbsorbList (execDuplexAbsorbWord d w) rest

@[inline, expose] def execDuplexAbsorbHash256 (d : ExecDuplex) (h : Hash256) : ExecDuplex :=
  let d := execDuplexAbsorbWord d h.w0
  let d := execDuplexAbsorbWord d h.w1
  let d := execDuplexAbsorbWord d h.w2
  execDuplexAbsorbWord d h.w3

/-- Frame the permutation input itself. Raw full-rate absorbs use tag zero. -/
@[inline, expose] def framed (d : ExecDuplex) (tag : UInt64) : ExecDuplex :=
  ⟨{ d.st with a17 := d.st.a17 ^^^ tag }, d.pos⟩

theorem framed_capacity_distinct (d : ExecDuplex) (a b : UInt64) (h : a ≠ b) :
    (framed d a).st.a17 ≠ (framed d b).st.a17 := by
  intro he
  have hx := congrArg (fun x => d.st.a17 ^^^ x) he
  apply h
  simpa only [framed, ← UInt64.xor_assoc, UInt64.xor_self, UInt64.zero_xor] using hx

/-- Domain-separated alignment flush matching `QromDuplex.DuplexOp.align` (`alignPadTag = 0x1f`). -/
@[inline, expose] def execDuplexAlign (d : ExecDuplex) : ExecDuplex :=
  let s' := xorRateLaneK (framed d alignPadTag).st d.pos alignPadTag
  ⟨keccakF1600 s', 0⟩

/-- Domain-separated squeeze permutation matching `QromDuplex.DuplexOp.squeeze` (`squeezePadTag = 0x06`). -/
@[inline, expose] def execDuplexSqueezeBlock (d : ExecDuplex) : ExecDuplex :=
  let s' := xorRateLaneK (framed d squeezePadTag).st d.pos squeezePadTag
  ⟨keccakF1600 s', 0⟩

/-- Squeeze one `UInt64` challenge word. -/
@[inline, expose] def execDuplexSqueezeWord (d : ExecDuplex) : UInt64 × ExecDuplex :=
  let d' := execDuplexSqueezeBlock d
  (d'.st.a00, d')

/-- Squeeze a full 256-bit `Hash256` (`4 × UInt64`). -/
@[inline, expose] def execDuplexSqueezeHash256 (d : ExecDuplex) : Hash256 × ExecDuplex :=
  let d' := execDuplexSqueezeBlock d
  (⟨d'.st.a00, d'.st.a01, d'.st.a02, d'.st.a03⟩, d')

/-- Squeeze a `GF192Word` challenge (`3 × UInt64`). -/
@[inline, expose] def execDuplexSqueezeGF192 (d : ExecDuplex) : GF192Word × ExecDuplex :=
  let d' := execDuplexSqueezeBlock d
  (⟨d'.st.a00, d'.st.a01, d'.st.a02⟩, d')

/-- Squeeze an Artin–Schreier `GF256Word` challenge (`4 × UInt64`). -/
@[inline, expose] def execDuplexSqueezeGF256 (d : ExecDuplex) : GF256Word × ExecDuplex :=
  let d' := execDuplexSqueezeBlock d
  (⟨d'.st.a00, d'.st.a01, d'.st.a02, d'.st.a03⟩, d')

/-- Reduce two little-endian lanes modulo the prime. Fixed-width reduction retains a small residue bias. Squeeze a canonical `Fp61` challenge `< fp61ModU64`. -/
@[inline, expose] def execDuplexSqueezeFp61 (d : ExecDuplex) : UInt64 × ExecDuplex :=
  let d' := execDuplexSqueezeBlock d
  let wide := d'.st.a00.toNat + 2 ^ 64 * d'.st.a01.toNat
  (UInt64.ofNat (wide % fp61Mod), d')

theorem execDuplexSqueezeFp61_lt (d : ExecDuplex) :
    (execDuplexSqueezeFp61 d).1.toNat < fp61Mod := by
  unfold execDuplexSqueezeFp61
  dsimp only
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_trans
    (Nat.mod_lt _ (show 0 < fp61Mod by decide)) (show fp61Mod < 2 ^ 64 by decide))]
  exact Nat.mod_lt _ (by decide)

private theorem kStateToPermState25_xorRateLaneK (s : KState) (idx : Fin 17) (w : UInt64) :
    kStateToPermState25 (xorRateLaneK s idx.val w) =
      { rate := xorRateLane (kStateToPermState25 s).rate idx w
        cap  := (kStateToPermState25 s).cap } := by
  rcases idx with ⟨v, hv⟩
  unfold kStateToPermState25 xorRateLaneK xorRateLane
  dsimp only
  match v with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 =>
    congr 1
    funext j
    rcases j with ⟨jv, hjv⟩
    match jv with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 =>
      rfl
    | _+17 => omega
  | _+17 => omega

theorem execDuplexAbsorbWord_wf (d : ExecDuplex) (w : UInt64) : (execDuplexAbsorbWord d w).wf := by
  unfold execDuplexAbsorbWord ExecDuplex.wf
  dsimp only
  split
  · assumption
  · exact Nat.zero_lt_succ 16

theorem execDuplexAlign_wf (d : ExecDuplex) : (execDuplexAlign d).wf := by
  exact Nat.zero_lt_succ 16

theorem execDuplexSqueezeBlock_wf (d : ExecDuplex) : (execDuplexSqueezeBlock d).wf := by
  exact Nat.zero_lt_succ 16

/-- **QROM Word-Duplex Absorb Refinement (`execDuplexAbsorbWord_refines_qromDuplex`):**
`execDuplexAbsorbWord` refines `Aurora.Proof.QromDuplex.stepDuplex keccakPerm25 _ (.absorb w)`
exactly. -/
theorem execDuplexAbsorbWord_refines_qromDuplex (d : ExecDuplex) (hwf : d.wf) (w : UInt64) :
    execDuplexToQrom (execDuplexAbsorbWord d w) (execDuplexAbsorbWord_wf d w) =
      (stepDuplex keccakPerm25 (execDuplexToQrom d hwf) (.absorb w)).1 := by
  unfold execDuplexToQrom execDuplexAbsorbWord stepDuplex
  dsimp only
  have hXor := kStateToPermState25_xorRateLaneK d.st ⟨d.pos, hwf⟩ w
  by_cases hNext : d.pos + 1 < 17
  · simp only [hNext, ↓reduceDIte, ↓reduceIte]
    congr 1
  · simp only [hNext, ↓reduceDIte, ↓reduceIte]
    congr 1
    rw [← keccakPerm25_kStateToPermState25, hXor]

/-- **QROM Word-Duplex Align Refinement (`execDuplexAlign_refines_qromDuplex`):**
`execDuplexAlign` refines `Aurora.Proof.QromDuplex.stepDuplex keccakPerm25 _ .align` exactly. -/
theorem execDuplexAlign_refines_qromDuplex (d : ExecDuplex) (hwf : d.wf) :
    execDuplexToQrom (execDuplexAlign d) (execDuplexAlign_wf d) =
      (stepDuplex keccakPerm25 (execDuplexToQrom (framed d alignPadTag) hwf) .align).1 := by
  unfold execDuplexToQrom execDuplexAlign stepDuplex
  dsimp only
  congr 1
  rw [← keccakPerm25_kStateToPermState25,
      kStateToPermState25_xorRateLaneK (framed d alignPadTag).st ⟨d.pos, hwf⟩ alignPadTag]
  rfl

/-- **QROM Word-Duplex Squeeze Refinement (`execDuplexSqueezeBlock_refines_qromDuplex`):**
`execDuplexSqueezeBlock` refines `Aurora.Proof.QromDuplex.stepDuplex keccakPerm25 _ .squeeze`
and its `a00` lane equals `(squeezeDigest384 _ ⟨0, _⟩)`. -/
theorem execDuplexSqueezeBlock_refines_qromDuplex (d : ExecDuplex) (hwf : d.wf) :
    execDuplexToQrom (execDuplexSqueezeBlock d) (execDuplexSqueezeBlock_wf d) =
      (stepDuplex keccakPerm25 (execDuplexToQrom (framed d squeezePadTag) hwf) .squeeze).1 := by
  unfold execDuplexToQrom execDuplexSqueezeBlock stepDuplex
  dsimp only
  congr 1
  rw [← keccakPerm25_kStateToPermState25,
      kStateToPermState25_xorRateLaneK (framed d squeezePadTag).st ⟨d.pos, hwf⟩ squeezePadTag]
  rfl

/-- Verifier-shell sponge `List UInt64 → Nat → UInt64` directly plugging into
`Aurora.Core.Syntax.evalShellProg` and `Aurora.Target.TwoStratumReceiver.evalTwoStratum`. -/
@[expose] def keccakDuplexSponge (transcript : List UInt64) (cursor : Nat) : UInt64 :=
  let d0 := execDuplexAbsorbList execDuplexInit transcript
  let d1 := execDuplexAbsorbWord d0 (UInt64.ofNat cursor)
  (execDuplexSqueezeWord d1).1

/-! ## 3. Domain-Separated `keccakCompress256`, Flat `ExecMerkleTree256`, & `SteinerMultiproof256` -/

/-- Canonical all-zero 256-bit sentinel digest. -/
@[inline, expose] def zeroHash256 : Hash256 := ⟨0, 0, 0, 0⟩

/-- Domain-separated (`0x00`) leaf hash over an unboxed `Array UInt64` payload.
Absorbs `words` at rate 17, then XORs domain byte `0x00` + Keccak pad `0x01` (`0x0100`) and
closing bit `0x80` at byte 135 (`a16 ^^^ 0x8000000000000000`) before a single `keccakF1600`. -/
@[expose] def keccakLeafHash256 (words : Array UInt64) : Hash256 :=
  let d := execDuplexAbsorbWords execDuplexInit words
  let s1 := xorRateLaneK d.st d.pos 0x0000000000000100
  let s2 := { s1 with a16 := s1.a16 ^^^ 0x8000000000000000 }
  let out := keccakF1600 s2
  ⟨out.a00, out.a01, out.a02, out.a03⟩

/-- Domain-separated (`0x01`) 2-to-1 Merkle compression executing a single 1-block `keccakF1600`
over `left (32 B) || right (32 B) || 0x01 (domain) || 0x01 (Keccak pad) || 0x00* || 0x80`. -/
@[inline, expose] def keccakCompress256 (left right : Hash256) : Hash256 :=
  Aurora.Prelude.defaultCompress256 left right

/-- Cross-check: 1-block `keccakCompress256` equals `keccak256Bytes` on `left || right || 0x01`
and is domain-separated from `keccakLeafHash256` on the exact same 8 words. -/
theorem keccakCompress256_matches_bytes_and_domain_separated :
    let l : Hash256 := ⟨1, 2, 3, 4⟩
    let r : Hash256 := ⟨5, 6, 7, 8⟩
    keccakCompress256 l r =
      keccak256Bytes ((hash256ToBytes l ++ hash256ToBytes r).push 0x01) ∧
    keccakCompress256 l r ≠ keccakLeafHash256 #[1, 2, 3, 4, 5, 6, 7, 8] := by
  decide +kernel

/-- Flat 1-indexed binary heap Merkle tree (`nodes.size = 2 * 2^height`, root at `nodes[1]`,
leaf `i` at `nodes[2^height + i]`). -/
structure ExecMerkleTree256 where
  height : Nat
  nodes  : Array Hash256
  deriving DecidableEq, Repr, Inhabited

/-- Root digest of an `ExecMerkleTree256` (`nodes[1]`). -/
@[inline, expose] def ExecMerkleTree256.root (tree : ExecMerkleTree256) : Hash256 :=
  tree.nodes.getD 1 zeroHash256

/-- Top-level root accessor matching the Brick C-Prove API. -/
@[inline, expose] def merkleRoot (tree : ExecMerkleTree256) : Hash256 :=
  tree.root

/-- Fill internal heap nodes `p` from `k` down to `1`: `nodes[p] := keccakCompress256 nodes[2*p] nodes[2*p+1]`. -/
@[expose] def fillMerkleInternal : Nat → Array Hash256 → Array Hash256
  | 0, nodes => nodes
  | p + 1, nodes =>
    let idx := p + 1
    let left := nodes.getD (2 * idx) zeroHash256
    let right := nodes.getD (2 * idx + 1) zeroHash256
    let nodes' := nodes.setIfInBounds idx (keccakCompress256 left right)
    fillMerkleInternal p nodes'

/-- Copy `n` leaves into positions `n .. 2*n - 1` of a flat `2*n`-element heap array. -/
@[expose] def initMerkleNodesLoop (leaves : Array Hash256) (n i : Nat)
    (nodes : Array Hash256) : Array Hash256 :=
  if _ : i < n then
    initMerkleNodesLoop leaves n (i + 1) (nodes.push (leaves.getD i zeroHash256))
  else
    nodes
termination_by n - i

/-- Build a flat `Array Hash256` Merkle tree from `leaves` (`leaves.size = 2^h`). -/
@[expose] def buildMerkleTree256 (leaves : Array Hash256) : ExecMerkleTree256 :=
  if leaves.size == 0 then
    ⟨0, #[zeroHash256, zeroHash256]⟩
  else
    let h := Nat.log2 leaves.size
    let n := 2 ^ h
    let prefixArr := Array.replicate n zeroHash256
    let withLeaves := initMerkleNodesLoop leaves n 0 prefixArr
    let filled := fillMerkleInternal (n - 1) withLeaves
    ⟨h, filled⟩

/-- Extract `rem` Merkle sibling steps climbing from heap position `pos` to `pos / 2^rem`.
Follows `Syntax.lean`'s convention: `isRight = true` means sibling is on the RIGHT (`pos % 2 == 0`). -/
@[expose] def extractPathAux (nodes : Array Hash256) : Nat → Nat → List MerkleStep256
  | 0, _ => []
  | rem + 1, pos =>
    let isRight := (pos % 2 == 0)
    let sibPos := if isRight then pos + 1 else pos - 1
    { sibling := nodes.getD sibPos zeroHash256, isRight := isRight } ::
      extractPathAux nodes rem (pos / 2)

/-- Extract the binary Merkle authentication path for leaf `idx` from `tree`. -/
@[expose] def extractMerklePath256 (tree : ExecMerkleTree256) (idx : Nat) : List MerkleStep256 :=
  extractPathAux tree.nodes tree.height (2 ^ tree.height + idx)

/-! ### Proof of `extractMerklePath256_verifies` -/

private theorem array_getD_eq_getElem (a : Array Hash256) (i : Nat) (h : i < a.size) :
    a.getD i zeroHash256 = a[i] := by
  simp [Array.getD, h]

private theorem array_setIfInBounds_size (a : Array Hash256) (i : Nat) (v : Hash256) :
    (a.setIfInBounds i v).size = a.size := by
  simp [Array.size_setIfInBounds]

private theorem array_getD_setIfInBounds_self (a : Array Hash256) (i : Nat) (v : Hash256)
    (hi : i < a.size) :
    (a.setIfInBounds i v).getD i zeroHash256 = v := by
  have hSize : i < (a.setIfInBounds i v).size := by rw [array_setIfInBounds_size]; exact hi
  rw [array_getD_eq_getElem _ _ hSize, Array.getElem_setIfInBounds_self]

private theorem array_getD_setIfInBounds_ne (a : Array Hash256) (i j : Nat) (v : Hash256)
    (hNe : i ≠ j) :
    (a.setIfInBounds i v).getD j zeroHash256 = a.getD j zeroHash256 := by
  by_cases hj : j < a.size
  · have hj' : j < (a.setIfInBounds i v).size := by rw [array_setIfInBounds_size]; exact hj
    rw [array_getD_eq_getElem _ _ hj', array_getD_eq_getElem _ _ hj,
        Array.getElem_setIfInBounds_ne hj hNe]
  · have hj' : ¬ (j < (a.setIfInBounds i v).size) := by rw [array_setIfInBounds_size]; exact hj
    simp [Array.getD, hj, hj']

private theorem initMerkleNodesLoop_size (leaves : Array Hash256) (n : Nat) :
    ∀ (i : Nat) (acc : Array Hash256), i ≤ n →
    (initMerkleNodesLoop leaves n i acc).size = acc.size + (n - i) := by
  intro i acc hi
  unfold initMerkleNodesLoop
  split
  · rename_i hlt
    have ih := initMerkleNodesLoop_size leaves n (i + 1) (acc.push (leaves.getD i zeroHash256)) (by omega)
    rw [ih, Array.size_push]
    omega
  · omega
termination_by i => n - i

private theorem initMerkleNodesLoop_getD (leaves : Array Hash256) (n : Nat) :
    ∀ (i : Nat) (acc : Array Hash256), i ≤ n →
    (∀ j : Nat, j < i → acc.getD (n + j) zeroHash256 = leaves.getD j zeroHash256) →
    acc.size = n + i →
    ∀ j : Nat, j < n →
      (initMerkleNodesLoop leaves n i acc).getD (n + j) zeroHash256 = leaves.getD j zeroHash256 := by
  intro i acc hi hPrev hSize j hj
  unfold initMerkleNodesLoop
  split
  · rename_i hlt
    apply initMerkleNodesLoop_getD leaves n (i + 1) (acc.push (leaves.getD i zeroHash256)) (by omega)
    · intro k hk
      by_cases hki : k = i
      · subst hki
        have hLt : n + k < (acc.push (leaves.getD k zeroHash256)).size := by
          rw [Array.size_push]; omega
        rw [array_getD_eq_getElem _ _ hLt]
        simp [Array.getElem_push, hSize]
      · have hLtOld : n + k < acc.size := by omega
        have hLtNew : n + k < (acc.push (leaves.getD i zeroHash256)).size := by
          rw [Array.size_push]; omega
        rw [array_getD_eq_getElem _ _ hLtNew, Array.getElem_push_lt hLtOld,
            ← array_getD_eq_getElem _ _ hLtOld]
        exact hPrev k (by omega)
    · rw [Array.size_push]; omega
    · exact hj
  · exact hPrev j (by omega)
termination_by i => n - i

private theorem fillMerkleInternal_size :
    ∀ (k : Nat) (nodes : Array Hash256),
    (fillMerkleInternal k nodes).size = nodes.size
  | 0, _ => rfl
  | p + 1, nodes => by
    unfold fillMerkleInternal
    dsimp only
    rw [fillMerkleInternal_size p, array_setIfInBounds_size]

private theorem fillMerkleInternal_gt_unchanged :
    ∀ (k : Nat) (nodes : Array Hash256) (j : Nat), k < j →
    (fillMerkleInternal k nodes).getD j zeroHash256 = nodes.getD j zeroHash256
  | 0, _, _, _ => rfl
  | p + 1, nodes, j, hkj => by
    unfold fillMerkleInternal
    dsimp only
    rw [fillMerkleInternal_gt_unchanged p _ j (by omega),
        array_getD_setIfInBounds_ne _ (p + 1) j _ (by omega)]

private theorem fillMerkleInternal_inv :
    ∀ (k : Nat) (nodes : Array Hash256),
    k < nodes.size →
    ∀ p : Nat, 1 ≤ p → p ≤ k →
      (fillMerkleInternal k nodes).getD p zeroHash256 =
        keccakCompress256
          ((fillMerkleInternal k nodes).getD (2 * p) zeroHash256)
          ((fillMerkleInternal k nodes).getD (2 * p + 1) zeroHash256)
  | 0, _, _, p, h1, h2 => by omega
  | k + 1, nodes, hkLt, p, hp1, hpk => by
    unfold fillMerkleInternal
    dsimp only
    let idx := k + 1
    let v := keccakCompress256 (nodes.getD (2 * idx) zeroHash256) (nodes.getD (2 * idx + 1) zeroHash256)
    let nodes' := nodes.setIfInBounds idx v
    by_cases hEq : p = idx
    · subst hEq
      have hLeft : (fillMerkleInternal k nodes').getD (2 * idx) zeroHash256 =
          nodes.getD (2 * idx) zeroHash256 := by
        rw [fillMerkleInternal_gt_unchanged k nodes' (2 * idx) (by omega),
            array_getD_setIfInBounds_ne nodes idx (2 * idx) v (by omega)]
      have hRight : (fillMerkleInternal k nodes').getD (2 * idx + 1) zeroHash256 =
          nodes.getD (2 * idx + 1) zeroHash256 := by
        rw [fillMerkleInternal_gt_unchanged k nodes' (2 * idx + 1) (by omega),
            array_getD_setIfInBounds_ne nodes idx (2 * idx + 1) v (by omega)]
      rw [fillMerkleInternal_gt_unchanged k nodes' idx (by omega),
          array_getD_setIfInBounds_self nodes idx v hkLt, hLeft, hRight]
    · have hk' : k < nodes'.size := by rw [array_setIfInBounds_size]; omega
      exact fillMerkleInternal_inv k nodes' hk' p hp1 (by omega)

private theorem computeMerkleRoot256_extractPathAux (nodes : Array Hash256) (n : Nat)
    (hHeap : ∀ p : Nat, 1 ≤ p → p < n →
      nodes.getD p zeroHash256 =
        keccakCompress256 (nodes.getD (2 * p) zeroHash256) (nodes.getD (2 * p + 1) zeroHash256)) :
    ∀ (rem pos : Nat), 2 ^ rem ≤ pos → pos < 2 * n →
      computeMerkleRoot256 keccakCompress256 (nodes.getD pos zeroHash256)
        (extractPathAux nodes rem pos) =
      nodes.getD (pos / 2 ^ rem) zeroHash256
  | 0, pos, _, _ => by
    simp [extractPathAux, computeMerkleRoot256, Aurora.Prelude.computeMerkleRoot]
  | rem + 1, pos, hGe, hLt => by
    unfold extractPathAux computeMerkleRoot256 Aurora.Prelude.computeMerkleRoot
    dsimp only
    have hPowPos : 0 < 2 ^ rem := Nat.two_pow_pos rem
    have hParGe1 : 1 ≤ pos / 2 := by
      have : 2 * 2 ^ rem ≤ pos := by
        calc 2 * 2 ^ rem = 2 ^ (rem + 1) := by rw [Nat.pow_succ]; omega
          _ ≤ pos := hGe
      omega
    have hParLt : pos / 2 < n := by omega
    have hParEq := hHeap (pos / 2) hParGe1 hParLt
    have parent :
        (if (pos % 2 == 0) = true then
          keccakCompress256 (nodes.getD pos zeroHash256)
            (nodes.getD (if (pos % 2 == 0) = true then pos+1 else pos-1) zeroHash256)
        else keccakCompress256
          (nodes.getD (if (pos % 2 == 0) = true then pos+1 else pos-1) zeroHash256)
          (nodes.getD pos zeroHash256)) = nodes.getD (pos / 2) zeroHash256 := by
      rw [hParEq]
      split <;> rename_i hc
      · have e := beq_iff_eq.mp hc
        rw [show 2 * (pos / 2) = pos by omega]
      · have e : pos % 2 ≠ 0 := fun he => hc (beq_iff_eq.mpr he)
        rw [show 2 * (pos / 2) + 1 = pos by omega, show 2 * (pos / 2) = pos - 1 by omega]
    rw [parent]
    have hRecGe : 2 ^ rem ≤ pos / 2 := by
      have : 2 * 2 ^ rem ≤ pos := by
        calc 2 * 2 ^ rem = 2 ^ (rem + 1) := by rw [Nat.pow_succ]; omega
          _ ≤ pos := hGe
      omega
    have hRecLt : pos / 2 < 2 * n := by omega
    rw [← show computeMerkleRoot256 keccakCompress256 = Aurora.Prelude.computeMerkleRoot Aurora.Prelude.MerkleStep256.isRight Aurora.Prelude.MerkleStep256.sibling keccakCompress256 by rfl,
        computeMerkleRoot256_extractPathAux nodes n hHeap rem (pos / 2) hRecGe hRecLt,
        Nat.div_div_eq_div_mul, Nat.mul_comm 2 (2 ^ rem), ← Nat.pow_succ]

private theorem log2_two_pow (h : Nat) : Nat.log2 (2 ^ h) = h := by
  exact Nat.log2_two_pow

/-- **Flat Merkle Path Verification Soundness (`extractMerklePath256_verifies`):**
For any power-of-two `leaves` (`leaves.size = 2 ^ h`) and any `idx < leaves.size`, the path
extracted from `buildMerkleTree256 leaves` verifies against `(buildMerkleTree256 leaves).root`
under `Aurora.Core.Syntax.verifyMerklePath256 keccakCompress256`. -/
theorem extractMerklePath256_verifies (leaves : Array Hash256) (h idx : Nat)
    (hSize : leaves.size = 2 ^ h) (hIdx : idx < leaves.size) :
    verifyMerklePath256 keccakCompress256 leaves[idx]
      (buildMerkleTree256 leaves).root
      (extractMerklePath256 (buildMerkleTree256 leaves) idx) = true := by
  have hPowPos : 0 < 2 ^ h := Nat.two_pow_pos h
  have hNe0 : (leaves.size == 0) = false := by
    cases hb : (leaves.size == 0)
    · rfl
    · exfalso; have := beq_iff_eq.mp hb; omega
  unfold buildMerkleTree256
  rw [hNe0]
  simp only [Bool.false_eq_true, ↓reduceIte, hSize, log2_two_pow]
  let n := 2 ^ h
  let withLeaves := initMerkleNodesLoop leaves n 0 (Array.replicate n zeroHash256)
  let filled := fillMerkleInternal (n - 1) withLeaves
  have hWithSize : withLeaves.size = 2 * n := by
    have hs := initMerkleNodesLoop_size leaves n 0 (Array.replicate n zeroHash256) (Nat.zero_le n)
    rw [Array.size_replicate] at hs
    unfold withLeaves
    omega
  have hFilledSize : filled.size = 2 * n := by
    rw [fillMerkleInternal_size, hWithSize]
  have hLeafEq : filled.getD (n + idx) zeroHash256 = leaves[idx] := by
    have hUnch := fillMerkleInternal_gt_unchanged (n - 1) withLeaves (n + idx) (by omega)
    have hInit := initMerkleNodesLoop_getD leaves n 0 (Array.replicate n zeroHash256)
      (Nat.zero_le n) (fun _ hk => by omega) (by rw [Array.size_replicate]; omega) idx (by omega)
    rw [hUnch, hInit, array_getD_eq_getElem leaves idx hIdx]
  have hHeap : ∀ p : Nat, 1 ≤ p → p < n →
      filled.getD p zeroHash256 =
        keccakCompress256 (filled.getD (2 * p) zeroHash256) (filled.getD (2 * p + 1) zeroHash256) := by
    intro p hp1 hpn
    exact fillMerkleInternal_inv (n - 1) withLeaves (by omega) p hp1 (by omega)
  unfold verifyMerklePath256 Aurora.Prelude.verifyMerklePath extractMerklePath256 ExecMerkleTree256.root
  rw [← hLeafEq]
  have hComp := computeMerkleRoot256_extractPathAux filled n hHeap h (n + idx)
    (by omega) (by omega)
  have hDiv1 : (n + idx) / 2 ^ h = 1 := by
    rw [Nat.add_comm, Nat.add_div_right idx (show 0 < n from hPowPos), Nat.div_eq_of_lt (by omega)]
  rw [hDiv1] at hComp
  exact beq_iff_eq.mpr hComp

/-! ## 4. Compact Steiner-Deduplicated Merkle Multiproof (`SteinerMultiproof256`) -/

/-- Compact multi-query Merkle multiproof deduplicating shared ancestor siblings across sorted
distinct leaf indices (Steiner tree pruning). -/
structure SteinerMultiproof256 where
  height    : Nat
  indices   : Array Nat
  auxHashes : Array Hash256
  deriving DecidableEq, Repr, Inhabited

/-- Single bottom-up Steiner scan across sorted active node positions `layer`:
- Pairs of adjacent siblings `(2p, 2p+1)` merge into `p` with `0` auxiliary hashes;
- Unpaired active nodes emit their sibling `nodes[sib]` into `aux` and emit parent `p`. -/
@[expose] def steinerPackLayerLoop (nodes : Array Hash256) (layer : Array Nat) (k : Nat)
    (nextLayer : Array Nat) (aux : Array Hash256) : Array Nat × Array Hash256 :=
  if h : k < layer.size then
    let p := layer[k]
    let par := p / 2
    if hPair : p % 2 == 0 && k + 1 < layer.size && layer.getD (k + 1) 0 == p + 1 then
      steinerPackLayerLoop nodes layer (k + 2) (nextLayer.push par) aux
    else
      let sib := if p % 2 == 0 then p + 1 else p - 1
      steinerPackLayerLoop nodes layer (k + 1) (nextLayer.push par)
        (aux.push (nodes.getD sib zeroHash256))
  else
    (nextLayer, aux)
termination_by layer.size - k

@[expose] def steinerPackLevels (nodes : Array Hash256) :
    Nat → Array Nat → Array Hash256 → Array Hash256
  | 0, _, aux => aux
  | rem + 1, layer, aux =>
    let (nextLayer, aux') :=
      steinerPackLayerLoop nodes layer 0 (Array.emptyWithCapacity layer.size) aux
    steinerPackLevels nodes rem nextLayer aux'

/-- Pack a Steiner-deduplicated Merkle multiproof for strictly sorted distinct `indices`. -/
@[expose] def packMultiproof256 (tree : ExecMerkleTree256) (sortedUniqueIndices : Array Nat) :
    SteinerMultiproof256 :=
  let base := 2 ^ tree.height
  let layer0 := sortedUniqueIndices.map (fun idx => base + idx)
  let aux := steinerPackLevels tree.nodes tree.height layer0 #[]
  ⟨tree.height, sortedUniqueIndices, aux⟩

/-- Single bottom-up Steiner verification step consuming `auxHashes` starting at cursor `auxIdx`. -/
@[expose] def steinerVerifyLayerLoop (H : Hash256 → Hash256 → Hash256)
    (layer : Array (Nat × Hash256)) (auxHashes : Array Hash256)
    (k auxIdx : Nat) (nextLayer : Array (Nat × Hash256)) :
    Option (Array (Nat × Hash256) × Nat) :=
  if h : k < layer.size then
    let (p, hCur) := layer[k]
    let par := p / 2
    if hPair : p % 2 == 0 && k + 1 < layer.size then
      let (pNext, hNext) := layer.getD (k + 1) (0, zeroHash256)
      if pNext == p + 1 then
        steinerVerifyLayerLoop H layer auxHashes (k + 2) auxIdx
          (nextLayer.push (par, H hCur hNext))
      else
        if hAux : auxIdx < auxHashes.size then
          let sibHash := auxHashes[auxIdx]
          steinerVerifyLayerLoop H layer auxHashes (k + 1) (auxIdx + 1)
            (nextLayer.push (par, H hCur sibHash))
        else none
    else
      if hAux : auxIdx < auxHashes.size then
        let sibHash := auxHashes[auxIdx]
        let combined := if p % 2 == 0 then H hCur sibHash else H sibHash hCur
        steinerVerifyLayerLoop H layer auxHashes (k + 1) (auxIdx + 1)
          (nextLayer.push (par, combined))
      else none
  else
    some (nextLayer, auxIdx)
termination_by layer.size - k

@[expose] def steinerVerifyLevels (H : Hash256 → Hash256 → Hash256) (auxHashes : Array Hash256) :
    Nat → Array (Nat × Hash256) → Nat → Option (Array (Nat × Hash256) × Nat)
  | 0, layer, auxIdx => some (layer, auxIdx)
  | rem + 1, layer, auxIdx =>
    match steinerVerifyLayerLoop H layer auxHashes 0 auxIdx (Array.emptyWithCapacity layer.size) with
    | none => none
    | some (nextLayer, auxIdx') => steinerVerifyLevels H auxHashes rem nextLayer auxIdx'

@[expose] def steinerZipLeavesLoop (base : Nat) (indices : Array Nat) (leafHashes : Array Hash256)
    (n i : Nat) (acc : Array (Nat × Hash256)) : Array (Nat × Hash256) :=
  if _ : i < n then
    steinerZipLeavesLoop base indices leafHashes n (i + 1)
      (acc.push (base + indices.getD i 0, leafHashes.getD i zeroHash256))
  else acc
termination_by n - i

/-- Verify a `SteinerMultiproof256` against `root` and `leafHashes` (parallel to `mp.indices`). -/
@[expose] def verifySteinerFrontier (H : Hash256 → Hash256 → Hash256)
    (root : Hash256) (leafHashes : Array Hash256) (mp : SteinerMultiproof256) : Bool :=
  if mp.indices.size != leafHashes.size || mp.indices.size == 0 then
    false
  else
    let base := 2 ^ mp.height
    let layer0 := steinerZipLeavesLoop base mp.indices leafHashes mp.indices.size 0
      (Array.emptyWithCapacity mp.indices.size)
    match steinerVerifyLevels H mp.auxHashes mp.height layer0 0 with
    | none => false
    | some (topLayer, used) =>
      used == mp.auxHashes.size &&
      topLayer.size == 1 &&
      (topLayer.getD 0 (0, zeroHash256)).1 == 1 &&
      (topLayer.getD 0 (0, zeroHash256)).2 == root

/-- Record every level's `(pos, hash)` plus every consumed auxiliary sibling `(sibPos, sibHash)`
during Steiner reconstruction so individual `List MerkleStep256` paths can be unpacked. -/
@[expose] def steinerUnpackLayerLoop (H : Hash256 → Hash256 → Hash256)
    (layer : Array (Nat × Hash256)) (auxHashes : Array Hash256)
    (k auxIdx : Nat) (nextLayer allNodes : Array (Nat × Hash256)) :
    Option (Array (Nat × Hash256) × Nat × Array (Nat × Hash256)) :=
  if h : k < layer.size then
    let (p, hCur) := layer[k]
    let par := p / 2
    let allNodes := allNodes.push (p, hCur)
    if p % 2 == 0 && k + 1 < layer.size then
      let (pNext, hNext) := layer.getD (k + 1) (0, zeroHash256)
      if pNext == p + 1 then
        let allNodes := allNodes.push (pNext, hNext)
        steinerUnpackLayerLoop H layer auxHashes (k + 2) auxIdx
          (nextLayer.push (par, H hCur hNext)) allNodes
      else
        if hAux : auxIdx < auxHashes.size then
          let sibHash := auxHashes[auxIdx]
          let allNodes := allNodes.push (p + 1, sibHash)
          steinerUnpackLayerLoop H layer auxHashes (k + 1) (auxIdx + 1)
            (nextLayer.push (par, H hCur sibHash)) allNodes
        else none
    else
      if hAux : auxIdx < auxHashes.size then
        let sibHash := auxHashes[auxIdx]
        let sibPos := if p % 2 == 0 then p + 1 else p - 1
        let combined := if p % 2 == 0 then H hCur sibHash else H sibHash hCur
        let allNodes := allNodes.push (sibPos, sibHash)
        steinerUnpackLayerLoop H layer auxHashes (k + 1) (auxIdx + 1)
          (nextLayer.push (par, combined)) allNodes
      else none
  else
    some (nextLayer, auxIdx, allNodes)
termination_by layer.size - k

@[expose] def steinerUnpackLevels (H : Hash256 → Hash256 → Hash256) (auxHashes : Array Hash256) :
    Nat → Array (Nat × Hash256) → Nat → Array (Nat × Hash256) → Option (Array (Nat × Hash256))
  | 0, layer, _, allNodes =>
    some (layer.foldl (fun acc x => acc.push x) allNodes)
  | rem + 1, layer, auxIdx, allNodes =>
    match steinerUnpackLayerLoop H layer auxHashes 0 auxIdx
        (Array.emptyWithCapacity layer.size) allNodes with
    | none => none
    | some (nextLayer, auxIdx', allNodes') =>
      steinerUnpackLevels H auxHashes rem nextLayer auxIdx' allNodes'

@[expose] def lookupNodeHashLoop (allNodes : Array (Nat × Hash256)) (target i : Nat) : Hash256 :=
  if h : i < allNodes.size then
    let entry := allNodes[i]
    if entry.1 == target then entry.2 else lookupNodeHashLoop allNodes target (i + 1)
  else zeroHash256
termination_by allNodes.size - i

@[inline, expose] def lookupNodeHash (allNodes : Array (Nat × Hash256)) (target : Nat) : Hash256 :=
  lookupNodeHashLoop allNodes target 0

@[expose] def reconstructPathFromNodes (allNodes : Array (Nat × Hash256)) :
    Nat → Nat → List MerkleStep256
  | 0, _ => []
  | rem + 1, pos =>
    let isRight := (pos % 2 == 0)
    let sibPos := if isRight then pos + 1 else pos - 1
    { sibling := lookupNodeHash allNodes sibPos, isRight := isRight } ::
      reconstructPathFromNodes allNodes rem (pos / 2)

/-- Unpack a `SteinerMultiproof256` into individual `List MerkleStep256` authentication paths
compatible with `Aurora.Core.Syntax.verifyMerklePath256`. -/
@[expose] def unpackMultiproof256 (H : Hash256 → Hash256 → Hash256)
    (leafHashes : Array Hash256) (mp : SteinerMultiproof256) : Array (List MerkleStep256) :=
  if mp.indices.size != leafHashes.size || mp.indices.size == 0 then
    #[]
  else
    let base := 2 ^ mp.height
    let layer0 := steinerZipLeavesLoop base mp.indices leafHashes mp.indices.size 0
      (Array.emptyWithCapacity mp.indices.size)
    match steinerUnpackLevels H mp.auxHashes mp.height layer0 0 #[] with
    | none => #[]
    | some allNodes =>
      mp.indices.map (fun idx => reconstructPathFromNodes allNodes mp.height (base + idx))

/-- Directions are fixed by the heap position and height, independent of hashes. -/
@[expose] def heapDirections : Nat → Nat → List Bool
  | 0, _ => []
  | h+1, p => (p % 2 == 0) :: heapDirections h (p / 2)

private theorem extractDirections (nodes : Array Hash256) (h p : Nat) :
    (extractPathAux nodes h p).map Aurora.Prelude.MerkleStep256.isRight = heapDirections h p := by
  induction h generalizing p with
  | zero => rfl
  | succ h ih => simp only [extractPathAux, List.map, heapDirections, ih]

/-- Verify the consumed frontier and authenticate each path returned to the caller. -/
@[expose] def verifySteinerMultiproof256 (H : Hash256 → Hash256 → Hash256)
    (root : Hash256) (leafHashes : Array Hash256) (mp : SteinerMultiproof256) : Bool :=
  mp.height ≤ 64 && verifySteinerFrontier H root leafHashes mp &&
    let paths := unpackMultiproof256 H leafHashes mp
    (List.range mp.indices.size).all fun j =>
      let idx := mp.indices.getD j 0
      let path := paths.getD j []
      j < leafHashes.size && idx < 2 ^ mp.height &&
      path.map Aurora.Prelude.MerkleStep256.isRight == heapDirections mp.height (2 ^ mp.height + idx) &&
      verifyMerklePath256 H (leafHashes.getD j zeroHash256) root path

theorem verifySteinerMultiproof256_sound (H : Hash256 → Hash256 → Hash256)
    (root : Hash256) (leaves : Array Hash256) (mp : SteinerMultiproof256)
    (ok : verifySteinerMultiproof256 H root leaves mp = true) (j : Nat) (hj : j < mp.indices.size) :
    let idx := mp.indices.getD j 0
    let path := (unpackMultiproof256 H leaves mp).getD j []
    j < leaves.size ∧ idx < 2 ^ mp.height ∧
      path.map Aurora.Prelude.MerkleStep256.isRight = heapDirections mp.height (2 ^ mp.height + idx) ∧
      verifyMerklePath256 H (leaves.getD j zeroHash256) root path = true := by
  unfold verifySteinerMultiproof256 at ok
  rw [Bool.and_eq_true] at ok
  have hs := List.all_eq_true.mp ok.2 j (List.mem_range.mpr hj)
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hs
  exact ⟨hs.1.1.1, hs.1.1.2, hs.1.2, hs.2⟩

theorem verifySteinerMultiproof256_binding (treeLeaves leaves : Array Hash256)
    (mp : SteinerMultiproof256) (sz : treeLeaves.size = 2 ^ mp.height)
    (ok : verifySteinerMultiproof256 keccakCompress256
      (buildMerkleTree256 treeLeaves).root leaves mp = true)
    (j : Nat) (hj : j < mp.indices.size) :
    leaves.getD j zeroHash256 = treeLeaves.getD (mp.indices.getD j 0) zeroHash256 ∨
      Aurora.Prelude.Hash256Collision keccakCompress256 := by
  obtain ⟨_, hi, dirs, valid⟩ := verifySteinerMultiproof256_sound _ _ _ _ ok j hj
  have lt : mp.indices.getD j 0 < treeLeaves.size := sz.symm ▸ hi
  rw [array_getD_eq_getElem treeLeaves _ lt]
  refine Aurora.Prelude.verifyMerklePath256_binding _ _ _ _ _ _ ?_ valid
    (extractMerklePath256_verifies treeLeaves mp.height _ sz lt)
  have height : (buildMerkleTree256 treeLeaves).height = mp.height := by
    have nz : treeLeaves.size ≠ 0 := by omega
    simp [buildMerkleTree256, nz, sz, log2_two_pow, Nat.ne_of_gt (Nat.two_pow_pos mp.height)]
  rw [dirs, extractMerklePath256, extractDirections, height]

open Aurora.Prelude (Digest384 MerkleStep384 verifyMerklePath384 Digest384Collision)

/-- Keccak-384 uses thirteen rate lanes and pad10*1. -/
@[expose] def absorb384 (msg : ByteArray) : Nat → Nat → KState → KState
  | 0, off, s =>
    let n := msg.size - off
    let tail := absorbTailBytesLoop msg off 0 n s
    let padded := xorRateLaneK tail (n / 8) (1 <<< UInt64.ofNat (8 * (n % 8)))
    keccakF1600 (xorRateLaneK padded 12 0x8000000000000000)
  | k+1, off, s =>
    absorb384 msg k (off+104) (keccakF1600 (absorbTailBytesLoop msg off 0 104 s))

@[expose] def keccak384Bytes (msg : ByteArray) : Digest384 :=
  let s := absorb384 msg (msg.size / 104) 0 zeroKState
  ⟨s.a00, s.a01, s.a02, s.a03, s.a04, s.a05⟩

abbrev keccakCompress384 := Aurora.Prelude.defaultCompress384

structure ExecMerkleTree384 where
  height : Nat
  leaves : Array Digest384

@[expose] def buildMerkleTree384 (leaves : Array Digest384) : ExecMerkleTree384 :=
  ⟨Nat.log2 leaves.size, leaves⟩

@[expose] def parent384 (level : Nat → Digest384) (i : Nat) : Digest384 :=
  keccakCompress384 (level (2*i)) (level (2*i+1))

@[expose] def root384 : Nat → (Nat → Digest384) → Digest384
  | 0, level => level 0
  | h+1, level => root384 h (parent384 level)

@[expose] def ExecMerkleTree384.root (t : ExecMerkleTree384) : Digest384 :=
  root384 t.height (fun i => t.leaves.getD i default)

@[expose] def path384 : Nat → (Nat → Digest384) → Nat → List MerkleStep384
  | 0, _, _ => []
  | h+1, level, i =>
    (if i % 2 = 0 then MerkleStep384.mk (level (i+1)) true
     else MerkleStep384.mk (level (i-1)) false) :: path384 h (parent384 level) (i/2)

@[expose] def extractMerklePath384 (t : ExecMerkleTree384) (i : Nat) : List MerkleStep384 :=
  path384 t.height (fun j => t.leaves.getD j default) i

private theorem root384_path (h : Nat) (level : Nat → Digest384) (i : Nat) (hi : i < 2^h) :
    Aurora.Prelude.computeMerkleRoot384 keccakCompress384 (level i) (path384 h level i) =
      root384 h level := by
  induction h generalizing level i with
  | zero =>
    have : i = 0 := by omega
    subst i; rfl
  | succ h ih =>
    rw [Nat.pow_succ] at hi
    rw [root384, ← ih (parent384 level) (i/2) (by omega), path384]
    by_cases even : i % 2 = 0
    · rw [ite_eq_left even, show parent384 level (i/2) = keccakCompress384 (level i) (level (i+1)) from
        by unfold parent384; rw [show 2*(i/2) = i by omega]]
      rfl
    · rw [ite_eq_right even, show parent384 level (i/2) = keccakCompress384 (level (i-1)) (level i) from
        by unfold parent384; rw [show 2*(i/2)+1 = i by omega, show 2*(i/2) = i-1 by omega]]
      rfl

theorem extractMerklePath384_verifies (leaves : Array Digest384) (h i : Nat)
    (sz : leaves.size = 2^h) (hi : i < leaves.size) :
    verifyMerklePath384 keccakCompress384 leaves[i] (buildMerkleTree384 leaves).root
      (extractMerklePath384 (buildMerkleTree384 leaves) i) = true := by
  apply (Aurora.Prelude.digest384Eq_eq_true_iff _ _).mpr
  have he := root384_path h (fun j => leaves.getD j default) i (by omega)
  have hg : leaves.getD i default = leaves[i] := by simp [Array.getD, hi]
  rw [hg] at he
  simp only [buildMerkleTree384, ExecMerkleTree384.root, extractMerklePath384, sz, log2_two_pow]
  exact he

theorem verifyPath384_binding (a b root : Digest384) (p q : List MerkleStep384)
    (dirs : p.map MerkleStep384.isRight = q.map MerkleStep384.isRight)
    (ha : verifyMerklePath384 keccakCompress384 a root p = true)
    (hb : verifyMerklePath384 keccakCompress384 b root q = true) :
    a = b ∨ Digest384Collision keccakCompress384 :=
  Aurora.Prelude.verifyMerklePath384_binding _ _ _ _ _ _ dirs ha hb

/-! ### Exact Steiner Sibling-Deduplication Accounting & Bound (`MergedFrame` Law) -/

/-- Exact conservation identity for one Steiner scan layer:
`(emittedAux) + (consumedNodes) = 2 * (producedParents)` and `producedParents ≤ consumedNodes`. -/
theorem steinerPackLayerLoop_balance (nodes : Array Hash256) (layer : Array Nat) :
    ∀ (k : Nat) (nextLayer : Array Nat) (aux : Array Hash256), k ≤ layer.size →
    let res := steinerPackLayerLoop nodes layer k nextLayer aux
    (res.2.size - aux.size) + (layer.size - k) = 2 * (res.1.size - nextLayer.size) ∧
    aux.size ≤ res.2.size ∧
    nextLayer.size ≤ res.1.size ∧
    (res.1.size - nextLayer.size) ≤ (layer.size - k) := by
  intro k nextLayer aux hk
  unfold steinerPackLayerLoop
  split
  · rename_i hlt
    dsimp only
    split
    · rename_i hPair
      have hK2 : k + 2 ≤ layer.size := by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hPair
        omega
      have ih := steinerPackLayerLoop_balance nodes layer (k + 2)
        (nextLayer.push (layer[k] / 2)) aux hK2
      dsimp only at ih ⊢
      rw [Array.size_push] at ih
      omega
    · have ih := steinerPackLayerLoop_balance nodes layer (k + 1)
        (nextLayer.push (layer[k] / 2))
        (aux.push (nodes.getD (if (layer[k] % 2 == 0) = true then layer[k] + 1 else layer[k] - 1) zeroHash256))
        (by omega)
      dsimp only at ih ⊢
      rw [Array.size_push, Array.size_push] at ih
      omega
  · dsimp only; omega
termination_by k => layer.size - k

/-- Sharp Steiner multiproof maximum sibling count for height `h`, `q` distinct queries, and
split depth `k ≤ h` (`MergedFrame.maximum`: $2^k - q + (h - k) \cdot q$). -/
@[expose] def steinerMaxSiblings (h q k : Nat) : Nat :=
  2 ^ k - q + (h - k) * q

/-- Helper: trace of active-layer sizes generated by `steinerPackLevels`. -/
private theorem steinerPackLevels_aux_le_layer_cap (nodes : Array Hash256) :
    ∀ (rem : Nat) (layer : Array Nat) (aux : Array Hash256),
    (∀ i : Nat, i < layer.size → 2 ^ rem ≤ layer[i]! ∧ layer[i]! < 2 ^ (rem + 1)) →
    (∀ i j : Nat, i < j → j < layer.size → layer[i]! < layer[j]!) →
    ∀ k : Nat, k ≤ rem →
      (steinerPackLevels nodes rem layer aux).size - aux.size + layer.size ≤
        2 ^ k + (rem - k) * layer.size ∧
      aux.size ≤ (steinerPackLevels nodes rem layer aux).size := by
  intro rem
  induction rem with
  | zero =>
    intro layer aux hRange hStrict k hk
    have hk0 : k = 0 := by omega
    subst hk0
    unfold steinerPackLevels
    have hSizeLe1 : layer.size ≤ 1 := by
      apply Classical.byContradiction
      intro hGt
      have h0 : 0 < layer.size := by omega
      have h1 : 1 < layer.size := by omega
      have hb0 := hRange 0 h0
      have hb1 := hRange 1 h1
      have hlt := hStrict 0 1 (by decide) h1
      omega
    omega
  | succ r ih =>
    intro layer aux hRange hStrict k hk
    unfold steinerPackLevels
    dsimp only
    let step := steinerPackLayerLoop nodes layer 0 (Array.emptyWithCapacity layer.size) aux
    have hBal := steinerPackLayerLoop_balance nodes layer 0 (Array.emptyWithCapacity layer.size) aux (Nat.zero_le _)
    have hEmp : (Array.emptyWithCapacity layer.size : Array Nat).size = 0 := by
      rfl
    simp only [hEmp, Nat.sub_zero] at hBal
    -- Next-layer range and strict monotonicity invariants
    let rec hStepProps (idx : Nat) (nxt : Array Nat) (ax : Array Hash256) : idx ≤ layer.size →
        (∀ i : Nat, i < nxt.size → 2 ^ r ≤ nxt[i]! ∧ nxt[i]! < 2 ^ (r + 1)) →
        (∀ i j : Nat, i < j → j < nxt.size → nxt[i]! < nxt[j]!) →
        (∀ i : Nat, i < nxt.size → ∀ j : Nat, idx ≤ j → j < layer.size → nxt[i]! < layer[j]! / 2) →
        let out := (steinerPackLayerLoop nodes layer idx nxt ax).1
        (∀ i : Nat, i < out.size → 2 ^ r ≤ out[i]! ∧ out[i]! < 2 ^ (r + 1)) ∧
        (∀ i j : Nat, i < j → j < out.size → out[i]! < out[j]!) := by
      intro hIdx hNR hNS hNLt
      unfold steinerPackLayerLoop
      split
      · rename_i hlt
        dsimp only
        have hCurB := hRange idx hlt
        have hCurEq : layer[idx]! = layer[idx] := by simp [hlt]
        have hParB : 2 ^ r ≤ layer[idx] / 2 ∧ layer[idx] / 2 < 2 ^ (r + 1) := by
          rw [hCurEq] at hCurB
          have h1 : 2 ^ (r + 1) = 2 * 2 ^ r := by rw [Nat.pow_succ]; omega
          have h2 : 2 ^ (r + 2) = 2 * 2 ^ (r + 1) := by rw [Nat.pow_succ]; omega
          omega
        have hPushRange : ∀ i : Nat, i < (nxt.push (layer[idx] / 2)).size →
            2 ^ r ≤ (nxt.push (layer[idx] / 2))[i]! ∧ (nxt.push (layer[idx] / 2))[i]! < 2 ^ (r + 1) := by
          intro i hi
          rw [Array.size_push] at hi
          have hGet : (nxt.push (layer[idx] / 2))[i]! = (nxt.push (layer[idx] / 2))[i]'(by rw [Array.size_push]; exact hi) := by
            simp [Array.size_push, hi]
          rw [hGet]
          by_cases hEq : i = nxt.size
          · subst hEq; simp [Array.getElem_push, hParB]
          · have hOld : i < nxt.size := by omega
            rw [Array.getElem_push_lt hOld]
            have hGetOld : nxt[i]! = nxt[i] := by simp [hOld]
            rw [← hGetOld]; exact hNR i hOld
        have hPushStrict : ∀ i j : Nat, i < j → j < (nxt.push (layer[idx] / 2)).size →
            (nxt.push (layer[idx] / 2))[i]! < (nxt.push (layer[idx] / 2))[j]! := by
          intro i j hij hj
          rw [Array.size_push] at hj
          have hiLt : i < (nxt.push (layer[idx] / 2)).size := by rw [Array.size_push]; omega
          have hjLt : j < (nxt.push (layer[idx] / 2)).size := by rw [Array.size_push]; exact hj
          have hGi : (nxt.push (layer[idx] / 2))[i]! = (nxt.push (layer[idx] / 2))[i] := getElem!_pos (nxt.push (layer[idx] / 2)) i hiLt
          have hGj : (nxt.push (layer[idx] / 2))[j]! = (nxt.push (layer[idx] / 2))[j] := getElem!_pos (nxt.push (layer[idx] / 2)) j hjLt
          rw [hGi, hGj]
          have hiOld : i < nxt.size := by omega
          rw [Array.getElem_push_lt hiOld]
          have hGiOld : nxt[i]! = nxt[i] := by simp [hiOld]
          by_cases hEq : j = nxt.size
          · subst hEq
            rw [Array.getElem_push_eq, ← hGiOld, ← hCurEq]
            exact hNLt i hiOld idx (Nat.le_refl _) hlt
          · have hjOld : j < nxt.size := by omega
            rw [Array.getElem_push_lt hjOld]
            have hGjOld : nxt[j]! = nxt[j] := by simp [hjOld]
            rw [← hGiOld, ← hGjOld]
            exact hNS i j hij hjOld
        split
        · rename_i hPair
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hPair
          obtain ⟨⟨hEven, hK1⟩, hNextEq⟩ := hPair
          have hGetD : layer.getD (idx + 1) 0 = layer[idx + 1] := by simp [Array.getD, hK1]
          rw [hGetD] at hNextEq
          apply hStepProps (idx + 2) (nxt.push (layer[idx] / 2)) ax (by omega) hPushRange hPushStrict
          intro i hi j hj hjLt
          rw [Array.size_push] at hi
          have hGi : (nxt.push (layer[idx] / 2))[i]! = (nxt.push (layer[idx] / 2))[i]'(by rw [Array.size_push]; exact hi) := by
            simp [Array.size_push, hi]
          rw [hGi]
          by_cases hEq : i = nxt.size
          · subst hEq
            rw [Array.getElem_push_eq]
            have hGt1 := hStrict (idx + 1) j (by omega) hjLt
            have hE1 : layer[idx + 1]! = layer[idx + 1] := by simp [hK1]
            rw [hE1, hNextEq] at hGt1
            omega
          · have hiOld : i < nxt.size := by omega
            rw [Array.getElem_push_lt hiOld]
            have hGiOld : nxt[i]! = nxt[i] := by simp [hiOld]
            rw [← hGiOld]
            exact hNLt i hiOld j (by omega) hjLt
        · rename_i hNotPair
          apply hStepProps (idx + 1) (nxt.push (layer[idx] / 2)) _ (by omega) hPushRange hPushStrict
          intro i hi j hj hjLt
          rw [Array.size_push] at hi
          have hGi : (nxt.push (layer[idx] / 2))[i]! = (nxt.push (layer[idx] / 2))[i]'(by rw [Array.size_push]; exact hi) := by
            simp [Array.size_push, hi]
          rw [hGi]
          by_cases hEq : i = nxt.size
          · subst hEq
            rw [Array.getElem_push_eq]
            have hGt := hStrict idx j (by omega) hjLt
            rw [hCurEq] at hGt
            by_cases hEven : layer[idx] % 2 = 0
            · by_cases hEq1 : layer[j]! = layer[idx] + 1
              · exfalso
                apply hNotPair
                have hj1 : idx + 1 < layer.size := by omega
                have hLe1 : layer[idx] < layer[idx + 1]! := by
                  rw [← hCurEq]; exact hStrict idx (idx + 1) (by omega) hj1
                have hLe2 : layer[idx + 1]! ≤ layer[j]! := by
                  by_cases hje : idx + 1 = j
                  · subst hje; exact Nat.le_refl _
                  · exact Nat.le_of_lt (hStrict (idx + 1) j (by omega) hjLt)
                have hGet1 : layer.getD (idx + 1) 0 = layer[idx + 1]! := by
                  simp [Array.getD, hj1]
                simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
                refine ⟨⟨hEven, hj1⟩, ?_⟩
                rw [hGet1]; omega
              · omega
            · omega
          · have hiOld : i < nxt.size := by omega
            rw [Array.getElem_push_lt hiOld]
            have hGiOld : nxt[i]! = nxt[i] := by simp [hiOld]
            rw [← hGiOld]
            exact hNLt i hiOld j (by omega) hjLt
      · exact ⟨hNR, hNS⟩
    termination_by layer.size - idx
    have ⟨hNextRange, hNextStrict⟩ :=
      hStepProps 0 (Array.emptyWithCapacity layer.size) aux (Nat.zero_le _)
        (fun _ hi => by exact False.elim (Nat.not_lt_zero _ hi))
        (fun _ _ _ hj => by exact False.elim (Nat.not_lt_zero _ hj))
        (fun _ hi => by exact False.elim (Nat.not_lt_zero _ hi))
    by_cases hkR : k ≤ r
    · have hRec := ih step.1 step.2 hNextRange hNextStrict k hkR
      have hSub : r + 1 - k = (r - k) + 1 := by omega
      have hMul : (r + 1 - k) * layer.size = (r - k) * layer.size + layer.size := by
        rw [hSub, Nat.add_mul, Nat.one_mul]
      have hMulLe : (r - k) * step.1.size ≤ (r - k) * layer.size :=
        Nat.mul_le_mul_left (r - k) hBal.2.2.2
      unfold step at hRec hMulLe
      omega
    · have hkEq : k = r + 1 := by omega
      subst hkEq
      have hRec := ih step.1 step.2 hNextRange hNextStrict r (Nat.le_refl r)
      -- Since step.1 has strictly increasing elements in [2^r, 2^(r+1)), step.1.size ≤ 2^r
      have hStrictCap : ∀ (a : Array Nat) (lo hi : Nat),
          (∀ i : Nat, i < a.size → lo ≤ a[i]! ∧ a[i]! < hi) →
          (∀ i j : Nat, i < j → j < a.size → a[i]! < a[j]!) →
          a.size ≤ hi - lo := by
        intro a lo hi hB hS
        have hStep : ∀ m : Nat, m < a.size → lo + m ≤ a[m]! := by
          intro m
          induction m with
          | zero => intro h0; have := (hB 0 h0).1; omega
          | succ m ihm =>
            intro hm
            have hPrev := ihm (by omega)
            have hLt := hS m (m + 1) (by omega) hm
            omega
        cases hsz : a.size with
        | zero => omega
        | succ m =>
          have hmLt : m < a.size := by omega
          have h1 := hStep m hmLt
          have h2 := (hB m hmLt).2
          omega
      have hNextLePow : step.1.size ≤ 2 ^ r := by
        have h := hStrictCap step.1 (2 ^ r) (2 ^ (r + 1)) hNextRange hNextStrict
        have hPow : 2 ^ (r + 1) = 2 * 2 ^ r := by rw [Nat.pow_succ]; omega
        omega
      have hPowSucc : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by rw [Nat.pow_succ]; omega
      simp only [Nat.sub_self, Nat.zero_mul, Nat.add_zero] at hRec ⊢
      unfold step at hRec hNextLePow
      omega

/-- **Sharp Steiner Sibling-Deduplication Bound (`packMultiproof256_aux_bound`):**
For any Merkle tree of height `h`, any strictly increasing query list `indices` (`< 2^h`) of
length `q`, and ANY split depth `k ≤ h`:
`(packMultiproof256 tree indices).auxHashes.size + q ≤ 2^k + (h - k) * q`. -/
theorem packMultiproof256_aux_bound (tree : ExecMerkleTree256) (indices : Array Nat) (k : Nat)
    (hBound : ∀ i : Nat, i < indices.size → indices[i]! < 2 ^ tree.height)
    (hStrict : ∀ i j : Nat, i < j → j < indices.size → indices[i]! < indices[j]!)
    (hk : k ≤ tree.height) :
    (packMultiproof256 tree indices).auxHashes.size + indices.size ≤
      2 ^ k + (tree.height - k) * indices.size := by
  unfold packMultiproof256
  dsimp only
  let layer0 := indices.map (fun idx => 2 ^ tree.height + idx)
  have hSize0 : layer0.size = indices.size := Array.size_map
  have hRange0 : ∀ i : Nat, i < layer0.size →
      2 ^ tree.height ≤ layer0[i]! ∧ layer0[i]! < 2 ^ (tree.height + 1) := by
    intro i hi
    have hi' : i < indices.size := by rw [← hSize0]; exact hi
    have hGet0 : layer0[i]! = layer0[i] := by simp [hi]
    have hGetI : indices[i]! = indices[i] := by simp [hi']
    rw [hGet0]
    simp only [layer0, Array.getElem_map]
    have hb := hBound i hi'
    rw [hGetI] at hb
    have hPow : 2 ^ (tree.height + 1) = 2 * 2 ^ tree.height := by rw [Nat.pow_succ]; omega
    omega
  have hStrict0 : ∀ i j : Nat, i < j → j < layer0.size → layer0[i]! < layer0[j]! := by
    intro i j hij hj
    have hi' : i < indices.size := by rw [← hSize0]; omega
    have hj' : j < indices.size := by rw [← hSize0]; exact hj
    have hi : i < layer0.size := by omega
    have hGi : layer0[i]! = layer0[i] := by simp [hi]
    have hGj : layer0[j]! = layer0[j] := by simp [hj]
    have hIi : indices[i]! = indices[i] := by simp [hi']
    have hIj : indices[j]! = indices[j] := by simp [hj']
    rw [hGi, hGj]
    simp only [layer0, Array.getElem_map]
    have hs := hStrict i j hij hj'
    rw [hIi, hIj] at hs
    omega
  have hRes := steinerPackLevels_aux_le_layer_cap tree.nodes tree.height layer0 #[] hRange0 hStrict0 k hk
  simp only [Array.size_empty, Nat.sub_zero, hSize0] at hRes
  exact hRes.1

/-- Concrete Steiner byte-budget theorem: for `h = 16`, both `q = 24` and `q = 32` queries have
Steiner-pruned sibling bytes strictly below `15 KiB` (`15360` bytes). -/
theorem steinerMaxSiblings_under_15KiB :
    steinerMaxSiblings 16 24 5 * 32 = 8704 ∧
    steinerMaxSiblings 16 32 5 * 32 = 11264 ∧
    steinerMaxSiblings 16 32 5 * 32 < 15360 := by
  decide +kernel

theorem steinerSiblingBytes :
    steinerMaxSiblings 16 24 5 * 48 = 13056 ∧
    steinerMaxSiblings 16 32 5 * 48 = 16896 := by decide

/-- Concrete height-4 Steiner multiproof roundtrip, verification, unpacking, and strict sibling
deduplication witness (`auxHashes.size < indices.size * height`). -/
theorem steinerMultiproof256_roundtrip_witness :
    let leaves : Array Hash256 := #[
      keccakLeafHash256 #[0],  keccakLeafHash256 #[1],  keccakLeafHash256 #[2],  keccakLeafHash256 #[3],
      keccakLeafHash256 #[4],  keccakLeafHash256 #[5],  keccakLeafHash256 #[6],  keccakLeafHash256 #[7],
      keccakLeafHash256 #[8],  keccakLeafHash256 #[9],  keccakLeafHash256 #[10], keccakLeafHash256 #[11],
      keccakLeafHash256 #[12], keccakLeafHash256 #[13], keccakLeafHash256 #[14], keccakLeafHash256 #[15]
    ]
    let tree := buildMerkleTree256 leaves
    let qs : Array Nat := #[0, 1, 5, 11, 14]
    let qLeaves : Array Hash256 := qs.map (fun i => leaves.getD i zeroHash256)
    let mp := packMultiproof256 tree qs
    let unpacked := unpackMultiproof256 keccakCompress256 qLeaves mp
    verifySteinerMultiproof256 keccakCompress256 tree.root qLeaves mp = true ∧
    mp.auxHashes.size < qs.size * tree.height ∧
    unpacked.size = qs.size ∧
    verifyMerklePath256 keccakCompress256 (qLeaves.getD 0 zeroHash256) tree.root (unpacked.getD 0 []) = true ∧
    verifyMerklePath256 keccakCompress256 (qLeaves.getD 4 zeroHash256) tree.root (unpacked.getD 4 []) = true := by
  decide +kernel

end Aurora.Exec.KeccakDuplexMerkle
