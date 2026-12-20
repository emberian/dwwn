module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.Syntax
public import Aurora.Exec.KeccakBytes
public import Aurora.Proof.WordDuplex
public import Aurora.Exec.FieldsSoA.SoAKernels

/-! # Word-aligned Keccak duplex and its refinement to the transcript model. -/

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

public section

namespace Aurora.Exec.KeccakDuplexMerkle

open Aurora.Core.Syntax
open Aurora.Proof.QromDuplex
open Aurora.Exec.FieldsSoA
open Aurora.Prelude (boundedXor64_eq_native)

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

/-- Little-endian integer represented by the first four lanes of a squeeze block. -/
@[expose] def fp61WideInput (h : Hash256) : Nat :=
  h.w0.toNat + 2^64 * (h.w1.toNat + 2^64 * (h.w2.toNat + 2^64 * h.w3.toNat))

theorem fp61WideInput_lt (h : Hash256) : fp61WideInput h < 2^256 := by
  have h0 := UInt64.toNat_lt h.w0
  have h1 := UInt64.toNat_lt h.w1
  have h2 := UInt64.toNat_lt h.w2
  have h3 := UInt64.toNat_lt h.w3
  unfold fp61WideInput
  omega

/-- The 256-bit block space and the integer interval are in bijection. -/
@[expose] def fp61WideWords (x : Nat) : Hash256 :=
  ⟨UInt64.ofNat x, UInt64.ofNat (x / 2^64), UInt64.ofNat (x / 2^128),
    UInt64.ofNat (x / 2^192)⟩

theorem fp61WideInput_words (x : Nat) (hx : x < 2^256) :
    fp61WideInput (fp61WideWords x) = x := by
  simp only [fp61WideInput, fp61WideWords, UInt64.toNat_ofNat']
  omega

theorem fp61WideWords_input (h : Hash256) :
    fp61WideWords (fp61WideInput h) = h := by
  have h0 := UInt64.toNat_lt h.w0
  have h1 := UInt64.toNat_lt h.w1
  have h2 := UInt64.toNat_lt h.w2
  have h3 := UInt64.toNat_lt h.w3
  cases h
  dsimp only at h0 h1 h2 h3
  simp only [fp61WideInput, fp61WideWords, Aurora.Prelude.Hash256.mk.injEq,
    ← UInt64.toNat_inj, UInt64.toNat_ofNat']
  omega

/-- Horner reduction, keeping only a field residue between limbs. -/
@[inline, expose] def fp61WideStep (w : UInt64) (acc : Nat) : Nat :=
  (w.toNat + 2^64 * acc) % fp61Mod

@[inline, expose] def fp61WideReduce (h : Hash256) : UInt64 :=
  UInt64.ofNat (fp61WideStep h.w0 (fp61WideStep h.w1 (fp61WideStep h.w2 h.w3.toNat)))

private theorem fp61WideStep_mod (w v : UInt64) (a : Nat) :
    fp61WideStep w (fp61WideStep v a) = fp61WideStep w (v.toNat + 2^64 * a) := by
  unfold fp61WideStep
  rw [← Nat.add_mod_mod, Nat.mul_mod_mod, Nat.add_mod_mod]

theorem fp61WideReduce_eq (h : Hash256) :
    (fp61WideReduce h).toNat = fp61WideInput h % fp61Mod := by
  unfold fp61WideReduce fp61WideInput
  rw [UInt64.toNat_ofNat']
  rw [fp61WideStep_mod h.w1, fp61WideStep_mod h.w0, fp61WideStep]
  exact Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide : 0 < fp61Mod))
    (by decide : fp61Mod < 2^64))

/-- One squeeze, advancing the same transcript as a four-word hash draw. -/
@[inline, expose] def execDuplexSqueezeFp61Wide (d : ExecDuplex) : UInt64 × ExecDuplex :=
  let (h, d') := execDuplexSqueezeHash256 d
  (fp61WideReduce h, d')

theorem execDuplexSqueezeFp61Wide_eq (d : ExecDuplex) :
    (execDuplexSqueezeFp61Wide d).1.toNat =
      fp61WideInput (execDuplexSqueezeHash256 d).1 % fp61Mod :=
  fp61WideReduce_eq _

theorem execDuplexSqueezeFp61Wide_lt (d : ExecDuplex) :
    (execDuplexSqueezeFp61Wide d).1.toNat < fp61Mod := by
  rw [execDuplexSqueezeFp61Wide_eq]
  exact Nat.mod_lt _ (by decide)

/-- Number of complete cycles of residues in the input space, and final partial cycle. -/
@[expose] def fp61WideQ : Nat := 2^256 / fp61Mod
@[expose] def fp61WideR : Nat := 2^256 % fp61Mod

/-- Exact fibers. Each quotient below the stated limit gives one distinct input,
and division recovers its index. Only the first R residues have an extra preimage. -/
theorem fp61Wide_fiber (x y k : Nat) (hy : y < fp61Mod) :
    (x < 2^256 ∧ x % fp61Mod = y ∧ x / fp61Mod = k) ↔
      (k < fp61WideQ + (if y < fp61WideR then 1 else 0) ∧ x = fp61Mod * k + y) := by
  by_cases h : y < fp61WideR <;> simp only [h, ↓reduceIte] <;>
    simp only [fp61WideR, fp61WideQ, fp61Mod] at * <;> omega

/-- For a uniform block the absolute deviations, scaled by p·2^256, sum to
twice R(p−R). Thus TV = R(p−R)/(p·2^256) < p/2^256 < 2^(-195). -/
theorem execDuplexSqueezeFp61Wide_bias :
    let p := fp61Mod
    let r := fp61WideR
    let q := fp61WideQ
    r < p ∧ q*p+r = 2^256 ∧
    r*((q+1)*p-2^256) + (p-r)*(2^256-q*p) = 2*(r*(p-r)) ∧
    r*(p-r) < p*p ∧ p * 2^195 < 2^256 := by decide

@[inline, expose] def fp61WideSample (h : Hash256) : Option UInt64 :=
  if fp61WideInput h < fp61Mod * fp61WideQ then some (fp61WideReduce h) else none

/-- One exact rejection-sampling step. On rejection, retry with the returned
state. No fuel limit turns a rejected block into a biased challenge. -/
@[inline, expose] def execDuplexSampleFp61Unbiased (d : ExecDuplex) :
    Option UInt64 × ExecDuplex :=
  let (h, d') := execDuplexSqueezeHash256 d
  (fp61WideSample h, d')

/-- Every canonical residue has exactly Q accepted inputs, indexed by their
quotient. This is conditional uniformity for a uniform input block. -/
theorem fp61WideSample_fiber (h : Hash256) (y k : Nat) (hy : y < fp61Mod) :
    ((fp61WideSample h).map UInt64.toNat = some y ∧ fp61WideInput h / fp61Mod = k) ↔
      (k < fp61WideQ ∧ fp61WideInput h = fp61Mod * k + y) := by
  unfold fp61WideSample
  split
  · simp only [Option.map, Option.some.injEq, fp61WideReduce_eq]
    simp only [fp61WideQ, fp61Mod] at *
    omega
  · constructor
    · rintro ⟨h, _⟩
      cases h
    · rintro ⟨hk, he⟩
      simp only [fp61WideQ, fp61Mod] at *
      omega

theorem execDuplexSampleFp61Unbiased_fiber (d : ExecDuplex) (y k : Nat) (hy : y < fp61Mod) :
    let x := fp61WideInput (execDuplexSqueezeHash256 d).1
    ((execDuplexSampleFp61Unbiased d).1.map UInt64.toNat = some y ∧ x / fp61Mod = k) ↔
      (k < fp61WideQ ∧ x = fp61Mod * k + y) :=
  fp61WideSample_fiber _ _ _ hy

private theorem kStateToPermState25_xorRateLaneK (s : KState) (idx : Fin 17) (w : UInt64) :
    kStateToPermState25 (xorRateLaneK s idx.val w) =
      { rate := xorRateLane (kStateToPermState25 s).rate idx w
        cap  := (kStateToPermState25 s).cap } := by
  -- Compare unboxed states so a single case split selects the updated lane.
  refine Eq.trans (congrArg kStateToPermState25 ?_) (kStateToPermState25_permState25ToKState _)
  unfold xorRateLane
  simp only [boundedXor64_eq_native]
  rcases idx with ⟨v, hv⟩
  match v with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 => rfl
  | _+17 => omega

theorem execDuplexAbsorbWord_wf (d : ExecDuplex) (w : UInt64) : (execDuplexAbsorbWord d w).wf := by
  unfold execDuplexAbsorbWord ExecDuplex.wf
  dsimp only
  split
  · assumption
  · exact Nat.zero_lt_succ 16

theorem execDuplexAlign_wf (d : ExecDuplex) : (execDuplexAlign d).wf := Nat.zero_lt_succ 16

theorem execDuplexSqueezeBlock_wf (d : ExecDuplex) : (execDuplexSqueezeBlock d).wf := Nat.zero_lt_succ 16

/-- Absorption agrees at every cursor, including a full rate block. -/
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

private theorem framed_toQrom (d : ExecDuplex) (h : d.wf) (tag : UInt64) :
    execDuplexToQrom (framed d tag) h = frameCapacity (execDuplexToQrom d h) tag := by
  unfold execDuplexToQrom frameCapacity frameCapLanes
  simp only [boundedXor64_eq_native]
  congr 1
  unfold kStateToPermState25
  congr 1
  funext i
  rcases i with ⟨v,hv⟩
  match v with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl
  | _+8 => omega

/-- Alignment applies the capacity and rate delimiters in a single permutation. -/
theorem execDuplexAlign_refines_qromDuplex (d : ExecDuplex) (hwf : d.wf) :
    execDuplexToQrom (execDuplexAlign d) (execDuplexAlign_wf d) =
      (stepDuplex keccakPerm25 (execDuplexToQrom (framed d alignPadTag) hwf) .align).1 := by
  unfold execDuplexToQrom execDuplexAlign stepDuplex
  dsimp only
  congr 1
  rw [← keccakPerm25_kStateToPermState25,
      kStateToPermState25_xorRateLaneK (framed d alignPadTag).st ⟨d.pos, hwf⟩ alignPadTag]
  rfl

/-- The framed squeeze resets the cursor and exposes the permuted rate. -/
theorem execDuplexSqueezeBlock_refines_qromDuplex (d : ExecDuplex) (hwf : d.wf) :
    execDuplexToQrom (execDuplexSqueezeBlock d) (execDuplexSqueezeBlock_wf d) =
      (stepDuplex keccakPerm25 (execDuplexToQrom (framed d squeezePadTag) hwf) .squeeze).1 := by
  unfold execDuplexToQrom execDuplexSqueezeBlock stepDuplex
  dsimp only
  congr 1
  rw [← keccakPerm25_kStateToPermState25,
      kStateToPermState25_xorRateLaneK (framed d squeezePadTag).st ⟨d.pos, hwf⟩ squeezePadTag]
  rfl

@[expose] def execDuplexStep (d : ExecDuplex) : DuplexOp → ExecDuplex
  | .absorb w => execDuplexAbsorbWord d w
  | .align => execDuplexAlign d
  | .squeeze => execDuplexSqueezeBlock d

theorem execDuplexStep_wf (d : ExecDuplex) (op : DuplexOp) : (execDuplexStep d op).wf := by
  cases op with
  | absorb w => exact execDuplexAbsorbWord_wf d w
  | align => exact execDuplexAlign_wf d
  | squeeze => exact execDuplexSqueezeBlock_wf d

theorem execDuplexStep_refines (d : ExecDuplex) (h : d.wf) (op : DuplexOp) :
    execDuplexToQrom (execDuplexStep d op) (execDuplexStep_wf d op) =
      (framedStepDuplex keccakPerm25 (execDuplexToQrom d h) op).1 := by
  cases op with
  | absorb w => exact execDuplexAbsorbWord_refines_qromDuplex d h w
  | align =>
    have he := execDuplexAlign_refines_qromDuplex d h
    rw [framed_toQrom d h] at he
    exact he
  | squeeze =>
    have he := execDuplexSqueezeBlock_refines_qromDuplex d h
    rw [framed_toQrom d h] at he
    exact he

/-- The canonical challenge uses exactly the first four lanes of the framed squeeze. -/
theorem execDuplexSqueezeFp61Wide_refines (d : ExecDuplex) (h : d.wf) :
    let s := (framedStepDuplex keccakPerm25 (execDuplexToQrom d h) .squeeze).1
    (execDuplexSqueezeFp61Wide d).1.toNat =
      fp61WideInput ⟨s.permState.rate 0, s.permState.rate 1, s.permState.rate 2, s.permState.rate 3⟩ %
        fp61Mod := by
  rw [← execDuplexStep_refines d h .squeeze]
  exact execDuplexSqueezeFp61Wide_eq d

theorem execDuplex_schedule_refines (ops : List DuplexOp) (d : ExecDuplex) (h : d.wf) :
    ∃ hw : (ops.foldl execDuplexStep d).wf,
      execDuplexToQrom (ops.foldl execDuplexStep d) hw =
        ops.foldl (fun s op => (framedStepDuplex keccakPerm25 s op).1) (execDuplexToQrom d h) := by
  induction ops generalizing d with
  | nil => exact ⟨h,rfl⟩
  | cons op ops ih =>
    simp only [List.foldl_cons, ← execDuplexStep_refines]
    exact ih _ (execDuplexStep_wf d op)

/-- The complete executable state is the framed evaluator used by the BCS
receiver, for arbitrary interleavings of absorbs, alignments and squeezes. -/
theorem execDuplex_runDuplex (ops : List DuplexOp) (d : ExecDuplex) (h : d.wf) :
    ∃ hw : (ops.foldl execDuplexStep d).wf,
      execDuplexToQrom (ops.foldl execDuplexStep d) hw =
        runDuplex keccakPerm25 (execDuplexToQrom d h) ops := by
  rw [runDuplex_eq_foldl]
  exact execDuplex_schedule_refines ops d h

/-- Verifier-shell sponge `List UInt64 → Nat → UInt64` directly plugging into
`Aurora.Core.Syntax.evalShellProg` and `Aurora.Target.TwoStratumReceiver.evalTwoStratum`. -/
@[expose] def keccakDuplexSponge (transcript : List UInt64) (cursor : Nat) : UInt64 :=
  let d0 := execDuplexAbsorbList execDuplexInit transcript
  let d1 := execDuplexAbsorbWord d0 (UInt64.ofNat cursor)
  (execDuplexSqueezeWord d1).1


end Aurora.Exec.KeccakDuplexMerkle
