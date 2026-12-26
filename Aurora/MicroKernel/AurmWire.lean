module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

-- Reduce generated structural equality definitions during kernel replay.
import all Aurora.Core.ABTAndCAM
import all Aurora.Core.ModesAndGrades
public import Aurora.Core.JudgeSpec
public import Aurora.MicroKernel.AurmReader

/-!
# AURM v2 binary verifier

The CAM section carries ArenaNode24 directly. Each operator uses the canonical
AuroraOp fields and valence. The remaining sections use little-endian v1
layouts with two new conversion opcodes. The byte verifier lowers to the core
conversion and derivation checkers. The C implementation uses flat handles.
-/

public section

-- Keep generated case dispatch independent of the bit-mask library.
set_option backward.match.sparseCases false

namespace Aurora.MicroKernel.AuroracMicro

open Aurora.Core
open Aurora.Core.ABT
open Aurora.Core.Judge

/-! ## 1. `AURM` v2 Constants, Wire AST, & SpaceBank Quota -/

@[expose] def AURM_MAGIC : UInt32 := 0x4D525541
@[expose] def AURM_VERSION : Nat := 2
@[expose] def AURM_MAX_ARENA_BYTES : Nat := 153600

@[expose] def MAX_CAM_NODES : Nat := 1024
@[expose] def MAX_ENV_ENTRIES : Nat := 64
@[expose] def MAX_CONV_STEPS : Nat := 1024
@[expose] def MAX_GNODES : Nat := 256
@[expose] def MAX_RULES : Nat := 32
@[expose] def MAX_DERIV_STEPS : Nat := 256
@[expose] def MAX_BINDS_PER_STEP : Nat := 16
@[expose] def MAX_ARITY : Nat := 8
@[expose] def MAX_SCHEMA_DEPTH : Nat := 16


/-- Use the shared arena representation, including scopes, weights and hidden leaves. -/
abbrev AurmCamNode := ArenaNode24

/-- One authoritative environment entry: `.envSealed` is owned by `GlobalEnv` (call-site
`callsiteSealed` bits on `Const` are never trusted). -/
structure AurmEnvEntry where
  symId         : Nat
  bodyH         : Nat
  envSealed     : Bool
  unfoldAllowed : Bool
  deriving DecidableEq, Repr, Inhabited

/-- Flat `ConvTape` step opcode in the `AURM` v2 wire format. -/
inductive AurmConvStep where
  | refl (nodeH : Nat)
  | symm (prevIdx : Nat)
  | trans (leftIdx rightIdx : Nat)
  | prim64Bin (op : BinPrim64) (lhsH rhsH : Nat)
  | deltaUnfold (lhsH rhsH : Nat)
  | betaCut (lhsH rhsH : Nat)
  | sweepCong (lhsH rhsH : Nat)
  | normEval (lhsH rhsH fuel : Nat)
  | congKids (lhsH rhsH : Nat) (indices : List Nat)
  | normPolyEq (lhsH rhsH : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- Decoded `AURM` v2 self-contained verification bundle. -/
structure AurmBundle where
  maxTrust       : ExecModel
  maxArenaBytes  : Nat
  lobBudget      : Nat
  camNodes       : Array AurmCamNode
  envEntries     : Array AurmEnvEntry
  targetConvLhsH : Nat
  targetConvRhsH : Nat
  convSteps      : Array AurmConvStep
  groundArena    : GroundArena
  rules          : List RuleSchema
  targetConclH   : Nat
  derivSteps     : Array DerivTapeEntry

instance : Repr AurmBundle where
  reprPrec b _ := repr (b.maxTrust, b.maxArenaBytes, b.lobBudget, b.camNodes, b.envEntries,
    b.targetConvLhsH, b.targetConvRhsH, b.convSteps, b.groundArena, b.rules, b.targetConclH, b.derivSteps)

/-! ## 2. Enum Tag Codecs & Canonical Little-Endian `ByteArray` Reader / Writer -/

@[expose] def execModelToU8 : ExecModel → UInt8
  | .kernelOnly => 0
  | .leanKernel => 1
  | .compiledExtractor => 2
  | .externalFFI => 3
  | .unverifiedHint => 4

@[expose] def execModelOfU8 : UInt8 → Option ExecModel
  | 0 => some .kernelOnly
  | 1 => some .leanKernel
  | 2 => some .compiledExtractor
  | 3 => some .externalFFI
  | 4 => some .unverifiedHint
  | _ => none

@[expose] def binPrim64ToU8 : BinPrim64 → UInt8
  | .add => 0
  | .sub => 1
  | .mul => 2
  | .bitXor => 3
  | .bitAnd => 4

@[expose] def binPrim64OfU8 : UInt8 → Option BinPrim64
  | 0 => some .add
  | 1 => some .sub
  | 2 => some .mul
  | 3 => some .bitXor
  | 4 => some .bitAnd
  | _ => none

@[expose] def wrU8 (bs : ByteArray) (v : UInt8) : ByteArray :=
  bs.push v

@[expose] def wrU16 (bs : ByteArray) (v : Nat) : ByteArray :=
  let b0 := UInt8.ofNat (v % 256)
  let b1 := UInt8.ofNat ((v / 256) % 256)
  (bs.push b0).push b1

@[expose] def wrU32 (bs : ByteArray) (v : Nat) : ByteArray :=
  let bs := wrU16 bs (v % 65536)
  wrU16 bs ((v / 65536) % 65536)

@[expose] def wrU64 (bs : ByteArray) (v : UInt64) : ByteArray :=
  let lo := v.toNat % 4294967296
  let hi := v.toNat / 4294967296
  wrU32 (wrU32 bs lo) hi

@[expose] def decodeListWith {α : Type} (f : Nat → Option (α × Nat)) :
    Nat → Nat → List α → Option (List α × Nat)
  | 0, pos, acc => some (acc.reverse, pos)
  | rem + 1, pos, acc =>
    match f pos with
    | none => none
    | some (x, p1) => decodeListWith f rem p1 (x :: acc)

/-- The decoder uses a single failure outcome for malformed fields. -/
@[expose] def wireGuard (p : Prop) [Decidable p] : Option Unit :=
  if p then pure () else none

/-- A small immediate is one byte. Larger immediates use the unique escape + u64 form. -/
@[expose] def rdWord (bs : ByteArray) (p : Nat) : Option (UInt64 × Nat) := do
  let (v, q) ← rdU8 bs p
  if v < 255 then return (v.toUInt64, q)
  let (w, r) ← rdU64 bs q
  wireGuard (w ≥ 255)
  return (w, r)

@[expose] def wrWord (bs : ByteArray) (v : UInt64) : ByteArray :=
  if v < 255 then bs.push v.toUInt8 else wrU64 (bs.push 255) v

/-- Validate arity before constructing the full valence. -/
@[expose] def camArityFits : AuroraOp → Bool
  | .kernel (.Coh n) | .kernel (.Data _ n) | .kernel (.Con _ n)
  | .kernel (.Codata _ n) | .kernel (.Obs _ n) => decide (n ≤ 255)
  | _ => true

/-- Re-encoding checks every enum, Boolean and narrowing conversion. -/
@[expose] def opOfWords (ws : List UInt64) : Option AuroraOp := do
  let fields := ws.map UInt64.toNat
  let op ← AuroraOp.readFields fields
  wireGuard (op.fields == fields && camArityFits op)
  return op

/-- Scalar prefix and optional continuation words for the nine extension families. -/
@[expose] def AurmCamNode.extOp (tag24 : UInt8) (payload : UInt64) (kids : Array Nat)
    (extra : List UInt64 := []) : Option AurmCamNode := do
  wireGuard (16 ≤ tag24 && tag24 ≤ 24)
  let op ← opOfWords (tag24.toUInt64 :: payload :: extra)
  wireGuard (kids.size == op.valence.length)
  return .opNode op (op.valence.zip kids.toList) 1 false

@[expose] def camKids : AurmCamNode → List (Nat × Nat)
  | .bvar .. => []
  | .opNode _ ks _ _ => ks

@[expose] def camNodeChildrenLt (idx : Nat) (node : AurmCamNode) : Bool :=
  (camKids node).all fun edge => edge.2 < idx

@[expose] def rdEdge (bs : ByteArray) (p : Nat) : Option ((Nat × Nat) × Nat) := do
  let (k, q) ← rdWord bs p
  let (h, r) ← rdU16 bs q
  return ((k.toNat, h), r)

/-- The variable tag is reserved, so an operator parse cannot alias a variable.
The arity, polarity and narrowing checks also apply to standalone arenas. -/
@[expose] def nodeOfFrame (ws : List UInt64) (w : UInt64) (h : UInt8)
    (kids : List (Nat × Nat)) : Option AurmCamNode := do
  wireGuard (h ≤ 1)
  match opOfWords ws with
  | some op =>
    wireGuard (op.valence == kids.map Prod.fst)
    return .opNode op kids w (decide (h = 1))
  | none =>
    let [0, v] := ws | none
    wireGuard (kids.isEmpty && decide (w = 1))
    return .bvar v.toNat (decide (h = 1))

/-- v2 frame: word count, operator words (tag first), weight, hidden bit, arity,
then pairs of scope size and u16 handle. Tag zero denotes a variable. -/
@[expose] def decodeCamNode (bs : ByteArray) (p : Nat) : Option (AurmCamNode × Nat) := do
  let (n, p) ← rdU16 bs p
  wireGuard (n ≤ 257)
  let (ws, p) ← decodeListWith (rdWord bs) n p []
  let (w, p) ← rdWord bs p
  let (h, p) ← rdU8 bs p
  let (ar, p) ← rdU8 bs p
  let (kids, p) ← decodeListWith (rdEdge bs) ar.toNat p []
  return (← nodeOfFrame ws w h kids, p)

@[expose] def decodeCamNodesLoop (bs : ByteArray) :
    Nat → Nat → Array AurmCamNode → Option (Array AurmCamNode × Nat)
  | 0, pos, acc => some (acc, pos)
  | rem + 1, pos, acc => do
    let (nd, p) ← decodeCamNode bs pos
    wireGuard (camNodeChildrenLt acc.size nd)
    decodeCamNodesLoop bs rem p (acc.push nd)

@[expose] def camFrame (nd : AurmCamNode) : List UInt64 × UInt64 × Bool :=
  match nd with
  | .bvar v h => ([0, v.toUInt64], 1, h)
  | .opNode op _ w h => (op.fields.map Nat.toUInt64, w, h)

@[expose] def wrEdge (bs : ByteArray) (e : Nat × Nat) : ByteArray :=
  wrU16 (wrWord bs e.1.toUInt64) e.2

/-- The frame up to and including the arity byte: word count, operator words,
weight, hidden bit, arity. The scopes and child handles follow it. -/
@[expose] def encodeHead (bs : ByteArray) (ws : List UInt64) (weight : UInt64)
    (hid : Bool) (arity : Nat) : ByteArray :=
  let bs := ws.foldl wrWord (wrU16 bs ws.length)
  wrU8 (wrU8 (wrWord bs weight) (if hid then 1 else 0)) arity.toUInt8

@[expose] def encodeFrame (bs : ByteArray) (ws : List UInt64) (weight : UInt64)
    (hid : Bool) (kids : List (Nat × Nat)) : ByteArray :=
  kids.foldl wrEdge (encodeHead bs ws weight hid kids.length)

@[expose] def encodeCamNode (bs : ByteArray) (nd : AurmCamNode) : ByteArray :=
  let (ws, weight, hid) := camFrame nd
  encodeFrame bs ws weight hid (camKids nd)

/-- Source numbers and vector lengths must fit the v2 wire. -/
@[expose] def camWidthFits : AurmCamNode → Bool
  | .bvar i _ => decide (i < 18446744073709551616)
  | .opNode op ks _ _ =>
    let fields := op.fields
    decide (fields.length ≤ 257) && fields.all (fun n => decide (n < 18446744073709551616)) &&
    decide (ks.length ≤ 255) && ks.all (fun (k, h) => k < 18446744073709551616 && h < 65536)

/-- Check head arity before computing a replicated valence. -/
@[expose] def camFits (nd : AurmCamNode) : Bool :=
  camWidthFits nd && match nd with
  | .bvar .. => true
  | .opNode op ks _ _ => camArityFits op && (op.valence == ks.map Prod.fst)

/-- Decode a standalone count-prefixed CAM section, consuming it exactly.
The input buffer quota of the complete bundle is enforced by decodeAurm. -/
@[expose] def decodeArena? (bs : ByteArray) : Option (Array AurmCamNode) := do
  let (n, p) ← rdU16 bs 0
  wireGuard (n ≤ MAX_CAM_NODES)
  let (ns, stop) ← decodeCamNodesLoop bs n p #[]
  wireGuard (stop == bs.size)
  return ns

@[expose] def encodeArena (arena : HomoiconicArena) : ByteArray :=
  arena.nodes.toList.foldl encodeCamNode (wrU16 .empty arena.nodes.size)

/-- Checked producer uses only source-side bounds and scope checks. -/
@[expose] def encodeArena? (arena : HomoiconicArena) : Option ByteArray :=
  if arena.nodes.size ≤ MAX_CAM_NODES && arena.nodes.toList.all camFits &&
      decide (∀ i : Fin arena.nodes.size, camNodeChildrenLt i.val arena.nodes[i] = true)
  then some (encodeArena arena)
  else none

/-! Every read lemma works even when more frames follow the written bytes.
Moving from the end back to the start of a frame leaves an invariant for
its predecessor and shows both the recovered value and the next cursor. -/

@[expose] def BytePrefix (a b : ByteArray) : Prop :=
  ∀ i, i < a.size → b[i]? = a[i]?

private theorem bytePrefix_witness : BytePrefix (wrU8 .empty 7) (wrU8 .empty 7) :=
  fun _ _ => rfl

private theorem read_push {a b : ByteArray} {v : UInt8} (h : BytePrefix (a.push v) b) :
    BytePrefix a b ∧ b[a.size]? = some v := by
  constructor
  · intro i hi
    rw [h i (by rw [ByteArray.size_push]; omega)]
    change (a.data.push v)[i]? = a.data[i]?
    rw [Array.getElem?_push_lt hi, Array.getElem?_eq_getElem hi]
  · rw [h a.size (by rw [ByteArray.size_push]; omega)]
    change (a.data.push v)[a.data.size]? = some v
    exact Array.getElem?_push_size

theorem read_wrU8 {a b : ByteArray} {v : UInt8} (h : BytePrefix (wrU8 a v) b) :
    BytePrefix a b ∧ rdU8 b a.size = some (v, (wrU8 a v).size) := by
  obtain ⟨ha, hv⟩ := read_push h
  exact ⟨ha, by simp only [rdU8, hv, wrU8, ByteArray.size_push]⟩

theorem read_wrU16 {a b : ByteArray} {v : Nat} (h : BytePrefix (wrU16 a v) b)
    (fit : v < 65536) :
    BytePrefix a b ∧ rdU16 b a.size = some (v, (wrU16 a v).size) := by
  unfold wrU16 at h ⊢
  obtain ⟨h1, e1⟩ := read_push h
  obtain ⟨h0, e0⟩ := read_push h1
  rw [ByteArray.size_push] at e1
  refine ⟨h0, ?_⟩
  simp only [rdU16_eq, e0, e1, ByteArray.size_push, Option.some.injEq, Prod.mk.injEq,
    UInt8.toNat_ofNat']
  refine ⟨?_, trivial⟩
  change v % 256 % 256 + v / 256 % 256 % 256 * 256 = v
  omega

theorem read_wrU32 {a b : ByteArray} {v : Nat} (h : BytePrefix (wrU32 a v) b)
    (fit : v < 4294967296) :
    BytePrefix a b ∧ rdU32 b a.size = some (v, (wrU32 a v).size) := by
  unfold wrU32 at h ⊢
  obtain ⟨h1, e1⟩ := read_wrU16 h (by omega)
  obtain ⟨h0, e0⟩ := read_wrU16 h1 (by omega)
  refine ⟨h0, ?_⟩
  simp only [rdU32_eq, e0, Option.bind_eq_bind, Option.bind_some, e1]
  have he : v % 65536 + (v / 65536 % 65536) * 65536 = v := by omega
  rw [he]
  rfl

theorem read_wrU64 {a b : ByteArray} {v : UInt64} (h : BytePrefix (wrU64 a v) b) :
    BytePrefix a b ∧ rdU64 b a.size = some (v, (wrU64 a v).size) := by
  unfold wrU64 at h ⊢
  have fit := v.toNat_lt
  obtain ⟨h1, e1⟩ := read_wrU32 h (by omega)
  obtain ⟨h0, e0⟩ := read_wrU32 h1 (by omega)
  exact ⟨h0, by simp only [rdU64_eq, e0, e1, Nat.mod_add_div', UInt64.ofNat_toNat]⟩

private theorem read_wrWord {a b : ByteArray} {v : UInt64} (h : BytePrefix (wrWord a v) b) :
    BytePrefix a b ∧ rdWord b a.size = some (v, (wrWord a v).size) := by
  unfold wrWord at h ⊢
  by_cases hl : v < 255
  · simp only [hl, ↓reduceIte] at h ⊢
    obtain ⟨ha, e⟩ := read_wrU8 (v := v.toUInt8) (a := a) h
    have lt : v.toNat < 255 := UInt64.lt_iff_toNat_lt.mp hl
    have small : v.toUInt8 < 255 := by
      apply UInt8.lt_iff_toNat_lt.mpr
      rw [UInt64.toNat_toUInt8]
      change v.toNat % 256 < 255
      omega
    have hv : v.toUInt8.toUInt64 = v := by
      apply UInt64.toNat_inj.mp
      rw [UInt8.toNat_toUInt64, UInt64.toNat_toUInt8]
      exact Nat.mod_eq_of_lt (by omega)
    refine ⟨ha, ?_⟩
    simp only [rdWord, e, Option.bind_eq_bind, Option.bind_some, small, ↓reduceIte, hv]
    rfl
  · simp only [hl, ↓reduceIte] at h ⊢
    obtain ⟨h1, e1⟩ := read_wrU64 h
    obtain ⟨h0, e0⟩ := read_wrU8 (v := 255) (a := a) h1
    refine ⟨h0, ?_⟩
    have large : v ≥ 255 := UInt64.le_iff_toNat_le.mpr (Nat.le_of_not_lt (fun hlt => hl (UInt64.lt_iff_toNat_lt.mpr hlt)))
    simp only [rdWord, e0, Option.bind_eq_bind, Option.bind_some, show ¬ ((255 : UInt8) < 255) by decide, ↓reduceIte,
      wrU8, e1, wireGuard, large]
    rfl
private theorem read_wrEdge {a b : ByteArray} {e : Nat × Nat} (h : BytePrefix (wrEdge a e) b)
    (fit : e.1 < 18446744073709551616 ∧ e.2 < 65536) :
    BytePrefix a b ∧ rdEdge b a.size = some (e, (wrEdge a e).size) := by
  unfold wrEdge at h ⊢
  obtain ⟨h1, e1⟩ := read_wrU16 h fit.2
  obtain ⟨h0, e0⟩ := read_wrWord h1
  refine ⟨h0, ?_⟩
  have he : e.1.toUInt64.toNat = e.1 := UInt64.toNat_ofNat'.trans (Nat.mod_eq_of_lt fit.1)
  simp only [rdEdge, e0, Option.bind_eq_bind, Option.bind_some, e1, he]
  rfl

theorem read_fold {α : Type} (wr : ByteArray → α → ByteArray)
    (rd : ByteArray → Nat → Option (α × Nat)) (ok : α → Prop)
    (read_one : ∀ {a b x}, BytePrefix (wr a x) b → ok x →
      BytePrefix a b ∧ rd b a.size = some (x, (wr a x).size))
    (xs : List α) (fit : ∀ x ∈ xs, ok x) (a b : ByteArray) (h : BytePrefix (xs.foldl wr a) b) :
    BytePrefix a b ∧ ∀ acc, decodeListWith (rd b) xs.length a.size acc =
      some (acc.reverse ++ xs, (xs.foldl wr a).size) := by
  induction xs generalizing a with
  | nil => exact ⟨h, fun acc => by simp only [List.length_nil, decodeListWith, List.append_nil, List.foldl_nil]⟩
  | cons x xs ih =>
    obtain ⟨ha', rest⟩ := ih (fun y hy => fit y (.tail _ hy)) (wr a x) h
    obtain ⟨ha, hx⟩ := read_one ha' (fit x (.head _))
    refine ⟨ha, fun acc => ?_⟩
    simp only [List.length_cons, decodeListWith, hx, rest, List.reverse_cons, List.append_assoc,
      List.singleton_append, List.foldl_cons]

private theorem fields_roundtrip (xs : List Nat)
    (fit : ∀ n ∈ xs, n < 18446744073709551616) :
    (xs.map Nat.toUInt64).map UInt64.toNat = xs := by
  induction xs with
  | nil => rfl
  | cons n ns ih =>
    have he : n.toUInt64.toNat = n := UInt64.toNat_ofNat'.trans (Nat.mod_eq_of_lt (fit n (.head _)))
    simp only [List.map_cons, he, ih (fun m hm => fit m (.tail _ hm))]

theorem camFits_bvar {i : Nat} {hid : Bool} (fit : camFits (.bvar i hid) = true) :
    i < 18446744073709551616 :=
  of_decide_eq_true (Bool.and_eq_true_iff.mp fit).1

theorem camFits_opNode {op : AuroraOp} {ks : List (Nat × Nat)} {w : UInt64} {hid : Bool}
    (fit : camFits (.opNode op ks w hid) = true) :
    op.fields.length ≤ 257 ∧
    (∀ n ∈ op.fields, n < 18446744073709551616) ∧
    ks.length ≤ 255 ∧
    camArityFits op = true ∧
    op.valence = ks.map Prod.fst := by
  have h1 := Bool.and_eq_true_iff.mp fit
  have hw1 := Bool.and_eq_true_iff.mp h1.1
  have hw2 := Bool.and_eq_true_iff.mp hw1.1
  have hw3 := Bool.and_eq_true_iff.mp hw2.1
  have hr := Bool.and_eq_true_iff.mp h1.2
  exact ⟨of_decide_eq_true hw3.1,
    fun n hn => of_decide_eq_true (List.all_eq_true.mp hw3.2 n hn),
    of_decide_eq_true hw2.2,
    hr.1,
    beq_iff_eq.mp hr.2⟩

private theorem nat_beq_self : (n : Nat) → (n == n) = true
  | 0 => rfl
  | n + 1 => nat_beq_self n

private theorem listNat_beq_self : (xs : List Nat) → (xs == xs) = true
  | [] => rfl
  | x :: xs => by
    show (x == x && List.beq xs xs) = true
    rw [nat_beq_self x]
    exact listNat_beq_self xs

theorem opOfWords_fields (op : AuroraOp)
    (fit : ∀ n ∈ op.fields, n < 18446744073709551616)
    (arity : camArityFits op = true) :
    opOfWords (op.fields.map Nat.toUInt64) = some op := by
  unfold opOfWords
  rw [fields_roundtrip _ fit]
  dsimp only [Bind.bind, Option.bind, Pure.pure, wireGuard]
  rw [AuroraOp.readFields_fields]
  dsimp only
  rw [listNat_beq_self op.fields, arity]
  rfl

private theorem read_frame {a b : ByteArray} {ws : List UInt64} {w : UInt64} {hid : Bool}
    {kids : List (Nat × Nat)} {nd : AurmCamNode}
    (h : BytePrefix (encodeFrame a ws w hid kids) b)
    (nf : ws.length ≤ 257) (nk : kids.length ≤ 255)
    (hk : ∀ e ∈ kids, e.1 < 18446744073709551616 ∧ e.2 < 65536)
    (node : nodeOfFrame ws w (if hid then 1 else 0) kids = some nd) :
    BytePrefix a b ∧
      decodeCamNode b a.size = some (nd, (encodeFrame a ws w hid kids).size) := by
  unfold encodeFrame encodeHead at h ⊢
  dsimp only at h ⊢
  obtain ⟨h5, e5⟩ := read_fold wrEdge rdEdge
    (fun e => e.1 < 18446744073709551616 ∧ e.2 < 65536) (fun h fit => read_wrEdge h fit) kids hk _ _ h
  obtain ⟨h4, e4⟩ := read_wrU8 h5
  obtain ⟨h3, e3⟩ := read_wrU8 h4
  obtain ⟨h2, e2⟩ := read_wrWord h3
  obtain ⟨h1, e1⟩ := read_fold wrWord rdWord (fun _ => True)
    (fun h _ => read_wrWord h) ws (fun _ _ => trivial) _ _ h2
  obtain ⟨h0, e0⟩ := read_wrU16 h1 (by omega)
  have kare : kids.length.toUInt8.toNat = kids.length :=
    UInt8.toNat_ofNat'.trans (Nat.mod_eq_of_lt (by omega))
  refine ⟨h0, ?_⟩
  simp only [decodeCamNode, e0, Option.bind_eq_bind, Option.bind_some, wireGuard, nf, ↓reduceIte,
    e1 [], e2, e3, e4, kare, e5 [], List.reverse_nil, List.nil_append, node]
  rfl

private theorem read_camNode {a b : ByteArray} {nd : AurmCamNode}
    (h : BytePrefix (encodeCamNode a nd) b) (fit : camFits nd = true) :
    BytePrefix a b ∧ decodeCamNode b a.size = some (nd, (encodeCamNode a nd).size) := by
  cases nd with
  | bvar i hidden =>
    simp only [camFits, camWidthFits, Bool.and_true, decide_eq_true_eq] at fit
    have he : i.toUInt64.toNat = i := UInt64.toNat_ofNat'.trans (Nat.mod_eq_of_lt fit)
    apply read_frame (ws := [0, i.toUInt64]) (w := 1) (hid := hidden) (kids := []) h
      (by change 2 ≤ 257; decide) (by decide) (by simp)
    cases hidden
    · change some (ArenaNode24.bvar i.toUInt64.toNat false) = _
      rw [he]
    · change some (ArenaNode24.bvar i.toUInt64.toNat true) = _
      rw [he]
  | opNode op kids w hidden =>
    simp only [camFits, camWidthFits, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      beq_iff_eq] at fit
    obtain ⟨⟨⟨⟨nf, hf⟩, nk⟩, hk⟩, hv, he⟩ := fit
    apply read_frame (ws := op.fields.map Nat.toUInt64) (w := w) (hid := hidden) (kids := kids)
      h (by rwa [List.length_map]) nk hk
    cases hidden <;> simp only [nodeOfFrame, wireGuard, opOfWords_fields op hf hv, he,
      beq_self_eq_true, ↓reduceIte] <;> rfl

/-- A representable node is the one its own frame and child list describe. -/
theorem nodeOfFrame_camFrame {nd : AurmCamNode} (fit : camFits nd = true) :
    nodeOfFrame (camFrame nd).1 (camFrame nd).2.1 (if (camFrame nd).2.2 then 1 else 0)
      (camKids nd) = some nd := by
  cases nd with
  | bvar i hidden =>
    have hlt := camFits_bvar fit
    have he : i.toUInt64.toNat = i := UInt64.toNat_ofNat'.trans (Nat.mod_eq_of_lt hlt)
    cases hidden
    · change some (ArenaNode24.bvar i.toUInt64.toNat false) = _
      rw [he]
    · change some (ArenaNode24.bvar i.toUInt64.toNat true) = _
      rw [he]
  | opNode op kids w hidden =>
    obtain ⟨_, hf, _, hv, he⟩ := camFits_opNode fit
    cases hidden
    · unfold camFrame camKids nodeOfFrame
      dsimp only [Bind.bind, Option.bind, Pure.pure, wireGuard]
      rw [opOfWords_fields op hf hv]
      dsimp only
      rw [he, listNat_beq_self]
      rfl
    · unfold camFrame camKids nodeOfFrame
      dsimp only [Bind.bind, Option.bind, Pure.pure, wireGuard]
      rw [opOfWords_fields op hf hv]
      dsimp only
      rw [he, listNat_beq_self]
      rfl

theorem read_camNodes (ns : List AurmCamNode) (a b : ByteArray) (acc : Array AurmCamNode)
    (h : BytePrefix (ns.foldl encodeCamNode a) b)
    (fit : ∀ x ∈ ns, camFits x = true)
    (edges : ∀ i (hi : i < ns.length), camNodeChildrenLt (acc.size + i) ns[i] = true) :
    BytePrefix a b ∧ decodeCamNodesLoop b ns.length a.size acc =
      some (acc ++ ns.toArray, (ns.foldl encodeCamNode a).size) := by
  induction ns generalizing a acc with
  | nil => exact ⟨h, by simp [decodeCamNodesLoop]⟩
  | cons x xs ih =>
    have edge : camNodeChildrenLt acc.size x = true := edges 0 (by simp)
    have tail : ∀ i (hi : i < xs.length), camNodeChildrenLt ((acc.push x).size + i) xs[i] = true := by
      intro i hi
      rw [Array.size_push, Nat.add_assoc, Nat.add_comm 1]
      exact edges (i + 1) (by simpa only [List.length_cons, Nat.succ_lt_succ_iff])
    obtain ⟨h1, rest⟩ := ih (encodeCamNode a x) (acc.push x) h
      (fun y hy => fit y (.tail _ hy)) tail
    obtain ⟨h0, hx⟩ := read_camNode h1 (fit x (.head _))
    have happ : acc ++ (x :: xs).toArray = acc.push x ++ xs.toArray := by
      apply Array.toList_inj.mp
      simp
    refine ⟨h0, ?_⟩
    simp only [List.length_cons, decodeCamNodesLoop, hx, Option.bind_eq_bind, Option.bind_some,
      edge, wireGuard, ↓reduceIte, happ, List.foldl_cons]
    exact rest

/-- Completeness of the wire codec. Only representability and strict back-edges
are needed. Decoding returns the entire source node array, including all scope,
weight and hidden annotations. Uniqueness therefore passes through unchanged. -/
theorem encodeArena_roundtrip (arena : HomoiconicArena)
    (bounded : arena.nodes.size ≤ MAX_CAM_NODES)
    (fit : arena.nodes.toList.all camFits = true)
    (edges : ∀ i : Fin arena.nodes.size, camNodeChildrenLt i.val arena.nodes[i] = true) :
    decodeArena? (encodeArena arena) = some arena.nodes := by
  have top : ∀ i (hi : i < arena.nodes.toList.length),
      camNodeChildrenLt ((#[] : Array AurmCamNode).size + i) arena.nodes.toList[i] = true := by
    intro i hi
    rw [Array.size_empty, Nat.zero_add, Array.getElem_toList]
    exact edges ⟨i, by simpa only [Array.length_toList] using hi⟩
  obtain ⟨h, nodes⟩ := read_camNodes arena.nodes.toList (wrU16 .empty arena.nodes.size)
    (encodeArena arena) #[] (fun _ _ => rfl) (List.all_eq_true.mp fit) top
  have fit16 : arena.nodes.size < 65536 := Nat.lt_of_le_of_lt bounded (by decide)
  obtain ⟨_, header⟩ := read_wrU16 h fit16
  simp only [Array.length_toList, Array.toArray_toList, Array.empty_append] at nodes
  change decodeCamNodesLoop (encodeArena arena) arena.nodes.size _ #[] =
    some (arena.nodes, (encodeArena arena).size) at nodes
  rw [ByteArray.size_empty] at header
  simp only [decodeArena?, header, Option.bind_eq_bind, Option.bind_some, wireGuard,
    bounded, ↓reduceIte, nodes, beq_self_eq_true]
  rfl

theorem encodeArena?_complete (arena : HomoiconicArena)
    (bounded : arena.nodes.size ≤ MAX_CAM_NODES)
    (fit : arena.nodes.toList.all camFits = true)
    (edges : ∀ i : Fin arena.nodes.size, camNodeChildrenLt i.val arena.nodes[i] = true) :
    encodeArena? arena = some (encodeArena arena) := by
  simp only [encodeArena?, decide_eq_true bounded, fit, decide_eq_true edges, Bool.and_self, ↓reduceIte]

/-- An escaped immediate, a hidden index and a two-binder continuation. -/
theorem arenaCodec_scoped_witness :
    let seed := (HomoiconicArena.empty.internNode24 (.bvar 300 true)).1
    let arena := (seed.internNode24
      (.opNode (.bridgeCut .intRing .fp61 512) [(0, 0), (2, 0)] 999 true)).1
    arena.Valid ∧ encodeArena? arena = some (encodeArena arena) ∧
      decodeArena? (encodeArena arena) = some arena.nodes := by
  intro seed arena
  have seedOK : seed.Valid :=
    (HomoiconicArena.empty.internNode24_spec HomoiconicArena.empty_valid
      (.bvar 300 true) (by trivial) (by decide)).1
  have scopedOK : seed.NodeClosedIn
      (.opNode (.bridgeCut .intRing .fp61 512) [(0, 0), (2, 0)] 999 true) :=
    ⟨rfl, by simp; change 0 < 1; decide⟩
  have arenaOK : arena.Valid := (seed.internNode24_spec seedOK _ scopedOK (by decide)).1
  have nodes : arena.nodes = #[.bvar 300 true,
      .opNode (.bridgeCut .intRing .fp61 512) [(0, 0), (2, 0)] 999 true] := by
    apply seed.internNode24_nodes_of_fresh
    change ArenaNode24.opNode _ _ _ _ ∉ #[.bvar 300 true]
    simp
  have small : arena.nodes.size ≤ MAX_CAM_NODES := by rw [nodes]; decide +kernel
  have fits : arena.nodes.toList.all camFits = true := by rw [nodes]; decide +kernel
  have edges : ∀ i : Fin arena.nodes.size, camNodeChildrenLt i.val arena.nodes[i] = true := by
    change ∀ i : Fin arena.nodes.size, camNodeChildrenLt i.val (arena.nodes[i.val]'i.isLt) = true
    rw [nodes]
    decide +kernel
  exact ⟨arenaOK, encodeArena?_complete arena small fits edges, encodeArena_roundtrip arena small fits edges⟩

/-- A header is read back in front of any continuation, so two headers that
begin the same bytes are the same header. -/
theorem encodeHead_inj {b : ByteArray} {ws ws' : List UInt64} {w w' : UInt64} {hid hid' : Bool}
    {ar ar' : Nat} (nf : ws.length < 65536) (nf' : ws'.length < 65536)
    (na : ar < 256) (na' : ar' < 256)
    (h : BytePrefix (encodeHead .empty ws w hid ar) b)
    (h' : BytePrefix (encodeHead .empty ws' w' hid' ar') b) :
    ws = ws' ∧ w = w' ∧ hid = hid' ∧ ar = ar' := by
  unfold encodeHead at h h'
  dsimp only at h h'
  obtain ⟨h4, e4⟩ := read_wrU8 h
  obtain ⟨h3, e3⟩ := read_wrU8 h4
  obtain ⟨h2, e2⟩ := read_wrWord h3
  obtain ⟨h1, e1⟩ := read_fold wrWord rdWord (fun _ => True)
    (fun h _ => read_wrWord h) ws (fun _ _ => trivial) _ _ h2
  obtain ⟨_, e0⟩ := read_wrU16 h1 nf
  obtain ⟨h4', e4'⟩ := read_wrU8 h'
  obtain ⟨h3', e3'⟩ := read_wrU8 h4'
  obtain ⟨h2', e2'⟩ := read_wrWord h3'
  obtain ⟨h1', e1'⟩ := read_fold wrWord rdWord (fun _ => True)
    (fun h _ => read_wrWord h) ws' (fun _ _ => trivial) _ _ h2'
  obtain ⟨_, e0'⟩ := read_wrU16 h1' nf'
  have len : ws.length = ws'.length :=
    congrArg Prod.fst (Option.some.inj (e0.symm.trans e0'))
  have words := e1 []
  have words' := e1' []
  rw [len] at words
  have hw : ws = ws' := by
    simpa only [List.reverse_nil, List.nil_append] using
      congrArg Prod.fst (Option.some.inj (words.symm.trans words'))
  subst hw
  have hweight : w = w' := congrArg Prod.fst (Option.some.inj (e2.symm.trans e2'))
  subst hweight
  have hbit : (if hid then (1 : UInt8) else 0) = if hid' then 1 else 0 :=
    congrArg Prod.fst (Option.some.inj (e3.symm.trans e3'))
  have hh : hid = hid' := by
    cases hid <;> cases hid' <;> first | rfl | exact absurd hbit (by decide)
  subst hh
  have hbyte : ar.toUInt8 = ar'.toUInt8 :=
    congrArg Prod.fst (Option.some.inj (e4.symm.trans e4'))
  have har : ar = ar' := by
    have t : ar.toUInt8.toNat = ar'.toUInt8.toNat := congrArg UInt8.toNat hbyte
    have l : ar.toUInt8.toNat = ar := UInt8.toNat_ofNat'.trans (Nat.mod_eq_of_lt na)
    have r : ar'.toUInt8.toNat = ar' := UInt8.toNat_ofNat'.trans (Nat.mod_eq_of_lt na')
    rw [l, r] at t
    exact t
  exact ⟨rfl, rfl, rfl, har⟩

/-- Radix partition on the 32 wire bits. Each level visits at most n keys
and preserves the original order of the environment itself. -/
@[expose] def distinctEnvIds : Nat → List Nat → Bool
  | _, [] | _, [_] => true
  | 0, _ :: _ :: _ => false
  | bits + 1, xs =>
    let parts := xs.partition (fun i => i % 2 == 0)
    distinctEnvIds bits (parts.1.map (· / 2)) &&
      distinctEnvIds bits (parts.2.map (· / 2))

/-- All non-CAM arrays decode in one pass. The callback receives the next
index, so the ground arena can enforce strict back-edges as it is read. -/
@[expose] def decodeArrayWith {α : Type} (f : Nat → Nat → Option (α × Nat)) :
    Nat → Nat → Array α → Option (Array α × Nat)
  | 0, pos, acc => some (acc, pos)
  | rem + 1, pos, acc => do
    let (x, p) ← f acc.size pos
    decodeArrayWith f rem p (acc.push x)

@[expose] def decodeEnvEntry (bs : ByteArray) (camCnt pos : Nat) :
    Option (AurmEnvEntry × Nat) := do
  let (sid, p) ← rdU32 bs pos
  let (body, p) ← rdU16 bs p
  let (es, p) ← rdU8 bs p
  let (ua, p) ← rdU8 bs p
  wireGuard (body < camCnt ∧ es ≤ 1 ∧ ua ≤ 1)
  return (⟨sid, body, decide (es = 1), decide (ua = 1)⟩, p)

@[expose] def decodeEnvLoop (bs : ByteArray) (camCnt count pos : Nat) (acc : Array AurmEnvEntry) :
    Option (Array AurmEnvEntry × Nat) := do
  let (env, p) ← decodeArrayWith (fun _ => decodeEnvEntry bs camCnt) count pos acc
  wireGuard (distinctEnvIds 32 (env.toList.map (·.symId)))
  return (env, p)

@[expose] def decodeConvStep (bs : ByteArray) (camCnt pos : Nat) :
    Option (AurmConvStep × Nat) := do
  let (tag, p) ← rdU8 bs pos
  let (op, p) ← if decide (tag = 3) then rdU8 bs p else some (0, p)
  let (l, p) ← rdU16 bs p
  if decide (tag = 0) then
    wireGuard (l < camCnt)
    return (.refl l, p)
  if decide (tag = 1) then return (.symm l, p)
  let (r, p) ← rdU16 bs p
  if decide (tag = 2) then return (.trans l r, p)
  wireGuard (l < camCnt ∧ r < camCnt)
  match tag with
  | 3 => return (.prim64Bin (← binPrim64OfU8 op) l r, p)
  | 4 => return (.deltaUnfold l r, p)
  | 5 => return (.betaCut l r, p)
  | 6 => return (.sweepCong l r, p)
  | 7 =>
    let (fuel, p) ← rdU16 bs p
    return (.normEval l r fuel, p)
  | 8 =>
    let (n, p) ← rdU16 bs p
    wireGuard (n ≤ 256)
    let (idxs, p) ← decodeListWith (rdU16 bs) n p []
    return (.congKids l r idxs, p)
  | 9 => return (.normPolyEq l r, p)
  | _ => none

@[expose] def decodeConvStepsLoop (bs : ByteArray) (camCnt : Nat) :=
  decodeArrayWith (fun _ => decodeConvStep bs camCnt)

@[expose] def rdU16Lt (bs : ByteArray) (limit pos : Nat) : Option (Nat × Nat) := do
  let (v, p) ← rdU16 bs pos
  wireGuard (v < limit)
  return (v, p)

@[expose] def decodeU16ArrayLt (bs : ByteArray) (limit : Nat) :=
  decodeArrayWith (fun _ => rdU16Lt bs limit)

@[expose] def decodeGNode (bs : ByteArray) (idx pos : Nat) :
    Option (GroundNode × Nat) := do
  let (tag, p) ← rdU32 bs pos
  let (ar, p) ← rdU8 bs p
  wireGuard (ar.toNat ≤ MAX_ARITY)
  let (kids, p) ← decodeU16ArrayLt bs idx ar.toNat p #[]
  return (⟨tag, kids⟩, p)

@[expose] def decodeGNodesLoop (bs : ByteArray) :=
  decodeArrayWith (decodeGNode bs)

@[expose] def decodeSchemaTerm (bs : ByteArray) : Nat → Nat → Option (SchemaTerm × Nat)
  | 0, _ => none
  | depth + 1, pos => do
    let (kind, p) ← rdU8 bs pos
    if decide (kind = 0) then
      let (v, p) ← rdU16 bs p
      return (.mvar v, p)
    wireGuard (decide (kind = 1))
    let (tag, p) ← rdU32 bs p
    let (ar, p) ← rdU8 bs p
    wireGuard (ar.toNat ≤ MAX_ARITY)
    let (args, p) ← decodeListWith (decodeSchemaTerm bs depth) ar.toNat p []
    return (.sym tag args, p)

@[expose] def decodeRule (bs : ByteArray) (pos : Nat) : Option (RuleSchema × Nat) := do
  let (rid, p) ← rdU32 bs pos
  let (mt, p) ← rdU8 bs p
  let trust ← execModelOfU8 mt
  let (cost, p) ← rdU16 bs p
  let (n, p) ← rdU8 bs p
  wireGuard (n.toNat ≤ MAX_ARITY)
  let (prems, p) ← decodeListWith (decodeSchemaTerm bs MAX_SCHEMA_DEPTH) n.toNat p []
  let (concl, p) ← decodeSchemaTerm bs MAX_SCHEMA_DEPTH p
  return (⟨rid, trust, cost, prems, concl⟩, p)

@[expose] def decodeRulesLoop (bs : ByteArray) := decodeListWith (decodeRule bs)

@[expose] def decodeBinding (bs : ByteArray) (gCnt pos : Nat) :
    Option ((Nat × Nat) × Nat) := do
  let (vid, p) ← rdU16 bs pos
  let (gh, p) ← rdU16Lt bs gCnt p
  return ((vid, gh), p)

@[expose] def decodeBindsLoop (bs : ByteArray) (gCnt : Nat) :=
  decodeListWith (decodeBinding bs gCnt)

@[expose] def decodeU16List (bs : ByteArray) := decodeListWith (rdU16 bs)

@[expose] def decodeDerivEntry (bs : ByteArray) (gCnt pos : Nat) :
    Option (DerivTapeEntry × Nat) := do
  let (idx, p) ← rdU16 bs pos
  let (n, p) ← rdU8 bs p
  wireGuard (n.toNat ≤ MAX_BINDS_PER_STEP)
  let (binds, p) ← decodeBindsLoop bs gCnt n.toNat p []
  let (k, p) ← rdU8 bs p
  wireGuard (k.toNat ≤ MAX_ARITY)
  let (idxs, p) ← decodeU16List bs k.toNat p []
  let (concl, p) ← rdU16Lt bs gCnt p
  return (⟨idx, binds, idxs, concl⟩, p)

@[expose] def decodeDerivStepsLoop (bs : ByteArray) (gCnt : Nat) :=
  decodeArrayWith (fun _ => decodeDerivEntry bs gCnt)

mutual
  @[expose] def schemaSize : SchemaTerm → Nat
    | .mvar _ => 1
    | .sym _ args => 1 + schemaListSize args
  @[expose] def schemaListSize : List SchemaTerm → Nat
    | [] => 0
    | t :: ts => schemaSize t + schemaListSize ts
end

@[expose] def AurmBundle.schemaCount (b : AurmBundle) : Nat :=
  b.rules.foldl (fun n r => n + schemaSize r.conclusion + schemaListSize r.premises) 0

@[expose] def AurmBundle.edgeCount (b : AurmBundle) : Nat :=
  b.camNodes.foldl (fun n t => n + (camKids t).length) 0

@[expose] def AurmBundle.hasPoly (b : AurmBundle) : Bool :=
  b.convSteps.toList.any fun s => match s with | .normPolyEq .. => true | _ => false

/-- Logical SpaceBank charge. Includes the bounded monomial workspace whenever
polynomial reflection is used. The C static reservation is measured separately. -/
@[expose] def AurmBundle.usedArenaBytes (b : AurmBundle) (inputBytes : Nat) : Nat :=
  inputBytes + b.camNodes.size * 48 + b.edgeCount * 10 +
  b.envEntries.size * 8 + b.convSteps.size * 4 +
  b.groundArena.nodes.size * 24 + b.rules.length * 28 + b.schemaCount * 10 +
  b.derivSteps.size * 2 + (if b.hasPoly then 49152 else 0)

/-- Exact number of ambient binders required by each node. An environment
body must require zero, otherwise unfolding under a binder captures a variable. -/
@[expose] def closedEnvBodies (nodes : Array AurmCamNode) (env : Array AurmEnvEntry) : Bool :=
  if env.isEmpty then true else
  let depth := nodes.foldl (fun (ds : Array Nat) nd =>
    ds.push (match nd with
      | .bvar i _ => i + 1
      | .opNode _ kids _ _ => kids.foldl (fun d (k, h) =>
          max d ((ds[h]?.getD (k + 1)) - k)) 0)) #[]
  env.toList.all (fun e => depth[e.bodyH]? == some 0)

/-- The rule section occupies [start, stop), including the u16 rule count.
Record the two cursors in the same pass as quota and wire validation. -/
@[expose] def decodeAurmWithBounds (expectedFlags : UInt8) (bs : ByteArray) :
    Option (AurmBundle × Nat × Nat) := do
  wireGuard (bs.size ≤ MAX_INPUT_BYTES)
  let (magic, p) ← rdU32 bs 0
  let (ver, p) ← rdU16 bs p
  let (trust, p) ← rdU8 bs p
  let maxTrust ← execModelOfU8 trust
  let (flags, p) ← rdU8 bs p
  let (maxArenaBytes, p) ← rdU32 bs p
  let (lobBudget, p) ← rdU32 bs p
  let (reserved, p) ← rdU32 bs p
  wireGuard (magic == AURM_MAGIC.toNat && ver == AURM_VERSION && decide (flags = expectedFlags) &&
    reserved == 0 && maxArenaBytes ≤ AURM_MAX_ARENA_BYTES)
  let (nc, p) ← rdU16 bs p
  wireGuard (nc ≤ MAX_CAM_NODES)
  let (camNodes, p) ← decodeCamNodesLoop bs nc p #[]
  let (ne, p) ← rdU16 bs p
  wireGuard (ne ≤ MAX_ENV_ENTRIES)
  let (envEntries, p) ← decodeEnvLoop bs nc ne p #[]
  wireGuard (closedEnvBodies camNodes envEntries)
  let (nv, p) ← rdU16 bs p
  let (targetConvLhsH, p) ← rdU16 bs p
  let (targetConvRhsH, p) ← rdU16 bs p
  wireGuard (0 < nv && nv ≤ MAX_CONV_STEPS && targetConvLhsH < nc && targetConvRhsH < nc)
  let (convSteps, p) ← decodeConvStepsLoop bs nc nv p #[]
  let (ng, p) ← rdU16 bs p
  wireGuard (ng ≤ MAX_GNODES)
  let (nodes, p) ← decodeGNodesLoop bs ng p #[]
  let start := p
  let (nr, p) ← rdU16 bs p
  wireGuard (nr ≤ MAX_RULES)
  let (rules, p) ← decodeRulesLoop bs nr p []
  let stop := p
  let (nd, p) ← rdU16 bs p
  let (targetConclH, p) ← rdU16 bs p
  wireGuard (0 < nd && nd ≤ MAX_DERIV_STEPS && targetConclH < ng)
  let (derivSteps, p) ← decodeDerivStepsLoop bs ng nd p #[]
  let b : AurmBundle :=
    ⟨maxTrust, maxArenaBytes, lobBudget, camNodes, envEntries, targetConvLhsH,
     targetConvRhsH, convSteps, ⟨nodes⟩, rules, targetConclH, derivSteps⟩
  wireGuard (p == bs.size && b.edgeCount ≤ 2048 && b.schemaCount ≤ 256 &&
    b.usedArenaBytes bs.size ≤ maxArenaBytes)
  return (b, start, stop)

/-- Decode without retaining the rule section cursors. -/
@[expose] def decodeAurmWithFlags (expectedFlags : UInt8) (bs : ByteArray) : Option AurmBundle :=
  (decodeAurmWithBounds expectedFlags bs).map Prod.fst

@[expose] def decodeAurm (bs : ByteArray) : Option AurmBundle := decodeAurmWithFlags 0 bs

@[expose] def encodeEnvEntry (bs : ByteArray) (e : AurmEnvEntry) : ByteArray :=
  wrU8 (wrU8 (wrU16 (wrU32 bs e.symId) e.bodyH) (if e.envSealed then 1 else 0))
    (if e.unfoldAllowed then 1 else 0)

@[expose] def encodeConvStep (bs : ByteArray) : AurmConvStep → ByteArray
  | .refl h => wrU16 (wrU8 bs 0) h
  | .symm p => wrU16 (wrU8 bs 1) p
  | .trans l r => wrU16 (wrU16 (wrU8 bs 2) l) r
  | .prim64Bin op lh rh => wrU16 (wrU16 (wrU8 (wrU8 bs 3) (binPrim64ToU8 op)) lh) rh
  | .deltaUnfold lh rh => wrU16 (wrU16 (wrU8 bs 4) lh) rh
  | .betaCut lh rh => wrU16 (wrU16 (wrU8 bs 5) lh) rh
  | .sweepCong lh rh => wrU16 (wrU16 (wrU8 bs 6) lh) rh
  | .normEval lh rh fuel => wrU16 (wrU16 (wrU16 (wrU8 bs 7) lh) rh) fuel
  | .congKids l r is => is.foldl wrU16 (wrU16 (wrU16 (wrU16 (wrU8 bs 8) l) r) is.length)
  | .normPolyEq l r => wrU16 (wrU16 (wrU8 bs 9) l) r

@[expose] def encodeGNode (bs : ByteArray) (gn : GroundNode) : ByteArray :=
  let bs := wrU8 (wrU32 bs gn.symTag) (UInt8.ofNat gn.childHandles.size)
  gn.childHandles.toList.foldl wrU16 bs

mutual
  @[expose] def encodeSchemaTerm (bs : ByteArray) : SchemaTerm → ByteArray
    | .mvar v => wrU16 (wrU8 bs 0) v
    | .sym tag args =>
      let bs := wrU8 (wrU32 (wrU8 bs 1) tag) (UInt8.ofNat args.length)
      encodeSchemaList bs args

  @[expose] def encodeSchemaList (bs : ByteArray) : List SchemaTerm → ByteArray
    | [] => bs
    | s :: ss => encodeSchemaList (encodeSchemaTerm bs s) ss
end

@[expose] def encodeRule (bs : ByteArray) (r : RuleSchema) : ByteArray :=
  let bs := wrU8 (wrU16 (wrU8 (wrU32 bs r.ruleId) (execModelToU8 r.minTrust)) r.lobStepCost)
    (UInt8.ofNat r.premises.length)
  let bs := encodeSchemaList bs r.premises
  encodeSchemaTerm bs r.conclusion

@[expose] def encodeBinding (bs : ByteArray) (e : Nat × Nat) : ByteArray :=
  wrU16 (wrU16 bs e.1) e.2

@[expose] def encodeDerivEntry (bs : ByteArray) (d : DerivTapeEntry) : ByteArray :=
  let bs := wrU8 (wrU16 bs d.ruleIdx) (UInt8.ofNat d.bindings.length)
  let bs := d.bindings.foldl encodeBinding bs
  let bs := wrU8 bs (UInt8.ofNat d.premIndices.length)
  let bs := d.premIndices.foldl wrU16 bs
  wrU16 bs d.conclHandle

mutual
  @[expose] def schemaFits : SchemaTerm → Bool
    | .mvar v => decide (v < 65536)
    | .sym t xs => t < 4294967296 && xs.length < 256 && schemasFit xs

  @[expose] def schemasFit : List SchemaTerm → Bool
    | [] => true
    | x :: rest => schemaFits x && schemasFit rest
end

@[expose] def stepFits : AurmConvStep → Bool
  | .refl i | .symm i => decide (i < 65536)
  | .trans l r | .prim64Bin _ l r | .deltaUnfold l r | .betaCut l r
  | .sweepCong l r | .normPolyEq l r => l < 65536 && r < 65536
  | .normEval l r f => l < 65536 && r < 65536 && f < 65536
  | .congKids l r is => l < 65536 && r < 65536 && is.length < 65536 &&
    is.all (fun i => i < 65536)

@[expose] def ruleTableFits (rules : List RuleSchema) : Bool :=
  rules.length < 65536 && rules.all
    (fun r => r.ruleId < 4294967296 && r.lobStepCost < 65536 &&
      r.premises.length < 256 && schemasFit r.premises && schemaFits r.conclusion)

/-- Width checks precede every narrowing conversion in the bundle writer.
Malformed in-range inputs still reach the parser for differential tests. -/
@[expose] def AurmBundle.wireFits (b : AurmBundle) : Bool :=
  b.maxArenaBytes < 4294967296 && b.lobBudget < 4294967296 &&
  b.camNodes.size ≤ MAX_CAM_NODES && b.camNodes.toList.all camWidthFits &&
  b.envEntries.size < 65536 && b.envEntries.toList.all
    (fun e => e.symId < 4294967296 && e.bodyH < 65536) &&
  b.convSteps.size < 65536 && b.targetConvLhsH < 65536 && b.targetConvRhsH < 65536 &&
  b.convSteps.toList.all stepFits &&
  b.groundArena.nodes.size < 65536 && b.groundArena.nodes.toList.all
    (fun n => n.symTag < 4294967296 && n.childHandles.size < 256 &&
      n.childHandles.toList.all (fun i => i < 65536)) &&
  ruleTableFits b.rules &&
  b.derivSteps.size < 65536 && b.targetConclH < 65536 && b.derivSteps.toList.all
    (fun d => d.ruleIdx < 65536 && d.conclHandle < 65536 &&
      d.bindings.length < 256 && d.premIndices.length < 256 &&
      d.bindings.all (fun (v, h) => v < 65536 && h < 65536) &&
      d.premIndices.all (fun i => i < 65536))

/-- Canonical little-endian `AURM` v2 binary encoder (matches `decodeAurm` & `c99/aurorac_micro.c`). -/
@[expose] def encodeAurmWithFlags (flags : UInt8) (b : AurmBundle) : ByteArray :=
  if !b.wireFits then .empty else
  let bs : ByteArray := ⟨#[]⟩
  let bs := wrU32 bs AURM_MAGIC.toNat
  let bs := wrU16 bs AURM_VERSION
  let bs := wrU8 bs (execModelToU8 b.maxTrust)
  let bs := wrU8 bs flags
  let bs := wrU32 bs b.maxArenaBytes
  let bs := wrU32 bs b.lobBudget
  let bs := wrU32 bs 0
  let bs := wrU16 bs b.camNodes.size
  let bs := b.camNodes.toList.foldl encodeCamNode bs
  let bs := wrU16 bs b.envEntries.size
  let bs := b.envEntries.toList.foldl encodeEnvEntry bs
  let bs := wrU16 bs b.convSteps.size
  let bs := wrU16 bs b.targetConvLhsH
  let bs := wrU16 bs b.targetConvRhsH
  let bs := b.convSteps.toList.foldl encodeConvStep bs
  let bs := wrU16 bs b.groundArena.nodes.size
  let bs := b.groundArena.nodes.toList.foldl encodeGNode bs
  let bs := wrU16 bs b.rules.length
  let bs := b.rules.foldl encodeRule bs
  let bs := wrU16 bs b.derivSteps.size
  let bs := wrU16 bs b.targetConclH
  b.derivSteps.toList.foldl encodeDerivEntry bs

@[expose] def encodeAurm (b : AurmBundle) : ByteArray := encodeAurmWithFlags 0 b

end Aurora.MicroKernel.AuroracMicro

end
