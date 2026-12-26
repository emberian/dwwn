module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Protocol.Custody.JortsProfile
public import Aurora.Prelude.BoundedXor
public import Aurora.Core.ModesAndGrades
public import Aurora.Exec.KeccakBytes
public import Aurora.Proof.MBP
public import Aurora.Protocol.Pool5

public section
namespace Aurora.Protocol.CustodyAndSettlement

open Aurora.Core
open Aurora.Proof.MBP
open Aurora.Prelude (Hash256 MerkleStep256)

/-! ## Finite enumerations and reversible masks for openings and private queries -/

/-- Constructive explicit bijection between types `α` and `β` (`0 Classical.choice`). -/
structure SimpleEquiv (α β : Type) where
  toFun     : α → β
  invFun    : β → α
  left_inv  : ∀ a : α, invFun (toFun a) = a
  right_inv : ∀ b : β, toFun (invFun b) = b

/-- Inverse of a constructive bijection. -/
@[expose] def SimpleEquiv.symm {α β : Type} (e : SimpleEquiv α β) : SimpleEquiv β α where
  toFun     := e.invFun
  invFun    := e.toFun
  left_inv  := e.right_inv
  right_inv := e.left_inv

/-- Composition of constructive bijections. -/
@[expose] def SimpleEquiv.trans {α β γ : Type}
    (e₁ : SimpleEquiv α β) (e₂ : SimpleEquiv β γ) : SimpleEquiv α γ where
  toFun     := fun a => e₂.toFun (e₁.toFun a)
  invFun    := fun c => e₁.invFun (e₂.invFun c)
  left_inv  := fun a => by rw [e₂.left_inv, e₁.left_inv]
  right_inv := fun c => by rw [e₁.right_inv, e₂.right_inv]

/-- Constructive modular subtraction `x - y mod Q` on `Fin Q` (`0 < Q`), modeling additive
Beaver/BDOZ masked wire openings `d_i = x_i - a_i mod Q`. -/
@[expose] def subModFinQ (Q : Nat) (hQ : 0 < Q) (x y : Fin Q) : Fin Q :=
  ⟨(x.val + Q - y.val) % Q, Nat.mod_lt _ hQ⟩

theorem subModFinQ_involutive (Q : Nat) (hQ : 0 < Q) (x a : Fin Q) :
    subModFinQ Q hQ x (subModFinQ Q hQ x a) = a := by
  apply Fin.ext
  simp only [subModFinQ]
  have hx : x.val < Q := x.isLt
  have ha : a.val < Q := a.isLt
  by_cases hle : a.val ≤ x.val
  · have h1 : (x.val + Q - a.val) % Q = x.val - a.val := by
      have hEq : x.val + Q - a.val = (x.val - a.val) + 1 * Q := by omega
      rw [hEq, Nat.add_mul_mod_self_right]
      exact Nat.mod_eq_of_lt (by omega)
    rw [h1]
    have h2 : x.val + Q - (x.val - a.val) = a.val + 1 * Q := by omega
    rw [h2, Nat.add_mul_mod_self_right]
    exact Nat.mod_eq_of_lt ha
  · have h1 : (x.val + Q - a.val) % Q = x.val + Q - a.val :=
      Nat.mod_eq_of_lt (by omega)
    rw [h1]
    have h2 : x.val + Q - (x.val + Q - a.val) = a.val := by omega
    rw [h2]
    exact Nat.mod_eq_of_lt ha

/-- Uniform Beaver mask bijection over `Fin Q` (`d = x - a mod Q`). -/
@[expose] def maskBijectionFinQ (Q : Nat) (hQ : 0 < Q) (wireSecret : Fin Q) :
    SimpleEquiv (Fin Q) (Fin Q) where
  toFun     := fun a => subModFinQ Q hQ wireSecret a
  invFun    := fun d => subModFinQ Q hQ wireSecret d
  left_inv  := subModFinQ_involutive Q hQ wireSecret
  right_inv := subModFinQ_involutive Q hQ wireSecret

/-- Uniform XOR Beaver/commitment mask bijection over `BitVec w` (`d = x ^^^ a`). -/
@[expose] def maskBijectionBitVec (w : Nat) (wireSecret : BitVec w) :
    SimpleEquiv (BitVec w) (BitVec w) where
  toFun     := fun a => wireSecret ^^^ a
  invFun    := fun d => wireSecret ^^^ d
  left_inv _ := by rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
  right_inv _ := by rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]

/-- Constructive enumeration of `BitVec w` by `Fin (2 ^ w)`. -/
@[expose] def enumBitVec (w : Nat) : SimpleEquiv (Fin (2 ^ w)) (BitVec w) where
  toFun  := fun i => BitVec.ofNat w i.val
  invFun := fun bv => ⟨bv.toNat, bv.isLt⟩
  left_inv i := by
    apply Fin.ext
    simp only [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt i.isLt
  right_inv bv := BitVec.eq_of_toNat_eq (by simp)

/-- Constructive product enumeration `SimpleEquiv (Fin (n * m)) (A × B)` for `0 < m`. -/
@[expose] def enumProd {A B : Type} {n m : Nat} (hm : 0 < m)
    (ea : SimpleEquiv (Fin n) A) (eb : SimpleEquiv (Fin m) B) :
    SimpleEquiv (Fin (n * m)) (A × B) where
  toFun k :=
    (ea.toFun ⟨k.val / m, (Nat.div_lt_iff_lt_mul hm).mpr k.isLt⟩,
     eb.toFun ⟨k.val % m, Nat.mod_lt k.val hm⟩)
  invFun p :=
    ⟨(ea.invFun p.1).val * m + (eb.invFun p.2).val, by
      have hb := (eb.invFun p.2).isLt
      have ha := Nat.mul_le_mul_right m (ea.invFun p.1).isLt
      rw [Nat.succ_mul] at ha
      omega⟩
  left_inv k := by
    simp only [ea.left_inv, eb.left_inv]
    apply Fin.ext
    have hDivMod := Nat.div_add_mod k.val m
    rw [Nat.mul_comm] at hDivMod
    exact hDivMod
  right_inv p := by
    rcases p with ⟨a, b⟩
    let ia := ea.invFun a
    let ib := eb.invFun b
    have hComm : ia.val * m + ib.val = ib.val + m * ia.val := by
      rw [Nat.mul_comm ia.val m, Nat.add_comm]
    have hDiv : (ia.val * m + ib.val) / m = ia.val := by
      rw [hComm, Nat.add_mul_div_left ib.val ia.val hm, Nat.div_eq_of_lt ib.isLt, Nat.zero_add]
    have hMod : (ia.val * m + ib.val) % m = ib.val := by
      rw [hComm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ib.isLt]
    have hFst : (⟨(ia.val * m + ib.val) / m, by rw [hDiv]; exact ia.isLt⟩ : Fin n) = ia :=
      Fin.ext hDiv
    have hSnd : (⟨(ia.val * m + ib.val) % m, Nat.mod_lt _ hm⟩ : Fin m) = ib :=
      Fin.ext hMod
    exact Prod.ext
      (by change ea.toFun _ = a; rw [hFst]; exact ea.right_inv a)
      (by change eb.toFun _ = b; rw [hSnd]; exact eb.right_inv b)

/-- Address format shared with QSAG's native verifier. -/
structure KeccakAdrs where
  profileId : UInt8
  role : UInt8
  keyPair : UInt32
  idx1 : UInt32
  idx2 : UInt32
  deriving DecidableEq, Repr

namespace KeccakAdrs

@[expose] def chainStep (p : JortsProfile) (leaf chain step : UInt32) : KeccakAdrs :=
  ⟨p.profileId, 1, leaf, chain, step⟩

@[expose] def tipFold (p : JortsProfile) (leaf : UInt32) : KeccakAdrs :=
  ⟨p.profileId, 2, leaf, 0, 0⟩

@[expose] def tree (p : JortsProfile) (level parent : UInt32) : KeccakAdrs :=
  ⟨p.profileId, 3, 0, level, parent⟩

@[expose] def le4 (x : UInt32) : List UInt8 :=
  [x.toUInt8, UInt8.ofNat (x.toNat / 256), UInt8.ofNat (x.toNat / 65536),
   UInt8.ofNat (x.toNat / 16777216)]

private theorem le4_inj {x y : UInt32} (h : le4 x = le4 y) : x = y := by
  simp only [le4, List.cons.injEq, and_true] at h
  obtain ⟨h0, h1, h2, h3⟩ := h
  have lo := congrArg UInt8.toNat h0
  have b1 := congrArg UInt8.toNat h1
  have b2 := congrArg UInt8.toNat h2
  have b3 := congrArg UInt8.toNat h3
  simp only [UInt32.toNat_toUInt8, UInt8.toNat_ofNat'] at lo b1 b2 b3
  have hx : x.toNat < 2^32 := x.toBitVec.isLt
  have hy : y.toNat < 2^32 := y.toBitVec.isLt
  exact UInt32.toNat_inj.mp (by omega)

end KeccakAdrs

@[expose] def encodeKeccakAdrs (a : KeccakAdrs) : ByteArray :=
  ([a.profileId, a.role, 0, 0] ++
    (KeccakAdrs.le4 a.keyPair ++ (KeccakAdrs.le4 a.idx1 ++ KeccakAdrs.le4 a.idx2))).toByteArray

theorem encodeKeccakAdrs_size (a : KeccakAdrs) : (encodeKeccakAdrs a).size = 16 := by
  rw [encodeKeccakAdrs, List.size_toByteArray]
  rfl

theorem encodeKeccakAdrs_injective {a b : KeccakAdrs}
    (h : encodeKeccakAdrs a = encodeKeccakAdrs b) : a = b := by
  rw [encodeKeccakAdrs, encodeKeccakAdrs, List.toByteArray_inj] at h
  obtain ⟨hdr, h⟩ := List.append_inj h rfl
  obtain ⟨kp, h⟩ := List.append_inj h rfl
  obtain ⟨i, j⟩ := List.append_inj h rfl
  simp only [List.cons.injEq, and_true] at hdr
  cases a
  cases b
  exact KeccakAdrs.mk.injEq .. |>.mpr
    ⟨hdr.1, hdr.2, KeccakAdrs.le4_inj kp, KeccakAdrs.le4_inj i, KeccakAdrs.le4_inj j⟩

/-- Even with arbitrary, differently sized suffixes, equal sponge inputs
must have the same profile, role and address coordinates. -/
theorem jorts_frame_address {a b : KeccakAdrs} {x y : ByteArray}
    (h : encodeKeccakAdrs a ++ x = encodeKeccakAdrs b ++ y) : a = b := by
  exact encodeKeccakAdrs_injective (ByteArray.append_inj_left h
    ((encodeKeccakAdrs_size a).trans (encodeKeccakAdrs_size b).symm))

theorem jorts_wire_roles_disjoint (p : JortsProfile) (leaf c s level idx : UInt32)
    (x y z : ByteArray) :
    let chain := encodeKeccakAdrs (.chainStep p leaf c s) ++ x
    let tips := encodeKeccakAdrs (.tipFold p leaf) ++ y
    let tree := encodeKeccakAdrs (.tree p level idx) ++ z
    chain ≠ tips ∧ chain ≠ tree ∧ tips ≠ tree := by
  intro chain tips tree
  exact ⟨fun e => (by decide : (1 : UInt8) ≠ 2) (congrArg KeccakAdrs.role (jorts_frame_address e)),
    fun e => (by decide : (1 : UInt8) ≠ 3) (congrArg KeccakAdrs.role (jorts_frame_address e)),
    fun e => (by decide : (2 : UInt8) ≠ 3) (congrArg KeccakAdrs.role (jorts_frame_address e))⟩

/-- A position on which reaching the first codeword from the second would
require going backwards along a chain. -/
@[expose] def JortsDigitDrop (xs ys : List Nat) : Prop :=
  ∃ (i : Nat) (hx : i < xs.length) (hy : i < ys.length), xs[i]'hx < ys[i]'hy

private theorem eq_or_digitDrop (xs ys : List Nat) (len : xs.length = ys.length)
    (s : xs.sum ≤ ys.sum) : xs = ys ∨ JortsDigitDrop xs ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact .inl rfl
    | cons => cases len
  | cons x xs ih =>
    cases ys with
    | nil => cases len
    | cons y ys =>
      cases Nat.lt_or_ge x y with
      | inl h => exact .inr ⟨0, Nat.zero_lt_succ _, Nat.zero_lt_succ _, h⟩
      | inr h =>
        rw [List.sum_cons, List.sum_cons] at s
        have le := Nat.le_of_add_le_add_left (Nat.le_trans (Nat.add_le_add_right h xs.sum) s)
        rcases ih ys (Nat.succ.inj len) le with e | ⟨i, hx, hy, lt⟩
        · subst ys
          exact .inl (congrArg (· :: xs) (Nat.le_antisymm (Nat.le_of_add_le_add_right s) h))
        · exact .inr ⟨i+1, Nat.succ_lt_succ hx, Nat.succ_lt_succ hy, lt⟩

/-- Equal length is essential, as appending a zero preserves the sum. -/
theorem targetSum_strict_incomparable {xs ys : List Nat} {T : Nat}
    (len : xs.length = ys.length) (ne : xs ≠ ys) (hx : xs.sum = T) (hy : ys.sum = T) :
    JortsDigitDrop xs ys :=
  (eq_or_digitDrop xs ys len (Nat.le_of_eq (hx.trans hy.symm))).resolve_left ne

theorem jorts_digit_drop_witness :
    JortsDigitDrop [7,8] [8,7] ∧ JortsDigitDrop [8,7] [7,8] :=
  ⟨targetSum_strict_incomparable (T := 15) rfl (by decide) rfl rfl,
   targetSum_strict_incomparable (T := 15) rfl (by decide) rfl rfl⟩

open Aurora.Exec.KeccakDuplexMerkle (keccak256Bytes hash256ToBytes getU64LE)

/-- Low-order digits first. The five-bit case crosses byte boundaries.
The last read is zero-extended and masked to exactly one digit. -/
@[expose] def jortsWireDigits (p : JortsProfile) (seed root : ByteArray)
    (msg : Hash256) (sig : ByteArray) (leaf ctr : UInt32) : List Nat :=
  let salt := sig.extract (p.leafBytes + 4) p.chainsOff
  let bind := keccak256Bytes (encodeKeccakAdrs ⟨p.profileId, 5, leaf, 0, 0⟩ ++
    (seed ++ root ++ salt ++ hash256ToBytes msg))
  let grind := keccak256Bytes (encodeKeccakAdrs ⟨p.profileId, 4, leaf, 0, ctr⟩ ++
    (seed ++ hash256ToBytes bind))
  let cw := (hash256ToBytes grind).extract 0 p.nBytes
  (List.range p.chains).map fun i =>
    let bit := i * p.log2W
    (getU64LE cw (bit / 8)).toNat / 2 ^ (bit % 8) % p.w

@[expose] def jortsAdvance {α : Type} (step : Nat → α → α) : Nat → Nat → α → α
  | _, 0, x => x
  | i, n+1, x => jortsAdvance step (i+1) n (step i x)

@[expose] def jortsWireHash (p : JortsProfile) (a : KeccakAdrs)
    (seed payload : ByteArray) : ByteArray :=
  (hash256ToBytes (keccak256Bytes (encodeKeccakAdrs a ++ (seed ++ payload)))).extract 0 p.nBytes

/-- The WOTS leaf hashes the concatenation of all completed chain tips in
one sponge call. Each parent address uses the level and index of the parent. -/
@[expose] def jortsWireRoot (p : JortsProfile) (seed sig : ByteArray)
    (leaf : UInt32) (digits : List Nat) : ByteArray :=
  let tips := digits.zipIdx.foldl (fun buf pair =>
    let (digit, chain) := pair
    let start := p.chainsOff + chain * p.nBytes
    let node := sig.extract start (start + p.nBytes)
    let step := fun i => jortsWireHash p (.chainStep p leaf (UInt32.ofNat chain) (UInt32.ofNat i)) seed
    buf ++ jortsAdvance step digit (p.w - 1 - digit) node) ByteArray.empty
  let commitment := jortsWireHash p (.tipFold p leaf) seed tips
  (List.range p.height).foldl (fun cur level =>
    let start := p.pathOff + level * p.nBytes
    let sibling := sig.extract start (start + p.nBytes)
    let idx := leaf.toNat / 2 ^ level
    let children := if idx % 2 = 0 then cur ++ sibling else sibling ++ cur
    jortsWireHash p (.tree p (UInt32.ofNat level) (UInt32.ofNat (idx / 2))) seed children)
    commitment

@[expose] def jortsWireLeaf (p : JortsProfile) (sig : ByteArray) : UInt32 :=
  if p.height = 0 then 0 else (getU64LE sig 0).toUInt32

@[expose] def jortsWireCodeword (p : JortsProfile) (seed root : ByteArray)
    (msg : Hash256) (sig : ByteArray) : List Nat :=
  jortsWireDigits p seed root msg sig (jortsWireLeaf p sig) (getU64LE sig p.leafBytes).toUInt32

/-- Exact-length, profile-selected signature verification using Keccak-256
with the 0x01 suffix. Only the codeword and node hashes truncate to n bytes. -/
@[expose] def verifyJortsKeccakWire (p : JortsProfile) (seed root : ByteArray)
    (msg : Hash256) (sig : ByteArray) : Bool :=
  (seed.size == p.nBytes) && (root.size == p.nBytes) && (sig.size == p.wireBytes) &&
  (jortsWireLeaf p sig).toNat < 2 ^ p.height &&
  (getU64LE sig p.leafBytes).toUInt32.toNat < p.grindLimit &&
  (let digits := jortsWireCodeword p seed root msg sig
   (digits.sum == p.targetSum) && (jortsWireRoot p seed sig (jortsWireLeaf p sig) digits == root))

theorem jorts_wire_accepted (p : JortsProfile) (seed root : ByteArray)
    (msg : Hash256) (sig : ByteArray) (ok : verifyJortsKeccakWire p seed root msg sig = true) :
    let xs := jortsWireCodeword p seed root msg sig
    sig.size = p.wireBytes ∧ (jortsWireLeaf p sig).toNat < 2 ^ p.height ∧
    xs.length = p.chains ∧ xs.sum = p.targetSum ∧ ∀ x ∈ xs, x < p.w := by
  simp only [verifyJortsKeccakWire, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨_, size⟩, leaf⟩, _⟩, total, _⟩ := ok
  refine ⟨size, leaf, ?_, total, ?_⟩
  · exact (List.length_map ..).trans List.length_range
  · intro x hx
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
    exact Nat.mod_lt _ (Nat.pow_pos (by decide))

private theorem jorts_steps_aux (w : Nat) (xs : List Nat) (bound : ∀ x ∈ xs, x < w) :
    (xs.map (fun d => w - 1 - d)).sum + xs.sum = xs.length * (w - 1) := by
  induction xs with
  | nil => simp only [List.map_nil, List.sum_nil, List.length_nil, Nat.zero_mul, Nat.zero_add]
  | cons x xs ih =>
    have hx := bound x List.mem_cons_self
    have rest := ih (fun y h => bound y (List.mem_cons_of_mem x h))
    rw [List.map_cons, List.sum_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

/-- The chain loop performs the profile's exact hash budget for every
accepted wire, independently of how the steps are distributed. -/
theorem jorts_wire_exact_chain_steps (p : JortsProfile) (seed root : ByteArray)
    (msg : Hash256) (sig : ByteArray) (ok : verifyJortsKeccakWire p seed root msg sig = true) :
    ((jortsWireCodeword p seed root msg sig).map (fun d => p.w - 1 - d)).sum = p.verifySteps := by
  obtain ⟨_, _, len, total, bound⟩ := jorts_wire_accepted _ _ _ _ _ ok
  have e := jorts_steps_aux p.w _ bound
  rw [len, total] at e
  rw [JortsProfile.verifySteps, ← e, Nat.add_sub_cancel]

theorem jorts_accepted_codewords_incomparable (p : JortsProfile) (seed root : ByteArray)
    (m₁ m₂ : Hash256) (s₁ s₂ : ByteArray)
    (h₁ : verifyJortsKeccakWire p seed root m₁ s₁ = true)
    (h₂ : verifyJortsKeccakWire p seed root m₂ s₂ = true) :
    let x := jortsWireCodeword p seed root m₁ s₁
    let y := jortsWireCodeword p seed root m₂ s₂
    x ≠ y → JortsDigitDrop x y ∧ JortsDigitDrop y x := by
  intro x y ne
  obtain ⟨_, _, lx, tx, _⟩ := jorts_wire_accepted _ _ _ _ _ h₁
  obtain ⟨_, _, ly, ty, _⟩ := jorts_wire_accepted _ _ _ _ _ h₂
  exact ⟨targetSum_strict_incomparable (lx.trans ly.symm) ne tx ty,
    targetSum_strict_incomparable (ly.trans lx.symm) ne.symm ty tx⟩

/-! ## Standard128 abstract pair-compression API and receipts

This interface retains the 64-bit counter used by the abstract replay
theorem. The concrete 32-bit counter and salt are parsed by
`verifyJortsKeccakWire`. -/

/-- Standard128 geometry. All 256 bits become 64 base-16 digits. -/
@[expose] def jortsChainCount : Nat := std128Jorts.chains
@[expose] def jortsWinternitzW : Nat := std128Jorts.w
@[expose] def jortsTargetSum : Nat := std128Jorts.targetSum
@[expose] def jortsHeight : Nat := std128Jorts.height

abbrev HashCall := Hash256 × Hash256

@[expose] def CollisionPairOn (H : Hash256 → Hash256 → Hash256) (a b : HashCall) : Prop :=
  a ≠ b ∧ H a.1 a.2 = H b.1 b.2

/-- Return the inner calls if they already agree, otherwise return the outer calls. -/
@[expose] def tweakCollisionPair (H : Hash256 → Hash256 → Hash256)
    (seed t u x y : Hash256) : HashCall × HashCall :=
  if H seed t = H seed u then ((seed,t), (seed,u))
  else ((H seed t,x), (H seed u,y))

/-- The abstract pair hash has room for three full 64-bit coordinates.
The last lane reserves a separate tag for each operation. -/
@[expose] def jortsRoleWord (role : UInt8) (i j k : Nat) : Hash256 :=
  ⟨UInt64.ofNat i, UInt64.ofNat j, UInt64.ofNat k, 0x4A4F525453320000 + role.toUInt64⟩

@[expose] def jortsTweakWord (leafIdx chainIdx stepIdx : Nat) : Hash256 :=
  jortsRoleWord (KeccakAdrs.chainStep std128Jorts 0 0 0).role leafIdx chainIdx stepIdx

/-- Prefix-disjoint tweakable chain hash `tweakHash(pkSeed, leafIdx, chainIdx, stepIdx, val)`. -/
@[expose] def tweakHash (H : Hash256 → Hash256 → Hash256)
    (pkSeed : Hash256) (leafIdx chainIdx stepIdx : Nat) (val : Hash256) : Hash256 :=
  H (H pkSeed (jortsTweakWord leafIdx chainIdx stepIdx)) val

/-- **`JortsKeccak256` Tweak Domain Disjointness (`jortsKeccak_tweak_domain_disjoint`):**
Any two distinct `(leafIdx, chainIdx, stepIdx)` triples within `64`-bit range produce distinct
tweak words and cannot collide under `tweakHash` unless they witness a 256-bit collision in `H`. -/
theorem jortsKeccak_tweak_domain_disjoint (H : Hash256 → Hash256 → Hash256)
    (pkSeed val₁ val₂ : Hash256)
    (l₁ c₁ s₁ l₂ c₂ s₂ : Nat)
    (hl₁ : l₁ < 2 ^ 64) (hc₁ : c₁ < 2 ^ 64) (hs₁ : s₁ < 2 ^ 64)
    (hl₂ : l₂ < 2 ^ 64) (hc₂ : c₂ < 2 ^ 64) (hs₂ : s₂ < 2 ^ 64)
    (hDiff : l₁ ≠ l₂ ∨ c₁ ≠ c₂ ∨ s₁ ≠ s₂)
    (hEq : tweakHash H pkSeed l₁ c₁ s₁ val₁ = tweakHash H pkSeed l₂ c₂ s₂ val₂) :
    let p := tweakCollisionPair H pkSeed (jortsTweakWord l₁ c₁ s₁) (jortsTweakWord l₂ c₂ s₂) val₁ val₂
    CollisionPairOn H p.1 p.2 := by
  intro p

  have hTweakNe : jortsTweakWord l₁ c₁ s₁ ≠ jortsTweakWord l₂ c₂ s₂ := by
    intro hW
    have hw0 : (UInt64.ofNat l₁).toNat = (UInt64.ofNat l₂).toNat :=
      congrArg (fun h => h.w0.toNat) hW
    have hw1 : (UInt64.ofNat c₁).toNat = (UInt64.ofNat c₂).toNat :=
      congrArg (fun h => h.w1.toNat) hW
    have hw2 : (UInt64.ofNat s₁).toNat = (UInt64.ofNat s₂).toNat :=
      congrArg (fun h => h.w2.toNat) hW
    rw [UInt64.toNat_ofNat', UInt64.toNat_ofNat', Nat.mod_eq_of_lt hl₁, Nat.mod_eq_of_lt hl₂] at hw0
    rw [UInt64.toNat_ofNat', UInt64.toNat_ofNat', Nat.mod_eq_of_lt hc₁, Nat.mod_eq_of_lt hc₂] at hw1
    rw [UInt64.toNat_ofNat', UInt64.toNat_ofNat', Nat.mod_eq_of_lt hs₁, Nat.mod_eq_of_lt hs₂] at hw2
    rcases hDiff with hL | hC | hS
    · exact hL hw0
    · exact hC hw1
    · exact hS hw2
  unfold tweakHash at hEq
  dsimp only [p, tweakCollisionPair]
  split
  · rename_i he
    exact ⟨fun e => hTweakNe (congrArg Prod.snd e), he⟩
  · rename_i hn
    exact ⟨fun e => hn (congrArg Prod.fst e), hEq⟩

/-- Advance one Winternitz hash chain by `steps` steps starting at `startStep`. -/
@[expose] def evalWotsChain (H : Hash256 → Hash256 → Hash256)
    (pkSeed : Hash256) (leafIdx chainIdx : Nat) : Nat → Nat → Hash256 → Hash256 :=
  jortsAdvance (tweakHash H pkSeed leafIdx chainIdx)

/-- Tree orientation is authenticated independently by `indexedPathOk`. -/
@[expose] def jortsPairRoot (H : Hash256 → Hash256 → Hash256)
    (seed : Hash256) : Nat → Nat → Hash256 → List MerkleStep256 → Hash256
  | _, _, cur, [] => cur
  | idx, level, cur, step :: rest =>
    let role := (KeccakAdrs.tree std128Jorts 0 0).role
    let key := H seed (jortsRoleWord role 0 level (idx / 2))
    let parent := if step.isRight then H (H key cur) step.sibling else H (H key step.sibling) cur
    jortsPairRoot H seed (idx / 2) (level+1) parent rest

/-- Fold all 64 Winternitz chain tips into the WOTS leaf commitment. -/
@[expose] def foldJortsChains (H : Hash256 → Hash256 → Hash256)
    (pkSeed : Hash256) (leafIdx : Nat) : Nat → Hash256 → List (Nat × Hash256) → Hash256
  | _, acc, [] => acc
  | cIdx, acc, (digit, sigNode) :: rest =>
    let tip := evalWotsChain H pkSeed leafIdx cIdx digit (jortsWinternitzW - 1 - digit) sigNode
    let role := (KeccakAdrs.tipFold std128Jorts 0).role
    let key := H pkSeed (jortsRoleWord role leafIdx cIdx 0)
    foldJortsChains H pkSeed leafIdx (cIdx + 1) (H (H key acc) tip) rest

@[expose] def prependNibbles : Nat → Nat → List Nat → List Nat
  | 0, _, tail => tail
  | n+1, x, tail => x % 16 :: prependNibbles n (x / 16) tail

private theorem prependNibbles_inj (n x y : Nat) (xs ys : List Nat)
    (hx : x < 16^n) (hy : y < 16^n)
    (he : prependNibbles n x xs = prependNibbles n y ys) : x = y ∧ xs = ys := by
  induction n generalizing x y with
  | zero =>
    simp only [Nat.pow_zero, prependNibbles] at *
    exact ⟨by omega, he⟩
  | succ n ih =>
    rw [Nat.pow_succ] at hx hy
    simp only [prependNibbles, List.cons.injEq] at he
    obtain ⟨hd, ht⟩ := ih (x/16) (y/16) (by omega) (by omega) he.2
    exact ⟨by omega, ht⟩

@[expose] def digestDigits (h : Hash256) : List Nat :=
  prependNibbles 16 h.w0.toNat (prependNibbles 16 h.w1.toNat
    (prependNibbles 16 h.w2.toNat (prependNibbles 16 h.w3.toNat [])))

private theorem digestDigits_inj (x y : Hash256) (he : digestDigits x = digestDigits y) : x = y := by
  have bound (u : UInt64) : u.toNat < 16^16 := u.toBitVec.isLt
  obtain ⟨h0, h⟩ := prependNibbles_inj 16 _ _ _ _ (bound x.w0) (bound y.w0) he
  obtain ⟨h1, h⟩ := prependNibbles_inj 16 _ _ _ _ (bound x.w1) (bound y.w1) h
  obtain ⟨h2, h⟩ := prependNibbles_inj 16 _ _ _ _ (bound x.w2) (bound y.w2) h
  obtain ⟨h3, _⟩ := prependNibbles_inj 16 _ _ _ _ (bound x.w3) (bound y.w3) h
  have e0 := UInt64.toNat_inj.mp h0
  have e1 := UInt64.toNat_inj.mp h1
  have e2 := UInt64.toNat_inj.mp h2
  have e3 := UInt64.toNat_inj.mp h3
  cases x
  cases y
  simp only [Aurora.Prelude.Hash256.mk.injEq]
  exact ⟨e0,e1,e2,e3⟩

@[expose] def jortsMessageKey (H : Hash256 → Hash256 → Hash256)
    (seed : Hash256) (idx : Nat) (ctr : UInt64) : Hash256 :=
  H seed ⟨UInt64.ofNat idx, ctr, 0, 0x4A4F52544D534731⟩

@[expose] def deriveDigits (H : Hash256 → Hash256 → Hash256)
    (seed : Hash256) (idx : Nat) (msg : Hash256) (ctr : UInt64) : List Nat :=
  digestDigits (H (jortsMessageKey H seed idx ctr) msg)

structure JortsSignature where
  leafIdx : Nat
  grindingCtr : UInt64
  sigChains : List (Nat × Hash256)
  merklePath : List MerkleStep256
  deriving DecidableEq, Repr

@[expose] def verifyJortsKeccak1Tx (H : Hash256 → Hash256 → Hash256)
    (pkSeed expectedRoot msgDigest : Hash256) (sig : JortsSignature) : Bool :=
  let digits := sig.sigChains.map Prod.fst
  (digits.sum == jortsTargetSum) &&
  (digits == deriveDigits H pkSeed sig.leafIdx msgDigest sig.grindingCtr) &&
  (digits.length == jortsChainCount) && digits.all (· < jortsWinternitzW) &&
  (sig.merklePath.length == jortsHeight) && indexedPathOk sig.leafIdx sig.merklePath &&
  (jortsPairRoot H pkSeed sig.leafIdx 0
    (foldJortsChains H pkSeed sig.leafIdx 0 pkSeed sig.sigChains) sig.merklePath == expectedRoot)

theorem jorts_message_replay_rejected (H : Hash256 → Hash256 → Hash256)
    (seed root m₁ m₂ : Hash256) (sig : JortsSignature) (hne : m₁ ≠ m₂)
    (ok : verifyJortsKeccak1Tx H seed root m₁ sig = true) :
    let key := jortsMessageKey H seed sig.leafIdx sig.grindingCtr
    verifyJortsKeccak1Tx H seed root m₂ sig = false ∨ CollisionPairOn H (key,m₁) (key,m₂) := by
  intro key
  cases h : verifyJortsKeccak1Tx H seed root m₂ sig with
  | false => exact .inl rfl
  | true =>
    simp only [verifyJortsKeccak1Tx, Bool.and_eq_true, beq_iff_eq] at ok h
    exact .inr ⟨fun e => hne (congrArg Prod.snd e),
      digestDigits_inj _ _ (ok.1.1.1.1.1.2.symm.trans h.1.1.1.1.1.2)⟩

/-- Arbitrary prefix and suffix pick any digit. Even replacing its node
by an arbitrary new value cannot repair a strict increase. -/
theorem jorts_digit_increment_rejected (H : Hash256 → Hash256 → Hash256)
    (seed root msg : Hash256) (sig : JortsSignature) (pre post : List (Nat × Hash256))
    (d : Nat) (x y : Hash256) (splitAt : sig.sigChains = pre ++ (d,x) :: post)
    (ok : verifyJortsKeccak1Tx H seed root msg sig = true) :
    let changed := { sig with sigChains := pre ++ (d+1,y) :: post }
    (changed.sigChains.map Prod.fst).sum ≠ jortsTargetSum ∧
    verifyJortsKeccak1Tx H seed root msg changed = false := by
  intro changed
  simp only [verifyJortsKeccak1Tx, Bool.and_eq_true, beq_iff_eq] at ok
  have hs := ok.1.1.1.1.1.1
  have bad : (changed.sigChains.map Prod.fst).sum ≠ jortsTargetSum := by
    simp only [changed, splitAt, List.map_append, List.map_cons, List.sum_append, List.sum_cons] at hs ⊢
    omega
  exact ⟨bad, by simp only [verifyJortsKeccak1Tx, beq_false_of_ne bad, Bool.false_and]⟩

/-- Distinct receipt type for PQ signature verification (`JortsKeccak256`). -/
structure PqSignatureReceipt where
  pkSeed   : Hash256
  leafIdx  : Nat
  rootHash : Hash256
  deriving DecidableEq, Repr, Inhabited

/-- Distinct receipt type for shielded ZK spend verification (strictly separate from PQ sigs). -/
structure ZkSpendReceipt where
  vkDigest      : Hash256
  nullifierHash : Hash256
  tctRoot       : Hash256
  deriving DecidableEq, Repr, Inhabited

/-- Tagged verification receipt ensuring PQ signature receipts and ZK spend receipts are never conflated. -/
inductive ProtocolReceipt where
  | pqSig   (r : PqSignatureReceipt)
  | zkSpend (r : ZkSpendReceipt)
  deriving DecidableEq, Repr

theorem pqSig_receipt_ne_zkSpend_receipt (p : PqSignatureReceipt) (z : ZkSpendReceipt) :
    ProtocolReceipt.pqSig p ≠ ProtocolReceipt.zkSpend z := by
  intro h
  cases h

set_option maxRecDepth 4096 in
theorem jorts_accepted_and_rejected_witness :
    let H := fun (_ y : Hash256) => y
    let z : Hash256 := ⟨0,0,0,0⟩
    let msg : Hash256 := ⟨0x8888888888888888,0x9999999999999999,0x9999999999999999,0x9999999999999999⟩
    let tail := List.replicate 15 (8,z) ++ List.replicate 48 (9,z)
    let sig : JortsSignature := ⟨0,0,(8,z) :: tail,List.replicate 10 ⟨z,true⟩⟩
    verifyJortsKeccak1Tx H z z msg sig = true ∧
    verifyJortsKeccak1Tx H z z z sig = false ∧
    verifyJortsKeccak1Tx H z z msg {sig with sigChains := (9,z) :: tail} = false := by
  intro H z msg tail sig
  have ok : verifyJortsKeccak1Tx H z z msg sig = true := by
    unfold verifyJortsKeccak1Tx
    dsimp only
    apply Bool.and_eq_true_iff.mpr
    refine ⟨by decide +kernel, ?_⟩
    change (z == z) = true
    exact beq_self_eq_true _
  have ne : msg ≠ z := fun e =>
    absurd (congrArg Hash256.w0 e) (by decide : (0x8888888888888888 : UInt64) ≠ 0)
  have noReplay := jorts_message_replay_rejected H z z msg z sig ne ok
  exact ⟨ok, noReplay.resolve_right (fun h => ne h.2),
    (jorts_digit_increment_rejected H z z msg sig [] tail 8 z z rfl ok).2⟩

/-! ## Epoch retrieval, witness shares and transcript openings -/

/-- Uniform mask for one non-colluding server, and the same mask with
exactly the target bit toggled for the other server. -/
@[expose] def epochPirGenQueries {n : Nat} (target : Fin n) (pad : Fin n → Bool) :
    (Fin n → Bool) × (Fin n → Bool) :=
  (pad, fun i => if i = target then !(pad i) else pad i)

@[expose] def epochPirServerAnswer {w : Nat} : {n : Nat} →
    (Fin n → BitVec w) → (Fin n → Bool) → BitVec w
  | 0, _, _ => 0
  | n+1, db, query =>
    (if query 0 then db 0 else 0) ^^^
      epochPirServerAnswer (n := n) (fun i => db i.succ) (fun i => query i.succ)

/-- Scan with the original row indices, reading the database only for selected rows. -/
@[expose] def epochPirServerAnswerFast {w n : Nat}
    (db : Fin n → BitVec w) (query : Fin n → Bool) : BitVec w :=
  Fin.foldr n (fun i acc => (if query i then db i else 0) ^^^ acc) 0

@[csimp] theorem epochPirServerAnswer_csimp : @epochPirServerAnswer = @epochPirServerAnswerFast := by
  funext w n db query
  unfold epochPirServerAnswerFast
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [epochPirServerAnswer, Fin.foldr_succ]
    exact congrArg (fun acc => (if query 0 then db 0 else 0) ^^^ acc)
      (ih (fun i => db i.succ) (fun i => query i.succ))

@[expose] def epochPirClientDecode {w : Nat} (x y : BitVec w) := x ^^^ y

private theorem xorShuffle {w : Nat} (a b c d : BitVec w) :
    (a ^^^ b) ^^^ (c ^^^ d) = (a ^^^ c) ^^^ (b ^^^ d) := by
  rw [BitVec.xor_assoc, ← BitVec.xor_assoc b c, BitVec.xor_comm b c,
    BitVec.xor_assoc c b, BitVec.xor_assoc]

theorem epochPir_decode_target {w n : Nat} (db : Fin n → BitVec w) (target : Fin n)
    (pad : Fin n → Bool) :
    let q := epochPirGenQueries target pad
    epochPirClientDecode (epochPirServerAnswer db q.1) (epochPirServerAnswer db q.2) = db target := by
  simp only [epochPirGenQueries, epochPirClientDecode]
  induction n with
  | zero => exact Fin.elim0 target
  | succ n ih =>
    induction target using Fin.cases with
    | zero =>
      simp only [epochPirServerAnswer, Fin.succ_ne_zero, ↓reduceIte]
      rw [xorShuffle, BitVec.xor_self, BitVec.xor_zero]
      cases pad 0 <;> simp
    | succ j =>
      simp only [epochPirServerAnswer, Ne.symm (Fin.succ_ne_zero j), Fin.succ_inj, ↓reduceIte]
      rw [xorShuffle, BitVec.xor_self, BitVec.zero_xor]
      exact ih (fun i => db i.succ) j (fun i => pad i.succ)

@[expose] def epochPirMarginal {n : Nat} (server : Bool) (target : Fin n) (pad : Fin n → Bool) :=
  let q := epochPirGenQueries target pad
  if server then q.2 else q.1

theorem epochPir_query_privacy_uniform_mask {n : Nat} (server : Bool) (target : Fin n)
    (mask : Fin n → Bool) :
    epochPirMarginal server target (epochPirMarginal server target mask) = mask := by
  funext i
  cases server <;> by_cases h : i = target <;> simp [epochPirMarginal, epochPirGenQueries, h]

@[expose] def epochPirMaskBijection {n : Nat} (server : Bool) (target : Fin n) :
    SimpleEquiv (Fin n → Bool) (Fin n → Bool) where
  toFun := epochPirMarginal server target
  invFun := epochPirMarginal server target
  left_inv := epochPir_query_privacy_uniform_mask server target
  right_inv := epochPir_query_privacy_uniform_mask server target

theorem epochPir_size_four_regression :
    let q := epochPirGenQueries (1 : Fin 4) (fun i => i == 2)
    let db := fun i : Fin 4 => BitVec.ofNat 8 (i.val + 40)
    epochPirClientDecode (epochPirServerAnswer db q.1) (epochPirServerAnswer db q.2) = 41 := by
  exact epochPir_decode_target _ _ _

/-- The four post-quantum onboarding profiles of `Authmesh`. -/
inductive AuthmeshProfile where
  | stealthKem
  | multiRecipientKem   (groupSize : Nat)
  | thresholdWitnessKem (t n : Nat)
  | cuckooRbe           (treeDepth : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- Submitted `(t, N)` `ThresholdWitnessKem` share carrying its `Π_wf` witness-shortness flag
and 64-byte `seed_i` self-proving attribution witness. -/
structure WitnessKemShare where
  partyId     : UInt64
  seed64      : Hash256 × Hash256
  shareDigest : Hash256
  wfProofOk   : Bool
  deriving DecidableEq, Repr, Inhabited

/-- Deterministic expected share commitment derived from `(gateId, partyId, seed64)`. -/
@[expose] def deriveExpectedKemShare (H : Hash256 → Hash256 → Hash256)
    (gateId : Hash256) (partyId : UInt64) (seed64 : Hash256 × Hash256) : Hash256 :=
  H (H gateId ⟨partyId, 0, 0, 0x574B454D⟩) (H seed64.1 seed64.2)

/-- Self-proving fault attribution predicate for `ThresholdWitnessKem`: slashes iff `Π_wf` fails
or the submitted `shareDigest` disagrees with the `seed64`-derived honest share. -/
@[expose] def slashBadKemShare (H : Hash256 → Hash256 → Hash256)
    (gateId : Hash256) (sh : WitnessKemShare) : Bool :=
  (!sh.wfProofOk) || (sh.shareDigest != deriveExpectedKemShare H gateId sh.partyId sh.seed64)

/-- **Zero False Slashing on `ThresholdWitnessKem` (`slashBadKemShare_never_slashes_honest`):**
An honest share passing `Π_wf` with `shareDigest = deriveExpectedKemShare H gateId partyId seed64`
is never slashed. -/
theorem slashBadKemShare_never_slashes_honest (H : Hash256 → Hash256 → Hash256)
    (gateId : Hash256) (sh : WitnessKemShare)
    (hWf : sh.wfProofOk = true)
    (hMatch : sh.shareDigest = deriveExpectedKemShare H gateId sh.partyId sh.seed64) :
    slashBadKemShare H gateId sh = false := by
  unfold slashBadKemShare
  rw [hWf, hMatch]
  simp only [Bool.not_true, Bool.false_or, bne_self_eq_false]

/-- Any omitted `Π_wf` shortness proof or forged share digest is deterministically caught. -/
theorem slashBadKemShare_catches_fault (H : Hash256 → Hash256 → Hash256)
    (gateId : Hash256) (sh : WitnessKemShare)
    (hFault : sh.wfProofOk = false ∨
              sh.shareDigest ≠ deriveExpectedKemShare H gateId sh.partyId sh.seed64) :
    slashBadKemShare H gateId sh = true := by
  unfold slashBadKemShare
  cases hFault with
  | inl hBadWf =>
    simp only [hBadWf, Bool.not_false, Bool.true_or]
  | inr hBadDig =>
    have hBne : (sh.shareDigest != deriveExpectedKemShare H gateId sh.partyId sh.seed64) = true :=
      bne_iff_ne.mpr hBadDig
    simp only [hBne, Bool.or_true]

/-- Disjoint `pqtlsn` `KeyUpdate` KDF scopes separating `Authorization` headers from SSE bodies. -/
inductive KdfScope where
  | authHeader
  | sseBody
  deriving DecidableEq, Repr, Inhabited

/-- Linear `OpenPermit` phase of `[K_server @ Closed]` in `pqtlsn`. -/
inductive PqtlsnPhase where
  | closed
  | bodyOpened
  deriving DecidableEq, Repr, Inhabited

@[expose] def pqtlsnDomain (scope : KdfScope) : Hash256 :=
  ⟨match scope with | .authHeader => 1 | .sseBody => 2, 0, 0, 0x5051544C⟩

@[expose] def derivePqtlsnScopeKey (H : Hash256 → Hash256 → Hash256)
    (master : Hash256) (scope : KdfScope) : Hash256 := H master (pqtlsnDomain scope)

@[expose] def pqtlsnStreamByte (H : Hash256 → Hash256 → Hash256) (key : Hash256)
    (idx : Nat) : UInt8 := (H key ⟨UInt64.ofNat idx,0,0,0x544C5342⟩).w0.toUInt8

@[expose] def pqtlsnCrypt {n : Nat} (H : Hash256 → Hash256 → Hash256) (key : Hash256)
    (input : Fin n → UInt8) : Fin n → UInt8 :=
  fun i => UInt8.ofBitVec (Aurora.Prelude.BoundedXor.bvXor (input i).toBitVec
    (pqtlsnStreamByte H key i.val).toBitVec)

theorem pqtlsnCrypt_involutive {n : Nat} (H : Hash256 → Hash256 → Hash256)
    (key : Hash256) (input : Fin n → UInt8) : pqtlsnCrypt H key (pqtlsnCrypt H key input) = input := by
  funext i
  simp only [pqtlsnCrypt, UInt8.toBitVec_ofBitVec, Aurora.Prelude.BoundedXor.bvXor_shift_shift,
    UInt8.ofBitVec_toBitVec]

@[expose] def pqtlsnCommit {n : Nat} (H : Hash256 → Hash256 → Hash256)
    (scope : KdfScope) (ct : Fin n → UInt8) : Hash256 :=
  (List.ofFn ct).foldl (fun acc b => H acc ⟨b.toUInt64,0,0,0x4354⟩) (pqtlsnDomain scope)

/-- Private ciphertext store. The prior public commitment binds both ciphertexts
and the body key. A session master and header pad are each used once. -/
structure PqtlsnTranscript (n m : Nat) where
  headerCt : Fin n → UInt8
  bodyCt : Fin m → UInt8
  phase : PqtlsnPhase

structure PqtlsnOpening (m : Nat) where
  headerCommit : Hash256
  bodyCt : Fin m → UInt8
  bodyKey : Hash256

@[expose] def pqtlsnSeal {n m : Nat} (H : Hash256 → Hash256 → Hash256) (master : Hash256)
    (header pad : Fin n → UInt8) (body : Fin m → UInt8) : PqtlsnTranscript n m :=
  ⟨pqtlsnCrypt H (derivePqtlsnScopeKey H master .authHeader) (fun i => pad i ^^^ header i),
    pqtlsnCrypt H (derivePqtlsnScopeKey H master .sseBody) body, .closed⟩

@[expose] def PqtlsnOpening.commitment {m : Nat} (o : PqtlsnOpening m)
    (H : Hash256 → Hash256 → Hash256) : Hash256 :=
  H o.headerCommit (H (pqtlsnCommit H .sseBody o.bodyCt) o.bodyKey)

@[expose] def pqtlsnOpenSseBody {n m : Nat} (H : Hash256 → Hash256 → Hash256)
    (prior bodyKey : Hash256) (tr : PqtlsnTranscript n m) :
    Option (PqtlsnOpening m × PqtlsnPhase) :=
  let out : PqtlsnOpening m := ⟨pqtlsnCommit H .authHeader tr.headerCt, tr.bodyCt, bodyKey⟩
  if tr.phase == .closed && out.commitment H == prior then
    some (out, .bodyOpened)
  else none

@[expose] def pqtlsnPadCoupling {n : Nat} (a b : Fin n → UInt8) (pad : Fin n → UInt8) :=
  fun i => b i ^^^ (a i ^^^ pad i)

/-- For uniform independent header pads the change of pad is a permutation.
Even the stored ciphertext is identical under the coupling, so the entire
body-opening observation agrees, for every prior commitment. -/
theorem pqtlsn_auth_header_remains_hidden_after_body_open {n m : Nat}
    (H : Hash256 → Hash256 → Hash256) (master prior : Hash256)
    (a b pad : Fin n → UInt8) (body : Fin m → UInt8) :
    let k := derivePqtlsnScopeKey H master .sseBody
    let pad' := pqtlsnPadCoupling a b pad
    pqtlsnPadCoupling b a pad' = pad ∧
    pqtlsnOpenSseBody H prior k (pqtlsnSeal H master a pad body) =
      pqtlsnOpenSseBody H prior k (pqtlsnSeal H master b pad' body) ∧
    pqtlsnCrypt H k (pqtlsnSeal H master a pad body).bodyCt = body ∧
    (derivePqtlsnScopeKey H master .authHeader = k →
      CollisionPairOn H (master, pqtlsnDomain .authHeader) (master, pqtlsnDomain .sseBody)) := by
  intro k pad'
  have hc : (fun i => pad' i ^^^ b i) = (fun i => pad i ^^^ a i) := by
    funext i
    rw [UInt8.xor_comm (pad' i), UInt8.xor_comm (pad i)]
    simp only [pad', pqtlsnPadCoupling, ← UInt8.xor_assoc, UInt8.xor_self, UInt8.zero_xor]
  refine ⟨?_, ?_, pqtlsnCrypt_involutive _ _ _, fun he => ⟨?_, he⟩⟩
  · funext i
    have cancel (x y : UInt8) : x ^^^ (x ^^^ y) = y := by
      rw [← UInt8.xor_assoc, UInt8.xor_self, UInt8.zero_xor]
    dsimp only [pad', pqtlsnPadCoupling]
    rw [cancel, cancel]
  · simp only [pqtlsnSeal, hc]
  · intro h
    have he : (1 : UInt64) = 2 := congrArg (fun x : HashCall => x.2.w0) h
    cases he

theorem pqtlsn_open_committed_body {n m : Nat} (H : Hash256 → Hash256 → Hash256)
    (master : Hash256) (a pad : Fin n → UInt8) (body : Fin m → UInt8) :
    let tr := pqtlsnSeal H master a pad body
    let k := derivePqtlsnScopeKey H master .sseBody
    let out : PqtlsnOpening m := ⟨pqtlsnCommit H .authHeader tr.headerCt, tr.bodyCt, k⟩
    pqtlsnOpenSseBody H (out.commitment H) k tr = some (out,PqtlsnPhase.bodyOpened) ∧
    pqtlsnCrypt H k out.bodyCt = body ∧
    ∀ prior, prior ≠ out.commitment H → pqtlsnOpenSseBody H prior k tr = none := by
  intro tr k out
  refine ⟨?_, pqtlsnCrypt_involutive H k body, ?_⟩
  · change (if tr.phase == .closed && out.commitment H == out.commitment H then
      some (out,PqtlsnPhase.bodyOpened) else none) = _
    rw [beq_self_eq_true]
    rfl
  · intro prior hn
    have he : (out.commitment H == prior) = false := beq_false_of_ne (Ne.symm hn)
    change (if tr.phase == .closed && out.commitment H == prior then
      some (out,PqtlsnPhase.bodyOpened) else none) = none
    rw [he, Bool.and_false]
    rfl

theorem pqtlsn_reopen_rejected {n m : Nat} (H : Hash256 → Hash256 → Hash256)
    (prior key : Hash256) (tr : PqtlsnTranscript n m) :
    pqtlsnOpenSseBody H prior key { tr with phase := .bodyOpened } = none := by
  simp [pqtlsnOpenSseBody]

/-! ## Little-endian fields for reconstructed signatures and relay packets -/

@[expose] def leBytes (n x : Nat) : List UInt8 :=
  (List.range n).map fun i => UInt8.ofNat (x >>> (8*i))

theorem leBytes_length (n x : Nat) : (leBytes n x).length = n := by
  simp only [leBytes, List.length_map, List.length_range]

private theorem leBytes_succ (n x : Nat) :
    leBytes (n + 1) x = UInt8.ofNat x :: leBytes n (x >>> 8) := by
  simp only [leBytes, List.range_succ_eq_map, List.map_cons, List.map_map, Nat.mul_zero,
    Nat.shiftRight_zero, Function.comp_def, Nat.mul_succ, ← Nat.shiftRight_add]
  congr 1
  apply List.map_congr_left
  intro i _
  rw [Nat.add_comm]

/-- A bounded little-endian field can be read back independently of its suffix. -/
theorem leBytes_read (n x : Nat) (fit : x < 256 ^ n) :
    (leBytes n x).foldr (fun b acc => b.toNat + 256 * acc) 0 = x := by
  induction n generalizing x with
  | zero =>
    have := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ fit)
    exact this.symm
  | succ n ih =>
    have small : x >>> 8 < 256 ^ n := by
      rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (by decide : 0 < 2 ^ 8)]
      exact Nat.pow_succ 256 n ▸ fit
    rw [leBytes_succ, List.foldr_cons, ih _ small, Nat.shiftRight_eq_div_pow]
    exact Nat.mod_add_div x 256

theorem leBytes_cancel {n x y : Nat} {xs ys : List UInt8}
    (h : leBytes n x ++ xs = leBytes n y ++ ys)
    (hx : x < 256 ^ n) (hy : y < 256 ^ n) : x = y ∧ xs = ys := by
  obtain ⟨eq, tail⟩ := List.append_inj h (by rw [leBytes_length, leBytes_length])
  exact ⟨(leBytes_read n x hx).symm.trans
    ((congrArg (List.foldr (fun b acc => UInt8.toNat b + 256 * acc) 0) eq).trans
      (leBytes_read n y hy)), tail⟩

end Aurora.Protocol.CustodyAndSettlement
end
