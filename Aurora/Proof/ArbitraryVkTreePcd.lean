module
/-
Copyright (c) 2026. Released under the GNU Affero General Public License v3.0.
-/
public import Aurora.Proof.TensorCarryKeyWeight
public import Aurora.Proof.SkewPresBridge
public import Aurora.Exec.JaggedOpening
public import Aurora.Exec.FlatHeap256
meta import Aurora.Proof.TensorCarryKeyWeight
meta import Aurora.Proof.SkewPresBridge
meta import Aurora.Exec.JaggedOpening
meta import Aurora.Exec.FlatHeap256

/-!
# Deferred structure claims on a tree of public receipts

A step is a join with one new leaf. Each join matches the two frontiers by
digest and consumes one sumcheck per common key. The registry is an input
only to the reference sender and the final decider. The verifier owns the
challenge schedule. The finite counting theorem concerns sequential,
independent public coins.
-/

set_option autoImplicit false
set_option backward.match.sparseCases false
public section
namespace Aurora.Proof.ArbitraryVkTreePcd

open Aurora.Prelude Aurora.Core.Syntax Aurora.Proof.FoldCore
open Aurora.Proof.MosaicHolography Aurora.Proof.PresSquares Aurora.Proof.JaggedRound
open Aurora.Proof.TensorCarryKeyWeight
open Aurora.Exec.JaggedOpening (natWords natWords_append_inj)
open Aurora.Exec.KeccakDuplexMerkle (keccakLeafHash256)

/-! ## Registered progression matrices -/

structure ProgressionKey (nu : Nat) where
  off : Nat
  base : Nat
  count : Nat
  strideX : Nat
  strideY : Nat
  mono : Bool
  deriving DecidableEq, Inhabited

variable {nu : Nat} {R : Type}

namespace ProgressionKey

/-- Domain tag, width, five self-delimiting naturals and one mode bit. -/
@[expose] def words (k : ProgressionKey nu) : List UInt64 :=
  0x50524f47564b3031 :: (natWords nu ++ (natWords k.off ++ (natWords k.base ++
    (natWords k.count ++ (natWords k.strideX ++ (natWords k.strideY ++
    [if k.mono then 1 else 0]))))))

theorem words_injective (a b : ProgressionKey nu) (h : a.words = b.words) : a = b := by
  obtain ⟨ao,ab,ac,ax,ay,am⟩ := a
  obtain ⟨bo,bb,bc,bx,by',bm⟩ := b
  dsimp only [words] at h
  have h := List.append_cancel_left (List.cons.inj h).2
  obtain ⟨rfl,h⟩ := natWords_append_inj _ _ _ _ h
  obtain ⟨rfl,h⟩ := natWords_append_inj _ _ _ _ h
  obtain ⟨rfl,h⟩ := natWords_append_inj _ _ _ _ h
  obtain ⟨rfl,h⟩ := natWords_append_inj _ _ _ _ h
  obtain ⟨rfl,h⟩ := natWords_append_inj _ _ _ _ h
  cases am <;> cases bm <;> first | rfl | simp at h

theorem words_width {m : Nat} (a : ProgressionKey nu) (b : ProgressionKey m)
    (h : a.words = b.words) : nu = m :=
  (natWords_append_inj nu m _ _ (List.cons.inj h).2).1

@[expose] def vk (k : ProgressionKey nu) : Hash256 := keccakLeafHash256 k.words.toArray

@[expose] def Collision (a b : ProgressionKey nu) : Prop :=
  a.words ≠ b.words ∧ keccakLeafHash256 a.words.toArray = keccakLeafHash256 b.words.toArray

theorem recover (a b : ProgressionKey nu) (h : a.vk = b.vk) :
    a = b ∨ a.Collision b := by
  by_cases he : a.words = b.words
  · exact .inl (words_injective a b he)
  · exact .inr ⟨he,h⟩

@[expose] def matrix (C : CommRingModel R) (k : ProgressionKey nu) :=
  progressionMatrix C nu k.off k.base k.count k.strideX k.strideY k.mono

end ProgressionKey

abbrev Registry (nu : Nat) := Hash256 → Option (ProgressionKey nu)

@[expose] def registered (keys : List (ProgressionKey nu)) : Registry nu :=
  fun vk => keys.find? (fun k => hash256EqB k.vk vk)

variable (C : CommRingModel R) (reg : Registry nu)

@[expose] def Holds (c : HoloStructureClaim R nu) : Prop :=
  ∃ k, reg c.vk = some k ∧ k.vk = c.vk ∧ c.Holds C (k.matrix C)

@[expose] def discharge [DecidableEq R] (c : HoloStructureClaim R nu) : Bool :=
  match reg c.vk with
  | none => false
  | some k => hash256EqB k.vk c.vk && decide (evalStridedCarryFast C c.alpha c.beta
      k.off k.base k.count k.strideX k.strideY k.mono = c.gamma)

theorem discharge_iff [DecidableEq R] (c : HoloStructureClaim R nu) :
    discharge C reg c = true ↔ Holds C reg c := by
  cases eq : reg c.vk with
  | none => simp [discharge, Holds, eq]
  | some k =>
    simp only [discharge, Holds, eq, Bool.and_eq_true, hash256EqB_eq_true_iff,
      decide_eq_true_eq, Option.some.injEq, HoloStructureClaim.Holds,
      ProgressionKey.matrix, evalStridedCarryFast_eq_mle2 C c.alpha c.beta k.off k.base
        k.count k.strideX k.strideY k.mono]

    exact ⟨fun h => ⟨k,rfl,h⟩, fun ⟨_,e,h⟩ => e.symm ▸ h⟩

/-! ## A pair of private evaluations with a public product -/

section Seals

variable {R : Type} (C : CommRingModel R)

/-- Prover input. Neither factor is a field of the public receipt. -/
structure LeafWitness (R : Type) where
  a : R
  b : R

/-- The product is public, so only the two factors need fresh pads. -/
structure LeafSeal (R : Type) where
  aHat : R
  bHat : R
  cross : R
  deriving DecidableEq, Repr

@[expose] def LeafWitness.factors (w : LeafWitness R) (i : Bool) : R :=
  if i then w.b else w.a

@[expose] def blindLeaf (w : LeafWitness R) (pad : Bool → R) : LeafSeal R :=
  let hats := (codewordMaskedOpening C).maskShift w.factors pad
  ⟨hats false, hats true, sealCCrossMask C w.a w.b (pad false) (pad true) C.zero⟩

/-- Checks the SealC equation. Authenticating the origin of a supplied
cross term against an external commitment is a separate obligation. -/
@[expose] def checkSeal [DecidableEq R] (c : R) (s : LeafSeal R) : Bool :=
  decide (C.ringSub (C.mul s.aHat s.bHat) c = s.cross)

private theorem sealEquation (c : R) (w : LeafWitness R) (pad : Bool → R) :
    let s := blindLeaf C w pad
    C.ringSub (C.mul s.aHat s.bHat) c = s.cross ↔ C.mul w.a w.b = c := by
  have h := sealC_blinded_product_iff C w.a w.b c (pad false) (pad true) C.zero
  dsimp only at h
  rw [C.add_zero, C.add_comm w.a, C.add_comm w.b] at h
  exact h

theorem checkSeal_blindLeaf_iff [DecidableEq R] (c : R) (w : LeafWitness R) (pad : Bool → R) :
    checkSeal C c (blindLeaf C w pad) = true ↔ C.mul w.a w.b = c := by
  rw [checkSeal, decide_eq_true_eq]
  exact sealEquation C c w pad

/-- Translate both pads by the difference of the private evaluations. -/
@[expose] def translateLeafPad (w w' : LeafWitness R) (pad : Bool → R) : Bool → R :=
  let m := codewordMaskedOpening C
  m.unmaskShift w'.factors (m.maskShift w.factors pad)

theorem translateLeafPad_inverse (w w' : LeafWitness R) (pad : Bool → R) :
    translateLeafPad C w' w (translateLeafPad C w w' pad) = pad := by
  dsimp only [translateLeafPad]
  rw [MaskedOpening.right_inv, MaskedOpening.left_inv]

/-- At a fixed public product, the two hats determine the correction.
The translated pads therefore preserve all three transmitted fields. -/
theorem translateLeafPad_exact (c : R) (w w' : LeafWitness R) (pad : Bool → R)
    (hw : C.mul w.a w.b = c) (hw' : C.mul w'.a w'.b = c) :
    blindLeaf C w' (translateLeafPad C w w' pad) = blindLeaf C w pad := by
  let q := translateLeafPad C w w' pad
  have hats := (codewordMaskedOpening C).right_inv w'.factors
    ((codewordMaskedOpening C).maskShift w.factors pad)
  have a : (blindLeaf C w' q).aHat = (blindLeaf C w pad).aHat := congrFun hats false
  have b : (blindLeaf C w' q).bHat = (blindLeaf C w pad).bHat := congrFun hats true
  have e := (sealEquation C c w' q).mpr hw'
  rw [a, b, (sealEquation C c w pad).mpr hw] at e
  have same := congr (congr (congrArg LeafSeal.mk a) b) e.symm
  exact same

/-- Every valid alternate witness has exactly one pad giving this receipt.
The same pad works for every observer of the public fields, including any
fixed context of parent steps and joins. -/
theorem blindLeaf_same_view {V : Type} (c : R) (w w' : LeafWitness R) (pad : Bool → R)
    (view : LeafSeal R → V) (hw : C.mul w.a w.b = c) (hw' : C.mul w'.a w'.b = c) :
    ∃ pad', blindLeaf C w' pad' = blindLeaf C w pad ∧
      view (blindLeaf C w' pad') = view (blindLeaf C w pad) ∧
      ∀ p, blindLeaf C w' p = blindLeaf C w pad → p = pad' := by
  have eq := translateLeafPad_exact C c w w' pad hw hw'
  refine ⟨translateLeafPad C w w' pad, eq, congrArg view eq, ?_⟩
  intro p hp
  apply (maskedOpening_fiber_bijective (codewordMaskedOpening C) w'.factors).1
  funext i
  cases i
  · exact congrArg LeafSeal.aHat (hp.trans eq.symm)
  · exact congrArg LeafSeal.bHat (hp.trans eq.symm)

end Seals

/-! ## Independent public coins for the matching keys -/

section MergeCounting

/-- Charge all continuations after a bad first draw. For the other draws, use the
conditional bound. The weight is the size of the base pool even when the first
draw is itself a whole tape. -/
private theorem chargeFirstDraw {α : Type} (xs : List α) (n : Nat)
    (test : List α → Bool) (bad : α → Bool) (weight first rest : Nat)
    (headBound : (xs.filter bad).length * weight ≤ first * xs.length)
    (tailBound : ∀ x, bad x = false →
      ((coinDraws xs n).filter fun t => test (x :: t)).length * weight ≤
        rest * (coinDraws xs n).length) :
    ((coinDraws xs (n+1)).filter test).length * weight ≤
      (first + rest) * (coinDraws xs (n+1)).length := by
  let d := coinDraws xs n
  have aux (ys : List α) :
      ((ys.flatMap fun x => d.map (x :: ·)).filter test).length * weight ≤
        ((ys.filter bad).length * weight + rest * ys.length) * d.length := by
    induction ys with
    | nil => simp
    | cons x ys ih =>
      rw [List.flatMap_cons, List.filter_append, List.length_append, Nat.add_mul,
        List.filter_map, List.length_map, List.length_cons, Nat.mul_succ]
      cases hx : bad x with
      | true =>
        rw [List.filter_cons_of_pos hx, List.length_cons, Nat.succ_mul]
        have cap := Nat.mul_le_mul_right weight (List.length_filter_le (test ∘ (x :: ·)) d)
        rw [Nat.mul_comm d.length weight] at cap
        simp only [Nat.add_mul] at ih ⊢
        omega
      | false =>
        rw [List.filter_cons_of_neg (by simp [hx])]
        have cap : (d.filter (test ∘ (x :: ·))).length * weight ≤ rest * d.length :=
          tailBound x hx
        simp only [Nat.add_mul] at ih ⊢
        omega
  rw [length_coinDraws_succ, coinDraws_succ, ← Nat.mul_assoc, Nat.add_mul first]
  exact Nat.le_trans (aux xs) (Nat.mul_le_mul_right d.length (Nat.add_le_add_right headBound _))

/-- A merge fixes the key matrix and both incoming claims before drawing the combiner.
The prover can use the combiner and all preceding rounds in each message. -/
structure MergeStrategy (R : Type) (nu : Nat) where
  left : HoloStructureClaim R nu
  right : HoloStructureClaim R nu
  matrix : (Fin nu → Bool) → (Fin nu → Bool) → R
  send : R → Transcript R → R × R

variable {R : Type} [DecidableEq R] {nu : Nat} (C : CommRingModel R) (dom : Cancel C)

/-- Event counted in the proof only. The verifier never evaluates this test. -/
@[expose] def badMerge (s : MergeStrategy R nu) : List R → Bool
  | [] => false
  | rho :: cs =>
    let claims := [(C.one, s.left), (rho, s.right)]
    decide (¬ GoodHoloRho C s.matrix s.left s.right rho) ||
      decide (¬ NoRbrRoundFlip
        ((holoFold_rbrGhost C dom s.left.vk s.matrix claims).Live
          (holoBatchTarget C s.left.vk claims)) (play (s.send rho) cs))

theorem badMerge_bound (s : MergeStrategy R nu) (coins : List R) (nd : coins.Nodup) :
    let d := coinDraws coins (nu + nu + 1)
    (d.filter (badMerge C dom s)).length * coins.length ≤ (4 * nu + 1) * d.length := by
  intro d
  rw [Nat.add_comm (4 * nu)]
  refine chargeFirstDraw coins (nu + nu) (badMerge C dom s)
    (fun rho => decide (¬ GoodHoloRho C s.matrix s.left s.right rho)) coins.length 1 (4 * nu)
    (Nat.mul_le_mul_right _ (holoTwoClaim_notGoodRho_le_one C dom s.matrix s.left s.right coins nd)) ?_
  intro rho ok
  simp only [badMerge, ok, Bool.false_or]
  exact holoFold_rbrFlip_tapes_le C dom s.left.vk s.matrix [(C.one, s.left), (rho, s.right)]
    (s.send rho) coins nd

/-- The next matching key, both inputs, and the prover can depend on all earlier
tapes. No choice at a merge depends on a future tape. -/
@[expose] def anyBadMerge (next : List (List R) → MergeStrategy R nu) :
    List (List R) → List (List R) → Bool
  | _, [] => false
  | history, tape :: tapes =>
    badMerge C dom (next history) tape || anyBadMerge next (history ++ [tape]) tapes

theorem anyBadMerge_of_event (next : List (List R) → MergeStrategy R nu)
    (history tapes p : List (List R)) (rho : R) (cs : List R) (suffix : List (List R))
    (cut : tapes = p ++ (rho :: cs) :: suffix)
    (bad :
      let s := next (history ++ p)
      let claims := [(C.one, s.left), (rho, s.right)]
      ¬ GoodHoloRho C s.matrix s.left s.right rho ∨
      ¬ NoRbrRoundFlip ((holoFold_rbrGhost C dom s.left.vk s.matrix claims).Live
        (holoBatchTarget C s.left.vk claims)) (play (s.send rho) cs)) :
    anyBadMerge C dom next history tapes = true := by
  subst tapes
  induction p generalizing history with
  | nil =>
    rw [List.nil_append, anyBadMerge, Bool.or_eq_true]
    left
    rw [List.append_nil] at bad
    simpa only [badMerge, Bool.or_eq_true, decide_eq_true_eq] using bad
  | cons t ts ih =>
    rw [List.cons_append, anyBadMerge, Bool.or_eq_true]
    right
    apply ih
    rw [List.append_assoc, List.singleton_append]
    exact bad

/-- Additive bound over independent tapes. This counts the union of all the
bad combiners and round flips, including on paths the verifier may reject.
The denominator is the size of a duplicate-free pool of single field elements. -/
theorem independent_merge_bound (next : List (List R) → MergeStrategy R nu)
    (coins : List R) (nd : coins.Nodup) (numSameVkMerges : Nat) :
    let draws := coinDraws (coinDraws coins (nu + nu + 1)) numSameVkMerges
    (draws.filter (anyBadMerge C dom next [])).length * coins.length ≤
      (4 * nu + 1) * numSameVkMerges * draws.length := by
  suffices ∀ history,
      let draws := coinDraws (coinDraws coins (nu + nu + 1)) numSameVkMerges
      (draws.filter (anyBadMerge C dom next history)).length * coins.length ≤
        (4 * nu + 1) * numSameVkMerges * draws.length from this []
  induction numSameVkMerges with
  | zero =>
    intro history draws
    change ([([] : List (List R))].filter (anyBadMerge C dom next history)).length *
      coins.length ≤ _
    rw [List.filter_cons_of_neg (by simp [anyBadMerge]), List.filter_nil, List.length_nil, Nat.zero_mul]
    exact Nat.zero_le _
  | succ n ih =>
    intro history draws
    rw [Nat.mul_succ, Nat.add_comm _ (4 * nu + 1)]
    refine chargeFirstDraw _ n _ _ _ _ _ (badMerge_bound C dom (next history) coins nd) ?_
    intro tape clean
    simp only [anyBadMerge, clean, Bool.false_or]
    exact ih (history ++ [tape])

end MergeCounting

/-! ## Pairing two pending claim lists by digest -/

section Alignment

abbrev PendingVkClaims (R : Type) (nu : Nat) := List (HoloStructureClaim R nu)
abbrev Job (R : Type) (nu : Nat) := HoloStructureClaim R nu × Option (HoloStructureClaim R nu)

variable {R : Type} {nu : Nat}

/-- Remove just the first matching right claim. The other entries keep their order. -/
@[expose] def takeVk (vk : Hash256) :
    PendingVkClaims R nu → Option (HoloStructureClaim R nu) × PendingVkClaims R nu
  | [] => (none, [])
  | y :: ys =>
    if hash256EqB y.vk vk then (some y, ys)
    else
      let (hit, rest) := takeVk vk ys
      (hit, y :: rest)

private theorem takeVk_spec (vk : Hash256) (ys : PendingVkClaims R nu) :
    let (hit, rest) := takeVk vk ys
    (∀ b ∈ hit, b.vk = vk) ∧ (hit.toList ++ rest).Perm ys ∧
    (hit = none → vk ∉ ys.map HoloStructureClaim.vk) := by
  induction ys with
  | nil => simp [takeVk]
  | cons y ys ih =>
    rw [takeVk]
    by_cases h : hash256EqB y.vk vk = true
    · rw [ite_eq_left h]
      exact ⟨by simpa using (hash256EqB_eq_true_iff _ _).mp h, .refl _, by simp⟩
    · rw [ite_eq_right h]
      have neq : y.vk ≠ vk := fun eq => h ((hash256EqB_eq_true_iff _ _).mpr eq)
      dsimp only at ih ⊢
      refine ⟨ih.1, ?_, fun h => ?_⟩
      · refine List.Perm.trans ?_ (ih.2.1.cons y)
        cases (takeVk vk ys).1 with
        | none => exact .refl _
        | some z => exact .swap _ _ _
      · rw [List.map_cons, List.mem_cons]
        exact fun m => m.elim (fun e => neq e.symm) (ih.2.2 h)

/-- An unpaired job passes through. A paired job uses the left claim first. -/
@[expose] def align : PendingVkClaims R nu → PendingVkClaims R nu → List (Job R nu)
  | [], ys => ys.map fun b => (b, none)
  | a :: xs, ys =>
    let (hit, rest) := takeVk a.vk ys
    (a, hit) :: align xs rest

theorem align_match (xs ys : PendingVkClaims R nu) (a b : HoloStructureClaim R nu)
    (h : (a, some b) ∈ align xs ys) : b.vk = a.vk := by
  induction xs generalizing ys with
  | nil => simp [align] at h
  | cons x xs ih =>
    rw [align] at h
    rcases List.mem_cons.mp h with e | m
    · obtain ⟨rfl, eq⟩ := Prod.mk.inj e
      exact (takeVk_spec a.vk ys).1 b eq.symm
    · exact ih _ m

/-- No claim disappears. This equivalence transports both validity and failure
across the grouping operation, even on lists with repeated keys. -/
theorem align_all (P : HoloStructureClaim R nu → Prop) (xs ys : PendingVkClaims R nu) :
    (∀ j ∈ align xs ys, P j.1 ∧ ∀ b ∈ j.2, P b) ↔
      (∀ a ∈ xs, P a) ∧ ∀ b ∈ ys, P b := by
  induction xs generalizing ys with
  | nil => simp [align]
  | cons a xs ih =>
    have rest := (takeVk_spec a.vk ys).2.1
    have cover : (∀ b ∈ ys, P b) ↔
        (∀ b ∈ (takeVk a.vk ys).1, P b) ∧ ∀ b ∈ (takeVk a.vk ys).2, P b := by
      simp only [← rest.mem_iff, List.forall_mem_append, Option.mem_toList, Option.mem_def]
    rw [align]
    dsimp only
    rw [List.forall_mem_cons, ih, List.forall_mem_cons, cover]
    exact ⟨fun h => ⟨⟨h.1.1, h.2.1⟩, h.1.2, h.2.2⟩,
      fun h => ⟨⟨h.1.1, h.2.1⟩, h.1.2, h.2.2⟩⟩

theorem align_keys (xs ys : PendingVkClaims R nu)
    (hx : (xs.map HoloStructureClaim.vk).Nodup) (hy : (ys.map HoloStructureClaim.vk).Nodup) :
    ((align xs ys).map fun j => j.1.vk).Nodup := by
  induction xs generalizing ys with
  | nil => simpa only [align, List.map_map, Function.comp_def] using hy
  | cons a xs ih =>
    obtain ⟨fresh, nd⟩ := List.nodup_cons.mp hx
    have inv := takeVk_spec a.vk ys
    have perm := inv.2.1.map HoloStructureClaim.vk
    have tail : a.vk ∉ (takeVk a.vk ys).2.map HoloStructureClaim.vk ∧
        ((takeVk a.vk ys).2.map HoloStructureClaim.vk).Nodup := by
      have hnd := perm.nodup_iff.mpr hy
      cases h : (takeVk a.vk ys).1 with
      | none =>
        rw [h] at hnd perm
        exact ⟨fun m => inv.2.2 h (perm.mem_iff.mp m), hnd⟩
      | some b =>
        rw [h] at hnd
        change (b.vk :: _).Nodup at hnd
        rw [inv.1 b h] at hnd
        exact List.nodup_cons.mp hnd
    rw [align]
    dsimp only
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih _ nd tail.2⟩
    have absent := (align_all (fun c => c.vk ≠ a.vk) xs (takeVk a.vk ys).2).mpr
      ⟨fun c hc e => fresh (List.mem_map.mpr ⟨c,hc,e⟩),
       fun c hc e => tail.1 (List.mem_map.mpr ⟨c,hc,e⟩)⟩
    intro m
    obtain ⟨j, hj, eq⟩ := List.mem_map.mp m
    exact (absent j hj).1 eq

theorem align_length (xs ys : PendingVkClaims R nu) :
    (align xs ys).length + ((align xs ys).filter fun j => j.2.isSome).length =
      xs.length + ys.length := by
  induction xs generalizing ys with
  | nil =>
    rw [align, List.length_map, List.filter_eq_nil_iff.mpr (by simp), List.length_nil, List.length_nil,
      Nat.zero_add, Nat.add_zero]
  | cons a xs ih =>
    have len := (takeVk_spec a.vk ys).2.1.length_eq
    rw [List.length_append] at len
    specialize ih (takeVk a.vk ys).2
    rw [align]
    dsimp only
    cases h : (takeVk a.vk ys).1 <;>
      simp [h] at len ⊢ <;> omega

end Alignment

/-! ## One join, with a postorder stream of messages -/

abbrev NodePath := List Bool
abbrev Claim (R : Type) (nu : Nat) := HoloStructureClaim R nu

structure Draw (R : Type) (nu : Nat) where
  rho : R
  rounds : Fin (nu + nu) → R

/-- Paths are stored in reverse order. A slot is addressed by its path and
digest, so two merges of the same key at different heights use different slots. -/
abbrev Schedule (R : Type) (nu : Nat) := NodePath → Hash256 → Draw R nu

structure Message (R : Type) where
  rounds : List (R × R)
  gamma : R

abbrev Receipt (R : Type) := List (Message R)

/-- Computed during replay. No key or claimed challenge is read from the wire. -/
structure Merge (R : Type) (nu : Nat) where
  path : NodePath
  left : Claim R nu
  right : Claim R nu
  rho : R
  tr : Transcript R
  gamma : R

@[expose] def batch (a b : Claim R nu) (rho : R) := [(C.one, a), (rho, b)]

variable [DecidableEq R]

@[expose] def Merge.Bad (dom : Cancel C) (e : Merge R nu) : Prop :=
  ∃ k, reg e.left.vk = some k ∧ k.vk = e.left.vk ∧
    (¬ GoodHoloRho C (k.matrix C) e.left e.right e.rho ∨
      ¬ NoRbrRoundFlip ((holoFold_rbrGhost C dom e.left.vk (k.matrix C)
        (batch C e.left e.right e.rho)).Live
        (holoBatchTarget C e.left.vk (batch C e.left e.right e.rho))) e.tr)

@[expose] def Merge.run (e : Merge R nu) :=
  foldHoloStructureClaims C e.left.vk (batch C e.left e.right e.rho) e.tr e.gamma

theorem Merge.backward (dom : Cancel C) (e : Merge R nu) (o : FoldedHoloClaim R nu)
    (same : e.right.vk = e.left.vk) (ran : e.run C = some o)
    (good : Holds C reg o.claim) (clean : ¬ e.Bad C reg dom) :
    Holds C reg e.left ∧ Holds C reg e.right := by
  obtain ⟨k, hk, digest, correct⟩ := good
  have back := foldHoloStructureClaims_converse_sound C dom e.left.vk (k.matrix C)
    (batch C e.left e.right e.rho) e.tr e.gamma o ran correct
  rw [back.1.1] at hk digest
  have both := back.2.2.2.2 e.left e.right e.rho rfl rfl same
    (Classical.byContradiction fun flip => clean ⟨k,hk,digest,.inr flip⟩)
    (Decidable.byContradiction fun bad => clean ⟨k,hk,digest,.inl bad⟩)
  exact ⟨⟨k,hk,digest,both.1⟩, ⟨k,by rw [same,hk],digest.trans same.symm,both.2⟩⟩

structure Replay (R : Type) (nu : Nat) where
  pending : PendingVkClaims R nu
  events : List (Merge R nu)
  rest : Receipt R

variable (coins : Schedule R nu) (p : NodePath)

@[expose] def replayAt (a b : Claim R nu) (m : Message R) : Merge R nu :=
  let d := coins p a.vk
  ⟨p, a, b, d.rho, m.rounds.zip (List.ofFn d.rounds), m.gamma⟩

/-- A single claim passes unchanged, without consuming a message or a coin.
The caller supplies the alignment, so the two digests of a pair agree. -/
@[expose] def checkJobs : List (Job R nu) → Receipt R → Option (Replay R nu)
  | [], ms => some ⟨[], [], ms⟩
  | (a, none) :: js, ms => (checkJobs js ms).map fun s => { s with pending := a :: s.pending }
  | (_, some _) :: _, [] => none
  | (a, some b) :: js, m :: ms =>
    if m.rounds.length = nu + nu then
      let e := replayAt coins p a b m
      (e.run C).bind fun o => (checkJobs js ms).map fun s =>
        ⟨o.claim :: s.pending, e :: s.events, s.rest⟩
    else none

@[expose] def AllValid (xs : PendingVkClaims R nu) := ∀ a ∈ xs, Holds C reg a

theorem checkJobs_spec (dom : Cancel C) (js : List (Job R nu)) (ms : Receipt R)
    (res : Replay R nu)
    (paired : ∀ a b, (a, some b) ∈ js → b.vk = a.vk)
    (ok : checkJobs C coins p js ms = some res) :
    res.pending.map HoloStructureClaim.vk = js.map (fun j => j.1.vk) ∧
    res.events.length = (js.filter fun j => j.2.isSome).length ∧
    (AllValid C reg res.pending → (∀ e ∈ res.events, ¬ e.Bad C reg dom) →
      ∀ j ∈ js, Holds C reg j.1 ∧ ∀ b ∈ j.2, Holds C reg b) := by
  induction js generalizing ms res with
  | nil =>
    rw [checkJobs] at ok
    cases ok
    exact ⟨rfl,rfl,by simp⟩
  | cons j js ih =>
    have pairs := fun a b h => paired a b (.tail _ h)
    obtain ⟨a,_|b⟩ := j
    · rw [checkJobs] at ok
      obtain ⟨s, ran, rfl⟩ := Option.map_eq_some_iff.mp ok
      obtain ⟨keys,n,back⟩ := ih _ _ pairs ran
      refine ⟨by simp only [List.map_cons,keys],n,?_⟩
      intro valid clean
      rw [List.forall_mem_cons]
      exact ⟨⟨valid a (.head _), by simp⟩,back (fun _ h => valid _ (.tail _ h)) clean⟩
    · cases ms with
      | nil => simp [checkJobs] at ok
      | cons m ms =>
        rw [checkJobs] at ok
        split at ok
        · obtain ⟨out, run, next⟩ := Option.bind_eq_some_iff.mp ok
          obtain ⟨s, ran, rfl⟩ := Option.map_eq_some_iff.mp next
          obtain ⟨keys,n,back⟩ := ih _ _ pairs ran
          let e := replayAt coins p a b m
          have key : out.claim.vk = a.vk := by
            rw [(foldHoloStructureClaims_spec C a.vk (batch C a b e.rho) e.tr e.gamma out run).2.1]
          refine ⟨by simp only [List.map_cons,key,keys],by simp [n],?_⟩
          intro valid clean
          have both := e.backward C reg dom out (paired a b (.head _)) run
            (valid _ (.head _)) (clean _ (.head _))
          rw [List.forall_mem_cons]
          exact ⟨⟨both.1,by simp; exact both.2⟩,back (fun _ h => valid _ (.tail _ h))
            (fun _ h => clean _ (.tail _ h))⟩
        · contradiction

/-- Sender result. The flag records precisely the nonzero terminal
weights required at the actual matches, including those below this node. -/
structure Proposal (R : Type) (nu : Nat) where
  pending : PendingVkClaims R nu
  messages : Receipt R
  nonzero : Bool

@[expose] def honestPair (a b : Claim R nu) : Merge R nu :=
  let d := coins p a.vk
  let k := (reg a.vk).getD default
  let ans := proveHoloFold C a.vk (k.matrix C) (batch C a b d.rho) (List.ofFn d.rounds)
  ⟨p,a,b,d.rho,ans.1,ans.2⟩

@[expose] def Merge.output (e : Merge R nu) : Claim R nu :=
  let z := point C (m := nu + nu) e.tr
  ⟨e.left.vk,splitHoloAlpha z,splitHoloBeta z,e.gamma⟩

@[expose] def Merge.nonzero (e : Merge R nu) : Bool :=
  decide (holoBatchEqFast C e.left.vk (batch C e.left e.right e.rho)
    (point C e.tr) ≠ C.zero)

@[expose] def Merge.message (e : Merge R nu) : Message R := ⟨e.tr.map Prod.fst, e.gamma⟩

@[expose] def proposeJobs : List (Job R nu) → Proposal R nu
  | [] => ⟨[],[],true⟩
  | (a,none) :: js =>
    let s := proposeJobs js
    {s with pending := a :: s.pending}
  | (a,some b) :: js =>
    let s := proposeJobs js
    let e := honestPair C reg coins p a b
    ⟨e.output C :: s.pending, e.message :: s.messages, e.nonzero C && s.nonzero⟩

private theorem honestPair_spec (a b : Claim R nu) (same : b.vk = a.vk)
    (ha : Holds C reg a) (hb : Holds C reg b)
    (nz : (honestPair C reg coins p a b).nonzero C = true) :
    let e := honestPair C reg coins p a b
    e.message.rounds.length = nu + nu ∧ replayAt coins p a b e.message = e ∧
      ∃ o, e.run C = some o ∧ o.claim = e.output C ∧ Holds C reg o.claim := by
  intro e
  obtain ⟨k,hk,digest,va⟩ := ha
  obtain ⟨k',hk',_,vb⟩ := hb
  rw [same,hk] at hk'
  cases hk'
  let d := coins p a.vk
  let cs := List.ofFn d.rounds
  let cl := batch C a b d.rho
  have valid : ∀ x ∈ cl, x.2.vk = a.vk → x.2.Holds C (k.matrix C) := by
    intro x hx _
    rcases List.mem_cons.mp hx with rfl | h
    · exact va
    · obtain rfl := List.mem_singleton.mp h
      exact vb
  have he : e = (⟨p,a,b,d.rho,(proveHoloFold C a.vk (k.matrix C) cl cs).1,
      (proveHoloFold C a.vk (k.matrix C) cl cs).2⟩ : Merge R nu) := by
    dsimp only [e,honestPair]
    rw [hk]
    rfl
  have snd : e.tr.map Prod.snd = cs := by
    rw [he]
    exact playFrom_coins _ [] cs
  have len : e.message.rounds.length = nu + nu := by
    have l := congrArg List.length snd
    simpa only [Merge.message,List.length_map,cs,List.length_ofFn] using l
  have wire : replayAt coins p a b e.message = e := by
    change Merge.mk p a b d.rho ((e.tr.map Prod.fst).zip cs) e.gamma = e
    rw [← List.zip_of_prod rfl snd]
    rfl
  change e.nonzero C = true at nz
  rw [he, Merge.nonzero, decide_eq_true_eq] at nz
  obtain ⟨o,h,ko,_,vo⟩ := foldHoloStructureClaims_complete C a.vk (k.matrix C) cl valid
    cs List.length_ofFn nz
  have run : e.run C = some o := by rw [he]; exact h
  refine ⟨len,wire,o,run,?_,k,by rw [ko,hk],digest.trans ko.symm,vo⟩
  exact (foldHoloStructureClaims_spec C e.left.vk (batch C e.left e.right e.rho)
    e.tr e.gamma o run).2.1

theorem checkJobs_complete (js : List (Job R nu)) (tail : Receipt R)
    (paired : ∀ a b, (a, some b) ∈ js → b.vk = a.vk)
    (valid : ∀ j ∈ js, Holds C reg j.1 ∧ ∀ b ∈ j.2, Holds C reg b)
    (nz : (proposeJobs C reg coins p js).nonzero = true) :
    let s := proposeJobs C reg coins p js
    AllValid C reg s.pending ∧ ∃ es, checkJobs C coins p js (s.messages ++ tail) =
      some ⟨s.pending,es,tail⟩ := by
  induction js with
  | nil => exact ⟨by simp [proposeJobs, AllValid],[],rfl⟩
  | cons j js ih =>
    obtain ⟨head,rest⟩ := List.forall_mem_cons.mp valid
    specialize ih (fun a b h => paired a b (.tail _ h)) rest
    obtain ⟨a,_|b⟩ := j
    · obtain ⟨v,es,h⟩ := ih nz
      refine ⟨List.forall_mem_cons.mpr ⟨head.1,v⟩,es,?_⟩
      dsimp only [proposeJobs]
      rw [checkJobs,h]
      rfl
    · simp only [proposeJobs,Bool.and_eq_true] at nz
      obtain ⟨v,es,h⟩ := ih nz.2
      obtain ⟨len,wire,o,run,out,vo⟩ := honestPair_spec C reg coins p a b (paired a b (.head _))
        head.1 (head.2 b rfl) nz.1
      rw [out] at vo
      refine ⟨List.forall_mem_cons.mpr ⟨vo,v⟩,honestPair C reg coins p a b :: es,?_⟩
      dsimp only [proposeJobs]
      rw [List.cons_append,checkJobs,ite_eq_left len]
      dsimp only
      rw [wire,run,Option.bind_some,h,Option.map_some,out]

/-! ## Trees and child frontiers -/

structure Leaf (R : Type) (nu : Nat) where
  claim : Claim R nu
  product : R
  blinded : LeafSeal R
  ram : List RamSlotVal
  inputs : List UInt64

inductive Tree (R : Type) (nu : Nat) where
  | leaf (l : Leaf R nu)
  | join (left right : Tree R nu)

/-- One recursive child and the current local statement. -/
@[expose] def Tree.step (child : Tree R nu) (localStep : Leaf R nu) : Tree R nu :=
  .join child (.leaf localStep)

@[expose] def Tree.leaves : Tree R nu → List (Leaf R nu)
  | .leaf l => [l]
  | .join l r => l.leaves ++ r.leaves

@[expose] def Tree.span (t : Tree R nu) := t.leaves.flatMap Leaf.inputs

omit [DecidableEq R] in
theorem Tree.span_assoc (a b c : Tree R nu) :
    ((a.join b).join c).span = (a.join (b.join c)).span := by
  simp only [span,leaves,List.append_assoc]

/-- Independent statement of the sparse RAM handoffs. -/
@[expose] def Tree.boundary : Tree R nu → Option (List RamSlotVal)
  | .leaf l => if StrictlySortedRamSlots l.ram then some l.ram else none
  | .join l r => l.boundary.bind fun x => r.boundary.bind (mergeSparseRamSlots x)

structure Frontier (R : Type) (nu : Nat) where
  acc : FoldAcc R
  inputs : List UInt64
  pending : PendingVkClaims R nu

structure Checked (R : Type) (nu : Nat) where
  front : Frontier R nu
  events : List (Merge R nu)
  rest : Receipt R

/-- Only the sparse boundary and the accumulated RBR numerator of FoldAcc
are active here. No independent deferred witness bank is admitted. -/
@[expose] def frontier (ram : List RamSlotVal) (cost : Nat) (span : List UInt64)
    (xs : PendingVkClaims R nu) : Frontier R nu :=
  ⟨{SkewPresBridge.emptyFoldAcc with ramBoundary := ram, rbrNum := cost},span,xs⟩

@[expose] def checkLeaf (l : Leaf R nu) (ms : Receipt R) : Option (Checked R nu) :=
  if StrictlySortedRamSlots l.ram && checkSeal C l.product l.blinded then
    some ⟨frontier l.ram 0 l.inputs [l.claim],[],ms⟩
  else none

/-- Both arguments are the computed frontiers of previously verified children.
Local verification has no access to the registry, witness or program tables. -/
@[expose] def checkJoin (x y : Frontier R nu) (ms : Receipt R) : Option (Checked R nu) :=
  (mergeSparseRamSlots x.acc.ramBoundary y.acc.ramBoundary).bind fun ram =>
    (checkJobs C coins p (align x.pending y.pending) ms).map fun s =>
      let cost := x.acc.rbrNum + y.acc.rbrNum + (4 * nu + 1) * s.events.length
      ⟨frontier ram cost (x.inputs ++ y.inputs) s.pending,s.events,s.rest⟩

/-- Postorder replay authenticates both child frontiers before using them.
Only this audit trace records child events. A local join emits its own events. -/
@[expose] def replayTree (coins : Schedule R nu) :
    NodePath → Tree R nu → Receipt R → Option (Checked R nu)
  | _, .leaf l, ms => checkLeaf C l ms
  | path, .join l r, ms =>
    (replayTree coins (false :: path) l ms).bind fun x =>
      (replayTree coins (true :: path) r x.rest).bind fun y =>
        (checkJoin C coins path x.front y.front y.rest).map fun z =>
          { z with events := x.events ++ y.events ++ z.events }

@[expose] def proposeTree (coins : Schedule R nu) : NodePath → Tree R nu → Proposal R nu
  | _, .leaf l => ⟨[l.claim],[],true⟩
  | path, .join l r =>
    let x := proposeTree coins (false :: path) l
    let y := proposeTree coins (true :: path) r
    let z := proposeJobs C reg coins path (align x.pending y.pending)
    ⟨z.pending,x.messages ++ y.messages ++ z.messages,x.nonzero && y.nonzero && z.nonzero⟩

@[expose] def proveTree (t : Tree R nu) : Receipt R := (proposeTree C reg coins [] t).messages

/-- Reject missing registrations, mismatched digests, failed evaluations and
surplus messages. A successful result carries no deferred claim. -/
@[expose] def decideRoot (t : Tree R nu) (ms : Receipt R) : Option (Checked R nu) :=
  (replayTree C coins [] t ms).bind fun z =>
    if z.rest.isEmpty && z.front.pending.all (discharge C reg) then
      some {z with front := {z.front with pending := []}}
    else none

@[expose] def Checked.numSameVkMerges (z : Checked R nu) : Nat := z.events.length

/-- A changed private leaf can be placed under any fixed tree context.
Both the internal replay and the final decision see identical receipts. -/
theorem leaf_same_tree_view (l : Leaf R nu) (place : Leaf R nu → Tree R nu)
    (w w' : LeafWitness R) (pad : Bool → R) (ms : Receipt R)
    (hw : C.mul w.a w.b = l.product) (hw' : C.mul w'.a w'.b = l.product) :
    let make := fun v q => {l with blinded := blindLeaf C v q}
    ∃ q, make w' q = make w pad ∧
      replayTree C coins [] (place (make w' q)) ms = replayTree C coins [] (place (make w pad)) ms ∧
      decideRoot C reg coins (place (make w' q)) ms = decideRoot C reg coins (place (make w pad)) ms := by
  intro make
  obtain ⟨q,_,same,_⟩ := blindLeaf_same_view C l.product w w' pad
    (fun s => {l with blinded := s}) hw hw'
  change make w' q = make w pad at same
  exact ⟨q,same,by rw [same],by rw [same]⟩

/-! ## Honest replay -/

@[expose] def Leaf.Valid (l : Leaf R nu) : Prop :=
  Holds C reg l.claim ∧ checkSeal C l.product l.blinded = true

/-- Construct a sealed public leaf from two private factors, registering
the exact progression evaluation at the given points. -/
@[expose] def makeLeaf (k : ProgressionKey nu) (a b : Fin nu → R)
    (w : LeafWitness R) (pad : Bool → R) (ram : List RamSlotVal) (inputs : List UInt64) :
    Leaf R nu :=
  let value := evalStridedCarryFast C a b k.off k.base k.count k.strideX k.strideY k.mono
  ⟨⟨k.vk,a,b,value⟩,C.mul w.a w.b,blindLeaf C w pad,ram,inputs⟩

theorem makeLeaf_valid (k : ProgressionKey nu) (a b : Fin nu → R)
    (w : LeafWitness R) (pad : Bool → R) (ram : List RamSlotVal) (inputs : List UInt64)
    (hk : reg k.vk = some k) : (makeLeaf C k a b w pad ram inputs).Valid C reg :=
  ⟨⟨k,hk,rfl,(evalStridedCarryFast_eq_mle2 C a b k.off k.base k.count k.strideX
    k.strideY k.mono).symm⟩,(checkSeal_blindLeaf_iff C _ w pad).mpr rfl⟩

theorem replayTree_complete (t : Tree R nu) (tail : Receipt R) (ram : List RamSlotVal)
    (valid : ∀ l ∈ t.leaves, l.Valid C reg)
    (boundary : t.boundary = some ram)
    (nz : (proposeTree C reg coins p t).nonzero = true) :
    let d := proposeTree C reg coins p t
    AllValid C reg d.pending ∧ ∃ cost events,
      replayTree C coins p t (d.messages ++ tail) =
        some ⟨frontier ram cost t.span d.pending, events, tail⟩ := by
  induction t generalizing p ram tail with
  | leaf l =>
    have v := valid l (.head _)
    rw [Tree.boundary] at boundary
    split at boundary
    · rename_i sorted
      cases boundary
      refine ⟨by simpa [proposeTree,AllValid] using v.1,0,[],?_⟩
      simp only [proposeTree, replayTree, checkLeaf, sorted, v.2, Bool.and_self,
        ↓reduceIte, Tree.span, Tree.leaves, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.nil_append]
    · contradiction
  | join l r il ir =>
    rw [Tree.leaves, List.forall_mem_append] at valid
    rw [Tree.boundary] at boundary
    obtain ⟨u,bu,h⟩ := Option.bind_eq_some_iff.mp boundary
    obtain ⟨v,bv,merged⟩ := Option.bind_eq_some_iff.mp h
    let x := proposeTree C reg coins (false :: p) l
    let y := proposeTree C reg coins (true :: p) r
    let js := align x.pending y.pending
    let z := proposeJobs C reg coins p js
    change (x.nonzero && y.nonzero && z.nonzero) = true at nz
    rw [Bool.and_eq_true, Bool.and_eq_true] at nz
    obtain ⟨vx,cx,ex,hx⟩ := il (false :: p) (y.messages ++ (z.messages ++ tail)) u
      valid.1 bu nz.1.1
    obtain ⟨vy,cy,ey,hy⟩ := ir (true :: p) (z.messages ++ tail) v valid.2 bv nz.1.2
    obtain ⟨vz,ez,hz⟩ := checkJobs_complete C reg coins p js tail
      (align_match _ _) ((align_all _ _ _).mpr ⟨vx,vy⟩) nz.2
    refine ⟨vz,cx + cy + (4 * nu + 1) * ez.length,ex ++ ey ++ ez,?_⟩
    change replayTree C coins p (.join l r) (x.messages ++ y.messages ++ z.messages ++ tail) =
      some ⟨frontier ram _ (Tree.span (.join l r)) z.pending,_,_⟩
    have span : (l.join r).span = l.span ++ r.span := by
      rw [Tree.span, Tree.leaves, List.flatMap_append]; rfl
    rw [List.append_assoc, List.append_assoc, replayTree, hx, Option.bind_some]
    dsimp only
    rw [hy, Option.bind_some]
    dsimp only [checkJoin,frontier]
    rw [merged,Option.bind_some,hz,span]
    rfl

theorem tree_complete (t : Tree R nu) (ram : List RamSlotVal)
    (valid : ∀ l ∈ t.leaves, l.Valid C reg)
    (boundary : t.boundary = some ram)
    (nz : (proposeTree C reg coins [] t).nonzero = true) :
    ∃ z, decideRoot C reg coins t (proveTree C reg coins t) = some z ∧
      z.front.inputs = t.span ∧ z.front.acc.ramBoundary = ram ∧ z.front.pending = [] := by
  obtain ⟨v,cost,es,h⟩ := replayTree_complete C reg coins [] t [] ram valid boundary nz
  rw [List.append_nil] at h
  have ok : (proposeTree C reg coins [] t).pending.all (discharge C reg) = true :=
    List.all_eq_true.mpr fun a ha => (discharge_iff C reg a).mpr (v a ha)
  rw [decideRoot, proveTree,h,Option.bind_some]
  exact ⟨⟨frontier ram cost t.span [],es,[]⟩,by simp [frontier,ok],rfl,rfl,rfl⟩

/-! ## Existence of nondegenerate draws

Even with repeated points, any fixed combiner with 1 + rho nonzero
admits a Boolean point with nonzero kernel. The resulting existence proof
does not authorize a prover to choose the verifier's challenges. -/

omit [DecidableEq R] in
private theorem point_of_rounds {n : Nat} (tr : Transcript R) (u : Fin n → R)
    (h : tr.map Prod.snd = List.ofFn u) : point C tr = u := by
  funext i
  have atI := congrArg (fun xs : List R => xs[i.val]?) h
  simp only [List.getElem?_map, List.getElem?_ofFn, i.isLt, ↓reduceDIte] at atI
  rw [point]
  simp only [List.getElem?_toArray]
  cases e : tr[i.val]? with
  | none => rw [e] at atI; contradiction
  | some r => rw [e] at atI; exact Option.some.inj atI

private theorem feasible_draw (a b : Claim R nu) (same : b.vk = a.vk) (rho : R)
    (nontrivial : C.add C.one rho ≠ C.zero) :
    ∃ z, holoBatchEqFast C a.vk (batch C a b rho) z ≠ C.zero := by
  apply Classical.byContradiction
  intro never
  apply holoTwoClaim_eqWeight_nonzero C a.vk a b rho rfl same nontrivial
  intro x
  apply Decidable.byContradiction
  intro ne
  refine never ⟨C.ofBoolVec x,?_⟩
  rw [holoBatchEqFast_eq_mle, MBP.mle_agrees_on_bool]
  exact ne

private theorem draw_jobs (js : List (Job R nu)) (rho : Hash256 → R)
    (admit : ∀ v, C.add C.one (rho v) ≠ C.zero)
    (distinct : (js.map fun j => j.1.vk).Nodup)
    (paired : ∀ a b, (a,some b) ∈ js → b.vk = a.vk) :
    ∃ draws : Hash256 → Draw R nu, (∀ v, (draws v).rho = rho v) ∧
      ∀ a b, (a,some b) ∈ js →
        holoBatchEqFast C a.vk (batch C a b (rho a.vk)) (draws a.vk).rounds ≠ C.zero := by
  induction js with
  | nil => exact ⟨fun v => ⟨rho v, fun _ => C.zero⟩,fun _ => rfl,by simp⟩
  | cons j js ih =>
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp distinct
    obtain ⟨d,eq,good⟩ := ih nd (fun a b m => paired a b (.tail _ m))
    obtain ⟨a,_|b⟩ := j
    · refine ⟨d,eq,fun x y m => good x y ?_⟩
      simpa using m
    · obtain ⟨u,hu⟩ := feasible_draw C a b (paired a b (.head _)) _ (admit a.vk)
      refine ⟨fun v => if v = a.vk then ⟨rho v,u⟩ else d v,?_,?_⟩
      · intro v; dsimp only; split <;> first | rfl | exact eq v
      · intro x y m
        dsimp only
        rcases List.mem_cons.mp m with hit | tail
        · cases hit
          rw [ite_eq_left rfl]
          exact hu
        · rw [ite_eq_right (show x.vk ≠ a.vk from fun e =>
            fresh (List.mem_map.mpr ⟨(x,some y),tail,e⟩))]
          exact good x y tail

private theorem proposal_keys (js : List (Job R nu)) :
    (proposeJobs C reg coins p js).pending.map HoloStructureClaim.vk =
      js.map (fun j => j.1.vk) := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    obtain ⟨a,_|b⟩ := j <;> simp only [proposeJobs,List.map_cons,ih] <;> rfl

theorem proposeTree_distinct (t : Tree R nu) :
    ((proposeTree C reg coins p t).pending.map HoloStructureClaim.vk).Nodup := by
  induction t generalizing p with
  | leaf l => simp [proposeTree]
  | join l r il ir =>
    dsimp only [proposeTree]
    rw [proposal_keys]
    exact align_keys _ _ (il _) (ir _)

private theorem proposeJobs_nonzero (js : List (Job R nu))
    (good : ∀ a b, (a,some b) ∈ js →
      holoBatchEqFast C a.vk (batch C a b (coins p a.vk).rho)
        (coins p a.vk).rounds ≠ C.zero) :
    (proposeJobs C reg coins p js).nonzero = true := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    specialize ih (fun a b h => good a b (.tail _ h))
    obtain ⟨a,_|b⟩ := j
    · exact ih
    · dsimp only [proposeJobs]
      rw [Bool.and_eq_true, Merge.nonzero, decide_eq_true_eq]
      refine ⟨?_,ih⟩
      have h := point_of_rounds C (honestPair C reg coins p a b).tr
        (coins p a.vk).rounds (playFrom_coins _ [] _)
      rw [h]
      exact good a b (.head _)

private theorem proposeTree_congr (other : Schedule R nu) (t : Tree R nu)
    (same : ∀ q : NodePath, coins (q ++ p) = other (q ++ p)) :
    proposeTree C reg coins p t = proposeTree C reg other p t := by
  induction t generalizing p with
  | leaf => rfl
  | join l r il ir =>
    dsimp only [proposeTree]
    rw [il (false :: p) (fun q => by simpa using same (q ++ [false])),
        ir (true :: p) (fun q => by simpa using same (q ++ [true]))]
    have here : coins p = other p := same []
    have jobs (js : List (Job R nu)) :
        proposeJobs C reg coins p js = proposeJobs C reg other p js := by
      induction js with
      | nil => rfl
      | cons j js ih =>
        obtain ⟨a,_|b⟩ := j <;> simp only [proposeJobs,ih] <;> try rw [honestPair,here]; rfl
    rw [jobs]

theorem nonzero_schedule (t : Tree R nu) (rho : NodePath → Hash256 → R)
    (admit : ∀ q v, C.add C.one (rho q v) ≠ C.zero) :
    ∃ d : Schedule R nu, (∀ q v, (d q v).rho = rho q v) ∧
      (proposeTree C reg d p t).nonzero = true := by
  induction t generalizing p with
  | leaf l => exact ⟨fun q v => ⟨rho q v,fun _ => C.zero⟩,fun _ _ => rfl,rfl⟩
  | join l r il ir =>
    obtain ⟨x,hx,nx⟩ := il (false :: p)
    obtain ⟨y,hy,ny⟩ := ir (true :: p)
    let a := proposeTree C reg x (false :: p) l
    let b := proposeTree C reg y (true :: p) r
    obtain ⟨z,hz,nz⟩ := draw_jobs C (align a.pending b.pending) (rho p) (admit p)
      (align_keys _ _ (proposeTree_distinct C reg x _ l) (proposeTree_distinct C reg y _ r))
      (align_match _ _)
    let d : Schedule R nu := fun q =>
      if q = p then z else if q.drop (q.length - p.length - 1) = false :: p then x q else y q
    have branch (q : NodePath) (bit : Bool) :
        d (q ++ bit :: p) =
          if bit = false then x (q ++ bit :: p) else y (q ++ bit :: p) := by
      have ne : q ++ bit :: p ≠ p := by
        intro h
        have len := congrArg List.length h
        rw [List.length_append,List.length_cons] at len
        omega
      have sub : (q ++ bit :: p).length - p.length - 1 = q.length := by
        rw [List.length_append,List.length_cons]; omega
      simp only [d,ite_eq_right ne,sub,List.drop_left,List.cons.injEq,and_true]
    refine ⟨d,?_,?_⟩
    · intro q v
      unfold d
      split
      · subst q; exact hz v
      · split <;> first | exact hx q v | exact hy q v
    · have left := proposeTree_congr C reg d (false :: p) x l (fun q => branch q false)
      have right := proposeTree_congr C reg d (true :: p) y r (fun q => branch q true)
      dsimp only [proposeTree]
      rw [left,right,nx,ny,Bool.true_and,Bool.true_and]
      apply proposeJobs_nonzero
      intro u v h
      have here : d p = z := by simp [d]
      rw [here,hz]
      exact nz u v h

/-- For every valid tree with clean handoffs, every family of combiners
avoiding 1 + rho = 0 admits an accepting honest execution. -/
theorem tree_complete_exists (t : Tree R nu) (ram : List RamSlotVal)
    (valid : ∀ l ∈ t.leaves, l.Valid C reg)
    (boundary : t.boundary = some ram)
    (rho : NodePath → Hash256 → R) (admit : ∀ q v, C.add C.one (rho q v) ≠ C.zero) :
    ∃ d : Schedule R nu, (∀ q v, (d q v).rho = rho q v) ∧
      ∃ z, decideRoot C reg d t (proveTree C reg d t) = some z ∧
        z.front.inputs = t.span ∧ z.front.acc.ramBoundary = ram ∧ z.front.pending = [] := by
  obtain ⟨d,h,nz⟩ := nonzero_schedule C reg [] t rho admit
  exact ⟨d,h,tree_complete C reg d t ram valid boundary nz⟩

/-! ## Backward verification along the actual replay -/

structure Invariant (C : CommRingModel R) (reg : Registry nu) (dom : Cancel C)
    (t : Tree R nu) (z : Checked R nu) : Prop where
  distinct : (z.front.pending.map HoloStructureClaim.vk).Nodup
  inputs : z.front.inputs = t.span
  boundary : t.boundary = some z.front.acc.ramBoundary
  sorted : StrictlySortedRamSlots z.front.acc.ramBoundary = true
  count : z.events.length + z.front.pending.length = t.leaves.length
  charge : z.front.acc.rbrNum = (4 * nu + 1) * z.events.length
  back : AllValid C reg z.front.pending → (∀ e ∈ z.events, ¬ e.Bad C reg dom) →
    ∀ l ∈ t.leaves, l.Valid C reg

theorem replayTree_sound (dom : Cancel C) (t : Tree R nu) (ms : Receipt R)
    (z : Checked R nu) (ok : replayTree C coins p t ms = some z) :
    Invariant C reg dom t z := by
  induction t generalizing p ms z with
  | leaf l =>
    rw [replayTree, checkLeaf] at ok
    split at ok
    · rename_i h
      rw [Bool.and_eq_true] at h
      obtain ⟨sort,blinded⟩ := h
      cases ok
      refine ⟨by simp [frontier],by simp [frontier,Tree.span,Tree.leaves],
        by rw [Tree.boundary,ite_eq_left sort]; rfl,sort,rfl,rfl,?_⟩
      intro valid _ a ha
      obtain rfl := List.mem_singleton.mp ha
      exact ⟨valid _ (.head _),blinded⟩
    · contradiction
  | join l r il ir =>
    rw [replayTree] at ok
    obtain ⟨x,hx,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨y,hy,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨o,join,rfl⟩ := Option.map_eq_some_iff.mp ok
    rw [checkJoin] at join
    obtain ⟨ram,merged,join⟩ := Option.bind_eq_some_iff.mp join
    obtain ⟨s,ran,rfl⟩ := Option.map_eq_some_iff.mp join
    have left := il _ _ _ hx
    have right := ir _ _ _ hy
    obtain ⟨keys,cnt,back⟩ := checkJobs_spec C reg coins p dom _ _ _ (align_match _ _) ran
    constructor
    · exact keys.symm ▸ align_keys _ _ left.distinct right.distinct
    · change x.front.inputs ++ y.front.inputs = _
      rw [left.inputs,right.inputs,Tree.span,Tree.span,Tree.span,Tree.leaves,List.flatMap_append]
    · rw [Tree.boundary,left.boundary,right.boundary]
      exact merged
    · exact mergeSparseRamSlots_preserves_strictSort _ _ _ left.sorted right.sorted merged
    · change (x.events ++ y.events ++ s.events).length + s.pending.length = _
      have len := congrArg List.length keys
      rw [List.length_map,List.length_map] at len
      rw [List.length_append,List.length_append,Tree.leaves,List.length_append]
      have a := align_length x.front.pending y.front.pending
      have b := left.count
      have c := right.count
      omega
    · change x.front.acc.rbrNum + y.front.acc.rbrNum + (4 * nu + 1) * s.events.length =
        _ * (x.events ++ y.events ++ s.events).length
      rw [left.charge,right.charge,List.length_append,List.length_append,Nat.mul_add,Nat.mul_add]
    · intro valid clean
      change ∀ e ∈ x.events ++ y.events ++ s.events, ¬ e.Bad C reg dom at clean
      rw [List.forall_mem_append,List.forall_mem_append] at clean
      obtain ⟨vl,vr⟩ := (align_all _ _ _).mp (back valid clean.2)
      rw [Tree.leaves,List.forall_mem_append]
      exact ⟨left.back vl clean.1.1,right.back vr clean.1.2⟩

/-- Every failed wiring obligation is charged to a particular matching pair
in the actual trace. Boundary and input guarantees are unconditional. -/
theorem tree_sound (dom : Cancel C) (t : Tree R nu) (ms : Receipt R)
    (z : Checked R nu) (ok : decideRoot C reg coins t ms = some z) :
    z.front.pending = [] ∧ z.rest = [] ∧ z.front.inputs = t.span ∧
    t.boundary = some z.front.acc.ramBoundary ∧
    StrictlySortedRamSlots z.front.acc.ramBoundary = true ∧
    z.front.acc.rbrNum = (4 * nu + 1) * z.numSameVkMerges ∧
    ((∀ l ∈ t.leaves, l.Valid C reg) ∨ ∃ e ∈ z.events, e.Bad C reg dom) := by
  rw [decideRoot] at ok
  obtain ⟨s,h,ok⟩ := Option.bind_eq_some_iff.mp ok
  have inv := replayTree_sound C reg coins [] dom _ _ _ h
  split at ok
  · rename_i chk
    cases ok
    rw [Bool.and_eq_true] at chk
    obtain ⟨empty,checked⟩ := chk
    refine ⟨rfl,List.isEmpty_iff.mp empty,inv.inputs,inv.boundary,inv.sorted,inv.charge,?_⟩
    by_cases event : ∃ e ∈ s.events, e.Bad C reg dom
    · exact .inr event
    · exact .inl (inv.back
        (fun a ha => (discharge_iff C reg a).mp (List.all_eq_true.mp checked a ha))
        (fun e he bad => event ⟨e,he,bad⟩))
  · contradiction

/-- A second description of a leaf's digest either gives precisely the
same matrix, or exhibits two different input word lists for the same digest. -/
theorem tree_key_sound (dom : Cancel C) (t : Tree R nu) (ms : Receipt R)
    (z : Checked R nu) (ok : decideRoot C reg coins t ms = some z) :
    (∀ l ∈ t.leaves, ∀ k : ProgressionKey nu, k.vk = l.claim.vk →
      l.claim.Holds C (progressionMatrix C nu k.off k.base k.count k.strideX k.strideY k.mono) ∨
      ∃ actual, reg l.claim.vk = some actual ∧ k.Collision actual) ∨
    ∃ e ∈ z.events, e.Bad C reg dom := by
  rcases (tree_sound C reg coins dom t ms z ok).2.2.2.2.2.2 with valid | bad
  · left
    intro l hl k hk
    obtain ⟨actual,ha,idk,h⟩ := (valid l hl).1
    rcases k.recover actual (hk.trans idk.symm) with rfl | collision
    · exact .inl h
    · exact .inr ⟨actual,ha,collision⟩
  · exact .inr bad

/-! ## Coupling the public-coin game to the verifier's log -/

/-- Each tape belongs to one of the actual matching jobs in postorder.
The next job and its strategy are fixed by the preceding tapes. The
current sender may still use the combiner and all earlier round messages. -/
@[expose] def Follows (next : List (List R) → MergeStrategy R nu) :
    List (List R) → List (List R) → List (Merge R nu) → Prop
  | _, [], [] => True
  | past, (rho :: cs) :: ts, e :: es =>
    let s := next past
    s.left = e.left ∧ s.right = e.right ∧
    (∀ k, reg e.left.vk = some k → s.matrix = k.matrix C) ∧
    e.rho = rho ∧ e.tr = play (s.send rho) cs ∧
    Follows next (past ++ [rho :: cs]) ts es
  | _, _, _ => False

omit [DecidableEq R] in
/-- The verifier replay of an adaptive sender on one fresh draw realizes
the causal game, for every preceding history and every terminal response. -/
theorem follows_replayAt (past : List (List R)) (a b : Claim R nu) (k : ProgressionKey nu)
    (hk : reg a.vk = some k) (send : R → Transcript R → R × R)
    (finish : R → Transcript R → R) :
    let s : MergeStrategy R nu := ⟨a,b,k.matrix C,send⟩
    let d := coins p a.vk
    let cs := List.ofFn d.rounds
    let tr := play (send d.rho) cs
    let msg : Message R := ⟨tr.map Prod.fst,finish d.rho tr⟩
    Follows C reg (fun _ => s) past [d.rho :: cs] [replayAt coins p a b msg] := by
  intro s d cs tr msg
  have snd : tr.map Prod.snd = cs := playFrom_coins _ [] cs
  refine ⟨rfl,rfl,?_,rfl,?_,trivial⟩
  · intro k' h
    change reg a.vk = some k' at h
    rw [hk] at h
    cases h
    rfl
  · exact (List.zip_of_prod rfl snd).symm

omit [DecidableEq R] in
theorem Follows.length (next : List (List R) → MergeStrategy R nu)
    (past tapes : List (List R)) (es : List (Merge R nu))
    (h : Follows C reg next past tapes es) : es.length = tapes.length := by
  induction es generalizing past tapes with
  | nil => cases tapes <;> simp_all [Follows]
  | cons e es ih =>
    cases tapes with
    | nil => contradiction
    | cons t ts =>
      cases t with
      | nil => contradiction
      | cons rho cs =>
        rw [List.length_cons,List.length_cons,ih _ _ h.2.2.2.2.2]

theorem Follows.bad (dom : Cancel C) (next : List (List R) → MergeStrategy R nu)
    (past tapes : List (List R)) (es : List (Merge R nu))
    (h : Follows C reg next past tapes es)
    (bad : ∃ e ∈ es, e.Bad C reg dom) :
    anyBadMerge C dom next past tapes = true := by
  induction es generalizing past tapes with
  | nil => simp at bad
  | cons e es ih =>
    cases tapes with
    | nil => contradiction
    | cons t ts =>
      cases t with
      | nil => contradiction
      | cons rho cs =>
        rw [Follows] at h
        obtain ⟨a,b,mat,r,tr,rest⟩ := h
        rw [anyBadMerge,Bool.or_eq_true]
        obtain ⟨v,m,ev⟩ := bad
        rcases List.mem_cons.mp m with rfl | hv
        · left
          obtain ⟨k,hk,_,bad⟩ := ev
          simp only [badMerge,Bool.or_eq_true,decide_eq_true_eq]
          rw [a,b,mat k hk,← tr,← r]
          exact bad
        · exact .inr (ih _ _ rest ⟨v,hv,ev⟩)

/-- A false leaf in the registered relation. The run function supplies
the verifier schedule and the sender's receipt on each draw. Causality
is required on accepting traces only. -/
theorem tree_finite_pool_bound (dom : Cancel C) (t : Tree R nu)
    (wrong : ¬ ∀ l ∈ t.leaves, Holds C reg l.claim)
    (next : List (List R) → MergeStrategy R nu)
    (run : List (List R) → Schedule R nu × Receipt R)
    (pool : List R) (nd : pool.Nodup) (numSameVkMerges : Nat)
    (causal : ∀ tapes ∈ coinDraws (coinDraws pool (nu + nu + 1)) numSameVkMerges,
      ∀ z, decideRoot C reg (run tapes).1 t (run tapes).2 = some z →
      Follows C reg next [] tapes z.events) :
    let draws := coinDraws (coinDraws pool (nu + nu + 1)) numSameVkMerges
    (draws.filter fun ts => (decideRoot C reg (run ts).1 t (run ts).2).isSome).length *
      pool.length ≤ (4 * nu + 1) * numSameVkMerges * draws.length := by
  intro draws
  refine Nat.le_trans (Nat.mul_le_mul_right pool.length ?_)
    (independent_merge_bound C dom next pool nd numSameVkMerges)
  rw [← List.countP_eq_length_filter,← List.countP_eq_length_filter]
  apply List.countP_mono_left
  intro ts mem yes
  obtain ⟨z,ok⟩ := Option.isSome_iff_exists.mp yes
  rcases (tree_sound C reg (run ts).1 dom t _ z ok).2.2.2.2.2.2 with valid | bad
  · exact False.elim (wrong fun l m => (valid l m).1)
  · exact Follows.bad C reg dom next [] ts z.events (causal ts mem z ok) bad

/-! ## Depth-three binary-field regression -/

section Regression

open Aurora.Exec.FieldsSoA (GF192Word gf192RingModel gf192One gf192Zero)

@[expose] def exampleLeaf (key : ProgressionKey 1) (a b g : GF192Word)
    (addr pre post : Nat) (input : UInt64) : Leaf GF192Word 1 :=
  let two : GF192Word := ⟨2,0,0⟩
  let three : GF192Word := ⟨3,0,0⟩
  let pads : Bool → GF192Word := fun i => if i then ⟨5,0,0⟩ else ⟨7,0,0⟩
  ⟨⟨key.vk,fun _ => a,fun _ => b,g⟩,gf192RingModel.mul two three,
    blindLeaf gf192RingModel ⟨two,three⟩ pads,[⟨addr,pre,post⟩],[input]⟩

/-- The two identity claims meet across levels at the root. The swap
and the monomial pass unchanged. Reuse the honest messages when changing
either a merged leaf or a carried leaf, and when breaking a RAM handoff. -/
@[expose] def checkArbitraryVkTreePcd : Bool := Id.run do
  let F := gf192RingModel
  let a : ProgressionKey 1 := ⟨0,0,2,1,1,false⟩
  let b : ProgressionKey 1 := ⟨0,1,2,1,1,false⟩
  let c : ProgressionKey 1 := ⟨1,1,1,1,1,true⟩
  let keys := registered [a,b,c]
  let draw : Schedule GF192Word 1 := fun _ _ => ⟨gf192One,fun _ => gf192One⟩
  let l := exampleLeaf a gf192One gf192One gf192One 2 10 11 11
  let m := exampleLeaf b gf192Zero gf192One gf192One 4 5 6 22
  let n := exampleLeaf c gf192One gf192One gf192One 2 11 12 33
  let r := exampleLeaf a gf192Zero gf192Zero gf192One 4 6 7 44
  let make := fun x y z => (((Tree.leaf x).join (.leaf y)).step z).join (.leaf r)
  let t := make l m n
  let ms := proveTree F keys draw t
  let some openRoot := replayTree F draw [] t ms | return false
  let some closed := decideRoot F keys draw t ms | return false
  let badL := {l with claim := {l.claim with gamma := gf192Zero}}
  let badM := {m with claim := {m.claim with gamma := gf192Zero}}
  let stale := {n with ram := [⟨2,10,12⟩]}
  let badSeal := {n with product := gf192Zero}
  return ms.length == 1 && openRoot.front.pending.length == 3 &&
    closed.front.pending.isEmpty && closed.front.inputs == [11,22,33,44] &&
    closed.front.acc.ramBoundary == [⟨2,10,12⟩,⟨4,5,7⟩] &&
    closed.numSameVkMerges == 1 && closed.front.acc.rbrNum == 5 &&
    (replayTree F draw [] (make badL m n) ms).isNone &&
    (replayTree F draw [] (make l badM n) ms).isSome &&
    (decideRoot F keys draw (make l badM n) ms).isNone &&
    (decideRoot F keys draw (make l m stale) ms).isNone &&
    (decideRoot F keys draw (make l m badSeal) ms).isNone &&
    (decideRoot F (registered [a,b]) draw t ms).isNone &&
    (decideRoot F (fun _ => some a) draw t ms).isNone &&
    (decideRoot F keys draw t []).isNone && (decideRoot F keys draw t (ms ++ ms)).isNone

#guard checkArbitraryVkTreePcd

end Regression

end Aurora.Proof.ArbitraryVkTreePcd
end
