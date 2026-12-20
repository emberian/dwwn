module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Prelude.Basic
public import Aurora.Core.ModesAndGrades
public import Aurora.Core.Syntax
public import Aurora.Core.Polygraph
public import Aurora.Rewrite.SlottedEGraph
public import Aurora.Proof.MBP
public import Aurora.Proof.FoldCore
public import Aurora.Proof.JaggedLayout

/-!
# `Aurora.Rewrite.PresheafLattices` — Typed Slotted Relational Presheaf Lattices, Guiraud 3-Polygraph Heat, & Multi-D Spectral Routing Floors

Mechanizes Aurora's e-class analysis, termination, and placement floors grounded directly in
primary sources (`0` Mathlib, `0 Classical.choice`, `0` compiler-trust tactics):

1. **Typed Flexible-Arity Slotted E-Graph Relational Presheaf (Wu & Sullivan, 2609.03998)**:
   - Typed slot embeddings `TEmb S T`, proof-relevant typed renamings `TRen S T`, and per-class
     symmetry subgroups `AutGroup S ≤ TRen S S` (Definitions 1–2, Proposition 1);
   - Flexible-arity port containers `PortKind` (`Seq` / `Bag` / `Set`, licensed by `LawΣ ⊆ {A,C,I,U}`)
     and `PortVal` with `slots_embed_invariant` (Corollary 1) and `leaderization_contracts_support`
     (Lemma 3);
   - **Joint multi-slot relational analysis carrier (`JointSlotRel n w`)** combining per-slot
     `KnownBits w` with inter-slot XOR/equality relations `SlotEqRel` ($s_i \oplus s_j = c$),
     non-trivial equivariant `:merge` (`renameJointRel_join`), $\mathrm{Aut}(S)$-invariant kernel
     projection (`autInvariantKernel`), and **effective-support kernel contraction**
     (`restrictToKernel`, `restrictToKernel_sound`).

2. **All 5 Galois-Connected Domain Lattices (With Soundness Theorems)**:
   - `KnownBits (w : Nat)` (`MatchesKnownBits_and`, `MatchesKnownBits_or`, `MatchesKnownBits_xor`);
   - `RangeInt` (`InRangeInt_add`, `InRangeInt_sub`, `checkNoModWrap_sound`);
   - `NormCoeffect` (`linearFold_infNorm_sound`, `checkMsisNormSafe_sound`,
     `checkMsisNormSafe_admits_lattice_spec`);
   - `SecrecyGrade` (`secrecyJoinLattice`, `dischargeBoundarySecrecy_hid_sound`);
   - `HankelMbp` (`distinctCutRows`, `CutFactorization`, `hankel_cut_width_lower_bound`,
     `LayoutBankCert`, `layoutBankCert_injective_sound`).

3. **Guiraud $\mathcal{O}(X, Y, M)$ Multi-Wire 3-Polygraph Termination Orders (Guiraud 2006, 0612083)**:
   - Product category `GuiraudArrow m n` = `(fwd, bwd, heat)` with sequential `comp` (`∘`) and
     parallel `tensor` (`⊗`), proving Theorem 5.2 compatibility of the strict order `GuiraudGt`
     (`guiraud_comp_compat_left`, `guiraud_comp_compat_right`, `guiraud_tensor_compat`);
   - Explicit fan-out duplication $\Delta : 1 \to 2$ (`guiraudDup`) with backward demand summation
     $Y_{\text{in}} = Y_1 + Y_2$ and multi-wire DAG backward demand accumulation (`dagBackwardDemand`),
     proving BOTH **`guiraud_dup_distribution_heat_decreases`** ($\Delta \circ \phi \succ (\phi \otimes \phi) \circ \Delta$)
     and **`guiraud_sharing_cse_heat_decreases`** ($(\phi \otimes \phi) \circ \Delta \succ \Delta \circ \phi$
     under gate-dominant CSE heat)!

4. **Multi-Dimensional $\mathbb{Z}^d$ ($d \ge 2$) Spectral Routing & Pinning Bounds (Liu, 2612.03277)**:
   - Multi-axis placements `SitePos d := Fin d → Int`, $\ell_1$ directional projection distance
     `distL1`, 3-pin triangle perimeter `trianglePerimeterL1` proving
     **`trianglePerimeterL1_eq_two_bbox_perimeter`** and **`trianglePerimeterL1_strictly_exceeds_single_axis_2d`**
     (strictly 2D on non-collinear `(0,0), (3,0), (0,4)` with perimeter `14 > 6` and `14 > 8`);
   - **`spectralFloorNd_bounds_multi_axis_cuts`**: total $\mathbb{Z}^d$ routing floor lower-bounds
     $2 \times$ simultaneous cut crossings summed across ALL $d$ orthogonal axes;
   - **`spectral_pinning_routing_control_bound`**: Liu Eq. (2) pinning lower bound
     $D \cdot (d_{\min} - r_0) \le J$ linking routing price $J$, entropy $D$, and barycenter radius $r_0$.

5. **Closed 0-Binder Gate-4 Witnesses (`presheaf_predicates_witnessed`)**.
-/

public section

namespace Aurora.Rewrite.Presheaf

open Aurora.Prelude
open Aurora.Core
open Aurora.Core.Syntax
open Aurora.Proof.MBP
open Aurora.Proof.FoldCore
open Aurora.Proof.JaggedLayout

/-! ## 1. Lawful Join-Semilattice, Typed Slot Embeddings (`TEmb`/`TRen`/`AutGroup`), & Flexible-Arity Ports -/

/-- Lawful join-semilattice powering idempotent, commutative, associative e-class `:merge`. -/
structure JoinLattice (L : Type) where
  join       : L → L → L
  join_idem  : ∀ a : L, join a a = a
  join_comm  : ∀ a b : L, join a b = join b a
  join_assoc : ∀ a b c : L, join (join a b) c = join a (join b c)

namespace JoinLattice

/-- Induced partial order `a ⊑ b := (join a b = b)`. -/
@[expose] def Le {L : Type} (J : JoinLattice L) (a b : L) : Prop :=
  J.join a b = b

theorem le_refl {L : Type} (J : JoinLattice L) (a : L) : J.Le a a :=
  J.join_idem a

theorem le_antisymm {L : Type} (J : JoinLattice L) {a b : L}
    (hab : J.Le a b) (hba : J.Le b a) : a = b := by
  unfold Le at hab hba
  calc a = J.join b a := hba.symm
     _ = J.join a b := J.join_comm b a
     _ = b := hab

theorem le_trans {L : Type} (J : JoinLattice L) {a b c : L}
    (hab : J.Le a b) (hbc : J.Le b c) : J.Le a c := by
  unfold Le at hab hbc ⊢
  calc J.join a c = J.join a (J.join b c) := by rw [hbc]
     _ = J.join (J.join a b) c := (J.join_assoc a b c).symm
     _ = J.join b c := by rw [hab]
     _ = c := hbc

theorem le_join_left {L : Type} (J : JoinLattice L) (a b : L) :
    J.Le a (J.join a b) := by
  unfold Le
  rw [← J.join_assoc, J.join_idem]

theorem le_join_right {L : Type} (J : JoinLattice L) (a b : L) :
    J.Le b (J.join a b) := by
  unfold Le
  rw [J.join_comm b (J.join a b), J.join_assoc, J.join_idem]

theorem join_lub {L : Type} (J : JoinLattice L) {a b c : L}
    (hac : J.Le a c) (hbc : J.Le b c) : J.Le (J.join a b) c := by
  unfold Le at hac hbc ⊢
  rw [J.join_assoc, hbc, hac]

end JoinLattice

/-- Slot renaming morphism `Fin n → Fin m` between slotted e-class interfaces. -/
structure SlotMap (n m : Nat) where
  apply : Fin n → Fin m

namespace SlotMap

@[expose] def id (n : Nat) : SlotMap n n :=
  ⟨fun i => i⟩

@[expose] def comp {k m n : Nat} (g : SlotMap m n) (f : SlotMap k m) : SlotMap k n :=
  ⟨fun i => g.apply (f.apply i)⟩

end SlotMap

/-- Slot type tag in a finite typed slot context `S : List SlotTy` (Wu & Sullivan Def. 1). -/
abbrev SlotTy := Nat

/-- Finite typed context `S` mapping slot index `i : Fin S.length` to its type tag. -/
@[expose] def slotTyAt (S : List SlotTy) (i : Fin S.length) : SlotTy :=
  S[i.val]

/-- **Typed Slot Embedding `TEmb S T`** (Wu & Sullivan Def. 2):
type-preserving injection `m : Fin S.length ↪ Fin T.length`. -/
structure TEmb (S T : List SlotTy) where
  toFun   : Fin S.length → Fin T.length
  inj     : ∀ x y, toFun x = toFun y → x = y
  ty_pres : ∀ x, slotTyAt T (toFun x) = slotTyAt S x

namespace TEmb

@[expose] def id (S : List SlotTy) : TEmb S S where
  toFun   := fun x => x
  inj     := fun _ _ h => h
  ty_pres := fun _ => rfl

@[expose] def comp {S T U : List SlotTy} (e : TEmb T U) (m : TEmb S T) : TEmb S U where
  toFun   := fun x => e.toFun (m.toFun x)
  inj     := fun _ _ h => m.inj _ _ (e.inj _ _ h)
  ty_pres := fun x => (e.ty_pres (m.toFun x)).trans (m.ty_pres x)

/-- Image support predicate of a typed slot embedding `m ∈ TEmb S T`. -/
@[expose] def InImage {S T : List SlotTy} (m : TEmb S T) (y : Fin T.length) : Prop :=
  ∃ x : Fin S.length, m.toFun x = y

/-- **Leaderization Contracts Support (Wu & Sullivan Lemma 3):**
Composing a parent embedding `p : TEmb L S` with a caller embedding `m : TEmb S Γ` can never
introduce caller slots outside `im(m)`; every slot in `im(m ∘ p)` already lies in `im(m)`. -/
theorem leaderization_contracts_support {L S Γ : List SlotTy}
    (m : TEmb S Γ) (p : TEmb L S) (y : Fin Γ.length)
    (hInComp : (comp m p).InImage y) :
    m.InImage y := by
  rcases hInComp with ⟨x, hx⟩
  exact ⟨p.toFun x, hx⟩

end TEmb

/-- **Proof-Relevant Typed Slot Renaming `TRen S T`** (Wu & Sullivan Def. 2):
type-preserving bijection equipped with its stored inverse and both inverse laws. -/
structure TRen (S T : List SlotTy) where
  fwd       : Fin S.length → Fin T.length
  inv       : Fin T.length → Fin S.length
  left_inv  : ∀ x, inv (fwd x) = x
  right_inv : ∀ y, fwd (inv y) = y
  ty_pres   : ∀ x, slotTyAt T (fwd x) = slotTyAt S x

namespace TRen

@[expose] def id (S : List SlotTy) : TRen S S where
  fwd       := fun x => x
  inv       := fun x => x
  left_inv  := fun _ => rfl
  right_inv := fun _ => rfl
  ty_pres   := fun _ => rfl

@[expose] def symm {S T : List SlotTy} (ρ : TRen S T) : TRen T S where
  fwd       := ρ.inv
  inv       := ρ.fwd
  left_inv  := ρ.right_inv
  right_inv := ρ.left_inv
  ty_pres   := fun y => by
    have h := ρ.ty_pres (ρ.inv y)
    rw [ρ.right_inv y] at h
    exact h.symm

@[expose] def comp {S T U : List SlotTy} (ρ₂ : TRen T U) (ρ₁ : TRen S T) : TRen S U where
  fwd       := fun x => ρ₂.fwd (ρ₁.fwd x)
  inv       := fun z => ρ₁.inv (ρ₂.inv z)
  left_inv  := fun x => by rw [ρ₂.left_inv, ρ₁.left_inv]
  right_inv := fun z => by rw [ρ₁.right_inv, ρ₂.right_inv]
  ty_pres   := fun x => (ρ₂.ty_pres (ρ₁.fwd x)).trans (ρ₁.ty_pres x)

@[expose] def toTEmb {S T : List SlotTy} (ρ : TRen S T) : TEmb S T where
  toFun   := ρ.fwd
  inj     := fun x y h => by
    have h1 := congrArg ρ.inv h
    rw [ρ.left_inv x, ρ.left_inv y] at h1
    exact h1
  ty_pres := ρ.ty_pres

end TRen

/-- Finite per-class slot symmetry group `AutGroup S ≤ TRen S S` (Wu & Sullivan Def. 5):
Enumerates a finite subgroup, closed under composition and inversion. -/
structure AutGroup (S : List SlotTy) where
  elems      : List (TRen S S)
  hasId      : ∃ ρ ∈ elems, ∀ x, ρ.fwd x = x
  inverse    : ∀ π ∈ elems, π.symm ∈ elems
  compose    : ∀ π ∈ elems, ∀ ρ ∈ elems, π.comp ρ ∈ elems

/-- Full argument tuples in the orbit of the caller map m of m * a. -/
@[expose] def orbit {S : List SlotTy} (G : AutGroup S) (m : Fin S.length → Nat) :
    List (List Nat) :=
  G.elems.map fun π => (finRange S.length).map (fun i => m (π.fwd i))

theorem orbit_nonempty {S : List SlotTy} (G : AutGroup S) (m : Fin S.length → Nat) :
    orbit G m ≠ [] := by
  obtain ⟨π, hp, _⟩ := G.hasId
  exact List.ne_nil_of_mem (List.mem_map_of_mem (f := fun ρ : TRen S S =>
    (finRange S.length).map (fun i => m (ρ.fwd i))) hp)

section
local instance : Min (List Nat) := minOfLe

/-- Lexicographically least tuple, without hashing or an enumeration-order tie break. -/
@[expose] def leastOrbit {S : List SlotTy} (G : AutGroup S) (m : Fin S.length → Nat) : List Nat :=
  (orbit G m).min (orbit_nonempty G m)

theorem leastOrbit_spec {S : List SlotTy} (G : AutGroup S) (m : Fin S.length → Nat) :
    leastOrbit G m ∈ orbit G m ∧ ∀ v ∈ orbit G m, leastOrbit G m ≤ v :=
  (List.min_eq_iff (orbit_nonempty G m)).mp rfl

theorem leastOrbit_eq_of_aut {S : List SlotTy} (G : AutGroup S) (m : Fin S.length → Nat)
    (π : TRen S S) (hp : π ∈ G.elems) :
    leastOrbit G (fun i => m (π.fwd i)) = leastOrbit G m := by
  have same (v) : v ∈ orbit G (fun i => m (π.fwd i)) ↔ v ∈ orbit G m := by
    simp only [orbit, List.mem_map]
    constructor
    · rintro ⟨ρ, hr, rfl⟩
      exact ⟨π.comp ρ, G.compose π hp ρ hr, rfl⟩
    · rintro ⟨ρ, hr, rfl⟩
      refine ⟨π.symm.comp ρ, G.compose _ (G.inverse π hp) ρ hr, ?_⟩
      simp only [TRen.comp, TRen.symm, π.right_inv]
  apply (List.min_eq_iff (orbit_nonempty G _)).mpr
  exact ⟨(same _).mpr (leastOrbit_spec G m).1,
    fun v hv => (leastOrbit_spec G m).2 v ((same _).mp hv)⟩

end


/-- Flexible-arity container kind licensed by algebraic laws `LawΣ ⊆ {A, C, I, U}` (Wu & Sullivan Def. 3):
- `seq`: ordered, multiplicity-preserving (`Law = ∅`);
- `bag`: unordered, multiplicity-preserving (`Law = {C}`);
- `set`: unordered, idempotent deduplication (`Law = {C, I}`). -/
inductive PortKind where
  | seq
  | bag
  | set
  deriving DecidableEq, Repr, Inhabited

/-- Algebraic law license required by each `PortKind`. -/
@[expose] def PortKind.requiresComm : PortKind → Bool
  | .seq => false
  | .bag => true
  | .set => true

@[expose] def PortKind.requiresIdem : PortKind → Bool
  | .seq => false
  | .bag => false
  | .set => true

/-- Flexible-arity slotted port value over typed free context `Γ` (Wu & Sullivan Def. 3–4). -/
inductive PortVal (Γ : List SlotTy) where
  | slotVar   (idx : Fin Γ.length)
  | invoke    (classId : Nat) (args : List (Fin Γ.length))
  | container (kind : PortKind) (items : List (Fin Γ.length))
  deriving DecidableEq

namespace PortVal

/-- Action of a typed embedding `e ∈ TEmb Γ Γ'` on a `PortVal Γ` (Wu & Sullivan Def. 4). -/
@[expose] def embed {Γ Γ' : List SlotTy} (e : TEmb Γ Γ') : PortVal Γ → PortVal Γ'
  | .slotVar idx       => .slotVar (e.toFun idx)
  | .invoke cid args   => .invoke cid (args.map e.toFun)
  | .container k items => .container k (items.map e.toFun)

/-- Slot support list of a `PortVal Γ`. -/
@[expose] def slots {Γ : List SlotTy} : PortVal Γ → List (Fin Γ.length)
  | .slotVar idx       => [idx]
  | .invoke _ args     => args
  | .container _ items => items

/-- **Slot Support Invariance (Wu & Sullivan Corollary 1):**
Embedding a flexible-arity port value along `e ∈ TEmb Γ Γ'` maps its slot support via `e.toFun`. -/
theorem slots_embed_invariant {Γ Γ' : List SlotTy} (e : TEmb Γ Γ') (q : PortVal Γ) :
    (q.embed e).slots = q.slots.map e.toFun := by
  cases q <;> rfl

end PortVal

/-- Slot-indexed analysis assignment mapping each slot `Fin n` to a lattice element in `L`. -/
structure SlotEnv (n : Nat) (L : Type) where
  atSlot : Fin n → L

namespace SlotEnv

@[expose] def join {n : Nat} {L : Type} (J : JoinLattice L)
    (e₁ e₂ : SlotEnv n L) : SlotEnv n L :=
  ⟨fun i => J.join (e₁.atSlot i) (e₂.atSlot i)⟩

@[expose] def mapSlots {m n : Nat} {L : Type}
    (f : SlotMap m n) (e : SlotEnv n L) : SlotEnv m L :=
  ⟨fun j => e.atSlot (f.apply j)⟩

theorem mapSlots_id {n : Nat} {L : Type} (e : SlotEnv n L) :
    mapSlots (SlotMap.id n) e = e := rfl

theorem mapSlots_comp {k m n : Nat} {L : Type}
    (f : SlotMap k m) (g : SlotMap m n) (e : SlotEnv n L) :
    mapSlots (SlotMap.comp g f) e = mapSlots f (mapSlots g e) := rfl

theorem mapSlots_join {m n : Nat} {L : Type} (J : JoinLattice L)
    (f : SlotMap m n) (e₁ e₂ : SlotEnv n L) :
    mapSlots f (join J e₁ e₂) = join J (mapSlots f e₁) (mapSlots f e₂) :=
  rfl

end SlotEnv

/-- General slot-equivariant presheaf over a lawful join-semilattice `L`. -/
structure SlotPresheaf (L : Type) : Type 1 where
  lattice       : JoinLattice L
  Obj           : Nat → Type
  merge         : {n : Nat} → Obj n → Obj n → Obj n
  rename        : {m n : Nat} → SlotMap m n → Obj n → Obj m
  rename_id     : ∀ {n} (x : Obj n), rename (SlotMap.id n) x = x
  rename_comp   : ∀ {k m n} (f : SlotMap k m) (g : SlotMap m n) (x : Obj n),
                    rename (SlotMap.comp g f) x = rename f (rename g x)
  mapSlots_join : ∀ {m n} (f : SlotMap m n) (x y : Obj n),
                    rename f (merge x y) = merge (rename f x) (rename f y)

@[expose] def slotEnvPresheaf {L : Type} (J : JoinLattice L) : SlotPresheaf L where
  lattice       := J
  Obj           := fun n => SlotEnv n L
  merge         := SlotEnv.join J
  rename        := SlotEnv.mapSlots
  rename_id     := fun _ => rfl
  rename_comp   := fun _ _ _ => rfl
  mapSlots_join := fun _ _ _ => rfl

/-! ## 2. Five Galois-Connected Domain Lattices & Joint Multi-Slot Relational Carrier -/

/-! ### 2.1 Domain 1: `KnownBits (w : Nat)` & Joint Multi-Slot Relational Analysis (`JointSlotRel`) -/

/-- Known-bits abstract domain for `w`-bit words:
- bit `i` set in `zeroMask` asserts `v[i] = 0`;
- bit `i` set in `oneMask` asserts `v[i] = 1`;
- top (unknown) is `(0, 0)`; contradiction is `zeroMask &&& oneMask ≠ 0`. -/
structure KnownBits (w : Nat) where
  zeroMask : BitVec w
  oneMask  : BitVec w
  deriving DecidableEq, Repr

namespace KnownBits

@[expose] def top (w : Nat) : KnownBits w :=
  ⟨0#w, 0#w⟩

@[expose] def hasConflict {w : Nat} (kb : KnownBits w) : Bool :=
  (kb.zeroMask &&& kb.oneMask) != 0#w

/-- Exact constant abstraction of a concrete `BitVec w`. -/
@[expose] def ofConst {w : Nat} (v : BitVec w) : KnownBits w :=
  ⟨~~~v, v⟩

/-- Lattice `:merge` retains only bits provably known identically on both branches. -/
@[expose] def join {w : Nat} (a b : KnownBits w) : KnownBits w :=
  ⟨a.zeroMask &&& b.zeroMask, a.oneMask &&& b.oneMask⟩

/-- Lawful `JoinLattice` instance on `KnownBits w`. -/
@[expose] def joinLattice (w : Nat) : JoinLattice (KnownBits w) where
  join := join
  join_idem a := by
    cases a
    simp only [join, BitVec.and_self]
  join_comm a b := by
    cases a; cases b
    simp only [join, BitVec.and_comm]
  join_assoc a b c := by
    cases a; cases b; cases c
    simp only [join, BitVec.and_assoc]

/-- Sound abstract bitwise AND transfer. -/
@[expose] def abstractAnd {w : Nat} (a b : KnownBits w) : KnownBits w :=
  ⟨a.zeroMask ||| b.zeroMask, a.oneMask &&& b.oneMask⟩

/-- Sound abstract bitwise OR transfer. -/
@[expose] def abstractOr {w : Nat} (a b : KnownBits w) : KnownBits w :=
  ⟨a.zeroMask &&& b.zeroMask, a.oneMask ||| b.oneMask⟩

/-- Sound abstract bitwise XOR transfer. -/
@[expose] def abstractXor {w : Nat} (a b : KnownBits w) : KnownBits w :=
  ⟨(a.zeroMask &&& b.zeroMask) ||| (a.oneMask &&& b.oneMask),
   (a.zeroMask &&& b.oneMask)  ||| (a.oneMask &&& b.zeroMask)⟩

end KnownBits

/-- Galois concretization: `v : BitVec w` matches `kb : KnownBits w` iff every bit marked in
`zeroMask` is `0` in `v` and every bit marked in `oneMask` is `1` in `v`. -/
@[expose] def MatchesKnownBits {w : Nat} (kb : KnownBits w) (v : BitVec w) : Prop :=
  (kb.zeroMask &&& v = 0#w) ∧ (kb.oneMask &&& v = kb.oneMask)

private theorem bit_zero_of_and_zero {w : Nat} {m v : BitVec w}
    (h : m &&& v = 0#w) {i : Nat} :
    (m.getLsbD i && v.getLsbD i) = false := by
  have hi := congrArg (fun bv => bv.getLsbD i) h
  simpa only [BitVec.getLsbD_and, BitVec.getLsbD_zero] using hi

private theorem bit_one_of_and_eq {w : Nat} {m v : BitVec w}
    (h : m &&& v = m) {i : Nat} :
    (m.getLsbD i && v.getLsbD i) = m.getLsbD i := by
  have hi := congrArg (fun bv => bv.getLsbD i) h
  simpa only [BitVec.getLsbD_and] using hi

theorem matchesKnownBits_top {w : Nat} (v : BitVec w) :
    MatchesKnownBits (KnownBits.top w) v := by
  refine ⟨?_, ?_⟩ <;>
    apply BitVec.eq_of_getLsbD_eq <;>
    intro i _ <;>
    simp [KnownBits.top]

theorem matchesKnownBits_ofConst {w : Nat} (v : BitVec w) :
    MatchesKnownBits (KnownBits.ofConst v) v := by
  refine ⟨?_, ?_⟩ <;>
    apply BitVec.eq_of_getLsbD_eq <;>
    intro i hi
  · simp only [KnownBits.ofConst, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi,
      decide_true, Bool.true_and]
    cases v.getLsbD i <;> rfl
  · simp only [KnownBits.ofConst, BitVec.getLsbD_and]
    cases v.getLsbD i <;> rfl

theorem matchesKnownBits_noConflict {w : Nat} {kb : KnownBits w} {v : BitVec w}
    (h : MatchesKnownBits kb v) : kb.hasConflict = false := by
  have hDisj : kb.zeroMask &&& kb.oneMask = 0#w := by
    apply BitVec.eq_of_getLsbD_eq
    intro i _
    have hz := bit_zero_of_and_zero h.1 (i := i)
    have ho := bit_one_of_and_eq h.2 (i := i)
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero]
    revert hz ho
    cases kb.zeroMask.getLsbD i <;> cases kb.oneMask.getLsbD i <;> cases v.getLsbD i <;> decide
  unfold KnownBits.hasConflict
  rw [hDisj]
  simp

theorem matchesKnownBits_join_left {w : Nat} {a b : KnownBits w} {v : BitVec w}
    (ha : MatchesKnownBits a v) : MatchesKnownBits (a.join b) v := by
  refine ⟨?_, ?_⟩ <;>
    apply BitVec.eq_of_getLsbD_eq <;>
    intro i _
  · have hz := bit_zero_of_and_zero ha.1 (i := i)
    simp only [KnownBits.join, BitVec.getLsbD_and, BitVec.getLsbD_zero]
    revert hz
    cases a.zeroMask.getLsbD i <;> cases b.zeroMask.getLsbD i <;> cases v.getLsbD i <;> decide
  · have ho := bit_one_of_and_eq ha.2 (i := i)
    simp only [KnownBits.join, BitVec.getLsbD_and]
    revert ho
    cases a.oneMask.getLsbD i <;> cases b.oneMask.getLsbD i <;> cases v.getLsbD i <;> decide

theorem matchesKnownBits_join_right {w : Nat} {a b : KnownBits w} {v : BitVec w}
    (hb : MatchesKnownBits b v) : MatchesKnownBits (a.join b) v := by
  have hComm : a.join b = b.join a := (KnownBits.joinLattice w).join_comm a b
  rw [hComm]
  exact matchesKnownBits_join_left hb

theorem MatchesKnownBits_and {w : Nat} {a b : KnownBits w} {x y : BitVec w}
    (hx : MatchesKnownBits a x) (hy : MatchesKnownBits b y) :
    MatchesKnownBits (a.abstractAnd b) (x &&& y) := by
  refine ⟨?_, ?_⟩ <;>
    apply BitVec.eq_of_getLsbD_eq <;>
    intro i _
  · have hzx := bit_zero_of_and_zero hx.1 (i := i)
    have hzy := bit_zero_of_and_zero hy.1 (i := i)
    simp only [KnownBits.abstractAnd, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_zero]
    revert hzx hzy
    cases a.zeroMask.getLsbD i <;> cases b.zeroMask.getLsbD i <;>
      cases x.getLsbD i <;> cases y.getLsbD i <;> decide
  · have hox := bit_one_of_and_eq hx.2 (i := i)
    have hoy := bit_one_of_and_eq hy.2 (i := i)
    simp only [KnownBits.abstractAnd, BitVec.getLsbD_and]
    revert hox hoy
    cases a.oneMask.getLsbD i <;> cases b.oneMask.getLsbD i <;>
      cases x.getLsbD i <;> cases y.getLsbD i <;> decide

theorem MatchesKnownBits_or {w : Nat} {a b : KnownBits w} {x y : BitVec w}
    (hx : MatchesKnownBits a x) (hy : MatchesKnownBits b y) :
    MatchesKnownBits (a.abstractOr b) (x ||| y) := by
  refine ⟨?_, ?_⟩ <;>
    apply BitVec.eq_of_getLsbD_eq <;>
    intro i _
  · have hzx := bit_zero_of_and_zero hx.1 (i := i)
    have hzy := bit_zero_of_and_zero hy.1 (i := i)
    simp only [KnownBits.abstractOr, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_zero]
    revert hzx hzy
    cases a.zeroMask.getLsbD i <;> cases b.zeroMask.getLsbD i <;>
      cases x.getLsbD i <;> cases y.getLsbD i <;> decide
  · have hox := bit_one_of_and_eq hx.2 (i := i)
    have hoy := bit_one_of_and_eq hy.2 (i := i)
    simp only [KnownBits.abstractOr, BitVec.getLsbD_and, BitVec.getLsbD_or]
    revert hox hoy
    cases a.oneMask.getLsbD i <;> cases b.oneMask.getLsbD i <;>
      cases x.getLsbD i <;> cases y.getLsbD i <;> decide

theorem MatchesKnownBits_xor {w : Nat} {a b : KnownBits w} {x y : BitVec w}
    (hx : MatchesKnownBits a x) (hy : MatchesKnownBits b y) :
    MatchesKnownBits (a.abstractXor b) (x ^^^ y) := by
  refine ⟨?_, ?_⟩ <;>
    apply BitVec.eq_of_getLsbD_eq <;>
    intro i _
  · have hzx := bit_zero_of_and_zero hx.1 (i := i)
    have hzy := bit_zero_of_and_zero hy.1 (i := i)
    have hox := bit_one_of_and_eq hx.2 (i := i)
    have hoy := bit_one_of_and_eq hy.2 (i := i)
    simp only [KnownBits.abstractXor, BitVec.getLsbD_and, BitVec.getLsbD_or,
      BitVec.getLsbD_xor, BitVec.getLsbD_zero]
    revert hzx hzy hox hoy
    cases a.zeroMask.getLsbD i <;> cases b.zeroMask.getLsbD i <;>
      cases a.oneMask.getLsbD i <;> cases b.oneMask.getLsbD i <;>
      cases x.getLsbD i <;> cases y.getLsbD i <;> decide
  · have hzx := bit_zero_of_and_zero hx.1 (i := i)
    have hzy := bit_zero_of_and_zero hy.1 (i := i)
    have hox := bit_one_of_and_eq hx.2 (i := i)
    have hoy := bit_one_of_and_eq hy.2 (i := i)
    simp only [KnownBits.abstractXor, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_xor]
    revert hzx hzy hox hoy
    cases a.zeroMask.getLsbD i <;> cases b.zeroMask.getLsbD i <;>
      cases a.oneMask.getLsbD i <;> cases b.oneMask.getLsbD i <;>
      cases x.getLsbD i <;> cases y.getLsbD i <;> decide

/-! ### 2.1b Joint Multi-Slot Relational Analysis Carrier (`JointSlotRel`, $\mathrm{Aut}(S)$ Invariance, & Kernel Restriction) -/

/-- Inter-slot XOR/equality relational constraint `s[lhs] ^^^ s[rhs] = diff` (`diff = 0` is slot equality!). -/
structure SlotEqRel (n w : Nat) where
  lhs  : Fin n
  rhs  : Fin n
  diff : BitVec w
  deriving DecidableEq, Repr

/-- **Joint Multi-Slot Relational E-Class Analysis State (`JointSlotRel S w`):**
Strictly richer than independent per-slot functions `Fin n → L`: combines per-slot `KnownBits w`
with a finite set of inter-slot relational equations `rels : List (SlotEqRel S.length w)`. -/
structure JointSlotRel (S : List SlotTy) (w : Nat) where
  slotBits : Fin S.length → KnownBits w
  rels     : List (SlotEqRel S.length w)

namespace JointSlotRel

/-- Semantic satisfaction of a `JointSlotRel S w` by a concrete slot valuation `σ : Fin S.length → BitVec w`. -/
@[expose] def Holds {S : List SlotTy} {w : Nat} (rel : JointSlotRel S w)
    (σ : Fin S.length → BitVec w) : Prop :=
  (∀ i : Fin S.length, MatchesKnownBits (rel.slotBits i) (σ i)) ∧
  (∀ r ∈ rel.rels, (σ r.lhs ^^^ σ r.rhs) = r.diff)

/-- Relational `:merge` (`join`): joins per-slot `KnownBits` AND intersects inter-slot equations
retaining every inter-slot equation proved on BOTH merged branches. -/
@[expose] def join {S : List SlotTy} {w : Nat}
    (a b : JointSlotRel S w) : JointSlotRel S w where
  slotBits := fun i => (a.slotBits i).join (b.slotBits i)
  rels     := a.rels.filter (fun r => memBool r b.rels)

/-- Transport a `SlotEqRel` forward along a bijection `ρ : TRen S T`. -/
@[expose] def mapRel {S T : List SlotTy} {w : Nat} (ρ : TRen S T)
    (r : SlotEqRel S.length w) : SlotEqRel T.length w :=
  { lhs := ρ.fwd r.lhs, rhs := ρ.fwd r.rhs, diff := r.diff }

/-- Transport a `JointSlotRel S w` forward along a typed slot renaming `ρ : TRen S T`. -/
@[expose] def rename {S T : List SlotTy} {w : Nat} (ρ : TRen S T)
    (a : JointSlotRel S w) : JointSlotRel T w where
  slotBits := fun j => a.slotBits (ρ.inv j)
  rels     := a.rels.map (mapRel ρ)

private theorem mapRel_inj {S T : List SlotTy} {w : Nat} (ρ : TRen S T)
    {r₁ r₂ : SlotEqRel S.length w} (h : mapRel ρ r₁ = mapRel ρ r₂) : r₁ = r₂ := by
  cases r₁; cases r₂
  unfold mapRel at h
  injection h with hl hr hd
  have h1 := congrArg ρ.inv hl
  have h2 := congrArg ρ.inv hr
  rw [ρ.left_inv, ρ.left_inv] at h1 h2
  subst h1; subst h2; subst hd
  rfl

private theorem memBool_map_inj {α β : Type} [DecidableEq α] [DecidableEq β]
    (f : α → β) (hf : ∀ x y, f x = f y → x = y) (x : α) :
    (l : List α) → memBool (f x) (l.map f) = memBool x l
  | [] => rfl
  | y :: ys => by
      dsimp only [List.map, memBool]
      by_cases hxy : x = y
      · subst hxy; simp
      · have hNe : f x ≠ f y := fun he => hxy (hf x y he)
        simp only [hxy, hNe, ↓reduceIte]
        exact memBool_map_inj f hf x ys

private theorem filter_map_comm_inj {α β : Type} [DecidableEq α] [DecidableEq β]
    (f : α → β) (hf : ∀ x y, f x = f y → x = y) (bs : List α) :
    (as : List α) →
    (as.filter (fun r => memBool r bs)).map f =
      (as.map f).filter (fun r => memBool r (bs.map f))
  | [] => rfl
  | x :: xs => by
      dsimp only [List.filter, List.map]
      rw [memBool_map_inj f hf x bs]
      cases memBool x bs with
      | true =>
          dsimp only [List.map]
          rw [filter_map_comm_inj f hf bs xs]
      | false =>
          exact filter_map_comm_inj f hf bs xs

/-- **Non-Trivial Slot-Equivariant Relational `:merge` Commutation (`JointSlotRel.rename_join`):**
Transporting a joint multi-slot relational analysis state along any typed renaming `ρ : TRen S T`
commutes with relational `:merge` (`join`) — proved via injectivity of `TRen` on inter-slot equations! -/
theorem rename_join {S T : List SlotTy} {w : Nat} (ρ : TRen S T)
    (a b : JointSlotRel S w) :
    rename ρ (join a b) = join (rename ρ a) (rename ρ b) := by
  unfold rename join
  congr 1
  exact filter_map_comm_inj (mapRel ρ) (fun _ _ h => mapRel_inj ρ h) b.rels a.rels

/-- Soundness of relational `:merge` on the left operand. -/
theorem holds_join_left {S : List SlotTy} {w : Nat}
    {a b : JointSlotRel S w} {σ : Fin S.length → BitVec w}
    (ha : a.Holds σ) : (join a b).Holds σ := by
  refine ⟨fun i => matchesKnownBits_join_left (ha.1 i), ?_⟩
  intro r hr
  have hInA : r ∈ a.rels := (List.mem_filter.mp hr).1
  exact ha.2 r hInA

/-- Soundness of relational `:merge` on the right operand. -/
theorem holds_join_right {S : List SlotTy} {w : Nat}
    {a b : JointSlotRel S w} {σ : Fin S.length → BitVec w}
    (hb : b.Holds σ) : (join a b).Holds σ := by
  refine ⟨fun i => matchesKnownBits_join_right (hb.1 i), ?_⟩
  intro r hr
  have hMemB : memBool r b.rels = true := (List.mem_filter.mp hr).2
  exact hb.2 r ((memBool_eq_true_iff r b.rels).mp hMemB)

/-- Soundness of typed renaming transport `rename ρ`: `a.Holds (σ ∘ ρ.fwd) → (rename ρ a).Holds σ`. -/
theorem holds_rename {S T : List SlotTy} {w : Nat} (ρ : TRen S T)
    {a : JointSlotRel S w} {σ : Fin T.length → BitVec w}
    (h : a.Holds (fun i => σ (ρ.fwd i))) :
    (rename ρ a).Holds σ := by
  refine ⟨?_, ?_⟩
  · intro j
    have hj := h.1 (ρ.inv j)
    dsimp only at hj
    rw [ρ.right_inv j] at hj
    exact hj
  · intro r hr
    obtain ⟨r₀, hr₀, hEq⟩ := List.mem_map.mp hr
    rw [← hEq]
    exact h.2 r₀ hr₀

/-- **$\mathrm{Aut}(S)$-Invariant Projection (`autInvariantKernel`):**
Folds a `JointSlotRel S w` across all symmetries `π ∈ G.elems` of the e-class's symmetry group
`G : AutGroup S`, yielding the maximal sub-fact invariant under every recorded class symmetry! -/
@[expose] def autInvariantKernel {S : List SlotTy} {w : Nat}
    (G : AutGroup S) (a : JointSlotRel S w) : JointSlotRel S w :=
  G.elems.foldl (fun acc π => join acc (rename π a)) a

/-- Forgetting constraints can only add models. We compare equation lists by
inclusion, so order and repeat occurrences have no semantic significance. -/
@[expose] def Refines {S : List SlotTy} {w : Nat} (a b : JointSlotRel S w) : Prop :=
  (∀ i, (KnownBits.joinLattice w).Le (a.slotBits i) (b.slotBits i)) ∧
  ∀ e ∈ b.rels, e ∈ a.rels

private theorem refines_join_iff {S : List SlotTy} {w : Nat} (a b c : JointSlotRel S w) :
    Refines (join a b) c ↔ Refines a c ∧ Refines b c := by
  let J := KnownBits.joinLattice w
  constructor
  · intro h
    exact ⟨⟨fun i => J.le_trans (J.le_join_left _ _) (h.1 i),
      fun e he => (List.mem_filter.mp (h.2 e he)).1⟩,
      ⟨fun i => J.le_trans (J.le_join_right _ _) (h.1 i),
      fun e he => (memBool_eq_true_iff _ _).mp (List.mem_filter.mp (h.2 e he)).2⟩⟩
  · rintro ⟨ha, hb⟩
    exact ⟨fun i => J.join_lub (ha.1 i) (hb.1 i),
      fun e he => List.mem_filter.mpr ⟨ha.2 e he, (memBool_eq_true_iff _ _).mpr (hb.2 e he)⟩⟩

private theorem kernel_lub {S : List SlotTy} {w : Nat} (G : AutGroup S)
    (a b : JointSlotRel S w) :
    Refines (autInvariantKernel G a) b ↔ ∀ π ∈ G.elems, Refines (rename π a) b := by
  have fold (ps : List (TRen S S)) (init : JointSlotRel S w) :
      Refines (ps.foldl (fun acc π => join acc (rename π a)) init) b ↔
      Refines init b ∧ ∀ π ∈ ps, Refines (rename π a) b := by
    induction ps generalizing init with
    | nil => simp
    | cons p ps ih => simp only [List.foldl, ih, refines_join_iff, List.forall_mem_cons, and_assoc]
  rw [autInvariantKernel, fold]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  obtain ⟨π, hp, hid⟩ := G.hasId
  have hinv : π.inv = id := funext fun i => (hid (π.inv i)).symm.trans (π.right_inv i)
  have hm : mapRel (w := w) π = id := by funext e; simp [mapRel, hid]
  simpa only [rename, hinv, hm, List.map_id, id_eq] using h π hp

private theorem kernel_upper {S : List SlotTy} {w : Nat} (G : AutGroup S)
    (a : JointSlotRel S w) (π : TRen S S) (hp : π ∈ G.elems) :
    Refines (rename π a) (autInvariantKernel G a) :=
  (kernel_lub G a _).mp ⟨fun _ => (KnownBits.joinLattice w).le_refl _, fun _ he => he⟩ π hp

private theorem refines_holds {S : List SlotTy} {w : Nat} {a b : JointSlotRel S w}
    {σ : Fin S.length → BitVec w} (h : Refines a b) (ha : a.Holds σ) : b.Holds σ := by
  refine ⟨fun i => ?_, fun e he => ha.2 e (h.2 e he)⟩
  have hi : KnownBits.join (a.slotBits i) (b.slotBits i) = b.slotBits i := h.1 i
  rw [← hi]
  exact matchesKnownBits_join_left (ha.1 i)

theorem autInvariantKernel_sound {S : List SlotTy} {w : Nat} (G : AutGroup S)
    {a : JointSlotRel S w} {σ : Fin S.length → BitVec w} (h : a.Holds σ) :
    (autInvariantKernel G a).Holds σ := by
  have loop (ys : List (TRen S S)) (r : JointSlotRel S w) (hr : r.Holds σ) :
      (ys.foldl (fun acc ρ => join acc (rename ρ a)) r).Holds σ := by
    induction ys generalizing r with
    | nil => exact hr
    | cons _ _ step => exact step _ (holds_join_left hr)
  exact loop G.elems a h

/-- Semantic invariance, including the XOR equations. Inverting π and using
closure shows that every operand of the join refines the permuted kernel. -/
theorem autInvariantKernel_holds_aut {S : List SlotTy} {w : Nat} (G : AutGroup S)
    (a : JointSlotRel S w) (π : TRen S S) (hp : π ∈ G.elems)
    (σ : Fin S.length → BitVec w) (h : (autInvariantKernel G a).Holds σ) :
    (autInvariantKernel G a).Holds (fun i => σ (π.fwd i)) := by
  let K := autInvariantKernel G a
  have hr : Refines K (rename π K) := by
    apply (kernel_lub G a _).mpr
    intro ρ hρ
    have up := kernel_upper G a (π.symm.comp ρ) (G.compose _ (G.inverse _ hp) _ hρ)
    constructor
    · intro i
      have hi := up.1 (π.inv i)
      simpa only [rename, TRen.comp, TRen.symm, π.right_inv] using hi
    · intro e he
      obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
      obtain ⟨e₀, h₀, heq⟩ := List.mem_map.mp (up.2 e' he')
      subst e'
      exact List.mem_map.mpr ⟨e₀, h₀, by simp [mapRel, TRen.comp, TRen.symm, π.right_inv]⟩
  have hh := refines_holds hr h
  refine ⟨fun i => ?_, fun e he => hh.2 _ (List.mem_map_of_mem he)⟩
  simpa only [rename, π.left_inv] using hh.1 (π.fwd i)

/-- **Effective-Support Kernel Restriction (`restrictToKernel`, Wu & Sullivan Lemma 3 / Cor. 3):**
Given an effective-support kernel inclusion `ι : TEmb K S` (shrinking redundant/unused slots
from ambient context `S` down to kernel `K`), pulls back per-slot known bits along `ι` and retains
only inter-slot equations whose endpoints both lie inside the kernel `K`! -/
@[expose] def findPreimageIdx {K S : List SlotTy} (ι : TEmb K S)
    (target : Fin S.length) : Option (Fin K.length) :=
  (finRange K.length).find? (fun x => ι.toFun x == target)

@[expose] def restrictToKernel {K S : List SlotTy} {w : Nat}
    (ι : TEmb K S) (a : JointSlotRel S w) : JointSlotRel K w where
  slotBits := fun k => a.slotBits (ι.toFun k)
  rels     := a.rels.filterMap fun r =>
    match findPreimageIdx ι r.lhs, findPreimageIdx ι r.rhs with
    | some kl, some kr => some { lhs := kl, rhs := kr, diff := r.diff }
    | _, _ => none

private theorem findPreimageIdx_sound {K S : List SlotTy} (ι : TEmb K S)
    {target : Fin S.length} {k : Fin K.length}
    (h : findPreimageIdx ι target = some k) : ι.toFun k = target := by
  unfold findPreimageIdx at h
  have hPred := List.find?_some h
  exact beq_iff_eq.mp hPred

/-- **Soundness of Effective-Support Kernel Contraction (`restrictToKernel_sound`):**
Every ambient valuation `σ` satisfying `a` induces a restricted kernel valuation `σ ∘ ι`
satisfying `restrictToKernel ι a` with strictly contracted slot support. -/
theorem restrictToKernel_sound {K S : List SlotTy} {w : Nat}
    (ι : TEmb K S) {a : JointSlotRel S w} {σ : Fin S.length → BitVec w}
    (h : a.Holds σ) :
    (restrictToKernel ι a).Holds (fun k => σ (ι.toFun k)) := by
  refine ⟨fun k => h.1 (ι.toFun k), ?_⟩
  intro r hr
  obtain ⟨r₀, hr₀In, hMap⟩ := List.mem_filterMap.mp hr
  cases hl : findPreimageIdx ι r₀.lhs with
  | none => rw [hl] at hMap; cases hMap
  | some kl =>
      rw [hl] at hMap
      cases hr' : findPreimageIdx ι r₀.rhs with
      | none => rw [hr'] at hMap; cases hMap
      | some kr =>
          rw [hr'] at hMap
          injection hMap with hEq
          subst hEq
          dsimp only
          rw [findPreimageIdx_sound ι hl, findPreimageIdx_sound ι hr']
          exact h.2 r₀ hr₀In

end JointSlotRel

/-! ### Joint transfer over applied e-classes

Slot identifiers are names, never type tags. The context is the caller's type
assignment read in the found class's interface order. A merge may reorder the
surviving names and may contract each input by a different amount. -/

open Aurora.Rewrite.Slotted (SlottedEGraph AppliedId SlotId)

@[expose] def slotName (ty : SlotId → SlotTy) (names : List SlotId)
    (i : Fin (names.map ty).length) : SlotId :=
  names[i.val]'(by simpa using i.isLt)

theorem slotName_type (ty : SlotId → SlotTy) (names : List SlotId)
    (i : Fin (names.map ty).length) :
    slotTyAt (names.map ty) i = ty (slotName ty names i) :=
  List.getElem_map ..

/-- Build a named subcontext injection using complete caller names, including
non-dense identifiers. Duplicate names or missing coordinates fail the check. -/
@[expose] def nameEmbedding (ty : SlotId → SlotTy) (kept old : List SlotId)
    (nd : kept.Nodup) (sub : ∀ s ∈ kept, s ∈ old) :
    TEmb (kept.map ty) (old.map ty) :=
  let pos := fun (i : Fin (kept.map ty).length) =>
    (⟨old.idxOf (slotName ty kept i), by
        rw [List.length_map, List.idxOf_lt_length_iff]
        exact sub _ (List.getElem_mem _)⟩ : Fin (old.map ty).length)
  have agrees : ∀ i, slotName ty old (pos i) = slotName ty kept i :=
    fun _ => List.getElem_idxOf _
  { toFun := pos
    inj := fun i j h => Fin.ext (nd.getElem_inj.mp
      ((agrees i).symm.trans ((congrArg (slotName ty old) h).trans (agrees j))))
    ty_pres := fun i => by rw [slotName_type, agrees, slotName_type] }

@[expose] def classValuation {w : Nat} (ty : SlotId → SlotTy) (names : List SlotId)
    (σ : SlotId → BitVec w) (i : Fin (names.map ty).length) : BitVec w :=
  σ (slotName ty names i)

@[expose] def projectJoint? {w : Nat} (ty : SlotId → SlotTy) (kept old : List SlotId)
    (a : JointSlotRel (old.map ty) w) : Option (JointSlotRel (kept.map ty) w) :=
  if h : kept.Nodup ∧ old.Nodup ∧ ∀ s ∈ kept, s ∈ old then
    some (a.restrictToKernel (nameEmbedding ty kept old h.1 h.2.2))
  else none

theorem projectJoint_sound {w : Nat} (ty : SlotId → SlotTy) (kept old : List SlotId)
    {a : JointSlotRel (old.map ty) w} {r : JointSlotRel (kept.map ty) w}
    {σ : SlotId → BitVec w} (ok : projectJoint? ty kept old a = some r)
    (h : a.Holds (classValuation ty old σ)) : r.Holds (classValuation ty kept σ) := by
  unfold projectJoint? at ok
  split at ok
  · next hn =>
    injection ok with he
    subst r
    let ι := nameEmbedding ty kept old hn.1 hn.2.2
    have hv : (fun i => classValuation ty old σ (ι.toFun i)) = classValuation ty kept σ := by
      funext i
      exact congrArg σ (List.getElem_idxOf _)
    rw [← hv]
    exact JointSlotRel.restrictToKernel_sound ι h
  · cases ok

abbrev ClassAnalysis (eg : SlottedEGraph) (a : AppliedId) (ty : SlotId → SlotTy) (w : Nat) :=
  JointSlotRel ((eg.callerSlots a).map ty) w

@[expose] def shrinkJointSlotRel {w : Nat} (eg : SlottedEGraph) (a : AppliedId)
    (s : SlotId) (ty : SlotId → SlotTy) (A : ClassAnalysis eg a ty w) :
    Option (ClassAnalysis (eg.shrinkRedundantSlot (eg.find a).id s) a ty w) :=
  projectJoint? ty ((eg.shrinkRedundantSlot (eg.find a).id s).callerSlots a) (eg.callerSlots a) A

theorem shrinkJointSlotRel_sound {w : Nat} (eg : SlottedEGraph) (a : AppliedId)
    (s : SlotId) (ty : SlotId → SlotTy) (A : ClassAnalysis eg a ty w)
    (σ : SlotId → BitVec w)
    (h : A.Holds (classValuation ty (eg.callerSlots a) σ)) :
    ∀ r, shrinkJointSlotRel eg a s ty A = some r →
      r.Holds (classValuation ty ((eg.shrinkRedundantSlot (eg.find a).id s).callerSlots a) σ) :=
  fun _ ok => projectJoint_sound ty _ _ ok h

/-- Replay both restrictions into the actual post-union leader, then intersect
the facts. No positional zip, and no claim of source equality from dropping slots. -/
@[expose] def mergeJointSlotRel {w : Nat} (eg : SlottedEGraph) (a b : AppliedId)
    (ty : SlotId → SlotTy) (A : ClassAnalysis eg a ty w) (B : ClassAnalysis eg b ty w) :
    Option (ClassAnalysis (eg.unionApplied a b) a ty w) :=
  let merged := eg.unionApplied a b
  if merged.equivAppliedId a b then
    match projectJoint? ty (merged.callerSlots a) (eg.callerSlots a) A,
          projectJoint? ty (merged.callerSlots a) (eg.callerSlots b) B with
    | some l, some r => some (l.join r)
    | _, _ => none
  else none

theorem mergeJointSlotRel_shrink_sound {w : Nat} (eg : SlottedEGraph) (a b : AppliedId)
    (ty : SlotId → SlotTy) (A : ClassAnalysis eg a ty w) (B : ClassAnalysis eg b ty w)
    (σ : SlotId → BitVec w) (r : ClassAnalysis (eg.unionApplied a b) a ty w)
    (ok : mergeJointSlotRel eg a b ty A B = some r)
    (h : A.Holds (classValuation ty (eg.callerSlots a) σ) ∨
         B.Holds (classValuation ty (eg.callerSlots b) σ)) :
    r.Holds (classValuation ty ((eg.unionApplied a b).callerSlots a) σ) := by
  unfold mergeJointSlotRel at ok
  dsimp only at ok
  split at ok
  · split at ok
    · next l r' hl hr =>
      injection ok with he
      subst r
      cases h with
      | inl ha => exact JointSlotRel.holds_join_left (projectJoint_sound ty _ _ hl ha)
      | inr hb => exact JointSlotRel.holds_join_right (projectJoint_sound ty _ _ hr hb)
    · cases ok
  · cases ok

/-! ### 2.2 Domain 2: `RangeInt` Bounded Signed-Integer Interval Domain -/

/-- Bounded signed integer interval abstract domain (`bot` or `[lo, hi]` with `lo ≤ hi`). -/
inductive RangeInt where
  | bot
  | range (lo hi : Int) (hLe : lo ≤ hi)
  deriving DecidableEq

namespace RangeInt

@[expose] def singleton (v : Int) : RangeInt :=
  .range v v (Int.le_refl v)

@[expose] def intMin (a b : Int) : Int :=
  if a ≤ b then a else b

@[expose] def intMax (a b : Int) : Int :=
  if a ≤ b then b else a

@[expose] def join : RangeInt → RangeInt → RangeInt
  | .bot, r => r
  | r, .bot => r
  | .range l₁ h₁ hl₁, .range l₂ h₂ hl₂ =>
      .range (intMin l₁ l₂) (intMax h₁ h₂) (by
        unfold intMin intMax
        split <;> split <;> omega)

@[expose] def joinLattice : JoinLattice RangeInt where
  join := join
  join_idem a := by
    cases a with
    | bot => rfl
    | range lo hi h =>
        unfold join intMin intMax
        simp only [Int.le_refl, ↓reduceIte]
  join_comm a b := by
    cases a with
    | bot => cases b <;> rfl
    | range l₁ h₁ hl₁ =>
      cases b with
      | bot => rfl
      | range l₂ h₂ hl₂ =>
          have hLo : intMin l₁ l₂ = intMin l₂ l₁ := by unfold intMin; split <;> split <;> omega
          have hHi : intMax h₁ h₂ = intMax h₂ h₁ := by unfold intMax; split <;> split <;> omega
          simp only [join, hLo, hHi]
  join_assoc a b c := by
    cases a with
    | bot => rfl
    | range l₁ h₁ hl₁ =>
      cases b with
      | bot => rfl
      | range l₂ h₂ hl₂ =>
        cases c with
        | bot => rfl
        | range l₃ h₃ hl₃ =>
            have hLo : intMin (intMin l₁ l₂) l₃ = intMin l₁ (intMin l₂ l₃) := by
              unfold intMin; repeat split <;> omega
            have hHi : intMax (intMax h₁ h₂) h₃ = intMax h₁ (intMax h₂ h₃) := by
              unfold intMax; repeat split <;> omega
            simp only [join, hLo, hHi]

@[expose] def abstractAdd : RangeInt → RangeInt → RangeInt
  | .bot, _ => .bot
  | _, .bot => .bot
  | .range l₁ h₁ hl₁, .range l₂ h₂ hl₂ =>
      .range (l₁ + l₂) (h₁ + h₂) (by omega)

@[expose] def abstractSub : RangeInt → RangeInt → RangeInt
  | .bot, _ => .bot
  | _, .bot => .bot
  | .range l₁ h₁ hl₁, .range l₂ h₂ hl₂ =>
      .range (l₁ - h₂) (h₁ - l₂) (by omega)

end RangeInt

@[expose] def InRangeInt (r : RangeInt) (v : Int) : Prop :=
  match r with
  | .bot => False
  | .range lo hi _ => lo ≤ v ∧ v ≤ hi

theorem inRangeInt_join_left {r₁ r₂ : RangeInt} {v : Int}
    (h : InRangeInt r₁ v) : InRangeInt (r₁.join r₂) v := by
  cases r₁ with
  | bot => exact False.elim h
  | range l₁ h₁ hl₁ =>
    cases r₂ with
    | bot => exact h
    | range l₂ h₂ hl₂ =>
        dsimp only [RangeInt.join, RangeInt.intMin, RangeInt.intMax, InRangeInt] at h ⊢
        split <;> split <;> omega

theorem inRangeInt_join_right {r₁ r₂ : RangeInt} {v : Int}
    (h : InRangeInt r₂ v) : InRangeInt (r₁.join r₂) v := by
  have hComm : r₁.join r₂ = r₂.join r₁ := RangeInt.joinLattice.join_comm r₁ r₂
  rw [hComm]
  exact inRangeInt_join_left h

theorem InRangeInt_add {r₁ r₂ : RangeInt} {v₁ v₂ : Int}
    (h₁ : InRangeInt r₁ v₁) (h₂ : InRangeInt r₂ v₂) :
    InRangeInt (r₁.abstractAdd r₂) (v₁ + v₂) := by
  cases r₁ with
  | bot => exact False.elim h₁
  | range l₁ u₁ _ =>
    cases r₂ with
    | bot => exact False.elim h₂
    | range l₂ u₂ _ =>
        dsimp only [RangeInt.abstractAdd, InRangeInt] at h₁ h₂ ⊢
        omega

theorem InRangeInt_sub {r₁ r₂ : RangeInt} {v₁ v₂ : Int}
    (h₁ : InRangeInt r₁ v₁) (h₂ : InRangeInt r₂ v₂) :
    InRangeInt (r₁.abstractSub r₂) (v₁ - v₂) := by
  cases r₁ with
  | bot => exact False.elim h₁
  | range l₁ u₁ _ =>
    cases r₂ with
    | bot => exact False.elim h₂
    | range l₂ u₂ _ =>
        dsimp only [RangeInt.abstractSub, InRangeInt] at h₁ h₂ ⊢
        omega

@[expose] def checkNoModWrap (r : RangeInt) (q : Nat) : Bool :=
  match r with
  | .bot => true
  | .range lo hi _ => decide (2 * lo.natAbs < q ∧ 2 * hi.natAbs < q)

theorem checkNoModWrap_sound {r : RangeInt} {q : Nat} {v : Int}
    (hCheck : checkNoModWrap r q = true) (hIn : InRangeInt r v) :
    2 * v.natAbs < q := by
  cases r with
  | bot => exact False.elim hIn
  | range lo hi _ =>
      simp only [checkNoModWrap, decide_eq_true_eq] at hCheck
      dsimp only [InRangeInt] at hIn
      omega

/-! ### 2.3 Domain 3: `NormCoeffect` (First-Class Lattice + FHE Noise Coeffect) -/

structure NormCoeffect where
  infNorm       : Nat
  l2NormSq      : Nat
  fheNoiseLevel : Nat
  deriving DecidableEq, Repr, Inhabited

namespace NormCoeffect

@[expose] def join (a b : NormCoeffect) : NormCoeffect where
  infNorm       := Nat.max a.infNorm b.infNorm
  l2NormSq      := Nat.max a.l2NormSq b.l2NormSq
  fheNoiseLevel := Nat.max a.fheNoiseLevel b.fheNoiseLevel

@[expose] def joinLattice : JoinLattice NormCoeffect where
  join := join
  join_idem a := by cases a; simp only [join, Nat.max_self]
  join_comm a b := by cases a; cases b; simp only [join, Nat.max_comm]
  join_assoc a b c := by cases a; cases b; cases c; simp only [join, Nat.max_assoc]

@[expose] def add (a b : NormCoeffect) : NormCoeffect where
  infNorm       := a.infNorm + b.infNorm
  l2NormSq      := 2 * (a.l2NormSq + b.l2NormSq)
  fheNoiseLevel := Nat.max a.fheNoiseLevel b.fheNoiseLevel

@[expose] def mul (a b : NormCoeffect) : NormCoeffect where
  infNorm       := a.infNorm * b.infNorm
  l2NormSq      := a.l2NormSq * b.l2NormSq
  fheNoiseLevel := a.fheNoiseLevel + b.fheNoiseLevel + 1

@[expose] def linearFold (z₁ z₂ : NormCoeffect) (chalInfBound : Nat) : NormCoeffect where
  infNorm       := z₁.infNorm + chalInfBound * z₂.infNorm
  l2NormSq      := 2 * (z₁.l2NormSq + chalInfBound * chalInfBound * z₂.l2NormSq)
  fheNoiseLevel := Nat.max z₁.fheNoiseLevel z₂.fheNoiseLevel

end NormCoeffect

@[expose] def vecL2NormSq : List Int → Nat
  | [] => 0
  | x :: xs => x.natAbs * x.natAbs + vecL2NormSq xs

@[expose] def VecBoundedBy (nc : NormCoeffect) (v : List Int) : Prop :=
  (∀ x ∈ v, x.natAbs ≤ nc.infNorm) ∧ vecL2NormSq v ≤ nc.l2NormSq

private theorem int_natAbs_add_mul_le (a c b : Int) :
    (a + c * b).natAbs ≤ a.natAbs + c.natAbs * b.natAbs := by
  have h1 : (a + c * b).natAbs ≤ a.natAbs + (c * b).natAbs := Int.natAbs_add_le a (c * b)
  rw [Int.natAbs_mul] at h1
  exact h1

theorem linearFold_infNorm_sound (nc₁ nc₂ : NormCoeffect) (chalInfBound : Nat)
    (a b c : Int)
    (ha : a.natAbs ≤ nc₁.infNorm)
    (hb : b.natAbs ≤ nc₂.infNorm)
    (hc : c.natAbs ≤ chalInfBound) :
    (a + c * b).natAbs ≤ (NormCoeffect.linearFold nc₁ nc₂ chalInfBound).infNorm := by
  dsimp only [NormCoeffect.linearFold]
  have hTri := int_natAbs_add_mul_le a c b
  have hMul : c.natAbs * b.natAbs ≤ chalInfBound * nc₂.infNorm := Nat.mul_le_mul hc hb
  exact Nat.le_trans hTri (Nat.add_le_add ha hMul)

@[expose] def checkMsisNormSafe (kappa modulusQ betaSisSq : Nat) (nc : NormCoeffect) : Bool :=
  decide (2 ≤ kappa ∧ 2 * nc.infNorm < modulusQ ∧ nc.l2NormSq ≤ betaSisSq)

theorem checkMsisNormSafe_sound {kappa modulusQ betaSisSq : Nat} {nc : NormCoeffect}
    (hSafe : checkMsisNormSafe kappa modulusQ betaSisSq nc = true) :
    2 ≤ kappa ∧ 2 * nc.infNorm < modulusQ ∧ nc.l2NormSq ≤ betaSisSq := by
  unfold checkMsisNormSafe at hSafe
  exact of_decide_eq_true hSafe

theorem checkMsisNormSafe_admits_lattice_spec
    (sec : SecrecyLabel) (variety : LatticeVariety)
    (kappa modulusQ betaSisSq challengeBits tierRbrBits : Nat)
    (nc : NormCoeffect)
    (hSafe : checkMsisNormSafe kappa modulusQ betaSisSq nc = true)
    (hInfPos : 0 < nc.infNorm)
    (hWidth : tierRbrBits ≤ challengeBits) :
    let spec : ProofBackendSpec :=
      { family := .latticeAjtaiFold variety (selectLatticeHiding sec variety)
        assumption := .moduleSis kappa nc.infNorm modulusQ
        extractor := .rewindingRomMsis
        challengeBits := challengeBits
        tierRbrBits := tierRbrBits
        latticeRingDimD := 512 }
    spec.Admitted sec false := by
  have ⟨hKappa, hNoWrap, _⟩ := checkMsisNormSafe_sound hSafe
  refine ⟨hWidth, ?_, ?_, ?_, ?_⟩
  · intro _ hEq; cases hEq
  · intro hHid v hEq
    injection hEq with _ hMode
    rw [hHid] at hMode
    cases variety <;> cases hMode
  · intro k b q hAssump
    injection hAssump with hk hb hq
    subst hk; subst hb; subst hq
    exact ⟨hKappa, hInfPos, hNoWrap, by dsimp only; omega⟩
  · intro hFalse; cases hFalse

/-! ### 2.4 Domain 4: `SecrecyGrade` Lattice & Public-Boundary Discharge -/

@[expose] def secrecyJoinLattice : JoinLattice SecrecyLabel where
  join := SecrecyLabel.join
  join_idem a := by cases a <;> rfl
  join_comm a b := by cases a <;> cases b <;> rfl
  join_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl

@[expose] def dischargeBoundarySecrecy (fam : PcsBackendFamily) (sec : SecrecyLabel) :
    Option SecrecyLabel :=
  match sec with
  | .pub => some .pub
  | .hid =>
      match fam with
      | .clearWitness => none
      | .voleInTheHead => some .pub
      | .hashCodewordBcs _ => some .pub
      | .latticeAjtaiFold _ .unblindedRaw => none
      | .latticeAjtaiFold _ .whiteoutStatHiding => some .pub
      | .latticeAjtaiFold _ .mpcSecretShared => some .pub

@[expose] def dischargeBoundarySecrecyChecked (fam : PcsBackendFamily)
    (hasHidingOpening : Bool) (sec : SecrecyLabel) : Option SecrecyLabel :=
  match sec with
  | .pub => some .pub
  | .hid =>
      match fam with
      | .hashCodewordBcs _ => if hasHidingOpening then some .pub else none
      | _ => dischargeBoundarySecrecy fam .hid

theorem dischargeBoundarySecrecy_rejects_clear :
    dischargeBoundarySecrecy .clearWitness .hid = none := rfl

theorem dischargeBoundarySecrecy_rejects_unblinded_lattice (v : LatticeVariety) :
    dischargeBoundarySecrecy (.latticeAjtaiFold v .unblindedRaw) .hid = none := rfl

theorem dischargeBoundarySecrecy_hid_sound (fam : PcsBackendFamily) (out : SecrecyLabel)
    (hOk : dischargeBoundarySecrecy fam .hid = some out) :
    out = .pub ∧
    fam ≠ .clearWitness ∧
    ∀ v : LatticeVariety, fam ≠ .latticeAjtaiFold v .unblindedRaw := by
  cases fam with
  | clearWitness => cases hOk
  | voleInTheHead =>
      injection hOk with hOut
      exact ⟨hOut.symm, (fun h => by cases h), (fun _ h => by cases h)⟩
  | hashCodewordBcs _ =>
      injection hOk with hOut
      exact ⟨hOut.symm, (fun h => by cases h), (fun _ h => by cases h)⟩
  | latticeAjtaiFold v hm =>
      cases hm with
      | unblindedRaw => cases hOk
      | whiteoutStatHiding =>
          injection hOk with hOut
          exact ⟨hOut.symm, (fun h => by cases h), (fun _ h => by cases h)⟩
      | mpcSecretShared =>
          injection hOk with hOut
          exact ⟨hOut.symm, (fun h => by cases h), (fun _ h => by cases h)⟩

/-! ### 2.5 Domain 5: `HankelMbp` Cut-Matrix Width Lower Bound & Bank-Conflict Layout Certificate -/

@[expose] def dedupList {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | x :: xs =>
      let rest := dedupList xs
      if memBool x rest then rest else x :: rest

private theorem dedupList_nodup {α : Type} [DecidableEq α] :
    (l : List α) → VecNodup (dedupList l)
  | [] => .nil
  | x :: xs => by
      dsimp only [dedupList]
      cases hMem : memBool x (dedupList xs) with
      | true => exact dedupList_nodup xs
      | false =>
          exact .cons ((memBool_eq_false_iff x (dedupList xs)).mp hMem) (dedupList_nodup xs)

private theorem mem_of_mem_dedupList {α : Type} [DecidableEq α] {z : α} :
    {l : List α} → z ∈ dedupList l → z ∈ l
  | [], h => by cases h
  | x :: xs, h => by
      dsimp only [dedupList] at h
      cases hMem : memBool x (dedupList xs) with
      | true =>
          rw [hMem] at h
          exact .tail _ (mem_of_mem_dedupList h)
      | false =>
          rw [hMem] at h
          cases List.mem_cons.mp h with
          | inl hEq => subst hEq; exact .head _
          | inr hTl => exact .tail _ (mem_of_mem_dedupList hTl)

/-! ### Quotient ports

One is intrinsically unary. The schema is fixed when comparing two ports.
Only keys of the children are sorted, after leader finding and orbit reduction.
The container never licenses associative flattening. -/

inductive PortContainer (α : Type) where
  | one (x : α)
  | seq (xs : List α)
  | bag (xs : List α)
  | set (xs : List α)

namespace PortContainer

@[expose] def map {α β : Type} (f : α → β) : PortContainer α → PortContainer β
  | .one x => .one (f x)
  | .seq xs => .seq (xs.map f)
  | .bag xs => .bag (xs.map f)
  | .set xs => .set (xs.map f)

@[expose] def canonical {α : Type} [DecidableEq α] [LE α] [DecidableLE α] :
    PortContainer α → List α
  | .one x => [x]
  | .seq xs => xs
  | .bag xs => xs.mergeSort
  | .set xs => (dedupList xs).mergeSort

variable {α : Type} [DecidableEq α] [LE α] [DecidableLE α] [Std.IsLinearOrder α]

omit [DecidableEq α] in
private theorem sorted_eq_iff (xs ys : List α) :
    xs.mergeSort = ys.mergeSort ↔ xs.Perm ys := by
  have ordered (zs : List α) : zs.mergeSort.Pairwise (· ≤ ·) := by
    have h := List.pairwise_mergeSort (le := fun a b : α => decide (a ≤ b))
      (by intro a b c; simp only [decide_eq_true_eq]; exact Std.le_trans)
      (by intro a b; simp only [Bool.or_eq_true, decide_eq_true_eq]; exact Std.le_total) zs
    simpa only [decide_eq_true_eq] using h
  have px : xs.mergeSort.Perm xs := List.mergeSort_perm _ _
  have py : ys.mergeSort.Perm ys := List.mergeSort_perm _ _
  constructor
  · intro he
    rw [he] at px
    exact px.symm.trans py
  · intro hp
    exact List.Perm.eq_of_pairwise (fun _ _ _ _ => Std.le_antisymm)
      (ordered xs) (ordered ys) (px.trans (hp.trans py.symm))

theorem bag_eq_iff (xs ys : List α) :
    canonical (.bag xs) = canonical (.bag ys) ↔ xs.Perm ys :=
  sorted_eq_iff xs ys

private theorem dedup_spec {β : Type} [DecidableEq β] (xs : List β) :
    (dedupList xs).Nodup ∧ ∀ x, x ∈ dedupList xs ↔ x ∈ xs := by
  induction xs with
  | nil => simp [dedupList]
  | cons x xs ih =>
    rw [dedupList]
    by_cases h : x ∈ dedupList xs
    · simp only [(memBool_eq_true_iff _ _).mpr h, ↓reduceIte]
      refine ⟨ih.1, fun z => ?_⟩
      rw [ih.2, List.mem_cons]
      exact ⟨Or.inr, fun hz => hz.elim (fun he => he.symm ▸ (ih.2 x).mp h) id⟩
    · simp only [(memBool_eq_false_iff _ _).mpr h, Bool.false_eq_true, ↓reduceIte,
        List.nodup_cons, h, ih.1, List.mem_cons, ih.2, not_false_eq_true, and_self, implies_true]

theorem set_eq_iff (xs ys : List α) :
    canonical (.set xs) = canonical (.set ys) ↔ ∀ x, x ∈ xs ↔ x ∈ ys := by
  rw [canonical, canonical, sorted_eq_iff,
    List.perm_ext_iff_of_nodup (dedup_spec xs).1 (dedup_spec ys).1]
  simp only [(dedup_spec xs).2, (dedup_spec ys).2]

end PortContainer

/-- Typed m * a over an actual class. Formal slots are read in interface
order, including after deletion of a non-final slot. -/
@[expose] def appliedOfEmbedding (eg : SlottedEGraph) (cid : Nat)
    (formal caller : SlotId → SlotTy) (names : List SlotId)
    (m : TEmb ((eg.classSlots cid).map formal) (names.map caller)) : AppliedId :=
  let slots := eg.classSlots cid
  ⟨cid, ⟨(finRange (slots.map formal).length).map fun i =>
    (slotName formal slots i, slotName caller names (m.toFun i))⟩⟩

/-- A finite group presentation attached to one found class. The two checks
compare actions on the active coordinates, independent of map entry order.
The producer must supply the full recorded group, including identity. -/
structure ClassAction (eg : SlottedEGraph) (cid : Nat) (ty : SlotId → SlotTy) where
  group : AutGroup ((eg.classSlots cid).map ty)
  recorded : ∀ π ∈ group.elems, ∃ cls, eg.classes[cid]? = some cls ∧
    ∃ m ∈ cls.symmetries, ∀ i, m.applyD (slotName ty (eg.classSlots cid) i) =
      slotName ty (eg.classSlots cid) (π.fwd i)
  covers : ∀ cls, eg.classes[cid]? = some cls → ∀ m ∈ cls.symmetries,
    ∃ π ∈ group.elems, ∀ i, m.applyD (slotName ty (eg.classSlots cid) i) =
      slotName ty (eg.classSlots cid) (π.fwd i)

namespace ClassAction

variable {eg : SlottedEGraph} {cid : Nat} {ty : SlotId → SlotTy}

/-- Minimize caller maps inside one found class. Distinct classes are keyed separately. -/
@[expose] def key (act : ClassAction eg cid ty) (m : Slotted.SlotMap) : List Nat :=
  leastOrbit act.group (fun i => m.applyD (slotName ty (eg.classSlots cid) i))

theorem key_eq_of_recorded (act : ClassAction eg cid ty) (cls : Slotted.SlottedEClass)
    (hc : eg.classes[cid]? = some cls) (m m' sym : Slotted.SlotMap) (hs : sym ∈ cls.symmetries)
    (align : ∀ s ∈ eg.classSlots cid, m'.applyD s = m.applyD (sym.applyD s)) :
    act.key m' = act.key m := by
  obtain ⟨π, hp, hπ⟩ := act.covers cls hc sym hs
  unfold key
  rw [← leastOrbit_eq_of_aut act.group (fun i => m.applyD (slotName ty (eg.classSlots cid) i)) π hp]
  apply congrArg (leastOrbit act.group)
  funext i
  rw [align (slotName ty (eg.classSlots cid) i) (List.getElem_mem _), hπ]

/-- Normalize sibling invocations of one class. Failure to resolve to that
leader is an error rather than an empty or aliased key. -/
@[expose] def invocationPort? (act : ClassAction eg cid ty) (p : PortContainer AppliedId) :
    Option (List Slotted.ENodeChild) :=
  let keys := p.map (fun a =>
    let l := eg.find a
    if l.id = cid then some (act.key l.map) else none)
  let collect := fun (xs : List (Option (List Nat))) => xs.mapM id
  let normal := match keys with
    | .one x => x.map fun v => [v]
    | .seq xs => collect xs
    | .bag xs => (collect xs).map fun vs => PortContainer.canonical (.bag vs)
    | .set xs => (collect xs).map fun vs => PortContainer.canonical (.set vs)
  normal.map fun vs => vs.map fun v => .appId ⟨cid, ⟨(eg.classSlots cid).zip v⟩⟩

end ClassAction

/-- Interpret a port of free coordinates using the same canonical sequence
for hashcons and valence-checked ABT extraction. The caller supplies a licensed
schema. In particular, set contraction may make a fixed arity inadmissible. -/
@[expose] def addPortABT? (eg : SlottedEGraph) (ctx : List SlotId)
    (op : ABT.KernelOp) (port : PortContainer SlotId) :
    Option (ABT.ABT × AppliedId × SlottedEGraph) := do
  let args := port.canonical
  let t ← Slotted.slottedToAbt ctx (.node op (args.map fun s => .plain (.var s)))
  return (t, eg.addENode ⟨op, args.map .slot⟩)

theorem port_bag_add_invariant (eg : SlottedEGraph) (ctx xs ys : List SlotId)
    (h : xs.Perm ys) :
    addPortABT? eg ctx (.Prim64 (.bin .add)) (.bag xs) =
    addPortABT? eg ctx (.Prim64 (.bin .add)) (.bag ys) := by
  unfold addPortABT?
  rw [(PortContainer.bag_eq_iff _ _).mpr h]

private theorem length_eraseOne_add_one {α : Type} [DecidableEq α] (a : α) :
    (l : List α) → a ∈ l → (eraseOne a l).length + 1 = l.length
  | [], h => by cases h
  | x :: xs, h => by
      unfold eraseOne
      if hxa : x = a then
        subst hxa
        simp only [↓reduceIte, List.length_cons]
      else
        simp only [hxa, ↓reduceIte, List.length_cons]
        cases List.mem_cons.mp h with
        | inl hax => exact absurd hax.symm hxa
        | inr hTl =>
            have ih := length_eraseOne_add_one a xs hTl
            omega

private theorem mem_eraseOne_of_ne_local {α : Type} [DecidableEq α] {a y : α} (hne : y ≠ a) :
    {l : List α} → y ∈ l → y ∈ eraseOne a l
  | [], h => by cases h
  | x :: xs, h => by
      unfold eraseOne
      if hxa : x = a then
        subst hxa
        simp only [↓reduceIte]
        cases List.mem_cons.mp h with
        | inl hyx => exact absurd hyx hne
        | inr hTl => exact hTl
      else
        simp only [hxa, ↓reduceIte]
        cases List.mem_cons.mp h with
        | inl hyx => subst hyx; exact .head _
        | inr hTl => exact .tail _ (mem_eraseOne_of_ne_local hne hTl)

private theorem nodup_length_le_of_subset {α : Type} [DecidableEq α] :
    (A B : List α) → VecNodup A → (∀ x ∈ A, x ∈ B) → A.length ≤ B.length
  | [], _, _, _ => Nat.zero_le _
  | a :: as, B, .cons hNotIn hAsNd, hSub => by
      have haInB : a ∈ B := hSub a (.head _)
      have hSubErase : ∀ x ∈ as, x ∈ eraseOne a B := by
        intro x hx
        have hxa : x ≠ a := fun hEq => hNotIn (hEq ▸ hx)
        exact mem_eraseOne_of_ne_local hxa (hSub x (.tail _ hx))
      have ih := nodup_length_le_of_subset as (eraseOne a B) hAsNd hSubErase
      have hLen := length_eraseOne_add_one a B haInB
      simp only [List.length_cons]
      omega

private theorem finRange_length_local : (w : Nat) → (finRange w).length = w
  | 0 => rfl
  | w + 1 => by
      unfold finRange
      simp [finRange_length_local w]

@[expose] def cutRowSig {k₁ k₂ : Nat}
    (f : (Fin k₁ → Bool) → (Fin k₂ → Bool) → Bool)
    (ys : List (Fin k₂ → Bool)) (x : Fin k₁ → Bool) : List Bool :=
  ys.map (f x)

@[expose] def distinctCutRows {k₁ k₂ : Nat}
    (f : (Fin k₁ → Bool) → (Fin k₂ → Bool) → Bool)
    (xs : List (Fin k₁ → Bool)) (ys : List (Fin k₂ → Bool)) : Nat :=
  (dedupList (xs.map (cutRowSig f ys))).length

structure CutFactorization (k₁ k₂ w : Nat)
    (f : (Fin k₁ → Bool) → (Fin k₂ → Bool) → Bool) where
  leftState : (Fin k₁ → Bool) → Fin w
  rightEval : Fin w → (Fin k₂ → Bool) → Bool
  factor_eq : ∀ x y, rightEval (leftState x) y = f x y

theorem hankel_cut_width_lower_bound {k₁ k₂ w : Nat}
    {f : (Fin k₁ → Bool) → (Fin k₂ → Bool) → Bool}
    (cf : CutFactorization k₁ k₂ w f)
    (xs : List (Fin k₁ → Bool)) (ys : List (Fin k₂ → Bool)) :
    distinctCutRows f xs ys ≤ w := by
  unfold distinctCutRows
  let stateRow : Fin w → List Bool := fun q => ys.map (cf.rightEval q)
  let allRows : List (List Bool) := (finRange w).map stateRow
  have hSub : ∀ s ∈ dedupList (xs.map (cutRowSig f ys)), s ∈ allRows := by
    intro s hs
    have hInMap : s ∈ xs.map (cutRowSig f ys) := mem_of_mem_dedupList hs
    obtain ⟨x, _, hxEq⟩ := List.mem_map.mp hInMap
    have hRowEq : cutRowSig f ys x = stateRow (cf.leftState x) := by
      unfold cutRowSig stateRow
      refine List.map_congr_left ?_
      intro y _
      exact (cf.factor_eq x y).symm
    rw [← hxEq, hRowEq]
    exact List.mem_map.mpr ⟨cf.leftState x, mem_finRange (cf.leftState x), rfl⟩
  have hLe := nodup_length_le_of_subset _ allRows (dedupList_nodup _) hSub
  have hAllLen : allRows.length = w := by
    dsimp only [allRows]
    rw [List.length_map, finRange_length_local w]
  rw [hAllLen] at hLe
  exact hLe

structure LayoutBankCert (k b : Nat) where
  pBank         : F2Mat b k
  mSwizInv      : F2Mat k k
  aThr          : F2Mat k b
  zeroConflicts : checkZeroBankConflict pBank mSwizInv aThr = true

theorem layoutBankCert_injective_sound {k b : Nat} (cert : LayoutBankCert k b)
    (t₁ t₂ : Fin b → Bool)
    (hSameBank : sramBankOf cert.pBank cert.mSwizInv cert.aThr t₁ =
                 sramBankOf cert.pBank cert.mSwizInv cert.aThr t₂) :
    t₁ = t₂ :=
  (checkZeroBankConflict_iff_injective cert.pBank cert.mSwizInv cert.aThr).mp
    cert.zeroConflicts t₁ t₂ hSameBank

/-! ## 3. Guiraud $\mathcal{O}(X, Y, M)$ Multi-Wire 3-Polygraph Termination Orders (Guiraud 2006, 0612083) -/

/-- Pointwise order `≤` on `n`-wire current vectors `Fin n → Nat`. -/
@[expose] def VecLe {n : Nat} (a b : Fin n → Nat) : Prop :=
  ∀ i : Fin n, a i ≤ b i

/-- Positive wire current predicate (`∀ i, 1 ≤ x i`, representing Guiraud's $\mathbb{N}^*$). -/
@[expose] def PosCurrent {n : Nat} (x : Fin n → Nat) : Prop :=
  ∀ i : Fin n, 1 ≤ x i

/-- Split a concatenated `(m + p)`-wire vector into left `Fin m` and right `Fin p` slices. -/
@[expose] def splitWireL {m p : Nat} (x : Fin (m + p) → Nat) : Fin m → Nat :=
  fun i => x ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right m p)⟩

@[expose] def splitWireR {m p : Nat} (x : Fin (m + p) → Nat) : Fin p → Nat :=
  fun j => x ⟨m + j.val, Nat.add_lt_add_left j.isLt m⟩

/-- Concatenate `Fin m → Nat` and `Fin p → Nat` into `Fin (m + p) → Nat`. -/
@[expose] def concatWires {m p : Nat} (a : Fin m → Nat) (b : Fin p → Nat) : Fin (m + p) → Nat :=
  fun ⟨i, hi⟩ =>
    if hlt : i < m then a ⟨i, hlt⟩
    else b ⟨i - m, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hlt) hi⟩

/-- **Arrow in Guiraud's Product Category $\mathcal{O}(\mathbb{N}^*, \mathbb{N}^*, \mathbb{N})$
(Guiraud 2006, Section 5, Lemma 5.1):**
A multi-wire circuit `f : m → n` carries monotone descending forward current `fwd : X^m → X^n`,
monotone ascending backward demand `bwd : Y^n → Y^m`, and monotone heat production
`heat : X^m × Y^n → M`. -/
structure GuiraudArrow (m n : Nat) where
  fwd       : (Fin m → Nat) → (Fin n → Nat)
  bwd       : (Fin n → Nat) → (Fin m → Nat)
  heat      : (Fin m → Nat) → (Fin n → Nat) → Nat
  fwd_mono  : ∀ x₁ x₂, VecLe x₁ x₂ → VecLe (fwd x₁) (fwd x₂)
  bwd_mono  : ∀ y₁ y₂, VecLe y₁ y₂ → VecLe (bwd y₁) (bwd y₂)
  heat_mono : ∀ x₁ x₂ y₁ y₂, VecLe x₁ x₂ → VecLe y₁ y₂ → heat x₁ y₁ ≤ heat x₂ y₂

namespace GuiraudArrow

/-- Identity `n`-wire arrow `(id, id, 0)`. -/
@[expose] def id (n : Nat) : GuiraudArrow n n where
  fwd       := fun x => x
  bwd       := fun y => y
  heat      := fun _ _ => 0
  fwd_mono  := fun _ _ h => h
  bwd_mono  := fun _ _ h => h
  heat_mono := fun _ _ _ _ _ _ => Nat.le_refl 0

/-- **Sequential Composition `g ∘ f`** (Guiraud 2006, Section 5):
`[g ∘ f](x, y) = [f](x, g^*(y)) + [g](f_*(x), y)`. -/
@[expose] def comp {m n p : Nat} (g : GuiraudArrow n p) (f : GuiraudArrow m n) :
    GuiraudArrow m p where
  fwd       := fun x => g.fwd (f.fwd x)
  bwd       := fun y => f.bwd (g.bwd y)
  heat      := fun x y => f.heat x (g.bwd y) + g.heat (f.fwd x) y
  fwd_mono  := fun _ _ hx => g.fwd_mono _ _ (f.fwd_mono _ _ hx)
  bwd_mono  := fun _ _ hy => f.bwd_mono _ _ (g.bwd_mono _ _ hy)
  heat_mono := fun _ _ _ _ hx hy =>
    Nat.add_le_add
      (f.heat_mono _ _ _ _ hx (g.bwd_mono _ _ hy))
      (g.heat_mono _ _ _ _ (f.fwd_mono _ _ hx) hy)

/-- **Parallel Tensor Product `f ⊗ g`** (Guiraud 2006, Section 5):
`[f ⊗ g]((x, x'), (y, y')) = [f](x, y) + [g](x', y')`. -/
@[expose] def tensor {m n p q : Nat} (f : GuiraudArrow m n) (g : GuiraudArrow p q) :
    GuiraudArrow (m + p) (n + q) where
  fwd       := fun xx => concatWires (f.fwd (splitWireL xx)) (g.fwd (splitWireR xx))
  bwd       := fun yy => concatWires (f.bwd (splitWireL yy)) (g.bwd (splitWireR yy))
  heat      := fun xx yy => f.heat (splitWireL xx) (splitWireL yy) +
                            g.heat (splitWireR xx) (splitWireR yy)
  fwd_mono  := fun _ _ h ⟨i, hi⟩ => by
    dsimp only [concatWires]
    split
    · exact f.fwd_mono _ _ (fun j => h ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right m p)⟩) _
    · exact g.fwd_mono _ _ (fun j => h ⟨m + j.val, Nat.add_lt_add_left j.isLt m⟩) _
  bwd_mono  := fun _ _ h ⟨i, hi⟩ => by
    dsimp only [concatWires]
    split
    · exact f.bwd_mono _ _ (fun j => h ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right n q)⟩) _
    · exact g.bwd_mono _ _ (fun j => h ⟨n + j.val, Nat.add_lt_add_left j.isLt n⟩) _
  heat_mono := fun _ _ _ _ hx hy =>
    Nat.add_le_add
      (f.heat_mono _ _ _ _ (fun j => hx _) (fun j => hy _))
      (g.heat_mono _ _ _ _ (fun j => hx _) (fun j => hy _))

end GuiraudArrow

/-- **Guiraud Strict Reduction Order `f ≻ g`** (Guiraud 2006, Section 5):
For all positive currents `x ∈ (ℕ*)^m`, `y ∈ (ℕ*)^n`:
`g_*(x) ≤ f_*(x)`, `g^*(y) ≤ f^*(y)`, and `[g](x, y) < [f](x, y)`. -/
@[expose] def GuiraudGt {m n : Nat} (f g : GuiraudArrow m n) : Prop :=
  ∀ (x : Fin m → Nat) (y : Fin n → Nat),
    PosCurrent x → PosCurrent y →
    VecLe (g.fwd x) (f.fwd x) ∧
    VecLe (g.bwd y) (f.bwd y) ∧
    g.heat x y < f.heat x y

/-- **Guiraud Theorem 5.2 — Left Sequential Compatibility (`guiraud_comp_compat_left`):**
If `f ≻ g` and `h` preserves positive backward demands, then `h ∘ f ≻ h ∘ g`. -/
theorem guiraud_comp_compat_left {m n p : Nat}
    (h : GuiraudArrow n p) {f g : GuiraudArrow m n}
    (hPosBwd : ∀ y, PosCurrent y → PosCurrent (h.bwd y))
    (hGt : GuiraudGt f g) :
    GuiraudGt (GuiraudArrow.comp h f) (GuiraudArrow.comp h g) := by
  intro x y hx hy
  obtain ⟨hFwd, hBwd, hHeat⟩ := hGt x (h.bwd y) hx (hPosBwd y hy)
  refine ⟨h.fwd_mono _ _ hFwd, hBwd, ?_⟩
  dsimp only [GuiraudArrow.comp]
  have hH2 : h.heat (g.fwd x) y ≤ h.heat (f.fwd x) y :=
    h.heat_mono _ _ _ _ hFwd (fun _ => Nat.le_refl _)
  omega

/-- **Guiraud Theorem 5.2 — Right Sequential Compatibility (`guiraud_comp_compat_right`):**
If `f ≻ g` and `h` preserves positive forward currents, then `f ∘ h ≻ g ∘ h`. -/
theorem guiraud_comp_compat_right {m n p : Nat}
    {f g : GuiraudArrow n p} (h : GuiraudArrow m n)
    (hPosFwd : ∀ x, PosCurrent x → PosCurrent (h.fwd x))
    (hGt : GuiraudGt f g) :
    GuiraudGt (GuiraudArrow.comp f h) (GuiraudArrow.comp g h) := by
  intro x y hx hy
  obtain ⟨hFwd, hBwd, hHeat⟩ := hGt (h.fwd x) y (hPosFwd x hx) hy
  refine ⟨hFwd, h.bwd_mono _ _ hBwd, ?_⟩
  dsimp only [GuiraudArrow.comp]
  have hH1 : h.heat x (g.bwd y) ≤ h.heat x (f.bwd y) :=
    h.heat_mono _ _ _ _ (fun _ => Nat.le_refl _) hBwd
  omega

/-- **Guiraud Theorem 5.2 — Parallel Tensor Compatibility (`guiraud_tensor_compat`):**
If `f ≻ g`, then `f ⊗ h ≻ g ⊗ h` for every parallel circuit `h`. -/
theorem guiraud_tensor_compat {m n p q : Nat}
    {f g : GuiraudArrow m n} (h : GuiraudArrow p q)
    (hGt : GuiraudGt f g) :
    GuiraudGt (GuiraudArrow.tensor f h) (GuiraudArrow.tensor g h) := by
  intro xx yy hxx hyy
  have hxl : PosCurrent (splitWireL xx) := fun i => hxx _
  have hyl : PosCurrent (splitWireL yy) := fun i => hyy _
  obtain ⟨hFwd, hBwd, hHeat⟩ := hGt (splitWireL xx) (splitWireL yy) hxl hyl
  refine ⟨?_, ?_, ?_⟩
  · intro ⟨i, hi⟩
    dsimp only [GuiraudArrow.tensor, concatWires]
    split
    · exact hFwd _
    · exact Nat.le_refl _
  · intro ⟨i, hi⟩
    dsimp only [GuiraudArrow.tensor, concatWires]
    split
    · exact hBwd _
    · exact Nat.le_refl _
  · dsimp only [GuiraudArrow.tensor]
    omega

/-- **Explicit Fan-Out Duplication $\Delta : 1 \to 2$ (`guiraudDup`):**
Duplicates forward current `x ↦ (x, x)`, **sums ascending backward demands**
`(y₁, y₂) ↦ y₁ + y₂` (`y_i ≥ 1`), and charges `dupWeight * x * (y₁ + y₂)` heat. -/
@[expose] def guiraudDup (dupWeight : Nat) : GuiraudArrow 1 2 where
  fwd       := fun x _ => x ⟨0, by decide⟩
  bwd       := fun y _ => y ⟨0, by decide⟩ + y ⟨1, by decide⟩
  heat      := fun x y => dupWeight * x ⟨0, by decide⟩ * (y ⟨0, by decide⟩ + y ⟨1, by decide⟩)
  fwd_mono  := fun _ _ hx _ => hx ⟨0, by decide⟩
  bwd_mono  := fun _ _ hy _ => Nat.add_le_add (hy ⟨0, by decide⟩) (hy ⟨1, by decide⟩)
  heat_mono := fun _ _ _ _ hx hy =>
    Nat.mul_le_mul
      (Nat.mul_le_mul_left dupWeight (hx ⟨0, by decide⟩))
      (Nat.add_le_add (hy ⟨0, by decide⟩) (hy ⟨1, by decide⟩))

/-- Unary algebraic gate $\phi : 1 \to 1$ increasing forward current by `degBump`, passing
backward demand `y ↦ y`, and producing heat `gateBase + gateScale * y`. -/
@[expose] def guiraudUnaryGate (degBump gateBase gateScale : Nat) : GuiraudArrow 1 1 where
  fwd       := fun x _ => x ⟨0, by decide⟩ + degBump
  bwd       := fun y _ => y ⟨0, by decide⟩
  heat      := fun _ y => gateBase + gateScale * y ⟨0, by decide⟩
  fwd_mono  := fun _ _ hx _ => Nat.add_le_add_right (hx ⟨0, by decide⟩) degBump
  bwd_mono  := fun _ _ hy _ => hy ⟨0, by decide⟩
  heat_mono := fun _ _ _ _ _ hy =>
    Nat.add_le_add_left (Nat.mul_le_mul_left gateScale (hy ⟨0, by decide⟩)) gateBase

/-- **Guiraud Duplicating-Rewrite Heat Decrease (`guiraud_dup_distribution_heat_decreases`):**
Distributing a gate $\phi$ across fan-out duplication $\Delta : 1 \to 2$
(`Δ ∘ φ ⇝ (φ ⊗ φ) ∘ Δ`) **strictly decreases polygraphic heat** (`GuiraudGt`) whenever
`0 < degBump` and `gateBase < degBump * 2` (with `dupWeight = 1`): backward demand summation
`Y_in = Y₁ + Y₂ ≥ 2` strictly dominates the extra gate copy! -/
theorem guiraud_dup_distribution_heat_decreases (degBump gateBase gateScale : Nat)
    (hStrict : gateBase < degBump * 2) :
    let φ := guiraudUnaryGate degBump gateBase gateScale
    let Δ := guiraudDup 1
    GuiraudGt (GuiraudArrow.comp Δ φ)
              (GuiraudArrow.comp (GuiraudArrow.tensor φ φ) Δ) := by
  intro φ Δ x y hx hy
  have hy0 : 1 ≤ y ⟨0, by decide⟩ := hy ⟨0, by decide⟩
  have hy1 : 1 ≤ y ⟨1, by decide⟩ := hy ⟨1, by decide⟩
  refine ⟨?_, ?_, ?_⟩
  · intro ⟨iVal, hi⟩
    match iVal with
    | 0 =>
        dsimp only [φ, Δ, GuiraudArrow.comp, GuiraudArrow.tensor, guiraudUnaryGate, guiraudDup,
          concatWires, splitWireL, splitWireR]
        exact Nat.le_refl _
    | 1 =>
        dsimp only [φ, Δ, GuiraudArrow.comp, GuiraudArrow.tensor, guiraudUnaryGate, guiraudDup,
          concatWires, splitWireL, splitWireR]
        exact Nat.le_refl _
    | _ + 2 => omega
  · intro ⟨iVal, hi⟩
    match iVal with
    | 0 =>
        dsimp only [φ, Δ, GuiraudArrow.comp, GuiraudArrow.tensor, guiraudUnaryGate, guiraudDup,
          concatWires, splitWireL, splitWireR]
        exact Nat.le_refl _
    | _ + 1 => omega
  · dsimp only [φ, Δ, GuiraudArrow.comp, GuiraudArrow.tensor, guiraudUnaryGate, guiraudDup,
      concatWires, splitWireL, splitWireR]
    let x0 := x ⟨0, by decide⟩
    let y0 := y ⟨0, by decide⟩
    let y1 := y ⟨1, by decide⟩
    change 1 * x0 * (y0 + y1) + (gateBase + gateScale * y0 + (gateBase + gateScale * y1)) <
      gateBase + gateScale * (y0 + y1) + 1 * (x0 + degBump) * (y0 + y1)
    rw [Nat.one_mul, Nat.one_mul, Nat.mul_add gateScale y0 y1, Nat.add_mul x0 degBump (y0 + y1)]
    have hBump : degBump * 2 ≤ degBump * (y0 + y1) :=
      Nat.mul_le_mul_left degBump (by omega)
    omega

/-- **Guiraud Sharing / CSE Heat Decrease (`guiraud_sharing_cse_heat_decreases`):**
Factoring two identical copies of a gate across fan-out duplication `(φ ⊗ φ) ∘ Δ ⇝ Δ ∘ φ`
(CSE sharing) **strictly decreases polygraphic heat** (`GuiraudGt`) when routing heat is `0`
(`dupWeight = 0`) and `0 < gateBase`, because backward demand summation `Y_in = Y₁ + Y₂` merges
the two copies' fixed gate overheads (`2 * gateBase → 1 * gateBase`)! -/
theorem guiraud_sharing_cse_heat_decreases (degBump gateBase gateScale : Nat)
    (hGatePos : 0 < gateBase) :
    let φ := guiraudUnaryGate degBump gateBase gateScale
    let Δ := guiraudDup 0
    GuiraudGt (GuiraudArrow.comp (GuiraudArrow.tensor φ φ) Δ)
              (GuiraudArrow.comp Δ φ) := by
  intro φ Δ x y _ _
  refine ⟨?_, ?_, ?_⟩
  · intro ⟨iVal, hi⟩
    match iVal with
    | 0 =>
        dsimp only [φ, Δ, GuiraudArrow.comp, GuiraudArrow.tensor, guiraudUnaryGate, guiraudDup,
          concatWires, splitWireL, splitWireR]
        exact Nat.le_refl _
    | 1 =>
        dsimp only [φ, Δ, GuiraudArrow.comp, GuiraudArrow.tensor, guiraudUnaryGate, guiraudDup,
          concatWires, splitWireL, splitWireR]
        exact Nat.le_refl _
    | _ + 2 => omega
  · intro ⟨iVal, hi⟩
    match iVal with
    | 0 =>
        dsimp only [φ, Δ, GuiraudArrow.comp, GuiraudArrow.tensor, guiraudUnaryGate, guiraudDup,
          concatWires, splitWireL, splitWireR]
        exact Nat.le_refl _
    | _ + 1 => omega
  · dsimp only [φ, Δ, GuiraudArrow.comp, GuiraudArrow.tensor, guiraudUnaryGate, guiraudDup,
      concatWires, splitWireL, splitWireR]
    let y0 := y ⟨0, by decide⟩
    let y1 := y ⟨1, by decide⟩
    change gateBase + gateScale * (y0 + y1) + 0 * (x ⟨0, by decide⟩ + degBump) * (y0 + y1) <
      0 * x ⟨0, by decide⟩ * (y0 + y1) + (gateBase + gateScale * y0 + (gateBase + gateScale * y1))
    rw [Nat.zero_mul, Nat.zero_mul, Nat.zero_mul, Nat.zero_mul, Nat.mul_add gateScale y0 y1]
    omega

/-- Multi-wire DAG backward demand summation $Y(u) = Y_{\text{out}}(u) + \sum_{(u \to v)} Y_{\text{in}}(v, u)$
across an explicit edge list `edges : List (Nat × Nat)` (`(src, dst)`). -/
@[expose] def dagBackwardDemand (outDemand : Nat → Nat) (edges : List (Nat × Nat))
    (nodeDemand : Nat → Nat) (u : Nat) : Nat :=
  outDemand u +
    (edges.filter (fun e => e.1 == u)).foldl (fun acc e => acc + nodeDemand e.2) 0

/-- Adding a fan-out consumer edge `(u, v)` with positive demand `nodeDemand v ≥ 1` strictly
increases `dagBackwardDemand` at `u` (`Y(u)` sums all fan-out consumers). -/
theorem dagBackwardDemand_fanout_sum (outDemand : Nat → Nat) (edges : List (Nat × Nat))
    (nodeDemand : Nat → Nat) (u v : Nat) :
    dagBackwardDemand outDemand ((u, v) :: edges) nodeDemand u =
      dagBackwardDemand outDemand edges nodeDemand u + nodeDemand v := by
  unfold dagBackwardDemand
  simp only [List.filter, beq_self_eq_true]
  have hShift : ∀ (l : List (Nat × Nat)) (init : Nat),
      l.foldl (fun acc e => acc + nodeDemand e.2) init =
        init + l.foldl (fun acc e => acc + nodeDemand e.2) 0 := by
    intro l
    induction l with
    | nil => intro init; simp
    | cons x xs ih =>
        intro init
        dsimp only [List.foldl]
        rw [ih (init + nodeDemand x.2), ih (0 + nodeDemand x.2), Nat.zero_add, Nat.add_assoc]
  dsimp only [List.foldl]
  rw [hShift _ (0 + nodeDemand v), Nat.zero_add]
  omega

/-! ### From named hypergraph wires to finite interfaces

The box interpretation charges a unit of incoming current at each box, including
duplication. The abstract structural duplicator above copies its input unchanged.
Both sum demands. We preserve the actual box convention when interpreting a DAG. -/

open Aurora.Core.Polygraph

namespace GuiraudArrow

/-- Scatter a boundary vector onto named wires. Internal wires start at zero. -/
@[expose] def onWires (ports : List Nat) (v : Fin ports.length → Nat) (w : Nat) : Nat :=
  if h : ports.idxOf w < ports.length then v ⟨_, h⟩ else 0

theorem onWires_mono (ports : List Nat) {x y : Fin ports.length → Nat}
    (h : VecLe x y) (w : Nat) : onWires ports x w ≤ onWires ports y w := by
  unfold onWires
  split
  · exact h _
  · exact Nat.le_refl _

/-- Interpret exactly the core forward/backward scans and heat, gathering at the
ordered cospan boundary. No second box evaluator. -/
@[expose] def ofCospan (G : MDACospan) : GuiraudArrow G.inputs.length G.outputs.length where
  fwd x i := propagateCurrents (onWires G.inputs x) G.boxes (G.outputs.get i)
  bwd y i := propagateDemands (onWires G.outputs y) G.boxes (G.inputs.get i)
  heat x y := guiraudBiContextualHeat (onWires G.inputs x) (onWires G.outputs y) G
  fwd_mono _ _ h i := propagateCurrents_monotone (onWires_mono _ h) _ (G.outputs.get i)
  bwd_mono _ _ h i := propagateDemands_monotone (onWires_mono _ h) _ (G.inputs.get i)
  heat_mono _ _ _ _ hx hy :=
    guiraudBiBoxesHeat_monotone (onWires_mono _ hx) (onWires_mono _ hy) G.boxes

end GuiraudArrow

/-- Compare the same distribution rule with the core box cost. Only the
fan-out is charged. Unary gates advance the current by one in both layouts. -/
@[expose] def dupDistribution (distributed : Bool) : MDACospan :=
  let gate := fun id i o =>
    ({ id, inPorts := [i], outPorts := [o], localHeat := 0, degDelta := 1 } : HyperBox)
  let dup := fun i l r =>
    ({ id := 0, inPorts := [i], outPorts := [l,r], localHeat := 1, degDelta := 0 } : HyperBox)
  ⟨[0], [1,2], if distributed then [dup 0 3 4, gate 1 3 1, gate 2 4 2]
               else [gate 1 0 3, dup 3 1 2]⟩

/-- The real cospans have identical boundary currents, and distribution saves
exactly one unit of current times the two consumers' combined biased demand. -/
theorem guiraud_cospan_dup_delta (x : Fin 1 → Nat) (y : Fin 2 → Nat) :
    let before : GuiraudArrow 1 2 := GuiraudArrow.ofCospan (dupDistribution false)
    let after : GuiraudArrow 1 2 := GuiraudArrow.ofCospan (dupDistribution true)
    before.fwd x = after.fwd x ∧ before.bwd y = after.bwd y ∧
    before.bwd y 0 = (guiraudDup 1).bwd y 0 ∧
    before.heat x y = after.heat x y + (1 + (y 0 + y 1)) := by
  intro before after
  refine ⟨?_, ?_, ?_, ?_⟩
  · funext i
    match i with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
    | ⟨_ + 2, hi⟩ => omega
  · funext i
    match i with
    | ⟨0, _⟩ => rfl
    | ⟨_ + 1, hi⟩ => omega
  · rfl
  · simp only [before, after, GuiraudArrow.ofCospan, dupDistribution, guiraudBiContextualHeat,
      Bool.false_eq_true, ↓reduceIte, guiraudBiBoxesHeat, Nat.mul_zero, Nat.zero_add,
      Nat.add_zero, Nat.mul_one, boxIncomingCurrent, List.map, sumListNat, stepCurrents,
      memNat, boxOutgoingCurrent, beq_self_eq_true, Nat.max_self]
    change (1 + (1 + x 0)) * (1 + (y 0 + y 1)) =
      (1 + x 0) * (1 + (y 0 + y 1)) + (1 + (y 0 + y 1))
    rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]

theorem guiraud_cospan_dup_distribution_heat_decreases :
    GuiraudGt (GuiraudArrow.ofCospan (dupDistribution false))
      (GuiraudArrow.ofCospan (dupDistribution true)) := by
  intro x y _ _
  obtain ⟨hf, hb, _, he⟩ := guiraud_cospan_dup_delta x y
  rw [hf, hb, he]
  exact ⟨fun _ => Nat.le_refl _, fun _ => Nat.le_refl _, Nat.lt_add_of_pos_right (by omega)⟩

/-- Two scalar operations, independent of context size, once the boundary
currents and the old and new local heats are cached. -/
@[expose] def replaceHeat (total old new : Nat) : Nat := total - old + new

/-- Internal wires can differ. Agreement is needed only at ports observable
by the surrounding boxes, in the direction in which each current travels. -/
private theorem context_heat_eq (bs : List HyperBox) (x x' y y' : Nat → Nat)
    (hx : ∀ b ∈ bs, ∀ w ∈ b.inPorts, x w = x' w)
    (hy : ∀ b ∈ bs, ∀ w ∈ b.outPorts, y w = y' w) :
    guiraudBiBoxesHeat x y bs = guiraudBiBoxesHeat x' y' bs := by
  have back : ∀ (tail : List HyperBox), (∀ b ∈ tail, ∀ w ∈ b.outPorts, y w = y' w) →
      ∀ w, y w = y' w → propagateDemands y tail w = propagateDemands y' tail w := by
    intro tail
    induction tail with
    | nil => exact fun _ _ hw => hw
    | cons b tail ih =>
      intro h w hw
      have rest := ih (fun c hc => h c (.tail _ hc))
      simp only [propagateDemands, stepDemands]
      split
      · unfold boxIncomingDemand boxOutgoingDemand
        rw [List.map_congr_left (fun z hz => rest z (h b (.head _) z hz))]
      · exact rest w hw
  induction bs generalizing x x' with
  | nil => rfl
  | cons b bs ih =>
    have inc : boxIncomingCurrent x b = boxIncomingCurrent x' b := by
      unfold boxIncomingCurrent
      rw [List.map_congr_left (hx b (.head _))]
    have hy' := fun c hc => hy c (List.mem_cons_of_mem b hc)
    have out : boxOutgoingDemand (propagateDemands y bs) b =
        boxOutgoingDemand (propagateDemands y' bs) b := by
      unfold boxOutgoingDemand
      rw [List.map_congr_left (fun w hw => back bs hy' w (hy b (.head _) w hw))]
    simp only [guiraudBiBoxesHeat, inc, out]
    rw [ih _ _ _ hy']
    intro c hc w hw
    unfold stepCurrents boxOutgoingCurrent
    rw [inc, hx c (.tail _ hc) w hw]

theorem guiraud_boundary_delta_locality (pre lhs rhs post : List HyperBox) (x y : Nat → Nat)
    (hf : ∀ b ∈ post, ∀ w ∈ b.inPorts,
      propagateCurrents (propagateCurrents x pre) lhs w =
      propagateCurrents (propagateCurrents x pre) rhs w)
    (hb : ∀ b ∈ pre, ∀ w ∈ b.outPorts,
      propagateDemands (propagateDemands y post) lhs w =
      propagateDemands (propagateDemands y post) rhs w) :
    let localHeat := guiraudBiBoxesHeat (propagateCurrents x pre) (propagateDemands y post)
    replaceHeat (guiraudBiBoxesHeat x y (pre ++ lhs ++ post)) (localHeat lhs) (localHeat rhs) =
      guiraudBiBoxesHeat x y (pre ++ rhs ++ post) := by
  simp only [List.append_assoc, guiraudBiBoxesHeat_append, propagateDemands_append, replaceHeat]
  rw [context_heat_eq pre x x _ _ (fun _ _ _ _ => rfl) hb,
    context_heat_eq post _ _ y y hf (fun _ _ _ _ => rfl)]
  omega

/-! ## 4. Multi-Dimensional $\mathbb{Z}^d$ ($d \ge 2$) Spectral Routing & Pinning Bounds (Liu, 2612.03277) -/

/-- Circuit routing hyperedge: either a 2-pin `bitWidth`-bit wire `(u, v)` or a 3-pin
`bitWidth`-bit gate/fan-out hyperedge `(a, b, c)`. -/
inductive HyperPin where
  | wire2 (bitWidth : Nat) (u v : Nat)
  | gate3 (bitWidth : Nat) (a b c : Nat)
  deriving DecidableEq, Repr

/-- Exact 1D integer distance `|x - y| : Nat`. -/
@[expose] def absDiffInt (x y : Int) : Nat :=
  (x - y).natAbs

@[expose] def min3 (a b c : Int) : Int :=
  RangeInt.intMin (RangeInt.intMin a b) c

@[expose] def max3 (a b c : Int) : Int :=
  RangeInt.intMax (RangeInt.intMax a b) c

/-- 1D triangle perimeter `|a - b| + |b - c| + |c - a|` on a single axis. -/
@[expose] def trianglePerimeter1D (a b c : Int) : Nat :=
  absDiffInt a b + absDiffInt b c + absDiffInt c a

/-- Multi-dimensional integer grid placement in $\mathbb{Z}^d$ (`d ≥ 2` for 2D/higher-D silicon/Hilbert grids). -/
abbrev SitePos (d : Nat) : Type := Fin d → Int

/-- Finite sum over axes `k : Fin d`. -/
@[expose] def sumAxes : {d : Nat} → (Fin d → Nat) → Nat
  | 0, _ => 0
  | _ + 1, f => f ⟨0, Nat.zero_lt_succ _⟩ + sumAxes (fun j => f ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)

private theorem sumAxes_add : {d : Nat} → (f g : Fin d → Nat) →
    sumAxes (fun k => f k + g k) = sumAxes f + sumAxes g
  | 0, _, _ => rfl
  | _ + 1, f, g => by
      dsimp only [sumAxes]
      rw [sumAxes_add (fun j => f _) (fun j => g _)]
      omega

private theorem sumAxes_scale (c : Nat) : {d : Nat} → (f : Fin d → Nat) →
    sumAxes (fun k => c * f k) = c * sumAxes f
  | 0, _ => (Nat.mul_zero c).symm
  | _ + 1, f => by
      dsimp only [sumAxes]
      rw [sumAxes_scale c (fun j => f _), Nat.mul_add]

private theorem sumAxes_le : {d : Nat} → {f g : Fin d → Nat} →
    (∀ k, f k ≤ g k) → sumAxes f ≤ sumAxes g
  | 0, _, _, _ => Nat.le_refl 0
  | _ + 1, _, _, h =>
      Nat.add_le_add (h ⟨0, Nat.zero_lt_succ _⟩) (sumAxes_le (fun _ => h _))

/-- Exact $\ell_1$ / directional-projection sum distance `∑_{k < d} |p k - q k|` on $\mathbb{Z}^d$. -/
@[expose] def distL1 {d : Nat} (p q : SitePos d) : Nat :=
  sumAxes (fun k => absDiffInt (p k) (q k))

/-- Exact squared Euclidean distance `∑_{k < d} (p k - q k)^2` on $\mathbb{Z}^d$. -/
@[expose] def distSq {d : Nat} (p q : SitePos d) : Nat :=
  sumAxes (fun k => absDiffInt (p k) (q k) * absDiffInt (p k) (q k))

/-- **Multi-Dimensional 3-Pin Triangle Perimeter (`trianglePerimeterL1`):**
Cauchy–Crofton directional projection sum `distL1 a b + distL1 b c + distL1 c a` in $\mathbb{Z}^d$. -/
@[expose] def trianglePerimeterL1 {d : Nat} (a b c : SitePos d) : Nat :=
  distL1 a b + distL1 b c + distL1 c a

/-- Multi-dimensional bounding-box half-perimeter `∑_{k < d} (max3 - min3)` in $\mathbb{Z}^d$. -/
@[expose] def bboxHalfPerimeter {d : Nat} (a b c : SitePos d) : Nat :=
  sumAxes (fun k => (max3 (a k) (b k) (c k) - min3 (a k) (b k) (c k)).natAbs)

theorem trianglePerimeter1D_eq_two_span (a b c : Int) :
    trianglePerimeter1D a b c = 2 * (max3 a b c - min3 a b c).natAbs := by
  unfold trianglePerimeter1D absDiffInt max3 min3 RangeInt.intMax RangeInt.intMin
  repeat split <;> omega

/-- **Multi-Dimensional Cauchy–Crofton Triangle Perimeter Identity
(`trianglePerimeterL1_eq_two_bbox_perimeter`):**
In ANY dimension `d`, the $\ell_1$ triangle perimeter `distL1 a b + distL1 b c + distL1 c a`
equals exactly `2 ×` the sum of spans across all `d` orthogonal axes (`bboxHalfPerimeter`). -/
theorem trianglePerimeterL1_eq_two_bbox_perimeter {d : Nat} (a b c : SitePos d) :
    trianglePerimeterL1 a b c = 2 * bboxHalfPerimeter a b c := by
  unfold trianglePerimeterL1 distL1 bboxHalfPerimeter
  rw [← sumAxes_add, ← sumAxes_add, ← sumAxes_scale]
  have hPt : (fun k : Fin d => absDiffInt (a k) (b k) + absDiffInt (b k) (c k) + absDiffInt (c k) (a k)) =
      (fun k : Fin d => 2 * (max3 (a k) (b k) (c k) - min3 (a k) (b k) (c k)).natAbs) := by
    funext k
    exact trianglePerimeter1D_eq_two_span (a k) (b k) (c k)
  rw [hPt]

/-- **Genuine 2D Non-Degeneracy Witness (`trianglePerimeterL1_strictly_exceeds_single_axis_2d`):**
On the non-collinear 2D triangle `a = (0, 0), b = (3, 0), c = (0, 4)` in $\mathbb{Z}^2$,
`trianglePerimeterL1 = 14`, strictly exceeding BOTH single-axis 1D projections (`6` and `8`)! -/
theorem trianglePerimeterL1_strictly_exceeds_single_axis_2d :
    let a : SitePos 2 := fun k => if k.val == 0 then 0 else 0
    let b : SitePos 2 := fun k => if k.val == 0 then 3 else 0
    let c : SitePos 2 := fun k => if k.val == 0 then 0 else 4
    trianglePerimeterL1 a b c = 14 ∧
    trianglePerimeter1D (a ⟨0, by decide⟩) (b ⟨0, by decide⟩) (c ⟨0, by decide⟩) <
      trianglePerimeterL1 a b c ∧
    trianglePerimeter1D (a ⟨1, by decide⟩) (b ⟨1, by decide⟩) (c ⟨1, by decide⟩) <
      trianglePerimeterL1 a b c := by
  decide

/-! ### Integer directional prices and weighted Laplacian energy

These are discrete metrics. Liu §3 uses mean squared edge lengths. A four-direction
projection sum is a discrete analogue of the mean-width integral, with no claim
that it is rotationally invariant or that squared distance is a metric. -/

@[expose] def distOct (p q : SitePos 2) : Nat :=
  distL1 p q + max (absDiffInt (p 0) (q 0)) (absDiffInt (p 1) (q 1))

@[expose] def trianglePerimeterOct (a b c : SitePos 2) : Nat :=
  distOct a b + distOct b c + distOct c a

/-- Two axial and two diagonal projections, with integer weights 2,2,1,1. -/
theorem distOct_four_directions (p q : SitePos 2) :
    2 * distOct p q = 2 * distL1 p q +
      absDiffInt (p 0 + p 1) (q 0 + q 1) + absDiffInt (p 0 - p 1) (q 0 - q 1) := by
  unfold distOct absDiffInt
  omega

/-- Every triangle of nonzero signed area beats both projected perimeters. -/
theorem trianglePerimeterOct_strict (a b c : SitePos 2)
    (area : (b 0 - a 0) * (c 1 - a 1) ≠ (b 1 - a 1) * (c 0 - a 0)) :
    2 * (max3 (a 0) (b 0) (c 0) - min3 (a 0) (b 0) (c 0)).natAbs < trianglePerimeterOct a b c ∧
    2 * (max3 (a 1) (b 1) (c 1) - min3 (a 1) (b 1) (c 1)).natAbs < trianglePerimeterOct a b c := by
  have hx : 0 < trianglePerimeter1D (a 0) (b 0) (c 0) := by
    apply Nat.pos_of_ne_zero
    intro h
    unfold trianglePerimeter1D absDiffInt at h
    exact area (by rw [show b 0 = a 0 by omega, show c 0 = a 0 by omega]; simp)
  have hy : 0 < trianglePerimeter1D (a 1) (b 1) (c 1) := by
    apply Nat.pos_of_ne_zero
    intro h
    unfold trianglePerimeter1D absDiffInt at h
    exact area (by rw [show b 1 = a 1 by omega, show c 1 = a 1 by omega]; simp)
  rw [← trianglePerimeter1D_eq_two_span, ← trianglePerimeter1D_eq_two_span]
  have axis (p q : SitePos 2) :
      distL1 p q = absDiffInt (p 0) (q 0) + absDiffInt (p 1) (q 1) := rfl
  simp only [trianglePerimeterOct, distOct, axis, trianglePerimeter1D] at *
  omega

/-- The diagonal component distinguishes non-collinear triples even at fixed bounding box. -/
theorem trianglePerimeterOct_same_bbox :
    let a : SitePos 2 := fun _ => 0
    let b : SitePos 2 := fun i => if i = 0 then 4 else 0
    let c : SitePos 2 := fun i => if i = 0 then 0 else 4
    let u : SitePos 2 := fun _ => 4
    let v : SitePos 2 := fun i => if i = 0 then 2 else 3
    bboxHalfPerimeter a b c = bboxHalfPerimeter a u v ∧
    trianglePerimeterOct a b c = 28 ∧ trianglePerimeterOct a u v = 25 := by
  decide

/-- One copy per undirected edge. Parallel edges add and loops contribute zero. -/
structure WeightedEdge where
  u : Nat
  v : Nat
  weight : Nat

@[expose] def laplacianEnergy {d : Nat} (pos : Nat → SitePos d) : List WeightedEdge → Nat
  | [] => 0
  | e :: es => e.weight * distSq (pos e.u) (pos e.v) + laplacianEnergy pos es

@[expose] def cutWeight (side : Nat → Bool) : List WeightedEdge → Nat
  | [] => 0
  | e :: es => (if side e.u = side e.v then 0 else e.weight) + cutWeight side es

/-- The indicator vector evaluates the quadratic form to exactly the cut capacity. -/
theorem laplacianEnergy_indicator (side : Nat → Bool) (edges : List WeightedEdge) :
    laplacianEnergy (d := 1) (fun v _ => if side v then 1 else 0) edges = cutWeight side edges := by
  induction edges with
  | nil => rfl
  | cons e es ih =>
    rw [laplacianEnergy, cutWeight, ih]
    cases side e.u <;> cases side e.v <;> simp [distSq, sumAxes, absDiffInt]

/-- Weighted Rayleigh bound in any dimension. Only crossing edges need separation. -/
theorem laplacianEnergy_cut_lower_bound {d : Nat} (pos : Nat → SitePos d)
    (edges : List WeightedEdge) (side : Nat → Bool) (dMin : Nat)
    (step : ∀ e ∈ edges, side e.u ≠ side e.v → dMin ^ 2 ≤ distSq (pos e.u) (pos e.v)) :
    dMin ^ 2 * cutWeight side edges ≤ laplacianEnergy pos edges := by
  induction edges with
  | nil => simp [laplacianEnergy, cutWeight]
  | cons e es ih =>
    rw [cutWeight, Nat.mul_add, laplacianEnergy]
    refine Nat.add_le_add ?_ (ih (fun f hf => step f (.tail _ hf)))
    split
    · simp
    · next h =>
      rw [Nat.mul_comm]
      exact Nat.mul_le_mul_left _ (step e (.head _) h)

/-- Retain the same scaling as the wire and three-pin perimeter prices. -/
@[expose] def HyperPin.edges : HyperPin → List WeightedEdge
  | .wire2 q u v => [⟨u, v, 2*q⟩]
  | .gate3 q a b c => [⟨a, b, q⟩, ⟨b, c, q⟩, ⟨c, a, q⟩]

theorem laplacianEnergy_triangle {d : Nat} (pos : Nat → SitePos d) (q a b c : Nat) :
    laplacianEnergy pos (HyperPin.gate3 q a b c).edges =
      q * (distSq (pos a) (pos b) + distSq (pos b) (pos c) + distSq (pos c) (pos a)) := by
  simp only [HyperPin.edges, laplacianEnergy, Nat.add_zero, Nat.mul_add, Nat.add_assoc]

/-- Multi-dimensional `2×`-scaled routing cost of one `HyperPin` under `pos : Nat → SitePos d`. -/
@[expose] def wireRoutingCostNd {d : Nat} (pos : Nat → SitePos d) : HyperPin → Nat
  | .wire2 q u v   => 2 * q * distL1 (pos u) (pos v)
  | .gate3 q a b c => q * trianglePerimeterL1 (pos a) (pos b) (pos c)

/-- Total multi-dimensional $\mathbb{Z}^d$ spectral routing floor across a netlist `List HyperPin`. -/
@[expose] def spectralRoutingFloorNd {d : Nat} (pos : Nat → SitePos d) : List HyperPin → Nat
  | [] => 0
  | hp :: rest => wireRoutingCostNd pos hp + spectralRoutingFloorNd pos rest

/-- Bit-capacity crossing the hyperplane `x[axis] = T` contributed by one `HyperPin`. -/
@[expose] def pinCutCrossingAxis {d : Nat} (pos : Nat → SitePos d)
    (axis : Fin d) (T : Int) : HyperPin → Nat
  | .wire2 q u v =>
      let xu := pos u axis
      let xv := pos v axis
      if (xu ≤ T ∧ T < xv) ∨ (xv ≤ T ∧ T < xu) then q else 0
  | .gate3 q a b c =>
      let xa := pos a axis
      let xb := pos b axis
      let xc := pos c axis
      if min3 xa xb xc ≤ T ∧ T < max3 xa xb xc then q else 0

/-- Total bit-capacity crossing the axis-`axis` cut at threshold `T`. -/
@[expose] def cutCrossingCapacityAxis {d : Nat} (pos : Nat → SitePos d)
    (axis : Fin d) (T : Int) : List HyperPin → Nat
  | [] => 0
  | hp :: rest => pinCutCrossingAxis pos axis T hp + cutCrossingCapacityAxis pos axis T rest

private theorem pinCutCrossingNd_le_wireRoutingCostNd {d : Nat}
    (pos : Nat → SitePos d) (cuts : Fin d → Int) (hp : HyperPin) :
    2 * sumAxes (fun k => pinCutCrossingAxis pos k (cuts k) hp) ≤ wireRoutingCostNd pos hp := by
  cases hp with
  | wire2 q u v =>
      dsimp only [wireRoutingCostNd, distL1]
      rw [← sumAxes_scale 2, ← sumAxes_scale (2 * q)]
      apply sumAxes_le
      intro k
      dsimp only [pinCutCrossingAxis, absDiffInt]
      split
      · have hPos : 1 ≤ (pos u k - pos v k).natAbs := by omega
        have hMul := Nat.mul_le_mul_left (2 * q) hPos
        simpa [Nat.mul_one] using hMul
      · exact Nat.zero_le _
  | gate3 q a b c =>
      dsimp only [wireRoutingCostNd]
      rw [trianglePerimeterL1_eq_two_bbox_perimeter]
      unfold bboxHalfPerimeter
      rw [← sumAxes_scale 2, Nat.mul_left_comm, ← Nat.mul_assoc, ← sumAxes_scale (2 * q)]
      apply sumAxes_le
      intro k
      dsimp only [pinCutCrossingAxis]
      split
      · have hSpan : 1 ≤ (max3 (pos a k) (pos b k) (pos c k) - min3 (pos a k) (pos b k) (pos c k)).natAbs := by
          omega
        have hMul := Nat.mul_le_mul_left (2 * q) hSpan
        simpa [Nat.mul_one] using hMul
      · exact Nat.zero_le _

/-- **Multi-Axis Spectral Cut-Crossing Lower Bound (`spectralFloorNd_bounds_multi_axis_cuts`):**
For EVERY simultaneous family of `d` orthogonal hyperplane cuts `cuts : Fin d → Int` and EVERY
placement `pos : Nat → SitePos d`, the $\mathbb{Z}^d$ routing floor lower-bounds `2 ×` the
SUM of bit-capacities crossing ALL `d` orthogonal cuts simultaneously! -/
theorem spectralFloorNd_bounds_multi_axis_cuts {d : Nat}
    (pos : Nat → SitePos d) (cuts : Fin d → Int) :
    (nets : List HyperPin) →
    2 * sumAxes (fun k => cutCrossingCapacityAxis pos k (cuts k) nets) ≤
      spectralRoutingFloorNd pos nets
  | [] => by
      have hZero : sumAxes (fun _ : Fin d => 0) = 0 := by
        clear pos cuts
        induction d with
        | zero => rfl
        | succ d' ih => simp [sumAxes, ih]
      simp [cutCrossingCapacityAxis, spectralRoutingFloorNd, hZero]
  | hp :: rest => by
      dsimp only [cutCrossingCapacityAxis, spectralRoutingFloorNd]
      rw [sumAxes_add, Nat.mul_add]
      exact Nat.add_le_add
        (pinCutCrossingNd_le_wireRoutingCostNd pos cuts hp)
        (spectralFloorNd_bounds_multi_axis_cuts pos cuts rest)

/-- **Spectral Pinning Routing-vs-Entropy Lower Bound (`spectral_pinning_routing_control_bound`,
Liu 2612.03277 Eq. 2):**
Given any pinning inequality `D * dMin ≤ J + D * r0` relating total bit entropy `D`, minimum
terminal separation `dMin`, barycenter row radius `r0 < dMin`, and total network wire price `J`,
deduces the exact routing-price lower bound `D * (dMin - r0) ≤ J`. -/
theorem spectral_pinning_routing_control_bound {d : Nat}
    (pos : Nat → SitePos d) (nets : List HyperPin)
    (D dMin r0 : Nat)
    (hPinning : D * dMin ≤ spectralRoutingFloorNd pos nets + D * r0) :
    D * (dMin - r0) ≤ spectralRoutingFloorNd pos nets := by
  by_cases hLe : r0 ≤ dMin
  · have hAdd : D * (dMin - r0) + D * r0 = D * dMin := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hLe]
    omega
  · have hZero : dMin - r0 = 0 := Nat.sub_eq_zero_of_le (Nat.le_of_lt (Nat.lt_of_not_le hLe))
    rw [hZero, Nat.mul_zero]
    exact Nat.zero_le _

/-! ## 5. Closed 0-Binder Gate-4 Inhabitedness Witnesses (`aurora-lint` Gate 4) -/

/-- Closed 0-binder inhabitedness witness establishing every `Prop` predicate assumed as a
premise in `Aurora.Rewrite.Presheaf` (`JoinLattice.Le`, `TEmb.InImage`, `MatchesKnownBits`,
`JointSlotRel.Holds`, `InRangeInt`, `VecBoundedBy`, `VecLe`, `PosCurrent`, `GuiraudGt`). -/
theorem presheaf_predicates_witnessed :
    (PosCurrent (n := 2) (fun i => i.val + 1) ∧
    JointSlotRel.Refines (S := [0, 0]) (w := 8)
      ⟨fun _ => KnownBits.top 8, [⟨0, 1, 7⟩]⟩ ⟨fun _ => KnownBits.top 8, []⟩ ∧
    secrecyJoinLattice.Le .pub .hid ∧
    (TEmb.id [0]).InImage ⟨0, by decide⟩ ∧
    MatchesKnownBits (KnownBits.top 8) (0#8)) ∧
    (JointSlotRel.Holds (S := [0]) { slotBits := fun _ => KnownBits.top 8, rels := [] } (fun _ => 0#8)) ∧
    InRangeInt (RangeInt.singleton 0) 0 ∧
    VecBoundedBy { infNorm := 1, l2NormSq := 1, fheNoiseLevel := 0 } [1] ∧
    VecLe (n := 1) (fun _ => 1) (fun _ => 1) ∧
    GuiraudGt (GuiraudArrow.comp (guiraudDup 1) (guiraudUnaryGate 1 0 1))
              (GuiraudArrow.comp (GuiraudArrow.tensor (guiraudUnaryGate 1 0 1) (guiraudUnaryGate 1 0 1))
                (guiraudDup 1)) :=
  ⟨⟨fun _ => Nat.succ_pos _,
   ⟨fun _ => (KnownBits.joinLattice 8).le_refl _, fun _ h => by cases h⟩,
   rfl,
   ⟨⟨0, by decide⟩, rfl⟩,
   matchesKnownBits_top (0#8)⟩,
   ⟨fun _ => matchesKnownBits_top (0#8), fun _ h => by cases h⟩,
   ⟨Int.le_refl 0, Int.le_refl 0⟩,
   ⟨(fun x hx => by
      cases List.mem_cons.mp hx with
      | inl hEq => subst hEq; decide
      | inr hNil => cases hNil),
    (by decide)⟩,
   fun _ => Nat.le_refl 1,
   guiraud_dup_distribution_heat_decreases 1 0 1 (by decide)⟩

end Aurora.Rewrite.Presheaf

end
