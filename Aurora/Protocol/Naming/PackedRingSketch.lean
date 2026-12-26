module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Protocol.Naming.CyclotomicPhases
public import Aurora.Proof.SableMoeBlock.Field
public import Aurora.Prob.FinProb.Distributions

/-!
# Public verification of packed ciphertexts

Each row of the probe is a vector of negacyclic polynomials. The epoch
publisher commits to the row projections of the database, coefficient by
coefficient. After the packed linear evaluation, signed cyclic shifts assemble
each projected row. This order matters since a rotation includes a key switch.

The public state must be authenticated. A discrepancy is a relation for the
probe. If the database contains systematic columns, those same relations are
relations on the corresponding columns of the authenticated sketch. Shortness
here concerns ciphertext coefficients, independently of the phase budget.

The range is at most a quarter of the modulus, so a discrepancy is a kernel
vector of norm below `q/2`. Above that radius the relation says nothing: the
centered lift of every kernel vector has norm at most `q/2`. The honest reply
must itself lie in the range. Its coefficients carry the scaled plaintext
`(q/p)·m`, so the plaintext modulus must be large enough that this stays below
`q/4`; a reply whose mask is uniform modulo `q` lies in no such range.
Hardness of the relation at given dimensions is a separate assumption.
-/

public section

namespace Aurora.Protocol.Naming

open Aurora.Core.Syntax Aurora.Prelude Aurora.Proof.MBP Aurora.Proof.LatticeBackends
open Aurora.Proof.SableMoeBlock Aurora.Prob.FinProb

variable {κ d w r : Nat}
local notation "F" => Fp61.ringModel

@[expose] def limbProjection (a x : Fin w → Fp61) : Fp61 :=
  finSum F fun l => Fp61.ringModel.mul (x l) (a l)

private theorem project_mul (c : Fp61) (a x : Fin w → Fp61) :
    Fp61.ringModel.mul c (limbProjection a x) = limbProjection a (fun l => Fp61.ringModel.mul c (x l)) := by
  simp only [limbProjection, mul_finSum, Fp61.ringModel.mul_assoc]

private theorem project_sum {m : Nat} (a : Fin w → Fp61) (x : Fin m → Fin w → Fp61) :
    finSum F (fun i => limbProjection a (x i)) = limbProjection a (fun l => finSum F fun i => x i l) := by
  simp only [limbProjection, finSum_mul_right]
  exact finSum_swap F _

/-- Projection commutes with the complete ciphertext map, including both
key switches. No phase or decryption equation is used. -/
theorem BsgsSubringEngine.epochPir_project (e : BsgsSubringEngine κ d)
    (q : Packed κ d) (db : Slot d → Fin w → Fp61) (a : Fin w → Fp61)
    (i : Slot d) (j : Fin (κ + 1)) :
    e.epochPir q (fun x _ => limbProjection a (db x)) (0 : Fin 1) i j =
      limbProjection a (fun l => e.epochPir q db l i j) := by
  simp only [epochPir, Vector.getElem_ofFn, Fin.eta, rotate, combine,
    Fp61.ringModel.mul_one, project_mul, project_sum]

/-- A probe of rank at least two. The bound selects the admitted response
alphabet. Honest completeness requires the same range for the server output.
Twice the bound, the norm of a difference of two admitted replies, is below
half the modulus. -/
structure VpirRingSketch (κ d w r : Nat) where
  engine : BsgsSubringEngine κ d
  probe : ModuleSisMatrix r w d
  rank : ModuleRankSafe r
  bound : Nat
  small : 4 * bound < fp61Mod
  columns : Fin r → Fin d → Slot d → Fp61

namespace VpirRingSketch

@[expose] def build (e : BsgsSubringEngine κ d) (A : ModuleSisMatrix r w d)
    (rank : ModuleRankSafe r) (B : Nat) (small : 4 * B < fp61Mod)
    (db : Slot d → Fin w → Fp61) : VpirRingSketch κ d w r :=
  ⟨e,A,rank,B,small,fun row k x => limbProjection (fun l => toFp61Signed (A.entry row l k)) (db x)⟩

/-- The baby index is the polynomial coefficient. Giant and module
coordinates index independent checks, including the affine component. -/
@[expose] def slice (resp : Fin w → Packed κ d) (g : Fin d) (j : Fin (κ + 1)) :
    Fin w → NegacyclicElem d :=
  fun l b => fromFp61Signed (resp l (g,b) j)

@[expose] def InRange (B : Nat) (resp : Fin w → Packed κ d) : Prop :=
  ∀ g j, vecInfNorm (slice resp g j) ≤ B

@[expose] def expected (S : VpirRingSketch κ d w r) (q : Packed κ d)
    (g : Fin d) (j : Fin (κ + 1)) (row : Fin r) (k : Fin d) : Fp61 :=
  finSum F fun b =>
    let y := S.engine.epochPir q (fun x _ => S.columns row b x) (0 : Fin 1)
      (g,shiftIndex k b) j
    if b.val ≤ k.val then y else Fp61.ringModel.neg y

@[expose] def Checks (S : VpirRingSketch κ d w r) (q : Packed κ d)
    (resp : Fin w → Packed κ d) : Prop :=
  ∀ g j row k, toFp61Signed (rawSis S.probe (slice resp g j) row k) = S.expected q g j row k

private theorem lift_centered (x : Fp61) : toFp61Signed (fromFp61Signed x) = x := by
  apply ModRing.mk_eq
  apply Int.ofNat_inj.mp
  rw [toFp61Signed_val]
  unfold fromFp61Signed
  dsimp only
  rw [Int.emod_sub_emod, Int.add_sub_cancel]
  exact Int.emod_eq_of_lt (by omega) (Int.ofNat_lt.mpr x.lt)

private theorem signed_sum {n : Nat} (x : Fin n → Int) :
    toFp61Signed (finSum intRingModel x) = finSum F (fun i => toFp61Signed (x i)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change toFp61Signed (headFin x + finSum intRingModel (tailFin x)) =
      Fp61.add (toFp61Signed (headFin x)) (finSum F (fun i => toFp61Signed (tailFin x i)))
    rw [toFp61Signed_add, ih]

private theorem signed_project (A : ModuleSisMatrix r w d) (resp : Fin w → Packed κ d)
    (g : Fin d) (j : Fin (κ + 1)) (row : Fin r) (k b : Fin d) :
    toFp61Signed (finSum intRingModel fun l =>
      shiftFactor (A.entry row l) k b * slice resp g j l (shiftIndex k b)) =
    let y := limbProjection (fun l => toFp61Signed (A.entry row l b))
      (fun l => resp l (g,shiftIndex k b) j)
    if b.val ≤ k.val then y else Fp61.ringModel.neg y := by
  dsimp only
  split
  · rename_i h
    rw [signed_sum]
    unfold limbProjection
    apply congrArg (finSum F)
    funext l
    simp only [shiftFactor, h, ↓reduceIte, slice, toFp61Signed_mul, lift_centered]
    exact Fp61.ringModel.mul_comm _ _
  · rename_i h
    have eq : finSum intRingModel (fun l =>
          shiftFactor (A.entry row l) k b * slice resp g j l (shiftIndex k b)) =
        -finSum intRingModel (fun l =>
          A.entry row l b * slice resp g j l (shiftIndex k b)) := by
      have aux := mul_finSum intRingModel (-1) (fun l =>
        A.entry row l b * slice resp g j l (shiftIndex k b))
      change -1 * _ = finSum intRingModel (fun l => -1 * _) at aux
      simp only [Int.neg_one_mul] at aux
      simp only [shiftFactor, h, ↓reduceIte, Int.neg_mul]
      exact aux.symm
    rw [eq, toFp61Signed_neg, signed_sum]
    apply congrArg Fp61.neg
    unfold limbProjection
    apply congrArg (finSum F)
    funext l
    simp only [slice, toFp61Signed_mul, lift_centered]
    exact Fp61.ringModel.mul_comm _ _

theorem checks_epochPir (e : BsgsSubringEngine κ d) (A : ModuleSisMatrix r w d)
    (hr : ModuleRankSafe r) (B : Nat) (hb : 4 * B < fp61Mod)
    (db : Slot d → Fin w → Fp61) (q : Packed κ d) :
    (build e A hr B hb db).Checks q (e.epochPir q db) := by
  intro g j row k
  simp only [build, rawSis, asShiftSum, expected]
  rw [finSum_swap intRingModel, signed_sum]
  apply congrArg (finSum F)
  funext b
  rw [signed_project, BsgsSubringEngine.epochPir_project]

end VpirRingSketch

open VpirRingSketch

/-- Only the authenticated sketch, query and response cross this boundary. -/
@[expose] def vpirPreDecryptRingVerify (S : VpirRingSketch κ d w r) (q : Packed κ d)
    (resp : Fin w → Packed κ d) : Bool :=
  decide (∀ g j, vecInfNorm (slice resp g j) ≤ S.bound) &&
  decide (∀ g j row k, toFp61Signed (rawSis S.probe (slice resp g j) row k) =
    S.expected q g j row k)

theorem vpirPreDecrypt_iff (S : VpirRingSketch κ d w r) (q : Packed κ d)
    (resp : Fin w → Packed κ d) :
    vpirPreDecryptRingVerify S q resp = true ↔ InRange S.bound resp ∧ S.Checks q resp := by
  simp only [vpirPreDecryptRingVerify, Bool.and_eq_true, decide_eq_true_eq, InRange, Checks]

theorem vpirPreDecrypt_complete (e : BsgsSubringEngine κ d) (A : ModuleSisMatrix r w d)
    (hr : ModuleRankSafe r) (B : Nat) (hb : 4 * B < fp61Mod)
    (db : Slot d → Fin w → Fp61) (q : Packed κ d)
    (valid : InRange B (e.epochPir q db)) :
    vpirPreDecryptRingVerify (build e A hr B hb db) q (e.epochPir q db) = true :=
  (vpirPreDecrypt_iff _ _ _).mpr ⟨valid, checks_epochPir e A hr B hb db q⟩

/-- Extensional equality of the public query has a finite decision procedure. -/
@[expose] def packedDecidableEq (κ d : Nat) : DecidableEq (Packed κ d) := fun x y =>
  if h : ∀ g b j, x (g,b) j = y (g,b) j then
    isTrue (funext fun i => funext fun j => h i.1 i.2 j)
  else isFalse fun eq => h fun g b j => congrFun (congrFun eq (g,b)) j

/-- The public decision is post-processing even for a query-dependent mirror.
This bounds the extra information in the abort event for any two client
states. Perfectly hidden queries give identical acceptance distributions. -/
theorem vpirPreDecrypt_zero_selective_leak [DecidableEq (Packed κ d)]
    (S : VpirRingSketch κ d w r) (mirror : Packed κ d → Fin w → Packed κ d)
    (enc : Packed κ d → Slot d → SampleDist (Packed κ d))
    (s₀ s₁ : Packed κ d) (t₀ t₁ : Slot d) :
    let accept := fun q => vpirPreDecryptRingVerify S q (mirror q)
    let x := enc s₀ t₀
    let y := enc s₁ t₁
    QProb.le (SampleDist.tv (x.map accept) (y.map accept)) (SampleDist.tv x y) ∧
    ((SampleDist.tv x y).num = 0 → (SampleDist.tv (x.map accept) (y.map accept)).num = 0) := by
  intro accept x y
  have h := sampleDist_tv_map_le accept x y
  refine ⟨h, fun hz => ?_⟩
  unfold QProb.le Aurora.Proof.Soundcalc.ExactRat.le at h
  rw [hz, Nat.zero_mul, Nat.le_zero] at h
  exact (Nat.mul_eq_zero.mp h).resolve_right (Nat.ne_of_gt (SampleDist.tv x y).denPos)

private theorem same_opening (S : VpirRingSketch κ d w r) (q : Packed κ d)
    (x y : Fin w → Packed κ d) (hx : S.Checks q x) (hy : S.Checks q y)
    (g : Fin d) (j : Fin (κ + 1)) :
    commitSis fp61Mod S.probe (slice x g j) = commitSis fp61Mod S.probe (slice y g j) := by
  funext row k
  have eq := congrArg (fun z : Fp61 => (z.val : Int))
    ((hx g j row k).trans (hy g j row k).symm)
  rw [toFp61Signed_val, toFp61Signed_val] at eq
  unfold commitSis centerMod
  simp only [show (fp61Mod == 0) = false by decide, Bool.false_eq_true, ↓reduceIte, eq]

/-- A public range test and an honest range guarantee provide the two
short openings. The witness is nonzero modulo the field characteristic and
its norm, at most twice the bound, is below half the modulus. -/
theorem vpirPreDecrypt_sound_or_sis_relation (S : VpirRingSketch κ d w r)
    (q : Packed κ d) (resp honest : Fin w → Packed κ d)
    (pass : vpirPreDecryptRingVerify S q resp = true)
    (correct : vpirPreDecryptRingVerify S q honest = true) :
    resp = honest ∨ ∃ g j, IsModuleSisKernelSol fp61Mod S.probe (2 * S.bound)
      (vecSub (slice resp g j) (slice honest g j)) := by
  obtain ⟨hr,cr⟩ := (vpirPreDecrypt_iff _ _ _).mp pass
  obtain ⟨hh,ch⟩ := (vpirPreDecrypt_iff _ _ _).mp correct
  by_cases he : ∃ g j l b, slice resp g j l b ≠ slice honest g j l b
  · obtain ⟨g,j,l,b,diff⟩ := he
    exact .inr ⟨g,j,two_transcript_moduleSis_extract_or_collision S.probe S.rank
      (by have := S.small; omega)
      _ _ (hr g j) (hh g j) (fun h => diff (congrFun (congrFun h l) b))
      (same_opening S q resp honest cr ch g j)⟩
  · left
    funext l ⟨g,b⟩ j
    have same : slice resp g j l b = slice honest g j l b :=
      Decidable.byContradiction fun diff => he ⟨g,j,l,b,diff⟩
    simpa only [slice, lift_centered] using congrArg toFp61Signed same

/-- Select polynomial columns from the public database sketch. -/
@[expose] def VpirRingSketch.block (S : VpirRingSketch κ d w r)
    (slots : Fin w → Slot d) : ModuleSisMatrix r w d :=
  ⟨fun row l k => fromFp61Signed (S.columns row k (slots l))⟩

/-- Encoding a systematic block makes the challenge itself a submatrix
of the sketch. The matrix of an arbitrary database need not have this property. -/
theorem VpirRingSketch.systematic (e : BsgsSubringEngine κ d) (A : ModuleSisMatrix r w d)
    (hr : ModuleRankSafe r) (B : Nat) (hb : 4 * B < fp61Mod)
    (db : Slot d → Fin w → Fp61) (slots : Fin w → Slot d)
    (unit : ∀ i l, db (slots i) l = if l = i then Fp61.ringModel.one else Fp61.ringModel.zero)
    (canonical : ∀ row l k, 2 * (A.entry row l k).natAbs < fp61Mod) :
    (build e A hr B hb db).block slots = A := by
  have col (row : Fin r) (i : Fin w) (k : Fin d) :
      (build e A hr B hb db).columns row k (slots i) = toFp61Signed (A.entry row i k) := by
    refine Eq.trans ?_ (finSum_delta F i (fun l => toFp61Signed (A.entry row l k)))
    simp only [build, limbProjection]
    apply congrArg (finSum F)
    funext l
    rw [unit]
    split <;> simp only [Fp61.ringModel.one_mul, Fp61.ringModel.zero_mul]
  have entries : ((build e A hr B hb db).block slots).entry = A.entry := by
    funext row i k
    change fromFp61Signed ((build e A hr B hb db).columns row k (slots i)) = _
    rw [col, fromFp61Signed_exact (canonical row i k)]
  exact congrArg ModuleSisMatrix.mk entries

theorem vpirPreDecrypt_sketch_relation (e : BsgsSubringEngine κ d) (A : ModuleSisMatrix r w d)
    (hr : ModuleRankSafe r) (B : Nat) (hb : 4 * B < fp61Mod)
    (db : Slot d → Fin w → Fp61) (slots : Fin w → Slot d)
    (unit : ∀ i l, db (slots i) l = if l = i then Fp61.ringModel.one else Fp61.ringModel.zero)
    (canonical : ∀ row l k, 2 * (A.entry row l k).natAbs < fp61Mod)
    (q : Packed κ d) (resp : Fin w → Packed κ d)
    (valid : InRange B (e.epochPir q db))
    (pass : vpirPreDecryptRingVerify (build e A hr B hb db) q resp = true) :
    resp = e.epochPir q db ∨ ∃ g j, IsModuleSisKernelSol fp61Mod
      ((build e A hr B hb db).block slots) (2 * B)
      (vecSub (slice resp g j) (slice (e.epochPir q db) g j)) := by
  rw [systematic e A hr B hb db slots unit canonical]
  exact vpirPreDecrypt_sound_or_sis_relation _ q resp _ pass
    (vpirPreDecrypt_complete e A hr B hb db q valid)

/- The first two records are systematic columns. The last two are
ordinary data. Both key switches contribute a nonzero error. The plaintext
modulus is sixteen: the reply's largest coefficient is `3q/16`, inside the
range `q/5`, whose kernel radius `2q/5` is below `q/2`. At modulus eight the
largest coefficient is `3q/8` and no admissible range contains it. -/
namespace VpirRingSketch.Example

@[expose] def e : BsgsSubringEngine 2 2 :=
  ⟨Nat.le_refl 2, 1, rfl, by decide, fun _ j _ k =>
    if k = 2 ∨ (j = 0 ∧ k = 0) then Fp61.one else Fp61.zero⟩

@[expose] def s : Packed 2 2 := fun _ _ => Fp61.one

@[expose] def q : Packed 2 2 := fun i j => if j = 0 then Fp61.one else
  if j = 2 then BsgsSubringEngine.selector 16 (1,1) i else Fp61.zero

@[expose] def db : Slot 2 → Fin 2 → Fp61 := fun i l =>
  if i.1 = 0 then (if i.2 = l then Fp61.one else Fp61.zero)
  else Fp61.ofNat (if l = 0 then 3 else 2)

@[expose] def A : ModuleSisMatrix 2 2 2 :=
  ⟨fun i l b => if (i == l) == (b == 0) then 1 else 0⟩

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
theorem honest_range_witness :
    InRange (fp61Mod / 5) (e.epochPir q db) ∧
    vpirPreDecryptRingVerify (build e A (Nat.le_refl 2) (fp61Mod / 5) (by decide) db)
      q (e.epochPir q db) = true ∧ 2 * (2 * (fp61Mod / 5)) < fp61Mod := by
  have range : InRange (fp61Mod / 5) (e.epochPir q db) := by
    unfold InRange
    decide +kernel
  exact ⟨range, vpirPreDecrypt_complete _ _ _ _ _ _ _ range, by decide⟩

end VpirRingSketch.Example

end Aurora.Protocol.Naming
end
