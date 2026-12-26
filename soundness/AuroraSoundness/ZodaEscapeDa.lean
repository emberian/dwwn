module

public import AuroraSoundness.ExecWhirSoundness
public import Aurora.Proof.ZodaStateDiffDa
import all AuroraSoundness.MutualCorrelatedAgreement

/-!
# Erasure recovery and the soundness of availability sampling

The experiment fixes a committed oracle and the set of rows retained before
sampling. Its sample space consists of all independent uniform row tapes.
The bad event is acceptance without sufficient retrievable correct symbols.
This is distinct from the event of drawing enough distinct rows in the tape.
-/

set_option autoImplicit false
public section
noncomputable section
namespace AuroraSoundness.ZodaEscapeDa

open Polynomial AuroraSoundness.ExecWhir
open Aurora.Prelude Aurora.Exec Aurora.Exec.FieldsSoA
open Aurora.Exec.Scaled (W Tab mle)
open Aurora.Exec.Scaled384
open Aurora.Exec.Circuit384.CosetPad
open Aurora.Proof.ZodaStateDiffDa

abbrev Row (g : Geometry) := Fin (2^(g.n+g.rate))

def received (g : Geometry) (o : Oracle) (i : Row g) : W := symbol g (o.row i.val)

def agreement (g : Geometry) (o : Oracle) (P : W[X]) : Finset (Row g) :=
  rsWordAgreeSet (cosetDomain g.n g.rate) (received g o) P

def Candidate (g : Geometry) (o : Oracle) (e : ℕ) (P : W[X]) : Prop :=
  P.natDegree < 2^g.n ∧ 2^(g.n+g.rate) - e ≤ (agreement g o P).card

variable {g : Geometry} {p : Packing} {d : Diff} {b : Bank}

theorem projected_polynomial (h : Coupled g p d b) (i : Row g) :
    (codePoly g.n (stateDiffSubcube d p.pad)).eval (cosetDomain g.n g.rate i) =
      received g (b.stage g) i := by
  rw [cosetDomain_apply, codePoly_eval_coset _ _ _ _ h.cap i.isLt]
  exact (zoda_subcube_projection_exact h _ i.isLt).symm

/-- Invoke the interleaved uniqueness theorem on the projection, including
when the retained word has errors at positions outside the agreement set. -/
theorem candidate_unique {o : Oracle} {e : ℕ} {P Q : W[X]}
    (cap : g.n + g.rate + 1 ≤ 64)
    (radius : 2*e < 2^(g.n+g.rate) - (2^g.n - 1))
    (hP : Candidate g o e P) (hQ : Candidate g o e Q) : P = Q := by
  let word : Fin 1 → Row g → W := fun _ => received g o
  have eq (R : W[X]) :
      rsInterleavedAgreeSet (cosetDomain g.n g.rate) word (fun _ => R) =
        agreement g o R := by
    ext i
    simp [agreement, rsWordAgreeSet, rsInterleavedAgreeSet, word]
  have same := rsInterleaved_udr_candidate_unique (k := 2^g.n) (e := e)
    (cosetDomain_injective g.n g.rate cap) (by simpa using radius) word
    (fun _ => P) (fun _ => Q) (fun _ => hP.1) (fun _ => hQ.1)
    (by rw [eq, Fintype.card_fin]; exact hP.2)
    (by rw [eq, Fintype.card_fin]; exact hQ.2)
  exact congrFun same 0

/-- The executable coefficient list, Mathlib's Lagrange polynomial, and the
polynomial of the packed column evaluate identically, even off the coset. -/
theorem erasure_interpolant (h : Coupled g p d b) (o : Oracle) (S : Finset (Row g))
    (enough : 2^g.n ≤ S.card)
    (good : S ⊆ agreement g o (codePoly g.n (stateDiffSubcube d p.pad))) :
    codePoly g.n (stateDiffSubcube d p.pad) =
        Lagrange.interpolate S (cosetDomain g.n g.rate) (received g o) ∧
    ∀ z : W, evalPoly z (codeCoeffs g.n (stateDiffSubcube d p.pad)) =
        (Lagrange.interpolate S (cosetDomain g.n g.rate) (received g o)).eval z := by
  have hpoly : codePoly g.n (stateDiffSubcube d p.pad) =
      Lagrange.interpolate S (cosetDomain g.n g.rate) (received g o) := by
    apply Lagrange.eq_interpolate_of_eval_eq (received g o)
      (cosetDomain_injective g.n g.rate h.cap).injOn
    · exact lt_of_le_of_lt Polynomial.degree_le_natDegree
        (Nat.cast_lt.mpr (lt_of_lt_of_le (codePoly_natDegree_lt _ _) enough))
    · intro i hi
      exact (mem_rsWordAgreeSet _ _ _ _).mp (good hi)
  refine ⟨hpoly, fun z => ?_⟩
  rw [← hpoly, evalPoly_codeCoeffs, codePoly_eval]

/-- Exact recovery for any qualifying set of honest shares, even if other
positions in the committed word contain errors. -/
theorem clean_reconstruction (h : Coupled g p d b) {N : ℕ} (o : Oracle)
    (seats : Seats g N) (ss : List (Share N))
    (ok : verifyCustody seats o.tree.root ss = true)
    (clean : ∀ s ∈ ss, s.opening.rows = [o.row (seats.row s.seat).val] ∧
      seats.row s.seat ∈ agreement g o (codePoly g.n (stateDiffSubcube d p.pad))) :
    reconstructStateDiffFromCustody seats o.tree.root ss = some d := by
  rw [reconstructStateDiffFromCustody, ite_eq_left ok]
  obtain ⟨cap,_,_,many,nd⟩ := of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1
  apply congrArg some
  apply readDiff_exact g.n d p.pad _ (by omega) h.room
  apply decodeColumn_exact _ _ _ cap (by rwa [List.length_map]) nd
  intro pt hpt
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hpt
  obtain ⟨row,agree⟩ := clean s hs
  have he := (mem_rsWordAgreeSet _ _ _ _).mp agree
  rw [codePoly_eval] at he
  simp only [sample, row, List.headD_cons, evalPoly_codeCoeffs]
  exact he.symm


/-- Verified shares that open committed rows and disagree with a column sit on distinct rows
outside that column's agreement set, so the decoder sees no more errors than the committed
word has. -/
private theorem mismatch_count_le {N : ℕ} (o : Oracle) (seats : Seats g N)
    (ss : List (Share N)) (f : Tab)
    (nd : ((ss.map (sample seats)).map Prod.fst).Nodup)
    (rows : ∀ s ∈ ss, s.opening.rows = [o.row (seats.row s.seat).val]) :
    ((ss.map (sample seats)).filter (mismatch (codeCoeffs g.n f))).length ≤
      2^(g.n+g.rate) - (agreement g o (codePoly g.n f)).card := by
  classical
  let bad := ss.filter fun s => mismatch (codeCoeffs g.n f) (sample seats s)
  have len : ((ss.map (sample seats)).filter (mismatch (codeCoeffs g.n f))).length =
      bad.length := by
    rw [List.filter_map, List.length_map]
    rfl
  have rowsNd : (ss.map fun s => seats.row s.seat).Nodup := by
    apply List.Nodup.of_map (fun i : Row g => samplePoint g i.val)
    simpa only [List.map_map, Function.comp_def, sample] using nd
  have badNd : (bad.map fun s => seats.row s.seat).Nodup :=
    rowsNd.sublist (List.filter_sublist.map _)
  have outside : (bad.map fun s => seats.row s.seat).toFinset ⊆
      (agreement g o (codePoly g.n f))ᶜ := by
    intro i hi
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hi)
    obtain ⟨mem, wrong⟩ := List.mem_filter.mp hs
    rw [Finset.mem_compl]
    intro agrees
    have he := (mem_rsWordAgreeSet _ _ _ _).mp agrees
    rw [codePoly_eval] at he
    simp only [mismatch, sample, rows s mem, List.headD_cons, evalPoly_codeCoeffs,
      decide_eq_true_eq] at wrong
    exact wrong he.symm
  have card := Finset.card_le_card outside
  rw [List.toFinset_card_of_nodup badNd, List.length_map, Finset.card_compl,
    Fintype.card_fin] at card
  rw [len]
  exact card

/-- **Bounded-distance decoding returns the unique candidate.** Let the committed word be within
`e` errors of the transition's packed column, inside the unique-decoding radius. That column is
then the only candidate, and any verified shares that open `2^n + 2t` committed rows with
`e ≤ t` decode to its table and to the diff. The shares may include erroneous rows: no clean
subset, locator or count of the errors among the opened rows is an input. -/
theorem bounded_distance_reconstruction (h : Coupled g p d b) {N : ℕ} (o : Oracle)
    (seats : Seats g N) (ss : List (Share N)) (e t : ℕ)
    (radius : 2*e < 2^(g.n+g.rate) - (2^g.n - 1))
    (close : Candidate g o e (codePoly g.n (stateDiffSubcube d p.pad)))
    (ok : verifyCustody seats o.tree.root ss = true)
    (rows : ∀ s ∈ ss, s.opening.rows = [o.row (seats.row s.seat).val])
    (many : 2^g.n + 2*t ≤ ss.length) (budget : e ≤ t) :
    (∀ P, Candidate g o e P → P = codePoly g.n (stateDiffSubcube d p.pad)) ∧
    (∃ tab, decodeColumnBoundedDistance g t (ss.map (sample seats)) = some tab ∧
      ∀ j < 2^g.n, tab j = stateDiffSubcube d p.pad j) ∧
    reconstructStateDiffWithErrors seats o.tree.root ss t = some d := by
  obtain ⟨_,_,_,_,nd⟩ := of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1
  have near : ((ss.map (sample seats)).filter
      (mismatch (codeCoeffs g.n (stateDiffSubcube d p.pad)))).length ≤ t := by
    have count := mismatch_count_le o seats ss (stateDiffSubcube d p.pad) nd rows
    have agree := close.2
    omega
  refine ⟨fun P hP => candidate_unique h.cap radius hP close, ?_,
    reconstructStateDiffWithErrors_exact h seats _ ss t ok many near⟩
  apply decodeColumnBoundedDistance_exact g t _ _ h.cap (by rwa [List.length_map]) nd ?_ near
  intro q hq
  obtain ⟨s,_,rfl⟩ := List.mem_map.mp hq
  exact samplePoint_ne_zero g (seats.row s.seat) h.cap

/-- Actual shift queries and their openings are fixed before drawing the
audit tape. Every element of A can be served from this root. -/
def Retrievable (g : Geometry) (o : Oracle) (A : Finset (Row g)) : Prop :=
  ∀ i ∈ A, authentic g.k (g.n + g.rate) 2 o.tree.root [i.val] (reveal o [i.val]) = true

/-- A concrete policy for an information set. The universal recovery result
also handles arbitrary stake weights and arbitrary public row assignments. -/
def rowPolicy (g : Geometry) : Seats g (2^(g.n+g.rate)) :=
  ⟨fun _ => 1, 2^g.n, id⟩

def readSet (g : Geometry) (o : Oracle) (S : Finset (Row g)) :
    List (Share (2^(g.n+g.rate))) :=
  S.toList.map fun i => ⟨i, reveal o [i.val]⟩

theorem readSet_recovers (h : Coupled g p d b) (o : Oracle) (S : Finset (Row g))
    (size : S.card = 2^g.n) (ha : Retrievable g o S)
    (good : S ⊆ agreement g o (codePoly g.n (stateDiffSubcube d p.pad))) :
    reconstructStateDiffFromCustody (rowPolicy g) o.tree.root (readSet g o S) = some d := by
  apply clean_reconstruction h
  · apply Bool.and_eq_true_iff.mpr
    constructor
    · apply decide_eq_true
      refine ⟨h.cap, ?_, ?_, ?_, ?_⟩
      · simpa only [readSet, List.map_map, Function.comp_def, List.map_id_fun', id_eq] using
          S.nodup_toList
      · simp [readSet, rowPolicy, size]
      · simp [readSet, size]
      · unfold readSet
        rw [List.map_map, List.map_map]
        apply List.pairwise_map.mpr
        exact List.Pairwise.imp (fun {_ _} ne eq => ne (cosetDomain_injective g.n g.rate h.cap eq))
          S.nodup_toList
    · apply List.all_eq_true.mpr
      intro s hs
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hs
      exact ha i (Finset.mem_toList.mp hi)
  · intro s hs
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hs
    exact ⟨rfl,good (Finset.mem_toList.mp hi)⟩


/-- Availability without a clean information set: every retrievable set of `2^n + 2e` rows
decodes through the error-correcting path, wherever the committed errors sit among them. -/
theorem readSet_recovers_with_errors (h : Coupled g p d b) (o : Oracle) (S : Finset (Row g))
    (e : ℕ) (radius : 2*e < 2^(g.n+g.rate) - (2^g.n - 1))
    (close : Candidate g o e (codePoly g.n (stateDiffSubcube d p.pad)))
    (size : 2^g.n + 2*e ≤ S.card) (ha : Retrievable g o S) :
    reconstructStateDiffWithErrors (rowPolicy g) o.tree.root (readSet g o S) e = some d := by
  have len : (readSet g o S).length = S.card := by simp [readSet]
  refine (bounded_distance_reconstruction h o (rowPolicy g) (readSet g o S) e e radius close
    ?_ ?_ (by rw [len]; exact size) (Nat.le_refl e)).2.2
  · apply Bool.and_eq_true_iff.mpr
    constructor
    · apply decide_eq_true
      refine ⟨h.cap, ?_, ?_, ?_, ?_⟩
      · simpa only [readSet, List.map_map, Function.comp_def, List.map_id_fun', id_eq] using
          S.nodup_toList
      · have total : ((readSet g o S).map fun s => (rowPolicy g).stake s.seat).sum = S.card := by
          simp [readSet, rowPolicy]
        rw [total]
        change 2^g.n ≤ S.card
        omega
      · rw [len]
        omega
      · unfold readSet
        rw [List.map_map, List.map_map]
        apply List.pairwise_map.mpr
        exact List.Pairwise.imp (fun {_ _} ne eq => ne (cosetDomain_injective g.n g.rate h.cap eq))
          S.nodup_toList
    · apply List.all_eq_true.mpr
      intro s hs
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hs
      exact ha i (Finset.mem_toList.mp hi)
  · intro s hs
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hs
    rfl


/-- The two-table WHIR extraction theorem supplies joint agreement. Project
its witness column with the very same Boolean selector as the executable
decoder. The transition must still constrain the extracted witness bank. -/
theorem stage_zero_projection (g : Geometry) (o : Oracle) (rate : 2 ≤ g.rate)
    (cap : g.n + g.rate + 1 ≤ 64) :
    ∃ bad : Finset (W × (Fin g.k → W)),
      bad.card ≤ (2^(g.k+1)-1) * foldPairExBound g.n g.rate * (2^192)^g.k ∧
      ∀ (γ : W) (rs : Fin g.k → W), (γ,rs) ∉ bad → ∀ f : Tab,
        5 * 2^(g.n+g.rate) < 8 * ((List.range (2^(g.n+g.rate))).filter
          (foldAgreement g.n g.rate [gf192One,γ] (List.ofFn rs)
            (fun i => some (o.row i)) f)).length →
        ∃ wit mask : Tab,
          (∀ j < 2^g.n, f j =
            (List.ofFn rs).foldl (fun t r => Scaled.bind r t)
              (Scaled.weighted [gf192One,γ] [wit,mask]) j) ∧
          5 * 2^(g.n+g.rate) < 8 * (Finset.univ.filter fun i : Row g =>
            received g (Bank.stage ⟨wit,mask,o.salt⟩ g) i = received g o i).card := by
  obtain ⟨_,_,bad,_,_,bound,_,extract⟩ := two_table_fold_bad_challenge_set
    g.n g.rate g.k rate cap (fun i => some (o.row i))
  refine ⟨bad,bound,fun γ rs outside f high => ?_⟩
  obtain ⟨wit,mask,S,hS,hsize,agree,hfold⟩ := extract γ rs outside f high
  refine ⟨wit,mask,hfold,lt_of_lt_of_le hsize (Nat.mul_le_mul_left _ ?_)⟩
  let addr : ↥S → Row g := fun i => ⟨i.val, Finset.mem_range.mp (hS i.property)⟩
  have hinj : Function.Injective addr := fun _ _ h => Subtype.ext (congrArg Fin.val h)
  have sub : S.attach.image addr ⊆ Finset.univ.filter (fun i : Row g =>
      received g (Bank.stage ⟨wit,mask,o.salt⟩ g) i = received g o i) := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨row,he,hr⟩ := agree i.val i.property
    obtain rfl := Option.some.inj he
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    unfold received symbol
    have w : Scaled.weighted [gf192One] [wit,mask] = wit := Scaled.weighted_one wit
    have heval := answer_eq_salted g.k g.n g.rate o.salt [gf192One] _
      [wit,mask] (Circuit384.Lin.point_length g.k g.col.val) (addr i).val (addr i).isLt
    rw [w] at heval
    refine heval.trans ?_
    rw [answer_one, Circuit384.Lin.mle_point _ _ _ g.col.isLt]
    refine Eq.trans ?_ (hr g.col.val g.col.isLt).1.symm
    apply congrArg (mle _)
    funext j
    rw [foldl_bind_apply, Circuit384.Lin.point_length, Circuit384.Lin.mle_point _ _ _ g.col.isLt]
  have card := Finset.card_le_card sub
  rwa [Finset.card_image_of_injective _ hinj, Finset.card_attach] at card

/-- Cardinality of tapes landing entirely in a fixed answerable set. -/
private theorem tapes_le {m q : ℕ} (A : Finset (Fin m))
    (D : Finset (Fin q → Fin m)) (lands : ∀ x ∈ D, ∀ i, x i ∈ A) :
    D.card ≤ A.card ^ q := by
  let restrict : ↥D → Fin q → ↥A := fun x i => ⟨x.val i, lands x.val x.property i⟩
  have inj : Function.Injective restrict := by
    intro x y h
    exact Subtype.ext (funext fun i => congrArg Subtype.val (congrFun h i))
  have h := Fintype.card_le_of_injective restrict inj
  rwa [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe] at h

/-- When fewer than K correct symbols are available, even allowing all e
erroneous positions to answer, the responder misses at least e positions. -/
private theorem short_supply {m k e : ℕ} (A S : Finset (Fin m))
    (hk : 0 < k) (radius : 2*e < m - (k-1))
    (close : m-e ≤ S.card) (short : (A ∩ S).card < k) : A.card ≤ m-e := by
  have split := Finset.card_union_add_card_inter A S
  have total := Finset.card_le_univ (A ∪ S)
  rw [Fintype.card_fin] at total
  omega

abbrev Tape (g : Geometry) (q : ℕ) := Fin q → Row g

/-- A clean information set is sufficient for every verified stake policy
using its rows. The interpolation identity also pins every Boolean entry.
The last clause needs no clean set: any verified shares opening `2^n + 2t`
committed rows with `e ≤ t` decode through the error-correcting path. -/
def Recovery (g : Geometry) (p : Packing) (d : Diff) (o : Oracle)
    (A : Finset (Row g)) (e : ℕ) : Prop :=
  (∃! P, Candidate g o e P) ∧
  ∃ S : Finset (Row g), S ⊆ A ∧ S.card = 2^g.n ∧ Retrievable g o S ∧
    reconstructStateDiffFromCustody (rowPolicy g) o.tree.root (readSet g o S) = some d ∧
    codePoly g.n (stateDiffSubcube d p.pad) =
      Lagrange.interpolate S (cosetDomain g.n g.rate) (received g o) ∧
    (∀ f : Tab, Candidate g o e (codePoly g.n f) →
      ∀ j < 2^g.n, f j = stateDiffSubcube d p.pad j) ∧
    (∀ (N : ℕ) (seats : Seats g N) (ss : List (Share N)),
      verifyCustody seats o.tree.root ss = true →
      (∀ s ∈ ss, s.opening.rows = [o.row (seats.row s.seat).val] ∧ seats.row s.seat ∈ S) →
      reconstructStateDiffFromCustody seats o.tree.root ss = some d) ∧
    ∀ (N : ℕ) (seats : Seats g N) (ss : List (Share N)) (t : ℕ),
      verifyCustody seats o.tree.root ss = true →
      (∀ s ∈ ss, s.opening.rows = [o.row (seats.row s.seat).val]) →
      2^g.n + 2*t ≤ ss.length → e ≤ t →
      reconstructStateDiffWithErrors seats o.tree.root ss t = some d

theorem recover_available (h : Coupled g p d b) (o : Oracle)
    (A : Finset (Row g)) (ha : Retrievable g o A) (e : ℕ)
    (radius : 2*e < 2^(g.n+g.rate) - (2^g.n - 1))
    (close : Candidate g o e (codePoly g.n (stateDiffSubcube d p.pad)))
    (many : 2^g.n ≤ (A ∩ agreement g o (codePoly g.n (stateDiffSubcube d p.pad))).card) :
    Recovery g p d o A e := by
  obtain ⟨S, sub, size⟩ := Finset.exists_subset_card_eq many
  have avail : S ⊆ A := fun _ hi => (Finset.mem_inter.mp (sub hi)).1
  have good : S ⊆ agreement g o (codePoly g.n (stateDiffSubcube d p.pad)) :=
    fun _ hi => (Finset.mem_inter.mp (sub hi)).2
  refine ⟨⟨_,close,fun _ hQ => candidate_unique h.cap radius hQ close⟩,
    S, avail, size, fun i hi => ha i (avail hi),
    readSet_recovers h o S size (fun i hi => ha i (avail hi)) good,
    (erasure_interpolant h o S size.ge good).1, ?_, ?_⟩
  · intro f hf
    have cap := h.cap
    exact codePoly_injective _ (by omega) _ _ (candidate_unique h.cap radius hf close)
  · exact ⟨fun N seats ss ok hs => clean_reconstruction h o seats ss ok
        fun s mem => ⟨(hs s mem).1, good (hs s mem).2⟩,
      fun N seats ss t ok rows many budget =>
        (bounded_distance_reconstruction h o seats ss e t radius close ok rows many budget).2.2⟩

/-- Uniform independent audits with replacement. The WHIR and collision
residual is supplied as an exceptional set of tapes. Outside it an accepted
tape must yield a word near the transition's packed column. With M rows and
K message symbols, the strict rate condition is 2e + K < M, δ = e/M.
The conclusion bounds false acceptance. It does not assert that a random
tape itself forms an information set or identifies erroneous positions. -/
theorem zoda_whir_unique_erasure_and_sampling_bound
    (h : Coupled g p d b) (o : Oracle) (A : Finset (Row g)) (ha : Retrievable g o A)
    (e : ℕ) (radius : 2*e + 2^g.n < 2^(g.n+g.rate))
    {N : ℕ} (honest : Finset (Fin N)) (s : ℕ)
    (accept residual : Finset (Tape g (s*honest.card))) (εWHIR : ℝ)
    (budget : (residual.card : ℝ) / (2^(g.n+g.rate) : ℝ)^(s*honest.card) ≤ εWHIR)
    (served : ∀ x ∈ accept, x ∉ residual → ∀ j, x j ∈ A)
    (proximity : ∀ x ∈ accept, x ∉ residual →
      2^(g.n+g.rate) - e ≤ (Finset.univ.filter fun i : Row g =>
        received g (b.stage g) i = received g o i).card) :
    ∃ bad : Finset (Tape g (s*honest.card)),
      (bad.card : ℝ) / (2^(g.n+g.rate) : ℝ)^(s*honest.card) ≤
        εWHIR + (1 - (e : ℝ) / 2^(g.n+g.rate))^(s*honest.card) ∧
      ∀ x ∈ accept, x ∉ bad → Recovery g p d o A e := by
  classical
  let M : ℕ := 2^(g.n+g.rate)
  let q := s*honest.card
  let P := codePoly g.n (stateDiffSubcube d p.pad)
  let S := agreement g o P
  have udr : 2*e < 2^(g.n+g.rate) - (2^g.n - 1) := by
    apply Nat.lt_sub_of_add_lt
    exact Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.sub_le _ _) _) radius
  have cand (x) (hx : x ∈ accept) (hr : x ∉ residual) : Candidate g o e P := by
    refine ⟨codePoly_natDegree_lt _ _, (proximity x hx hr).trans (Finset.card_le_card ?_)⟩
    intro i hi
    apply (mem_rsWordAgreeSet _ _ _ _).mpr
    exact (projected_polynomial h i).trans (Finset.mem_filter.mp hi).2
  by_cases many : 2^g.n ≤ (A ∩ S).card
  · refine ⟨residual, budget.trans (le_add_of_nonneg_right ?_), fun x hx hr =>
      recover_available h o A ha e udr (cand x hx hr) many⟩
    have le : (e : ℝ) ≤ 2^(g.n+g.rate) := by
      exact_mod_cast (show e ≤ 2^(g.n+g.rate) by omega)
    exact pow_nonneg (sub_nonneg.mpr ((div_le_one (by positivity)).mpr le)) _
  refine ⟨accept, ?_, fun x hx hn => False.elim (hn hx)⟩
  let D := accept \ residual
  have count : D.card ≤ (M-e)^q := by
    by_cases ne : D.Nonempty
    · obtain ⟨x, hx⟩ := ne
      obtain ⟨hy,hz⟩ := Finset.mem_sdiff.mp hx
      have small := short_supply A S (Nat.two_pow_pos _) udr (cand x hy hz).2 (by omega)
      exact (tapes_le A D (fun y hmem =>
        served y (Finset.mem_sdiff.mp hmem).1 (Finset.mem_sdiff.mp hmem).2)).trans
          (Nat.pow_le_pow_left small q)
    · rw [Finset.not_nonempty_iff_eq_empty.mp ne, Finset.card_empty]
      exact Nat.zero_le _
  have union : accept ⊆ residual ∪ D := by
    intro x hx
    by_cases hxr : x ∈ residual
    · exact Finset.mem_union_left _ hxr
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx,hxr⟩)
  have hc := (Finset.card_le_card union).trans (Finset.card_union_le residual D)
  have he : e ≤ M := by unfold M; omega
  have pos : 0 < (2^(g.n+g.rate) : ℝ) := by positivity
  calc
    _ ≤ ((residual.card : ℝ) + ((M-e : ℕ) : ℝ)^q) / (2^(g.n+g.rate) : ℝ)^q := by
      apply div_le_div_of_nonneg_right _ (pow_nonneg pos.le _)
      exact_mod_cast hc.trans (Nat.add_le_add_left count residual.card)
    _ ≤ _ := by
      rw [add_div]
      apply add_le_add budget
      rw [← div_pow, Nat.cast_sub he, show (M : ℝ) = 2^(g.n+g.rate) by simp [M],
        sub_div, div_self pos.ne']

open Aurora.Exec.KeccakDuplexMerkle
open Aurora.Protocol.CustodyAndSettlement (indexedPathOk)

/-- At rate at most one quarter, strict agreement above five eighths
tolerates this many errors while staying inside the strict decoding radius. -/
def foldErrors (g : Geometry) : ℕ := (3 * 2^(g.n+g.rate) - 1) / 8

/-- Compose Stage-0 extraction, uniform sampling and executable replay.
The fold exception is counted over field challenges. The sampling exception
is measured on independent row tapes. The relation on the extracted bank
is where the producer has to enforce the public transition. -/
theorem stage_zero_escape_bound (g : Geometry) (o : Oracle) (rate : 2 ≤ g.rate)
    (cap : g.n + g.rate + 1 ≤ 64)
    (A : Finset (Row g)) (ha : Retrievable g o A)
    {N : ℕ} (honest : Finset (Fin N)) (s : ℕ)
    (accept residual : Finset (Tape g (s*honest.card))) (ε : ℝ)
    (budget : (residual.card : ℝ) / (2^(g.n+g.rate) : ℝ)^(s*honest.card) ≤ ε)
    (served : ∀ x ∈ accept, x ∉ residual → ∀ j, x j ∈ A) :
    ∃ except : Finset (W × (Fin g.k → W)),
      except.card ≤ (2^(g.k+1)-1) * foldPairExBound g.n g.rate * (2^192)^g.k ∧
      ∀ (γ : W) (rs : Fin g.k → W), (γ,rs) ∉ except → ∀ f : Tab,
        5 * 2^(g.n+g.rate) < 8 * ((List.range (2^(g.n+g.rate))).filter
          (foldAgreement g.n g.rate [gf192One,γ] (List.ofFn rs)
            (fun i => some (o.row i)) f)).length →
        ∃ wit mask : Tab,
          (∀ j < 2^g.n, f j =
            (List.ofFn rs).foldl (fun t r => Scaled.bind r t)
              (Scaled.weighted [gf192One,γ] [wit,mask]) j) ∧
          ∀ (p : Packing) (pre : Array Hash256) (d : Diff) (height : ℕ)
            (preRoot postRoot : Hash256),
            Transition g p ⟨wit,mask,o.salt⟩ pre d height preRoot postRoot →
            ∃ bad : Finset (Tape g (s*honest.card)),
              (bad.card : ℝ) / (2^(g.n+g.rate) : ℝ)^(s*honest.card) ≤
                ε + (1 - (foldErrors g : ℝ) / 2^(g.n+g.rate))^(s*honest.card) ∧
              ∀ x ∈ accept, x ∉ bad →
                Recovery g p d o A (foldErrors g) ∧
                ∃ S : Finset (Row g), S ⊆ A ∧ S.card = 2^g.n ∧ Retrievable g o S ∧
                  ∀ i < pre.size, ∃ esc,
                    synthesizeHolderEscapePath (rowPolicy g) o.tree.root (readSet g o S)
                      pre preRoot postRoot i = some esc ∧
                    esc.leaf = (applyStateDiff pre d).getD i zeroHash256 ∧
                    indexedPathOk i esc.path = true ∧
                    verifyMerklePath256 keccakCompress256 esc.leaf postRoot esc.path = true := by
  have quarter : 2^g.n * 4 ≤ 2^(g.n+g.rate) := by
    rw [Nat.pow_add]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 2) rate)
  have radius : 2 * foldErrors g + 2^g.n < 2^(g.n+g.rate) := by
    have := Nat.two_pow_pos g.n
    unfold foldErrors
    omega
  obtain ⟨except,bound,extract⟩ := stage_zero_projection g o rate cap
  refine ⟨except,bound,?_⟩
  intro γ rs outside f high
  obtain ⟨wit,mask,fold,close⟩ := extract γ rs outside f high
  refine ⟨wit,mask,fold,?_⟩
  intro p pre d height preRoot postRoot tr
  obtain ⟨bad,measure,decode⟩ := zoda_whir_unique_erasure_and_sampling_bound
    tr.coupling o A ha (foldErrors g) radius honest s accept residual ε budget served
    (fun _ _ _ => by unfold foldErrors; omega)
  refine ⟨bad,measure,?_⟩
  intro x hx clean
  have recov := decode x hx clean
  obtain ⟨S,sub,size,auth,recovered,_⟩ := recov.2
  exact ⟨recov,S,sub,size,auth,escape_of_reconstruction tr _ _ _ recovered⟩

end AuroraSoundness.ZodaEscapeDa
end
end
