module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Protocol.Naming.CyclotomicPhases
public import Aurora.Proof.SableMoeBlock.Field
public import Aurora.Prob.FinProb.Distributions
public import Aurora.Proof.Fp61Cancel

/-!
# Database openings for packed ciphertext replies

Authenticate the epoch header once. The server sends the reply, a mask
commitment and a masked evaluation before the verifier draws a public coin.
It then opens the affine combination of two short integer tables. Both
ciphertexts may use the entire field, independently of the phase budget.

This is the full-column protocol. It transmits w d² signed coefficients
and verification evaluates the packed map once. The two-challenge reduction
concerns one fixed first message. It assumes neither a distribution on the
probe nor hardness at any particular dimensions.
-/

public section

namespace Aurora.Protocol.Naming

open Aurora.Core.Syntax Aurora.Prelude Aurora.Proof.MBP Aurora.Proof.LatticeBackends
open Aurora.Proof.SableMoeBlock Aurora.Prob.FinProb

variable {κ d w r : Nat}
local notation "F" => Fp61.ringModel

namespace VpirRingSketch

/-- Each limb is a module vector. The giant index selects a polynomial,
and the baby index selects a coefficient inside it. -/
abbrev SignedColumns (d w : Nat) := Fin w → Fin d → NegacyclicElem d
abbrev Digest (r d w : Nat) := Fin w → Fin r → Fin d → Fp61

structure Bounds where
  database : Nat
  mask : Nat
  cap : Nat
  coins : 2 ≤ cap
  canonical : cap < fp61Mod
  small : 4 * (mask + cap * database) < fp61Mod

@[expose] def Bounds.limit (P : Bounds) (c : Nat) := P.mask + c * P.database
@[expose] def Bounds.bound (P : Bounds) := P.limit P.cap
@[expose] def Bounds.Valid (P : Bounds) (c : Nat) := 0 < c ∧ c ≤ P.cap

@[expose] def columns (db : Slot d → Fin w → Fp61) : SignedColumns d w :=
  fun l g b => fromFp61Signed (db (g,b) l)

@[expose] def encode (x : SignedColumns d w) : Slot d → Fin w → Fp61 :=
  fun i l => toFp61Signed (x l i.1 i.2)

theorem encode_columns (db : Slot d → Fin w → Fp61) : encode (columns db) = db := by
  funext i l
  apply ModRing.mk_eq
  apply Int.ofNat_inj.mp
  rw [encode, columns, toFp61Signed_val]
  unfold fromFp61Signed
  dsimp only
  rw [Int.emod_sub_emod, Int.add_sub_cancel]
  exact Int.emod_eq_of_lt (by omega) (Int.ofNat_lt.mpr (db i l).lt)

@[expose] def commit (A : ModuleSisMatrix r d d) (x : SignedColumns d w) : Digest r d w :=
  fun l row k => toFp61Signed (rawSis A (x l) row k)

@[expose] def Short (B : Nat) (x : SignedColumns d w) : Prop := ∀ l, vecInfNorm (x l) ≤ B

/-- Compute the opening over the integers, before reducing any coefficient. -/
@[expose] def opening (x : SignedColumns d w) (c : Nat) (db : Slot d → Fin w → Fp61) : SignedColumns d w :=
  fun l => vecAdd (x l) (fun g => negacyclicScale c (columns db l g))

theorem opening_short {M D : Nat} {x : SignedColumns d w} {db : Slot d → Fin w → Fp61}
    (hx : Short M x) (hd : Short D (columns db)) (c : Nat) :
    Short (M + c * D) (opening x c db) := by
  intro l
  apply (finMaxNat_le_iff _).mpr
  intro g
  refine Nat.le_trans (negacyclicAdd_infNorm_le _ _) (Nat.add_le_add
    ((finMaxNat_le_iff _).mp (hx l) g) ?_)
  apply (finMaxNat_le_iff _).mpr
  intro b
  change ((c : Int) * columns db l g b).natAbs ≤ c * D
  rw [Int.natAbs_mul, Int.natAbs_natCast]
  exact Nat.mul_le_mul_left _ ((finMaxNat_le_iff _).mp ((finMaxNat_le_iff _).mp (hd l) g) b)

@[expose] def mix (a : Fp61) (c : Nat) (b : Fp61) :=
  (F).add a ((F).mul b (toFp61Signed c))

private theorem affine_int_sum {n : Nat} (c : Int) (f g : Fin n → Int) :
    finSum intRingModel (fun i => f i + c * g i) =
      finSum intRingModel f + c * finSum intRingModel g := by
  rw [show c * finSum intRingModel g = finSum intRingModel (fun i => c * g i)
    from mul_finSum intRingModel c g]
  exact finSum_add intRingModel f _

private theorem affine_poly (a x y : NegacyclicElem d) (c : Int) (k : Fin d) :
    negacyclicMul a (negacyclicAdd x (negacyclicScale c y)) k =
      negacyclicMul a x k + c * negacyclicMul a y k := by
  unfold negacyclicMul
  rw [← affine_int_sum]
  apply congrArg (finSum intRingModel)
  funext b
  split <;> simp only [negacyclicAdd, negacyclicScale, Int.mul_add, Int.mul_left_comm (a b) c,
    Int.neg_add, Int.mul_neg]

theorem commit_opening (A : ModuleSisMatrix r d d) (x : SignedColumns d w) (c : Nat)
    (db : Slot d → Fin w → Fp61) (l : Fin w) (row : Fin r) (k : Fin d) :
    commit A (opening x c db) l row k =
      mix (commit A x l row k) c (commit A (columns db) l row k) := by
  simp only [commit, opening, rawSis, vecAdd, affine_poly, affine_int_sum,
    toFp61Signed_add, toFp61Signed_mul]
  exact congrArg ((F).add _) ((F).mul_comm _ _)

private theorem mul_mix (z a : Fp61) (c : Nat) (b : Fp61) :
    (F).mul z (mix a c b) = mix ((F).mul z a) c ((F).mul z b) := by
  rw [mix, mix, (F).left_distrib, (F).mul_assoc]

private theorem sum_mix {n : Nat} (a b : Fin n → Fp61) (c : Nat) :
    finSum F (fun i => mix (a i) c (b i)) = mix (finSum F a) c (finSum F b) := by
  simp only [mix, finSum_add, finSum_mul_right]

/-- Linearity through both key switches of the actual packed engine. -/
theorem epochPir_opening (e : BsgsSubringEngine κ d) (q : Packed κ d)
    (x : SignedColumns d w) (c : Nat) (db : Slot d → Fin w → Fp61)
    (l : Fin w) (i : Slot d) (j : Fin (κ + 1)) :
    e.epochPir q (encode (opening x c db)) l i j =
      mix (e.epochPir q (encode x) l i j) c (e.epochPir q db l i j) := by
  have coeff (u : Slot d) (v : Fin w) :
      encode (opening x c db) u v = mix (encode x u v) c (db u v) := by
    change toFp61Signed (x v u.1 u.2 + ↑c * columns db v u.1 u.2) = _
    rw [toFp61Signed_add, toFp61Signed_mul]
    have h : toFp61Signed (columns db v u.1 u.2) = db u v :=
      congrFun (congrFun (encode_columns db) u) v
    rw [h]
    exact congrArg ((F).add _) ((F).mul_comm _ _)
  simp only [BsgsSubringEngine.epochPir, Vector.getElem_ofFn, Fin.eta,
    BsgsSubringEngine.rotate, BsgsSubringEngine.combine, (F).mul_one, coeff, mul_mix, sum_mix]

/-- Fixed before the challenge. -/
structure First (κ d w r : Nat) where
  resp : Fin w → Packed κ d
  maskCommit : Digest r d w
  maskEval : Fin w → Packed κ d

/-- A server strategy. Only the opening at the client's coin goes on the wire. -/
structure Server (κ d w r : Nat) where
  first : First κ d w r
  respond : Nat → SignedColumns d w

end VpirRingSketch

open VpirRingSketch

structure VpirRingSketch (κ d w r : Nat) where
  engine : BsgsSubringEngine κ d
  probe : ModuleSisMatrix r d d
  rank : ModuleRankSafe r
  params : Bounds
  header : Digest r d w

namespace VpirRingSketch

@[expose] def build (e : BsgsSubringEngine κ d) (A : ModuleSisMatrix r d d)
    (hr : ModuleRankSafe r) (P : Bounds) (db : Slot d → Fin w → Fp61) :
    VpirRingSketch κ d w r :=
  ⟨e,A,hr,P,commit A (columns db)⟩

/-- Supply the fresh signed mask as the server's private random tape. -/
@[expose] def serve (e : BsgsSubringEngine κ d) (A : ModuleSisMatrix r d d)
    (q : Packed κ d) (db : Slot d → Fin w → Fp61) (Y : SignedColumns d w) : Server κ d w r :=
  ⟨⟨e.epochPir q db,commit A Y,e.epochPir q (encode Y)⟩,fun c => opening Y c db⟩

@[expose] def Checks (S : VpirRingSketch κ d w r) (q : Packed κ d)
    (m : First κ d w r) (c : Nat) (x : SignedColumns d w) : Prop :=
  S.params.Valid c ∧ Short (S.params.limit c) x ∧
  (∀ l row k, commit S.probe x l row k = mix (m.maskCommit l row k) c (S.header l row k)) ∧
  ∀ l i j, S.engine.epochPir q (encode x) l i j = mix (m.maskEval l i j) c (m.resp l i j)

end VpirRingSketch

/-- Public verification. The challenge-specific limit is at most the epoch
bound and accounts for the challenge difference in special soundness. -/
@[expose] def vpirPreDecryptRingVerify (S : VpirRingSketch κ d w r) (q : Packed κ d)
    (m : First κ d w r) (c : Nat) (x : SignedColumns d w) : Bool :=
  decide (0 < c ∧ c ≤ S.params.cap) &&
  decide (∀ l, vecInfNorm (x l) ≤ S.params.limit c) &&
  decide (∀ l row k, commit S.probe x l row k = mix (m.maskCommit l row k) c (S.header l row k)) &&
  decide (∀ l g b j, S.engine.epochPir q (encode x) l (g,b) j =
    mix (m.maskEval l (g,b) j) c (m.resp l (g,b) j))

theorem vpirPreDecrypt_iff (S : VpirRingSketch κ d w r) (q : Packed κ d)
    (m : First κ d w r) (c : Nat) (x : SignedColumns d w) :
    vpirPreDecryptRingVerify S q m c x = true ↔ S.Checks q m c x := by
  simp only [vpirPreDecryptRingVerify, Bool.and_eq_true, decide_eq_true_eq, Checks, Bounds.Valid,
    Short, and_assoc, Prod.forall]

theorem VpirRingSketch.checks_serve (e : BsgsSubringEngine κ d) (A : ModuleSisMatrix r d d)
    (hr : ModuleRankSafe r) (P : Bounds) (db : Slot d → Fin w → Fp61)
    (hd : Short P.database (columns db)) (Y : SignedColumns d w) (hy : Short P.mask Y)
    (q : Packed κ d) (c : Nat) (hc : P.Valid c) :
    (build e A hr P db).Checks q (serve e A q db Y).first c (opening Y c db) :=
  ⟨hc,opening_short hy hd c,commit_opening A Y c db,epochPir_opening e q Y c db⟩

/-- Every packed query verifies. No ciphertext norm or phase bound enters. -/
theorem vpirPreDecrypt_complete (e : BsgsSubringEngine κ d) (A : ModuleSisMatrix r d d)
    (hr : ModuleRankSafe r) (P : Bounds) (db : Slot d → Fin w → Fp61)
    (hd : Short P.database (columns db)) (Y : SignedColumns d w) (hy : Short P.mask Y)
    (q : Packed κ d) (c : Nat) (hc : P.Valid c) :
    let server := serve e A q db Y
    vpirPreDecryptRingVerify (build e A hr P db) q server.first c (server.respond c) = true :=
  (vpirPreDecrypt_iff _ _ _ _ _).mpr (checks_serve e A hr P db hd Y hy q c hc)

/-- Extensional equality of the public query has a finite decision procedure. -/
@[expose] def packedDecidableEq (κ d : Nat) : DecidableEq (Packed κ d) := fun x y =>
  if h : ∀ g b j, x (g,b) j = y (g,b) j then
    isTrue (funext fun i => funext fun j => h i.1 i.2 j)
  else isFalse fun eq => h fun g b j => congrFun (congrFun eq (g,b)) j

/-- The public decision is post-processing even for a query-dependent mirror.
This bounds the extra information in the abort event for any two client
states. Perfectly hidden queries give identical acceptance distributions. -/
theorem vpirPreDecrypt_zero_selective_leak [DecidableEq (Packed κ d)]
    (S : VpirRingSketch κ d w r) (mirror : Packed κ d → Server κ d w r)
    (coin : Packed κ d → First κ d w r → Nat)
    (enc : Packed κ d → Slot d → SampleDist (Packed κ d))
    (s₀ s₁ : Packed κ d) (t₀ t₁ : Slot d) :
    let accept := fun q =>
      let z := mirror q
      let c := coin q z.first
      vpirPreDecryptRingVerify S q z.first c (z.respond c)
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

namespace VpirRingSketch

/-- The integer discrepancy, without recentering or modular subtraction. -/
@[expose] def delta (db : Slot d → Fin w → Fp61) (c c' : Nat) (x y : SignedColumns d w) :
    SignedColumns d w :=
  fun l => vecSub (vecSub (x l) (y l))
    (fun g => negacyclicScale ((c : Int) - c') (columns db l g))

theorem Bounds.radius (P : Bounds) : 2 * (2 * P.bound) < fp61Mod := by
  unfold bound limit
  have := P.small
  omega

theorem Checks.short {S : VpirRingSketch κ d w r} {q : Packed κ d}
    {m : First κ d w r} {c : Nat} {x : SignedColumns d w} (h : S.Checks q m c x) :
    Short S.params.bound x := fun l =>
  Nat.le_trans (h.2.1 l) (Nat.add_le_add_left (Nat.mul_le_mul_right _ h.1.2) _)

private theorem mix_same (a b : Fp61) {c C : Nat} (h : c ≤ C) :
    mix (mix a c b) (C - c) b = mix a C b := by
  have eq : (F).add (toFp61Signed c) (toFp61Signed (C - c : Nat)) = toFp61Signed C := by
    change Fp61.add _ _ = _
    rw [← toFp61Signed_add, ← Int.natCast_add, Nat.add_sub_of_le h]
  unfold mix
  rw [(F).add_assoc, ← (F).left_distrib, eq]

private theorem mix_shift (a r z : Fp61) {c C : Nat} (h : c ≤ C) :
    mix (mix a c r) (C - c) z = mix (mix a C z) c ((F).ringSub r z) := by
  have split : r = (F).add z ((F).ringSub r z) := by
    rw [CommRingModel.ringSub, (F).add_comm r, ← (F).add_assoc, (F).add_right_neg, (F).zero_add]
  conv => lhs; rw [split]
  rw [← mix_same a z h]
  unfold mix
  rw [(F).right_distrib]
  simp only [(F).add_assoc]
  rw [(F).add_comm ((F).mul ((F).ringSub r z) _)]

private theorem distinct_coins (P : Bounds) {c c' : Nat} (hc : P.Valid c)
    (hc' : P.Valid c') (ne : c ≠ c') :
    toFp61Signed c ≠ toFp61Signed c' := by
  intro eq
  have h := congrArg (fun a : Fp61 => (a.val : Int)) eq
  rw [toFp61Signed_val, toFp61Signed_val,
    Int.emod_eq_of_lt (by omega) (Int.ofNat_lt.mpr (Nat.lt_of_le_of_lt hc.2 P.canonical)),
    Int.emod_eq_of_lt (by omega) (Int.ofNat_lt.mpr (Nat.lt_of_le_of_lt hc'.2 P.canonical))] at h
  exact ne (Int.ofNat_inj.mp h)

private theorem mix_unique (a r z : Fp61) {c c' : Nat}
    (ne : toFp61Signed c ≠ toFp61Signed c')
    (eq : mix a c ((F).ringSub r z) = mix a c' ((F).ringSub r z)) : r = z := by
  have e := congrArg ((F).add ((F).neg a)) eq
  simp only [mix, ← (F).add_assoc, (F).add_left_neg, (F).zero_add] at e
  by_cases h : (F).ringSub r z = (F).zero
  · unfold CommRingModel.ringSub at h
    exact ((F).neg_unique h).trans ((F).neg_neg z)
  · rw [(F).mul_comm _ (toFp61Signed c), (F).mul_comm _ (toFp61Signed c')] at e
    exact False.elim (ne (Aurora.Proof.JaggedRound.cancel_fp61 _ _ _ h e))

/-- Raise each opening to the common challenge cap. Each added unit
costs at most one database bound. Both resulting columns open W + C·Z. -/
private theorem shifted (S : VpirRingSketch κ d w r) (db : Slot d → Fin w → Fp61)
    (header : S.header = commit S.probe (columns db)) (hd : Short S.params.database (columns db))
    (q : Packed κ d) (m : First κ d w r) (c : Nat) (x : SignedColumns d w)
    (ok : S.Checks q m c x) :
    let t := opening x (S.params.cap - c) db
    Short S.params.bound t ∧
    (∀ l row k, commit S.probe t l row k =
      mix (m.maskCommit l row k) S.params.cap (S.header l row k)) ∧
    ∀ l i j, S.engine.epochPir q (encode t) l i j =
      mix (mix (m.maskEval l i j) S.params.cap (S.engine.epochPir q db l i j)) c
        ((F).ringSub (m.resp l i j) (S.engine.epochPir q db l i j)) := by
  intro t
  obtain ⟨hc,hx,ha,hq⟩ := ok
  refine ⟨?_,?_,?_⟩
  · have short := opening_short hx hd (S.params.cap - c)
    rw [Bounds.limit, Nat.add_assoc, ← Nat.add_mul, Nat.add_sub_of_le hc.2] at short
    exact short
  · intro l row k
    unfold t
    rw [commit_opening, ha, ← header, mix_same _ _ hc.2]
  · intro l i j
    unfold t
    rw [epochPir_opening, hq, mix_shift _ _ _ hc.2]

private theorem delta_eq (db : Slot d → Fin w → Fp61) {c c' C : Nat} (hc : c ≤ C) (hc' : c' ≤ C)
    (x y : SignedColumns d w) (l : Fin w) :
    delta db c c' x y l = vecSub (opening x (C-c) db l) (opening y (C-c') db l) := by
  funext g b
  simp only [delta, opening, vecSub, vecAdd, negacyclicAdd, negacyclicSub, negacyclicScale,
    Int.natCast_sub hc, Int.natCast_sub hc', Int.sub_mul]
  omega

private theorem same_commit (A : ModuleSisMatrix r d d) (x y : SignedColumns d w) (l : Fin w)
    (eq : ∀ row k, commit A x l row k = commit A y l row k) :
    commitSis fp61Mod A (x l) = commitSis fp61Mod A (y l) := by
  funext row k
  have h := congrArg (fun z : Fp61 => (z.val : Int)) (eq row k)
  rw [commit, commit, toFp61Signed_val, toFp61Signed_val] at h
  unfold commitSis centerMod
  simp only [show (fp61Mod == 0) = false by decide, Bool.false_eq_true, ↓reduceIte, h]

end VpirRingSketch

/-- Special soundness for two public coins at exactly the same first
message. A differing column gives the stated integer discrepancy with a
strict half-modulus radius and a coefficient nonzero modulo the prime. -/
theorem vpirPreDecrypt_sound_or_sis_relation (S : VpirRingSketch κ d w r)
    (db : Slot d → Fin w → Fp61) (header : S.header = commit S.probe (columns db))
    (hd : Short S.params.database (columns db)) (q : Packed κ d) (m : First κ d w r)
    (c c' : Nat) (x y : SignedColumns d w) (ne : c ≠ c')
    (pass : vpirPreDecryptRingVerify S q m c x = true)
    (pass' : vpirPreDecryptRingVerify S q m c' y = true) :
    m.resp = S.engine.epochPir q db ∨
      ∃ l, IsModuleSisKernelSol fp61Mod S.probe (2 * S.params.bound) (delta db c c' x y l) ∧
        2 * vecInfNorm (delta db c c' x y l) < fp61Mod := by
  have hx := (vpirPreDecrypt_iff _ _ _ _ _).mp pass
  have hy := (vpirPreDecrypt_iff _ _ _ _ _).mp pass'
  obtain ⟨nx,ax,qx⟩ := shifted S db header hd q m c x hx
  obtain ⟨ny,ay,qy⟩ := shifted S db header hd q m c' y hy
  let u := opening x (S.params.cap - c) db
  let v := opening y (S.params.cap - c') db
  by_cases diff : ∃ l g b, u l g b ≠ v l g b
  · obtain ⟨l,g,b,h⟩ := diff
    refine .inr ⟨l,?_⟩
    rw [delta_eq db hx.1.2 hy.1.2]
    have sol := two_transcript_moduleSis_extract_or_collision (q := fp61Mod)
      (B_acc := S.params.bound) S.probe S.rank
      (by have := S.params.radius; omega) (u l) (v l) (nx l) (ny l)
      (fun eq => h (congrFun (congrFun eq g) b))
      (same_commit S.probe u v l fun row k => (ax l row k).trans (ay l row k).symm)
    exact ⟨sol,Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 sol.2.1) S.params.radius⟩
  · left
    have eq : u = v := by
      funext l g b
      exact Decidable.byContradiction fun h => diff ⟨l,g,b,h⟩
    funext l i j
    refine mix_unique (mix (m.maskEval l i j) S.params.cap (S.engine.epochPir q db l i j))
      _ _ (distinct_coins S.params hx.1 hy.1 ne) ?_
    exact (qx l i j).symm.trans ((congrArg (fun t => S.engine.epochPir q (encode t) l i j) eq).trans
      (qy l i j))

namespace VpirRingSketch.Example

/-- The second mask passes through both rotations. The first column of
each switch has phase error one, and the input has error one. -/
@[expose] def e : BsgsSubringEngine 2 2 :=
  ⟨Nat.le_refl 2, 1, rfl, by decide, fun _ j _ k =>
    if j = k ∨ (j = 0 ∧ k = 2) then Fp61.one else Fp61.zero⟩

@[expose] def s : Packed 2 2 := fun _ _ => Fp61.one

@[expose] def q : Packed 2 2 := fun i j =>
  let a := Fp61.ofNat (fp61Mod / 2 - 7 - 30 * i.1.val - 14 * i.2.val)
  if j = 0 then Fp61.one else if j = 1 then a else
    (F).ringSub (BsgsSubringEngine.selector 16 (1,1) i) a

@[expose] def db : Slot 2 → Fin 2 → Fp61 := fun i l =>
  if i.1 = 0 then (if i.2 = l then Fp61.one else Fp61.zero)
  else Fp61.ofNat (if l = 0 then 3 else 2)

@[expose] def A : ModuleSisMatrix 2 2 2 :=
  ⟨fun i g b => if (i == g) == (b == 0) then 1 else 0⟩

@[expose] def P : Bounds := ⟨3,2,5,by decide,by decide,by decide⟩
@[expose] def Y : SignedColumns 2 2 := fun l g b => if l = b then -2 else if l = g then 1 else 2
@[expose] def sketch := build e A moduleRankSafe_witness P db
@[expose] def server := serve e A q db Y

/-- One true header, one first message, and two distinct allowed coins
with different signed openings at that message. -/
theorem two_transcript_witness :
    sketch.header = commit sketch.probe (columns db) ∧ Short sketch.params.database (columns db) ∧
    Short P.mask Y ∧ P.Valid 2 ∧ P.Valid 5 ∧ (2 : Nat) ≠ 5 ∧
    server.respond 2 0 1 1 ≠ server.respond 5 0 1 1 ∧ 2 * P.bound < fp61Mod / 2 ∧
    vpirPreDecryptRingVerify sketch q server.first 2 (server.respond 2) = true ∧
    vpirPreDecryptRingVerify sketch q server.first 5 (server.respond 5) = true := by
  have hd : Short P.database (columns db) := by unfold Short; decide
  have hy : Short P.mask Y := by unfold Short; decide
  have hc : P.Valid 2 := by unfold Bounds.Valid; decide
  have hc' : P.Valid 5 := by unfold Bounds.Valid; decide
  have complete := vpirPreDecrypt_complete e A moduleRankSafe_witness P db hd Y hy q
  exact ⟨rfl,hd,hy,hc,hc',by decide,by decide,by decide,complete 2 hc,complete 5 hc'⟩

/-- Adversarial cheating-server witness exercising the `.inr` Module-SIS extraction branch of
`vpirPreDecrypt_sound_or_sis_relation`: using a rank-safe (`r = 2`) colliding probe matrix
`A_coll` and a perturbed database `dbCheat` with `commit A_coll (columns dbCheat) = commit A_coll (columns db0)`
but `e.epochPir q dbCheat ≠ e.epochPir q db0`, both public coins `2` and `5` verify against
`db0`'s header, forcing extraction of a concrete nonzero short Module-SIS kernel solution
`delta db0 2 5 (cheat.respond 2) (cheat.respond 5) l` with strict half-modulus radius. -/
theorem cheating_server_sis_witness :
    let A_coll : ModuleSisMatrix 2 2 2 := ⟨fun _ _ b => if b == 0 then 1 else 0⟩
    let db0 : Slot 2 → Fin 2 → Fp61 := fun i l =>
      if i.1 = 0 ∧ i.2 = l then Fp61.one else Fp61.zero
    let dbCheat : Slot 2 → Fin 2 → Fp61 := fun i l =>
      if l = 0 ∧ i = (0, 1) then Fp61.one
      else if l = 0 ∧ i = (1, 1) then Fp61.neg Fp61.one
      else db0 i l
    let S_coll := build e A_coll moduleRankSafe_witness P db0
    let cheat := serve e A_coll q dbCheat Y
    S_coll.header = commit S_coll.probe (columns db0) ∧
    Short S_coll.params.database (columns db0) ∧
    cheat.first.resp ≠ e.epochPir q db0 ∧
    vpirPreDecryptRingVerify S_coll q cheat.first 2 (cheat.respond 2) = true ∧
    vpirPreDecryptRingVerify S_coll q cheat.first 5 (cheat.respond 5) = true ∧
    ∃ l, IsModuleSisKernelSol fp61Mod S_coll.probe (2 * S_coll.params.bound)
        (delta db0 2 5 (cheat.respond 2) (cheat.respond 5) l) ∧
      2 * vecInfNorm (delta db0 2 5 (cheat.respond 2) (cheat.respond 5) l) < fp61Mod := by
  intro A_coll db0 dbCheat S_coll cheat
  have hd0 : Short P.database (columns db0) := by unfold Short; decide
  have hdC : Short P.database (columns dbCheat) := by unfold Short; decide
  have hy : Short P.mask Y := by unfold Short; decide
  have hc2 : P.Valid 2 := by unfold Bounds.Valid; decide
  have hc5 : P.Valid 5 := by unfold Bounds.Valid; decide
  have hSameHeaderPt : ∀ l row k,
      commit A_coll (columns dbCheat) l row k = commit A_coll (columns db0) l row k := by
    decide
  have hSameHeader : commit A_coll (columns dbCheat) = commit A_coll (columns db0) := by
    funext l row k
    exact hSameHeaderPt l row k
  have hS : build e A_coll moduleRankSafe_witness P dbCheat = S_coll := by
    change VpirRingSketch.mk e A_coll moduleRankSafe_witness P (commit A_coll (columns dbCheat)) =
      VpirRingSketch.mk e A_coll moduleRankSafe_witness P (commit A_coll (columns db0))
    rw [hSameHeader]
  have hPass2 : vpirPreDecryptRingVerify S_coll q cheat.first 2 (cheat.respond 2) = true := by
    rw [← hS]
    exact vpirPreDecrypt_complete e A_coll moduleRankSafe_witness P dbCheat hdC Y hy q 2 hc2
  have hPass5 : vpirPreDecryptRingVerify S_coll q cheat.first 5 (cheat.respond 5) = true := by
    rw [← hS]
    exact vpirPreDecrypt_complete e A_coll moduleRankSafe_witness P dbCheat hdC Y hy q 5 hc5
  have hRespNe : cheat.first.resp ≠ e.epochPir q db0 := by
    intro hEq
    have hPt := congrArg (fun r => (r 0 (1, 1) 2).val) hEq
    exact (by decide : (e.epochPir q dbCheat 0 (1, 1) 2).val ≠ (e.epochPir q db0 0 (1, 1) 2).val) hPt
  have hExtract := vpirPreDecrypt_sound_or_sis_relation S_coll db0 rfl hd0 q cheat.first
    2 5 (cheat.respond 2) (cheat.respond 5) (by decide) hPass2 hPass5
  exact ⟨rfl, hd0, hRespNe, hPass2, hPass5, hExtract.resolve_left hRespNe⟩

end VpirRingSketch.Example

end Aurora.Protocol.Naming
end
