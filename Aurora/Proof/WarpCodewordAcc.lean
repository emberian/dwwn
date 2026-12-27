module
/-
Copyright (c) 2026. Released under the GNU Affero General Public License v3.0.
-/
public import Aurora.Proof.ArbitraryVkTreePcd
public import Aurora.Exec.CircuitInstance
public import Aurora.Exec.WhirSampling384
public import Aurora.Exec.WhirRepair384
public import Aurora.Exec.CircuitLog
public import Aurora.Exec.CircuitField
public import Aurora.Exec.CircuitWholeViewZk

/-!
# Single-prover folding on the shifted Reed–Solomon domain

The carried table is in Boolean order. Its single cached column is the
additive RS encoding. Each fold reads the two cached columns once and
commits to their pointwise linear combination. The prover never allocates
a second mask column. Boundary and holography checks run on the host.

The two incoming MLE points need not coincide. Bind both cross evaluations
before the combiner, then reduce the two inherited claims and a DEEP sample
to one MLE via compressed quadratic sumcheck. The shift test opens all
three single-column commitments at the very same verifier-derived rows.

The final decider checks the entire commitment. For intermediate
extraction a relaxed decider additionally accepts a sufficiently large
agreement set in the frozen oracle log. Neither theorem assumes
independence of deterministic Fiat–Shamir coins.
-/

set_option autoImplicit false
set_option backward.match.sparseCases false
public section
namespace Aurora.Proof.RecursiveJoinBook

open Aurora.Prelude Aurora.Exec Aurora.Exec.FieldsSoA Aurora.Exec.KeccakDuplexMerkle
open Aurora.Exec.Scaled (Tab W Payload Weights Rounds mle limbs digest)
open Aurora.Proof.FoldCore Aurora.Proof.ArbitraryVkTreePcd
open Aurora.Exec.JaggedOpening (natWords)
open Aurora.Proof.VirtualSpartanMosaic (ramSlotWords)
open Aurora.Exec.Circuit384 (PreChallenge384 gf192_cancel)

structure WarpGeometry where
  n : Nat
  rate : Nat
  redundant : 0 < rate
  queries : Nat
  kMax : Nat
  pos : 0 < n
  cap : n + rate ≤ 63
  nonempty : 0 < queries
  fits : queries ≤ 2^(n + rate)

structure WarpAccX (nu : Nat) where
  rt : Digest384
  r : List W
  v : W
  ramBoundary : List RamSlotVal
  inputsDigest : Hash256
  pending : PendingVkClaims W nu

/-- The cache invariant is erased at runtime. Only the single RS column
and its source table are live. -/
structure WarpAccW (g : WarpGeometry) where
  f : Tab
  code : Tab
  encoded : ∀ i < 2^(g.n + g.rate), code i = mle (Scaled384.cosetPoint g.n g.rate i) f

structure WarpCodewordAcc (g : WarpGeometry) (nu : Nat) where
  x : WarpAccX nu
  w : WarpAccW g

variable {g : WarpGeometry} {nu : Nat}

namespace Warp

private abbrev C := gf192RingModel

@[inline, expose] def line (a b t : W) : W := gf192AddExec a (gf192MulExec b t)

@[expose] def foldTab (a b : Tab) (t : W) : Tab :=
  fun i => line (a i) (b i) t

theorem fold_mle (a b : Tab) (t : W) (r : List W) :
    mle r (foldTab a b t) = line (mle r a) (mle r b) t := by
  have eq : foldTab a b t = Scaled.weighted [gf192One,t] [a,b] := by
    funext i
    change C.add (a i) (C.mul (b i) t) =
      C.add (C.mul C.one (a i)) (C.add (C.mul t (b i)) C.zero)
    rw [C.one_mul, C.add_zero, C.mul_comm t]
  rw [eq, Scaled.mle_weighted]
  change C.add (C.mul C.one (mle r a)) (C.add (C.mul t (mle r b)) C.zero) =
    C.add (mle r a) (C.mul (mle r b) t)
  rw [C.one_mul, C.add_zero, C.mul_comm t]

@[expose] def encode (g : WarpGeometry) (f : Tab) : WarpAccW g :=
  let col := (Scaled.Lch.cosetPlan g.n g.rate).column f
  ⟨f,col.read,fun i hi => Scaled.encode_eq g.n (g.rate+1) f _
    (Scaled384.coset_index _ _ i hi).2⟩

@[expose] def combine (a b : WarpAccW g) (t : W) : WarpAccW g :=
  ⟨(Scaled.materialize (2^g.n) (foldTab a.f b.f t)).read,
    (Scaled.materialize (2^(g.n+g.rate)) (foldTab a.code b.code t)).read, by
      intro i hi
      rw [Scaled.materialize_eq, Scaled.materialize_eq, fold_mle]
      unfold foldTab
      rw [a.encoded i hi, b.encoded i hi]⟩

theorem combine_f (a b : WarpAccW g) (t : W) :
    (combine a b t).f = foldTab a.f b.f t := Scaled.materialize_eq _ _

theorem combine_code (a b : WarpAccW g) (t : W) :
    (combine a b t).code = foldTab a.code b.code t := Scaled.materialize_eq _ _

/-- In-range row reads never perform an FFT at an internal step. -/
@[expose] def cached (w : WarpAccW g) : Scaled384.Oracle :=
  let row := fun i => if i < 2^(g.n+g.rate) then [[w.code i]]
    else (Scaled384.oracle 0 g.n g.rate [w.f]).row i
  ⟨row,fun _ => default,buildFlatMerkle384
    (Scaled384.rowLeavesSalted (g.n+g.rate) (fun _ => default) row)⟩

theorem cached_eq (w : WarpAccW g) :
    cached w = Scaled384.oracle 0 g.n g.rate [w.f] := by
  have rows : (cached w).row = (Scaled384.oracle 0 g.n g.rate [w.f]).row := by
    funext i
    by_cases hi : i < 2^(g.n+g.rate)
    · change (if i < 2^(g.n+g.rate) then [[w.code i]] else _) = _
      rw [ite_eq_left hi, w.encoded i hi]
      have e : (encode g w.f).code i = mle (Scaled384.cosetPoint g.n g.rate i) w.f :=
        (encode g w.f).encoded i hi
      rw [← e]
      simp only [encode, Scaled384.oracle, Scaled384.oracleSalted, Scaled.slices,
        Nat.pow_zero, show List.range 1 = [0] from rfl, List.map_cons, List.map_nil, Nat.one_mul, Nat.add_zero]
    · exact ite_eq_right hi
  exact congrArg (fun row => Scaled384.Oracle.mk row (fun _ => default)
    (buildFlatMerkle384 (Scaled384.rowLeavesSalted (g.n+g.rate) (fun _ => default) row))) rows

@[expose] def shape (g : WarpGeometry) (x : WarpAccX nu) : Bool :=
  Scaled.fits g.n x.r && StrictlySortedRamSlots x.ramBoundary &&
    decide (x.pending.length ≤ g.kMax) &&
    decide ((x.pending.map fun c => c.vk).Nodup)

@[expose] def frame (x : WarpAccX nu) : List UInt64 :=
  CircuitFS.words x.rt ++ natWords x.r.length ++ x.r.flatMap limbs ++ limbs x.v ++
    natWords x.ramBoundary.length ++
    x.ramBoundary.flatMap ramSlotWords ++
    digest x.inputsDigest ++ natWords x.pending.length ++ x.pending.flatMap holoClaimWords

structure Cross where
  rightAtLeft : W
  leftAtRight : W

@[expose] def seed (g : WarpGeometry) (a b : WarpAccX nu) (x : Cross) : Digest384 :=
  let s := CircuitFS.step default 0x57525030
    ([g.n.toUInt64,g.rate.toUInt64,g.queries.toUInt64] ++ natWords g.kMax ++ natWords nu)
  let s := CircuitFS.step s 0x57525031 (frame a)
  let s := CircuitFS.step s 0x57525032 (frame b)
  CircuitFS.step s 0x57525033 (limbs x.rightAtLeft ++ limbs x.leftAtRight)

@[expose] def deep (g : WarpGeometry) (s rt : Digest384) : List W :=
  Scaled.deepPoint g.n (Scaled384.outside (Scaled384.draw s rt))

structure Batch where
  seed : Digest384
  terms : Weights
  target : W

@[expose] def terms (g : WarpGeometry) (a b : WarpAccX nu) (s rt : Digest384)
    (beta gamma : W) : Weights :=
  [(gf192One,a.r),(beta,b.r),(gamma,deep g s rt)]

@[expose] def batchSeed (s rt : Digest384) (ood : W) : Digest384 :=
  CircuitFS.step (Scaled384.querySeed s rt ood) 0x57525034 []

@[expose] def makeBatch (g : WarpGeometry) (a b : WarpAccX nu) (x : Cross)
    (s rt : Digest384) (ood : W) : Batch :=
  let alpha := CircuitFS.sample s
  let betaSeed := batchSeed s rt ood
  let beta := CircuitFS.sample betaSeed
  let endSeed := CircuitFS.step betaSeed 0x57525035 []
  let gamma := CircuitFS.sample endSeed
  let l := line a.v x.rightAtLeft alpha
  let r := line x.leftAtRight b.v alpha
  ⟨endSeed,terms g a b s rt beta gamma,line (line l r beta) ood gamma⟩

theorem terms_eval (g : WarpGeometry) (a b : WarpAccX nu) (s rt : Digest384)
    (beta gamma : W) (f : Tab) :
    Scaled.total (terms g a b s rt beta gamma) f =
      line (line (mle a.r f) (mle b.r f) beta) (mle (deep g s rt) f) gamma := by
  change C.add (C.mul C.one (mle a.r f)) (C.add (C.mul beta (mle b.r f))
      (C.add (C.mul gamma (mle (deep g s rt) f)) C.zero)) =
    C.add (C.add (mle a.r f) (C.mul (mle b.r f) beta)) (C.mul (mle (deep g s rt) f) gamma)
  rw [C.one_mul, C.add_zero, C.mul_comm beta, C.mul_comm gamma, C.add_assoc]

theorem terms_length (g : WarpGeometry) (a b : WarpAccX nu) (s rt : Digest384)
    (beta gamma : W) (ha : a.r.length = g.n) (hb : b.r.length = g.n) :
    ∀ z ∈ terms g a b s rt beta gamma, z.2.length = g.n := by
  simp only [terms, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
    ha, hb, deep, Scaled.deepPoint_length, and_self]

@[expose] def atRow (p : Payload) := Scaled.answer [gf192One] [] p

@[expose] def shifts (t : W) : List Payload → List Payload → List Payload → Bool
  | [], [], [] => true
  | l::ls, r::rs, z::zs =>
    decide (atRow z = line (atRow l) (atRow r) t) && shifts t ls rs zs
  | _, _, _ => false

@[expose] def openAt (g : WarpGeometry) (s rt : Digest384) (ood : W) :=
  Scaled384.indices g.n g.rate g.queries s rt ood

@[expose] def jobsSeed (s rt : Digest384) (ood : W) : Digest384 :=
  CircuitFS.step (Scaled384.querySeed s rt ood) 0x57525036 []

@[expose] def buildX (rt : Digest384) (r : List W) (v : W) (ram : List RamSlotVal)
    (a b : WarpAccX nu) (p : PendingVkClaims W nu) : WarpAccX nu :=
  ⟨rt,r,v,ram,keccakCompress256 a.inputsDigest b.inputsDigest,p⟩

@[expose] def honestCross (a b : WarpCodewordAcc g nu) : Cross :=
  ⟨mle a.x.r b.w.f, mle b.x.r a.w.f⟩

end Warp

structure WarpFoldProof where
  cross : Warp.Cross
  rt : Digest384
  ood : W
  rounds : Rounds
  v : W
  left : Scaled384.Opening
  right : Scaled384.Opening
  parent : Scaled384.Opening
  ms : Receipt W

open Warp

@[expose] def decideWarpAcc (reg : Registry nu) (a : WarpCodewordAcc g nu) : Bool :=
  shape g a.x && digest384Eq a.x.rt (cached a.w).tree.root &&
    decide (a.x.v = mle a.x.r a.w.f) && a.x.pending.all (discharge reg)

@[expose] def proveWarpFold (reg : Registry nu) (a b : WarpCodewordAcc g nu) :
    Option (WarpCodewordAcc g nu × WarpFoldProof) :=
  (mergeSparseRamSlots a.x.ramBoundary b.x.ramBoundary).map fun ram =>
    let x := honestCross a b
    let s := seed g a.x b.x x
    let w := combine a.w b.w (CircuitFS.sample s)
    let o := cached w
    let rt := o.tree.root
    let ood := mle (deep g s rt) w.f
    let batch := makeBatch g a.x b.x x s rt ood
    let out := Scaled384.runSCFolded g.n g.n batch.seed batch.terms w.f
    let r := (out.1.scanl Scaled384.scNext batch.seed).tail.map CircuitFS.sample
    let qs := openAt g s rt ood
    let jobs := proposeJobsFS384 reg [] (jobsSeed s rt ood) (align a.x.pending b.x.pending)
    (⟨buildX rt r (out.2 0) ram a.x b.x jobs.pending,w⟩,
     ⟨x,rt,ood,out.1,out.2 0,Scaled384.reveal (cached a.w) qs,
      Scaled384.reveal (cached b.w) qs,Scaled384.reveal o qs,jobs.messages⟩)

/-- No tables, FFT, registry, query addresses or asserted coins on the input.
The return value contains only the derived public instance and local merge log. -/
@[expose] def verifyWarpFoldStep (g : WarpGeometry) (a b : WarpAccX nu) (p : WarpFoldProof) :
    Option (WarpAccX nu × List (Merge W nu)) :=
  if shape g a && shape g b then
    let s := seed g a b p.cross
    let is := openAt g s p.rt p.ood
    let auth := Scaled384.authentic 0 (g.n+g.rate) 1
    if auth a.rt is p.left && auth b.rt is p.right && auth p.rt is p.parent &&
        shifts (CircuitFS.sample s) p.left.rows p.right.rows p.parent.rows then
      let u := makeBatch g a b p.cross s p.rt p.ood
      (Scaled384.replaySC g.n u.seed u.terms u.target p.rounds).bind fun (_,terms',target',r) =>
        if target' = Scaled.total terms' (fun _ => p.v) then
          (mergeSparseRamSlots a.ramBoundary b.ramBoundary).bind fun ram =>
            (checkJobsFS384 [] (jobsSeed s p.rt p.ood) (align a.pending b.pending) p.ms).bind fun h =>
              let x := buildX p.rt r p.v ram a b h.pending
              if h.rest.isEmpty && shape g x then some (x,h.events) else none
        else none
    else none
  else none

namespace Warp

theorem shape_spec (g : WarpGeometry) (x : WarpAccX nu) :
    shape g x = true ↔
      ((x.r.length = g.n ∧ StrictlySortedRamSlots x.ramBoundary = true) ∧
        x.pending.length ≤ g.kMax) ∧ (x.pending.map fun c => c.vk).Nodup := by
  simp only [shape, Bool.and_eq_true, Scaled.fits_iff, decide_eq_true_eq]

theorem decide_spec (reg : Registry nu) (a : WarpCodewordAcc g nu) :
    decideWarpAcc reg a = true ↔
      ((shape g a.x = true ∧ a.x.rt = (cached a.w).tree.root) ∧
        a.x.v = mle a.x.r a.w.f) ∧ AllValid reg a.x.pending := by
  simp only [decideWarpAcc, Bool.and_eq_true, digest384Eq_eq_true_iff,
    decide_eq_true_eq, List.all_eq_true, discharge_iff]
  rfl

theorem queries_in_range (g : WarpGeometry) (s rt : Digest384) (v : W) :
    ∀ i ∈ openAt g s rt v, i < 2^(g.n+g.rate) := by
  have h := Scaled384.indices_ordered_le g.nonempty g.fits s rt v
  suffices ∀ (xs : List Nat) (lo : Nat), Steiner384.ordered (2^(g.n+g.rate)) lo xs = true →
      ∀ i ∈ xs, i < 2^(g.n+g.rate) from this _ _ h
  intro xs
  induction xs with
  | nil => simp
  | cons i xs ih =>
    intro lo ord
    simp only [Steiner384.ordered, Bool.and_eq_true, decide_eq_true_eq] at ord
    exact List.forall_mem_cons.mpr ⟨ord.1.2,ih _ ord.2⟩

theorem authentic_cached (w : WarpAccW g) (s rt : Digest384) (v : W) :
    Scaled384.authentic 0 (g.n+g.rate) 1 (cached w).tree.root (openAt g s rt v)
      (Scaled384.reveal (cached w) (openAt g s rt v)) = true := by
  rw [cached_eq]
  exact Scaled384.authentic_reveal 0 g.n g.rate [w.f] (openAt g s rt v)
    (Nat.le_trans g.cap (by decide)) (by rw [openAt, Scaled384.indices_length]; exact g.nonempty)
    (Scaled384.indices_ordered_le g.nonempty g.fits s rt v)

theorem row_eval (w : WarpAccW g) (i : Nat) (hi : i < 2^(g.n+g.rate)) :
    atRow ((cached w).row i) = mle (Scaled384.cosetPoint g.n g.rate i) w.f := by
  rw [cached_eq, atRow, Scaled384.answer_eq 0 g.n g.rate _ _ [w.f] rfl _ hi,
    Scaled.weighted_one]
  rfl

theorem shifts_ok (a b : WarpAccW g) (t : W) (is : List Nat)
    (fit : ∀ i ∈ is, i < 2^(g.n+g.rate)) :
    shifts t (is.map (cached a).row) (is.map (cached b).row)
      (is.map (cached (combine a b t)).row) = true := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    have hi := fit i (.head _)
    rw [List.map_cons, List.map_cons, List.map_cons, shifts, Bool.and_eq_true, decide_eq_true_eq,
      row_eval _ i hi, row_eval _ i hi, row_eval _ i hi, combine_f, fold_mle]
    exact ⟨rfl, ih (fun j hj => fit j (.tail _ hj))⟩

theorem terminal (ws : Weights) (f : Tab) (v : W)
    (short : ∀ t ∈ ws, t.2.length = 0) (value : v = f 0) :
    Scaled.total ws f = Scaled.total ws (fun _ => v) := by
  induction ws with
  | nil => rfl
  | cons t ts ih =>
    obtain ⟨c,x⟩ := t
    have e : x = [] := List.eq_nil_of_length_eq_zero (short _ (.head _))
    rw [Scaled.total, Scaled.total, e, Scaled.mle, Scaled.mle, value,
      ih (fun t ht => short t (.tail _ ht)), value]

theorem constant_at (rs : List W) (f : Tab) :
    (rs.foldl (fun g x => Scaled.bind x g) f) 0 = mle rs f := by
  simpa only [List.append_nil, Scaled.mle] using Scaled.mle_fold rs [] f

@[expose] def honestJobSeed (a b : WarpCodewordAcc g nu) :=
  let s := seed g a.x b.x (honestCross a b)
  let w := combine a.w b.w (CircuitFS.sample s)
  let rt := (cached w).tree.root
  jobsSeed s rt (mle (deep g s rt) w.f)

end Warp

set_option maxHeartbeats 1800000 in
/-- The RAM handoff must exist, the union must fit the public key budget,
and each actual holographic transcript must have nonzero terminal weight.
No hypothesis identifies the two input evaluation points. -/
theorem proveWarpFold_complete (reg : Registry nu) (a b : WarpCodewordAcc g nu)
    (va : decideWarpAcc reg a = true) (vb : decideWarpAcc reg b = true)
    (ram : List RamSlotVal) (handoff : mergeSparseRamSlots a.x.ramBoundary b.x.ramBoundary = some ram)
    (fits : (align a.x.pending b.x.pending).length ≤ g.kMax)
    (nz : (proposeJobsFS384 reg [] (honestJobSeed a b)
      (align a.x.pending b.x.pending)).nonzero = true) :
    ∃ z p es, proveWarpFold reg a b = some (z,p) ∧
      verifyWarpFoldStep g a.x b.x p = some (z.x,es) ∧ decideWarpAcc reg z = true := by
  obtain ⟨⟨⟨sa,ra⟩,ea⟩,pa⟩ := (decide_spec reg a).mp va
  obtain ⟨⟨⟨sb,rb⟩,eb⟩,pb⟩ := (decide_spec reg b).mp vb
  obtain ⟨⟨⟨la,oa⟩,_⟩,ka⟩ := (shape_spec g a.x).mp sa
  obtain ⟨⟨⟨lb,ob⟩,_⟩,kb⟩ := (shape_spec g b.x).mp sb
  let x := honestCross a b
  let s := seed g a.x b.x x
  let w := combine a.w b.w (CircuitFS.sample s)
  let rt := (cached w).tree.root
  let ood := mle (deep g s rt) w.f
  let u := makeBatch g a.x b.x x s rt ood
  let out := Scaled384.runSCFolded g.n g.n u.seed u.terms w.f
  let is := openAt g s rt ood
  let js := align a.x.pending b.x.pending
  let jobs := proposeJobsFS384 reg [] (jobsSeed s rt ood) js
  have actual : u.target = Scaled.total u.terms w.f := by
    dsimp only [u, makeBatch]
    rw [terms_eval, ea, eb]
    change _ = line (line (mle a.x.r w.f) (mle b.x.r w.f) _) ood _
    have hw : w.f = foldTab a.w.f b.w.f (CircuitFS.sample s) := combine_f _ _ _
    rw [hw, fold_mle, fold_mle]
    rfl
  obtain ⟨s',ws,rs,len,fold,run⟩ :=
    Scaled384.replaySC_runSCFolded g.n g.n u.seed u.terms w.f
  rw [← actual] at run
  have eq := (Scaled384.replaySC_trace run).2.2
  have len' := Scaled384.replaySC_lengths (terms_length g a.x b.x s rt _ _ la lb) run
  rw [Nat.sub_self] at len'
  have endEq := terminal ws out.2 (out.2 0) len' rfl
  have eval : out.2 0 = mle rs w.f := by rw [← constant_at, ← fold]
  obtain ⟨valid,es,_,ran⟩ := checkJobsFS384_complete reg [] (jobsSeed s rt ood) js []
    (align_match _ _) ((align_all _ _ _).mpr ⟨pa,pb⟩) nz
  rw [List.append_nil] at ran
  have keys := (checkJobsFS384_spec reg [] (jobsSeed s rt ood) js _ _
    ran).1
  have nkeys := congrArg List.length keys
  rw [List.length_map, List.length_map] at nkeys
  let z : WarpCodewordAcc g nu := ⟨buildX rt rs (out.2 0) ram a.x b.x jobs.pending,w⟩
  let proof : WarpFoldProof := ⟨x,rt,ood,out.1,out.2 0,Scaled384.reveal (cached a.w) is,
    Scaled384.reveal (cached b.w) is,Scaled384.reveal (cached w) is,jobs.messages⟩
  have sz : shape g z.x = true := (shape_spec g z.x).mpr
    ⟨⟨⟨len,mergeSparseRamSlots_preserves_strictSort _ _ _ oa ob handoff⟩,
      Nat.le_trans (Nat.le_of_eq nkeys) fits⟩, keys.symm ▸ align_keys _ _ ka kb⟩
  refine ⟨z,proof,es,?_,?_,(decide_spec reg z).mpr ⟨⟨⟨sz,rfl⟩,eval⟩,valid⟩⟩
  · rw [proveWarpFold, handoff, Option.map_some]
    dsimp only [z]
    rw [eq]
  · have ha := authentic_cached a.w s rt ood
    have hb := authentic_cached b.w s rt ood
    rw [← ra] at ha
    rw [← rb] at hb
    have hc := authentic_cached w s rt ood
    have shift : shifts (CircuitFS.sample s) proof.left.rows proof.right.rows proof.parent.rows = true :=
      shifts_ok a.w b.w _ _ (queries_in_range _ _ _ _)
    rw [verifyWarpFoldStep, sa, sb, Bool.and_self, ite_eq_left rfl]
    dsimp only [proof, x, s, is, rt, u, w, ood, out, jobs, js] at ha hb hc shift run ran endEq ⊢
    rw [ha, hb, hc, shift, Bool.and_self, Bool.and_self, Bool.and_self, ite_eq_left rfl,
      run, Option.bind_some, ite_eq_left endEq, handoff, Option.bind_some, ran, Option.bind_some]
    change (if ([] : Receipt W).isEmpty && shape g z.x then some (z.x,es) else none) = _
    rw [sz]
    rfl

namespace Warp

/-- A wrong affine identity becoming true at this particular combiner. -/
@[expose] def hit (u v x y t : W) : Bool :=
  decide ((u,v) ≠ (x,y) ∧ line u v t = line x y t)

theorem two_lines (u v x y t t' : W) (ne : t ≠ t')
    (one : line u v t = line x y t) (two : line u v t' = line x y t') :
    (u,v) = (x,y) := by
  have h : (fun r => line u v r) = (fun r => line x y r) := by
    apply Classical.byContradiction
    intro bad
    have bound := JaggedRound.agreement_le gf192RingModel gf192_cancel (d := 1)
      (p := fun r => line u v r) (q := fun r => line x y r)
      ⟨u,fun _ => v,fun _ _ => rfl,fun _ => rfl⟩
      ⟨x,fun _ => y,fun _ _ => rfl,fun _ => rfl⟩ bad [t,t'] (by simp [ne])
      (by simp [one,two])
    exact absurd bound (show ¬2 ≤ 1 by decide)
  have a : C.add u (C.mul v C.zero) = C.add x (C.mul y C.zero) := congrFun h C.zero
  have b : C.add u (C.mul v C.one) = C.add x (C.mul y C.one) := congrFun h C.one
  rw [C.mul_zero, C.mul_zero, C.add_zero, C.add_zero] at a
  rw [C.mul_one, C.mul_one, a] at b
  have e := congrArg (C.add (C.neg x)) b
  rw [← C.add_assoc, ← C.add_assoc, C.add_left_neg, C.zero_add, C.zero_add] at e
  rw [a,e]

/-- At most one of any duplicate-free pool of potential challenges. -/
theorem hit_count (u v x y : W) (pool : List W) (nd : pool.Nodup) :
    (pool.filter (hit u v x y)).length ≤ 1 := by
  have aux (xs : List W) (distinct : xs.Nodup) (all : ∀ t ∈ xs, hit u v x y t = true) :
      xs.length ≤ 1 := by
    cases xs with
    | nil => decide
    | cons t ts =>
      cases ts with
      | nil => exact Nat.le_refl 1
      | cons t' ts =>
        have one := of_decide_eq_true (all t (.head _))
        have two := of_decide_eq_true (all t' (.tail _ (.head _)))
        exact False.elim (one.1 (two_lines u v x y t t'
          (fun e => (List.nodup_cons.mp distinct).1 (by rw [e]; exact .head _)) one.2 two.2))
  exact aux _ (nd.filter _) fun _ h => (List.mem_filter.mp h).2

private theorem line_clean {u v x y t : W} (clean : hit u v x y t = false)
    (eq : line u v t = line x y t) : u = x ∧ v = y := by
  rw [hit, decide_eq_false_iff_not] at clean
  exact Prod.mk.inj (Decidable.byContradiction fun bad => clean ⟨bad,eq⟩)

/-- Collision disjuncts only concern concrete witnesses and openings at
the transcript's indices. -/
@[expose] def Collision (w : WarpAccW g) (is : List Nat) (o : Scaled384.Opening) : Prop :=
  ∃ i r, (i,r) ∈ is.zip o.rows ∧
    let ref := Scaled384.oracle 0 g.n g.rate [w.f]
    (∃ salt ∈ o.salts,
      (Scaled384.limbsDigest salt ++ (r.flatMap fun u => u.flatMap limbs)) ≠
        (Scaled384.limbsDigest (ref.salt i) ++ ((ref.row i).flatMap fun u => u.flatMap limbs)) ∧
      Scaled384.rowHashSalted salt r = Scaled384.rowHashSalted (ref.salt i) (ref.row i)) ∨
    CollisionBetween keccakCompress384 ref.tree.calls
      (steiner384Calls keccakCompress384 ref.tree.root (Scaled384.leafDigests o) o.path)

private theorem read_auth (w : WarpAccW g) (is : List Nat) (o : Scaled384.Opening)
    (ok : Scaled384.authentic 0 (g.n+g.rate) 1 (cached w).tree.root is o = true)
    (clean : ¬ Collision w is o) :
    o.rows.length = is.length ∧
      ∀ i r, (i,r) ∈ is.zip o.rows → atRow r = mle (Scaled384.cosetPoint g.n g.rate i) w.f := by
  rw [cached_eq] at ok
  have len := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp ok).1).1).1
  refine ⟨(Scaled.fits_iff _ _).mp len,?_⟩
  intro i r mem
  have same := (Scaled384.authentic_answer 0 g.n g.rate [gf192One] [] [w.f] rfl
    is o ok i r mem).resolve_right (fun h => clean ⟨i,r,mem,h⟩)
  rw [Scaled.weighted_one] at same
  exact same

@[expose] def agrees (a b z : WarpAccW g) (t : W) (i : Nat) : Bool :=
  decide (z.code i = line (a.code i) (b.code i) t)

private theorem rows_agree (t : W) (is : List Nat) (ls rs zs : List Payload)
    (ok : shifts t ls rs zs = true) (len : ls.length = is.length) :
    ∀ i ∈ is, ∃ x y u, (i,x) ∈ is.zip ls ∧ (i,y) ∈ is.zip rs ∧ (i,u) ∈ is.zip zs ∧
      atRow u = line (atRow x) (atRow y) t := by
  induction is generalizing ls rs zs with
  | nil => simp
  | cons i is ih =>
    cases ls with
    | nil => cases len
    | cons x xs =>
      cases rs with
      | nil => cases ok
      | cons y ys =>
        cases zs with
        | nil => cases ok
        | cons q qs =>
          rw [shifts, Bool.and_eq_true, decide_eq_true_eq] at ok
          refine List.forall_mem_cons.mpr ⟨⟨x,y,q,.head _,.head _,.head _,ok.1⟩,?_⟩
          intro j hj
          obtain ⟨l,r,z,hl,hr,hz,eq⟩ := ih xs ys qs ok.2 (Nat.succ.inj len) j hj
          exact ⟨l,r,z,.tail _ hl,.tail _ hr,.tail _ hz,eq⟩

/-- The sample hit a set of agreements, yet some code coordinate differs. -/
@[expose] def ShiftMiss (a b z : WarpAccW g) (t : W) (is : List Nat) : Prop :=
  (∀ i ∈ is, agrees a b z t i = true) ∧ ∃ i < 2^(g.n+g.rate), agrees a b z t i = false

/-- For independent uniform words and agreement at most 5/8 this is
the explicit additional shift charge, separate from field cancellations. -/
theorem shift_charge (g : WarpGeometry) (hits : Nat → Bool) (k : Nat)
    (small : ((List.range (2^(g.n+g.rate))).filter hits).length * 8 ≤
      5 * 2^(g.n+g.rate)) :
    let raw := Scaled384.rawTapes (2^64) (Scaled384.queryBlock g.n g.rate k)
      (Scaled384.queryLog g.n g.rate k) 0
    (raw.filter (Scaled384.allHits hits)).length * 8^(2^k) ≤
      5^(2^k) * raw.length :=
  Scaled384.word_agreement_bound g.n g.rate k (Nat.le_trans g.cap (by decide)) _ small

private theorem fold_equal (a b z : WarpAccW g) (t : W)
    (agree : ∀ i < 2^g.n, agrees a b z t i = true) :
    ∀ i < 2^g.n, z.f i = foldTab a.f b.f t i := by
  have block (j : Nat) (hj : j < 2^g.n) :
      z.code (j+2^g.n*0) = mle (Scaled384.cosetPoint g.n g.rate (j+2^g.n*0)) (foldTab a.f b.f t) := by
    have fit := Nat.lt_of_lt_of_le hj (Nat.pow_le_pow_right (by decide : 0 < 2)
      (Nat.le_add_right g.n g.rate))
    rw [Nat.mul_zero, Nat.add_zero, fold_mle, ← a.encoded j fit, ← b.encoded j fit]
    exact of_decide_eq_true (agree j hj)
  intro i hi
  have exactZ := Scaled384.inverseCoset_of_agreement g.n g.rate 0 z.code z.f (by
    intro j hj
    rw [Nat.mul_zero, Nat.add_zero]
    exact z.encoded j (Nat.lt_of_lt_of_le hj (Nat.pow_le_pow_right (by decide)
      (Nat.le_add_right g.n g.rate)))) i hi
  exact exactZ.symm.trans (Scaled384.inverseCoset_of_agreement _ _ _ _ _ block i hi)

/-- Across a fixed pair of received words and a fixed pair of reference
words the union of accidental equalities costs at most one coin per row.
For a full-field draw the fraction is at most N_code / 2^192. -/
theorem row_hit_count (a b c d : Tab) (is : List Nat) (pool : List W) (nd : pool.Nodup) :
    (pool.filter fun t => is.any (fun i => hit (a i) (b i) (c i) (d i) t)).length ≤ is.length := by
  induction is with
  | nil => simp
  | cons i is ih =>
    let first := hit (a i) (b i) (c i) (d i)
    let rest := fun t => is.any (fun j => hit (a j) (b j) (c j) (d j) t)
    have union (xs : List W) : (xs.filter fun t => first t || rest t).length ≤
        (xs.filter first).length + (xs.filter rest).length := by
      induction xs with
      | nil => simp
      | cons x xs h =>
        cases f : first x <;> cases r : rest x <;>
          simp only [List.filter_cons, f,r,Bool.or_true,Bool.false_or,Bool.true_or,
            Bool.false_eq_true,↓reduceIte,List.length_cons] <;> omega
    simp only [List.any_cons, List.length_cons]
    exact Nat.le_trans (union pool) (by
      rw [Nat.add_comm is.length]
      exact Nat.add_le_add (hit_count _ _ _ _ pool nd) ih)

@[expose] def evalHit (a b z : WarpCodewordAcc g nu) (p : WarpFoldProof) : Bool :=
  let s := seed g a.x b.x p.cross
  let t := CircuitFS.sample s
  let betaSeed := batchSeed s p.rt p.ood
  let beta := CircuitFS.sample betaSeed
  let gamma := CircuitFS.sample (CircuitFS.step betaSeed 0x57525035 [])
  let l := line a.x.v p.cross.rightAtLeft t
  let r := line p.cross.leftAtRight b.x.v t
  let u := mle a.x.r z.w.f
  let v := mle b.x.r z.w.f
  hit a.x.v p.cross.rightAtLeft (mle a.x.r a.w.f) (mle a.x.r b.w.f) t ||
  hit p.cross.leftAtRight b.x.v (mle b.x.r a.w.f) (mle b.x.r b.w.f) t ||
  hit l r u v beta ||
  hit (line l r beta) p.ood (line u v beta) (mle (deep g s p.rt) z.w.f) gamma

private theorem recover_claims (a b z : WarpCodewordAcc g nu) (p : WarpFoldProof)
    (la : a.x.r.length = g.n) (lb : b.x.r.length = g.n)
    (clean : evalHit a b z p = false)
    (fold : ∀ i < 2^g.n, z.w.f i =
      foldTab a.w.f b.w.f (CircuitFS.sample (seed g a.x b.x p.cross)) i)
    (ok : let s := seed g a.x b.x p.cross
          let u := makeBatch g a.x b.x p.cross s p.rt p.ood
          u.target = Scaled.total u.terms z.w.f) :
    a.x.v = mle a.x.r a.w.f ∧ b.x.v = mle b.x.r b.w.f := by
  simp only [evalHit, Bool.or_eq_false_iff] at clean
  dsimp only [makeBatch] at ok
  rw [terms_eval] at ok
  obtain ⟨both,_⟩ := line_clean clean.2 ok
  obtain ⟨one,two⟩ := line_clean clean.1.2 both
  rw [Scaled.mle_congr a.x.r z.w.f
      (foldTab a.w.f b.w.f (CircuitFS.sample (seed g a.x b.x p.cross)))
      (by rw [la]; exact fold), fold_mle] at one
  rw [Scaled.mle_congr b.x.r z.w.f
      (foldTab a.w.f b.w.f (CircuitFS.sample (seed g a.x b.x p.cross)))
      (by rw [lb]; exact fold), fold_mle] at two
  exact ⟨(line_clean clean.1.1.1 one).1, (line_clean clean.1.1.2 two).2⟩

/-- Scalar values from the frozen pre-challenge Merkle transcript.
Malformed rows and absent preimages are erasures. -/
@[expose] def symbols (g : WarpGeometry) (log : PreChallenge384) (rt : Digest384) :
    Array (Option W) :=
  (log.snapshot rt (g.n+g.rate)).map fun row => match row with
    | some [[x]] => some x
    | _ => none

/-- Construction 9.5 uses the common restriction of both input words to
positions where their linear combination agrees with the decided word. -/
@[expose] def common (a b : Array (Option W)) (z : WarpAccW g) (t : W) (i : Nat) : Bool :=
    match a.getD i none, b.getD i none with
    | some x, some y => decide (line x y t = z.code i)
    | _, _ => false

@[expose] def agreementSet (a b : Array (Option W)) (z : WarpAccW g) (t : W) : List Nat :=
  (List.range (2^(g.n+g.rate))).filter (common a b z t)

@[expose] def raw (xs : Array (Option W)) : Tab :=
  fun i => (xs.getD i none).getD gf192Zero

open Aurora.Exec.Circuit384.CosetPad (codeCoeffs codeCoeffs_length shiftedPoint
  shiftedPoint_injective shifted_codeword cosetBlock_exact decodeErasures decodeErasures_exact
  evalPoly_unique_of_nodup) in
/-- An intact aligned block goes straight to the inverse additive transform.
Otherwise erasure-decode from the first `2^n` surviving positions, wherever
they lie in the coset (WARP Construction 9.5, step 3). -/
@[expose] def recover (g : WarpGeometry) (a : Array (Option W)) (is : List Nat) : WarpAccW g :=
  let k := 2^g.n
  let selected := is.take k
  encode g <| if selected = List.range k then
      (Scaled384.inverseCosetBuffer g.n g.rate 0 (raw a)).read
    else (decodeErasures g.n g.rate (selected.map fun i => (shiftedPoint g.n g.rate i, raw a i))).read

open Aurora.Exec.Circuit384.CosetPad (codeCoeffs codeCoeffs_length shiftedPoint
  shiftedPoint_injective shifted_codeword cosetBlock_exact decodeErasures decodeErasures_exact
  evalPoly_unique_of_nodup) in
/-- Two cached codewords that agree at `2^n` distinct coset positions agree
on the whole cube, hence at every coset position. -/
theorem codeword_unique (x y : WarpAccW g) (S : List Nat) (nd : S.Nodup)
    (range : ∀ j ∈ S, j < 2^(g.n+g.rate)) (len : S.length = 2^g.n)
    (eq : ∀ j ∈ S, x.code j = y.code j) : ∀ i < 2^g.n, x.f i = y.f i := by
  have cap : g.n + g.rate + 1 ≤ 64 := by have := g.cap; omega
  have coeffs : codeCoeffs g.n x.f = codeCoeffs g.n y.f := by
    apply evalPoly_unique_of_nodup (S.map (shiftedPoint g.n g.rate)) _ _
      (by rw [codeCoeffs_length, List.length_map, len])
      (by rw [codeCoeffs_length, List.length_map, len])
    · apply List.pairwise_map.mpr
      refine List.Pairwise.imp_of_mem ?_ nd
      intro i j hi hj ne e
      exact ne (shiftedPoint_injective cap (range i hi) (range j hj) e)
    · intro p hp
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
      rw [← shifted_codeword g.n g.rate x.f cap j (range j hj),
        ← shifted_codeword g.n g.rate y.f cap j (range j hj),
        ← x.encoded j (range j hj), ← y.encoded j (range j hj)]
      exact eq j hj
  intro i hi
  rw [← cosetBlock_exact g.n g.rate x.f cap i hi, coeffs, cosetBlock_exact g.n g.rate y.f cap i hi]

open Aurora.Exec.Circuit384.CosetPad (codeCoeffs codeCoeffs_length shiftedPoint
  shiftedPoint_injective shifted_codeword cosetBlock_exact decodeErasures decodeErasures_exact
  evalPoly_unique_of_nodup) in
/-- Erasure correction from any `2^n` distinct coset positions on which the
received symbols equal a codeword. The positions may straddle blocks, and
only the first `2^n` of them are read. -/
theorem recover_any_subset (a : Array (Option W)) (is : List Nat) (v : WarpAccW g)
    (nd : is.Nodup) (range : ∀ i ∈ is, i < 2^(g.n+g.rate)) (many : 2^g.n ≤ is.length)
    (agree : ∀ i ∈ is.take (2^g.n), raw a i = v.code i) :
    (∀ i < 2^g.n, (recover g a is).f i = v.f i) ∧
      ∀ i < 2^(g.n+g.rate), (recover g a is).code i = v.code i := by
  have cap : g.n + g.rate + 1 ≤ 64 := by have := g.cap; omega
  have fs : ∀ i < 2^g.n, (recover g a is).f i = v.f i := by
    intro i hi
    dsimp only [recover, encode]
    by_cases aligned : is.take (2^g.n) = List.range (2^g.n)
    · rw [ite_eq_left aligned]
      apply Scaled384.inverseCoset_of_agreement g.n g.rate 0 (raw a) v.f _ i hi
      intro j hj
      rw [Nat.mul_zero, Nat.add_zero]
      have mem : j ∈ is.take (2^g.n) := aligned ▸ List.mem_range.mpr hj
      rw [agree j mem]
      exact v.encoded j (Nat.lt_of_lt_of_le hj
        (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)))
    · rw [ite_eq_right aligned]
      have plen : ((is.take (2^g.n)).map fun i => (shiftedPoint g.n g.rate i, raw a i)).length =
          2^g.n := by
        rw [List.length_map, List.length_take, Nat.min_eq_left many]
      apply decodeErasures_exact g.n g.rate _ v.f cap (Nat.le_of_eq plen.symm) _ _ i hi
      · rw [List.take_of_length_le (Nat.le_of_eq plen), List.map_map]
        apply List.pairwise_map.mpr
        refine List.Pairwise.imp_of_mem ?_ (nd.sublist (List.take_sublist _ _))
        intro i j hi hj ne e
        exact ne (shiftedPoint_injective cap (range i (List.mem_of_mem_take hi))
          (range j (List.mem_of_mem_take hj)) e)
      · rw [List.take_of_length_le (Nat.le_of_eq plen)]
        intro pt hpt
        obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hpt
        have lt := range j (List.mem_of_mem_take hj)
        change raw a j = _
        rw [agree j hj, v.encoded j lt]
        exact shifted_codeword g.n g.rate v.f cap j lt
  refine ⟨fs, fun i hi => ?_⟩
  rw [(recover g a is).encoded i hi, v.encoded i hi]
  exact Scaled.mle_congr _ _ _ (by rw [Scaled384.cosetPoint_length]; exact fs)

@[expose] def extract (log : PreChallenge384) (a b : WarpAccX nu) (z : WarpCodewordAcc g nu)
    (p : WarpFoldProof) : Option (WarpAccW g × WarpAccW g) :=
  let x := symbols g log a.rt
  let y := symbols g log b.rt
  let t := CircuitFS.sample (seed g a b p.cross)
  let is := agreementSet x y z.w t
  if 2^g.n ≤ is.length then
    let right := recover g y is
    some (combine z.w right t, right)
  else none

theorem undo (u v t : W) : line (line u v t) v t = u := by
  change C.add (C.add u (C.mul v t)) (C.neg (C.mul v t)) = u
  rw [C.add_assoc, C.add_right_neg, C.add_zero]

/-- The extracted right word determines the left without division. This
also holds for the zero combiner. -/
theorem uncombine (z b : WarpAccW g) (t : W) :
    ∀ i < 2^g.n, z.f i = foldTab (combine z b t).f b.f t i := by
  intro i _
  rw [combine_f]
  exact (undo (z.f i) (b.f i) t).symm

@[expose] def ClaimOK (reg : Registry nu) (a : WarpCodewordAcc g nu) : Prop :=
  shape g a.x = true ∧ a.x.v = mle a.x.r a.w.f ∧ AllValid reg a.x.pending

@[expose] def ArithmeticLoss (reg : Registry nu) (a b z : WarpCodewordAcc g nu)
    (p : WarpFoldProof) (es : List (Merge W nu)) : Prop :=
  let s := seed g a.x b.x p.cross
  let u := makeBatch g a.x b.x p.cross s p.rt p.ood
  Scaled384.SumcheckHit u.seed u.terms u.target z.w.f p.rounds ∨
    evalHit a b z p = true ∨ ∃ e ∈ es, e.Bad reg

@[expose] def FoldBad (reg : Registry nu) (a b z : WarpCodewordAcc g nu)
    (p : WarpFoldProof) (es : List (Merge W nu)) : Prop :=
  let s := seed g a.x b.x p.cross
  let is := openAt g s p.rt p.ood
  a.x.rt ≠ (cached a.w).tree.root ∨ b.x.rt ≠ (cached b.w).tree.root ∨
    Collision a.w is p.left ∨ Collision b.w is p.right ∨ Collision z.w is p.parent ∨
    ShiftMiss a.w b.w z.w (CircuitFS.sample s) is ∨
    ArithmeticLoss reg a b z p es

end Warp

set_option maxHeartbeats 1800000 in
private theorem core_sound (reg : Registry nu) (a b z : WarpCodewordAcc g nu)
    (p : WarpFoldProof) (es : List (Merge W nu))
    (ok : verifyWarpFoldStep g a.x b.x p = some (z.x,es))
    (valid : ClaimOK reg z)
    (same : ∀ i < 2^g.n, z.w.f i =
      foldTab a.w.f b.w.f (CircuitFS.sample (seed g a.x b.x p.cross)) i)
    (clean : ¬ ArithmeticLoss reg a b z p es) : ClaimOK reg a ∧ ClaimOK reg b := by
  simp only [ArithmeticLoss, not_or, Bool.not_eq_true] at clean
  obtain ⟨sc,clean,good⟩ := clean
  rw [verifyWarpFoldStep] at ok
  split at ok
  case isFalse => contradiction
  rename_i shapes
  obtain ⟨sa,sb⟩ := Bool.and_eq_true_iff.mp shapes
  have la := ((shape_spec g a.x).mp sa).1.1.1
  have lb := ((shape_spec g b.x).mp sb).1.1.1
  dsimp only at ok
  split at ok
  case isFalse => contradiction
  obtain ⟨⟨st,ws,v,r⟩,run,ok⟩ := Option.bind_eq_some_iff.mp ok
  dsimp only at ok
  split at ok
  case isFalse => contradiction
  rename_i terminalEq
  obtain ⟨ram,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨jobs,ran,ok⟩ := Option.bind_eq_some_iff.mp ok
  split at ok
  case isFalse => contradiction
  have out := Prod.mk.inj (Option.some.inj ok)
  have zr : r = z.x.r := congrArg WarpAccX.r out.1
  have zv : p.v = z.x.v := congrArg WarpAccX.v out.1
  have zp : jobs.pending = z.x.pending := congrArg WarpAccX.pending out.1
  obtain ⟨_,eval,pending⟩ := valid
  have validJobs : AllValid reg jobs.pending := zp.symm ▸ pending
  have back := (checkJobsFS384_spec reg [] _ _ _ _ ran).2.2.2 validJobs
    (fun e mem bad => good ⟨e,out.2 ▸ mem,bad⟩)
  obtain ⟨pa,pb⟩ := (align_all _ _ _).mp back
  let s := seed g a.x b.x p.cross
  let u := makeBatch g a.x b.x p.cross s p.rt p.ood
  have len := Scaled384.replaySC_lengths (terms_length g a.x b.x s p.rt _ _ la lb) run
  rw [Nat.sub_self] at len
  have target : u.target = Scaled.total u.terms z.w.f := by
    apply Decidable.byContradiction
    intro bad
    have wrong := (Scaled384.replay_false_or_hit z.w.f run bad).resolve_right sc
    apply wrong
    rw [terminalEq, terminal ws (r.foldl (fun f r => Scaled.bind r f) z.w.f)
      p.v len (by rw [constant_at, zr, zv, eval])]
  have claims := Warp.recover_claims a b z p la lb clean same target
  exact ⟨⟨sa,claims.1,pa⟩,⟨sb,claims.2,pb⟩⟩

private theorem verified_rows (g : WarpGeometry) (a b z : WarpAccX nu)
    (p : WarpFoldProof) (es : List (Merge W nu))
    (ok : verifyWarpFoldStep g a b p = some (z,es)) :
    let s := seed g a b p.cross
    let is := openAt g s p.rt p.ood
    let auth := Scaled384.authentic 0 (g.n+g.rate) 1
    p.rt = z.rt ∧ auth a.rt is p.left = true ∧ auth b.rt is p.right = true ∧
      auth p.rt is p.parent = true ∧
      shifts (CircuitFS.sample s) p.left.rows p.right.rows p.parent.rows = true := by
  rw [verifyWarpFoldStep] at ok
  split at ok
  case isFalse => contradiction
  dsimp only at ok
  split at ok
  case isFalse => contradiction
  rename_i auth
  simp only [Bool.and_eq_true] at auth
  obtain ⟨⟨⟨al,ar⟩,az⟩,shift⟩ := auth
  obtain ⟨⟨st,ws,v,r⟩,run,ok⟩ := Option.bind_eq_some_iff.mp ok
  dsimp only at ok
  split at ok
  case isFalse => contradiction
  rename_i terminalEq
  obtain ⟨ram,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨jobs,ran,ok⟩ := Option.bind_eq_some_iff.mp ok
  split at ok
  case isFalse => contradiction
  have out := Prod.mk.inj (Option.some.inj ok)
  exact ⟨congrArg WarpAccX.rt out.1,al,ar,az,shift⟩

namespace Warp
open Steiner384

/-- Each active heap position costs at most one compression at each
remaining level. A position already on the next queue has one less
level to pay for. Pairing can only decrease this bound. -/
private theorem run_budget (root : Digest384) (h : Nat) (q next : List Entry)
    (aux : List Digest384) (cs : List Call) :
    (Steiner384.run keccakCompress384 root true h q next aux cs).2.length ≤
      cs.length + q.length * h + next.length * (h - 1) := by
  cases h with
  | zero => simp [Steiner384.run]
  | succ h =>
    cases q with
    | nil =>
      rw [Steiner384.run]
      simpa using run_budget root h next.reverse [] aux cs
    | cons e xs =>
      obtain ⟨p,x⟩ := e
      rw [Steiner384.run.eq_def]
      dsimp only
      split
      · let c := (x,(xs.headD (0,default)).2)
        have ih := run_budget root (h+1) xs.tail (Steiner384.parent keccakCompress384 p c::next)
          aux (c::cs)
        have mono := Nat.mul_le_mul_right (h+1) (show xs.tail.length ≤ xs.length by simp)
        simp only [List.length_cons,Nat.succ_sub_one,Nat.succ_mul,record,↓reduceIte] at ih ⊢
        exact Nat.le_trans ih (by omega)
      · cases aux with
        | nil => simp; omega
        | cons y ys =>
          let c := inputs p x y
          have ih := run_budget root (h+1) xs (Steiner384.parent keccakCompress384 p c::next)
            ys (c::cs)
          simp only [List.length_cons,Nat.succ_sub_one,Nat.succ_mul,record,↓reduceIte] at ih ⊢
          exact Nat.le_trans ih (by omega)
termination_by (h, q.length)
decreasing_by all_goals simp_wf <;> omega

@[expose] def pathCalls (rt : Digest384) (o : Scaled384.Opening) :=
  steiner384Calls keccakCompress384 rt (Scaled384.leafDigests o) o.path

private theorem auth_budget (h : Nat) (is : List Nat) (rt : Digest384)
    (o : Scaled384.Opening) (ok : Scaled384.authentic 0 h 1 rt is o = true) :
    o.path.indices = is.toArray ∧ (Scaled384.leafDigests o).size = is.length ∧
    (pathCalls rt o).length ≤ is.length * h := by
  simp only [Scaled384.authentic,checkSteiner384,Bool.and_eq_true,beq_iff_eq,
    Scaled.fits_iff] at ok
  obtain ⟨⟨⟨rows,salts⟩,_⟩,⟨ht,idx⟩,_⟩ := ok
  have len : (Scaled384.leafDigests o).size = is.length := by
    simp [Scaled384.leafDigests,rows,salts]
  refine ⟨idx,len,?_⟩
  have ih := run_budget rt o.path.height (queue o.path (Scaled384.leafDigests o)) []
    o.path.auxHashes.toList []
  unfold pathCalls steiner384Calls
  apply Nat.le_trans ih
  simp [queue,ht,idx,len]

end Warp

/-- The three accepted paths open exactly the same verifier indices,
hash exactly three rows per query and perform at most three times the
height in compressions per query. This bound excludes the FS frames. -/
theorem verifyWarpFold_hash_budget (g : WarpGeometry) (a b z : WarpAccX nu)
    (p : WarpFoldProof) (es : List (Merge W nu))
    (ok : verifyWarpFoldStep g a b p = some (z,es)) :
    let is := openAt g (seed g a b p.cross) p.rt p.ood
    p.left.path.indices = is.toArray ∧ p.right.path.indices = is.toArray ∧
    p.parent.path.indices = is.toArray ∧
    (Scaled384.leafDigests p.left).size + (Scaled384.leafDigests p.right).size +
      (Scaled384.leafDigests p.parent).size = 3 * g.queries ∧
    (pathCalls a.rt p.left).length + (pathCalls b.rt p.right).length +
      (pathCalls p.rt p.parent).length ≤ 3 * (g.queries * (g.n + g.rate)) := by
  intro is
  obtain ⟨_,al,ar,az,_⟩ := verified_rows g a b z p es ok
  obtain ⟨l,ls,lc⟩ := Warp.auth_budget _ is _ _ al
  obtain ⟨r,rs,rc⟩ := Warp.auth_budget _ is _ _ ar
  obtain ⟨u,us,uc⟩ := Warp.auth_budget _ is _ _ az
  have size : is.length = g.queries := Scaled384.indices_length _ _ _ _ _ _
  refine ⟨l,r,u,?_,?_⟩
  · rw [ls,rs,us,size]; omega
  · rw [size] at lc rc uc
    omega


/-- Every sampled address is in the common restriction, or there is a
specific discrepancy between a checked opening and the frozen log or
the decided parent codeword. This also records missing preimages. -/
theorem verifyWarpFold_sample_coverage (log : PreChallenge384) (a b : WarpAccX nu)
    (z : WarpCodewordAcc g nu) (p : WarpFoldProof) (es : List (Merge W nu))
    (ok : verifyWarpFoldStep g a b p = some (z.x,es)) :
    let s := seed g a b p.cross
    let is := openAt g s p.rt p.ood
    let x := symbols g log a.rt
    let y := symbols g log b.rt
    (∀ i ∈ is, common x y z.w (CircuitFS.sample s) i = true) ∨
    (∃ i r, (i,r) ∈ is.zip p.left.rows ∧ x.getD i none ≠ some (atRow r)) ∨
    (∃ i r, (i,r) ∈ is.zip p.right.rows ∧ y.getD i none ≠ some (atRow r)) ∨
    (∃ i r, (i,r) ∈ is.zip p.parent.rows ∧ z.w.code i ≠ atRow r) := by
  intro s is x y
  obtain ⟨_,aok,_,_,shift⟩ := verified_rows g a b z.x p es ok
  have len := (Scaled.fits_iff _ _).mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp aok).1).1).1
  apply Classical.byContradiction
  intro failure
  have clean := (not_or.mp failure).2
  apply (not_or.mp failure).1
  intro i hi
  obtain ⟨l,r,q,hl,hr,hq,eq⟩ := Warp.rows_agree _ is _ _ _ shift len i hi
  have left : x.getD i none = some (atRow l) :=
    Classical.byContradiction fun bad => clean (.inl ⟨i,l,hl,bad⟩)
  have right : y.getD i none = some (atRow r) :=
    Classical.byContradiction fun bad => clean (.inr (.inl ⟨i,r,hr,bad⟩))
  have parent : z.w.code i = atRow q :=
    Classical.byContradiction fun bad => clean (.inr (.inr ⟨i,q,hq,bad⟩))
  rw [common,left,right,parent,eq]
  exact decide_eq_true rfl

set_option maxHeartbeats 2000000 in
/-- One accepted step on an arbitrary candidate pair. A failed decider
is attributed to an explicit event involving these commitments, rows,
arithmetic transcripts or merge events. See `extractWarpFold_sound` for the
deterministic choice of candidates from a single log. -/
theorem verifyWarpFold_decide_sound (reg : Registry nu) (a b z : WarpCodewordAcc g nu)
    (p : WarpFoldProof) (es : List (Merge W nu))
    (ok : verifyWarpFoldStep g a.x b.x p = some (z.x,es))
    (valid : decideWarpAcc reg z = true) :
    (decideWarpAcc reg a = true ∧ decideWarpAcc reg b = true) ∨ FoldBad reg a b z p es := by
  by_cases loss : FoldBad reg a b z p es
  · exact .inr loss
  left
  simp only [FoldBad, not_or] at loss
  obtain ⟨ha,hb,cl,cr,cz,miss,clean⟩ := loss
  have ra := Classical.byContradiction ha
  have rb := Classical.byContradiction hb
  obtain ⟨zrt,al,ar,az,shift⟩ := verified_rows g a.x b.x z.x p es ok
  obtain ⟨⟨⟨sz,root⟩,eval⟩,pending⟩ := (decide_spec reg z).mp valid
  let s := seed g a.x b.x p.cross
  let is := openAt g s p.rt p.ood
  have left := Warp.read_auth a.w is p.left (by rw [← ra]; exact al) cl
  have right := Warp.read_auth b.w is p.right (by rw [← rb]; exact ar) cr
  have parent := Warp.read_auth z.w is p.parent (by rw [← root, ← zrt]; exact az) cz
  have atQueries (i : Nat) (hi : i ∈ is) : agrees a.w b.w z.w (CircuitFS.sample s) i = true := by
    obtain ⟨x,y,q,l,r,u,eq⟩ := Warp.rows_agree _ is _ _ _ shift left.1 i hi
    have lt := queries_in_range g s p.rt p.ood i hi
    rw [agrees, decide_eq_true_eq, z.w.encoded i lt, a.w.encoded i lt, b.w.encoded i lt,
      ← left.2 i x l, ← right.2 i y r, ← parent.2 i q u]
    exact eq
  have same := Warp.fold_equal a.w b.w z.w (CircuitFS.sample s) (by
    intro i hi
    cases h : agrees a.w b.w z.w (CircuitFS.sample s) i with
    | true => rfl
    | false =>
      have lt := Nat.lt_of_lt_of_le hi (Nat.pow_le_pow_right (by decide : 0 < 2)
        (Nat.le_add_right g.n g.rate))
      exact False.elim (miss ⟨atQueries,i,lt,h⟩))
  obtain ⟨⟨sa,ea,pa⟩,⟨sb,eb,pb⟩⟩ :=
    core_sound reg a b z p es ok ⟨sz,eval,pending⟩ same clean
  exact ⟨(decide_spec reg a).mpr ⟨⟨⟨sa,ra⟩,ea⟩,pa⟩,
         (decide_spec reg b).mpr ⟨⟨⟨sb,rb⟩,eb⟩,pb⟩⟩

/-- The extractor needs neither child witness, nor a second transcript.
A short common restriction, or failed exact re-commitment after erasure
interpolation, is a separate loss from a field or shift event. -/
theorem extractWarpFold_sound (reg : Registry nu) (a b : WarpAccX nu)
    (z : WarpCodewordAcc g nu) (log : PreChallenge384) (p : WarpFoldProof)
    (es : List (Merge W nu))
    (ok : verifyWarpFoldStep g a b p = some (z.x,es))
    (valid : decideWarpAcc reg z = true) :
    match extract log a b z p with
    | none => (agreementSet (symbols g log a.rt) (symbols g log b.rt) z.w
        (CircuitFS.sample (seed g a b p.cross))).length < 2^g.n
    | some (wa,wb) =>
      (decideWarpAcc reg ⟨a,wa⟩ = true ∧ decideWarpAcc reg ⟨b,wb⟩ = true) ∨
        FoldBad reg ⟨a,wa⟩ ⟨b,wb⟩ z p es := by
  let t := CircuitFS.sample (seed g a b p.cross)
  let x := symbols g log a.rt
  let y := symbols g log b.rt
  let w := recover g y (agreementSet x y z.w t)
  rw [extract]
  dsimp only
  by_cases enough : 2^g.n ≤ (agreementSet x y z.w t).length
  · dsimp only [x,y,t] at enough
    rw [ite_eq_left enough]
    exact verifyWarpFold_decide_sound reg ⟨a,combine z.w w t⟩ ⟨b,w⟩ z p es ok valid
  · dsimp only [x,y,t] at enough
    rw [ite_eq_right enough]
    exact Nat.lt_of_not_ge enough


namespace Warp

@[expose] def logged (xs : Array (Option W)) (w : WarpAccW g) (i : Nat) : Bool :=
  decide (xs.getD i none = some (w.code i))

@[expose] def near (xs : Array (Option W)) (w : WarpAccW g) : Bool :=
  decide (5 * 2^(g.n+g.rate) <
    ((List.range (2^(g.n+g.rate))).filter (logged xs w)).length * 8)

private theorem filter_mono (xs : List Nat) (f h : Nat → Bool)
    (sub : ∀ i ∈ xs, f i = true → h i = true) :
    (xs.filter f).length ≤ (xs.filter h).length := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons i xs ih =>
    have tail := ih (fun j hj => sub _ (.tail _ hj))
    have hd := sub i (.head _)
    cases a : f i <;> cases b : h i <;>
      simp only [List.filter_cons, a, b, Bool.false_eq_true, ↓reduceIte, List.length_cons] at hd ⊢ <;>
      first | omega | contradiction

theorem near_uncombine (a b : Array (Option W)) (z w : WarpAccW g) (t : W)
    (large : 5 * 2^(g.n+g.rate) < (agreementSet a b z t).length * 8)
    (fits : ∀ i ∈ agreementSet a b z t, logged b w i = true) :
    near a (combine z w t) = true ∧ near b w = true := by
  have right (i : Nat) (hi : i ∈ List.range (2^(g.n+g.rate))) (ok : common a b z t i = true) :=
    fits i (List.mem_filter.mpr ⟨hi,ok⟩)
  have left (i : Nat) (hi : i ∈ List.range (2^(g.n+g.rate))) (ok : common a b z t i = true) :
      logged a (combine z w t) i = true := by
    have seen : b.getD i none = some (w.code i) := of_decide_eq_true (right i hi ok)
    dsimp only [common] at ok
    rw [seen] at ok
    cases hx : a.getD i none with
    | none => rw [hx] at ok; contradiction
    | some v =>
      rw [hx] at ok
      have eq : line v (w.code i) t = z.code i := of_decide_eq_true ok
      have hi' := List.mem_range.mp hi
      rw [logged, decide_eq_true_eq, hx, (combine z w t).encoded i hi',
        combine_f, fold_mle, ← z.encoded i hi', ← w.encoded i hi', ← eq, undo]
  rw [near, near, decide_eq_true_eq, decide_eq_true_eq]
  exact ⟨Nat.lt_of_lt_of_le large (Nat.mul_le_mul_right _ (filter_mono _ _ _ left)),
    Nat.lt_of_lt_of_le large (Nat.mul_le_mul_right _ (filter_mono _ _ _ right))⟩

/-- A discrepancy on the common restriction after erasure decoding, when its
first `2^n` positions all satisfy `P`. The parent may depend on the combiner. -/
@[expose] def subsetFailure (P : Nat → Bool) (a b : Array (Option W)) (z : W → WarpAccW g)
    (t : W) : Bool :=
  let is := agreementSet a b (z t) t
  decide (2^g.n ≤ is.length) && (is.take (2^g.n)).all P &&
    is.any (fun i => !(logged b (recover g b is) i))

/-- For a fixed pair of incoming restrictions that admit code extensions `u`
and `v` on the positions `P`, erasure-decoding failure from `2^n` common
positions in `P` costs at most N_code distinct combiners. With `P` all
positions this covers every unaligned agreement set of a log with erasures
only; with `P` the first block it is the aligned case. This bounds the
actual erasure decoder and allows an arbitrary response word per challenge. -/
theorem subset_failure_count (P : Nat → Bool) (a b : Array (Option W)) (u v : WarpAccW g)
    (left : ∀ j < 2^(g.n+g.rate), P j = true → logged a u j = true)
    (right : ∀ j < 2^(g.n+g.rate), P j = true → logged b v j = true)
    (z : W → WarpAccW g) (pool : List W) (nd : pool.Nodup) :
    (pool.filter (subsetFailure P a b z)).length ≤ 2^(g.n+g.rate) := by
  let rows := List.range (2^(g.n+g.rate))
  have bound := row_hit_count (raw a) (raw b) u.code v.code rows pool nd
  rw [show rows.length = 2^(g.n+g.rate) from List.length_range] at bound
  apply Nat.le_trans _ bound
  rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
  apply List.countP_mono_left
  intro t _ fail
  let is := agreementSet a b (z t) t
  have failed : 2^g.n ≤ is.length ∧ (∀ j ∈ is.take (2^g.n), P j = true) ∧
      ∃ i ∈ is, logged b (recover g b is) i = false := by
    simpa only [subsetFailure, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      List.any_eq_true, Bool.not_eq_true', and_assoc] using fail
  obtain ⟨many,inP,i,mem,bad⟩ := failed
  have sub : ∀ j ∈ is, j < 2^(g.n+g.rate) := fun j h => List.mem_range.mp (List.mem_filter.mp h).1
  have ndis : is.Nodup := List.nodup_range.filter _
  have clean (j : Nat) (hj : j ∈ is.take (2^g.n)) :
      a.getD j none = some (u.code j) ∧ b.getD j none = some (v.code j) := by
    have jt := List.mem_of_mem_take hj
    exact ⟨of_decide_eq_true (left j (sub j jt) (inP j hj)),
      of_decide_eq_true (right j (sub j jt) (inP j hj))⟩
  have exactZ := codeword_unique (z t) (combine u v t) (is.take (2^g.n))
    (ndis.sublist (List.take_sublist _ _)) (fun j h => sub j (List.mem_of_mem_take h))
    (by rw [List.length_take, Nat.min_eq_left many]) (by
      intro j hj
      obtain ⟨l,r⟩ := clean j hj
      have com := (List.mem_filter.mp (List.mem_of_mem_take hj)).2
      rw [common, l, r] at com
      rw [combine_code]
      exact (of_decide_eq_true com).symm)
  have exactV := (recover_any_subset b is v ndis sub many (fun j hj => by
    rw [raw, (clean j hj).2]; rfl)).2
  obtain ⟨inRange,com⟩ := List.mem_filter.mp mem
  have lt := List.mem_range.mp inRange
  have fold : (z t).code i = line (u.code i) (v.code i) t := by
    have h := (combine u v t).encoded i lt
    rw [combine_code] at h
    rw [(z t).encoded i lt]
    refine Eq.trans (Scaled.mle_congr _ _ _ (by rw [Scaled384.cosetPoint_length]; exact exactZ)) ?_
    exact h.symm
  refine List.any_eq_true.mpr ⟨i,inRange,?_⟩
  dsimp only [common] at com
  cases l : a.getD i none <;> cases r : b.getD i none <;> rw [l,r] at com <;>
    try contradiction
  rw [hit,decide_eq_true_eq,raw,raw,l,r]
  refine ⟨?_,(of_decide_eq_true com).trans fold⟩
  intro pair
  have eq := (Prod.mk.inj pair).2
  rw [logged,r,exactV i lt,decide_eq_false_iff_not] at bad
  exact bad (congrArg some eq)

/-- The agreement cap and the separate interpolation event are properties
of the common restriction. They never test either child MLE claim. -/
@[expose] def ProximityLoss (log : PreChallenge384) (a b : WarpAccX nu)
    (z w : WarpAccW g) (p : WarpFoldProof) : Prop :=
  let x := symbols g log a.rt
  let y := symbols g log b.rt
  let t := CircuitFS.sample (seed g a b p.cross)
  let is := agreementSet x y z t
  is.length * 8 ≤ 5 * 2^(g.n+g.rate) ∨ ∃ i ∈ is, logged y w i = false

end Warp

/-- WARP Definition 10.2. Exact commitments always qualify. The additional
case uses symbols recovered from the specific pre-challenge transcript,
with omitted symbols counting against the agreement threshold. -/
@[expose] def relaxedWarpAcc (reg : Registry nu) (log : PreChallenge384)
    (a : WarpCodewordAcc g nu) : Bool :=
  shape g a.x && decide (a.x.v = mle a.x.r a.w.f) &&
    a.x.pending.all (discharge reg) &&
    (digest384Eq a.x.rt (cached a.w).tree.root || near (symbols g log a.x.rt) a.w)

theorem relaxed_spec (reg : Registry nu) (log : PreChallenge384) (a : WarpCodewordAcc g nu) :
    relaxedWarpAcc reg log a = true ↔ ClaimOK reg a ∧
      (a.x.rt = (cached a.w).tree.root ∨ near (symbols g log a.x.rt) a.w = true) := by
  simp only [relaxedWarpAcc, ClaimOK, Bool.and_eq_true, Bool.or_eq_true,
    digest384Eq_eq_true_iff, decide_eq_true_eq, List.all_eq_true, discharge_iff, and_assoc]
  rfl

theorem decideWarpAcc_relaxes (reg : Registry nu) (log : PreChallenge384) (a : WarpCodewordAcc g nu)
    (ok : decideWarpAcc reg a = true) : relaxedWarpAcc reg log a = true := by
  obtain ⟨⟨⟨s,h⟩,v⟩,pending⟩ := (decide_spec reg a).mp ok
  exact (relaxed_spec reg log a).mpr ⟨⟨s,v,pending⟩,.inl h⟩

/-- The two input roots are looked up in the same frozen log. At the next
level the earlier log of the child node may be different. -/
theorem extractWarpFold_relaxed (reg : Registry nu) (a b : WarpAccX nu)
    (z : WarpCodewordAcc g nu) (log prior : PreChallenge384) (p : WarpFoldProof)
    (es : List (Merge W nu))
    (ok : verifyWarpFoldStep g a b p = some (z.x,es))
    (valid : relaxedWarpAcc reg prior z = true) :
    match extract log a b z p with
    | none => (agreementSet (symbols g log a.rt) (symbols g log b.rt) z.w
        (CircuitFS.sample (seed g a b p.cross))).length < 2^g.n
    | some (wa,wb) =>
      (relaxedWarpAcc reg log ⟨a,wa⟩ = true ∧ relaxedWarpAcc reg log ⟨b,wb⟩ = true) ∨
        (ProximityLoss log a b z.w wb p ∨ ArithmeticLoss reg ⟨a,wa⟩ ⟨b,wb⟩ z p es) := by
  let t := CircuitFS.sample (seed g a b p.cross)
  let x := symbols g log a.rt
  let y := symbols g log b.rt
  let w := recover g y (agreementSet x y z.w t)
  rw [extract]
  dsimp only
  by_cases enough : 2^g.n ≤ (agreementSet x y z.w t).length
  · dsimp only [x,y,t] at enough
    rw [ite_eq_left enough]
    by_cases small : ProximityLoss log a b z.w w p
    · exact .inr (.inl small)
    by_cases loss : ArithmeticLoss reg ⟨a,combine z.w w t⟩ ⟨b,w⟩ z p es
    · exact .inr (.inr loss)
    have claims := core_sound reg ⟨a,combine z.w w t⟩ ⟨b,w⟩ z p es ok
      ((relaxed_spec reg prior z).mp valid).1 (uncombine z.w w t) loss
    have close := near_uncombine x y z.w w t
      (Nat.lt_of_not_ge (fun h => small (.inl h))) (by
        intro i hi
        cases e : logged y w i with
        | true => rfl
        | false => exact False.elim (small (.inr ⟨i,hi,e⟩)))
    exact .inl ⟨(relaxed_spec reg log ⟨a,combine z.w w t⟩).mpr ⟨claims.1,.inr close.1⟩,
      (relaxed_spec reg log ⟨b,w⟩).mpr ⟨claims.2,.inr close.2⟩⟩
  · dsimp only [x,y,t] at enough
    rw [ite_eq_right enough]
    exact Nat.lt_of_not_ge enough

/-- Kept by the local prover or extractor. No child tables are stored in
this history. The index is the actual maximum depth, also for skew joins. -/
inductive WarpHistory (g : WarpGeometry) (nu : Nat) : Nat → WarpAccX nu → Type where
  | leaf (x : WarpAccX nu) : WarpHistory g nu 0 x
  | join {dl dr : Nat} {a b x : WarpAccX nu}
      (left : WarpHistory g nu dl a) (right : WarpHistory g nu dr b)
      (log : PreChallenge384) (p : WarpFoldProof) (es : List (Merge W nu))
      (ok : verifyWarpFoldStep g a b p = some (x,es)) :
      WarpHistory g nu (max dl dr + 1) x

namespace WarpHistory

variable {d : Nat} {x : WarpAccX nu}

@[expose] def leaves : {d : Nat} → {x : WarpAccX nu} → WarpHistory g nu d x → List (WarpAccX nu)
  | _,_,.leaf x => [x]
  | _,_,.join l r _ _ _ _ => l.leaves ++ r.leaves

/-- Every output is paired with the actual prefix log used for its
extraction. No existential choice of a different log at a leaf. -/
@[expose] def extractAll :
    {d : Nat} → {x : WarpAccX nu} → WarpHistory g nu d x → PreChallenge384 → WarpAccW g →
      Option (List (PreChallenge384 × WarpCodewordAcc g nu))
  | _,_,.leaf x,prior,w => some [(prior,⟨x,w⟩)]
  | _,x,.join (a := a) (b := b) l r log p _ _,_,w => do
    let (wa,wb) ← extract log a b ⟨x,w⟩ p
    return (← l.extractAll log wa) ++ (← r.extractAll log wb)

inductive Mode where
  | exactRoot
  | relaxed

@[expose] def Mode.accepts (mode : Mode) (reg : Registry nu) (log : PreChallenge384)
    (a : WarpCodewordAcc g nu) : Bool :=
  match mode with
  | .exactRoot => decideWarpAcc reg a
  | .relaxed => relaxedWarpAcc reg log a

@[expose] def Mode.exception (mode : Mode) (reg : Registry nu) (log : PreChallenge384)
    (a b z : WarpCodewordAcc g nu) (p : WarpFoldProof) (es : List (Merge W nu)) : Prop :=
  match mode with
  | .exactRoot => FoldBad reg a b z p es
  | .relaxed => ProximityLoss log a.x b.x z.w b.w p ∨ ArithmeticLoss reg a b z p es

@[expose] def Loss (mode : Mode) (reg : Registry nu) :
    {d : Nat} → {x : WarpAccX nu} → WarpHistory g nu d x → WarpAccW g → Prop
  | _,_,.leaf _,_ => False
  | _,x,.join (a := a) (b := b) l r log p es _,w =>
    match extract log a b ⟨x,w⟩ p with
    | none => (agreementSet (symbols g log a.rt) (symbols g log b.rt) w
        (CircuitFS.sample (seed g a b p.cross))).length < 2^g.n
    | some (wa,wb) =>
      mode.exception reg log ⟨a,wa⟩ ⟨b,wb⟩ ⟨x,w⟩ p es ∨ l.Loss mode reg wa ∨ r.Loss mode reg wb

/-- At any depth a single top-down pass either returns a decided witness at
every original leaf in order or incurs a local event at a reached step.
The exact and proximity deciders run on the same extracted tables. -/
theorem extractAll_sound (mode : Mode) (reg : Registry nu) (h : WarpHistory g nu d x)
    (prior : PreChallenge384) (w : WarpAccW g)
    (decided : mode.accepts reg prior ⟨x,w⟩ = true) :
    (∃ out, h.extractAll prior w = some out ∧ out.map (fun v => v.2.x) = h.leaves ∧
      ∀ v ∈ out, mode.accepts reg v.1 v.2 = true) ∨ h.Loss mode reg w := by
  induction h generalizing prior w with
  | leaf x =>
    exact .inl ⟨[(prior,⟨x,w⟩)],rfl,rfl,List.forall_mem_cons.mpr ⟨decided,by simp⟩⟩
  | @join dl dr a b x l r log p es ok il ir =>
    have step : match extract log a b ⟨x,w⟩ p with
      | none => (agreementSet (symbols g log a.rt) (symbols g log b.rt) w
          (CircuitFS.sample (seed g a b p.cross))).length < 2^g.n
      | some (wa,wb) =>
        (mode.accepts reg log ⟨a,wa⟩ = true ∧ mode.accepts reg log ⟨b,wb⟩ = true) ∨
          mode.exception reg log ⟨a,wa⟩ ⟨b,wb⟩ ⟨x,w⟩ p es := by
      cases mode with
      | exactRoot => exact extractWarpFold_sound reg a b ⟨x,w⟩ log p es ok decided
      | relaxed => exact extractWarpFold_relaxed reg a b ⟨x,w⟩ log prior p es ok decided
    rw [Loss]
    cases found : extract log a b ⟨x,w⟩ p with
    | none =>
      rw [found] at step
      exact .inr step
    | some pair =>
      obtain ⟨wa,wb⟩ := pair
      rw [found] at step
      rcases step with ⟨va,vb⟩ | bad
      · rcases il log wa va with ⟨xs,hx,ex,gx⟩ | bad
        · rcases ir log wb vb with ⟨ys,hy,ey,gy⟩ | bad
          · refine .inl ⟨xs ++ ys,?_,?_,List.forall_mem_append.mpr ⟨gx,gy⟩⟩
            · simp only [extractAll,found,Option.bind_eq_bind,Option.bind_some,hx,hy]
              rfl
            · rw [List.map_append,ex,ey,leaves]
          · exact .inr (.inr (.inr bad))
        · exact .inr (.inr (.inl bad))
      · exact .inr (.inl bad)

end WarpHistory

namespace Warp

@[expose] def initAcc (g : WarpGeometry) (f : Tab) (r : List W)
    (ram : List RamSlotVal) (input : Hash256) (pending : PendingVkClaims W nu) :
    WarpCodewordAcc g nu :=
  let w := encode g f
  ⟨⟨(cached w).tree.root,r,mle r w.f,ram,input,pending⟩,w⟩

theorem init_decides (reg : Registry nu) (g : WarpGeometry) (f : Tab)
    (r : List W) (ram : List RamSlotVal) (input : Hash256)
    (len : r.length = g.n) (sorted : StrictlySortedRamSlots ram = true) :
    decideWarpAcc reg (initAcc g f r ram input []) = true := by
  apply (decide_spec reg _).mpr
  dsimp only [initAcc]
  exact ⟨⟨⟨(shape_spec g _).mpr ⟨⟨⟨len,sorted⟩,Nat.zero_le _⟩,.nil⟩,rfl⟩,rfl⟩,
    fun _ h => nomatch h⟩

namespace Example

@[expose] def geometry : WarpGeometry := ⟨3,1,by decide,2,1,by decide,by decide,by decide,by decide⟩
@[expose] def key : RouterKey 1 := .regular ⟨0,0,2,1,1,false⟩
@[expose] def registry : Registry 1 :=
  ⟨pocketSpec,[key].filterMap fun k => registerGear pocketSpec k (pocketGear k)⟩

@[expose] def left (cs : PendingVkClaims W 1) : WarpCodewordAcc geometry 1 :=
  initAcc geometry (fun i => ⟨i.toUInt64 + 1,0,7⟩) [gf192One,gf192Zero,⟨2,0,0⟩]
    [⟨7,10,11⟩] (keccakLeafHash256 #[11]) cs

@[expose] def right (cs : PendingVkClaims W 1) : WarpCodewordAcc geometry 1 :=
  initAcc geometry (fun i => ⟨2*i.toUInt64,5,0⟩) [gf192Zero,gf192One,⟨3,0,1⟩]
    [⟨7,11,13⟩] (keccakLeafHash256 #[12]) cs

@[expose] def logOf (a b : WarpCodewordAcc g nu) : PreChallenge384 :=
  let la := PreChallenge384.ofOracle (cached a.w)
  let lb := PreChallenge384.ofOracle (cached b.w)
  ⟨la.compressions ++ lb.compressions,la.rows ++ lb.rows⟩

/-- A closed accepted node and depth-one history with unequal nonzero
words at distinct points. The executable case also merges two claims. -/
theorem accepted :
    let a := left []
    let b := right []
    a.x.r ≠ b.x.r ∧ a.w.f 0 ≠ b.w.f 0 ∧
    decideWarpAcc registry a = true ∧ decideWarpAcc registry b = true ∧
    ∃ z p es, proveWarpFold registry a b = some (z,p) ∧
      verifyWarpFoldStep geometry a.x b.x p = some (z.x,es) ∧ decideWarpAcc registry z = true ∧
      ∃ h : WarpHistory geometry 1 1 z.x, h.leaves = [a.x,b.x] := by
  dsimp only
  let a := left []
  let b := right []
  have va : decideWarpAcc registry a = true := by
    unfold a left
    exact init_decides _ _ _ _ _ _ rfl rfl
  have vb : decideWarpAcc registry b = true := by
    unfold b right
    exact init_decides _ _ _ _ _ _ rfl rfl
  obtain ⟨z,p,es,run,ok,dec⟩ := proveWarpFold_complete registry a b va vb [⟨7,10,13⟩]
    rfl (Nat.zero_le _) rfl
  have pts : a.x.r ≠ b.x.r := by
    change [gf192One,gf192Zero,(⟨2,0,0⟩ : W)] ≠ [gf192Zero,gf192One,⟨3,0,1⟩]
    intro h
    have e : (1 : UInt64) = 0 := congrArg GF192Word.w0 (List.cons.inj h).1
    exact absurd e (by decide)
  have distinct : a.w.f 0 ≠ b.w.f 0 := by
    change (⟨1,0,7⟩ : W) ≠ ⟨0,5,0⟩
    intro h
    have e : (1 : UInt64) = 0 := congrArg GF192Word.w0 h
    exact absurd e (by decide)
  exact ⟨pts,distinct,va,vb,z,p,es,run,ok,dec,
    .join (.leaf a.x) (.leaf b.x) (logOf a b) p es ok,rfl⟩

end Example
end Warp

/-- Two distinct nonconstant words, different evaluation points, a common
registered key and a nonempty RAM handoff. The extractor sees only the
frozen log, the output witness and the public fold transcript. -/
@[expose] def checkWarpCodewordAcc : Bool := Id.run do
  let g := Warp.Example.geometry
  let key := Warp.Example.key
  let reg := Warp.Example.registry
  let a := Warp.Example.left [⟨key.vk,fun _ => gf192One,fun _ => gf192One,gf192One⟩]
  let b := Warp.Example.right [⟨key.vk,fun _ => gf192Zero,fun _ => gf192Zero,gf192One⟩]
  let some (z,p) := proveWarpFold reg a b | return false
  let some (x,es) := verifyWarpFoldStep g a.x b.x p | return false
  let log := Warp.Example.logOf a b
  let some (wa,wb) := extract log a.x b.x ⟨x,z.w⟩ p | return false
  let odds := (List.range (2^(g.n+g.rate))).filter fun i => i%2 == 1
  let sparse := Array.ofFn fun i : Fin (2^(g.n+g.rate)) =>
    if i.val%2 == 1 then some (b.w.code i.val) else none
  let repaired := recover g sparse odds
  let verify := verifyWarpFoldStep g a.x b.x
  return decideWarpAcc reg a && decideWarpAcc reg b && decideWarpAcc reg z &&
    decideWarpAcc reg ⟨x,z.w⟩ && decideWarpAcc reg ⟨a.x,wa⟩ && decideWarpAcc reg ⟨b.x,wb⟩ &&
    near (symbols g log a.x.rt) wa && near (symbols g log b.x.rt) wb &&
    !near sparse b.w && decideWarpAcc reg ⟨b.x,repaired⟩ &&
    x.ramBoundary == [⟨7,10,13⟩] && x.inputsDigest == keccakCompress256 a.x.inputsDigest b.x.inputsDigest &&
    x.pending.length == 1 && es.length == 1 && p.left.rows.length == 2 && p.rounds.length == 3 &&
    (verify {p with left := {p.left with rows := p.left.rows.tail}}).isNone &&
    (verify {p with right := p.left}).isNone &&
    (verify {p with parent := p.right}).isNone &&
    (verify {p with rounds := p.rounds.tail}).isNone &&
    (verify {p with ood := gf192AddExec p.ood gf192One}).isNone &&
    (verify {p with v := gf192AddExec p.v gf192One}).isNone &&
    (verify {p with ms := []}).isNone &&
    (verifyWarpFoldStep g a.x {b.x with ramBoundary := [⟨7,12,13⟩]} p).isNone &&
    (extract default a.x b.x z p).isNone

end Aurora.Proof.RecursiveJoinBook
end
