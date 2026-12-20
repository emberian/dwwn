module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/
public import Aurora.Exec.CatgradVerifier
public import Aurora.Exec.CatgradPortRows
public import Aurora.Core.OpenHypergraph.Perm
public import Aurora.Core.OpenHypergraph.OpticSound
public import Aurora.Proof.TealLinearLayouts

set_option autoImplicit false

public section

namespace Aurora.Exec.OpenHypergraph

open Aurora.Prelude Assignment

/-! # Consuming and retained wire semantics

A scheduled worker can forget a source as soon as it has read it. The
invariant needed for the optic equations is that every *remaining* cell
agrees with the assignment. Dropping or consuming a wire preserves this
property without needing to reconstruct the lost value.
-/

variable {R : Type} (C : CommRingModel R) (v : Nat → R)

private theorem scatter_fits (s : SsaStore R) (p : SsaPatch R)
    (hs : Fits v s) (hp : ∀ w x, (w, some x) ∈ p → v w = x) :
    Fits v (scatterSsa s p) := by
  unfold scatterSsa
  induction p generalizing s with
  | nil => exact hs
  | cons a p ih =>
    rw [List.foldl_cons]
    apply ih _ _ (fun w x h => hp w x (List.mem_cons_of_mem _ h))
    intro w x hx
    unfold Array.setIfInBounds at hx
    split at hx
    · rename_i hi
      rcases a with ⟨i, val⟩
      cases Nat.decEq i w with
      | isTrue eq =>
        subst i
        rw [Array.getElem?_set_self hi] at hx
        have hv : val = some x := hx
        exact hp w x (by rw [hv]; exact List.mem_cons_self)
      | isFalse ne =>
        rw [Array.getElem?_set_ne hi ne] at hx
        exact hs w x hx
    · exact hs w x hx

private theorem write_fits (ws : List Nat) (w : Nat) (x : R)
    (h : (w, some x) ∈ ws.zip ((ws.map v).map some)) : v w = x := by
  rw [List.map_map, ← List.map_prod_left_eq_zip] at h
  obtain ⟨i, _, eq⟩ := List.mem_map.mp h
  have hi := (Prod.mk.inj eq).1
  subst i
  exact Option.some.inj (Prod.mk.inj eq).2

private theorem read_fits (s : SsaStore R) (ws : List Nat) (xs : Array R)
    (hs : Fits v s) (h : ssaArguments s ws = some xs) : ws.map v = xs.toList := by
  obtain ⟨ys, hy, rfl⟩ := Option.map_eq_some_iff.mp h
  rw [List.mapM_map] at hy
  exact get_spec v s ws ys hy hs

private theorem step_fits (s t : SsaStore R) (e : WavefrontSsa Unit (DiffHgOp R))
    (hs : Fits v s)
    (he : satisfied C v (e.op, e.sources.toList.map Prod.fst, e.targets.toList.map Prod.fst))
    (h : commitSsa s (issueSsa (runGateSsa C) s e) = some t) :
    Fits v t := by
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨ys, hy, rfl⟩ := Option.map_eq_some_iff.mp hp
  unfold ssaResults at hy
  obtain ⟨_, _, hy⟩ := Option.bind_eq_some_iff.mp hy
  obtain ⟨xs, hx, hy⟩ := Option.bind_eq_some_iff.mp hy
  obtain ⟨zs, hz, hy⟩ := Option.bind_eq_some_iff.mp hy
  obtain ⟨_, _, hy⟩ := Option.bind_eq_some_iff.mp hy
  have : zs = ys := Option.some.inj hy
  subst zs
  change (e.targets.toList.map Prod.fst).map v =
    gate C e.op ((e.sources.toList.map Prod.fst).map v) at he
  rw [read_fits v _ _ _ hs hx] at he
  unfold runGateSsa at hz
  split at hz
  · cases Option.some.inj hz
    apply scatter_fits v _ _ hs
    intro w x hw
    rw [WavefrontSsa.footprint, List.zip_append (by simp), List.toList_toArray, ← he] at hw
    rcases List.mem_append.mp hw with h | h
    · have hn := (List.of_mem_zip h).2
      simp at hn
    · exact write_fits v _ _ _ h
  · contradiction

private theorem seq_fits (s t : SsaStore R) (es : List (WavefrontSsa Unit (DiffHgOp R)))
    (hs : Fits v s)
    (he : ∀ e ∈ es, satisfied C v
      (e.op, e.sources.toList.map Prod.fst, e.targets.toList.map Prod.fst))
    (h : evalSeq (runGateSsa C) es s = some t) : Fits v t := by
  unfold evalSeq at h
  induction es generalizing s with
  | nil => cases Option.some.inj h; exact hs
  | cons e es ih =>
    rw [List.foldlM_cons] at h
    obtain ⟨next, hx, hn⟩ := Option.bind_eq_some_iff.mp h
    exact ih next (step_fits C v s next e hs (he _ List.mem_cons_self) hx)
      (fun a ha => he a (List.mem_cons_of_mem e ha)) hn

/-- Any solution to the CSR equations predicts the observable outputs of
the consuming tile evaluator, for all positive tile widths. -/
theorem evalSsaMimd_readback (tile : Nat) (g : DiffGraph R) (x y : Array R)
    (ht : 0 < tile) (hi : g.s.table.toList.map v = x.toList)
    (hs : ∀ e ∈ hgEdges g, satisfied C v e)
    (h : evalSsaMimd (runGateSsa C) tile g x = some y) :
    g.t.table.toList.map v = y.toList := by
  rw [evalDiffSsaMimd_eq_seq C tile g x ht] at h
  unfold evalSsaSeq at h
  obtain ⟨ls, hl, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨s, hs₀, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨t, hx, hy⟩ := Option.bind_eq_some_iff.mp h
  have fits : Fits v s := by
    unfold ssaInit at hs₀
    obtain ⟨_, _, h₀⟩ := Option.bind_eq_some_iff.mp hs₀
    cases Option.some.inj h₀
    rw [← hi]
    refine scatter_fits v _ _ ?_ (write_fits v _)
    intro i a ha
    rw [Array.getElem?_replicate] at ha
    split at ha <;> contradiction
  exact read_fits v t _ _ (seq_fits C v s t _ fits
    (fun e he => hs _ (parallelSsa_mem g ls hl e he)) hx) hy

/-- The observable outputs agree even though the two implementations
store different intermediate state. Applies to either compiled leg. -/
theorem evalSsaMimd_eq_evalHg (tile : Nat) (g : DiffGraph R) (x y z : Array R)
    (ht : 0 < tile) (hm : evalSsaMimd (runGateSsa C) tile g x = some y)
    (he : evalHg C g x = some z) : y = z := by
  obtain ⟨u, hi, ho, hs⟩ := evalHg_sound C g x z he
  exact Array.toList_inj.mp ((evalSsaMimd_readback C u tile g x y ht hi hs hm).symm.trans ho)

/-- A value-free check for a schedule. It follows the planned reads and writes
using one unit marker per live wire. Its result is independent of the scalar
carrier's arithmetic and of all future input values. -/
@[expose] def scheduleReady (g : DiffGraph R) : Bool :=
  ((graphOrder g).bind fun order =>
    solveHg () (fun (e : HgEdge R) _ => List.replicate (hgOutputs e.1) ())
      g.w.size g.s.table.toList (List.replicate g.s.table.size ())
      ((hgEdges g).map fun e => (e, e.2)) order).isSome

/-- Once checked, the schedule evaluates on every input of the declared width. -/
theorem scheduleReady_total (g : DiffGraph R) (x : Array R)
    (ok : scheduleReady g = true) (size : x.size = g.s.table.size) :
    ∃ y, evalHg C g x = some y := by
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp ok
  obtain ⟨order, ho, h⟩ := Option.bind_eq_some_iff.mp hu
  obtain ⟨v, hv⟩ := solveHg_shape h C.zero (fun e : HgEdge R => gate C e.1)
    x.toList ((hgEdges g).map fun e => (e, e.2))
    (by rw [Array.length_toList, List.length_replicate, size])
    (by simp only [List.map_map, Function.comp_def, gate_length, List.length_replicate])
    (fun _ _ => by rw [gate_length, gate_length])
  exact ⟨_, Option.map_eq_some_iff.mpr ⟨v, Option.bind_eq_some_iff.mpr ⟨order, ho, hv⟩, rfl⟩⟩

/-- A consuming worker run can supply the verifier's pullback directly.
The shape check can be performed before receiving any verifier challenges.
No forward trace or second evaluation of the reverse arithmetic is needed. -/
theorem gkrTiled_pullback_sound (tile : Nat) (g : DiffGraph R) (opt : CompiledOptic Unit R)
    (x q y grad : Array R) (ht : 0 < tile)
    (hom : ∀ op ∈ g.x.toList, homogeneousGate op = true)
    (hc : compileOptic C g = some opt)
    (ready : scheduleReady opt.rev = true)
    (hy : evalHg C g x = some y) (hq : q.size = y.size)
    (hg : evalSsaMimd (runGateSsa C) tile opt.rev q = some grad) :
    opt.residualCount = 0 ∧ grad.size = x.size ∧
      hgDot C q.toList y.toList = hgDot C grad.toList x.toList := by
  have size : q.size = opt.rev.s.table.size := by
    unfold evalSsaMimd at hg
    obtain ⟨_, _, hg⟩ := Option.bind_eq_some_iff.mp hg
    obtain ⟨_, _, hg⟩ := Option.bind_eq_some_iff.mp hg
    obtain ⟨_, hi, _⟩ := Option.bind_eq_some_iff.mp hg
    unfold ssaInit at hi
    obtain ⟨_, h, _⟩ := Option.bind_eq_some_iff.mp hi
    unfold guard at h
    split at h
    · rename_i sizeOk
      exact eq_of_beq sizeOk
    · contradiction
  obtain ⟨z, hz⟩ := scheduleReady_total C opt.rev q ready size
  rw [evalSsaMimd_eq_evalHg C tile opt.rev q grad z ht hg hz]
  exact gkrLinearHypergraph_pullback_sound C g opt x q y z hom hc hy hq hz

/-! ## Compiling a layout at the boundary of a consuming tile

The output at physical address `a` reads logical address `M a`. In the
graded net this is a single linear edge. On a consuming worker a permutation
needs only a change of boundary ports, with no arithmetic gates.
-/

open Aurora.Core.Syntax Aurora.Core.OpenHypergraph
open Aurora.Proof.MBP Aurora.Proof.JaggedLayout Aurora.Proof.TealLayout

variable {Sig : AlgSig} {k : Nat}

private theorem pack_address (i : Nat) (hi : i < 2 ^ k) :
    toNatBits (fun j : Fin k => testBitNat i j.val) = i := by
  have h : ∀ t (ht : t ≤ k),
      prefixBitsNat (fun j : Fin k => testBitNat i j.val) t ht = i % 2 ^ t := by
    intro t
    induction t with
    | zero => intro; exact (Nat.mod_one i).symm
    | succ t ih =>
      intro ht
      rw [prefixBitsNat, ih, mod_two_pow_succ]
  rw [← prefixBitsNat_full, h, Nat.mod_eq_of_lt hi]

/-- Little-endian row addresses, using the same bit convention as the MBP. -/
@[expose] def layoutGather (M : F2Mat k k) : Array Nat :=
  Array.ofFn fun i : Fin (2 ^ k) =>
    toNatBits (f2MatVec M (fun j => testBitNat i.val j.val))

@[simp] theorem layoutGather_size (M : F2Mat k k) : (layoutGather M).size = 2 ^ k :=
  Array.size_ofFn

theorem layoutGather_bound (M : F2Mat k k) : ∀ i ∈ layoutGather M, i < 2 ^ k := by
  intro i hi
  obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hi
  simp only [layoutGather, Array.getElem_ofFn]
  exact toNatBits_lt_two_pow _

private theorem gather_at (M : F2Mat k k) (a : Fin k → Bool)
    (h : toNatBits a < (layoutGather M).size) :
    (layoutGather M)[toNatBits a] = toNatBits (f2MatVec M a) := by
  simp only [layoutGather, Array.getElem_ofFn, testBitNat_toNatBits, Fin.isLt, ↓reduceDIte]

theorem layoutGather_nodup (P : F2HypercubePerm k) : (layoutGather P.fwdMat).toList.Nodup := by
  apply List.nodup_iff_eq_of_getElem_eq.mpr
  intro i j hi hj eq
  simp only [Array.length_toList, layoutGather_size] at hi hj
  simp only [layoutGather, Array.toList_ofFn, List.getElem_ofFn] at eq
  have same := congrArg (f2MatVec P.invMat) (toNatBits_inj eq)
  rw [P.left_inv, P.left_inv] at same
  exact (pack_address i hi).symm.trans ((congrArg toNatBits same).trans (pack_address j hj))

/-- A rectangular hardware layout with as many coordinate bits as logical
bits uses this lowering on its concatenated matrix. Singular maps may
broadcast in the forward direction, but require accumulation in reverse. -/
@[expose] def layoutNet (r : Sig.Regime) (M : F2Mat k k) : HNet Sig :=
  permNet r (2 ^ k) (layoutGather M)

theorem layoutNet_zero_residuals (r : Sig.Regime) (M : F2Mat k k) :
    (toOptic #[] (layoutNet (Sig := Sig) r M)).residuals = [] :=
  linear_zero_residuals _ rfl

theorem evalLayoutNet (r : Sig.Regime) (M : F2Mat k k) (x : List (Sig.Carrier r))
    (hx : x.length = 2 ^ k) :
    ∃ v, evalRegime r (layoutNet (Sig := Sig) r M) x = some v ∧
      ∀ a : Fin k → Bool, v (2 ^ k + toNatBits a) =
        x[toNatBits (f2MatVec M a)]?.getD (Sig.ring r).zero := by
  obtain ⟨v, ev, read⟩ := evalRegime_permNet (Sig := Sig) r _ _ x hx (layoutGather_bound M)
  refine ⟨v, ev, fun a => ?_⟩
  have ha : toNatBits a < (layoutGather M).size := by
    rw [layoutGather_size]; exact toNatBits_lt_two_pow a
  have h := read ⟨_, ha⟩
  simp only [Fin.getElem_fin, gather_at] at h
  exact h

theorem distributedLayout_readback (r : Sig.Regime) {a t w b : Nat}
    (L : F2DistributedLayout a t w b (a+t+w+b))
    (x : List (Sig.Carrier r)) (hx : x.length = 2 ^ (a+t+w+b)) :
    ∃ v, evalRegime r (layoutNet (Sig := Sig) r L.toMat) x = some v ∧
      ∀ reg thr wrp blk, v (2 ^ (a+t+w+b) +
        toNatBits (F2DistributedLayout.packCoords reg thr wrp blk)) =
        x[toNatBits (L.apply reg thr wrp blk)]?.getD (Sig.ring r).zero := by
  obtain ⟨v, ev, read⟩ := evalLayoutNet (Sig := Sig) r L.toMat x hx
  refine ⟨v, ev, fun reg thr wrp blk => ?_⟩
  rw [L.apply_eq_toMat, read]

/-- The output table actually evaluated by the edge interpolates to the
inverse-index pullback for every challenge, including non-Boolean points. -/
theorem evalLayoutNet_mle (r : Sig.Regime) (M : F2Mat k k) (det : detF2 M = true)
    (x : List (Sig.Carrier r)) (hx : x.length = 2 ^ k) :
    ∃ v, evalRegime r (layoutNet (Sig := Sig) r M) x = some v ∧
      ∀ z, f2LinearLayoutMlePullback (Sig.ring r) ⟨M⟩
          (fun a => x[toNatBits a]?.getD (Sig.ring r).zero) z =
        some (mle (Sig.ring r) (fun a : Fin k → Bool => v (2 ^ k + toNatBits a)) z) := by
  obtain ⟨v, ev, read⟩ := evalLayoutNet (Sig := Sig) r M x hx
  refine ⟨v, ev, fun z => ?_⟩
  rw [f2LinearLayout_mle_pullback_exact _ _ det]
  simp only [read]

private theorem dot_single (r : Sig.Regime) (ws : List Nat) (u v : RegimeAssign Sig r)
    (w : Nat) (nd : ws.Nodup) (hw : w ∈ ws)
    (basis : ∀ i ∈ ws, v i = if i = w then (Sig.ring r).one else (Sig.ring r).zero) :
    dotPorts (Sig := Sig) r ws u v = u w := by
  let C := Sig.ring r
  have aux : ∀ (l : List Nat) (z : Sig.Carrier r), l.Nodup →
      (∀ i ∈ l, v i = if i = w then C.one else C.zero) →
      l.foldl (fun a i => C.add a (C.mul (u i) (v i))) z =
        if w ∈ l then C.add z (u w) else z := by
    intro l
    induction l with
    | nil => simp
    | cons i l ih =>
      intro z h b
      obtain ⟨out, tail⟩ := List.nodup_cons.mp h
      rw [List.foldl_cons, ih _ tail (fun j hj => b j (List.mem_cons_of_mem i hj)),
        b i List.mem_cons_self]
      by_cases e : i = w
      · subst i; simp [out, C.mul_one]
      · simp [e, Ne.symm e, C.mul_zero, C.add_zero]
  exact (aux ws C.zero nd basis).trans ((ite_eq_left hw).trans (C.zero_add _))

/-- Probe the actual generated reverse program with each basis tangent.
Uniqueness of the successful run gives all inverse addresses in one assignment. -/
theorem layoutNet_vjp (r : Sig.Regime) (P : F2HypercubePerm k) (v q : RegimeAssign Sig r) :
    let net := layoutNet (Sig := Sig) r P.fwdMat
    ∃ grad, evalRegime r (toOptic #[] net).rev (net.outputs.map q) = some grad ∧
      ∀ a : Fin k → Bool, grad (toNatBits a) = q (2 ^ k + toNatBits (f2MatVec P.invMat a)) := by
  let n := 2 ^ k
  let g := layoutGather P.fwdMat
  let net := layoutNet (Sig := Sig) r P.fwdMat
  have z : (toOptic #[] net).residuals = [] := layoutNet_zero_residuals _ _
  obtain ⟨grad, run, _⟩ := reverse_correct r #[] net v v q
  rw [z, List.map_nil, List.nil_append] at run
  refine ⟨grad, run, fun a => ?_⟩
  let b := f2MatVec P.invMat a
  let dx : RegimeAssign Sig r := fun i =>
    if i = toNatBits a then (Sig.ring r).one else (Sig.ring r).zero
  obtain ⟨grad', run', dual⟩ := reverse_correct r #[] net v dx q
  rw [z, List.map_nil, List.nil_append, run] at run'
  cases Option.some.inj run'
  have dst : net.outputs = (List.range g.size).map (n + ·) := rfl
  have nd : net.outputs.Nodup := by
    rw [dst, List.nodup_iff_pairwise_ne, List.pairwise_map]
    exact List.Pairwise.imp (fun h he => h (Nat.add_left_cancel he)) List.nodup_range
  have hb : toNatBits b < g.size := by
    rw [layoutGather_size]; exact toNatBits_lt_two_pow b
  have out : n + toNatBits b ∈ net.outputs := by
    rw [dst]; exact List.mem_map.mpr ⟨_, List.mem_range.mpr hb, rfl⟩
  have inp : toNatBits a ∈ net.inputs := List.mem_range.mpr (toNatBits_lt_two_pow a)
  rw [dot_single r _ _ _ _ (show net.inputs.Nodup from List.nodup_range) inp
      (fun _ _ => rfl), dot_single r _ _ _ _ nd out] at dual
  · exact dual.symm
  intro i hi
  rw [dst] at hi
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
  have hj' := List.mem_range.mp hj
  have hit : g[toNatBits b] = toNatBits a := by
    rw [gather_at, P.right_inv]
  have iffHit : g[j] = toNatBits a ↔ j = toNatBits b :=
    ⟨fun h => (layoutGather_nodup P).eq_of_getElem_eq
      (by simpa only [Array.length_toList] using hj')
      (by simpa only [Array.length_toList] using hb)
      (by simpa only [Array.getElem_toList] using h.trans hit.symm),
     fun h => by subst j; exact hit⟩
  have tangent := jvpRegime_permNet (Sig := Sig) r n g v dx
    (layoutGather_bound P.fwdMat) ⟨j, hj'⟩
  change jvpRegime r net v dx (n+j) = dx g[j] at tangent
  rw [tangent]
  simp only [dx, iffHit, Nat.add_left_cancel_iff]

/-- Compile a single phase for both directions. The synthesized shear is
self-inverse, so the consuming worker reuses the very same boundary table.
Reject a phase which would alias words or serialize bank accesses. -/
@[expose] def compileSwizzledTile (r : Sig.Regime) {b s m : Nat}
    (B : F2Rect b k) (S : F2Rect s k) (A : F2Rect k m) :
    Option (HNet Sig × DiffGraph (Sig.Carrier r)) :=
  let L := synthesizeXorLayout b s k m B S A
  let M := L.mat
  if checkSafeSwizzledBankConflict B S M A then
    let g := layoutGather M
    some (permNet r (2 ^ k) g, packHg (2 ^ k) (List.range (2 ^ k)) g.toList [])
  else none

/-- One modeled wavefront per phase. The two compiled representations
agree on the whole primal table and the emitted reverse program returns
the same table permutation on cotangents. The worker accepts every
positive tile width, independently of the scalar ring. -/
theorem compileSwizzledTile_sound (r : Sig.Regime) {b s m : Nat}
    (B : F2Rect b k) (S : F2Rect s k) (A : F2Rect k m)
    (net : HNet Sig) (worker : DiffGraph (Sig.Carrier r))
    (ok : compileSwizzledTile r B S A = some (net, worker)) :
    let M := synthesizeXorSwizzle b s k m B S A
    let phys := f2MatMul M A
    net = layoutNet r M ∧ (toOptic #[] net).residuals = [] ∧
    phaseBankConflictWavefronts (f2MatMul B phys) (f2MatMul (f2RectVStack B S) phys) = 1 ∧
    (∀ i j, f2MatVec (f2MatMul B phys) i = f2MatVec (f2MatMul B phys) j →
      f2MatVec phys i = f2MatVec phys j) ∧
    ∀ (tile : Nat) (_ : 0 < tile) (x : Array (Sig.Carrier r)) (_ : x.size = 2 ^ k),
      ∃ v y, evalRegime r net x.toList = some v ∧
        evalSsaMimd (runGateSsa (Sig.ring r)) tile worker x = some y ∧
        y.size = 2 ^ k ∧
        (∀ a : Fin k → Bool, y[toNatBits a]? = some (v (2 ^ k + toNatBits a))) ∧
        (∀ i, y[toNatBits (f2MatVec A i)]? = x[toNatBits (f2MatVec phys i)]?) ∧
        (∀ z, f2LinearLayoutMlePullback (Sig.ring r) ⟨M⟩
          (fun a => x[toNatBits a]?.getD (Sig.ring r).zero) z =
          some (mle (Sig.ring r) (fun a : Fin k → Bool => v (2 ^ k + toNatBits a)) z)) ∧
        ∀ q : RegimeAssign Sig r, ∃ grad,
          evalRegime r (toOptic #[] net).rev (net.outputs.map q) = some grad ∧
          (∀ a : Fin k → Bool, grad (toNatBits a) = q (2 ^ k + toNatBits (f2MatVec M a))) ∧
          ∀ i, grad (toNatBits (f2MatVec A i)) = q (2 ^ k + toNatBits (f2MatVec phys i)) := by
  let M := synthesizeXorSwizzle b s k m B S A
  dsimp only [compileSwizzledTile] at ok
  rw [← synthesizeXorSwizzle] at ok
  split at ok
  · rename_i safe
    cases Option.some.inj ok
    obtain ⟨P, _, fwd, back⟩ := synthesizeXorSwizzle_compile B S A
    obtain ⟨_, _, _, unique⟩ := checkSafeSwizzledBankConflict_sound B S M A safe
    refine ⟨rfl, layoutNet_zero_residuals r M, safeSwizzle_one_wavefront B S M A safe, unique, ?_⟩
    intro tile ht x hx
    have len : x.toList.length = 2 ^ k := by rw [Array.length_toList, hx]
    have det := ((checkSafeSwizzledBankConflict_iff B S M A).mp safe).1
    obtain ⟨v, ev, interp⟩ := evalLayoutNet_mle (Sig := Sig) r M det x.toList len
    obtain ⟨v', ev', read⟩ := evalLayoutNet (Sig := Sig) r M x.toList len
    rw [ev] at ev'
    cases Option.some.inj ev'
    have nd : (layoutGather M).toList.Nodup := by
      have h := layoutGather_nodup P
      rw [fwd] at h
      exact h
    have run := evalSsaMimd_gather (runGateSsa (Sig.ring r)) tile _ _ x (Sig.ring r).zero
      ht hx (layoutGather_bound M) nd
    refine ⟨v, _, ev, run, by rw [Array.size_map, layoutGather_size], ?_, ?_, ?_, ?_⟩
    · intro a
      have h : toNatBits a < (layoutGather M).size := by
        rw [layoutGather_size]; exact toNatBits_lt_two_pow a
      rw [Array.getElem?_map, Array.getElem?_eq_getElem h, gather_at, read, Array.getElem?_toList]
      rfl
    · intro i
      have ha : toNatBits (f2MatVec A i) < (layoutGather M).size := by
        rw [layoutGather_size]; exact toNatBits_lt_two_pow _
      have hb : toNatBits (f2MatVec M (f2MatVec A i)) < x.size := by
        rw [hx]; exact toNatBits_lt_two_pow _
      rw [f2MatVec_mul, Array.getElem?_map, Array.getElem?_eq_getElem ha, gather_at,
        Option.map_some, Array.getElem?_eq_getElem hb]
      rfl
    · simpa only [Array.getElem?_toList] using interp
    · intro q
      have rev := layoutNet_vjp r P v q
      rw [fwd, back] at rev
      obtain ⟨grad, runRev, atAddr⟩ := rev
      refine ⟨grad, runRev, atAddr, fun i => ?_⟩
      rw [f2MatVec_mul]
      exact atAddr _
  · contradiction

/-- The transposed wave64 read really enters the checked compiler. -/
theorem wave64_tile_compiles (Sig : AlgSig) (r : Sig.Regime) :
    (compileSwizzledTile (Sig := Sig) r gpu32BankProj gpu8SegProj
      gpuWave64TransposedPhase).isSome = true := by
  dsimp only [compileSwizzledTile]
  rw [← synthesizeXorSwizzle, ite_eq_left wave64_synthesized_safe]
  rfl

end Aurora.Exec.OpenHypergraph
end
