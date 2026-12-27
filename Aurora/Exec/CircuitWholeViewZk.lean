module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Exec.CircuitDynamic
public import Aurora.Exec.CircuitSigmaView
public import Aurora.Exec.CircuitField
public import Aurora.Exec.WhirInverse384

/-!
# Whole-view multi-stage `[f_wit, f_mask]` zero-knowledge bijection

Wave-2 `CircuitDynamic` commits two Stage-0 tables `[f_wit, f_mask]` with
per-row 384-bit leaf salts:
1. `f_wit` holds the `s.numWires` private wires on `0 .. s.numWires - 1`,
   the zerocheck and `SealC` response pads on `s.numWires .. s.base + 6`
   (inside the low half `0 .. 2^(s.depth - 1) - 1`), and independent
   high-half (`x_{top} = 1`) Stage-0 LCH coset pads on
   `2^(s.depth - 1) .. 2^s.depth - 1`.
2. `f_mask` holds a full-cube companion mask across `0 .. 2^s.depth - 1`.
   After sending `sigma := fastTotal l.terms f_mask` and squeezing nonzero
   `γ := Scaled384.outside (maskBatchSeed seed o z sigma)`, the scheduled
   WHIR recursion runs on `comb := weighted [1, γ] [f_wit, f_mask]`.

This module constructs the search-free Frobenius inverse `gf192InvExec` on
`GF192Word`, proves the companion-mask translation laws (`sigma` and `γ`
invariance, pointwise equality of `comb` across the entire `2^s.depth` cube,
and identical multi-stage WHIR messages, roots, OOD answers, query indices,
and `[1, γ]` folded Stage-0 answers), and proves the constructive high-half
LCH coset pad translation making even the raw Stage-0 opened 2-table coset
rows `[row_wit(qIdx), row_mask(qIdx)]` pointwise identical via an involutive
bijection on the ideal `(f_wit pads, f_mask)` space.
-/

set_option autoImplicit false
set_option backward.match.sparseCases false
public section

namespace Aurora.Exec.Circuit384

open Aurora.Prelude Aurora.Exec.FieldsSoA Aurora.Exec.KeccakDuplexMerkle
open Aurora.Exec.FieldsSoA.Additive (scalar horner_plus)
open Aurora.Exec.Scaled (W Tab Payload limbs weighted mle mix width remain deepPoint codePoint)
open Aurora.Exec.Scaled.Lch (basis factors twiddle coordinate pointFrom deepFrom prepare)
open Aurora.Exec.Scaled384 (SaltSource commitSalted oracleSalted cosetPoint cosetIndex
  inverseCoset inverseCosetBuffer Stage stageCount indices makeStage continueWith shifted fresh
  reveal leafDigests proveScheduledSalted runSCFolded replaySC childSalted)
open Aurora.Proof.ProvableCircuit
open Aurora.Proof.PresSquares (playState)

/-! ## 1. Constructive Frobenius inverse in `GF192Word` (`0` axioms, `0` search) -/

/-- Constructive `191`-step Frobenius cofactor `x^(2^(n+1) - 2)` witnessing
`invFactor C sq n x * x * x = iterate sq (n + 1) x` in `O(n)` operations. -/
@[expose] def Frobenius.invFactor {R : Type} (C : CommRingModel R) (sq : R → R) :
    Nat → R → R
  | 0, _ => C.one
  | n + 1, x =>
    let sx := sq x
    C.mul (invFactor C sq n sx) sx

theorem Frobenius.invFactor_spec {R : Type} (C : CommRingModel R) (sq : R → R)
    (square : ∀ x, sq x = C.mul x x) (n : Nat) (x : R) :
    C.mul (C.mul (Frobenius.invFactor C sq n x) x) x = Frobenius.iterate sq (n + 1) x := by
  induction n generalizing x with
  | zero =>
    dsimp only [Frobenius.invFactor, Frobenius.iterate]
    rw [C.one_mul, ← square]
  | succ n ih =>
    change C.mul (C.mul (C.mul (Frobenius.invFactor C sq n (sq x)) (sq x)) x) x =
      Frobenius.iterate sq (n + 1) (sq x)
    rw [C.mul_assoc (C.mul (Frobenius.invFactor C sq n (sq x)) (sq x)) x x, ← square x, ih (sq x)]

/-- Constructive multiplicative inverse on `GF192Word` (`0 ↦ 0`, `γ ↦ γ^(2^192 - 2)`). -/
@[expose] def gf192InvExec (x : W) : W :=
  Frobenius.invFactor gf192RingModel gf192SqExec 191 x

-- Direct executable ring laws on `GF192Word` avoiding `CommRingModel` projection mismatches.
private theorem gf192_add_assoc (a b c : W) :
    gf192AddExec (gf192AddExec a b) c = gf192AddExec a (gf192AddExec b c) :=
  gf192RingModel.add_assoc a b c

private theorem gf192_add_comm (a b : W) : gf192AddExec a b = gf192AddExec b a :=
  gf192RingModel.add_comm a b

private theorem gf192_add_zero (a : W) : gf192AddExec a gf192Zero = a :=
  gf192RingModel.add_zero a

private theorem gf192_zero_add (a : W) : gf192AddExec gf192Zero a = a :=
  gf192RingModel.zero_add a

private theorem gf192_add_self (a : W) : gf192AddExec a a = gf192Zero :=
  gf192RingModel.add_left_neg a

private theorem gf192_mul_assoc (a b c : W) :
    gf192MulExec (gf192MulExec a b) c = gf192MulExec a (gf192MulExec b c) :=
  gf192RingModel.mul_assoc a b c

private theorem gf192_mul_comm (a b : W) : gf192MulExec a b = gf192MulExec b a :=
  gf192RingModel.mul_comm a b

private theorem gf192_mul_one (a : W) : gf192MulExec a gf192One = a :=
  gf192RingModel.mul_one a

private theorem gf192_one_mul (a : W) : gf192MulExec gf192One a = a :=
  gf192RingModel.one_mul a

private theorem gf192_mul_zero (a : W) : gf192MulExec a gf192Zero = gf192Zero :=
  gf192RingModel.mul_zero a

private theorem gf192_zero_mul (a : W) : gf192MulExec gf192Zero a = gf192Zero :=
  gf192RingModel.zero_mul a

private theorem gf192_left_distrib (a b c : W) :
    gf192MulExec a (gf192AddExec b c) =
      gf192AddExec (gf192MulExec a b) (gf192MulExec a c) :=
  gf192RingModel.left_distrib a b c

private theorem gf192_right_distrib (a b c : W) :
    gf192MulExec (gf192AddExec a b) c =
      gf192AddExec (gf192MulExec a c) (gf192MulExec b c) :=
  gf192RingModel.right_distrib a b c

private theorem gf192_add_four (a b c d : W) :
    gf192AddExec (gf192AddExec a b) (gf192AddExec c d) =
      gf192AddExec (gf192AddExec a c) (gf192AddExec b d) :=
  (gf192RingModel.add_four_interchange a b c d).symm

theorem gf192InvExec_zero : gf192InvExec gf192Zero = gf192Zero := by
  dsimp only [gf192InvExec, Frobenius.invFactor]
  have h0 : gf192SqExec gf192Zero = gf192Zero :=
    (gf192SqExec_eq_mul_self gf192Zero).trans (gf192_mul_zero gf192Zero)
  rw [h0]
  exact gf192_mul_zero _

/-- Every nonzero `GF192Word` has `gf192InvExec γ` as its two-sided inverse. -/
theorem gf192InvExec_mul (γ : W) (hγ : γ ≠ gf192Zero) :
    gf192MulExec γ (gf192InvExec γ) = gf192One ∧
    gf192MulExec (gf192InvExec γ) γ = gf192One := by
  let u := gf192InvExec γ
  have h : gf192MulExec (gf192MulExec u γ) γ = γ :=
    (Frobenius.invFactor_spec gf192RingModel gf192SqExec gf192SqExec_eq_mul_self 191 γ).trans
      (Frobenius.period γ)
  have idem : gf192SqExec (gf192MulExec u γ) = gf192MulExec u γ := by
    rw [gf192SqExec_eq_mul_self, ← gf192_mul_assoc,
      gf192_mul_comm (gf192MulExec u γ) u, gf192_mul_assoc u, h]
  rcases Frobenius.fixed (gf192MulExec u γ) idem with z | inv
  · rw [z, gf192_zero_mul] at h
    exact False.elim (hγ h.symm)
  · exact ⟨(gf192_mul_comm γ u).trans inv, inv⟩

theorem gf192MulExec_inv_right (γ : W) (hγ : γ ≠ gf192Zero) :
    gf192MulExec γ (gf192InvExec γ) = gf192One :=
  (gf192InvExec_mul γ hγ).1

theorem gf192MulExec_inv_left (γ : W) (hγ : γ ≠ gf192Zero) :
    gf192MulExec (gf192InvExec γ) γ = gf192One :=
  (gf192InvExec_mul γ hγ).2

/-! ## 2. Companion-mask translation (`sigma`, `γ`, `comb`, and multi-stage WHIR invariance) -/

/-- Translate the Stage-0 companion mask table `f_mask` from `f_a` to `f_b` at
combiner `γ`: `f_mask'(i) = f_mask(i) + γ⁻¹ * (f_a(i) + f_b(i))`. -/
@[expose] def translateCompanionMask (γ : W) (f_a f_b f_mask : Tab) : Tab :=
  fun i => gf192AddExec (f_mask i)
    (gf192MulExec (gf192InvExec γ) (gf192AddExec (f_a i) (f_b i)))

/-- Swapping `(f_a, f_b)` recovers `f_mask` pointwise (`TV = 0` bijection on uniform `f_mask`). -/
theorem translateCompanionMask_involutive (γ : W) (f_a f_b f_mask : Tab) (i : Nat) :
    translateCompanionMask γ f_b f_a (translateCompanionMask γ f_a f_b f_mask) i = f_mask i := by
  dsimp only [translateCompanionMask]
  rw [gf192_add_comm (f_b i) (f_a i), gf192_add_assoc, gf192_add_self, gf192_add_zero]

theorem translateCompanionMask_involutive_tab (γ : W) (f_a f_b f_mask : Tab) :
    translateCompanionMask γ f_b f_a (translateCompanionMask γ f_a f_b f_mask) = f_mask :=
  funext (translateCompanionMask_involutive γ f_a f_b f_mask)

theorem total_add_tab (ws : Scaled.Weights) (f g : Tab) :
    Scaled.total ws (fun i => gf192AddExec (f i) (g i)) =
      gf192AddExec (Scaled.total ws f) (Scaled.total ws g) := by
  induction ws with
  | nil => exact (gf192_add_zero gf192Zero).symm
  | cons t ws ih =>
    obtain ⟨c, xs⟩ := t
    rw [Scaled.total, Scaled.total, Scaled.total, ih, Scaled.mle_add,
      gf192_left_distrib, gf192_add_four]

theorem total_scale_tab (ws : Scaled.Weights) (k : W) (f : Tab) :
    Scaled.total ws (fun i => gf192MulExec k (f i)) =
      gf192MulExec k (Scaled.total ws f) := by
  induction ws with
  | nil => exact (gf192_mul_zero k).symm
  | cons t ws ih =>
    obtain ⟨c, xs⟩ := t
    rw [Scaled.total, Scaled.total, ih, Scaled.mle_scale, gf192_left_distrib,
      ← gf192_mul_assoc c k, gf192_mul_comm c k, gf192_mul_assoc k c]

/-- Two witness tables satisfying the same terminal linear constraint `l.eval f = 0`
have vanishing difference under `Scaled.total l.terms`. -/
theorem total_diff_eq_zero_of_eval_zero (l : Lin) (f_a f_b : Tab)
    (ha : l.eval f_a = gf192Zero) (hb : l.eval f_b = gf192Zero) :
    Scaled.total l.terms (fun i => gf192AddExec (f_a i) (f_b i)) = gf192Zero := by
  have ea : Scaled.total l.terms f_a = l.offset := (gf192RingModel.neg_unique ha).symm
  have eb : Scaled.total l.terms f_b = l.offset := (gf192RingModel.neg_unique hb).symm
  rw [total_add_tab, ea, eb, gf192_add_self]

/-- `sigma` invariance under `translateCompanionMask`: both `Scaled.total` and
`Scaled.Gruen.fastTotal` evaluate `f_mask'` to the exact same `sigma` as `f_mask`. -/
theorem translateCompanionMask_total_eq (l : Lin) (γ : W) (f_a f_b f_mask : Tab)
    (ha : l.eval f_a = gf192Zero) (hb : l.eval f_b = gf192Zero) :
    Scaled.total l.terms (translateCompanionMask γ f_a f_b f_mask) =
      Scaled.total l.terms f_mask := by
  unfold translateCompanionMask
  rw [total_add_tab, total_scale_tab, total_diff_eq_zero_of_eval_zero l f_a f_b ha hb,
    gf192_mul_zero, gf192_add_zero]

theorem translateCompanionMask_fastTotal_eq (l : Lin) (γ : W) (f_a f_b f_mask : Tab)
    (ha : l.eval f_a = gf192Zero) (hb : l.eval f_b = gf192Zero) :
    Scaled.Gruen.fastTotal l.terms (translateCompanionMask γ f_a f_b f_mask) =
      Scaled.Gruen.fastTotal l.terms f_mask := by
  rw [Scaled.Gruen.fastTotal_eq, Scaled.Gruen.fastTotal_eq]
  exact translateCompanionMask_total_eq l γ f_a f_b f_mask ha hb

/-- `sigma`, `maskBatchSeed`, and `γ` are all invariant under `translateCompanionMask`. -/
theorem translateCompanionMask_gamma_eq (l : Lin) (seed : Digest384) (o : Opening W)
    (z : Response) (f_a f_b f_mask : Tab)
    (ha : l.eval f_a = gf192Zero) (hb : l.eval f_b = gf192Zero) :
    let sigma := Scaled.Gruen.fastTotal l.terms f_mask
    let mSeed := maskBatchSeed seed o z sigma
    let γ := Scaled384.outside mSeed
    let f_mask' := translateCompanionMask γ f_a f_b f_mask
    let sigma' := Scaled.Gruen.fastTotal l.terms f_mask'
    sigma' = sigma ∧
    maskBatchSeed seed o z sigma' = mSeed ∧
    Scaled384.outside (maskBatchSeed seed o z sigma') = γ := by
  intro sigma mSeed γ f_mask' sigma'
  have hsig : sigma' = sigma := translateCompanionMask_fastTotal_eq l γ f_a f_b f_mask ha hb
  refine ⟨hsig, ?_, ?_⟩
  · rw [hsig]
  · rw [hsig]

/-- Exact pointwise combined-table identity across the entire `2^s.depth` cube
(and all `i : Nat`) for any nonzero combiner `γ`. -/
theorem weighted_translateCompanionMask (γ : W) (hγ : γ ≠ gf192Zero)
    (f_a f_b f_mask : Tab) (i : Nat) :
    weighted [gf192One, γ] [f_b, translateCompanionMask γ f_a f_b f_mask] i =
      weighted [gf192One, γ] [f_a, f_mask] i := by
  dsimp only [weighted, translateCompanionMask]
  rw [gf192_one_mul, gf192_one_mul, gf192_add_zero, gf192_add_zero,
    gf192_left_distrib γ, ← gf192_mul_assoc γ (gf192InvExec γ),
    gf192MulExec_inv_right γ hγ, gf192_one_mul,
    gf192_add_comm (gf192MulExec γ (f_mask i)),
    gf192_add_assoc (f_a i) (f_b i),
    ← gf192_add_assoc (f_b i) (f_a i), gf192_add_comm (f_b i) (f_a i),
    gf192_add_assoc (f_a i) (f_b i), ← gf192_add_assoc (f_b i) (f_b i),
    gf192_add_self (f_b i), gf192_zero_add]

theorem weighted_translateCompanionMask_tab (γ : W) (hγ : γ ≠ gf192Zero)
    (f_a f_b f_mask : Tab) :
    weighted [gf192One, γ] [f_b, translateCompanionMask γ f_a f_b f_mask] =
      weighted [gf192One, γ] [f_a, f_mask] :=
  funext (weighted_translateCompanionMask γ hγ f_a f_b f_mask)

private theorem ordered_lt_local {n lo : Nat} {xs : List Nat}
    (ok : Steiner384.ordered n lo xs = true) : ∀ i ∈ xs, i < n := by
  induction xs generalizing lo with
  | nil => exact fun _ h => nomatch h
  | cons x xs ih =>
    simp only [Steiner384.ordered, Bool.and_eq_true, decide_eq_true_eq] at ok
    exact List.forall_mem_cons.mpr ⟨ok.1.2, ih ok.2⟩

private theorem zip_map_self {α β : Type} (g : α → β) (xs : List α) :
    xs.zip (xs.map g) = xs.map (fun x => (x, g x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.map_cons, List.zip_cons_cons, ih, List.map_cons]

private theorem packSteiner384_height (t : FlatMerkleTree384) (arr : Array Nat) :
    (packSteiner384 t arr).height = t.height := rfl

private theorem packSteiner384_indices (t : FlatMerkleTree384) (arr : Array Nat) :
    (packSteiner384 t arr).indices = arr := rfl

private theorem reveal_rows (o : Scaled384.Oracle) (is : List Nat) :
    (reveal o is).rows = is.map o.row := rfl

private theorem reveal_salts (o : Scaled384.Oracle) (is : List Nat) :
    (reveal o is).salts = is.map o.salt := rfl

private theorem reveal_path (o : Scaled384.Oracle) (is : List Nat) :
    (reveal o is).path = packSteiner384 o.tree is.toArray := rfl

private theorem makeStage_opening (n rate q : Nat) (s : Digest384) (msgs : Scaled.Rounds)
    (o : Scaled384.Oracle) (g : Tab) (root : Digest384) :
    (makeStage n rate q s msgs o g root).opening =
      reveal o (indices n rate q s root (mle (deepPoint n (Scaled384.outside (Scaled384.draw s root))) g)) := rfl

/-- Whenever `[f_b, f_mask']` and `[f_a, f_mask]` produce the same combined table
`comb := weighted [1, γ] ...`, `proveScheduledSalted` produces:
- identical Stage-0 Gruen sumcheck messages, Stage-1 root, DEEP OOD evaluation,
  sampled query index list `qs`, and `[1, γ]` folded Stage-0 answers (`shifted`),
- bit-for-bit identical recursive stages `1, 2, ...` (`stages_b.tail = stages_a.tail`).
If in addition `tree_b.row qIdx = tree_a.row qIdx` on `qs`, then even Stage 0's
opened 2-table rows, leaf salts, and leaf digests are identical. -/
theorem proveScheduledSalted_same_comb (salts : SaltSource) (fuel m rate q : Nat)
    (mSeed : Digest384) (ws : Scaled.Weights) (γ : W) (f_a f_mask f_b f_mask' : Tab)
    (hq : 0 < q)
    (hcomb : weighted [gf192One, γ] [f_b, f_mask'] = weighted [gf192One, γ] [f_a, f_mask]) :
    let comb_a := weighted [gf192One, γ] [f_a, f_mask]
    let comb_b := weighted [gf192One, γ] [f_b, f_mask']
    let tree_a := commitSalted m rate (salts 0) [f_a, f_mask]
    let tree_b := commitSalted m rate (salts 0) [f_b, f_mask']
    let v := Scaled.total ws comb_a
    let stages_a := proveScheduledSalted salts (fuel + 1) 0 m rate q mSeed ws v
      [gf192One, γ] tree_a comb_a
    let stages_b := proveScheduledSalted salts (fuel + 1) 0 m rate q mSeed ws v
      [gf192One, γ] tree_b comb_b
    let out := runSCFolded (width m) m mSeed ws comb_a
    let s₀ := out.1.foldl Scaled384.scNext mSeed
    let rs₀ := (out.1.scanl Scaled384.scNext mSeed).tail.map CircuitFS.sample
    let n := remain m
    let count := stageCount n rate q
    ∃ a₀ b₀,
      stages_a.head? = some a₀ ∧
      stages_b.head? = some b₀ ∧
      stages_b.tail = stages_a.tail ∧
      b₀.messages = a₀.messages ∧
      b₀.root = a₀.root ∧
      b₀.ood = a₀.ood ∧
      indices n rate count s₀ b₀.root b₀.ood = indices n rate count s₀ a₀.root a₀.ood ∧
      (∀ qIdx < 2^(n + rate),
        Scaled.answer [gf192One, γ] rs₀ (tree_b.row qIdx) =
          Scaled.answer [gf192One, γ] rs₀ (tree_a.row qIdx)) ∧
      shifted n rate count s₀ [gf192One, γ] rs₀ b₀ =
        shifted n rate count s₀ [gf192One, γ] rs₀ a₀ ∧
      ((∀ qIdx ∈ indices n rate count s₀ a₀.root a₀.ood, tree_b.row qIdx = tree_a.row qIdx) →
        b₀.opening.rows = a₀.opening.rows ∧
        b₀.opening.salts = a₀.opening.salts ∧
        b₀.opening.path.height = a₀.opening.path.height ∧
        b₀.opening.path.indices = a₀.opening.path.indices ∧
        leafDigests b₀.opening = leafDigests a₀.opening) := by
  intro comb_a comb_b tree_a tree_b v stages_a stages_b out s₀ rs₀ n count
  have hcb : comb_b = comb_a := hcomb
  obtain ⟨s', ws', rs', hrsLen, _, hrep⟩ := Scaled384.replaySC_runSCFolded (width m) m mSeed ws comb_a
  obtain ⟨_, hsEq, hrsEq⟩ := Scaled384.replaySC_trace hrep
  have hs' : s' = s₀ := hsEq
  have hrs' : rs' = rs₀ := hrsEq
  subst hs' hrs'
  let next := childSalted n rate (salts 1) out.2
  let a₀ := makeStage n rate count s₀ out.1 tree_a out.2 next.tree.root
  let b₀ := makeStage n rate count s₀ out.1 tree_b out.2 next.tree.root
  have hans : ∀ qIdx < 2^(n + rate),
      Scaled.answer [gf192One, γ] rs₀ (tree_b.row qIdx) =
        Scaled.answer [gf192One, γ] rs₀ (tree_a.row qIdx) := by
    intro qIdx hqIdx
    dsimp only [tree_b, tree_a, commitSalted]
    rw [Scaled384.answer_eq_salted (width m) n rate (salts 0) [gf192One, γ] rs₀
          [f_b, f_mask'] hrsLen qIdx hqIdx,
        Scaled384.answer_eq_salted (width m) n rate (salts 0) [gf192One, γ] rs₀
          [f_a, f_mask] hrsLen qIdx hqIdx,
        hcomb]
  have hshift : shifted n rate count s₀ [gf192One, γ] rs₀ b₀ =
      shifted n rate count s₀ [gf192One, γ] rs₀ a₀ := by
    dsimp only [shifted, b₀, a₀, makeStage, reveal]
    rw [zip_map_self, zip_map_self, List.map_map, List.map_map]
    apply List.map_congr_left
    intro qIdx hmem
    obtain ⟨pos, bound⟩ := Scaled384.stageCount_fit hq n rate
    have hlt : qIdx < 2^(n + rate) :=
      ordered_lt_local (Scaled384.indices_ordered_le pos bound s₀ next.tree.root _) qIdx hmem
    dsimp only [Function.comp_def]
    rw [hans qIdx hlt]
  have hcont : continueWith n rate count s₀ [gf192One, γ] rs₀ b₀ ws' (Scaled.total ws' out.2) =
      continueWith n rate count s₀ [gf192One, γ] rs₀ a₀ ws' (Scaled.total ws' out.2) := by
    dsimp only [continueWith, fresh]
    rw [hshift]
    rfl
  refine ⟨a₀, b₀, ?_, ?_, ?_, rfl, rfl, rfl, rfl, hans, hshift, ?_⟩
  · dsimp only [stages_a, proveScheduledSalted, out, v]
    rw [hrep]
    dsimp only
    split <;> rfl
  · dsimp only [stages_b, proveScheduledSalted, out, v]
    rw [hcb, hrep]
    dsimp only
    split <;> rfl
  · dsimp only [stages_b, stages_a, proveScheduledSalted, out, v]
    rw [hcb, hrep]
    dsimp only
    split
    · rfl
    · dsimp only [List.tail_cons]
      rw [show makeStage n rate count s₀ out.1 tree_b out.2 next.tree.root = b₀ from rfl,
          show makeStage n rate count s₀ out.1 tree_a out.2 next.tree.root = a₀ from rfl,
          hcont]
  · intro hrowsEq
    have hr : b₀.opening.rows = a₀.opening.rows := by
      dsimp only [b₀, a₀]
      rw [makeStage_opening, makeStage_opening, reveal_rows, reveal_rows]
      exact List.map_congr_left hrowsEq
    have hs : b₀.opening.salts = a₀.opening.salts := by
      dsimp only [b₀, a₀]
      rw [makeStage_opening, makeStage_opening, reveal_salts, reveal_salts]
      rfl
    have hh : b₀.opening.path.height = a₀.opening.path.height := by
      dsimp only [b₀, a₀]
      rw [makeStage_opening, makeStage_opening, reveal_path, reveal_path,
        packSteiner384_height, packSteiner384_height]
      dsimp only [tree_b, tree_a, commitSalted, oracleSalted]
      rw [buildFlatMerkle384_height _ (n + rate) (Scaled384.rowLeavesSalted_size _ _ _),
          buildFlatMerkle384_height _ (n + rate) (Scaled384.rowLeavesSalted_size _ _ _)]
    have hi : b₀.opening.path.indices = a₀.opening.path.indices := by
      dsimp only [b₀, a₀]
      rw [makeStage_opening, makeStage_opening, reveal_path, reveal_path,
        packSteiner384_indices, packSteiner384_indices]
    have hl : leafDigests b₀.opening = leafDigests a₀.opening := by
      dsimp only [leafDigests]
      rw [hs, hr]
    exact ⟨hr, hs, hh, hi, hl⟩

/-! ## 3. Zero-Mathlib LCH coset basis & constructive high-half coset pad interpolation -/

namespace CosetPad

@[expose] def evalPoly (x : W) (p : List W) : W :=
  horner gf192RingModel x p

private theorem evalPoly_nil (x : W) : evalPoly x [] = gf192Zero := rfl

private theorem evalPoly_cons (x a : W) (as : List W) :
    evalPoly x (a :: as) = gf192AddExec a (gf192MulExec x (evalPoly x as)) := rfl

private theorem evalPoly_plus (x : W) (a b : List W) :
    evalPoly x (Additive.plus a b) = gf192AddExec (evalPoly x a) (evalPoly x b) :=
  horner_plus x a b

@[expose] def polyScale (c : W) : List W → List W
  | [] => []
  | a :: as => gf192MulExec c a :: polyScale c as

@[expose] def polyMul : List W → List W → List W
  | [], _ => []
  | a :: as, q => Additive.plus (polyScale a q) (gf192Zero :: polyMul as q)

@[expose] def polyPad (k : Nat) (p : List W) : List W :=
  p ++ List.replicate (k - p.length) gf192Zero

private theorem plus_length (a b : List W) :
    (Additive.plus a b).length = max a.length b.length := by
  induction a generalizing b with
  | nil => simp [Additive.plus]
  | cons x xs ih =>
    cases b with
    | nil => simp [Additive.plus]
    | cons y ys =>
      rw [Additive.plus, List.length_cons, List.length_cons, List.length_cons, ih]
      omega

private theorem polyScale_length (c : W) (p : List W) :
    (polyScale c p).length = p.length := by
  induction p with
  | nil => rfl
  | cons a as ih => rw [polyScale, List.length_cons, List.length_cons, ih]

private theorem evalPoly_polyScale (c x : W) (p : List W) :
    evalPoly x (polyScale c p) = gf192MulExec c (evalPoly x p) := by
  induction p with
  | nil => exact (gf192_mul_zero c).symm
  | cons a as ih =>
    rw [polyScale, evalPoly_cons, evalPoly_cons, ih, gf192_left_distrib,
      ← gf192_mul_assoc x c, gf192_mul_comm x c, gf192_mul_assoc c x]

private theorem evalPoly_polyMul (x : W) (p q : List W) :
    evalPoly x (polyMul p q) = gf192MulExec (evalPoly x p) (evalPoly x q) := by
  induction p with
  | nil => exact (gf192_zero_mul _).symm
  | cons a as ih =>
    rw [polyMul, evalPoly_plus, evalPoly_polyScale, evalPoly_cons, evalPoly_cons, ih,
      gf192_zero_add, ← gf192_mul_assoc x, gf192_right_distrib]

private theorem polyMul_length_le (p q : List W) (hp : 1 ≤ p.length) (hq : 1 ≤ q.length) :
    (polyMul p q).length ≤ p.length + q.length - 1 := by
  induction p with
  | nil => simp at hp
  | cons a as ih =>
    cases as with
    | nil =>
      rw [polyMul, polyMul, plus_length, polyScale_length]
      simp only [List.length_cons, List.length_nil] at hq ⊢
      omega
    | cons b bs =>
      have sub := ih (by simp)
      rw [polyMul, plus_length, polyScale_length]
      simp only [List.length_cons] at sub hq ⊢
      omega

private theorem polyMul_length_pos (p q : List W) (hp : 1 ≤ p.length) :
    1 ≤ (polyMul p q).length := by
  cases p with
  | nil => simp at hp
  | cons a as =>
    rw [polyMul, plus_length, List.length_cons]
    omega

private theorem evalPoly_replicate_zero (x : W) (n : Nat) :
    evalPoly x (List.replicate n gf192Zero) = gf192Zero := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, evalPoly_cons, ih, gf192_mul_zero, gf192_add_zero]

private theorem evalPoly_polyPad (k : Nat) (x : W) (p : List W) :
    evalPoly x (polyPad k p) = evalPoly x p := by
  unfold polyPad
  generalize k - p.length = m
  induction p with
  | nil => rw [List.nil_append, evalPoly_replicate_zero]; rfl
  | cons a as ih => rw [List.cons_append, evalPoly_cons, evalPoly_cons, ih]

private theorem polyPad_length (k : Nat) (p : List W) (h : p.length ≤ k) :
    (polyPad k p).length = k := by
  simp only [polyPad, List.length_append, List.length_replicate]
  omega

private theorem diff_ne_zero {a b : W} (h : a ≠ b) : gf192AddExec b a ≠ gf192Zero := by
  intro eq
  apply h
  have e := congrArg (fun z => gf192AddExec z a) eq
  rw [gf192_add_assoc, gf192_add_self, gf192_add_zero, gf192_zero_add] at e
  exact e.symm

/-- Agreement of two degree-`< k` polynomials on `k` distinct `GF192Word` points. -/
theorem evalPoly_unique_of_nodup (pts p q : List W)
    (hp : p.length = pts.length) (hq : q.length = pts.length)
    (nd : pts.Nodup) (agree : ∀ x ∈ pts, evalPoly x p = evalPoly x q) :
    p = q := by
  refine horner_agreement gf192RingModel pts p q hp hq (nd.imp ?_) agree
  intro r x hne
  exact ⟨gf192InvExec (gf192AddExec x r), gf192MulExec_inv_left _ (diff_ne_zero hne)⟩

/-- Any polynomial of length `≤ k` vanishing on `k` distinct points is identically zero. -/
theorem evalPoly_zero_of_roots (pts p : List W)
    (hlen : p.length ≤ pts.length) (nd : pts.Nodup)
    (roots : ∀ x ∈ pts, evalPoly x p = gf192Zero) (z : W) :
    evalPoly z p = gf192Zero := by
  let p' := polyPad pts.length p
  have eq : p' = List.replicate pts.length gf192Zero := by
    apply evalPoly_unique_of_nodup pts p' (List.replicate pts.length gf192Zero)
      (polyPad_length _ _ hlen) List.length_replicate nd
    intro x hx
    rw [evalPoly_polyPad, roots x hx, evalPoly_replicate_zero]
  rw [← evalPoly_polyPad pts.length z p, show polyPad pts.length p = p' from rfl, eq,
    evalPoly_replicate_zero]

/-! ### Constructive Newton/Lagrange polynomial interpolation over `GF192Word` -/

@[expose] def polyMulLinear (r : W) (p : List W) : List W :=
  Additive.plus (gf192Zero :: p) (polyScale r p)

private theorem polyMulLinear_length (r : W) (p : List W) :
    (polyMulLinear r p).length = p.length + 1 := by
  rw [polyMulLinear, plus_length, List.length_cons, polyScale_length]
  omega

private theorem evalPoly_polyMulLinear (r x : W) (p : List W) :
    evalPoly x (polyMulLinear r p) = gf192MulExec (gf192AddExec x r) (evalPoly x p) := by
  rw [polyMulLinear, evalPoly_plus, evalPoly_cons, evalPoly_polyScale,
    gf192_zero_add, ← gf192_right_distrib]

@[expose] def vanishPoly : List W → List W
  | [] => [gf192One]
  | r :: rs => polyMulLinear r (vanishPoly rs)

private theorem vanishPoly_length (rs : List W) :
    (vanishPoly rs).length = rs.length + 1 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => rw [vanishPoly, polyMulLinear_length, ih, List.length_cons]

private theorem evalPoly_vanishPoly_mem (x : W) (rs : List W) (h : x ∈ rs) :
    evalPoly x (vanishPoly rs) = gf192Zero := by
  induction rs with
  | nil => cases h
  | cons r rs ih =>
    rw [vanishPoly, evalPoly_polyMulLinear]
    rcases List.mem_cons.mp h with rfl | hmem
    · rw [gf192_add_self, gf192_zero_mul]
    · rw [ih hmem, gf192_mul_zero]

private theorem evalPoly_vanishPoly_ne_zero (x : W) (rs : List W) (h : x ∉ rs) :
    evalPoly x (vanishPoly rs) ≠ gf192Zero := by
  induction rs with
  | nil =>
    rw [vanishPoly, evalPoly_cons, evalPoly_nil, gf192_mul_zero, gf192_add_zero]
    intro bad
    exact absurd (congrArg GF192Word.w0 bad) (by decide)
  | cons r rs ih =>
    rw [vanishPoly, evalPoly_polyMulLinear]
    have hne : x ≠ r := fun eq => h (eq ▸ .head _)
    have hnot : x ∉ rs := fun mem => h (.tail _ mem)
    have h1 : gf192AddExec x r ≠ gf192Zero := diff_ne_zero hne.symm
    have h2 : evalPoly x (vanishPoly rs) ≠ gf192Zero := ih hnot
    intro zero
    exact h2 (gf192_cancel _ gf192Zero (gf192AddExec x r) h1
      ((gf192_mul_comm _ _).trans (zero.trans (gf192_zero_mul _).symm)))

/-- Constructive polynomial interpolation through `pts : List (W × W)`. -/
@[expose] def interpPoly : List (W × W) → List W
  | [] => []
  | (x, y) :: rest =>
    let p := interpPoly rest
    let v := vanishPoly (rest.map Prod.fst)
    let c := gf192MulExec (gf192AddExec y (evalPoly x p)) (gf192InvExec (evalPoly x v))
    Additive.plus p (polyScale c v)

theorem interpPoly_length (pts : List (W × W)) :
    (interpPoly pts).length = pts.length := by
  induction pts with
  | nil => rfl
  | cons pt rest ih =>
    obtain ⟨x, y⟩ := pt
    rw [interpPoly, plus_length, ih, polyScale_length, vanishPoly_length, List.length_map,
      List.length_cons]
    omega

theorem evalPoly_interpPoly (pts : List (W × W)) (nd : (pts.map Prod.fst).Nodup) :
    ∀ pt ∈ pts, evalPoly pt.1 (interpPoly pts) = pt.2 := by
  induction pts with
  | nil => intro _ h; cases h
  | cons hd rest ih =>
    obtain ⟨x, y⟩ := hd
    rw [List.map_cons, List.nodup_cons] at nd
    intro pt hmem
    rw [interpPoly, evalPoly_plus, evalPoly_polyScale]
    let p := interpPoly rest
    let v := vanishPoly (rest.map Prod.fst)
    rcases List.mem_cons.mp hmem with rfl | htail
    · have hnz : evalPoly x v ≠ gf192Zero := evalPoly_vanishPoly_ne_zero x _ nd.1
      rw [gf192_mul_assoc, gf192MulExec_inv_left _ hnz, gf192_mul_one,
        gf192_add_comm y (evalPoly x p), ← gf192_add_assoc, gf192_add_self, gf192_zero_add]
    · have hzero : evalPoly pt.1 v = gf192Zero :=
        evalPoly_vanishPoly_mem pt.1 _ (List.mem_map_of_mem (f := Prod.fst) htail)
      rw [hzero, gf192_mul_zero, gf192_add_zero]
      exact ih nd.2 pt htail

/-! ### Zero-Mathlib LCH normalized subspace polynomials `GPoly` -/

private theorem nodup_map_of_injOn {α β : Type} (f : α → β) (xs : List α)
    (hnd : xs.Nodup) (hinj : ∀ x ∈ xs, ∀ y ∈ xs, f x = f y → x = y) :
    (xs.map f).Nodup := by
  induction xs with
  | nil => exact List.Pairwise.nil
  | cons x xs ih =>
    obtain ⟨hnot, htail⟩ := List.nodup_cons.mp hnd
    refine List.nodup_cons.mpr ⟨?_, ih htail (fun a ha b hb => hinj a (.tail _ ha) b (.tail _ hb))⟩
    intro hmem
    obtain ⟨y, hy, heq⟩ := List.mem_map.mp hmem
    have hyx : y = x := hinj y (.tail _ hy) x (.head _) heq
    exact hnot (hyx ▸ hy)

private theorem getD_map_range' {α : Type} (a : Array α) (s n : Nat) (f : Nat → α)
    (h : a.toList = (List.range' s n).map f) (i : Nat) (hi : i < n) (d : α) :
    a.getD i d = f (s + i) := by
  rw [Array.getD_eq_getD_getElem?, ← Array.getElem?_toList, h]
  simp [hi]

private theorem size_of_toList {α : Type} (a : Array α) (s n : Nat) (f : Nat → α)
    (h : a.toList = (List.range' s n).map f) : a.size = n := by
  have e := congrArg List.length h
  simpa using e

private theorem getD_default_eq {α : Type} (a : Array α) (i : Nat) (h : i < a.size) (d d' : α) :
    a.getD i d = a.getD i d' := by
  simp [Array.getD_eq_getD_getElem?, h]

private theorem normalizeLoop_toList (cur : Array UInt64) (norm : UInt64) (rem : Nat) :
    ∀ (idx : Nat) (out : Array UInt64),
    (lchNormalizeLoop cur norm rem idx out).toList =
      out.toList ++ (List.range' idx rem).map (fun t => gf64MulExec (cur.getD t 0) norm) := by
  induction rem with
  | zero => intro idx out; simp [lchNormalizeLoop]
  | succ rem ih =>
    intro idx out
    rw [lchNormalizeLoop, ih]
    simp [List.range'_succ]

private theorem squareLoop_toList (nrm : Array UInt64) (rem : Nat) :
    ∀ (idx : Nat) (out : Array UInt64),
    (lchSquareMapLoop nrm rem idx out).toList =
      out.toList ++ (List.range' idx rem).map
        (fun t => gf64SqExec (nrm.getD t 0) ^^^ nrm.getD t 0) := by
  induction rem with
  | zero => intro idx out; simp [lchSquareMapLoop]
  | succ rem ih =>
    intro idx out
    rw [lchSquareMapLoop]
    dsimp only
    rw [ih]
    simp [List.range'_succ]

private theorem initLoop_toList (rem : Nat) : ∀ (i : Nat) (acc : Array UInt64),
    (lchInitBasisLoop rem i acc).toList =
      acc.toList ++ (List.range' i rem).map (fun t => (1 : UInt64) <<< UInt64.ofNat t) := by
  induction rem with
  | zero => intro i acc; simp [lchInitBasisLoop]
  | succ rem ih =>
    intro i acc
    rw [lchInitBasisLoop, ih]
    simp [List.range'_succ]

@[expose] def curM : Nat → Nat → UInt64
  | 0, i => (1 : UInt64) <<< UInt64.ofNat i
  | j + 1, i =>
    gf64SqExec (gf64MulExec (curM j i) (gf64InvExec (curM j j))) ^^^
      gf64MulExec (curM j i) (gf64InvExec (curM j j))

@[expose] def nrmM (j i : Nat) : UInt64 :=
  gf64MulExec (curM j i) (gf64InvExec (curM j j))

private theorem buildLoop_get (logN rem : Nat) :
    ∀ (layer : Nat) (cur : Array UInt64) (acc : Array (Array UInt64)),
    layer + rem ≤ logN → acc.size = layer → cur.size = logN →
    (∀ i < logN, cur.getD i 0 = curM layer i) →
    (∀ j < layer, ∀ i < logN, (acc.getD j #[]).getD i 0 = nrmM j i) →
    ∀ j < layer + rem, ∀ i < logN,
      ((lchBuildLayerBasesLoop logN rem layer cur acc).getD j #[]).getD i 0 = nrmM j i := by
  induction rem with
  | zero =>
    intro layer cur acc _ _ _ _ hacc j hj i hi
    rw [lchBuildLayerBasesLoop]
    exact hacc j hj i hi
  | succ rem ih =>
    intro layer cur acc hle hsz hcur hc hacc j hj i hi
    have hlay : layer < logN := by omega
    let normalized := lchNormalizeLoop cur (gf64InvExec (cur.getD layer 1)) logN 0
      (Array.emptyWithCapacity logN)
    let nextCur := lchSquareMapLoop normalized logN 0 (Array.emptyWithCapacity logN)
    have hnl : normalized.toList = (List.range' 0 logN).map
        (fun t => gf64MulExec (cur.getD t 0) (gf64InvExec (cur.getD layer 1))) := by
      show (lchNormalizeLoop cur _ logN 0 (Array.emptyWithCapacity logN)).toList = _
      rw [normalizeLoop_toList]; rfl
    have hnget : ∀ t < logN, normalized.getD t 0 = nrmM layer t := by
      intro t ht
      rw [getD_map_range' _ _ _ _ hnl t ht, Nat.zero_add, hc t ht,
        getD_default_eq cur layer (hcur ▸ hlay) 1 0, hc layer hlay]
      rfl
    have hnsize : normalized.size = logN := size_of_toList _ _ _ _ hnl
    have hcl : nextCur.toList = (List.range' 0 logN).map
        (fun t => gf64SqExec (normalized.getD t 0) ^^^ normalized.getD t 0) := by
      show (lchSquareMapLoop normalized logN 0 (Array.emptyWithCapacity logN)).toList = _
      rw [squareLoop_toList]; rfl
    have hcget : ∀ t < logN, nextCur.getD t 0 = curM (layer + 1) t := by
      intro t ht
      rw [getD_map_range' _ _ _ _ hcl t ht, Nat.zero_add, hnget t ht]
      rfl
    have hcsize : nextCur.size = logN := size_of_toList _ _ _ _ hcl
    have hpush : ∀ j' < layer + 1, ∀ i' < logN,
        ((acc.push normalized).getD j' #[]).getD i' 0 = nrmM j' i' := by
      intro j' hj' i' hi'
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj' with h | h
      · have e : (acc.push normalized).getD j' #[] = acc.getD j' #[] := by
          simp [Array.getD_eq_getD_getElem?, Array.getElem?_push, hsz, Nat.ne_of_lt h]
        rw [e]; exact hacc j' h i' hi'
      · have e : (acc.push normalized).getD j' #[] = normalized := by
          rw [h, ← hsz]; simp [Array.getD_eq_getD_getElem?]
        rw [e, h]; exact hnget i' hi'
    rw [lchBuildLayerBasesLoop]
    exact ih (layer + 1) nextCur (acc.push normalized) (by omega) (by simp [hsz]) hcsize hcget
      hpush j (by omega) i hi

@[expose] def B (j t : Nat) : UInt64 := (basis.getD j #[]).getD t 0

private theorem B_eq (j t : Nat) (hj : j < 64) (ht : t < 64) : B j t = nrmM j t := by
  have hinit : (lchInitBasisLoop 64 0 (Array.emptyWithCapacity 64)).toList =
      (List.range' 0 64).map (fun u => (1 : UInt64) <<< UInt64.ofNat u) := by
    rw [initLoop_toList]; rfl
  exact buildLoop_get 64 64 0 (lchInitBasisLoop 64 0 (Array.emptyWithCapacity 64))
    (Array.emptyWithCapacity 64) (by omega) rfl (size_of_toList _ _ _ _ hinit)
    (fun u hu => by rw [getD_map_range' _ _ _ _ hinit u hu, Nat.zero_add]; rfl)
    (fun _ h => absurd h (Nat.not_lt_zero _)) j hj t ht

private theorem factors_eq (j : Nat) (hj : j < 63) :
    factors.getD j 0 = gf64InvExec (gf64SqExec (B j (j + 1)) ^^^ B j (j + 1)) := by
  unfold factors B
  simp [Array.getD_eq_getD_getElem?, hj]

private theorem scalar_mul_eq (x y : UInt64) :
    scalar (gf64MulExec x y) = gf192MulExec (scalar x) (scalar y) :=
  Additive.scalar_mul x y

private theorem scalar_xor_eq (x y : UInt64) :
    scalar (x ^^^ y) = gf192AddExec (scalar x) (scalar y) :=
  Additive.scalar_xor x y

private theorem scalar_sq_eq (u : UInt64) :
    scalar (gf64SqExec u) = gf192SqExec (scalar u) := by
  rw [gf64SqExec_eq_mul_self, gf192SqExec_eq_mul_self, scalar_mul_eq]

private theorem scalar_inv {x : UInt64} (hx : x ≠ 0) :
    gf192MulExec (scalar x) (scalar (gf64InvExec x)) = gf192One := by
  rw [← scalar_mul_eq, gf64MulExec_inv_right x hx]
  rfl

private theorem beta_zero (t : Nat) (ht : t < 64) :
    scalar (B 0 t) = scalar ((1 : UInt64) <<< UInt64.ofNat t) := by
  have h1 : scalar (gf64InvExec 1) = gf192One := by
    have h := scalar_inv (x := 1) (by decide)
    exact (gf192_one_mul _).symm.trans h
  have h0 : curM 0 0 = 1 := by decide
  rw [B_eq 0 t (by omega) ht, nrmM, scalar_mul_eq, h0, h1, gf192_mul_one]
  rfl

private theorem beta_succ (j t : Nat) (hj : j < 63) (ht : t < 64) :
    scalar (B (j + 1) t) =
      gf192MulExec (scalar (factors.getD j 0))
        (gf192AddExec (gf192SqExec (scalar (B j t))) (scalar (B j t))) := by
  rw [factors_eq j hj, B_eq (j + 1) t (by omega) ht, B_eq j t (by omega) ht,
    B_eq j (j + 1) (by omega) (by omega), nrmM, curM, curM, scalar_mul_eq,
    gf192_mul_comm, scalar_xor_eq, scalar_sq_eq]
  rfl

@[expose] def GPoly : Nat → List W
  | 0 => [gf192Zero, gf192One]
  | j + 1 =>
    polyScale (scalar (factors.getD j 0))
      (Additive.plus (polyMul (GPoly j) (GPoly j)) (GPoly j))

private theorem GPoly_length_bounds (j : Nat) :
    1 ≤ (GPoly j).length ∧ (GPoly j).length ≤ 2^j + 1 := by
  induction j with
  | zero => exact ⟨by decide, by decide⟩
  | succ j ih =>
    rw [GPoly, polyScale_length, plus_length]
    have hpos := polyMul_length_pos (GPoly j) (GPoly j) ih.1
    have hle := polyMul_length_le (GPoly j) (GPoly j) ih.1 ih.1
    rw [Nat.pow_succ]
    omega

private theorem evalPoly_GPoly_zero_layer (z : W) :
    evalPoly z (GPoly 0) = z := by
  rw [GPoly, evalPoly_cons, evalPoly_cons, evalPoly_nil,
    gf192_mul_zero, gf192_add_zero, gf192_mul_one, gf192_zero_add]

private theorem evalPoly_GPoly_zero (j : Nat) :
    evalPoly gf192Zero (GPoly j) = gf192Zero := by
  induction j with
  | zero => exact evalPoly_GPoly_zero_layer gf192Zero
  | succ j ih =>
    rw [GPoly, evalPoly_polyScale, evalPoly_plus, evalPoly_polyMul, ih,
      gf192_mul_zero, gf192_add_zero, gf192_mul_zero]

private theorem evalPoly_GPoly_succ (j : Nat) (x : W) :
    evalPoly x (GPoly (j + 1)) =
      gf192MulExec (scalar (factors.getD j 0))
        (gf192AddExec (gf192SqExec (evalPoly x (GPoly j))) (evalPoly x (GPoly j))) := by
  rw [GPoly, evalPoly_polyScale, evalPoly_plus, evalPoly_polyMul, ← gf192SqExec_eq_mul_self]

private theorem gf192Sq_add (a b : W) :
    gf192SqExec (gf192AddExec a b) = gf192AddExec (gf192SqExec a) (gf192SqExec b) := by
  rw [gf192SqExec_eq_mul_self, gf192SqExec_eq_mul_self, gf192SqExec_eq_mul_self,
    gf192_right_distrib, gf192_left_distrib, gf192_left_distrib, gf192_mul_comm b a,
    gf192_add_assoc (gf192MulExec a a), ← gf192_add_assoc (gf192MulExec a b),
    gf192_add_self, gf192_zero_add]

private theorem evalPoly_GPoly_add (j : Nat) (x y : W) :
    evalPoly (gf192AddExec x y) (GPoly j) =
      gf192AddExec (evalPoly x (GPoly j)) (evalPoly y (GPoly j)) := by
  induction j with
  | zero =>
    rw [evalPoly_GPoly_zero_layer, evalPoly_GPoly_zero_layer, evalPoly_GPoly_zero_layer]
  | succ j ih =>
    rw [evalPoly_GPoly_succ, evalPoly_GPoly_succ, evalPoly_GPoly_succ, ih, gf192Sq_add,
      gf192_add_four, gf192_left_distrib]

@[expose] def sumRange : Nat → (Nat → W) → W
  | 0, _ => gf192Zero
  | r + 1, f => gf192AddExec (sumRange r f) (f r)

private theorem sumRange_zero (r : Nat) (f : Nat → W) (hf : ∀ t < r, f t = gf192Zero) :
    sumRange r f = gf192Zero := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [sumRange, ih (fun t ht => hf t (Nat.lt_succ_of_lt ht)),
      hf r (Nat.lt_succ_self r), gf192_add_zero]

private theorem sumRange_congr (r : Nat) (f g : Nat → W) (h : ∀ t < r, f t = g t) :
    sumRange r f = sumRange r g := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [sumRange, sumRange, ih (fun t ht => h t (Nat.lt_succ_of_lt ht)),
      h r (Nat.lt_succ_self r)]

private theorem sumRange_add_split (a b : Nat) (f : Nat → W) :
    sumRange (a + b) f = gf192AddExec (sumRange a f) (sumRange b (fun u => f (a + u))) := by
  induction b with
  | zero => rw [Nat.add_zero, sumRange, gf192_add_zero]
  | succ b ih => rw [Nat.add_succ, sumRange, sumRange, ih, gf192_add_assoc]

private theorem evalPoly_GPoly_sumRange (l r : Nat) (f : Nat → W) :
    evalPoly (sumRange r f) (GPoly l) = sumRange r (fun t => evalPoly (f t) (GPoly l)) := by
  induction r with
  | zero => exact evalPoly_GPoly_zero l
  | succ r ih => rw [sumRange, sumRange, evalPoly_GPoly_add, ih]

private theorem evalPoly_GPoly_beta (j t : Nat) (hj : j ≤ 63) (ht : t < 64) :
    evalPoly (scalar (B 0 t)) (GPoly j) = scalar (B j t) := by
  induction j with
  | zero => exact evalPoly_GPoly_zero_layer _
  | succ j ih => rw [evalPoly_GPoly_succ, ih (by omega), beta_succ j t (by omega) ht]

@[expose] def xorSel (x : Nat) : Nat → UInt64
  | 0 => 0
  | r + 1 => if x.testBit r then xorSel x r ^^^ ((1 : UInt64) <<< UInt64.ofNat r) else xorSel x r

private theorem bit_toNat (t : Nat) (ht : t < 64) :
    ((1 : UInt64) <<< UInt64.ofNat t).toNat = 2 ^ t := by
  have hall : ∀ k : Fin 64, ((1 : UInt64) <<< UInt64.ofNat k.val).toNat = 2 ^ k.val := by
    decide
  exact hall ⟨t, ht⟩

private theorem mod_two_pow_succ_xor (x r : Nat) :
    x % 2 ^ (r + 1) = (x % 2 ^ r) ^^^ (if x.testBit r then 2 ^ r else 0) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
  by_cases hb : x.testBit r
  · rw [ite_eq_left hb, Nat.testBit_two_pow]
    rcases Nat.lt_trichotomy i r with h | h | h
    · have h1 : i < r + 1 := by omega
      have h2 : ¬ r = i := by omega
      simp [h, h1, h2]
    · subst h; simp [hb]
    · have h1 : ¬ i < r + 1 := by omega
      have h2 : ¬ i < r := by omega
      have h3 : ¬ r = i := by omega
      simp [h1, h2, h3]
  · rw [ite_eq_right hb, Nat.zero_testBit, Bool.xor_false]
    rcases Nat.lt_trichotomy i r with h | h | h
    · have h1 : i < r + 1 := by omega
      simp [h, h1]
    · subst h; simp [hb]
    · have h1 : ¬ i < r + 1 := by omega
      have h2 : ¬ i < r := by omega
      simp [h1, h2]

private theorem xorSel_toNat (x r : Nat) (hr : r ≤ 64) : (xorSel x r).toNat = x % 2 ^ r := by
  induction r with
  | zero => simp [xorSel, Nat.mod_one]
  | succ r ih =>
    have hbit : ((1 : UInt64) <<< UInt64.ofNat r).toNat = 2 ^ r := bit_toNat r (by omega)
    rw [xorSel, mod_two_pow_succ_xor]
    by_cases hb : x.testBit r
    · rw [ite_eq_left hb, ite_eq_left hb, UInt64.toNat_xor, ih (by omega), hbit]
    · rw [ite_eq_right hb, ite_eq_right hb, ih (by omega), Nat.xor_zero]

@[expose] def lam (l r x : Nat) : W :=
  sumRange r (fun t => if x.testBit t then scalar (B l t) else gf192Zero)

private theorem lam_zero_eq (x r : Nat) (hr : r ≤ 64) : lam 0 r x = scalar (xorSel x r) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    have hstep : lam 0 (r + 1) x =
        gf192AddExec (lam 0 r x) (if x.testBit r then scalar (B 0 r) else gf192Zero) := rfl
    rw [hstep, ih (by omega), xorSel, beta_zero r (by omega)]
    by_cases hb : x.testBit r
    · rw [ite_eq_left hb, ite_eq_left hb, scalar_xor_eq]
    · rw [ite_eq_right hb, ite_eq_right hb, gf192_add_zero]

private theorem evalPoly_GPoly_lam (l r x : Nat) (hl : l ≤ 63) (hr : r ≤ 64) :
    evalPoly (lam 0 r x) (GPoly l) = lam l r x := by
  unfold lam
  rw [evalPoly_GPoly_sumRange]
  refine sumRange_congr r _ _ (fun t ht => ?_)
  by_cases hb : x.testBit t
  · rw [ite_eq_left hb, ite_eq_left hb]
    exact evalPoly_GPoly_beta l t hl (by omega)
  · rw [ite_eq_right hb, ite_eq_right hb]
    exact evalPoly_GPoly_zero l

private theorem range_nodup (n : Nat) : (List.range n).Nodup := by
  induction n with
  | zero => exact List.Pairwise.nil
  | succ n ih =>
    rw [List.range_succ]
    refine List.nodup_append.mpr ⟨ih, List.pairwise_singleton _ _, ?_⟩
    intro x hx y hy
    rw [List.mem_singleton.mp hy]
    exact Nat.ne_of_lt (List.mem_range.mp hx)

private theorem span_nodup (l : Nat) (hl : l ≤ 64) :
    ((List.range (2^l)).map (fun x => scalar (xorSel x l))).Nodup := by
  refine nodup_map_of_injOn _ _ (range_nodup (2^l)) ?_
  intro x hx y hy heq
  have hx' : x < 2^l := List.mem_range.mp hx
  have hy' : y < 2^l := List.mem_range.mp hy
  have e := congrArg (fun w => w.w0.toNat) heq
  dsimp only [scalar] at e
  rwa [xorSel_toNat x l hl, xorSel_toNat y l hl, Nat.mod_eq_of_lt hx', Nat.mod_eq_of_lt hy'] at e

private theorem span_roots_only (l : Nat) (hl : l ≤ 63)
    (hkill : ∀ t < l, scalar (B l t) = gf192Zero)
    (hone : scalar (B l l) = gf192One)
    (w : W) (hw : evalPoly w (GPoly l) = gf192Zero) :
    w ∈ (List.range (2^l)).map (fun x => scalar (xorSel x l)) := by
  let span := (List.range (2^l)).map (fun x => scalar (xorSel x l))
  have hspanRoot : ∀ z ∈ span, evalPoly z (GPoly l) = gf192Zero := by
    intro z hz
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hz
    rw [← lam_zero_eq x l (by omega), evalPoly_GPoly_lam l l x hl (by omega), lam]
    refine sumRange_zero l _ (fun t ht => ?_)
    rw [hkill t ht]
    split <;> rfl
  apply Decidable.byContradiction
  intro hnot
  have hnd : (w :: span).Nodup := List.nodup_cons.mpr ⟨hnot, span_nodup l (by omega)⟩
  have hlen : (GPoly l).length ≤ (w :: span).length := by
    rw [List.length_cons, List.length_map, List.length_range]
    exact (GPoly_length_bounds l).2
  have hall : ∀ z ∈ w :: span, evalPoly z (GPoly l) = gf192Zero := by
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hmem
    · exact hw
    · exact hspanRoot z hmem
  have bad := evalPoly_zero_of_roots (w :: span) (GPoly l) hlen hnd hall (scalar (B 0 l))
  rw [evalPoly_GPoly_beta l l hl (by omega), hone] at bad
  exact absurd (congrArg GF192Word.w0 bad) (by decide)

private theorem triangular (l : Nat) (hl : l < 64) :
    (∀ t < l, scalar (B l t) = gf192Zero) ∧ scalar (B l l) = gf192One := by
  induction l with
  | zero =>
    refine ⟨fun _ ht => absurd ht (Nat.not_lt_zero _), ?_⟩
    rw [beta_zero 0 (by omega), show (1 : UInt64) <<< UInt64.ofNat 0 = 1 by decide]
    rfl
  | succ l ih =>
    obtain ⟨ha, hb⟩ := ih (by omega)
    have hroots := span_roots_only l (by omega) ha hb
    have hbitS := bit_toNat (l + 1) hl
    have hbitL := bit_toNat l (by omega)
    have hyeq : scalar (B l (l + 1)) =
        evalPoly (scalar ((1 : UInt64) <<< UInt64.ofNat (l + 1))) (GPoly l) := by
      rw [← beta_zero (l + 1) hl, evalPoly_GPoly_beta l (l + 1) (by omega) hl]
    have hy0 : scalar (B l (l + 1)) ≠ gf192Zero := by
      intro h0
      rw [hyeq] at h0
      obtain ⟨x, hx, hxe⟩ := List.mem_map.mp (hroots _ h0)
      have hx1 : x < 2^l := List.mem_range.mp hx
      have e := congrArg (fun w => w.w0.toNat) hxe
      dsimp only [scalar] at e
      rw [xorSel_toNat x l (by omega), hbitS, Nat.mod_eq_of_lt hx1] at e
      omega
    have hy1 : scalar (B l (l + 1)) ≠ gf192One := by
      intro h1
      let cand := scalar (((1 : UInt64) <<< UInt64.ofNat (l + 1)) ^^^
        ((1 : UInt64) <<< UInt64.ofNat l))
      have hw : evalPoly cand (GPoly l) = gf192Zero := by
        dsimp only [cand]
        rw [scalar_xor_eq, evalPoly_GPoly_add, ← hyeq, h1,
          ← beta_zero l (by omega), evalPoly_GPoly_beta l l (by omega) (by omega), hb,
          gf192_add_self]
      obtain ⟨x, hx, hxe⟩ := List.mem_map.mp (hroots _ hw)
      have hx1 : x < 2^l := List.mem_range.mp hx
      have e := congrArg (fun w => w.w0.toNat) hxe
      dsimp only [scalar, cand] at e
      rw [xorSel_toNat x l (by omega), UInt64.toNat_xor, hbitS, hbitL,
        Nat.mod_eq_of_lt hx1] at e
      have e' := congrArg (fun v : Nat => v.testBit (l + 1)) e
      have hlow : x.testBit (l + 1) = false := Nat.testBit_lt_two_pow (by omega)
      simp [hlow, Nat.testBit_xor] at e'
    have hdne : gf64SqExec (B l (l + 1)) ^^^ B l (l + 1) ≠ 0 := by
      intro h0
      have h := congrArg scalar h0
      rw [scalar_xor_eq, scalar_sq_eq, gf192SqExec_eq_mul_self] at h
      have hfac : gf192MulExec (scalar (B l (l + 1)))
          (gf192AddExec (scalar (B l (l + 1))) gf192One) = gf192Zero := by
        rw [gf192_left_distrib, gf192_mul_one]; exact h
      have hsum := gf192_cancel (gf192AddExec (scalar (B l (l + 1))) gf192One) gf192Zero
        (scalar (B l (l + 1))) hy0
        ((gf192_mul_comm _ _).trans (hfac.trans (gf192_zero_mul _).symm))
      have heq1 : scalar (B l (l + 1)) = gf192One := by
        have e := congrArg (fun z => gf192AddExec z gf192One) hsum
        rw [gf192_add_assoc, gf192_add_self, gf192_add_zero, gf192_zero_add] at e
        exact e
      exact hy1 heq1
    have hinv := scalar_inv hdne
    rw [scalar_xor_eq, scalar_sq_eq, ← factors_eq l (by omega), gf192_mul_comm] at hinv
    refine ⟨fun t ht => ?_, ?_⟩
    · rw [beta_succ l t (by omega) (by omega)]
      rcases Nat.lt_succ_iff_lt_or_eq.mp ht with h | h
      · rw [ha t h, gf192SqExec_eq_mul_self, gf192_mul_zero, gf192_add_zero, gf192_mul_zero]
      · rw [h, hb, gf192SqExec_eq_mul_self, gf192_mul_one, gf192_add_self, gf192_mul_zero]
    · rw [beta_succ l (l + 1) (by omega) hl]
      exact hinv

/-- For every index `idx` in `[2^l, 2^64)`, `GPoly l` is nonzero at `rsPoint idx`. -/
theorem evalPoly_GPoly_rsPoint_ne_zero (l idx : Nat) (hl : l ≤ 63)
    (hlo : 2^l ≤ idx) (hhi : idx < 2^64) :
    evalPoly (rsPoint idx) (GPoly l) ≠ gf192Zero := by
  obtain ⟨ha, hb⟩ := triangular l (by omega)
  intro h0
  obtain ⟨x, hx, hxe⟩ := List.mem_map.mp (span_roots_only l hl ha hb (rsPoint idx) h0)
  have hx1 : x < 2^l := List.mem_range.mp hx
  have e := congrArg (fun w => w.w0.toNat) hxe
  dsimp only [scalar, rsPoint] at e
  rw [xorSel_toNat x l (by omega), Nat.mod_eq_of_lt hx1,
    UInt64.toNat_ofNat', Nat.mod_eq_of_lt hhi] at e
  omega

private theorem twiddleLoop_scalar (Bs : Array UInt64) (rem : Nat) :
    ∀ (idx m : Nat) (w : UInt64),
    scalar (lchCosetTwiddleLoop Bs rem idx m w) =
      gf192AddExec (scalar w)
        (sumRange rem (fun u => if m.testBit u then scalar (Bs.getD (idx + u) 0) else gf192Zero)) := by
  induction rem with
  | zero =>
    intro idx m w
    simp only [lchCosetTwiddleLoop, sumRange]
    exact (gf192_add_zero _).symm
  | succ rem ih =>
    intro idx m w
    let w' := if m % 2 == 1 then w ^^^ Bs.getD idx 0 else w
    have hw : scalar w' =
        gf192AddExec (scalar w) (if m.testBit 0 then scalar (Bs.getD idx 0) else gf192Zero) := by
      dsimp only [w']
      by_cases h : m % 2 = 1
      · simp [h, Nat.testBit_zero, scalar_xor_eq]
      · have h0 : m % 2 = 0 := by omega
        simp [h0, Nat.testBit_zero]
        exact (gf192_add_zero _).symm
    have hsplit : sumRange (1 + rem)
        (fun u => if m.testBit u then scalar (Bs.getD (idx + u) 0) else gf192Zero) =
        gf192AddExec (if m.testBit 0 then scalar (Bs.getD idx 0) else gf192Zero)
          (sumRange rem (fun u => if (m / 2).testBit u then scalar (Bs.getD (idx + 1 + u) 0) else gf192Zero)) := by
      rw [sumRange_add_split 1 rem, sumRange, sumRange, gf192_zero_add, Nat.add_zero]
      apply congrArg (gf192AddExec _)
      refine sumRange_congr rem _ _ (fun u _ => ?_)
      rw [Nat.add_comm 1 u, Nat.testBit_succ, ← Nat.add_assoc idx u 1, Nat.add_right_comm idx u 1]
    rw [lchCosetTwiddleLoop, ih, hw, gf192_add_assoc, ← hsplit, Nat.add_comm 1 rem]

private theorem twiddle_scalar (logN j b : Nat) :
    scalar (twiddle logN j b) =
      sumRange (logN - (j + 1))
        (fun u => if b.testBit u then scalar (B j (j + 1 + u)) else gf192Zero) := by
  have h := twiddleLoop_scalar (basis.getD j #[]) (logN - (j + 1)) (j + 1) b 0
  have h0 : scalar 0 = gf192Zero := rfl
  rw [h0, gf192_zero_add] at h
  exact h

private theorem coordinate_eq (w : UInt64) (x : Nat) :
    coordinate w x = gf192AddExec (scalar w) (if x.testBit 0 then gf192One else gf192Zero) := by
  unfold coordinate
  by_cases h : x % 2 = 0
  · have hb : x.testBit 0 = false := by simp [Nat.testBit_zero, h]
    rw [ite_eq_left h, hb, ite_eq_right Bool.false_ne_true]
    exact (gf192_add_zero _).symm
  · have hb : x.testBit 0 = true := by
      have h1 : x % 2 = 1 := by omega
      simp [Nat.testBit_zero, h1]
    rw [ite_eq_right h, hb, ite_eq_left rfl]
    rfl

private theorem coordinate_eq_GPoly (logN l x : Nat) (hlog : logN ≤ 64) (hl : l < logN) :
    coordinate (twiddle logN l (x / 2^l / 2)) (x / 2^l) =
      evalPoly (lam 0 logN x) (GPoly l) := by
  obtain ⟨ha, hb⟩ := triangular l (by omega)
  have h0 : (x / 2^l).testBit 0 = x.testBit l := by
    rw [← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight, Nat.add_zero]
  have hu : ∀ u, (x / 2^l / 2).testBit u = x.testBit (l + 1 + u) := by
    intro u
    rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight]
  have hlen : logN = (l + 1) + (logN - (l + 1)) := by omega
  have hsplit := sumRange_add_split (l + 1) (logN - (l + 1))
    (fun t => if x.testBit t then scalar (B l t) else gf192Zero)
  rw [← hlen] at hsplit
  have hlam : lam l logN x =
      gf192AddExec
        (if x.testBit l then gf192One else gf192Zero)
        (sumRange (logN - (l + 1))
          (fun u => if x.testBit (l + 1 + u) then scalar (B l (l + 1 + u)) else gf192Zero)) := by
    unfold lam
    rw [hsplit, sumRange,
      sumRange_zero l _ (fun t ht => by rw [ha t ht]; split <;> rfl),
      gf192_zero_add, hb]
  rw [evalPoly_GPoly_lam l logN x (by omega) hlog, hlam, coordinate_eq, twiddle_scalar,
    h0, gf192_add_comm]
  apply congrArg (gf192AddExec _)
  refine sumRange_congr _ _ _ (fun u _ => ?_)
  rw [hu u]

private theorem pointFrom_eq_GPoly (logN x : Nat) (hlog : logN ≤ 64) :
    ∀ n j, j + n ≤ logN →
    pointFrom logN n j (x / 2^j) =
      (List.range' j n).map (fun l => evalPoly (lam 0 logN x) (GPoly l)) := by
  intro n
  induction n with
  | zero => intro _ _; rfl
  | succ n ih =>
    intro j hj
    have hd : x / 2^j / 2 = x / 2^(j + 1) := by rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ]
    rw [pointFrom, List.range'_succ, List.map_cons, coordinate_eq_GPoly logN j x hlog (by omega),
      hd, ih (j + 1) (by omega)]

private theorem deepFrom_eq_GPoly (z : W) :
    ∀ n j, deepFrom n j (evalPoly z (GPoly j)) =
      (List.range' j n).map (fun l => evalPoly z (GPoly l)) := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro j
    have e : gf192ScaleGF64Exec (factors.getD j 0)
        (gf192AddExec (gf192SqExec (evalPoly z (GPoly j))) (evalPoly z (GPoly j))) =
        evalPoly z (GPoly (j + 1)) := by
      rw [Additive.scale_mul, evalPoly_GPoly_succ]
      rfl
    rw [Scaled.Lch.deepFrom_step, List.range'_succ, List.map_cons, e, ih (j + 1)]

theorem codePoint_eq_deepPoint_exec (m rate i : Nat) (cap : m + rate ≤ 64)
    (hi : i < 2^(m + rate)) :
    codePoint m rate i = deepPoint m (rsPoint i) := by
  have h1 := pointFrom_eq_GPoly (m + rate) i cap m 0 (by omega)
  rw [Nat.pow_zero, Nat.div_one] at h1
  have hz : lam 0 (m + rate) i = rsPoint i := by
    rw [lam_zero_eq i (m + rate) cap]
    have hx : xorSel i (m + rate) = UInt64.ofNat i := by
      apply UInt64.toNat_inj.mp
      rw [xorSel_toNat _ _ cap, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hi,
        Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hi (Nat.pow_le_pow_right (by decide) cap))]
    rw [hx]; rfl
  have h2 := deepFrom_eq_GPoly (rsPoint i) m 0
  rw [evalPoly_GPoly_zero_layer] at h2
  rw [codePoint, h1, hz, deepPoint, h2]

theorem cosetPoint_eq_deepPoint_exec (n rate i : Nat) (cap : n + rate + 1 ≤ 64)
    (hi : i < 2^(n + rate)) :
    cosetPoint n rate i = deepPoint n (rsPoint (i + 2^(n + rate))) := by
  have hlt : i + 2^(n + rate) < 2^(n + (rate + 1)) := by
    rw [← Nat.add_assoc, Nat.pow_succ]; omega
  exact codePoint_eq_deepPoint_exec n (rate + 1) (i + 2^(n + rate)) (by omega) hlt

private theorem range'_succ_right (s m' : Nat) :
    List.range' s (m' + 1) = List.range' s m' ++ [s + m'] := by
  induction m' generalizing s with
  | zero => rw [Nat.add_zero]; rfl
  | succ m' ih =>
    rw [List.range'_succ, ih (s + 1), List.range'_succ, List.cons_append, Nat.add_right_comm s 1 m',
      Nat.add_assoc s m' 1]

theorem deepPoint_succ_append (m' : Nat) (z : W) :
    deepPoint (m' + 1) z = deepPoint m' z ++ [evalPoly z (GPoly m')] := by
  have h1 := deepFrom_eq_GPoly z (m' + 1) 0
  have h2 := deepFrom_eq_GPoly z m' 0
  rw [evalPoly_GPoly_zero_layer] at h1 h2
  rw [deepPoint, deepPoint, h1, h2, range'_succ_right 0 m', Nat.zero_add,
    List.map_append, List.map_cons, List.map_nil]

/-! ### Polynomial lift of Boolean tables & two-sided LCH coset inversion -/

@[expose] def mlePoly : List (List W) → Tab → List W
  | [], f => [f 0]
  | q :: qs, f =>
    let e := mlePoly qs (fun i => f (2 * i))
    let o := mlePoly qs (fun i => f (2 * i + 1))
    Additive.plus e (polyMul q (Additive.plus e o))

private theorem evalPoly_mlePoly (qs : List (List W)) (z : W) (f : Tab) :
    evalPoly z (mlePoly qs f) = mle (qs.map (fun q => evalPoly z q)) f := by
  induction qs generalizing f with
  | nil =>
    rw [mlePoly, List.map, mle, evalPoly_cons, evalPoly_nil, gf192_mul_zero, gf192_add_zero]
  | cons q qs ih =>
    rw [mlePoly, List.map, mle]
    dsimp only [mix]
    rw [evalPoly_plus, evalPoly_polyMul, evalPoly_plus, ih, ih]

private theorem mlePoly_length_bounds (n : Nat) :
    ∀ (j : Nat) (f : Tab),
    1 ≤ (mlePoly ((List.range' j n).map GPoly) f).length ∧
    (mlePoly ((List.range' j n).map GPoly) f).length + 2^j ≤ 2^(j + n) + 1 := by
  induction n with
  | zero =>
    intro j f
    have hj0 : 2^(j + 0) = 2^j := congrArg (2 ^ ·) (Nat.add_zero j)
    rw [hj0]
    simp only [List.range'_zero, List.map, mlePoly, List.length_singleton]
    omega
  | succ n ih =>
    intro j f
    let e := mlePoly ((List.range' (j + 1) n).map GPoly) (fun i => f (2 * i))
    let o := mlePoly ((List.range' (j + 1) n).map GPoly) (fun i => f (2 * i + 1))
    have he : 1 ≤ e.length ∧ e.length + 2^(j + 1) ≤ 2^(j + 1 + n) + 1 :=
      ih (j + 1) (fun i => f (2 * i))
    have ho : 1 ≤ o.length ∧ o.length + 2^(j + 1) ≤ 2^(j + 1 + n) + 1 :=
      ih (j + 1) (fun i => f (2 * i + 1))
    obtain ⟨hg1, hg2⟩ := GPoly_length_bounds j
    obtain ⟨he1, he2⟩ := he
    obtain ⟨ho1, ho2⟩ := ho
    rw [List.range'_succ, List.map_cons, mlePoly]
    change 1 ≤ (Additive.plus e (polyMul (GPoly j) (Additive.plus e o))).length ∧
      (Additive.plus e (polyMul (GPoly j) (Additive.plus e o))).length + 2^j ≤ 2^(j + (n + 1)) + 1
    have heoPos : 1 ≤ (Additive.plus e o).length := by
      rw [plus_length]
      exact Nat.le_trans he1 (Nat.le_max_left _ _)
    have hmulLe := polyMul_length_le (GPoly j) (Additive.plus e o) hg1 heoPos
    have hpow : 2^(j + 1) = 2 * 2^j := by rw [Nat.pow_succ, Nat.mul_comm]
    have hjn : 2^(j + (n + 1)) = 2^(j + 1 + n) := congrArg (2 ^ ·) (by omega)
    rw [hpow] at he2 ho2
    rw [plus_length] at hmulLe ⊢
    rw [hjn]
    have hmaxEO : max e.length o.length + 2 * 2^j ≤ 2^(j + 1 + n) + 1 := by omega
    have hmulBound : (polyMul (GPoly j) (Additive.plus e o)).length + 2^j ≤ 2^(j + 1 + n) + 1 := by
      omega
    exact ⟨Nat.le_trans he1 (Nat.le_max_left _ _), by omega⟩

@[expose] def codeCoeffs (m' : Nat) (f : Tab) : List W :=
  polyPad (2^m') (mlePoly ((List.range' 0 m').map GPoly) f)

theorem codeCoeffs_length (m' : Nat) (f : Tab) :
    (codeCoeffs m' f).length = 2^m' := by
  apply polyPad_length
  have h := (mlePoly_length_bounds m' 0 f).2
  rw [Nat.pow_zero, Nat.zero_add] at h
  omega

theorem evalPoly_codeCoeffs (m' : Nat) (f : Tab) (z : W) :
    evalPoly z (codeCoeffs m' f) = mle (deepPoint m' z) f := by
  have hd := deepFrom_eq_GPoly z m' 0
  rw [evalPoly_GPoly_zero_layer] at hd
  rw [codeCoeffs, evalPoly_polyPad, evalPoly_mlePoly, List.map_map, deepPoint, hd]
  rfl

private theorem mix_unmix (w : UInt64) (x y : W) :
    let q := Scaled384.Inverse.unmix w x y
    (mix (scalar w) q.1 q.2, mix (gf192AddExec (scalar w) gf192One) q.1 q.2) = (x, y) := by
  intro q
  let d := gf192AddExec x y
  have hq1 : q.1 = gf192AddExec x (gf192MulExec (scalar w) d) := by
    dsimp only [q, Scaled384.Inverse.unmix, lchButterflyInv]
    rw [Additive.scale_mul]
    rfl
  have hq2 : q.2 = gf192AddExec q.1 d := rfl
  have hsum : gf192AddExec q.1 q.2 = d := by
    rw [hq2, ← gf192_add_assoc, gf192_add_self, gf192_zero_add]
  apply Prod.ext
  · dsimp only [mix]
    rw [hsum, hq1, gf192_add_assoc, gf192_add_self, gf192_add_zero]
  · dsimp only [mix]
    rw [hsum, gf192_right_distrib, gf192_one_mul, ← gf192_add_assoc, hq1,
      gf192_add_assoc x (gf192MulExec (scalar w) d),
      gf192_add_self (gf192MulExec (scalar w) d), gf192_add_zero]
    dsimp only [d]
    rw [← gf192_add_assoc, gf192_add_self, gf192_zero_add]

private theorem prepare_read {α : Type} (n : Nat) (f : Nat → α) (i : Nat) :
    (prepare n f).read i = f i := by
  unfold prepare
  dsimp only
  split
  · exact Array.getElem_ofFn _
  · rfl

private theorem mle_recover (logN block n j : Nat) (ys : Tab) (k : Nat) (hk : k < 2^n) :
    mle (pointFrom logN n j (k + 2^n * block))
      (Scaled384.Inverse.recover n (Scaled384.Inverse.plan logN block n j) ys).read = ys k := by
  induction n generalizing j ys k with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0
    rfl
  | succ n ih =>
    let w := prepare (2^n) fun p => twiddle logN j (p + 2^n * block)
    let pairs := Scaled384.Inverse.splitPairs n w.read ys
    let wsTail := Scaled384.Inverse.plan logN block n (j + 1)
    let f := (Scaled384.Inverse.recover (n + 1)
      (Scaled384.Inverse.plan logN block (n + 1) j) ys).read
    let aArr := Scaled384.Inverse.recoverArray n wsTail (fun p => (pairs.getD p default).1)
    let bArr := Scaled384.Inverse.recoverArray n wsTail (fun p => (pairs.getD p default).2)
    have hfe : ∀ i < 2^n, f (2 * i) = aArr.getD i gf192Zero := by
      intro i hi
      have h2i : 2 * i < 2^(n + 1) := by rw [Nat.pow_succ]; omega
      dsimp only [f, Scaled384.Inverse.plan, Scaled384.Inverse.recover,
        Scaled384.Inverse.recoverArray, List.headD_cons, List.tail_cons]
      rw [Scaled384.Inverse.read_buffer _ _ _ _ h2i,
        ite_eq_left (show (2 * i) % 2 = 0 by omega),
        show (2 * i) / 2 = i by omega]
    have hfo : ∀ i < 2^n, f (2 * i + 1) = bArr.getD i gf192Zero := by
      intro i hi
      have h2i : 2 * i + 1 < 2^(n + 1) := by rw [Nat.pow_succ]; omega
      dsimp only [f, Scaled384.Inverse.plan, Scaled384.Inverse.recover,
        Scaled384.Inverse.recoverArray, List.headD_cons, List.tail_cons]
      rw [Scaled384.Inverse.read_buffer _ _ _ _ h2i,
        ite_eq_right (show ¬ (2 * i + 1) % 2 = 0 by omega),
        show (2 * i + 1) / 2 = i by omega]
    have hk2 : k / 2 < 2^n := by rw [Nat.pow_succ] at hk; omega
    have hdiv : (k + 2^(n + 1) * block) / 2 = k / 2 + 2^n * block := by
      rw [Nat.pow_succ', Nat.mul_assoc]; omega
    have hmod : (k + 2^(n + 1) * block) % 2 = k % 2 := by
      rw [Nat.pow_succ', Nat.mul_assoc]; omega
    have hptLen : (pointFrom logN n (j + 1) (k / 2 + 2^n * block)).length = n := by
      have hlen (m l idx : Nat) : (pointFrom logN m l idx).length = m := by
        induction m generalizing l idx with
        | zero => rfl
        | succ m ihm => rw [pointFrom, List.length_cons, ihm]
      exact hlen n (j + 1) _
    change mle (pointFrom logN (n + 1) j (k + 2^(n + 1) * block)) f = ys k
    rw [pointFrom, hdiv, mle,
      Scaled.mle_congr _ (fun i => f (2 * i)) (fun i => aArr.getD i gf192Zero)
        (fun i hi => hfe i (hptLen ▸ hi)),
      Scaled.mle_congr _ (fun i => f (2 * i + 1)) (fun i => bArr.getD i gf192Zero)
        (fun i hi => hfo i (hptLen ▸ hi))]
    have iha : mle (pointFrom logN n (j + 1) (k / 2 + 2^n * block))
        (fun i => aArr.getD i gf192Zero) = (pairs.getD (k / 2) default).1 :=
      ih (j + 1) (fun p => (pairs.getD p default).1) (k / 2) hk2
    have ihb : mle (pointFrom logN n (j + 1) (k / 2 + 2^n * block))
        (fun i => bArr.getD i gf192Zero) = (pairs.getD (k / 2) default).2 :=
      ih (j + 1) (fun p => (pairs.getD p default).2) (k / 2) hk2
    rw [iha, ihb]
    have hpairs : pairs.getD (k / 2) default =
        Scaled384.Inverse.unmix (twiddle logN j (k / 2 + 2^n * block))
          (ys (2 * (k / 2))) (ys (2 * (k / 2) + 1)) := by
      dsimp only [pairs, Scaled384.Inverse.splitPairs, w]
      rw [Scaled384.Inverse.read_buffer _ _ _ _ hk2, prepare_read]
    rw [hpairs]
    let tw := twiddle logN j (k / 2 + 2^n * block)
    have hmu := mix_unmix tw (ys (2 * (k / 2))) (ys (2 * (k / 2) + 1))
    unfold coordinate
    rw [hmod]
    rcases Nat.mod_two_eq_zero_or_one k with he | ho
    · rw [ite_eq_left he]
      exact (congrArg Prod.fst hmu).trans (congrArg ys (by omega))
    · rw [ite_eq_right (by rw [ho]; decide)]
      exact (congrArg Prod.snd hmu).trans (congrArg ys (by omega))

theorem mle_inverseCoset_zero (m' : Nat) (ys : Tab) (k : Nat) (hk : k < 2^m') :
    mle (cosetPoint m' 0 k) (inverseCoset m' 0 0 ys) = ys k := by
  have h := mle_recover (m' + 1) 1 m' 0 (fun u => ys (u + 2^m' * 0)) k hk
  simp only [Nat.mul_zero, Nat.add_zero, Nat.mul_one] at h
  simpa only [inverseCoset, inverseCosetBuffer, Nat.mul_zero, Nat.add_zero, Nat.pow_zero,
    cosetPoint, codePoint, cosetIndex] using h

theorem inverseCoset_realizes_poly (m' : Nat) (hm : m' + 1 ≤ 64)
    (P : List W) (hlen : P.length = 2^m') (z : W) :
    let h := inverseCoset m' 0 0 (fun u => evalPoly (rsPoint (u + 2^m')) P)
    mle (deepPoint m' z) h = evalPoly z P := by
  intro h
  rw [← evalPoly_codeCoeffs m' h z]
  suffices codeCoeffs m' h = P by rw [this]
  let pts := (List.range (2^m')).map (fun u => rsPoint (u + 2^m'))
  have hnd : pts.Nodup := by
    refine nodup_map_of_injOn _ _ (range_nodup (2^m')) ?_
    intro u hu v hv heq
    have hu' : u + 2^m' < 2^64 := by
      have := List.mem_range.mp hu
      have hcap : 2^(m' + 1) ≤ 2^64 := Nat.pow_le_pow_right (by decide) hm
      rw [Nat.pow_succ] at hcap; omega
    have hv' : v + 2^m' < 2^64 := by
      have := List.mem_range.mp hv
      have hcap : 2^(m' + 1) ≤ 2^64 := Nat.pow_le_pow_right (by decide) hm
      rw [Nat.pow_succ] at hcap; omega
    have eq := rsPoint_injective _ _ hu' hv' heq
    omega
  apply evalPoly_unique_of_nodup pts (codeCoeffs m' h) P
    ((codeCoeffs_length m' h).trans (by simp [pts]))
    (hlen.trans (by simp [pts])) hnd
  intro x hx
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
  have huLt : u < 2^m' := List.mem_range.mp hu
  have hcos := cosetPoint_eq_deepPoint_exec m' 0 u (by omega) (by simpa using huLt)
  rw [Nat.add_zero] at hcos
  rw [evalPoly_codeCoeffs, ← hcos, mle_inverseCoset_zero m' _ u huLt]

/-! ### High-half (`x_{top} = 1`) column & table coset interpolation -/

private theorem mle_append_high_only (xs : List W) (c : W) (h : Tab) :
    mle (xs ++ [c]) (fun t => if t < 2^xs.length then gf192Zero else h (t - 2^xs.length)) =
      gf192MulExec c (mle xs h) := by
  induction xs generalizing h with
  | nil =>
    dsimp only [List.nil_append, List.length_nil, Nat.pow_zero, mle, mix]
    simp only [Nat.lt_one_iff, ↓reduceIte, show ¬ (1 : Nat) = 0 by decide, Nat.sub_self]
    rw [gf192_zero_add, gf192_zero_add]
  | cons x xs ih =>
    let g := fun t => if t < 2^(x :: xs).length then gf192Zero else h (t - 2^(x :: xs).length)
    have heven : (fun i => g (2 * i)) =
        (fun i => if i < 2^xs.length then gf192Zero else h (2 * (i - 2^xs.length))) := by
      funext i
      dsimp only [g]
      rw [List.length_cons, Nat.pow_succ]
      by_cases hi : i < 2^xs.length
      · rw [ite_eq_left (by omega), ite_eq_left hi]
      · rw [ite_eq_right (by omega), ite_eq_right hi]
        exact congrArg h (by omega)
    have hodd : (fun i => g (2 * i + 1)) =
        (fun i => if i < 2^xs.length then gf192Zero else h (2 * (i - 2^xs.length) + 1)) := by
      funext i
      dsimp only [g]
      rw [List.length_cons, Nat.pow_succ]
      by_cases hi : i < 2^xs.length
      · rw [ite_eq_left (by omega), ite_eq_left hi]
      · rw [ite_eq_right (by omega), ite_eq_right hi]
        exact congrArg h (by omega)
    change mle (x :: (xs ++ [c])) g = gf192MulExec c (mle (x :: xs) h)
    rw [mle, heven, hodd, ih (fun i => h (2 * i)), ih (fun i => h (2 * i + 1)), mle]
    dsimp only [mix]
    rw [← gf192_left_distrib c (mle xs _) (mle xs _),
      ← gf192_mul_assoc x c, gf192_mul_comm x c, gf192_mul_assoc c x,
      ← gf192_left_distrib c]

private theorem ordered_nodup {size : Nat} :
    ∀ {lo : Nat} {qs : List Nat}, Steiner384.ordered size lo qs = true →
      (∀ q ∈ qs, lo ≤ q ∧ q < size) ∧ qs.Nodup
  | _, [], _ => And.intro (fun _ h => False.elim (List.not_mem_nil h)) List.Pairwise.nil
  | lo, q :: qs, ok => by
    simp only [Steiner384.ordered, Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨hmem, hnd⟩ := ordered_nodup ok.2
    refine ⟨?_, List.nodup_cons.mpr ⟨?_, hnd⟩⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | htail
      · exact ok.1
      · obtain ⟨h1, h2⟩ := hmem x htail
        exact ⟨by omega, h2⟩
    · intro hq
      have h1 := (hmem q hq).1
      omega

private theorem getD_ofFn {α : Type} (n : Nat) (f : Fin n → α) (j : Nat) (hj : j < n) (d : α) :
    (Array.ofFn f).getD j d = f ⟨j, hj⟩ := by
  have hlt : j < (Array.ofFn f).size := by rw [Array.size_ofFn]; exact hj
  rw [Array.getD, dite_eq_left hlt]
  exact Array.getElem_ofFn _

/-- Constructive high-half (`2^(m - 1) .. 2^m - 1`) coset pad delta matching the
Stage-0 upper-half LCH coset evaluations of a low-half difference `δ_lo` at all
queried indices `qs`. Vanishes identically outside `[2^(m - 1), 2^m)`. -/
@[expose] def highCosetDelta (m : Nat) (qs : List Nat) (δ_lo : Tab) : Tab :=
  let k := width m
  let n := remain m
  let m' := n - 1
  let cols := Array.ofFn fun j : Fin (2^k) =>
    let pts := qs.map fun qIdx =>
      let z := rsPoint (qIdx + 2^(n + 2))
      let top := evalPoly z (GPoly m')
      let col := fun a => δ_lo (2^k * a + j.val)
      (z, gf192MulExec (gf192InvExec top) (mle (cosetPoint n 2 qIdx) col))
    let P := polyPad (2^m') (interpPoly pts)
    inverseCosetBuffer m' 0 0 (fun u => evalPoly (rsPoint (u + 2^m')) P)
  fun i =>
    if 2^(m - 1) ≤ i ∧ i < 2^m then
      let off := i - 2^(m - 1)
      (cols.getD (off % 2^k) ⟨fun _ => gf192Zero⟩).read (off / 2^k)
    else gf192Zero

theorem highCosetDelta_low_zero (m : Nat) (qs : List Nat) (δ_lo : Tab)
    (i : Nat) (hi : i < 2^(m - 1)) :
    highCosetDelta m qs δ_lo i = gf192Zero := by
  unfold highCosetDelta
  dsimp only
  rw [ite_eq_right (fun h => Nat.not_le_of_gt hi h.1)]

theorem highCosetDelta_out_zero (m : Nat) (qs : List Nat) (δ_lo : Tab)
    (i : Nat) (hi : 2^m ≤ i) :
    highCosetDelta m qs δ_lo i = gf192Zero := by
  unfold highCosetDelta
  dsimp only
  rw [ite_eq_right (fun h => Nat.not_lt_of_ge hi h.2)]

/-- On any admitted cube depth `8 ≤ m ≤ 22` and ordered Stage-0 query set `qs`
with `qs.length ≤ 2^((m - 4) - 1)`, `highCosetDelta m qs δ_lo` matches every
interleaved column of `δ_lo` at every queried Stage-0 coset position `qIdx ∈ qs`. -/
theorem highCosetDelta_matches_coset (m : Nat) (qs : List Nat) (δ_lo : Tab)
    (hmLo : 8 ≤ m) (hmHi : m ≤ 22)
    (hqLen : qs.length ≤ 2^((m - 4) - 1))
    (hOrd : Steiner384.ordered (2^(remain m + 2)) 0 qs = true) :
    ∀ j < 2^width m, ∀ qIdx ∈ qs,
      mle (cosetPoint (remain m) 2 qIdx)
        (fun a => highCosetDelta m qs δ_lo (2^width m * a + j)) =
      mle (cosetPoint (remain m) 2 qIdx)
        (fun a => δ_lo (2^width m * a + j)) := by
  have hkEq : width m = 4 := Nat.min_eq_left (by omega : 4 ≤ m)
  have hnEq : remain m = m - 4 := by unfold remain; rw [hkEq]
  let k := width m
  let n := remain m
  let m' := n - 1
  have hnSucc : n = m' + 1 := by omega
  have hmHalf : 2^(m - 1) = 2^k * 2^m' := by
    rw [← Nat.pow_add]
    exact congrArg (2 ^ ·) (by omega)
  have hmFull : 2^m = 2^k * 2^n := by
    rw [← Nat.pow_add]
    exact congrArg (2 ^ ·) (by omega)
  obtain ⟨hqBounds, hqNodup⟩ := ordered_nodup hOrd
  intro j hj qIdx hqMem
  let pts := qs.map fun q =>
    let z := rsPoint (q + 2^(n + 2))
    let top := evalPoly z (GPoly m')
    let col := fun a => δ_lo (2^k * a + j)
    (z, gf192MulExec (gf192InvExec top) (mle (cosetPoint n 2 q) col))
  let P := polyPad (2^m') (interpPoly pts)
  let hCol := inverseCoset m' 0 0 (fun u => evalPoly (rsPoint (u + 2^m')) P)
  have hSlice : ∀ a < 2^n,
      highCosetDelta m qs δ_lo (2^k * a + j) =
        (if a < 2^m' then gf192Zero else hCol (a - 2^m')) := by
    intro a ha
    by_cases haLo : a < 2^m'
    · have hlt : 2^k * a + j < 2^(m - 1) := by
        rw [hmHalf]
        have hstep : 2^k * a + j < 2^k * (a + 1) := by
          rw [Nat.mul_succ]; exact Nat.add_lt_add_left hj _
        exact Nat.lt_of_lt_of_le hstep (Nat.mul_le_mul_left _ haLo)
      rw [highCosetDelta_low_zero m qs δ_lo _ hlt, ite_eq_left haLo]
    · have hge : 2^(m - 1) ≤ 2^k * a + j := by
        rw [hmHalf]
        have : 2^m' ≤ a := by omega
        exact Nat.le_trans (Nat.mul_le_mul_left _ this) (Nat.le_add_right _ _)
      have hlt : 2^k * a + j < 2^m := by
        rw [hmFull]
        have hstep : 2^k * a + j < 2^k * (a + 1) := by
          rw [Nat.mul_succ]; exact Nat.add_lt_add_left hj _
        exact Nat.lt_of_lt_of_le hstep (Nat.mul_le_mul_left _ ha)
      unfold highCosetDelta
      dsimp only
      rw [ite_eq_left ⟨hge, hlt⟩, ite_eq_right haLo]
      have hleMul : 2^k * 2^m' ≤ 2^k * a := Nat.mul_le_mul_left _ (by omega)
      have hoff : (2^k * a + j) - 2^(m - 1) = 2^k * (a - 2^m') + j := by
        rw [hmHalf]
        have hcomm : (2^k * a + j) - 2^k * 2^m' = (2^k * a - 2^k * 2^m') + j := by omega
        rw [hcomm, ← Nat.mul_sub_left_distrib]
      have hmod : (2^k * (a - 2^m') + j) % 2^k = j := by
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
      have hdiv : (2^k * (a - 2^m') + j) / 2^k = a - 2^m' := by
        rw [Nat.mul_add_div (Nat.pow_pos (by decide)), Nat.div_eq_of_lt hj, Nat.add_zero]
      rw [hoff, hmod, hdiv, getD_ofFn _ _ j hj]
      rfl
  have hptLen : (cosetPoint n 2 qIdx).length = n := Scaled384.cosetPoint_length n 2 qIdx
  rw [Scaled.mle_congr _ _ _ (fun a ha => hSlice a (hptLen ▸ ha))]
  have hqLt : qIdx < 2^(n + 2) := (hqBounds qIdx hqMem).2
  rw [cosetPoint_eq_deepPoint_exec n 2 qIdx (by omega) hqLt]
  let z := rsPoint (qIdx + 2^(n + 2))
  have hsplit : deepPoint n z = deepPoint m' z ++ [evalPoly z (GPoly m')] := by
    rw [hnSucc, deepPoint_succ_append]
  have hm'Len : (deepPoint m' z).length = m' := Scaled.deepPoint_length m' z
  rw [hsplit]
  have happ := mle_append_high_only (deepPoint m' z) (evalPoly z (GPoly m')) hCol
  rw [hm'Len] at happ
  rw [happ]
  have hPlen : P.length = 2^m' := by
    apply polyPad_length
    rw [interpPoly_length, List.length_map]
    simpa only [m', n, hnEq] using hqLen
  rw [inverseCoset_realizes_poly m' (by omega) P hPlen z, evalPoly_polyPad]
  have hptsNd : (pts.map Prod.fst).Nodup := by
    have hmap : pts.map Prod.fst = qs.map (fun q => rsPoint (q + 2^(n + 2))) := by
      simp [pts, List.map_map, Function.comp_def]
    rw [hmap]
    refine nodup_map_of_injOn _ _ hqNodup ?_
    intro q1 h1 q2 h2 heq
    have b1 : q1 + 2^(n + 2) < 2^64 := by
      have hq1 : q1 < 2^(n + 2) := (hqBounds q1 h1).2
      have hcap : 2^(n + 3) ≤ 2^64 := Nat.pow_le_pow_right (by decide) (by omega)
      rw [Nat.pow_succ] at hcap; omega
    have b2 : q2 + 2^(n + 2) < 2^64 := by
      have hq2 : q2 < 2^(n + 2) := (hqBounds q2 h2).2
      have hcap : 2^(n + 3) ≤ 2^64 := Nat.pow_le_pow_right (by decide) (by omega)
      rw [Nat.pow_succ] at hcap; omega
    have eq := rsPoint_injective _ _ b1 b2 heq
    omega
  let target := gf192MulExec (gf192InvExec (evalPoly z (GPoly m')))
    (mle (cosetPoint n 2 qIdx) (fun a => δ_lo (2^k * a + j)))
  have hmemPt : (z, target) ∈ pts := List.mem_map_of_mem hqMem
  rw [evalPoly_interpPoly pts hptsNd (z, target) hmemPt]
  have htopNz : evalPoly z (GPoly m') ≠ gf192Zero := by
    apply evalPoly_GPoly_rsPoint_ne_zero m' (qIdx + 2^(n + 2)) (by omega)
    · have : 2^m' ≤ 2^(n + 2) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    · have hcap : 2^(n + 3) ≤ 2^64 := Nat.pow_le_pow_right (by decide) (by omega)
      rw [Nat.pow_succ] at hcap; omega
  dsimp only [target, k]
  rw [← gf192_mul_assoc, gf192MulExec_inv_right _ htopNz, gf192_one_mul,
    cosetPoint_eq_deepPoint_exec n 2 qIdx (by omega) hqLt, hsplit]

/-! ### Erasure decoding on the shifted coset

Any `2^n` distinct samples of a codeword determine it. Interpolate from
the first `2^n` samples, evaluate on block zero of the shifted coset and
invert the additive transform there. The samples need not lie in one
block, be ordered or be contiguous. -/

/-- Newton interpolation with a running vanishing polynomial. Extending
a suffix of length j costs O(j) field operations and one inversion. -/
@[expose] def interpWithProduct : List (W × W) → List W × List W
  | [] => ([], [gf192One])
  | (x, y) :: rest =>
    let pv := interpWithProduct rest
    let c := gf192MulExec (gf192AddExec y (evalPoly x pv.1)) (gf192InvExec (evalPoly x pv.2))
    (Additive.plus pv.1 (polyScale c pv.2), polyMulLinear x pv.2)

theorem interpWithProduct_eq (points : List (W × W)) :
    interpWithProduct points = (interpPoly points, vanishPoly (points.map Prod.fst)) := by
  induction points with
  | nil => rfl
  | cons point rest ih =>
    obtain ⟨x,y⟩ := point
    rw [interpWithProduct, interpPoly, List.map_cons, vanishPoly, ih]

@[expose] def interpPolyFast (points : List (W × W)) : List W :=
  (interpWithProduct points).1

theorem interpPolyFast_eq (points : List (W × W)) :
    interpPolyFast points = interpPoly points := by
  rw [interpPolyFast, interpWithProduct_eq]

/-- The interpolant of the first `k` samples of a degree-`< k` polynomial
is that polynomial. Only the first `k` samples are read. -/
theorem interpPolyFast_take (ps : List (W × W)) (p : List W) (k : Nat)
    (nd : ((ps.take k).map Prod.fst).Nodup) (many : k ≤ ps.length) (len : p.length = k)
    (clean : ∀ q ∈ ps.take k, q.2 = evalPoly q.1 p) : interpPolyFast (ps.take k) = p := by
  rw [interpPolyFast_eq]
  apply evalPoly_unique_of_nodup ((ps.take k).map Prod.fst) _ _
    (by rw [interpPoly_length, List.length_map])
    (by rw [List.length_map, List.length_take_of_le many, len]) nd
  intro x hx
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hx
  exact (evalPoly_interpPoly _ nd q hq).trans (clean q hq)

/-- Coset position `j` as an extension scalar, the point `cosetPoint` encodes. -/
@[inline, expose] def shiftedPoint (n rate j : Nat) : W := rsPoint (j + 2^(n+rate))

theorem shiftedPoint_injective {n rate i j : Nat} (cap : n + rate + 1 ≤ 64)
    (hi : i < 2^(n+rate)) (hj : j < 2^(n+rate))
    (eq : shiftedPoint n rate i = shiftedPoint n rate j) : i = j := by
  have lim : 2^(n+rate) * 2 ≤ 2^64 := by
    rw [← Nat.pow_succ]; exact Nat.pow_le_pow_right (by decide) cap
  have e := rsPoint_injective _ _ (by omega) (by omega) eq
  omega

/-- Every coset symbol of the MLE encoding is an evaluation of `codeCoeffs`. -/
theorem shifted_codeword (n rate : Nat) (f : Tab) (cap : n + rate + 1 ≤ 64)
    (i : Nat) (hi : i < 2^(n+rate)) :
    mle (cosetPoint n rate i) f = evalPoly (shiftedPoint n rate i) (codeCoeffs n f) := by
  rw [evalPoly_codeCoeffs, cosetPoint_eq_deepPoint_exec n rate i cap hi]
  all_goals rfl

/-- Evaluate a polynomial on block zero and invert the shifted transform. -/
@[expose] def cosetBlock (n rate : Nat) (p : List W) : Scaled.Prepared W :=
  inverseCosetBuffer n rate 0 (fun j => evalPoly (shiftedPoint n rate j) p)

theorem cosetBlock_exact (n rate : Nat) (f : Tab) (cap : n + rate + 1 ≤ 64)
    (i : Nat) (hi : i < 2^n) : (cosetBlock n rate (codeCoeffs n f)).read i = f i := by
  apply Scaled384.inverseCoset_of_agreement n rate 0
    (fun j => evalPoly (shiftedPoint n rate j) (codeCoeffs n f)) f _ i hi
  intro j hj
  rw [Nat.mul_zero, Nat.add_zero, shifted_codeword n rate f cap j
    (Nat.lt_of_lt_of_le hj (Nat.pow_le_pow_right (by decide) (Nat.le_add_right n rate)))]
  all_goals rfl

/-- Erasure decoding from any samples whose first `2^n` entries are distinct. -/
@[expose] def decodeErasures (n rate : Nat) (points : List (W × W)) : Scaled.Prepared W :=
  cosetBlock n rate (interpPolyFast (points.take (2^n)))

theorem decodeErasures_exact (n rate : Nat) (points : List (W × W)) (f : Tab)
    (cap : n + rate + 1 ≤ 64) (many : 2^n ≤ points.length)
    (nd : ((points.take (2^n)).map Prod.fst).Nodup)
    (correct : ∀ pt ∈ points.take (2^n), pt.2 = evalPoly pt.1 (codeCoeffs n f))
    (i : Nat) (hi : i < 2^n) : (decodeErasures n rate points).read i = f i := by
  rw [decodeErasures, interpPolyFast_take points _ _ nd many (codeCoeffs_length _ _) correct]
  exact cosetBlock_exact n rate f cap i hi

end CosetPad

/-! ## 4. Low-half witness-pad translation and whole-view `[f_wit, f_mask]` bijection -/

private theorem sendRounds_pads_congr (p₁ p₂ : Pads W) (k : Nat) :
    ∀ (idx : Nat) (st : Σ n, Columns W n) (seed : Digest384),
    (∀ j, idx ≤ j → j < idx + k → p₁.round j = p₂.round j) →
    sendRounds p₁ k (idx, st) seed = sendRounds p₂ k (idx, st) seed := by
  induction k with
  | zero => intros; rfl
  | succ k ih =>
    intro idx st seed h
    have h0 : p₁.round idx = p₂.round idx := h idx (Nat.le_refl _) (by omega)
    have hmsg : emitColumns gf192RingModel p₁ (idx, st) =
        emitColumns gf192RingModel p₂ (idx, st) := by
      dsimp only [emitColumns]; rw [h0]
    rw [sendRounds, sendRounds]
    dsimp only
    rw [hmsg]
    let msg := emitColumns gf192RingModel p₂ (idx, st)
    let s := nextRound seed msg
    have hstep : stepColumns gf192RingModel (idx, st) msg (CircuitFS.sample s) =
        (idx + 1, (stepColumns gf192RingModel (idx, st) msg (CircuitFS.sample s)).2) := by
      unfold stepColumns; split <;> rfl
    rw [hstep]
    exact congrArg (msg :: ·)
      (ih (idx + 1) _ s (fun j hlo hhi => h j (by omega) (by omega)))

private theorem padClaim_pads_congr {R : Type} (C : CommRingModel R)
    (p₁ p₂ : Pads R) (xs : List R)
    (h : ∀ j < xs.length, p₁.round j = p₂.round j) :
    padClaim C p₁ xs = padClaim C p₂ xs := by
  suffices ∀ (ys : List R) (idx : Nat) (acc : R),
      (∀ j, idx ≤ j → j < idx + ys.length → p₁.round j = p₂.round j) →
      ys.foldl (padStep C p₁) (idx, acc) =
        ys.foldl (padStep C p₂) (idx, acc) by
    unfold padClaim
    rw [this xs 0 C.zero (fun j _ hj => h j (by omega))]
  intro ys
  induction ys with
  | nil => intros; rfl
  | cons y ys ih =>
    intro idx acc hsub
    rw [List.foldl_cons, List.foldl_cons]
    have h0 : p₁.round idx = p₂.round idx := hsub idx (Nat.le_refl _) (by simp)
    dsimp only [padStep]
    rw [h0]
    exact ih (idx + 1) _ (fun j hlo hhi => hsub j (by omega) (by simp at hhi ⊢; omega))

private theorem oracleOpening_pads_congr {R : Type} (C : CommRingModel R) {d : Nat}
    (cols : Columns R d) (p₁ p₂ : Pads R)
    (xs : List R) (hround : ∀ j < xs.length, p₁.round j = p₂.round j)
    (hterm : p₁.terminal = p₂.terminal) :
    oracleOpening C cols p₁ xs = oracleOpening C cols p₂ xs := by
  dsimp only [oracleOpening]
  rw [padClaim_pads_congr C p₁ p₂ xs hround, hterm]

@[expose] def wordAt (t : Words W) (r : Nat) : W :=
  if r = 0 then t.1 else if r = 1 then t.2.1 else t.2.2

/-- Flat Stage-0 witness-table layout placing `wit` on `0 .. n - 1`, `p` on
`n .. n + 3*d + 2`, `q` on `n + 3*d + 3 .. n + 3*d + 6`, and `f` elsewhere. -/
@[expose] def assembleLowWitnessTable (n d : Nat) (wit : Array W)
    (p : Pads W) (q : ResponseMasks W) (f : Tab) : Tab :=
  let base := n + 3 * d
  fun i =>
    if i < n then wit[i]?.getD gf192Zero
    else if i < base then wordAt (p.round ((i - n) / 3)) ((i - n) % 3)
    else if i = base then p.terminal.1
    else if i = base + 1 then p.terminal.2.1
    else if i = base + 2 then p.terminal.2.2
    else if i = base + 3 then q.1.1
    else if i = base + 4 then q.1.2
    else if i = base + 5 then q.2.1
    else if i = base + 6 then q.2.2
    else f i

private theorem assembleLowWitnessTable_wire (n d : Nat) (wit : Array W)
    (p : Pads W) (q : ResponseMasks W) (f : Tab) (i : Nat) (hi : i < n) :
    assembleLowWitnessTable n d wit p q f i = wit[i]?.getD gf192Zero := by
  unfold assembleLowWitnessTable
  rw [ite_eq_left hi]

private theorem assembleLowWitnessTable_high (n d : Nat) (wit : Array W)
    (p : Pads W) (q : ResponseMasks W) (f : Tab) (i : Nat) (hi : n + 3 * d + 7 ≤ i) :
    assembleLowWitnessTable n d wit p q f i = f i := by
  unfold assembleLowWitnessTable
  repeat (rw [ite_eq_right (by omega)])

private theorem assembleLowWitnessTable_round (n d : Nat) (wit : Array W)
    (p : Pads W) (q : ResponseMasks W) (f : Tab) (j : Nat) (hj : j < d) :
    (pads n d (assembleLowWitnessTable n d wit p q f)).round j = p.round j := by
  dsimp only [pads]
  have h0 : wordAt (p.round j) 0 = (p.round j).1 := rfl
  have h1 : wordAt (p.round j) 1 = (p.round j).2.1 := rfl
  have h2 : wordAt (p.round j) 2 = (p.round j).2.2 := rfl
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · dsimp only; unfold assembleLowWitnessTable
    rw [ite_eq_right (by omega), ite_eq_left (by omega),
      show (n + 3 * j - n) / 3 = j by omega, show (n + 3 * j - n) % 3 = 0 by omega, h0]
  · dsimp only; unfold assembleLowWitnessTable
    rw [ite_eq_right (by omega), ite_eq_left (by omega),
      show (n + 3 * j + 1 - n) / 3 = j by omega, show (n + 3 * j + 1 - n) % 3 = 1 by omega, h1]
  · dsimp only; unfold assembleLowWitnessTable
    rw [ite_eq_right (by omega), ite_eq_left (by omega),
      show (n + 3 * j + 2 - n) / 3 = j by omega, show (n + 3 * j + 2 - n) % 3 = 2 by omega, h2]

private theorem assembleLowWitnessTable_terminal (n d : Nat) (wit : Array W)
    (p : Pads W) (q : ResponseMasks W) (f : Tab) :
    (pads n d (assembleLowWitnessTable n d wit p q f)).terminal = p.terminal := by
  dsimp only [pads]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · dsimp only; unfold assembleLowWitnessTable
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
  · dsimp only; unfold assembleLowWitnessTable
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
  · dsimp only; unfold assembleLowWitnessTable
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_left rfl]

private theorem assembleLowWitnessTable_resp (n d : Nat) (wit : Array W)
    (p : Pads W) (q : ResponseMasks W) (f : Tab) :
    let g := assembleLowWitnessTable n d wit p q f
    let base := n + 3 * d
    ((g (base + 3), g (base + 4)), (g (base + 5), g (base + 6))) = q := by
  dsimp only [assembleLowWitnessTable]
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;>
    repeat (first | rw [ite_eq_left rfl] | rw [ite_eq_right (by omega)])

private theorem assembleLowWitnessTable_id (n d : Nat) (wit : Array W)
    (p : Pads W) (q : ResponseMasks W) (f g : Tab)
    (hw : ∀ i < n, wit[i]?.getD gf192Zero = g i)
    (hr : ∀ j < d, p.round j = (pads n d g).round j)
    (ht : p.terminal = (pads n d g).terminal)
    (hq : q = ((g (n + 3 * d + 3), g (n + 3 * d + 4)),
               (g (n + 3 * d + 5), g (n + 3 * d + 6))))
    (hhi : ∀ i, n + 3 * d + 7 ≤ i → f i = g i) :
    assembleLowWitnessTable n d wit p q f = g := by
  funext i
  unfold assembleLowWitnessTable
  by_cases hi0 : i < n
  · rw [ite_eq_left hi0, hw i hi0]
  · rw [ite_eq_right hi0]
    by_cases hi1 : i < n + 3 * d
    · rw [ite_eq_left hi1]
      have hj : (i - n) / 3 < d := by omega
      rw [hr _ hj]
      dsimp only [pads, wordAt]
      have hrem : (i - n) % 3 = 0 ∨ (i - n) % 3 = 1 ∨ (i - n) % 3 = 2 := by omega
      rcases hrem with h0 | h1 | h2
      · rw [h0, ite_eq_left rfl]; exact congrArg g (by omega)
      · rw [h1, ite_eq_right (by decide), ite_eq_left rfl]; exact congrArg g (by omega)
      · rw [h2, ite_eq_right (by decide), ite_eq_right (by decide)]; exact congrArg g (by omega)
    · rw [ite_eq_right hi1]
      by_cases hb0 : i = n + 3 * d
      · rw [ite_eq_left hb0, ht, hb0]; rfl
      · rw [ite_eq_right hb0]
        by_cases hb1 : i = n + 3 * d + 1
        · rw [ite_eq_left hb1, ht, hb1]; rfl
        · rw [ite_eq_right hb1]
          by_cases hb2 : i = n + 3 * d + 2
          · rw [ite_eq_left hb2, ht, hb2]; rfl
          · rw [ite_eq_right hb2]
            by_cases hb3 : i = n + 3 * d + 3
            · rw [ite_eq_left hb3, hq, hb3]
            · rw [ite_eq_right hb3]
              by_cases hb4 : i = n + 3 * d + 4
              · rw [ite_eq_left hb4, hq, hb4]
              · rw [ite_eq_right hb4]
                by_cases hb5 : i = n + 3 * d + 5
                · rw [ite_eq_left hb5, hq, hb5]
                · rw [ite_eq_right hb5]
                  by_cases hb6 : i = n + 3 * d + 6
                  · rw [ite_eq_left hb6, hq, hb6]
                  · rw [ite_eq_right hb6]; exact hhi i (by omega)

/-- Translate the private wires `0 .. s.numWires - 1` and low-half circuit / `SealC`
pads `s.numWires .. s.base + 6` from `wit_a` to `wit_b` at public seed `init`,
leaving all entries `i ≥ s.base + 7` (including the high-half Stage-0 coset pads
`2^(s.depth - 1) .. 2^s.depth - 1`) unchanged. -/
@[expose] def translateLowWitnessTable (s : CircuitDynamicStatement)
    (wit_a wit_b : Array W) (init : Digest384) (f : Tab) : Tab :=
  let τ := separation s.circuit.depth init
  let cols_a := columns gf192RingModel s.circuit s.pubInputs wit_a τ
  let cols_b := columns gf192RingModel s.circuit s.pubInputs wit_b τ
  let bank := pads s.numWires s.circuit.depth f
  let ms := sendRounds bank s.circuit.depth (0, ⟨s.circuit.depth, cols_a⟩) init
  let log := replayRounds init ms
  let seed := log.1
  let xs := log.2.map Prod.snd
  let x := tauPoint gf192RingModel (m := s.circuit.depth) xs
  let w := eqAt gf192RingModel τ x
  let o := oracleOpening gf192RingModel cols_a bank xs
  let v_a := atColumns gf192RingModel cols_a x
  let v_b := atColumns gf192RingModel cols_b x
  let z := answerSeal s.base f seed v_a w o
  let e := CircuitFS.sample (maskSeed seed o z.k0 z.k1)
  let p' := translatePads gf192RingModel cols_a cols_b xs bank
  let u : ResponseMasks W := ((f (s.base + 3), f (s.base + 4)), (f (s.base + 5), f (s.base + 6)))
  let q := translateResponse gf192RingModel w e v_a.1 v_a.2.1 v_b.1 v_b.2.1 u
  assembleLowWitnessTable s.numWires s.circuit.depth wit_b p' q f

theorem translateLowWitnessTable_wires (s : CircuitDynamicStatement)
    (wit_a wit_b : Array W) (init : Digest384) (f : Tab) (i : Nat) (hi : i < s.numWires) :
    translateLowWitnessTable s wit_a wit_b init f i = wit_b[i]?.getD gf192Zero :=
  assembleLowWitnessTable_wire _ _ _ _ _ _ i hi

theorem translateLowWitnessTable_high_eq (s : CircuitDynamicStatement)
    (wit_a wit_b : Array W) (init : Digest384) (f : Tab) (i : Nat) (hi : s.base + 7 ≤ i) :
    translateLowWitnessTable s wit_a wit_b init f i = f i :=
  assembleLowWitnessTable_high _ _ _ _ _ _ i hi

private theorem translateLowWitnessTable_pads (s : CircuitDynamicStatement)
    (wit_a wit_b : Array W) (init : Digest384) (f : Tab) :
    let τ := separation s.circuit.depth init
    let cols_a := columns gf192RingModel s.circuit s.pubInputs wit_a τ
    let cols_b := columns gf192RingModel s.circuit s.pubInputs wit_b τ
    let bank := pads s.numWires s.circuit.depth f
    let ms := sendRounds bank s.circuit.depth (0, ⟨s.circuit.depth, cols_a⟩) init
    let xs := (replayRounds init ms).2.map Prod.snd
    let p' := translatePads gf192RingModel cols_a cols_b xs bank
    let f' := translateLowWitnessTable s wit_a wit_b init f
    (∀ j < s.circuit.depth, (pads s.numWires s.circuit.depth f').round j = p'.round j) ∧
    (pads s.numWires s.circuit.depth f').terminal = p'.terminal :=
  ⟨fun j hj => assembleLowWitnessTable_round _ _ _ _ _ _ j hj,
   assembleLowWitnessTable_terminal _ _ _ _ _ _⟩

private theorem translateLowWitnessTable_resp (s : CircuitDynamicStatement)
    (wit_a wit_b : Array W) (init : Digest384) (f : Tab) :
    let τ := separation s.circuit.depth init
    let cols_a := columns gf192RingModel s.circuit s.pubInputs wit_a τ
    let cols_b := columns gf192RingModel s.circuit s.pubInputs wit_b τ
    let bank := pads s.numWires s.circuit.depth f
    let ms := sendRounds bank s.circuit.depth (0, ⟨s.circuit.depth, cols_a⟩) init
    let log := replayRounds init ms
    let xs := log.2.map Prod.snd
    let x := tauPoint gf192RingModel (m := s.circuit.depth) xs
    let w := eqAt gf192RingModel τ x
    let o := oracleOpening gf192RingModel cols_a bank xs
    let v_a := atColumns gf192RingModel cols_a x
    let v_b := atColumns gf192RingModel cols_b x
    let z := answerSeal s.base f log.1 v_a w o
    let e := CircuitFS.sample (maskSeed log.1 o z.k0 z.k1)
    let u : ResponseMasks W := ((f (s.base + 3), f (s.base + 4)), (f (s.base + 5), f (s.base + 6)))
    let f' := translateLowWitnessTable s wit_a wit_b init f
    ((f' (s.base + 3), f' (s.base + 4)), (f' (s.base + 5), f' (s.base + 6))) =
      translateResponse gf192RingModel w e v_a.1 v_a.2.1 v_b.1 v_b.2.1 u :=
  assembleLowWitnessTable_resp _ _ _ _ _ _

/-- Any witness table `g` agreeing with `translateLowWitnessTable s a.privWires b.privWires init f`
on the low half `0 .. s.base + 6` produces the exact same cubic messages `ms`,
opening `o`, `SealC` response `z`, and satisfies `(terminal s τ seed xs o z).eval g = 0`. -/
theorem translateLowWitnessTable_view (s : CircuitDynamicStatement)
    (a b : CircuitDynamicWitness) (ha : ValidCircuitWitness s a = true)
    (hb : ValidCircuitWitness s b = true) (init : Digest384) (f g : Tab)
    (hlow : ∀ i < s.base + 7, g i = translateLowWitnessTable s a.privWires b.privWires init f i) :
    let τ := separation s.circuit.depth init
    let cols_a := columns gf192RingModel s.circuit s.pubInputs a.privWires τ
    let cols_b := columns gf192RingModel s.circuit s.pubInputs b.privWires τ
    let bank_a := pads s.numWires s.circuit.depth f
    let bank_b := pads s.numWires s.circuit.depth g
    let ms_a := sendRounds bank_a s.circuit.depth (0, ⟨s.circuit.depth, cols_a⟩) init
    let ms_b := sendRounds bank_b s.circuit.depth (0, ⟨s.circuit.depth, cols_b⟩) init
    let log := replayRounds init ms_a
    let xs := log.2.map Prod.snd
    let x := tauPoint gf192RingModel (m := s.circuit.depth) xs
    let w := eqAt gf192RingModel τ x
    let o_a := oracleOpening gf192RingModel cols_a bank_a xs
    let o_b := oracleOpening gf192RingModel cols_b bank_b xs
    let z_a := answerSeal s.base f log.1 (atColumns gf192RingModel cols_a x) w o_a
    let z_b := answerSeal s.base g log.1 (atColumns gf192RingModel cols_b x) w o_b
    ms_b = ms_a ∧
    o_b = o_a ∧
    z_b = z_a ∧
    (terminal s τ log.1 xs o_b z_b).eval g = gf192Zero := by
  intro τ cols_a cols_b bank_a bank_b ms_a ms_b log xs x w o_a o_b z_a z_b
  have hbEq : s.base = s.numWires + 3 * s.circuit.depth := rfl
  let f' := translateLowWitnessTable s a.privWires b.privWires init f
  obtain ⟨hpRound, hpTerm⟩ := translateLowWitnessTable_pads s a.privWires b.privWires init f
  have hgRound : ∀ j < s.circuit.depth, bank_b.round j = (pads s.numWires s.circuit.depth f').round j := by
    intro j hj
    dsimp only [bank_b, pads]
    rw [hlow (s.numWires + 3 * j) (by omega),
        hlow (s.numWires + 3 * j + 1) (by omega),
        hlow (s.numWires + 3 * j + 2) (by omega)]
  have hgTerm : bank_b.terminal = (pads s.numWires s.circuit.depth f').terminal := by
    dsimp only [bank_b, pads]
    change (g s.base, g (s.base + 1), g (s.base + 2)) =
      (f' s.base, f' (s.base + 1), f' (s.base + 2))
    rw [hlow s.base (by omega), hlow (s.base + 1) (by omega), hlow (s.base + 2) (by omega)]
  let p' := translatePads gf192RingModel cols_a cols_b xs bank_a
  have hxsLen : xs.length = s.circuit.depth := by
    dsimp only [xs, log]
    rw [List.length_map, ← List.length_map (f := Prod.fst)]
    exact (congrArg List.length (replay_messages init ms_a)).trans (send_length _ _ _ _)
  have haClear : s.circuit.evalClear gf192RingModel s.pubInputs a.privWires = true :=
    (Bool.and_eq_true_iff.mp ha).2
  have hbClear : s.circuit.evalClear gf192RingModel s.pubInputs b.privWires = true :=
    (Bool.and_eq_true_iff.mp hb).2
  have hzcEq : proveCircuitZerocheck gf192RingModel s.circuit s.pubInputs b.privWires τ p' xs =
      ⟨log.2, o_a⟩ :=
    (proveCircuitZerocheck_same_view gf192RingModel s.circuit s.pubInputs
      a.privWires b.privWires τ xs bank_a haClear hbClear hxsLen).trans
      (send_prover s a.privWires bank_a init)
  have hmsEq : ms_b = ms_a := by
    have hsendP' : sendRounds bank_b s.circuit.depth (0, ⟨s.circuit.depth, cols_b⟩) init =
        sendRounds p' s.circuit.depth (0, ⟨s.circuit.depth, cols_b⟩) init :=
      sendRounds_pads_congr bank_b p' s.circuit.depth 0 ⟨s.circuit.depth, cols_b⟩ init
        (fun j _ hj => (hgRound j (by omega)).trans (hpRound j (by omega)))
    have hplayP' : playColumns gf192RingModel cols_b p' xs = log.2 := by
      have h := congrArg CircuitProof.rounds hzcEq
      dsimp only [proveCircuitZerocheck] at h
      exact h
    have haux : ∀ (k idx : Nat) (st : Σ n, Columns W n) (sd : Digest384)
        (pre tail : RoundLog W),
        log.2 = pre ++ tail →
        pre.length = idx →
        tail.length = k →
        replayRounds sd (tail.map Prod.fst) = (log.1, tail) →
        playState (fun st' _ => emitColumns gf192RingModel p' st')
          (stepColumns gf192RingModel) (idx, st) pre.reverse (tail.map Prod.snd) = log.2 →
        sendRounds p' k (idx, st) sd = tail.map Prod.fst := by
      intro k
      induction k with
      | zero =>
        intro idx st sd pre tail _ _ htl _ _
        rw [List.eq_nil_of_length_eq_zero htl]; rfl
      | succ k ih =>
        intro idx st sd pre tail hsplit hpre htl hrep hplay
        cases tail with
        | nil => cases htl
        | cons hd tl =>
          obtain ⟨msg₀, x₀⟩ := hd
          rw [List.map_cons, replayRounds] at hrep
          dsimp only at hrep
          have hx₀ : x₀ = CircuitFS.sample (nextRound sd msg₀) := by
            have := congrArg (fun r : Digest384 × RoundLog W => (r.2.headD (msg₀, x₀)).2) hrep
            exact this.symm
          rw [List.map_cons, playState] at hplay
          dsimp only at hplay
          have hhead : emitColumns gf192RingModel p' (idx, st) = msg₀ := by
            have h1 := congrArg (fun l : RoundLog W => l[idx]?) hplay
            have hps : ∀ (ys : List W) (s0 : ColumnState W) (acc0 : RoundLog W),
                ∃ rest, playState (fun s' _ => emitColumns gf192RingModel p' s')
                  (stepColumns gf192RingModel) s0 acc0 ys = acc0.reverse ++ rest := by
              intro ys
              induction ys with
              | nil => intro s0 acc0; exact ⟨[], (List.append_nil _).symm⟩
              | cons y ys ihy =>
                intro s0 acc0
                obtain ⟨rest, hr⟩ := ihy _ ((emitColumns gf192RingModel p' s0, y) :: acc0)
                rw [playState, hr, List.reverse_cons, List.append_assoc]
                exact ⟨_, rfl⟩
            obtain ⟨rest, hr⟩ := hps (tl.map Prod.snd)
              (stepColumns gf192RingModel (idx, st) (emitColumns gf192RingModel p' (idx, st)) x₀)
              ((emitColumns gf192RingModel p' (idx, st), x₀) :: pre.reverse)
            rw [hr, List.reverse_cons, List.reverse_reverse, List.append_assoc,
              List.singleton_append, hsplit, List.getElem?_append_right (by omega),
              List.getElem?_append_right (by omega), hpre, Nat.sub_self] at h1
            simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h1
            exact h1.1
          rw [sendRounds]
          dsimp only
          rw [hhead, ← hx₀]
          have hstep : stepColumns gf192RingModel (idx, st) msg₀ x₀ =
              (idx + 1, (stepColumns gf192RingModel (idx, st) msg₀ x₀).2) := by
            unfold stepColumns; split <;> rfl
          rw [hstep]
          apply congrArg (msg₀ :: ·)
          refine ih (idx + 1) _ (nextRound sd msg₀) (pre ++ [(msg₀, x₀)]) tl
            (by rw [List.append_assoc, List.singleton_append]; exact hsplit)
            (by rw [List.length_append, List.length_singleton, hpre])
            (Nat.succ.inj htl)
            (Prod.ext (Prod.mk.inj hrep).1 (List.cons.inj (Prod.mk.inj hrep).2).2)
            ?_
          rw [List.reverse_append, List.reverse_singleton, List.singleton_append]
          rw [hhead, hstep] at hplay
          exact hplay
    have hlogLen : log.2.length = s.circuit.depth := by
      have h := hxsLen
      dsimp only [xs] at h
      rwa [List.length_map] at h
    have hrepAll : replayRounds init (log.2.map Prod.fst) = (log.1, log.2) := by
      rw [replay_messages init ms_a]
    rw [show ms_b = sendRounds bank_b s.circuit.depth (0, ⟨s.circuit.depth, cols_b⟩) init from rfl,
        hsendP',
        haux s.circuit.depth 0 ⟨s.circuit.depth, cols_b⟩ init [] log.2 rfl rfl hlogLen
          hrepAll hplayP',
        replay_messages init ms_a]
  have hoEq : o_b = o_a := by
    have h1 : o_b = oracleOpening gf192RingModel cols_b p' xs :=
      oracleOpening_pads_congr gf192RingModel cols_b bank_b p' xs
        (fun j hj => (hgRound j (hxsLen ▸ hj)).trans (hpRound j (hxsLen ▸ hj)))
        (hgTerm.trans hpTerm)
    have h2 : oracleOpening gf192RingModel cols_b p' xs = o_a := by
      have hcoins : (playColumns gf192RingModel cols_b p' xs).map Prod.snd = xs := by
        rw [playColumns_eq, played_coins]
      have h := congrArg CircuitProof.opening hzcEq
      dsimp only [proveCircuitZerocheck] at h
      change oracleOpening gf192RingModel cols_b p'
        ((playColumns gf192RingModel cols_b p' xs).map Prod.snd) = o_a at h
      rwa [hcoins] at h
    exact h1.trans h2
  have hzEq : z_b = z_a := by
    let v_a := atColumns gf192RingModel cols_a x
    let v_b := atColumns gf192RingModel cols_b x
    let e := CircuitFS.sample (maskSeed log.1 o_a z_a.k0 z_a.k1)
    let u : ResponseMasks W := ((f (s.base + 3), f (s.base + 4)), (f (s.base + 5), f (s.base + 6)))
    let q := translateResponse gf192RingModel w e v_a.1 v_a.2.1 v_b.1 v_b.2.1 u
    have hresp := respond_same_view w e v_a.1 v_a.2.1 v_b.1 v_b.2.1 u
    have hqTuple := translateLowWitnessTable_resp s a.privWires b.privWires init f
    have hg3 : g (s.base + 3) = q.1.1 :=
      (hlow (s.base + 3) (by omega)).trans (congrArg (fun r => r.1.1) hqTuple)
    have hg4 : g (s.base + 4) = q.1.2 :=
      (hlow (s.base + 4) (by omega)).trans (congrArg (fun r => r.1.2) hqTuple)
    have hg5 : g (s.base + 5) = q.2.1 :=
      (hlow (s.base + 5) (by omega)).trans (congrArg (fun r => r.2.1) hqTuple)
    have hg6 : g (s.base + 6) = q.2.2 :=
      (hlow (s.base + 6) (by omega)).trans (congrArg (fun r => r.2.2) hqTuple)
    dsimp only [z_b, answerSeal]
    rw [hoEq, hg3, hg4, hg5, hg6, hresp.2.1]
    have hk : preResponse w v_a.1 v_a.2.1 (f (s.base + 3)) (f (s.base + 4))
        (f (s.base + 5)) (f (s.base + 6)) = (z_a.k0, z_a.k1) := rfl
    rw [hk]
    exact hresp.2.2
  have hterm : (terminal s τ log.1 xs o_b z_b).eval g = gf192Zero := by
    have hbSize : b.privWires.size = s.numWires :=
      of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hb).1).2
    have hgWires : ∀ i < b.privWires.size, g i = b.privWires[i]?.getD gf192Zero := by
      intro i hi
      rw [hbSize] at hi
      rw [hlow i (by omega), translateLowWitnessTable_wires _ _ _ _ _ i hi]
    exact terminal_honest s b.privWires g τ log.1 xs hbSize hgWires hxsLen
  exact ⟨hmsEq, hoEq, hzEq, hterm⟩

/-- If `g` agrees with `translateLowWitnessTable s a.privWires b.privWires init f`
on `0 .. s.base + 6`, then translating `g` back from `b` to `a` restores `f` on
`0 .. s.base + 6` and leaves `g` untouched on `s.base + 7 .. ∞`. -/
theorem translateLowWitnessTable_back_of_agree (s : CircuitDynamicStatement)
    (a b : CircuitDynamicWitness) (ha : ValidCircuitWitness s a = true)
    (hb : ValidCircuitWitness s b = true) (init : Digest384) (f g : Tab)
    (hwires : ∀ i < s.numWires, f i = a.privWires[i]?.getD gf192Zero)
    (hlow : ∀ i < s.base + 7, g i = translateLowWitnessTable s a.privWires b.privWires init f i) :
    translateLowWitnessTable s b.privWires a.privWires init g =
      fun i => if i < s.base + 7 then f i else g i := by
  have hbEq : s.base = s.numWires + 3 * s.circuit.depth := rfl
  obtain ⟨hms, ho, hz, _⟩ := translateLowWitnessTable_view s a b ha hb init f g hlow
  obtain ⟨hpRound, hpTerm⟩ := translateLowWitnessTable_pads s a.privWires b.privWires init f
  have hqTuple := translateLowWitnessTable_resp s a.privWires b.privWires init f
  let τ := separation s.circuit.depth init
  let cols_a := columns gf192RingModel s.circuit s.pubInputs a.privWires τ
  let cols_b := columns gf192RingModel s.circuit s.pubInputs b.privWires τ
  let bank_a := pads s.numWires s.circuit.depth f
  let bank_g := pads s.numWires s.circuit.depth g
  let ms_a := sendRounds bank_a s.circuit.depth (0, ⟨s.circuit.depth, cols_a⟩) init
  let log := replayRounds init ms_a
  let xs := log.2.map Prod.snd
  let x := tauPoint gf192RingModel (m := s.circuit.depth) xs
  let w := eqAt gf192RingModel τ x
  let o_a := oracleOpening gf192RingModel cols_a bank_a xs
  let v_a := atColumns gf192RingModel cols_a x
  let v_b := atColumns gf192RingModel cols_b x
  let z_a := answerSeal s.base f log.1 v_a w o_a
  let e := CircuitFS.sample (maskSeed log.1 o_a z_a.k0 z_a.k1)
  let u : ResponseMasks W := ((f (s.base + 3), f (s.base + 4)), (f (s.base + 5), f (s.base + 6)))
  let q := translateResponse gf192RingModel w e v_a.1 v_a.2.1 v_b.1 v_b.2.1 u
  have hgRound : ∀ j < s.circuit.depth,
      bank_g.round j = (translatePads gf192RingModel cols_a cols_b xs bank_a).round j := by
    intro j hj
    have h1 : bank_g.round j =
        (pads s.numWires s.circuit.depth
          (translateLowWitnessTable s a.privWires b.privWires init f)).round j := by
      dsimp only [bank_g, pads]
      rw [hlow (s.numWires + 3 * j) (by omega),
          hlow (s.numWires + 3 * j + 1) (by omega),
          hlow (s.numWires + 3 * j + 2) (by omega)]
    exact h1.trans (hpRound j hj)
  have hgTerm : bank_g.terminal = (translatePads gf192RingModel cols_a cols_b xs bank_a).terminal := by
    have h1 : bank_g.terminal =
        (pads s.numWires s.circuit.depth
          (translateLowWitnessTable s a.privWires b.privWires init f)).terminal := by
      dsimp only [bank_g, pads]
      change (g s.base, g (s.base + 1), g (s.base + 2)) = _
      rw [hlow s.base (by omega), hlow (s.base + 1) (by omega), hlow (s.base + 2) (by omega)]
      rfl
    exact h1.trans hpTerm
  have hgResp : ((g (s.base + 3), g (s.base + 4)), (g (s.base + 5), g (s.base + 6))) = q := by
    rw [hlow (s.base + 3) (by omega), hlow (s.base + 4) (by omega),
        hlow (s.base + 5) (by omega), hlow (s.base + 6) (by omega)]
    exact hqTuple
  let target : Tab := fun i => if i < s.base + 7 then f i else g i
  have h1 : translateLowWitnessTable s b.privWires a.privWires init g =
      assembleLowWitnessTable s.numWires s.circuit.depth a.privWires
        (translatePads gf192RingModel cols_b cols_a xs bank_g)
        (translateResponse gf192RingModel w e v_b.1 v_b.2.1 v_a.1 v_a.2.1 q) g := by
    unfold translateLowWitnessTable
    dsimp only
    rw [hms, hz, ho, hgResp]
  rw [h1]
  apply assembleLowWitnessTable_id s.numWires s.circuit.depth a.privWires _ _ g target
  · intro i hi
    dsimp only [target]
    rw [ite_eq_left (by omega), hwires i hi]
  · intro j hj
    have h2 : (translatePads gf192RingModel cols_b cols_a xs bank_g).round j = bank_a.round j := by
      dsimp only [translatePads]
      rw [hgRound j hj]
      exact congrArg (fun p => p.round j)
        (translatePads_inverse gf192RingModel cols_a cols_b xs bank_a)
    rw [h2]
    dsimp only [bank_a, pads, target]
    rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega)]
  · have h2 : (translatePads gf192RingModel cols_b cols_a xs bank_g).terminal = bank_a.terminal := by
      dsimp only [translatePads]
      rw [hgTerm]
      exact congrArg Pads.terminal
        (translatePads_inverse gf192RingModel cols_a cols_b xs bank_a)
    rw [h2]
    dsimp only [bank_a, pads, target]
    rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega)]
  · rw [(respond_same_view w e v_a.1 v_a.2.1 v_b.1 v_b.2.1 u).1]
    dsimp only [u, target]
    rw [← hbEq, ite_eq_left (by omega), ite_eq_left (by omega),
        ite_eq_left (by omega), ite_eq_left (by omega)]
  · intro i hi
    dsimp only [target]
    rw [ite_eq_right (by omega)]

theorem translateLowWitnessTable_involutive (s : CircuitDynamicStatement)
    (a b : CircuitDynamicWitness) (ha : ValidCircuitWitness s a = true)
    (hb : ValidCircuitWitness s b = true) (init : Digest384) (f : Tab)
    (hwires : ∀ i < s.numWires, f i = a.privWires[i]?.getD gf192Zero) :
    translateLowWitnessTable s b.privWires a.privWires init
      (translateLowWitnessTable s a.privWires b.privWires init f) = f := by
  rw [translateLowWitnessTable_back_of_agree s a b ha hb init f _ hwires (fun _ _ => rfl)]
  funext i
  by_cases h : i < s.base + 7
  · rw [ite_eq_left h]
  · rw [ite_eq_right h]
    exact translateLowWitnessTable_high_eq s a.privWires b.privWires init f i (by omega)

@[expose] def wholeViewFinish (s : CircuitDynamicStatement) (salts : SaltSource)
    (mSeed : Digest384) (ws : Scaled.Weights) (γ : W)
    (comb δ_lo f_src f_dst0 f_mask : Tab) : Tab × Tab :=
  let out := runSCFolded (width s.depth) s.depth mSeed ws comb
  let s₀ := out.1.foldl Scaled384.scNext mSeed
  let n := remain s.depth
  let count := stageCount n 2 s.queries
  let nextRoot := (childSalted n 2 (salts 1) out.2).tree.root
  let ood₀ := mle (deepPoint n (Scaled384.outside (Scaled384.draw s₀ nextRoot))) out.2
  let qs₀ := indices n 2 count s₀ nextRoot ood₀
  let Δ_hi := CosetPad.highCosetDelta s.depth qs₀ δ_lo
  let f_dst : Tab := fun i => gf192AddExec (f_dst0 i) (Δ_hi i)
  (f_dst, translateCompanionMask γ f_src f_dst f_mask)

/-- Full whole-view Stage-0 table-pair bijection `(f_a, f_mask) ↦ (f_b, f_mask')`:
1. Translates low-half private wires and circuit / `SealC` pads (`0 .. s.base + 6`).
2. Computes the invariant Stage-0 query set `qs₀` from `comb := weighted [1, γ] [f_a, f_mask]`.
3. Translates the high-half (`2^(s.depth - 1) .. 2^s.depth - 1`) coset pads via
   `CosetPad.highCosetDelta s.depth qs₀` so every queried Stage-0 coset row of `f_b`
   matches `f_a`.
4. Translates `f_mask` via `translateCompanionMask γ f_a f_b f_mask` so `comb` is
   pointwise unchanged and every queried Stage-0 coset row of `f_mask'` also matches `f_mask`. -/
@[expose] def translateWholeView (s : CircuitDynamicStatement)
    (a b : CircuitDynamicWitness) (init : Digest384) (salts : SaltSource)
    (pair : Tab × Tab) : Tab × Tab :=
  let f_a := pair.1
  let f_mask := pair.2
  let f_b0 := translateLowWitnessTable s a.privWires b.privWires init f_a
  let τ := separation s.circuit.depth init
  let cols_a := columns gf192RingModel s.circuit s.pubInputs a.privWires τ
  let bank_a := pads s.numWires s.circuit.depth f_a
  let ms := sendRounds bank_a s.circuit.depth (0, ⟨s.circuit.depth, cols_a⟩) init
  let log := replayRounds init ms
  let xs := log.2.map Prod.snd
  let x := tauPoint gf192RingModel (m := s.circuit.depth) xs
  let o := oracleOpening gf192RingModel cols_a bank_a xs
  let z := answerSeal s.base f_a log.1 (atColumns gf192RingModel cols_a x)
    (eqAt gf192RingModel τ x) o
  let l := terminal s τ log.1 xs o z
  let sigma := Scaled.Gruen.fastTotal l.terms f_mask
  let mSeed := maskBatchSeed log.1 o z sigma
  let γ := Scaled384.outside mSeed
  wholeViewFinish s salts mSeed l.terms γ
    (weighted [gf192One, γ] [f_a, f_mask])
    (fun i => if i < 2^(s.depth - 1) then gf192AddExec (f_a i) (f_b0 i) else gf192Zero)
    f_a f_b0 f_mask

private theorem wholeViewFinish_eq (s : CircuitDynamicStatement) (salts : SaltSource)
    (mSeed : Digest384) (ws : Scaled.Weights) (γ : W)
    (comb δ_lo f_src f_dst0 f_mask : Tab) :
    let out := runSCFolded (width s.depth) s.depth mSeed ws comb
    let s₀ := out.1.foldl Scaled384.scNext mSeed
    let n := remain s.depth
    let count := stageCount n 2 s.queries
    let nextRoot := (childSalted n 2 (salts 1) out.2).tree.root
    let ood₀ := mle (deepPoint n (Scaled384.outside (Scaled384.draw s₀ nextRoot))) out.2
    let qs₀ := indices n 2 count s₀ nextRoot ood₀
    let Δ_hi := CosetPad.highCosetDelta s.depth qs₀ δ_lo
    let f_dst : Tab := fun i => gf192AddExec (f_dst0 i) (Δ_hi i)
    (wholeViewFinish s salts mSeed ws γ comb δ_lo f_src f_dst0 f_mask).1 = f_dst ∧
    (wholeViewFinish s salts mSeed ws γ comb δ_lo f_src f_dst0 f_mask).2 =
      translateCompanionMask γ f_src f_dst f_mask :=
  ⟨rfl, rfl⟩

private theorem finishProof_projection (s : CircuitDynamicStatement) (wit : Array W)
    (f fMask : Tab) (salts : SaltSource) (tree : Scaled384.Oracle)
    (τ : Fin s.circuit.depth → W) (ms : List (Words W)) (seed : Digest384) (tr : RoundLog W) :
    let xs := tr.map Prod.snd
    let cols := columns gf192RingModel s.circuit s.pubInputs wit τ
    let x := tauPoint gf192RingModel (m := s.circuit.depth) xs
    let bank := pads s.numWires s.circuit.depth f
    let o := oracleOpening gf192RingModel cols bank xs
    let z := answerSeal s.base f seed (atColumns gf192RingModel cols x)
      (eqAt gf192RingModel τ x) o
    let l := terminal s τ seed xs o z
    let sigma := Scaled.Gruen.fastTotal l.terms fMask
    let mSeed := maskBatchSeed seed o z sigma
    let γ := Scaled384.outside mSeed
    let p := finishProof s wit f fMask salts tree τ ms seed tr
    p.messages = ms ∧
    p.opening = o ∧
    p.response = z ∧
    p.maskEval = sigma ∧
    maskGamma seed p.opening p.response p.maskEval = γ ∧
    p.stages = proveScheduledSalted salts s.depth 0 s.depth 2 s.queries mSeed l.terms
      (maskedTarget l.offset γ sigma) [gf192One, γ] tree (weighted [gf192One, γ] [f, fMask]) := by
  intro xs cols x bank o z l sigma mSeed γ p
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_⟩
  change proveScheduledSalted salts s.depth 0 s.depth 2 s.queries mSeed l.terms
    (maskedTarget l.offset γ sigma) [gf192One, γ] tree
    (Scaled.materialize (2^s.depth) (weighted [gf192One, γ] [f, fMask])).read = _
  rw [Scaled.materialize_eq]

set_option maxHeartbeats 800000 in
private theorem finishProof_eq_of_same_view (s : CircuitDynamicStatement)
    (wit_a wit_b : Array W) (init : Digest384) (salts : SaltSource)
    (f_a f_mask f_b f_mask' : Tab)
    (hdepthPos : 0 < s.depth)
    (hms : sendRounds (pads s.numWires s.circuit.depth f_b) s.circuit.depth
        (0, ⟨s.circuit.depth, columns gf192RingModel s.circuit s.pubInputs wit_b
          (separation s.circuit.depth init)⟩) init =
      sendRounds (pads s.numWires s.circuit.depth f_a) s.circuit.depth
        (0, ⟨s.circuit.depth, columns gf192RingModel s.circuit s.pubInputs wit_a
          (separation s.circuit.depth init)⟩) init)
    (ho : let τ := separation s.circuit.depth init
      let ms_a := sendRounds (pads s.numWires s.circuit.depth f_a) s.circuit.depth
        (0, ⟨s.circuit.depth, columns gf192RingModel s.circuit s.pubInputs wit_a τ⟩) init
      let xs := (replayRounds init ms_a).2.map Prod.snd
      oracleOpening gf192RingModel (columns gf192RingModel s.circuit s.pubInputs wit_b τ)
        (pads s.numWires s.circuit.depth f_b) xs =
      oracleOpening gf192RingModel (columns gf192RingModel s.circuit s.pubInputs wit_a τ)
        (pads s.numWires s.circuit.depth f_a) xs)
    (hz : let τ := separation s.circuit.depth init
      let ms_a := sendRounds (pads s.numWires s.circuit.depth f_a) s.circuit.depth
        (0, ⟨s.circuit.depth, columns gf192RingModel s.circuit s.pubInputs wit_a τ⟩) init
      let log_a := replayRounds init ms_a
      let xs := log_a.2.map Prod.snd
      let x := tauPoint gf192RingModel (m := s.circuit.depth) xs
      answerSeal s.base f_b log_a.1
        (atColumns gf192RingModel (columns gf192RingModel s.circuit s.pubInputs wit_b τ) x)
        (eqAt gf192RingModel τ x)
        (oracleOpening gf192RingModel (columns gf192RingModel s.circuit s.pubInputs wit_b τ)
          (pads s.numWires s.circuit.depth f_b) xs) =
      answerSeal s.base f_a log_a.1
        (atColumns gf192RingModel (columns gf192RingModel s.circuit s.pubInputs wit_a τ) x)
        (eqAt gf192RingModel τ x)
        (oracleOpening gf192RingModel (columns gf192RingModel s.circuit s.pubInputs wit_a τ)
          (pads s.numWires s.circuit.depth f_a) xs))
    (hlEvalA : let τ := separation s.circuit.depth init
      let ms_a := sendRounds (pads s.numWires s.circuit.depth f_a) s.circuit.depth
        (0, ⟨s.circuit.depth, columns gf192RingModel s.circuit s.pubInputs wit_a τ⟩) init
      let log_a := replayRounds init ms_a
      let xs := log_a.2.map Prod.snd
      let x := tauPoint gf192RingModel (m := s.circuit.depth) xs
      let o_a := oracleOpening gf192RingModel (columns gf192RingModel s.circuit s.pubInputs wit_a τ)
        (pads s.numWires s.circuit.depth f_a) xs
      let z_a := answerSeal s.base f_a log_a.1
        (atColumns gf192RingModel (columns gf192RingModel s.circuit s.pubInputs wit_a τ) x)
        (eqAt gf192RingModel τ x) o_a
      (terminal s τ log_a.1 xs o_a z_a).eval f_a = gf192Zero)
    (hsigEq : let τ := separation s.circuit.depth init
      let ms_a := sendRounds (pads s.numWires s.circuit.depth f_a) s.circuit.depth
        (0, ⟨s.circuit.depth, columns gf192RingModel s.circuit s.pubInputs wit_a τ⟩) init
      let log_a := replayRounds init ms_a
      let xs := log_a.2.map Prod.snd
      let x := tauPoint gf192RingModel (m := s.circuit.depth) xs
      let o_a := oracleOpening gf192RingModel (columns gf192RingModel s.circuit s.pubInputs wit_a τ)
        (pads s.numWires s.circuit.depth f_a) xs
      let z_a := answerSeal s.base f_a log_a.1
        (atColumns gf192RingModel (columns gf192RingModel s.circuit s.pubInputs wit_a τ) x)
        (eqAt gf192RingModel τ x) o_a
      let l := terminal s τ log_a.1 xs o_a z_a
      Scaled.Gruen.fastTotal l.terms f_mask' = Scaled.Gruen.fastTotal l.terms f_mask)
    (hcombEq : let τ := separation s.circuit.depth init
      let ms_a := sendRounds (pads s.numWires s.circuit.depth f_a) s.circuit.depth
        (0, ⟨s.circuit.depth, columns gf192RingModel s.circuit s.pubInputs wit_a τ⟩) init
      let log_a := replayRounds init ms_a
      let xs := log_a.2.map Prod.snd
      let x := tauPoint gf192RingModel (m := s.circuit.depth) xs
      let o_a := oracleOpening gf192RingModel (columns gf192RingModel s.circuit s.pubInputs wit_a τ)
        (pads s.numWires s.circuit.depth f_a) xs
      let z_a := answerSeal s.base f_a log_a.1
        (atColumns gf192RingModel (columns gf192RingModel s.circuit s.pubInputs wit_a τ) x)
        (eqAt gf192RingModel τ x) o_a
      let l := terminal s τ log_a.1 xs o_a z_a
      let γ := Scaled384.outside (maskBatchSeed log_a.1 o_a z_a
        (Scaled.Gruen.fastTotal l.terms f_mask))
      weighted [gf192One, γ] [f_b, f_mask'] = weighted [gf192One, γ] [f_a, f_mask])
    (hrowsMatch : let τ := separation s.circuit.depth init
      let ms_a := sendRounds (pads s.numWires s.circuit.depth f_a) s.circuit.depth
        (0, ⟨s.circuit.depth, columns gf192RingModel s.circuit s.pubInputs wit_a τ⟩) init
      let log_a := replayRounds init ms_a
      let xs := log_a.2.map Prod.snd
      let x := tauPoint gf192RingModel (m := s.circuit.depth) xs
      let o_a := oracleOpening gf192RingModel (columns gf192RingModel s.circuit s.pubInputs wit_a τ)
        (pads s.numWires s.circuit.depth f_a) xs
      let z_a := answerSeal s.base f_a log_a.1
        (atColumns gf192RingModel (columns gf192RingModel s.circuit s.pubInputs wit_a τ) x)
        (eqAt gf192RingModel τ x) o_a
      let l := terminal s τ log_a.1 xs o_a z_a
      let sigma := Scaled.Gruen.fastTotal l.terms f_mask
      let mSeed := maskBatchSeed log_a.1 o_a z_a sigma
      let γ := Scaled384.outside mSeed
      let out := runSCFolded (width s.depth) s.depth mSeed l.terms
        (weighted [gf192One, γ] [f_a, f_mask])
      let s₀ := out.1.foldl Scaled384.scNext mSeed
      let n := remain s.depth
      let count := stageCount n 2 s.queries
      let nextRoot := (childSalted n 2 (salts 1) out.2).tree.root
      let ood₀ := mle (deepPoint n (Scaled384.outside (Scaled384.draw s₀ nextRoot))) out.2
      ∀ qIdx ∈ indices n 2 count s₀ nextRoot ood₀,
        (commitSalted s.depth 2 (salts 0) [f_b, f_mask']).row qIdx =
          (commitSalted s.depth 2 (salts 0) [f_a, f_mask]).row qIdx) :
    let tree_a := commitSalted s.depth 2 (salts 0) [f_a, f_mask]
    let tree_b := commitSalted s.depth 2 (salts 0) [f_b, f_mask']
    let τ := separation s.circuit.depth init
    let ms_a := sendRounds (pads s.numWires s.circuit.depth f_a) s.circuit.depth
      (0, ⟨s.circuit.depth, columns gf192RingModel s.circuit s.pubInputs wit_a τ⟩) init
    let ms_b := sendRounds (pads s.numWires s.circuit.depth f_b) s.circuit.depth
      (0, ⟨s.circuit.depth, columns gf192RingModel s.circuit s.pubInputs wit_b τ⟩) init
    let log_a := replayRounds init ms_a
    let log_b := replayRounds init ms_b
    let p_a := finishProof s wit_a f_a f_mask salts tree_a τ ms_a log_a.1 log_a.2
    let p_b := finishProof s wit_b f_b f_mask' salts tree_b τ ms_b log_b.1 log_b.2
    let γ_a := maskGamma log_a.1 p_a.opening p_a.response p_a.maskEval
    let γ_b := maskGamma log_b.1 p_b.opening p_b.response p_b.maskEval
    weighted [gf192One, γ_b] [f_b, f_mask'] = weighted [gf192One, γ_a] [f_a, f_mask] ∧
    p_b.messages = p_a.messages ∧
    p_b.opening = p_a.opening ∧
    p_b.response = p_a.response ∧
    p_b.maskEval = p_a.maskEval ∧
    γ_b = γ_a ∧
    p_b.stages.tail = p_a.stages.tail ∧
    ∃ st0_a st0_b,
      p_a.stages.head? = some st0_a ∧
      p_b.stages.head? = some st0_b ∧
      st0_b.messages = st0_a.messages ∧
      st0_b.root = st0_a.root ∧
      st0_b.ood = st0_a.ood ∧
      st0_b.opening.rows = st0_a.opening.rows ∧
      st0_b.opening.salts = st0_a.opening.salts ∧
      st0_b.opening.path.height = st0_a.opening.path.height ∧
      st0_b.opening.path.indices = st0_a.opening.path.indices ∧
      leafDigests st0_b.opening = leafDigests st0_a.opening := by
  intro tree_a tree_b τ ms_a ms_b log_a log_b p_a p_b γ_a γ_b
  obtain ⟨hmsgA, hoA, hzA, hmkA, hγA, hstA⟩ :=
    finishProof_projection s wit_a f_a f_mask salts tree_a τ ms_a log_a.1 log_a.2
  obtain ⟨hmsgB, hoB, hzB, hmkB, hγB, hstB⟩ :=
    finishProof_projection s wit_b f_b f_mask' salts tree_b τ ms_b log_b.1 log_b.2
  have hlogEq : log_b = log_a := congrArg (replayRounds init) hms
  have hlog1 : log_b.1 = log_a.1 := congrArg Prod.fst hlogEq
  have hlog2 : log_b.2 = log_a.2 := congrArg Prod.snd hlogEq
  have hpMsg : p_b.messages = p_a.messages := hmsgB.trans (hms.trans hmsgA.symm)
  have hpOpen : p_b.opening = p_a.opening := by
    dsimp only [p_b, p_a]
    rw [hoB, hoA, hlog2]; exact ho
  have hpResp : p_b.response = p_a.response := by
    dsimp only [p_b, p_a]
    rw [hzB, hzA, hlog1, hlog2]; exact hz
  have hpMask : p_b.maskEval = p_a.maskEval := by
    dsimp only [p_b, p_a]
    rw [hmkB, hmkA, hlog1, hlog2, hz, ho]; exact hsigEq
  have hγEq : γ_b = γ_a := by
    dsimp only [γ_b, γ_a]; rw [hlog1, hpOpen, hpResp, hpMask]
  let xs := log_a.2.map Prod.snd
  let x := tauPoint gf192RingModel (m := s.circuit.depth) xs
  let o_a := oracleOpening gf192RingModel
    (columns gf192RingModel s.circuit s.pubInputs wit_a τ)
    (pads s.numWires s.circuit.depth f_a) xs
  let z_a := answerSeal s.base f_a log_a.1
    (atColumns gf192RingModel (columns gf192RingModel s.circuit s.pubInputs wit_a τ) x)
    (eqAt gf192RingModel τ x) o_a
  let l := terminal s τ log_a.1 xs o_a z_a
  let sigma := Scaled.Gruen.fastTotal l.terms f_mask
  let mSeed := maskBatchSeed log_a.1 o_a z_a sigma
  let γ := Scaled384.outside mSeed
  have htargetEq : maskedTarget l.offset γ sigma =
      Scaled.total l.terms (weighted [gf192One, γ] [f_a, f_mask]) := by
    have hef : Scaled.total l.terms f_a = l.offset := (gf192RingModel.neg_unique hlEvalA).symm
    dsimp only [sigma, maskedTarget]
    rw [total_weighted_two, hef, Scaled.Gruen.fastTotal_eq]
  have hfuel : (s.depth - 1) + 1 = s.depth := by omega
  have hstB' : p_b.stages = proveScheduledSalted salts ((s.depth - 1) + 1) 0 s.depth 2 s.queries
      mSeed l.terms (Scaled.total l.terms (weighted [gf192One, γ] [f_a, f_mask]))
      [gf192One, γ] tree_b (weighted [gf192One, γ] [f_b, f_mask']) := by
    dsimp only [p_b]
    rw [hstB, hfuel, ← htargetEq]
    dsimp only [mSeed, γ, sigma, l, z_a, o_a, x, xs]
    rw [hlog1, hlog2, hz, ho, hsigEq]
  have hstA' : p_a.stages = proveScheduledSalted salts ((s.depth - 1) + 1) 0 s.depth 2 s.queries
      mSeed l.terms (Scaled.total l.terms (weighted [gf192One, γ] [f_a, f_mask]))
      [gf192One, γ] tree_a (weighted [gf192One, γ] [f_a, f_mask]) := by
    dsimp only [p_a]
    rw [hstA, hfuel, ← htargetEq]
  obtain ⟨st0_a, st0_b, hheadA, hheadB, htail, hmsg0, hroot0, hood0, _, _, _, hopen0⟩ :=
    proveScheduledSalted_same_comb salts (s.depth - 1) s.depth 2 s.queries mSeed l.terms γ
      f_a f_mask f_b f_mask' s.queries_pos hcombEq
  -- Identify the first stage so the row premise uses the actual query indices.
  have hrows0' : ∀ i ∈ indices (remain s.depth) 2 (stageCount (remain s.depth) 2 s.queries)
      ((runSCFolded (width s.depth) s.depth mSeed l.terms
        (weighted [gf192One, γ] [f_a, f_mask])).1.foldl Scaled384.scNext mSeed)
      st0_a.root st0_a.ood, tree_b.row i = tree_a.row i := by
    obtain ⟨_, _, _, _, _, hrep⟩ := Scaled384.replaySC_runSCFolded (width s.depth)
      s.depth mSeed l.terms (weighted [gf192One, γ] [f_a, f_mask])
    obtain ⟨_, hs, _⟩ := Scaled384.replaySC_trace hrep
    dsimp only [proveScheduledSalted] at hheadA
    rw [hrep] at hheadA
    dsimp only at hheadA
    split at hheadA <;> rw [← Option.some.inj hheadA, hs] <;> exact hrowsMatch
  obtain ⟨hrows0, hsalts0, hheight0, hidx0, hleaves0⟩ := hopen0 hrows0'
  rw [← hstA'] at hheadA htail
  rw [← hstB'] at hheadB htail
  refine ⟨?_, hpMsg, hpOpen, hpResp, hpMask, hγEq, htail, st0_a, st0_b, hheadA, hheadB,
    hmsg0, hroot0, hood0, hrows0, hsalts0, hheight0, hidx0, hleaves0⟩
  rw [hγEq]
  change weighted [gf192One, maskGamma log_a.1 p_a.opening p_a.response p_a.maskEval]
    [f_b, f_mask'] = _
  dsimp only [γ_a, p_a]
  rw [hγA]
  exact hcombEq

/-- Involutive bijection of `translateWholeView` on the Stage-0 table pair `(f_a, f_mask)`. -/
theorem translateWholeView_involutive (s : CircuitDynamicStatement)
    (a b : CircuitDynamicWitness) (ha : ValidCircuitWitness s a = true)
    (hb : ValidCircuitWitness s b = true) (init : Digest384) (salts : SaltSource)
    (f_a f_mask : Tab)
    (hwires : ∀ i < s.numWires, f_a i = a.privWires[i]?.getD gf192Zero) :
    translateWholeView s b a init salts (translateWholeView s a b init salts (f_a, f_mask)) =
      (f_a, f_mask) := by
  have haSize : a.privWires.size = s.numWires :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ha).1).2
  have hlowCap : s.base + 7 ≤ 2^(s.depth - 1) := s.low_half_capacity
  let f_b0 := translateLowWitnessTable s a.privWires b.privWires init f_a
  let τ := separation s.circuit.depth init
  let cols_a := columns gf192RingModel s.circuit s.pubInputs a.privWires τ
  let bank_a := pads s.numWires s.circuit.depth f_a
  let ms_a := sendRounds bank_a s.circuit.depth (0, ⟨s.circuit.depth, cols_a⟩) init
  let log_a := replayRounds init ms_a
  let xs := log_a.2.map Prod.snd
  let x := tauPoint gf192RingModel (m := s.circuit.depth) xs
  let o_a := oracleOpening gf192RingModel cols_a bank_a xs
  let z_a := answerSeal s.base f_a log_a.1 (atColumns gf192RingModel cols_a x)
    (eqAt gf192RingModel τ x) o_a
  let l := terminal s τ log_a.1 xs o_a z_a
  let sigma := Scaled.Gruen.fastTotal l.terms f_mask
  let mSeed := maskBatchSeed log_a.1 o_a z_a sigma
  let γ := Scaled384.outside mSeed
  let comb := weighted [gf192One, γ] [f_a, f_mask]
  let out := runSCFolded (width s.depth) s.depth mSeed l.terms comb
  let s₀ := out.1.foldl Scaled384.scNext mSeed
  let n := remain s.depth
  let count := stageCount n 2 s.queries
  let nextRoot := (childSalted n 2 (salts 1) out.2).tree.root
  let ood₀ := mle (deepPoint n (Scaled384.outside (Scaled384.draw s₀ nextRoot))) out.2
  let qs₀ := indices n 2 count s₀ nextRoot ood₀
  let δ_lo : Tab := fun i =>
    if i < 2^(s.depth - 1) then gf192AddExec (f_a i) (f_b0 i) else gf192Zero
  let Δ_hi := CosetPad.highCosetDelta s.depth qs₀ δ_lo
  let f_b : Tab := fun i => gf192AddExec (f_b0 i) (Δ_hi i)
  let f_mask' := translateCompanionMask γ f_a f_b f_mask
  have houtPair : translateWholeView s a b init salts (f_a, f_mask) = (f_b, f_mask') := by
    have hwvf := wholeViewFinish_eq s salts mSeed l.terms γ comb δ_lo f_a f_b0 f_mask
    exact Prod.ext hwvf.1 hwvf.2
  rw [houtPair]
  have hfbLow : ∀ i < 2^(s.depth - 1), f_b i = f_b0 i := by
    intro i hi
    dsimp only [f_b, Δ_hi]
    rw [CosetPad.highCosetDelta_low_zero s.depth qs₀ δ_lo i hi, gf192_add_zero]
  obtain ⟨hms, ho, hz, hlEvalB⟩ := translateLowWitnessTable_view s a b ha hb init f_a f_b
    (fun i hi => hfbLow i (Nat.lt_of_lt_of_le hi hlowCap))
  have hxsLen : xs.length = s.circuit.depth := by
    dsimp only [xs, log_a]
    rw [List.length_map, ← List.length_map (f := Prod.fst)]
    exact (congrArg List.length (replay_messages init ms_a)).trans (send_length _ _ _ _)
  have hlEvalA : l.eval f_a = gf192Zero :=
    terminal_honest s a.privWires f_a τ log_a.1 xs haSize
      (fun i hi => hwires i (haSize ▸ hi)) hxsLen
  have hlbZero : l.eval f_b = gf192Zero := by
    have h := hlEvalB; rw [hz, ho] at h; exact h
  have hsigEq : Scaled.Gruen.fastTotal l.terms f_mask' = sigma :=
    translateCompanionMask_fastTotal_eq l γ f_a f_b f_mask hlEvalA hlbZero
  have hcombEq : weighted [gf192One, γ] [f_b, f_mask'] = comb :=
    weighted_translateCompanionMask_tab γ (Scaled384.outside_ne_zero mSeed) f_a f_b f_mask
  let f_a0 := translateLowWitnessTable s b.privWires a.privWires init f_b
  have hback := translateLowWitnessTable_back_of_agree s a b ha hb init f_a f_b hwires
    (fun i hi => hfbLow i (Nat.lt_of_lt_of_le hi hlowCap))
  have hsameLow : ∀ i, f_a0 i = if i < 2^(s.depth - 1) then f_a i else f_b i := by
    intro i
    dsimp only [f_a0]
    rw [congrFun hback i]
    by_cases hbase : i < s.base + 7
    · rw [ite_eq_left hbase, ite_eq_left (Nat.lt_of_lt_of_le hbase hlowCap)]
    · rw [ite_eq_right hbase]
      by_cases hlt : i < 2^(s.depth - 1)
      · rw [ite_eq_left hlt, hfbLow i hlt]
        exact translateLowWitnessTable_high_eq s a.privWires b.privWires init f_a i (by omega)
      · rw [ite_eq_right hlt]
  have hδBack : (fun i => if i < 2^(s.depth - 1) then gf192AddExec (f_b i) (f_a0 i) else gf192Zero) = δ_lo := by
    funext i
    dsimp only [δ_lo]
    by_cases hlt : i < 2^(s.depth - 1)
    · rw [ite_eq_left hlt, ite_eq_left hlt, hsameLow i, ite_eq_left hlt, hfbLow i hlt]
      exact gf192_add_comm _ _
    · rw [ite_eq_right hlt, ite_eq_right hlt]
  have hfaBack : (fun i => gf192AddExec (f_a0 i) (Δ_hi i)) = f_a := by
    funext i
    rw [hsameLow i]
    by_cases hlt : i < 2^(s.depth - 1)
    · dsimp only [Δ_hi]
      rw [ite_eq_left hlt, CosetPad.highCosetDelta_low_zero s.depth qs₀ δ_lo i hlt,
        gf192_add_zero]
    · rw [ite_eq_right hlt]
      dsimp only [f_b, f_b0]
      rw [translateLowWitnessTable_high_eq s a.privWires b.privWires init f_a i (by omega),
        gf192_add_assoc, gf192_add_self, gf192_add_zero]
  have hstep1 : translateWholeView s b a init salts (f_b, f_mask') =
      wholeViewFinish s salts mSeed l.terms γ comb δ_lo f_b f_a0 f_mask' := by
    unfold translateWholeView
    dsimp only
    rw [hms, hz, ho, hsigEq, hcombEq,
      show translateLowWitnessTable s b.privWires a.privWires init f_b = f_a0 from rfl,
      hδBack]
  rw [hstep1]
  have hwvf := wholeViewFinish_eq s salts mSeed l.terms γ comb δ_lo f_b f_a0 f_mask'
  refine Prod.ext (hwvf.1.trans hfaBack) ?_
  rw [hwvf.2, hfaBack, translateCompanionMask_involutive_tab γ f_a f_b f_mask]

/-- **Whole-View Multi-Stage `[f_wit, f_mask]` Zero-Knowledge Bijection Theorem:**
For any two valid witnesses `a, b` of `s`, post-commitment coin seed `init`, salt
schedule `salts`, and Stage-0 table pair `(f_a, f_mask)` holding `a.privWires` on
`0 .. s.numWires - 1`:
- `translateWholeView` places `b.privWires` on `0 .. s.numWires - 1` and is an
  **exact involutive bijection** (`translateWholeView s b a init salts (f_b, f_mask') = (f_a, f_mask)`).
- The resulting multi-stage proof `p_b` agrees with `p_a` on:
  * all cubic zerocheck messages `messages`,
  * all three `SealC` terminal hats and correlated correction `opening`,
  * all four `SealC` product response words `response`,
  * the companion-mask linear evaluation `maskEval` (`sigma`) and squeezed `γ`,
  * every recursive WHIR stage from Stage 1 to the terminal stage (`p_b.stages.tail = p_a.stages.tail`),
  * Stage 0's sumcheck `messages`, Stage-1 commitment `root`, DEEP `ood` evaluation,
    sampled query indices, `[1, γ]` folded row answers `shifted`, **AND the raw
    opened 2-table Stage-0 coset rows, leaf salts, and leaf digests**. -/
theorem blinded_whole_circuit_view (s : CircuitDynamicStatement)
    (a b : CircuitDynamicWitness) (ha : ValidCircuitWitness s a = true)
    (hb : ValidCircuitWitness s b = true) (init : Digest384) (salts : SaltSource)
    (f_a f_mask : Tab)
    (hwires : ∀ i < s.numWires, f_a i = a.privWires[i]?.getD gf192Zero) :
    let outPair := translateWholeView s a b init salts (f_a, f_mask)
    let f_b := outPair.1
    let f_mask' := outPair.2
    let tree_a := commitSalted s.depth 2 (salts 0) [f_a, f_mask]
    let tree_b := commitSalted s.depth 2 (salts 0) [f_b, f_mask']
    let τ := separation s.circuit.depth init
    let ms_a := sendRounds (pads s.numWires s.circuit.depth f_a) s.circuit.depth
      (0, ⟨s.circuit.depth, columns gf192RingModel s.circuit s.pubInputs a.privWires τ⟩) init
    let ms_b := sendRounds (pads s.numWires s.circuit.depth f_b) s.circuit.depth
      (0, ⟨s.circuit.depth, columns gf192RingModel s.circuit s.pubInputs b.privWires τ⟩) init
    let log_a := replayRounds init ms_a
    let log_b := replayRounds init ms_b
    let p_a := finishProof s a.privWires f_a f_mask salts tree_a τ ms_a log_a.1 log_a.2
    let p_b := finishProof s b.privWires f_b f_mask' salts tree_b τ ms_b log_b.1 log_b.2
    let γ_a := maskGamma log_a.1 p_a.opening p_a.response p_a.maskEval
    let γ_b := maskGamma log_b.1 p_b.opening p_b.response p_b.maskEval
    (∀ i < s.numWires, f_b i = b.privWires[i]?.getD gf192Zero) ∧
    (∀ i, 2^s.depth ≤ i → f_b i = f_a i ∧ f_mask' i = f_mask i) ∧
    translateWholeView s b a init salts (f_b, f_mask') = (f_a, f_mask) ∧
    weighted [gf192One, γ_b] [f_b, f_mask'] = weighted [gf192One, γ_a] [f_a, f_mask] ∧
    p_b.messages = p_a.messages ∧
    p_b.opening = p_a.opening ∧
    p_b.response = p_a.response ∧
    p_b.maskEval = p_a.maskEval ∧
    γ_b = γ_a ∧
    p_b.stages.tail = p_a.stages.tail ∧
    ∃ st0_a st0_b,
      p_a.stages.head? = some st0_a ∧
      p_b.stages.head? = some st0_b ∧
      st0_b.messages = st0_a.messages ∧
      st0_b.root = st0_a.root ∧
      st0_b.ood = st0_a.ood ∧
      st0_b.opening.rows = st0_a.opening.rows ∧
      st0_b.opening.salts = st0_a.opening.salts ∧
      st0_b.opening.path.height = st0_a.opening.path.height ∧
      st0_b.opening.path.indices = st0_a.opening.path.indices ∧
      leafDigests st0_b.opening = leafDigests st0_a.opening := by
  intro outPair f_b_out f_mask_out tree_a tree_b τ_out ms_a_out ms_b_out
    log_a_out log_b_out p_a p_b γ_a γ_b
  have hadm : s.admitted = true :=
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ha).1).1
  have haSize : a.privWires.size = s.numWires :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ha).1).2
  obtain ⟨_, hdepthPos, hdepthHi⟩ := s.bounds hadm
  have hdepthLo : 8 ≤ s.depth := s.depth_ge_eight
  have hlowCap : s.base + 7 ≤ 2^(s.depth - 1) := s.low_half_capacity
  let f_b0 := translateLowWitnessTable s a.privWires b.privWires init f_a
  let τ := separation s.circuit.depth init
  let cols_a := columns gf192RingModel s.circuit s.pubInputs a.privWires τ
  let bank_a := pads s.numWires s.circuit.depth f_a
  let ms_a := sendRounds bank_a s.circuit.depth (0, ⟨s.circuit.depth, cols_a⟩) init
  let log_a := replayRounds init ms_a
  let xs := log_a.2.map Prod.snd
  let x := tauPoint gf192RingModel (m := s.circuit.depth) xs
  let o_a := oracleOpening gf192RingModel cols_a bank_a xs
  let z_a := answerSeal s.base f_a log_a.1 (atColumns gf192RingModel cols_a x)
    (eqAt gf192RingModel τ x) o_a
  let l := terminal s τ log_a.1 xs o_a z_a
  let sigma := Scaled.Gruen.fastTotal l.terms f_mask
  let mSeed := maskBatchSeed log_a.1 o_a z_a sigma
  let γ := Scaled384.outside mSeed
  let comb := weighted [gf192One, γ] [f_a, f_mask]
  let out := runSCFolded (width s.depth) s.depth mSeed l.terms comb
  let s₀ := out.1.foldl Scaled384.scNext mSeed
  let n := remain s.depth
  let count := stageCount n 2 s.queries
  let nextRoot := (childSalted n 2 (salts 1) out.2).tree.root
  let ood₀ := mle (deepPoint n (Scaled384.outside (Scaled384.draw s₀ nextRoot))) out.2
  let qs₀ := indices n 2 count s₀ nextRoot ood₀
  let δ_lo : Tab := fun i =>
    if i < 2^(s.depth - 1) then gf192AddExec (f_a i) (f_b0 i) else gf192Zero
  let Δ_hi := CosetPad.highCosetDelta s.depth qs₀ δ_lo
  have hwvf := wholeViewFinish_eq s salts mSeed l.terms γ comb δ_lo f_a f_b0 f_mask
  have hfbDef : f_b_out = fun i => gf192AddExec (f_b0 i) (Δ_hi i) := hwvf.1
  have hfmDef : f_mask_out = translateCompanionMask γ f_a f_b_out f_mask := by
    change (wholeViewFinish s salts mSeed l.terms γ comb δ_lo f_a f_b0 f_mask).2 =
      translateCompanionMask γ f_a f_b_out f_mask
    rw [hwvf.2, ← hfbDef]
  have hfbLow : ∀ i < 2^(s.depth - 1), f_b_out i = f_b0 i := by
    intro i hi
    rw [congrFun hfbDef i]
    dsimp only [Δ_hi]
    rw [CosetPad.highCosetDelta_low_zero s.depth qs₀ δ_lo i hi, gf192_add_zero]
  have hfbWires : ∀ i < s.numWires, f_b_out i = b.privWires[i]?.getD gf192Zero := by
    intro i hi
    have hlt : i < 2^(s.depth - 1) := by
      have : s.numWires ≤ s.base := Nat.le_add_right _ _
      omega
    rw [hfbLow i hlt]
    exact translateLowWitnessTable_wires s a.privWires b.privWires init f_a i hi
  have hfbOut : ∀ i, 2^s.depth ≤ i → f_b_out i = f_a i ∧ f_mask_out i = f_mask i := by
    intro i hi
    have h1 : f_b_out i = f_a i := by
      rw [congrFun hfbDef i]
      dsimp only [Δ_hi]
      rw [CosetPad.highCosetDelta_out_zero s.depth qs₀ δ_lo i hi, gf192_add_zero]
      have : s.base + 7 ≤ 2^s.depth := s.capacity
      exact translateLowWitnessTable_high_eq s a.privWires b.privWires init f_a i (by omega)
    refine ⟨h1, ?_⟩
    rw [congrFun hfmDef i]
    dsimp only [translateCompanionMask]
    rw [h1, gf192_add_self, gf192_mul_zero, gf192_add_zero]
  obtain ⟨hms, ho, hz, hlEvalB⟩ := translateLowWitnessTable_view s a b ha hb init f_a f_b_out
    (fun i hi => hfbLow i (Nat.lt_of_lt_of_le hi hlowCap))
  have hxsLen : xs.length = s.circuit.depth := by
    dsimp only [xs, log_a]
    rw [List.length_map, ← List.length_map (f := Prod.fst)]
    exact (congrArg List.length (replay_messages init ms_a)).trans (send_length _ _ _ _)
  have hlEvalA : l.eval f_a = gf192Zero :=
    terminal_honest s a.privWires f_a τ log_a.1 xs haSize
      (fun i hi => hwires i (haSize ▸ hi)) hxsLen
  have hlbZero : l.eval f_b_out = gf192Zero := by
    have h := hlEvalB; rw [hz, ho] at h; exact h
  have hsigEq : Scaled.Gruen.fastTotal l.terms f_mask_out = sigma := by
    rw [hfmDef]
    exact translateCompanionMask_fastTotal_eq l γ f_a f_b_out f_mask hlEvalA hlbZero
  have hcombEq : weighted [gf192One, γ] [f_b_out, f_mask_out] = comb := by
    rw [hfmDef]
    exact weighted_translateCompanionMask_tab γ (Scaled384.outside_ne_zero mSeed) f_a f_b_out f_mask
  obtain ⟨hqPos, hqBound⟩ := Scaled384.stageCount_fit s.queries_pos n 2
  have hqOrd : Steiner384.ordered (2^(n + 2)) 0 qs₀ = true :=
    Scaled384.indices_ordered_le hqPos hqBound s₀ nextRoot ood₀
  have hqLen : qs₀.length ≤ 2^((s.depth - 4) - 1) := by
    rw [Scaled384.indices_length]
    exact Nat.le_trans (Scaled384.stageCount_le n 2 s.queries) s.stage0_pad_floor
  have hdeltaSplit : ∀ idx < 2^s.depth,
      gf192AddExec (f_a idx) (f_b_out idx) = gf192AddExec (δ_lo idx) (Δ_hi idx) := by
    intro idx _
    rw [congrFun hfbDef idx]
    dsimp only [δ_lo, Δ_hi]
    by_cases hlo : idx < 2^(s.depth - 1)
    · rw [ite_eq_left hlo, CosetPad.highCosetDelta_low_zero s.depth qs₀ _ idx hlo,
        gf192_add_zero, gf192_add_zero]
    · rw [ite_eq_right hlo, gf192_zero_add]
      have hhiEq : f_b0 idx = f_a idx :=
        translateLowWitnessTable_high_eq s a.privWires b.privWires init f_a idx (by omega)
      rw [hhiEq, ← gf192_add_assoc, gf192_add_self, gf192_zero_add]
  have hrowsMatch : ∀ qIdx ∈ qs₀,
      (commitSalted s.depth 2 (salts 0) [f_b_out, f_mask_out]).row qIdx =
        (commitSalted s.depth 2 (salts 0) [f_a, f_mask]).row qIdx := by
    intro qIdx hqMem
    have hqLt : qIdx < 2^(n + 2) := ordered_lt_local hqOrd qIdx hqMem
    have hcosLt := (Scaled384.coset_index n 2 qIdx hqLt).2
    have hptLen : (cosetPoint n 2 qIdx).length = n := Scaled384.cosetPoint_length n 2 qIdx
    have hwitCol : ∀ j < 2^width s.depth,
        mle (cosetPoint n 2 qIdx) (fun u => f_b_out (2^width s.depth * u + j)) =
          mle (cosetPoint n 2 qIdx) (fun u => f_a (2^width s.depth * u + j)) := by
      intro j hj
      have hdiffZero : mle (cosetPoint n 2 qIdx)
          (fun u => gf192AddExec (f_a (2^width s.depth * u + j))
                                 (f_b_out (2^width s.depth * u + j))) = gf192Zero := by
        have hcongr : mle (cosetPoint n 2 qIdx)
            (fun u => gf192AddExec (f_a (2^width s.depth * u + j))
                                   (f_b_out (2^width s.depth * u + j))) =
            mle (cosetPoint n 2 qIdx)
            (fun u => gf192AddExec (δ_lo (2^width s.depth * u + j))
                                   (Δ_hi (2^width s.depth * u + j))) := by
          apply Scaled.mle_congr
          intro u hu
          rw [hptLen] at hu
          have hbound : 2^width s.depth * u + j < 2^s.depth := by
            have hstep : 2^width s.depth * u + j < 2^width s.depth * (u + 1) := by
              rw [Nat.mul_succ]; exact Nat.add_lt_add_left hj _
            have hcap := Nat.mul_le_mul_left (2^width s.depth) hu
            dsimp only [n] at hcap
            rw [Nat.mul_comm _ (2^remain s.depth), remain,
              Nat.pow_sub_mul_pow 2 (show width s.depth ≤ s.depth from Nat.min_le_right _ _)] at hcap
            exact Nat.lt_of_lt_of_le hstep hcap
          exact hdeltaSplit _ hbound
        rw [hcongr, Scaled.mle_add,
          CosetPad.highCosetDelta_matches_coset s.depth qs₀ δ_lo hdepthLo hdepthHi hqLen hqOrd
            j hj qIdx hqMem, gf192_add_self]
      rw [Scaled.mle_add] at hdiffZero
      exact (gf192RingModel.neg_unique hdiffZero).symm
    have hmaskCol : ∀ j < 2^width s.depth,
        mle (cosetPoint n 2 qIdx) (fun u => f_mask_out (2^width s.depth * u + j)) =
          mle (cosetPoint n 2 qIdx) (fun u => f_mask (2^width s.depth * u + j)) := by
      intro j hj
      rw [hfmDef]
      dsimp only [translateCompanionMask]
      rw [Scaled.mle_add, Scaled.mle_scale, Scaled.mle_add, hwitCol j hj,
        gf192_add_self, gf192_mul_zero, gf192_add_zero]
    simp only [commitSalted, oracleSalted, List.map_cons, List.map_nil, Scaled.slices,
      List.map_map, List.cons.injEq, and_true]
    constructor
    · apply List.map_congr_left
      intro j hj
      change Scaled.encode n 3 (fun u => f_b_out (2^width s.depth * u + j)) (cosetIndex n 2 qIdx) =
        Scaled.encode n 3 (fun u => f_a (2^width s.depth * u + j)) (cosetIndex n 2 qIdx)
      rw [Scaled.encode_eq _ _ _ _ hcosLt, Scaled.encode_eq _ _ _ _ hcosLt]
      exact hwitCol j (List.mem_range.mp hj)
    · apply List.map_congr_left
      intro j hj
      change Scaled.encode n 3 (fun u => f_mask_out (2^width s.depth * u + j)) (cosetIndex n 2 qIdx) =
        Scaled.encode n 3 (fun u => f_mask (2^width s.depth * u + j)) (cosetIndex n 2 qIdx)
      rw [Scaled.encode_eq _ _ _ _ hcosLt, Scaled.encode_eq _ _ _ _ hcosLt]
      exact hmaskCol j (List.mem_range.mp hj)
  have hInv : translateWholeView s b a init salts (f_b_out, f_mask_out) = (f_a, f_mask) :=
    translateWholeView_involutive s a b ha hb init salts f_a f_mask hwires
  have hfin := finishProof_eq_of_same_view s a.privWires b.privWires init salts
    f_a f_mask f_b_out f_mask_out hdepthPos hms ho hz hlEvalA hsigEq hcombEq hrowsMatch
  exact ⟨hfbWires, hfbOut, hInv, hfin⟩

/-! ## 5. Why the Stage-0 table needs pads -/

/-- Opening `2^(remain m)` distinct Stage-0 positions determines column `0` of the
witness table: its code has dimension `2^(remain m)`, so two tables whose committed rows
agree at those positions interpolate to the same column polynomial and agree at wire `0`.
Hence two tables that differ at wire `0` differ on some opened row, whatever their masks.
Hiding therefore needs fewer openings than that dimension, and enough random pad entries
in the table to make the opened rows uniform. -/
theorem openings_at_code_dimension_reveal_wire_zero (m : Nat) (salt : Nat → Digest384)
    (f_a f_b f_mask f_mask' : Tab) (qs : List Nat)
    (hmHi : m ≤ 22)
    (hDiff0 : f_a 0 ≠ f_b 0)
    (hOrd : Steiner384.ordered (2^(remain m + 2)) 0 qs = true)
    (hLen : qs.length = 2^(remain m)) :
    ∃ qIdx ∈ qs,
      (commitSalted m 2 salt [f_a, f_mask]).row qIdx ≠
        (commitSalted m 2 salt [f_b, f_mask']).row qIdx := by
  let n := remain m
  let k := width m
  let col_a : Tab := fun u => f_a (2^k * u)
  let col_b : Tab := fun u => f_b (2^k * u)
  obtain ⟨hBounds, hNd⟩ := CosetPad.ordered_nodup hOrd
  apply Decidable.byContradiction
  intro hNone
  have hAllEq : ∀ qIdx ∈ qs,
      (commitSalted m 2 salt [f_a, f_mask]).row qIdx =
        (commitSalted m 2 salt [f_b, f_mask']).row qIdx := by
    intro qIdx hq
    apply Decidable.byContradiction
    intro hNe
    exact hNone ⟨qIdx, hq, hNe⟩
  let pts := qs.map (fun q => rsPoint (q + 2^(n + 2)))
  have hCap : n + 3 ≤ 64 := by unfold n remain width; omega
  have hPtsNd : pts.Nodup := by
    refine CosetPad.nodup_map_of_injOn _ _ hNd ?_
    intro q1 h1 q2 h2 heq
    have b1 : q1 + 2^(n + 2) < 2^64 := by
      have hq1 : q1 < 2^(n + 2) := (hBounds q1 h1).2
      have hc : 2^(n + 3) ≤ 2^64 := Nat.pow_le_pow_right (by decide) hCap
      rw [Nat.pow_succ] at hc; omega
    have b2 : q2 + 2^(n + 2) < 2^64 := by
      have hq2 : q2 < 2^(n + 2) := (hBounds q2 h2).2
      have hc : 2^(n + 3) ≤ 2^64 := Nat.pow_le_pow_right (by decide) hCap
      rw [Nat.pow_succ] at hc; omega
    have eq := rsPoint_injective _ _ b1 b2 heq
    omega
  have hPolyEq : CosetPad.codeCoeffs n col_a = CosetPad.codeCoeffs n col_b := by
    apply CosetPad.evalPoly_unique_of_nodup pts _ _
      ((CosetPad.codeCoeffs_length n col_a).trans (by simp only [pts, List.length_map, hLen] <;> rfl))
      ((CosetPad.codeCoeffs_length n col_b).trans (by simp only [pts, List.length_map, hLen] <;> rfl))
      hPtsNd
    intro z hz
    obtain ⟨qIdx, hqMem, rfl⟩ := List.mem_map.mp hz
    have hqLt : qIdx < 2^(n + 2) := (hBounds qIdx hqMem).2
    have hCosLt := (Scaled384.coset_index n 2 qIdx hqLt).2
    have hRow := hAllEq qIdx hqMem
    have hCol0 : ((commitSalted m 2 salt [f_a, f_mask]).row qIdx).headD [] =
        ((commitSalted m 2 salt [f_b, f_mask']).row qIdx).headD [] :=
      congrArg (fun r => r.headD []) hRow
    have hCell0 := congrArg (fun l : List W => l.headD gf192Zero) hCol0
    have hPosW : 0 < 2^width m := Nat.pow_pos (by decide)
    have hRangeCons : List.range (2^width m) = 0 :: (List.range' 1 (2^width m - 1)) := by
      obtain ⟨j, hj⟩ : ∃ j, 2^width m = j + 1 := ⟨2^width m - 1, by omega⟩
      rw [hj, List.range_eq_range', List.range'_succ, Nat.add_sub_cancel]
    simp only [commitSalted, oracleSalted, List.map_cons, List.headD_cons, Scaled.slices,
      hRangeCons, Nat.add_zero] at hCell0
    change Scaled.encode n 3 col_a (cosetIndex n 2 qIdx) =
      Scaled.encode n 3 col_b (cosetIndex n 2 qIdx) at hCell0
    rw [Scaled.encode_eq _ _ _ _ hCosLt, Scaled.encode_eq _ _ _ _ hCosLt] at hCell0
    change mle (cosetPoint n 2 qIdx) col_a = mle (cosetPoint n 2 qIdx) col_b at hCell0
    rw [CosetPad.cosetPoint_eq_deepPoint_exec n 2 qIdx hCap hqLt] at hCell0
    rw [CosetPad.evalPoly_codeCoeffs, CosetPad.evalPoly_codeCoeffs]
    exact hCell0
  have hAtZero : CosetPad.evalPoly gf192Zero (CosetPad.codeCoeffs n col_a) =
      CosetPad.evalPoly gf192Zero (CosetPad.codeCoeffs n col_b) := by
    rw [hPolyEq]
  have hDeepZero : ∀ r, deepPoint r gf192Zero = List.replicate r gf192Zero := by
    intro r
    have hd := CosetPad.deepFrom_eq_GPoly gf192Zero r 0
    rw [CosetPad.evalPoly_GPoly_zero_layer] at hd
    rw [deepPoint, hd]
    simp only [CosetPad.evalPoly_GPoly_zero, List.map_const', List.length_range']
  have hMleZero : ∀ (r : Nat) (g : Tab), mle (List.replicate r gf192Zero) g = g 0 := by
    intro r
    induction r with
    | zero => intro g; rfl
    | succ r ih =>
      intro g
      rw [List.replicate_succ, mle]
      dsimp only [mix]
      rw [gf192_zero_mul, gf192_add_zero, ih (fun i => g (2 * i)), Nat.mul_zero]
  rw [CosetPad.evalPoly_codeCoeffs, CosetPad.evalPoly_codeCoeffs,
      hDeepZero n, hMleZero n col_a, hMleZero n col_b] at hAtZero
  dsimp only [col_a, col_b] at hAtZero
  rw [Nat.mul_zero] at hAtZero
  exact hDiff0 hAtZero

end Aurora.Exec.Circuit384

end