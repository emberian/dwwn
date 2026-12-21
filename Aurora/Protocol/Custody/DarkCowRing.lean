module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Protocol.Custody.KeygateAndPtlc

public section
namespace Aurora.Protocol.CustodyAndSettlement

open Aurora.Core
open Aurora.Proof.MBP

/-- `GR(2^128, 5)` Dark CoW FBA lattice parameters enforcing module rank `κ ≥ 2`
(blocking rank-1 smooth-conductor Ring-SIS weakness). -/
structure DarkCowParams where
  ringLogMod : Nat
  galoisDeg  : Nat
  moduleRank : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Parameter validation gate for `GR(2^128, 5)` Dark CoW (`moduleRank ≥ 2`). -/
@[expose] def DarkCowParams.valid (p : DarkCowParams) : Bool :=
  decide (p.ringLogMod = 128 ∧ p.galoisDeg = 5 ∧ 2 ≤ p.moduleRank) &&
  CryptoAssumptionTag.isFirstClassValid (.moduleSisRankGe2 p.moduleRank)

/-- Rank-1 Ring-SIS is strictly rejected by `DarkCowParams.valid`. -/
theorem darkCowParams_blocks_rank1 (p : DarkCowParams) (hLt : p.moduleRank < 2) :
    p.valid = false := by
  unfold DarkCowParams.valid
  rw [CryptoAssumptionTag.isFirstClassValid_blocks_rank_lt_2 p.moduleRank hLt, Bool.and_false]

/-! ## Degree-five extension ring and evaluation points -/

/-- Coefficients in increasing powers of X. -/
abbrev GR2_k_5 (k : Nat) := Fin 5 → Fin (2^k)

@[expose] def grVec {k : Nat} (a b c d e : Fin (2^k)) : GR2_k_5 k :=
  fun i => match i.val with
    | 0 => a
    | 1 => b
    | 2 => c
    | 3 => d
    | _ => e

private theorem grVec0 {k : Nat} (a b c d e : Fin (2^k)) :
    grVec a b c d e 0 = a := rfl

private theorem grVec1 {k : Nat} (a b c d e : Fin (2^k)) :
    grVec a b c d e 1 = b := rfl

private theorem grVec2 {k : Nat} (a b c d e : Fin (2^k)) :
    grVec a b c d e 2 = c := rfl

private theorem grVec3 {k : Nat} (a b c d e : Fin (2^k)) :
    grVec a b c d e 3 = d := rfl

private theorem grVec4 {k : Nat} (a b c d e : Fin (2^k)) :
    grVec a b c d e 4 = e := rfl

/-- Schoolbook convolution reduced by X⁵ = -X² - 1.
In particular X⁸ reduces twice, to 1 + X² - X³. -/
@[expose] def grMul {k : Nat} (a b : GR2_k_5 k) : GR2_k_5 k :=
  let c0 := a 0 * b 0
  let c1 := a 0 * b 1 + a 1 * b 0
  let c2 := a 0 * b 2 + a 1 * b 1 + a 2 * b 0
  let c3 := a 0 * b 3 + a 1 * b 2 + a 2 * b 1 + a 3 * b 0
  let c4 := a 0 * b 4 + a 1 * b 3 + a 2 * b 2 + a 3 * b 1 + a 4 * b 0
  let c5 := a 1 * b 4 + a 2 * b 3 + a 3 * b 2 + a 4 * b 1
  let c6 := a 2 * b 4 + a 3 * b 3 + a 4 * b 2
  let c7 := a 3 * b 4 + a 4 * b 3
  let c8 := a 4 * b 4
  grVec (c0 - c5 + c8) (c1 - c6) (c2 - c5 - c7 + c8) (c3 - c6 - c8) (c4 - c7)

private theorem grExt {k : Nat} {a b : GR2_k_5 k} (h0 : a 0 = b 0) (h1 : a 1 = b 1)
    (h2 : a 2 = b 2) (h3 : a 3 = b 3) (h4 : a 4 = b 4) : a = b := by
  funext i
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl <;> assumption

private def grShift {k : Nat} (a : GR2_k_5 k) : GR2_k_5 k :=
  grVec (-a 4) (a 0) (a 1 - a 4) (a 2) (a 3)

private def grScale {k : Nat} (x : Fin (2 ^ k)) (a : GR2_k_5 k) : GR2_k_5 k :=
  fun i => x * a i

@[expose] def grAdd {k : Nat} (a b : GR2_k_5 k) : GR2_k_5 k :=
  fun i => a i + b i

private theorem grMul_shift {k : Nat} (a b : GR2_k_5 k) :
    grMul (grShift a) b = grShift (grMul a b) := by
  apply grExt <;> simp only [grShift, grMul, grVec0, grVec1, grVec2, grVec3, grVec4] <;> grind

private theorem grMul_scale {k : Nat} (x : Fin (2^k)) (a b : GR2_k_5 k) :
    grMul (grScale x a) b = grScale x (grMul a b) := by
  apply grExt <;> simp only [grScale, grMul, grVec0, grVec1, grVec2, grVec3, grVec4] <;> grind

theorem grMul_add {k : Nat} (a b c : GR2_k_5 k) :
    grMul (grAdd a b) c = grAdd (grMul a c) (grMul b c) := by
  apply grExt <;> simp only [grAdd, grMul, grVec0, grVec1, grVec2, grVec3, grVec4] <;> grind

/-- Horner characterization using the companion matrix of X⁵ + X² + 1. -/
private theorem grMul_horner {k : Nat} (a b : GR2_k_5 k) :
    grMul a b = grAdd (grScale (a 0) b) (grShift (grAdd (grScale (a 1) b)
      (grShift (grAdd (grScale (a 2) b) (grShift (grAdd (grScale (a 3) b)
        (grShift (grScale (a 4) b)))))))) := by
  apply grExt <;> simp only [grShift, grScale, grAdd, grMul, grVec0, grVec1, grVec2, grVec3, grVec4] <;>
    grind

theorem grMul_assoc {k : Nat} (a b c : GR2_k_5 k) :
    grMul (grMul a b) c = grMul a (grMul b c) := by
  rw [grMul_horner a b, grMul_horner a (grMul b c)]
  simp only [grMul_add, grMul_scale, grMul_shift]

set_option maxHeartbeats 2000000 in
@[expose] def gr5RingModel (k : Nat) : CommRingModel (GR2_k_5 k) where
  zero := fun _ => 0
  one := grVec 1 0 0 0 0
  add := grAdd
  neg a i := -a i
  mul := grMul
  add_assoc a b c := by funext i; dsimp [grAdd]; grind
  add_comm a b := by funext i; dsimp [grAdd]; grind
  zero_add a := by funext i; dsimp [grAdd]; grind
  add_zero a := by funext i; dsimp [grAdd]; grind
  add_left_neg a := by funext i; dsimp [grAdd]; grind
  mul_assoc := grMul_assoc
  mul_comm a b := by apply grExt <;> simp only [grMul, grVec0, grVec1, grVec2, grVec3, grVec4] <;> grind
  one_mul a := by apply grExt <;> simp only [grMul, grVec0, grVec1, grVec2, grVec3, grVec4] <;> grind
  mul_one a := by apply grExt <;> simp only [grMul, grVec0, grVec1, grVec2, grVec3, grVec4] <;> grind
  zero_mul a := by apply grExt <;> simp only [grMul, grVec0, grVec1, grVec2, grVec3, grVec4] <;> grind
  mul_zero a := by apply grExt <;> simp only [grMul, grVec0, grVec1, grVec2, grVec3, grVec4] <;> grind
  left_distrib a b c := by apply grExt <;> simp only [grMul, grVec0, grVec1, grVec2, grVec3, grVec4, grAdd] <;> grind
  right_distrib := grMul_add

theorem gr5_zero_divisors :
    let C := gr5RingModel 128
    let a : GR2_k_5 128 := grVec 2 0 0 0 0
    let b : GR2_k_5 128 := grVec (Fin.ofNat _ (2^127)) 0 0 0 0
    a ≠ C.zero ∧ b ≠ C.zero ∧ C.mul a b = C.zero := by
  intro C a b
  exact ⟨fun h => absurd (congrFun h 0) (by decide),
    fun h => absurd (congrFun h 0) (by decide), grExt rfl rfl rfl rfl rfl⟩

@[expose] def grPower {R : Type} (C : CommRingModel R) (x : R) : Nat → R
  | 0 => C.one
  | n+1 => C.mul (grPower C x n) x

private theorem grPower_add {R : Type} (C : CommRingModel R) (x : R) (m n : Nat) :
    grPower C x (m+n) = C.mul (grPower C x m) (grPower C x n) := by
  induction n with
  | zero => exact (C.mul_one _).symm
  | succ n ih =>
    rw [Nat.add_succ]
    change C.mul (grPower C x (m+n)) x = C.mul _ (C.mul (grPower C x n) x)
    rw [ih, C.mul_assoc]

private theorem grPower_mul {R : Type} (C : CommRingModel R) (x : R) (m n : Nat) :
    grPower C x (m*n) = grPower C (grPower C x m) n := by
  induction n with
  | zero => rw [Nat.mul_zero]; rfl
  | succ n ih => rw [Nat.mul_succ, grPower_add, ih]; rfl

private theorem grPower_multiple {R : Type} (C : CommRingModel R) (x : R)
    (h : grPower C x 31 = C.one) (n : Nat) : grPower C x (31*n) = C.one := by
  induction n with
  | zero => rw [Nat.mul_zero]; rfl
  | succ n ih => rw [Nat.mul_succ, grPower_add, ih, h, C.one_mul]

private theorem gr_geometric {R : Type} (C : CommRingModel R) (x : R) (n : Nat) :
    ∃ u, C.mul u (ringSub C x C.one) = ringSub C (grPower C x n) C.one := by
  induction n with
  | zero => exact ⟨C.zero, (C.zero_mul _).trans (ringSub_self C C.one).symm⟩
  | succ n ih =>
    obtain ⟨u, hu⟩ := ih
    refine ⟨C.add (C.mul x u) C.one, ?_⟩
    rw [C.right_distrib, C.mul_assoc, hu, C.one_mul]
    dsimp only [Aurora.Prelude.ringSub, Aurora.Prelude.CommRingModel.ringSub, grPower]
    rw [C.left_distrib, C.ringMul_neg_right, C.mul_one, C.mul_comm x (grPower C x n),
      C.add_assoc, ← C.add_assoc (C.neg x), C.add_left_neg, C.zero_add]

private theorem inverse_mod31 (d : Nat) (hd : 0 < d) (hlt : d < 31) :
    ∃ n, (d*n) % 31 = 1 := by
  have table : ∀ i : Fin 31, i.val ≠ 0 → ∃ n : Fin 31, (i.val*n.val) % 31 = 1 := by decide
  obtain ⟨n, hn⟩ := table ⟨d,hlt⟩ (Nat.ne_of_gt hd)
  exact ⟨n.val, hn⟩

/-- For 0 < d < 31 a power of ζᵈ equals ζ. Thus ζᵈ - 1 divides the
known unit ζ - 1, avoiding a quadratic table of inverse witnesses. -/
private theorem grPower_unit_diff {R : Type} (C : CommRingModel R) (z : R)
    (hz : grPower C z 31 = C.one) (hu : ∃ u, C.mul u (ringSub C z C.one) = C.one)
    (d : Nat) (hd : 0 < d) (hlt : d < 31) :
    ∃ u, C.mul u (ringSub C (grPower C z d) C.one) = C.one := by
  obtain ⟨n, hn⟩ := inverse_mod31 d hd hlt
  obtain ⟨a, ha⟩ := gr_geometric C (grPower C z d) n
  have he : grPower C (grPower C z d) n = z := by
    rw [← grPower_mul, ← Nat.div_add_mod (d*n) 31, hn, grPower_add, grPower_multiple C z hz,
      C.one_mul]
    exact C.one_mul _
  rw [he] at ha
  obtain ⟨b, hb⟩ := hu
  exact ⟨C.mul b a, by rw [C.mul_assoc, ha, hb]⟩

private theorem grPower_unit {R : Type} (C : CommRingModel R) (z : R)
    (hz : grPower C z 31 = C.one) (i : Nat) (hi : i < 31) :
    ∃ u, C.mul u (grPower C z i) = C.one := by
  exact ⟨grPower C z (31-i), by rw [← grPower_add, Nat.sub_add_cancel (by omega), hz]⟩

private theorem gr_reverse_unit {R : Type} (C : CommRingModel R) (x y : R)
    (h : ∃ u, C.mul u (ringSub C x y) = C.one) :
    ∃ u, C.mul u (ringSub C y x) = C.one := by
  obtain ⟨u, hu⟩ := h
  have he : ringSub C y x = C.neg (ringSub C x y) := by
    dsimp only [Aurora.Prelude.ringSub, Aurora.Prelude.CommRingModel.ringSub]
    rw [C.ringNeg_add_distrib, C.neg_neg, C.add_comm]
  exact ⟨C.neg u, by rw [he, C.ringMul_neg_left, C.ringMul_neg_right, C.neg_neg, hu]⟩

private theorem gr_point_set {R : Type} (C : CommRingModel R) (z : R)
    (hz : grPower C z 31 = C.one) (hu : ∃ u, C.mul u (ringSub C z C.one) = C.one)
    (hne : C.one ≠ C.zero) :
    let T := C.zero :: (List.range 31).map (grPower C z)
    T.Nodup ∧ IsTeichmullerUnitSet C T ∧ ∀ x ∈ T, grPower C x 32 = x := by
  intro T
  let p := grPower C z
  have pair (i j : Nat) (hi : i < 31) (hj : j < 31) (ij : i ≠ j) :
      ∃ u, C.mul u (ringSub C (p i) (p j)) = C.one := by
    have gt (m n : Nat) (hm : m < 31) (hnm : n < m) :
        ∃ u, C.mul u (ringSub C (p m) (p n)) = C.one := by
      obtain ⟨a, ha⟩ := grPower_unit C z hz n (by omega)
      obtain ⟨b, hb⟩ := grPower_unit_diff C z hz hu (m-n) (by omega) (by omega)
      have hf : ringSub C (p m) (p n) = C.mul (p n) (ringSub C (p (m-n)) C.one) := by
        dsimp only [p, Aurora.Prelude.ringSub, Aurora.Prelude.CommRingModel.ringSub]
        rw [C.left_distrib, C.ringMul_neg_right, C.mul_one, ← grPower_add,
          Nat.add_sub_of_le (by omega)]
      refine ⟨C.mul b a, ?_⟩
      rw [hf, C.mul_assoc, ← C.mul_assoc a]
      change C.mul b (C.mul (C.mul a (grPower C z n)) _) = _
      rw [ha, C.one_mul]
      exact hb
    by_cases h : j < i
    · exact gt i j hi h
    · exact gr_reverse_unit C _ _ (gt j i hj (by omega))
  have nonzero (i : Nat) (hi : i < 31) : p i ≠ C.zero := by
    obtain ⟨a, ha⟩ := grPower_unit C z hz i hi
    intro he
    change C.mul a (p i) = _ at ha
    rw [he, C.mul_zero] at ha
    exact hne ha.symm
  have diff0 (x : R) (hx : x ∈ (List.range 31).map p) :
      ∃ u, C.mul u (ringSub C x C.zero) = C.one := by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    dsimp only [Aurora.Prelude.ringSub, Aurora.Prelude.CommRingModel.ringSub]
    rw [C.neg_zero, C.add_zero]
    exact grPower_unit C z hz i (List.mem_range.mp hi)
  refine ⟨List.nodup_cons.mpr ⟨?_, ?_⟩, ?_, ?_⟩
  · intro h
    obtain ⟨i, hi, he⟩ := List.mem_map.mp h
    exact nonzero i (List.mem_range.mp hi) he
  · apply List.pairwise_map.mpr
    refine List.Pairwise.imp_of_mem ?_ List.nodup_range
    intro i j hi hj ij he
    obtain ⟨u, hu'⟩ := pair i j (List.mem_range.mp hi) (List.mem_range.mp hj) ij
    change p i = p j at he
    rw [he, ringSub_self, C.mul_zero] at hu'
    exact hne hu'.symm
  · intro x hx y hy ne
    rcases List.mem_cons.mp hx with rfl | hx <;> rcases List.mem_cons.mp hy with rfl | hy
    · exact absurd rfl ne
    · exact gr_reverse_unit C _ _ (diff0 y hy)
    · exact diff0 x hx
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hy
      exact pair i j (List.mem_range.mp hi) (List.mem_range.mp hj) (fun e => ne (congrArg p e))
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact C.mul_zero _
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
      change C.mul (grPower C (grPower C z i) 31) (grPower C z i) = _
      rw [← grPower_mul, Nat.mul_comm i,
        grPower_multiple C z hz, C.one_mul]

/-- The lift of X obtained by 130 squarings. The certificates below
check its order and the inverse of its difference from 1 in the quotient. -/
@[expose] def gr5Zeta : GR2_k_5 128 :=
  grVec
    53709236611779218615585234413272859300
    309439277638765752776566991880643858281
    207239188573825813063325296753879972410
    248956415576302920070564450191928613396
    208826270129054210842023936632024188322

@[expose] def gr5Points : List (GR2_k_5 128) :=
  (gr5RingModel 128).zero :: (List.range 31).map (grPower (gr5RingModel 128) gr5Zeta)

set_option maxHeartbeats 1500000 in
private theorem gr5_order31 :
    grPower (gr5RingModel 128) gr5Zeta 31 = (gr5RingModel 128).one := by
  let C := gr5RingModel 128
  have h1 : grPower C gr5Zeta 1 = gr5Zeta := C.one_mul gr5Zeta
  let p2 : GR2_k_5 128 := grVec
    101735304500293211107583271172623677344
    90453985658724325469557332697463282576
    192763268270879810038591085903964303521
    328999862057159574223894511457513310136
    10543630681566334429767750172724856780
  have h2 : grPower C gr5Zeta 2 = p2 := by
    rw [show 2 = 1 + 1 by decide, grPower_add, h1]
    apply grExt <;> rfl
  let p4 : GR2_k_5 128 := grVec
    116323623643797466148211684337061882784
    328334605484420247382589431821172568360
    164762748765030869891707671875443004064
    239886271656020511470483664254320915384
    259798837086033708174801859940191424001
  have h4 : grPower C gr5Zeta 4 = p4 := by
    rw [show 4 = 2 + 2 by decide, grPower_add, h2]
    apply grExt <;> rfl
  let p8 : GR2_k_5 128 := grVec
    275358181084205663133883270729751918513
    256416139159437486025135044656126453888
    52027726718725999934815310738498693761
    51234044828782888495436831666446692991
    158746849520741178957505648454016519504
  have h8 : grPower C gr5Zeta 8 = p8 := by
    rw [show 8 = 4 + 4 by decide, grPower_add, h4]
    apply grExt <;> rfl
  let p16 : GR2_k_5 128 := grVec
    335680058173665627714467790564940964195
    36203092821467578736275021239898471263
    63771801513414433998309849591750449156
    151770506644549496129744364725095102461
    42649146424481494522650019664579434305
  have h16 : grPower C gr5Zeta 16 = p16 := by
    rw [show 16 = 8 + 8 by decide, grPower_add, h8]
    apply grExt <;> rfl
  let p24 : GR2_k_5 128 := grVec
    32070600191108670658796999945370212378
    148725446748961246987205223650030688171
    281394079839101338542756075616131938687
    78142622738835040052028486625363312917
    85216785552359186953261908682862966839
  have h24 : grPower C gr5Zeta 24 = p24 := by
    rw [show 24 = 16 + 8 by decide, grPower_add, h16, h8]
    apply grExt <;> rfl
  let p28 : GR2_k_5 128 := grVec
    247024503518870072403440865571664748492
    173554716943447532791927003283753000953
    9666184938366128104556033997192528967
    169569918048244956763535373960751166554
    187411981951001538576858954452894384493
  have h28 : grPower C gr5Zeta 28 = p28 := by
    rw [show 28 = 24 + 4 by decide, grPower_add, h24, h4]
    apply grExt <;> rfl
  let p30 : GR2_k_5 128 := grVec
    314231967563233517614514902852518914814
    324863183420377488588493372170812611471
    121921629681773196020173869646515778602
    101685823898351368628989289189290887612
    81000086846232525161838836018805278175
  have h30 : grPower C gr5Zeta 30 = p30 := by
    rw [show 30 = 28 + 2 by decide, grPower_add, h28, h2]
    apply grExt <;> rfl
  rw [show 31 = 30 + 1 by decide, grPower_add, h30, h1]
  apply grExt <;> rfl

set_option maxRecDepth 4096 in
private theorem gr5_zeta_unit_diff :
    let C := gr5RingModel 128
    ∃ u, C.mul u (ringSub C gr5Zeta C.one) = C.one := by
  intro C
  let inv : GR2_k_5 128 := grVec
    32464233449076278099077706764607409378
    37135602640660363127720471665389916702
    71783042872575339063130221555195785563
    171287070212093899753221372499623046933
    190864061783877472923782268254563248797
  have h : C.mul inv gr5Zeta = C.add C.one inv := by
    apply grExt <;> decide +kernel
  refine ⟨inv, ?_⟩
  dsimp only [Aurora.Prelude.ringSub, Aurora.Prelude.CommRingModel.ringSub]
  rw [C.left_distrib, h, C.ringMul_neg_right, C.mul_one, C.add_assoc, C.add_right_neg, C.add_zero]

theorem gr5_teichmuller_witness :
    gr5Points.length = 32 ∧ gr5Points.Nodup ∧
    IsTeichmullerUnitSet (gr5RingModel 128) gr5Points ∧
    ∀ x ∈ gr5Points, grPower (gr5RingModel 128) x 32 = x := by
  have hne : (gr5RingModel 128).one ≠ (gr5RingModel 128).zero :=
    fun h => absurd (congrFun h 0) (by decide)
  exact ⟨by simp [gr5Points], gr_point_set _ _ gr5_order31 gr5_zeta_unit_diff hne⟩

end Aurora.Protocol.CustodyAndSettlement
end
