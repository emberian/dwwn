module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Proof.LatticeBackends.ModuleSis
public import Aurora.Prob.OwlAgility.Emulation
public import Aurora.Protocol.Custody.JortsAndPir

public section

namespace Aurora.Choreo

open Aurora.Proof.MBP Aurora.Proof.LatticeBackends
open Aurora.Prob.FinProb Aurora.Prob.OwlAgility
open Aurora.Protocol.CustodyAndSettlement (SimpleEquiv enumProd)

/-! A response to a fixed challenge, with fresh uniform integer coefficients.
Both boxes include their endpoints. The observation is the response or an
empty refusal. Commitments, rounding, hints and timing are outside this view. -/

scoped instance pqElemDecidableEq {d : Nat} : DecidableEq (NegacyclicElem d) := fun x y =>
  if h : ((finRange d).all fun i => decide (x i = y i)) = true then
    isTrue (funext fun i => of_decide_eq_true (List.all_eq_true.mp h i (mem_finRange i)))
  else
    isFalse (fun e => h (List.all_eq_true.mpr fun i _ => decide_eq_true (congrFun e i)))

abbrev PqBox (d r : Nat) := {z : NegacyclicElem d // infNorm z ≤ r}

@[expose] def pqCoeffEnum (r : Nat) :
    SimpleEquiv (Fin (2*r+1)) {a : Int // a.natAbs ≤ r} where
  toFun i := ⟨(i.val : Int) - r, by omega⟩
  invFun a := ⟨(a.val + r).toNat, by have := a.property; omega⟩
  left_inv i := by apply Fin.ext; dsimp only; omega
  right_inv a := by apply Subtype.ext; dsimp only; have := a.property; omega

@[expose] def pqBoxCons (d r : Nat) :
    SimpleEquiv (PqBox d r × {a : Int // a.natAbs ≤ r}) (PqBox (d+1) r) where
  toFun p := ⟨consFin p.2.val p.1.val,
    Nat.max_le.mpr ⟨p.2.property, p.1.property⟩⟩
  invFun z :=
    let h : Nat.max (headFin z.val).natAbs (infNorm (tailFin z.val)) ≤ r := z.property
    (⟨tailFin z.val, (Nat.max_le.mp h).2⟩, ⟨headFin z.val, (Nat.max_le.mp h).1⟩)
  left_inv _ := rfl
  right_inv z := Subtype.ext (consFin_eta z.val)

/-- Index the entire box by the base-`2r+1` digits of a single uniform coin. -/
@[expose] def pqBoxEnum (r : Nat) : (d : Nat) → SimpleEquiv (Fin ((2*r+1)^d)) (PqBox d r)
  | 0 =>
    { toFun := fun _ => ⟨negacyclicZero 0, Nat.zero_le _⟩
      invFun := fun _ => ⟨0, Nat.zero_lt_one⟩
      left_inv := fun i => Fin.ext (by have : i.val < 1 := i.isLt; dsimp only; omega)
      right_inv := fun _ => Subtype.ext (funext fun i => Fin.elim0 i) }
  | d + 1 =>
    (enumProd (Nat.succ_pos _) (pqBoxEnum r d) (pqCoeffEnum r)).trans (pqBoxCons d r)

@[expose] def pqUniformBox (d r : Nat) : SampleDist (NegacyclicElem d) where
  card := (2*r+1)^d
  cardPos := Nat.pow_pos (Nat.succ_pos _)
  sample i := ((pqBoxEnum r d).toFun i).val

theorem pqUniformBox_mem {d r : Nat} (z : NegacyclicElem d) :
    z ∈ (pqUniformBox d r).vals ↔ infNorm z ≤ r := by
  rw [SampleDist.vals, List.mem_map]
  constructor
  · rintro ⟨i, _, rfl⟩
    exact ((pqBoxEnum r d).toFun i).property
  · intro hz
    let i := (pqBoxEnum r d).invFun ⟨z,hz⟩
    exact ⟨i, mem_finRange i, congrArg Subtype.val ((pqBoxEnum r d).right_inv ⟨z,hz⟩)⟩

/-- Translation restricted to the masks that actually pass the norm check. -/
@[expose] def pqAcceptEquiv {d γ β : Nat} (a : NegacyclicElem d)
    (hβ : β ≤ γ) (ha : infNorm a ≤ β) :
    SimpleEquiv {y : NegacyclicElem d // infNorm y ≤ γ ∧ infNorm (negacyclicAdd y a) ≤ γ - β}
      (PqBox d (γ - β)) where
  toFun y := ⟨negacyclicAdd y.val a, y.property.2⟩
  invFun z := ⟨negacyclicSub z.val a, by
    have h := negacyclicSub_infNorm_le z.val a
    have hz := z.property
    have cancel : negacyclicAdd (negacyclicSub z.val a) a = z.val :=
      funext fun _ => Int.sub_add_cancel _ _
    rw [cancel]
    exact ⟨by omega, hz⟩⟩
  left_inv _ := Subtype.ext (funext fun _ => Int.add_sub_cancel _ _)
  right_inv _ := Subtype.ext (funext fun _ => Int.sub_add_cancel _ _)

/-- A failed check emits no coefficient or failure magnitude. -/
@[expose] def pqResponse {d : Nat} (γ β : Nat) (shift y : NegacyclicElem d) :
    Option (NegacyclicElem d) :=
  let z := negacyclicAdd y shift
  if infNorm z ≤ γ - β then some z else none

theorem pqResponse_abort_iff {d γ β : Nat} (a y : NegacyclicElem d) :
    pqResponse γ β a y = none ↔ γ - β < infNorm (negacyclicAdd y a) := by
  simp only [pqResponse]
  split <;> simp_all

private theorem pqResponse_some {d γ β : Nat} (a y z : NegacyclicElem d) :
    pqResponse γ β a y = some z ↔
      infNorm (negacyclicAdd y a) ≤ γ - β ∧ negacyclicAdd y a = z := by
  by_cases h : infNorm (negacyclicAdd y a) ≤ γ - β <;> simp [pqResponse, h]

@[expose] def pqMaskOracle (d γ : Nat) : OracleHandler Unit (fun _ => NegacyclicElem d) where
  State := Unit
  initDist := SampleDist.pure ()
  handle _ _ := (pqUniformBox d γ).map fun y => ((),y)

@[expose] def pqResponseComp {d : Nat} (γ β : Nat) (a : NegacyclicElem d) :
    OracleComp Unit (fun _ => NegacyclicElem d) (Option (NegacyclicElem d)) :=
  .query () fun y => .pure (pqResponse γ β a y)

@[expose] def pqAttempt {d : Nat} (γ β : Nat) (a : NegacyclicElem d) :=
  (pqMaskOracle d γ).evalDist (pqResponseComp γ β a)

/- A deterministic continuation uses period one. Here the exact enumeration,
including multiplicities, is useful for conditioning on a positive event. -/
private theorem sameSamples {α : Type} {u v : SampleDist α} (hc : u.card = v.card)
    (hs : ∀ (i : Fin u.card) (j : Fin v.card), i.val = j.val → u.sample i = v.sample j) :
    u = v := by
  rcases u with ⟨n,hn,f⟩
  rcases v with ⟨m,hm,g⟩
  change n = m at hc
  subst m
  have he : f = g := funext fun i => hs i i rfl
  subst g
  rfl

private theorem pureBind {α β : Type} (x : α) (k : α → SampleDist β) :
    (SampleDist.pure x).bind k = k x := by
  have per : (SampleDist.pure x).period k = (k x).card := by
    rw [SampleDist.period_def]
    exact Nat.lcm_one_right _
  apply sameSamples
  · change 1 * (SampleDist.pure x).period k = _
    rw [Nat.one_mul, per]
  · intro i j hij
    apply congrArg (k x).sample
    apply Fin.ext
    change i.val % (SampleDist.pure x).period k % (k x).card = j.val
    rw [hij, per, Nat.mod_eq_of_lt j.isLt, Nat.mod_eq_of_lt j.isLt]

private theorem bindReturn {α β : Type} (u : SampleDist α) (f : α → β) :
    u.bind (fun x => SampleDist.pure (f x)) = u.map f := by
  let k := fun x => SampleDist.pure (f x)
  have per : u.period k = 1 := by
    rw [SampleDist.period_def]
    generalize u.vals = xs
    induction xs with
    | nil => rfl
    | cons x xs ih => rw [List.map_cons, listLcmNat, ih, Nat.lcm_one_right]; rfl
  apply sameSamples
  · change u.card * u.period k = u.card
    rw [per, Nat.mul_one]
  · intro i j hij
    apply congrArg f
    apply congrArg u.sample
    apply Fin.ext
    change i.val / u.period k = j.val
    rw [per, Nat.div_one, hij]

theorem pqAttempt_eq_map {d : Nat} (γ β : Nat) (a : NegacyclicElem d) :
    pqAttempt γ β a = (pqUniformBox d γ).map (pqResponse γ β a) := by
  rw [pqAttempt, OracleHandler.evalDist]
  change (((SampleDist.pure ()).bind fun s => (pqMaskOracle d γ).evalFrom s
    (pqResponseComp γ β a)).map Prod.snd) = _
  rw [pureBind]
  exact congrArg (fun v : SampleDist (Unit × Option (NegacyclicElem d)) => v.map Prod.snd)
    (bindReturn ((pqUniformBox d γ).map fun y => ((), y)) fun p => (p.1, pqResponse γ β a p.2))

theorem pqAttempt_card {d : Nat} (γ β : Nat) (a : NegacyclicElem d) :
    (pqAttempt γ β a).card = (2*γ+1)^d := by
  rw [pqAttempt_eq_map]
  rfl

private theorem nodupPartial {α β : Type} (f : α → Option β)
    (inj : ∀ x y z, f x = some z → f y = some z → x = y) :
    {xs : List α} → VecNodup xs → VecNodup (xs.filterMap f)
  | [], .nil => .nil
  | x :: xs, .cons h ht => by
    cases hx : f x with
    | none => rw [List.filterMap_cons_none hx]; exact nodupPartial f inj ht
    | some z =>
      rw [List.filterMap_cons_some hx]
      refine .cons ?_ (nodupPartial f inj ht)
      intro hz
      obtain ⟨y, hy, he⟩ := List.mem_filterMap.mp hz
      exact h ((inj y x z he hx) ▸ hy)

private theorem box_nodup (d r : Nat) : VecNodup (pqUniformBox d r).vals := by
  rw [SampleDist.vals, ← List.filterMap_eq_map']
  refine nodupPartial _ ?_ (nodup_finRange _)
  intro i j z hi hj
  have eq : (pqBoxEnum r d).toFun i = (pqBoxEnum r d).toFun j :=
    Subtype.ext ((Option.some.inj hi).trans (Option.some.inj hj).symm)
  exact ((pqBoxEnum r d).left_inv i).symm.trans
    ((congrArg (pqBoxEnum r d).invFun eq).trans ((pqBoxEnum r d).left_inv j))

/-- Every accepted output has exactly one preimage under the actual sampler. -/
theorem pqAccepted_mass {d γ β : Nat} (a : NegacyclicElem d)
    (hβ : β ≤ γ) (ha : infNorm a ≤ β) (f : NegacyclicElem d → Nat) :
    listSumNat (((pqAttempt γ β a).vals.filterMap id).map f) =
      (pqUniformBox d (γ - β)).mass f := by
  have vals : (pqAttempt γ β a).vals.filterMap id =
      (pqUniformBox d γ).vals.filterMap (pqResponse γ β a) := by
    rw [pqAttempt_eq_map]
    simp only [SampleDist.map, SampleDist.vals, List.filterMap_map, Function.comp_def, id_eq]
  rw [vals, SampleDist.mass]
  refine listSumNat_map_eq_of_support f _ _ ?_ (box_nodup _ _) ?_
  · refine nodupPartial _ ?_ (box_nodup _ _)
    intro x y z hx hy
    have eq := ((pqResponse_some _ _ _).mp hx).2.trans ((pqResponse_some _ _ _).mp hy).2.symm
    funext i
    have h : x i + a i = y i + a i := congrFun eq i
    omega
  · intro z _
    rw [List.mem_filterMap, pqUniformBox_mem]
    constructor
    · rintro ⟨y, _, hy⟩
      obtain ⟨h, rfl⟩ := (pqResponse_some _ _ _).mp hy
      exact h
    · intro hz
      let e := pqAcceptEquiv a hβ ha
      let y := e.invFun ⟨z,hz⟩
      exact ⟨y.val, (pqUniformBox_mem _).mpr y.property.1,
        (pqResponse_some _ _ _).mpr ⟨y.property.2, congrArg Subtype.val (e.right_inv ⟨z,hz⟩)⟩⟩

theorem pqAccepted_length {d γ β : Nat} (a : NegacyclicElem d)
    (hβ : β ≤ γ) (ha : infNorm a ≤ β) :
    ((pqAttempt γ β a).vals.filterMap id).length = (2*(γ-β)+1)^d := by
  have h := pqAccepted_mass a hβ ha (fun _ => 1)
  rw [SampleDist.mass, listSumNat_map_const, listSumNat_map_const, Nat.mul_one, Nat.mul_one] at h
  have len (u : SampleDist (NegacyclicElem d)) : u.vals.length = u.card := by
    rw [SampleDist.vals, List.length_map, length_finRange_eq]
  exact h.trans (len _)

/-- Condition the evaluated oracle by retaining every successful coin, with multiplicity. -/
@[expose] def pqAccepted {d : Nat} (γ β : Nat) (a : NegacyclicElem d)
    (hβ : β ≤ γ) (ha : infNorm a ≤ β) : SampleDist (NegacyclicElem d) where
  card := ((pqAttempt γ β a).vals.filterMap id).length
  cardPos := by rw [pqAccepted_length a hβ ha]; exact Nat.pow_pos (Nat.succ_pos _)
  sample := ((pqAttempt γ β a).vals.filterMap id).get

private theorem option_mass {α : Type} (u : SampleDist (Option α)) (f : Option α → Nat) :
    u.mass f = (u.probOf Option.isNone).num * f none +
      listSumNat ((u.vals.filterMap id).map fun x => f (some x)) := by
  simp only [SampleDist.mass, SampleDist.vals, SampleDist.probOf]
  generalize finRange u.card = xs
  induction xs with
  | nil => simp only [List.map_nil, List.filter_nil, List.filterMap_nil, List.length_nil,
      Nat.zero_mul, Nat.zero_add]
  | cons i xs ih =>
    cases h : u.sample i <;>
      simp only [List.map_cons, listSumNat, ih, List.filter_cons, h, Option.isNone,
        List.filterMap_cons, id_eq, ↓reduceIte, Bool.false_eq_true, List.length_cons, Nat.succ_mul] <;>
      omega

theorem pqAbort_count {d γ β : Nat} (a : NegacyclicElem d)
    (hβ : β ≤ γ) (ha : infNorm a ≤ β) :
    ((pqAttempt γ β a).probOf Option.isNone).num = (2*γ+1)^d - (2*(γ-β)+1)^d := by
  have h := option_mass (pqAttempt γ β a) (fun _ => 1)
  rw [SampleDist.mass, listSumNat_map_const, listSumNat_map_const, Nat.mul_one, Nat.mul_one,
    Nat.mul_one, pqAccepted_length a hβ ha, SampleDist.vals, List.length_map, length_finRange_eq,
    pqAttempt_card] at h
  omega

/-- Exact conditional response law and the unconditional number of aborts.
The denominator of the abort probability is given by `pqAttempt_card`. -/
theorem rejectionSample_uniform_on_accept_box {d γ β : Nat} (c s : NegacyclicElem d)
    (hβ : β ≤ γ) (hs : infNorm (negacyclicMul c s) ≤ β) :
    (SampleDist.tv (pqAccepted γ β (negacyclicMul c s) hβ hs)
      (pqUniformBox d (γ-β))).num = 0 ∧
    ((pqAttempt γ β (negacyclicMul c s)).probOf Option.isNone).num =
      (2*γ+1)^d - (2*(γ-β)+1)^d := by
  refine ⟨?_, pqAbort_count _ hβ hs⟩
  have enum (xs : List (NegacyclicElem d)) : (finRange xs.length).map xs.get = xs := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.length_cons, finRange, List.map_cons, List.map_map]
      exact congrArg (x :: ·) ih
  rw [tv_zero_iff_forall_mass]
  intro f
  let xs := (pqAttempt γ β (negacyclicMul c s)).vals.filterMap id
  change listSumNat (((finRange xs.length).map xs.get).map f) * (2*(γ-β)+1)^d =
    (pqUniformBox d (γ-β)).mass f * xs.length
  rw [enum]
  unfold xs
  rw [pqAccepted_mass _ hβ hs, pqAccepted_length _ hβ hs]

/-- Even an observer who sees every refusal has zero advantage in comparing
two bounded shifts on one draw. -/
theorem pqAttempt_tv_zero {d γ β : Nat} (a b : NegacyclicElem d)
    (hβ : β ≤ γ) (ha : infNorm a ≤ β) (hb : infNorm b ≤ β) :
    (SampleDist.tv (pqAttempt γ β a) (pqAttempt γ β b)).num = 0 := by
  rw [tv_zero_iff_forall_mass]
  intro f
  rw [option_mass, option_mass (pqAttempt γ β b), pqAttempt_card, pqAttempt_card,
    pqAbort_count a hβ ha, pqAbort_count b hβ hb,
    pqAccepted_mass a hβ ha, pqAccepted_mass b hβ hb]

/-- The client can request fresh responses adaptively, including after a refusal.
Each request fixes its shift before the next mask is sampled. -/
@[expose] def pqResponseOracle {I : Type} {d : Nat} (γ β : Nat) (shift : I → NegacyclicElem d) :
    OracleHandler I (fun _ => Option (NegacyclicElem d)) where
  State := Unit
  initDist := SampleDist.pure ()
  handle _ i := (pqAttempt γ β (shift i)).map fun z => ((), z)

/-- Any finite response-only client, including one recording its entire retry
history, has the same output law for either family of admissible shifts. -/
theorem pqResponseOracle_tv_zero {I α : Type} [DecidableEq α] {d γ β : Nat}
    (a b : I → NegacyclicElem d) (hβ : β ≤ γ)
    (ha : ∀ i, infNorm (a i) ≤ β) (hb : ∀ i, infNorm (b i) ≤ β)
    (client : OracleComp I (fun _ => Option (NegacyclicElem d)) α) :
    (SampleDist.tv ((pqResponseOracle γ β a).evalDist client)
      ((pqResponseOracle γ β b).evalDist client)).num = 0 := by
  let A := pqResponseOracle γ β a
  let B := pqResponseOracle γ β b
  change (SampleDist.tv
    (((SampleDist.pure ()).bind fun s => A.evalFrom s client).map Prod.snd)
    (((SampleDist.pure ()).bind fun s => B.evalFrom s client).map Prod.snd)).num = 0
  rw [pureBind, pureBind]
  refine evalFrom_rel_tv_zero A B (fun _ _ => True) ?_ client () () trivial
  intro δ inst x y _ i f g h
  have he := sampleDist_map_tv_zero (fun z => ((), z))
    (pqAttempt_tv_zero (a i) (b i) hβ (ha i) (hb i))
  exact sampleDist_bind_congr_tv_zero (α := Unit × Option (NegacyclicElem d))
    (k₁ := f) (k₂ := g) he (fun p => h p p trivial rfl)

end Aurora.Choreo

end
