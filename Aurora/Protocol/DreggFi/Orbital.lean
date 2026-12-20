module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Protocol.DreggFi.SeniorShares

set_option autoImplicit false

public section

namespace Aurora.Protocol.DreggFiSpine

/-!
## Orbital ticks and single-asset isolation

Robinson, Moallemi and White, *Orbital*, §§5, 8–11, 15.
The reserve coordinates, sphere radius R and plane S = √m k use a single
fixed denomination of senior shares. A rational certificate clears the
common denominator. Prices are nonnegative on the near side of the sphere.
All coordinates here are funded balances, with no virtual offsets.

The paper pins a boundary tick's projection on the all-ones axis. Pinning
a *coin* as well would strand all liquidity at the symmetric single-depeg
extremum. We prove that obstruction and use a separate, LP-authorized plane
for the orthogonal slice where that coin is frozen. The protocol fixes the
entire isolation policy before entering the slice, including its headroom.
-/

variable {m : Nat}

/-- Every coordinate is checked before natural subtraction. -/
@[expose] def checkOrbitalCap (R S : Nat) (x : Fin m → ShareAmount) : Bool :=
  decide (0 < R ∧ (∀ i, x i ≤ R) ∧ ((List.finRange m).map x).sum ≤ S ∧
    ((List.finRange m).map fun i => (R - x i) * (R - x i)).sum = R * R)

structure OrbitalIsolation (m : Nat) where
  radius : Nat
  plane : Nat
  headroom : Nat
  bad : Fin m
  saturated : ShareAmount
  healthy : ShareAmount

@[expose] def OrbitalIsolation.start (z : OrbitalIsolation m) (i : Fin m) : ShareAmount :=
  if i = z.bad then z.saturated else z.healthy

@[expose] def checkOrbitalBoundary (z : OrbitalIsolation m) : Bool :=
  decide (0 < z.healthy ∧ z.healthy < z.saturated ∧ z.saturated ≤ z.radius ∧
    checkOrbitalCap z.radius z.plane z.start = true ∧
    ((List.finRange m).map z.start).sum = z.plane)

/-- The old plane is released only on a slice orthogonal to the bad axis.
The healthy coordinates have positive inventory and positive marginal prices. -/
@[expose] def checkOrbitalIsolated (z : OrbitalIsolation m) (x : Fin m → ShareAmount) : Bool :=
  decide (checkOrbitalBoundary z = true ∧ x z.bad = z.saturated ∧
    (∀ i, i ≠ z.bad → 0 < x i ∧ x i < z.radius) ∧
    checkOrbitalCap z.radius (z.plane + z.headroom) x = true)

/-- Apply to the current pool and trader balances, with the same frozen
policy throughout. Both complete successors are installed together. -/
@[expose] def checkOrbitalSwap (z : OrbitalIsolation m)
    (x wallet y recipient : Fin m → ShareAmount) : Bool :=
  decide (checkOrbitalIsolated z x = true ∧ checkOrbitalIsolated z y = true ∧
    ∀ i, x i + wallet i = y i + recipient i)

private theorem moveFirst {i : Fin m} {l : List (Fin m)} (h : i ∈ l) :
    ∃ rest, l.Perm (i :: rest) := by
  induction h with
  | head => exact ⟨_, .refl _⟩
  | tail a _ ih =>
    obtain ⟨r, p⟩ := ih
    exact ⟨a :: r, (List.Perm.cons a p).trans (.swap ..)⟩

private theorem swapPair (a b : Fin m) (ne : a ≠ b) :
    ∃ rest, (List.finRange m).Perm (a :: b :: rest) ∧ ∀ i ∈ rest, i ≠ a ∧ i ≠ b := by
  obtain ⟨l,p⟩ := moveFirst (List.mem_finRange a)
  have hb := p.mem_iff.mp (List.mem_finRange b)
  obtain ⟨r,q⟩ := moveFirst ((List.mem_cons.mp hb).resolve_left (Ne.symm ne))
  have t := p.trans (.cons a q)
  obtain ⟨na, nd⟩ := List.nodup_cons.mp (t.nodup (List.nodup_finRange m))
  refine ⟨r,t, fun i hi => ⟨?_, ?_⟩⟩
  · intro eq
    exact na (List.mem_cons_of_mem _ (eq ▸ hi))
  · intro eq
    exact (List.nodup_cons.mp nd).1 (eq ▸ hi)

private def deviation (h x : Nat) := (x - h) * (x - h) + (h - x) * (h - x)

/-- Complete the square about the common healthy balance. -/
private theorem shiftOne {R h x : Nat} (small : h ≤ R) (bound : x ≤ R) :
    (R-x)*(R-x) + ((R-h)+(R-h))*x =
      (R-h)*(R-h) + ((R-h)+(R-h))*h + deviation h x := by
  unfold deviation
  cases Nat.le_total h x with
  | inl ge =>
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ge
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le bound
    rw [Nat.sub_eq_zero_of_le ge, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left,
      Nat.add_assoc h d, Nat.add_sub_cancel_left]
    simp only [Nat.zero_mul, Nat.add_zero, Nat.add_mul, Nat.mul_add]
    simp only [Nat.mul_comm, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]
  | inr le =>
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le le
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le small
    rw [Nat.sub_eq_zero_of_le le, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left,
      Nat.add_assoc x d, Nat.add_sub_cancel_left]
    simp only [Nat.zero_mul, Nat.zero_add, Nat.add_mul, Nat.mul_add]
    simp only [Nat.mul_comm, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]

private theorem shiftSum {R h : Nat} {x : Fin m → Nat} (small : h ≤ R) (bound : ∀ i, x i ≤ R)
    (l : List (Fin m)) :
    (l.map fun i => (R-x i)*(R-x i)).sum + ((R-h)+(R-h)) * (l.map x).sum =
      l.length * ((R-h)*(R-h) + ((R-h)+(R-h))*h) +
      (l.map fun i => deviation h (x i)).sum := by
  induction l with
  | nil => simp only [List.map_nil, List.sum_nil, List.length_nil, Nat.mul_zero, Nat.zero_mul]
  | cons i l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    rw [Nat.mul_add _ (x i), Nat.add_assoc, Nat.add_left_comm _ (_ * x i), ← Nat.add_assoc,
      shiftOne small (bound i)]
    rw [ih]
    simp only [Nat.add_comm, Nat.add_assoc, Nat.add_left_comm]

private theorem deviation_le (z : OrbitalIsolation m) {x : Fin m → ShareAmount}
    (start : checkOrbitalBoundary z = true) (point : checkOrbitalCap z.radius z.plane x = true) :
    ((List.finRange m).map fun i => deviation z.healthy (x i)).sum ≤
      deviation z.healthy z.saturated := by
  obtain ⟨_,hb,br,ok,plane⟩ := of_decide_eq_true start
  obtain ⟨_,all,_,sphere⟩ := of_decide_eq_true ok
  obtain ⟨_,bounded,le,norm⟩ := of_decide_eq_true point
  have small := Nat.le_trans (Nat.le_of_lt hb) br
  have one := shiftSum small all (List.finRange m)
  have two := shiftSum small bounded (List.finRange m)
  rw [plane, sphere] at one
  rw [norm] at two
  have cmp := Nat.add_le_add_left (Nat.mul_le_mul_left
    ((z.radius-z.healthy)+(z.radius-z.healthy)) le) (z.radius * z.radius)
  rw [one, two] at cmp
  have sum := Nat.le_of_add_le_add_left cmp
  obtain ⟨l,p⟩ := moveFirst (List.mem_finRange z.bad)
  have nd := (List.nodup_cons.mp (p.nodup (List.nodup_finRange m))).1
  have clear : ∀ r : List (Fin m), z.bad ∉ r →
      (r.map fun i => deviation z.healthy (z.start i)).sum = 0 := by
    intro r
    induction r with
    | nil => exact fun _ => rfl
    | cons i r ih =>
      intro h
      have ne : i ≠ z.bad := fun eq => h (List.mem_cons.mpr (.inl eq.symm))
      rw [List.map_cons, List.sum_cons, ih (fun h' => h (List.mem_cons_of_mem _ h')),
        OrbitalIsolation.start, ite_eq_right ne, deviation, Nat.sub_self, Nat.zero_mul]
  rw [(p.map (fun i => deviation z.healthy (z.start i))).sum_nat,
    List.map_cons, List.sum_cons, clear l nd, Nat.add_zero, OrbitalIsolation.start,
    ite_eq_left rfl] at sum
  exact sum

private theorem strictDeviation {h x y : Nat} (hx : h ≤ x) (lt : x < y) :
    deviation h x < deviation h y := by
  have hy := Nat.le_trans hx (Nat.le_of_lt lt)
  have gap : x - h < y - h := by
    apply Nat.lt_of_add_lt_add_right (n := h)
    rw [Nat.sub_add_cancel hx, Nat.sub_add_cancel hy]
    exact lt
  have pos : 0 < y - h := Nat.lt_of_le_of_lt (Nat.zero_le _) gap
  rw [deviation, deviation, Nat.sub_eq_zero_of_le hx, Nat.sub_eq_zero_of_le hy]
  exact Nat.add_lt_add_right
    (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_of_lt gap))
      (Nat.mul_lt_mul_of_pos_left gap pos)) _

/-- The symmetric single-depeg reserve really is the largest possible
coordinate on this cap. -/
theorem orbital_saturated {z : OrbitalIsolation m} {x : Fin m → ShareAmount}
    (start : checkOrbitalBoundary z = true) (point : checkOrbitalCap z.radius z.plane x = true)
    (i : Fin m) : x i ≤ z.saturated := by
  have le := deviation_le z start point
  obtain ⟨_, p⟩ := moveFirst (List.mem_finRange i)
  rw [(p.map (fun j => deviation z.healthy (x j))).sum_nat, List.map_cons, List.sum_cons] at le
  exact Nat.le_of_not_lt (fun h => Nat.not_le_of_lt
    (strictDeviation (Nat.le_of_lt (of_decide_eq_true start).2.1) h)
    (Nat.le_trans (Nat.le_add_right _ _) le))

/-- At maximum single-coin inventory the old cap leaves no healthy-only
trade. This rules out even a finite move into its strict interior. -/
theorem orbital_old_cap_rigid {z : OrbitalIsolation m} {x : Fin m → ShareAmount}
    (start : checkOrbitalBoundary z = true) (point : checkOrbitalCap z.radius z.plane x = true)
    (pin : x z.bad = z.saturated) : x = z.start := by
  funext i
  unfold OrbitalIsolation.start
  if hi : i = z.bad then rw [ite_eq_left hi, hi, pin]
  else
    rw [ite_eq_right hi]
    have le := deviation_le z start point
    obtain ⟨_, p, _⟩ := swapPair z.bad i (Ne.symm hi)
    rw [(p.map (fun j => deviation z.healthy (x j))).sum_nat, List.map_cons, List.sum_cons,
      List.map_cons, List.sum_cons, pin] at le
    have eq := Nat.eq_zero_of_le_zero (Nat.le_trans (Nat.le_add_right _ _)
      (Nat.le_of_add_le_add_left (Nat.le_trans le (Nat.le_of_eq (Nat.add_zero _).symm))))
    have zero : ∀ a b : Nat, deviation a b = 0 → b ≤ a := by
      intro a b h
      exact Nat.le_of_not_lt fun lt => Nat.not_lt_zero _
        (Nat.lt_of_lt_of_eq (strictDeviation (Nat.le_refl a) lt) h)
    exact Nat.le_antisymm (zero _ _ eq) (zero _ _ ((Nat.add_comm _ _).trans eq))

/-- Scaled rational rotation about the peg. Set b = 1 and increase c for
smaller relative trades. No square root is required. -/
private theorem pythagorean (b c : Nat) :
    let v := (b+b)*c
    let k := (b+b)*(b+b)
    let d := (b+c)*(b+c)+b*b
    (v+k)*(v+k)+v*v = (d+d)*k := by
  dsimp only
  have mulSq (x y : Nat) : (x*y)*(x*y) = (x*x)*(y*y) := by
    rw [Nat.mul_assoc, Nat.mul_left_comm y, ← Nat.mul_assoc]
  rw [← Nat.mul_add, mulSq, mulSq, ← Nat.mul_add, Nat.mul_comm _ ((b+b)*(b+b))]
  apply congrArg ((b+b)*(b+b) * ·)
  simp only [Nat.add_mul, Nat.mul_add]
  simp only [Nat.mul_comm, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

structure OrbitalLot where
  b : Nat
  c : Nat
  scale : Nat

namespace OrbitalLot

@[expose] def reach (p : OrbitalLot) := p.scale * ((p.b+p.c)*(p.b+p.c) + p.b*p.b)
@[expose] def output (p : OrbitalLot) := p.scale * ((p.b+p.b)*p.c)
@[expose] def slippage (p : OrbitalLot) := p.scale * ((p.b+p.b)*(p.b+p.b))
@[expose] def input (p : OrbitalLot) := p.output + p.slippage

private theorem law (p : OrbitalLot) :
    p.input * p.input + p.output * p.output = (p.reach + p.reach) * p.slippage := by
  have mulSq (x y z : Nat) : (x*y)*(x*z) = (x*x)*(y*z) := by
    rw [Nat.mul_assoc, Nat.mul_left_comm y, ← Nat.mul_assoc]
  unfold input output slippage reach
  rw [← Nat.mul_add, ← Nat.mul_add p.scale, mulSq p.scale, mulSq p.scale, mulSq p.scale, ← Nat.mul_add]
  exact congrArg ((p.scale*p.scale) * ·) (pythagorean p.b p.c)

private theorem rotate (p : OrbitalLot) (fits : p.input < p.reach) :
    (p.reach - p.input) * (p.reach - p.input) + (p.reach + p.output) * (p.reach + p.output) =
      p.reach*p.reach + p.reach*p.reach := by
  have h := shiftOne (h := 0) (R := p.reach) (x := p.input) (Nat.zero_le _) (Nat.le_of_lt fits)
  simp only [Nat.sub_zero, Nat.zero_sub, deviation, Nat.mul_zero, Nat.add_zero] at h
  apply Nat.add_right_cancel (m := (p.reach + p.reach) * p.input)
  rw [Nat.add_right_comm, h]
  have add : (p.reach + p.output)*(p.reach+p.output) =
      p.reach*p.reach + (p.reach+p.reach)*p.output + p.output*p.output := by
    simp only [Nat.add_mul, Nat.mul_add]
    simp only [Nat.mul_comm, Nat.add_comm, Nat.add_assoc, Nat.add_left_comm]
  rw [add]
  have shift : (p.reach+p.reach)*p.input =
      (p.reach+p.reach)*p.output + (p.input*p.input + p.output*p.output) := by
    rw [p.law, ← Nat.mul_add, input]
  rw [shift]
  simp only [Nat.add_comm, Nat.add_assoc, Nat.add_left_comm]
end OrbitalLot

/-- Precision and inventory conditions for a nonzero rational rotation.
The slippage budget is measured in share atoms, not basis points. -/
@[expose] def checkOrbitalLot (z : OrbitalIsolation m) (p : OrbitalLot) : Bool :=
  decide (0 < p.output ∧ p.input < p.reach ∧ p.output < z.healthy ∧
    p.slippage ≤ z.headroom ∧ z.radius = z.healthy + p.reach)

@[expose] def orbitalPair (z : OrbitalIsolation m) (p : OrbitalLot)
    (a b i : Fin m) : ShareAmount :=
  if i = a then z.healthy + p.input else
  if i = b then z.healthy - p.output else z.start i

@[expose] def orbitalLeg (a : Fin m) (v : ShareAmount) (i : Fin m) :=
  if i = a then v else 0

private theorem pairSum {z : OrbitalIsolation m} {p : OrbitalLot} {a b : Fin m}
    (ha : a ≠ z.bad) (hb : b ≠ z.bad) (ne : a ≠ b) (f : Nat → Nat) :
    ∃ c, ((List.finRange m).map fun i => f (orbitalPair z p a b i)).sum =
      f (z.healthy + p.input) + f (z.healthy - p.output) + c ∧
      ((List.finRange m).map fun i => f (z.start i)).sum = f z.healthy + f z.healthy + c := by
  obtain ⟨l, perm, tail⟩ := swapPair a b ne
  have eq : (l.map fun i => f (orbitalPair z p a b i)) = (l.map fun i => f (z.start i)) := by
    apply List.map_congr_left
    intro i hi
    rw [orbitalPair, ite_eq_right (tail i hi).1, ite_eq_right (tail i hi).2]
  refine ⟨(l.map fun i => f (z.start i)).sum, ?_, ?_⟩
  · rw [(perm.map (fun i => f (orbitalPair z p a b i))).sum_nat, List.map_cons, List.sum_cons,
      List.map_cons, List.sum_cons, eq, orbitalPair, ite_eq_left rfl, orbitalPair,
      ite_eq_right (Ne.symm ne), ite_eq_left rfl, Nat.add_assoc]
  · rw [(perm.map (fun i => f (z.start i))).sum_nat, List.map_cons, List.sum_cons,
      List.map_cons, List.sum_cons, OrbitalIsolation.start, ite_eq_right ha,
      OrbitalIsolation.start, ite_eq_right hb, Nat.add_assoc]

private theorem pairCap {z : OrbitalIsolation m} {p : OrbitalLot} {a b : Fin m}
    (start : checkOrbitalBoundary z = true) (fits : checkOrbitalLot z p = true)
    (ha : a ≠ z.bad) (hb : b ≠ z.bad) (ne : a ≠ b) :
    checkOrbitalIsolated z (orbitalPair z p a b) = true := by
  obtain ⟨pos, lt, le, cap, plane⟩ := of_decide_eq_true start
  obtain ⟨rad, _, _, norm⟩ := of_decide_eq_true cap
  obtain ⟨_,reach,inventory,budget,r⟩ := of_decide_eq_true fits
  have small := Nat.lt_of_lt_of_le lt le
  have healthy (i : Fin m) (hi : i ≠ z.bad) :
      0 < orbitalPair z p a b i ∧ orbitalPair z p a b i < z.radius := by
    unfold orbitalPair
    split
    · exact ⟨Nat.lt_of_lt_of_le pos (Nat.le_add_right _ _), r ▸ Nat.add_lt_add_left reach _⟩
    split
    · exact ⟨Nat.sub_pos_of_lt inventory, Nat.lt_of_le_of_lt (Nat.sub_le _ _) small⟩
    · rw [OrbitalIsolation.start, ite_eq_right hi]
      exact ⟨pos, small⟩
  have pin : orbitalPair z p a b z.bad = z.saturated := by
    rw [orbitalPair, ite_eq_right (Ne.symm ha), ite_eq_right (Ne.symm hb),
      OrbitalIsolation.start, ite_eq_left rfl]
  apply decide_eq_true
  refine ⟨start,pin,healthy,decide_eq_true ⟨rad, ?_, ?_, ?_⟩⟩
  · intro i
    if h : i = z.bad then rw [h, pin]; exact le
    else exact Nat.le_of_lt (healthy _ h).2
  · obtain ⟨_, after, before⟩ := pairSum (p := p) ha hb ne (fun x => x)
    have payment : z.healthy + p.input + (z.healthy - p.output) =
        z.healthy + z.healthy + p.slippage := by
      rw [OrbitalLot.input, ← Nat.add_assoc, Nat.add_right_comm, Nat.add_assoc z.healthy p.output,
        Nat.add_sub_of_le (Nat.le_of_lt inventory)]
    rw [after, payment, Nat.add_right_comm, ← before, plane]
    exact Nat.add_le_add_left budget _
  · obtain ⟨_, after, before⟩ := pairSum (p := p) ha hb ne (fun x => (z.radius-x)*(z.radius-x))
    have e₁ : z.radius - (z.healthy + p.input) = p.reach - p.input := by
      rw [r, Nat.add_sub_add_left]
    have e₂ : z.radius - (z.healthy - p.output) = p.reach + p.output := by
      apply (Nat.sub_eq_iff_eq_add (Nat.le_trans (Nat.sub_le _ _) (Nat.le_of_lt small))).mpr
      rw [Nat.add_assoc, Nat.add_sub_of_le (Nat.le_of_lt inventory), Nat.add_comm, ← r]
    have e₃ : z.radius - z.healthy = p.reach := by rw [r, Nat.add_sub_cancel_left]
    rw [after, e₁, e₂, p.rotate reach, ← e₃, ← before, norm]

theorem orbital_boundary_entry {z : OrbitalIsolation m}
    (start : checkOrbitalBoundary z = true) : checkOrbitalIsolated z z.start = true := by
  obtain ⟨pos,lt,le,cap,plane⟩ := of_decide_eq_true start
  obtain ⟨rad,all,_,norm⟩ := of_decide_eq_true cap
  refine decide_eq_true ⟨start, ite_eq_left rfl, ?_, decide_eq_true ⟨rad, all, ?_, norm⟩⟩
  · intro i ne
    rw [OrbitalIsolation.start, ite_eq_right ne]
    exact ⟨pos, Nat.lt_of_lt_of_le lt le⟩
  · rw [plane]
    exact Nat.le_add_right _ _

/-- Any accepted successor keeps positive healthy balances, the exact
projected squared radius and each asset's pool-plus-trader senior claim.
Neither leg can move the frozen asset. -/
theorem orbital_swap_sound {z : OrbitalIsolation m}
    {x w y t : Fin m → ShareAmount} (ok : checkOrbitalSwap z x w y t = true) :
    y z.bad = z.saturated ∧ t z.bad = w z.bad ∧
    (∀ i, i ≠ z.bad → 0 < y i ∧ y i < z.radius) ∧
    ((List.finRange m).map fun i => if i = z.bad then 0 else
      (z.radius-y i)*(z.radius-y i)).sum + (z.radius-z.saturated)*(z.radius-z.saturated) =
        z.radius*z.radius ∧
    (∀ i, x i + w i = y i + t i) ∧
    ∀ i idx, seniorValueRay idx (x i) + seniorValueRay idx (w i) =
      seniorValueRay idx (y i) + seniorValueRay idx (t i) := by
  obtain ⟨old,new,bal⟩ := of_decide_eq_true ok
  obtain ⟨_,pin,healthy,cap⟩ := of_decide_eq_true new
  have keep := bal z.bad
  rw [(of_decide_eq_true old).2.1,pin] at keep
  refine ⟨pin, (Nat.add_left_cancel keep).symm, healthy, ?_, bal, ?_⟩
  · obtain ⟨l,p⟩ := moveFirst (List.mem_finRange z.bad)
    have nd := (List.nodup_cons.mp (p.nodup (List.nodup_finRange m))).1
    let f := fun i => (z.radius-y i)*(z.radius-y i)
    let g := fun i => if i = z.bad then 0 else f i
    have eq : l.map g = l.map f := List.map_congr_left fun i hi =>
      ite_eq_right (fun e : i = z.bad => nd (e ▸ hi))
    change ((List.finRange m).map g).sum + _ = _
    have norm : ((List.finRange m).map f).sum = _ := (of_decide_eq_true cap).2.2.2
    rw [← norm, (p.map g).sum_nat, (p.map f).sum_nat, List.map_cons, List.sum_cons,
      List.map_cons, List.sum_cons, eq, show g z.bad = 0 from ite_eq_left rfl, Nat.zero_add,
      Nat.add_comm]
    simp only [f, pin]
  · intro i idx
    rw [← seniorValueRay_add, bal, seniorValueRay_add]

/-- At the symmetric single-depeg boundary the bad coin is saturated.
For *every* ordered pair of distinct healthy assets, a representable lot
gives a nonzero executable swap from that boundary, without any movement
on the bad axis or a change to the original sphere radius. -/
theorem orbital_singleAsset_depeg_isolates_healthy_subspace
    {z : OrbitalIsolation m} {p : OrbitalLot} {a b : Fin m}
    (start : checkOrbitalBoundary z = true) (fits : checkOrbitalLot z p = true)
    (ha : a ≠ z.bad) (hb : b ≠ z.bad) (ne : a ≠ b) :
    (∀ x, checkOrbitalCap z.radius z.plane x = true → x z.bad ≤ z.saturated) ∧
    0 < p.input ∧ 0 < p.output ∧
    checkOrbitalSwap z z.start (orbitalLeg a p.input) (orbitalPair z p a b)
      (orbitalLeg b p.output) = true ∧
    orbitalPair z p a b z.bad = z.saturated ∧
    ∀ i, z.start i + orbitalLeg a p.input i =
      orbitalPair z p a b i + orbitalLeg b p.output i := by
  obtain ⟨pos,_,inventory,_⟩ := of_decide_eq_true fits
  have pin := pairCap start fits ha hb ne
  have bal (i : Fin m) : z.start i + orbitalLeg a p.input i =
      orbitalPair z p a b i + orbitalLeg b p.output i := by
    unfold orbitalLeg orbitalPair
    if hi : i = a then
      rw [hi, ite_eq_left rfl, ite_eq_left rfl, ite_eq_right ne, Nat.add_zero,
        OrbitalIsolation.start, ite_eq_right ha]
    else
      rw [ite_eq_right hi, ite_eq_right hi, Nat.add_zero]
      if hj : i = b then
        rw [hj, ite_eq_left rfl, ite_eq_left rfl, Nat.sub_add_cancel (Nat.le_of_lt inventory),
          OrbitalIsolation.start, ite_eq_right hb]
      else rw [ite_eq_right hj, ite_eq_right hj, Nat.add_zero]
  have good := decide_eq_true
    (show checkOrbitalIsolated z z.start = true ∧ checkOrbitalIsolated z (orbitalPair z p a b) = true ∧
      ∀ i, z.start i + orbitalLeg a p.input i =
        orbitalPair z p a b i + orbitalLeg b p.output i from ⟨orbital_boundary_entry start,pin,bal⟩)
  exact ⟨fun _ ok => orbital_saturated start ok _, Nat.lt_of_lt_of_le pos (Nat.le_add_right _ _),
    pos, good, (orbital_swap_sound good).1, bal⟩

/-- This tick supports a 8-for-4 exchange with exactly four units of
headroom. The same trade at the old plane, or with a missing share, fails. -/
theorem orbital_witness :
    let z : OrbitalIsolation 3 := ⟨15,20,4,0,10,5⟩
    let p : OrbitalLot := ⟨1,2,1⟩
    let y := orbitalPair z p 1 2
    checkOrbitalBoundary z = true ∧ checkOrbitalLot z p = true ∧
    y 0 = 10 ∧ y 1 = 13 ∧ y 2 = 1 ∧ checkOrbitalCap 15 20 y = false ∧
    checkOrbitalSwap z z.start (orbitalLeg 1 8) y (orbitalLeg 2 4) = true ∧
    checkOrbitalSwap z z.start (orbitalLeg 1 7) y (orbitalLeg 2 4) = false ∧
    checkOrbitalSwap {z with headroom := 3} z.start (orbitalLeg 1 8) y
      (orbitalLeg 2 4) = false := by
  intro z p y
  have boundary : checkOrbitalBoundary z = true := by decide +revert
  have lot : checkOrbitalLot z p = true := by decide +revert
  have trade := orbital_singleAsset_depeg_isolates_healthy_subspace (a := 1) (b := 2)
    boundary lot (by decide +revert) (by decide +revert) (by decide)
  have old : checkOrbitalCap 15 20 y = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    have stuck := orbital_old_cap_rigid (x := y) boundary h trade.2.2.2.2.1
    exact (show (13 : Nat) ≠ 5 by decide) (congrFun stuck 1)
  exact ⟨boundary,lot,rfl,rfl,rfl,old,trade.2.2.2.1,rfl,rfl⟩

/-! ## A mixed segment of Orbital's torus

Away from tick crossings, take one interior sphere and one rim. The
normalized boundary test of §17 fixes their roles. Multiply squared lengths by m. The
squared length of the component perpendicular to the equal-price ray is

    W(x) = m ∑ xᵢ² − (∑ xᵢ)².

On a sphere of radius R with ∑ xᵢ = S this reduces to m R² − (m R − S)².
The two perpendicular components must point the same way. Thus for their
scaled squared lengths I and B, the total has W = I + B + 2√(I B).
Checking W ≥ I+B before squaring removes the spurious subtractive branch.
The witness splits actual inventories, so a scalar torus solution cannot
spend a coin missing from both ticks. A crossing calls for a new segment.
-/

structure OrbitalSegment where
  radius : Nat
  plane : Nat
  rimRadius : Nat
  rimPlane : Nat

@[expose] def orbitalProjectionSq (m R S : Nat) :=
  m*(R*R) - (m*R-S)*(m*R-S)

@[expose] def orbitalSpread (x : Fin m → ShareAmount) :=
  let s := ((List.finRange m).map x).sum
  m * ((List.finRange m).map fun i => x i * x i).sum - s*s

@[expose] def checkOrbitalSegment (g : OrbitalSegment)
    (x inner rim : Fin m → ShareAmount) : Bool :=
  let s := ((List.finRange m).map inner).sum
  let u := orbitalProjectionSq m g.radius s
  let v := orbitalProjectionSq m g.rimRadius g.rimPlane
  let w := orbitalSpread x
  decide (checkOrbitalCap g.radius g.plane inner = true ∧ s < g.plane ∧
    g.rimPlane * g.radius ≤ s * g.rimRadius ∧
    checkOrbitalCap g.rimRadius g.rimPlane rim = true ∧
    ((List.finRange m).map rim).sum = g.rimPlane ∧ (∀ i, x i = inner i + rim i) ∧
    s ≤ m * g.radius ∧ g.rimPlane ≤ m * g.rimRadius ∧ 0 < u ∧ 0 < v ∧
    u + v ≤ w ∧ (w - (u+v)) * (w - (u+v)) = 4 * u * v)

/-- Among portfolios at a fixed interior projection the accepted torus
has just one radial length, regardless of direction. -/
theorem orbital_torus_unique_spread {g : OrbitalSegment}
    {x i b y j c : Fin m → ShareAmount}
    (one : checkOrbitalSegment g x i b = true) (two : checkOrbitalSegment g y j c = true)
    (same : ((List.finRange m).map i).sum = ((List.finRange m).map j).sum) :
    orbitalSpread x = orbitalSpread y := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,le,eq⟩ := of_decide_eq_true one
  obtain ⟨_,_,_,_,_,_,_,_,_,_,ge,eq'⟩ := of_decide_eq_true two
  rw [same] at le eq
  have inj (a b : Nat) (h : a*a = b*b) : a ≤ b := by
    have strict (lt : b < a) : b*b < a*a :=
      Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_of_lt lt))
        (Nat.mul_lt_mul_of_pos_left lt (Nat.lt_of_le_of_lt (Nat.zero_le _) lt))
    exact Nat.le_of_not_lt (fun lt => Nat.ne_of_lt (strict lt) h.symm)
  have sq := eq.trans eq'.symm
  have root := Nat.le_antisymm (inj _ _ sq) (inj _ _ sq.symm)
  exact (Nat.sub_add_cancel le).symm.trans ((congrArg (· + _) root).trans (Nat.sub_add_cancel ge))

theorem orbital_torus_witness :
    let g : OrbitalSegment := ⟨3,5,3,4⟩
    let v := fun i : Fin 3 => if i = 0 then 2 else 1
    let w := fun i : Fin 3 => if i = 1 then 2 else 1
    let x := fun i => v i + v i
    let y := fun i => w i + w i
    checkOrbitalSegment g x v v = true ∧ checkOrbitalSegment g y w w = true ∧
    orbitalSpread x = orbitalSpread y ∧ orbitalSpread x = 8 ∧
    checkOrbitalSegment g (fun i => v i + w i) v w = false := by
  intro g v w x y
  have left : checkOrbitalSegment g x v v = true := by decide +revert
  have right : checkOrbitalSegment g y w w = true := by decide +revert
  have rigidity := orbital_torus_unique_spread (x := x) (i := v) (b := v) (y := y)
    (j := w) (c := w) (g := g) left right rfl
  exact ⟨left, right, rigidity, rfl, rfl⟩

/-- Both spheres and the unsigned torus equation fit, but the alleged rim's
normalized plane 26/17 exceeds the common projection 4/3. -/
theorem orbital_false_rim_rejected :
    let i := fun a : Fin 3 => if a = 0 then 2 else 1
    let b := fun a : Fin 3 => if a = 0 then 16 else 5
    let x := fun a => i a + b a
    checkOrbitalCap 3 5 i = true ∧ checkOrbitalCap 17 26 b = true ∧
    orbitalSpread x = 288 ∧
    checkOrbitalSegment ⟨3,5,17,26⟩ x i b = false := by decide

structure OrbitalTick (m : Nat) where
  radius : Nat
  plane : Nat
  inventory : Fin m → ShareAmount

@[expose] def OrbitalTick.projection (t : OrbitalTick m) :=
  ((List.finRange m).map t.inventory).sum

@[expose] def OrbitalTick.interior (t : OrbitalTick m) : Bool :=
  checkOrbitalCap t.radius t.plane t.inventory && decide (t.projection < t.plane)

/-- An interior tick sees the same normalized position as every other
interior tick. Compare each boundary tick against this common projection,
since using only its class average can mask a crossing. -/
@[expose] def checkOrbitalStack (anchor : OrbitalTick m)
    (inside rims : List (OrbitalTick m)) (x : Fin m → ShareAmount) : Bool :=
  anchor.interior &&
  (inside.all fun t => t.interior &&
    decide (t.projection * anchor.radius = anchor.projection * t.radius ∧
      ∀ i, t.inventory i * anchor.radius = anchor.inventory i * t.radius)) &&
  (rims.all fun t =>
    checkOrbitalSegment ⟨anchor.radius,anchor.plane,t.radius,t.plane⟩
      (fun i => anchor.inventory i + t.inventory i) anchor.inventory t.inventory) &&
  decide (∀ i, x i = anchor.inventory i +
    ((inside ++ rims).map fun t => t.inventory i).sum)

/-- In particular the maximum normalized rim and minimum normalized
interior plane straddle the anchor. No constituent can change role. -/
theorem orbital_stack_separates_ticks {anchor : OrbitalTick m}
    {inside rims : List (OrbitalTick m)} {x : Fin m → ShareAmount}
    (ok : checkOrbitalStack anchor inside rims x = true) :
    (∀ t ∈ rims, t.plane * anchor.radius ≤ anchor.projection * t.radius) ∧
    (∀ t ∈ anchor :: inside, anchor.projection * t.radius < t.plane * anchor.radius) ∧
    (∀ i, x i = anchor.inventory i + ((inside ++ rims).map fun t => t.inventory i).sum) := by
  obtain ⟨h,bal⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨h,r⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨a,f⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨cap,s⟩ := Bool.and_eq_true_iff.mp a
  have pos := (of_decide_eq_true cap).1
  refine ⟨?_, ?_, of_decide_eq_true bal⟩
  · intro t ht
    exact (of_decide_eq_true (List.all_eq_true.mp r t ht)).2.2.1
  · intro t ht
    cases List.mem_cons.mp ht with
    | inl eq =>
      subst t
      exact Nat.mul_lt_mul_of_pos_right (of_decide_eq_true s) pos
    | inr mem =>
      obtain ⟨tc,eq⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp f t mem)
      rw [← (of_decide_eq_true eq).1]
      exact Nat.mul_lt_mul_of_pos_right (of_decide_eq_true (Bool.and_eq_true_iff.mp tc).2) pos

theorem orbital_stack_witness :
    let i := fun a : Fin 3 => if a = 0 then 2 else 1
    let a : OrbitalTick 3 := ⟨3,5,i⟩
    let b : OrbitalTick 3 := ⟨3,4,i⟩
    checkOrbitalStack a [a] [b] (fun j => i j + (i j + i j)) = true ∧
    b.plane * a.radius ≤ a.projection * b.radius := by
  intro i a b
  have valid : checkOrbitalStack a [a] [b] (fun j => i j + (i j + i j)) = true := by decide +revert
  exact ⟨valid, (orbital_stack_separates_ticks valid).1 b List.mem_cons_self⟩

/-- The executable rotation returns c / (c + 2b) share atoms per input
atom, independently of the denomination. Its strictly positive slippage
is exactly the amount of authorized plane headroom consumed. -/
theorem orbital_lot_exchange_rate {z : OrbitalIsolation m} {p : OrbitalLot}
    (fits : checkOrbitalLot z p = true) :
    p.output * (p.c + (p.b + p.b)) = p.input * p.c ∧
    p.input = p.output + p.scale * ((p.b + p.b) * (p.b + p.b)) ∧
    p.output < p.input ∧ p.input - p.output ≤ z.headroom := by
  obtain ⟨pos,_,_,bound,_⟩ := of_decide_eq_true fits
  have scale := Nat.pos_of_mul_pos_right pos
  have angle := Nat.pos_of_mul_pos_right (Nat.pos_of_mul_pos_left pos)
  have extra : 0 < p.slippage := Nat.mul_pos scale (Nat.mul_pos angle angle)
  refine ⟨?_,rfl,Nat.lt_add_of_pos_right extra, ?_⟩
  · rw [OrbitalLot.input, Nat.add_mul, Nat.mul_add p.output, OrbitalLot.output,
      OrbitalLot.slippage, Nat.mul_assoc p.scale _ (p.b+p.b), Nat.mul_assoc p.scale _ p.c,
      Nat.mul_assoc p.scale _ p.c, Nat.mul_right_comm (p.b+p.b) p.c (p.b+p.b)]
  · rw [OrbitalLot.input, Nat.add_sub_cancel_left]
    exact bound

theorem orbital_lot_exchange_witness :
    let p : OrbitalLot := ⟨1,2,1⟩
    p.output * 4 = p.input * 2 ∧ p.output < p.input := by
  have fit : checkOrbitalLot (m := 3) ⟨15,20,4,0,10,5⟩ ⟨1,2,1⟩ = true := by decide
  have rate := orbital_lot_exchange_rate fit
  exact ⟨rate.1,rate.2.2.1⟩

end Aurora.Protocol.DreggFiSpine
end
