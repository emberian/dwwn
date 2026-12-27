module

public import Aurora.Exec.KeccakGkr384.Boundary
public import Aurora.Exec.CircuitSigmaSound
import all Aurora.Exec.CircuitSigmaSound

/-!
# Opening a weighted sum of binary coefficient planes

Binary Jolt §§8.2–8.3, with 192 coefficients in the executable tower basis.
Projection commutes with binary addition, but the weights belong to the
extension field. Transposing the coefficient matrix moves each projection
onto a public weight. After the plane claims are fixed, one fresh scalar
reduces all 192 resulting checks to one linear claim on the packed table.
-/

set_option autoImplicit false
public section
namespace Aurora.Exec.KeccakGkr384
open Aurora.Exec.FieldsSoA
open Aurora.Exec.Scaled (W Tab)
open Aurora.Exec.PrivateWorkloads (ofBit isGf192Bit_ofBit)
open Aurora.Exec.Circuit384 (gf192_cancel Lin)

local notation "F" => gf192RingModel

/-- Evaluate each bit plane independently. The first component of each
pair is its public weight and the second is its committed field cell. -/
@[expose] def planes : List (W × W) → Nat → W
  | [], _ => (F).zero
  | (w,x)::xs, i => (F).add ((F).mul w (cellBit x i)) (planes xs i)

/-- Project the weight and leave the original cell intact. -/
@[expose] def linearPlane : List (W × W) → Nat → W
  | [], _ => (F).zero
  | (w,x)::xs, h => (F).add ((F).mul (cellBit w h) x) (linearPlane xs h)

@[expose] def transposeLimb (f : Nat → W) (h k : Nat) : UInt64 :=
  let b := fun i : Fin 64 => (limb (f (64*k+i.val)) (h/64)).toBitVec.getLsbD (h%64)
  ⟨(BitVec.ofBoolListLE (List.ofFn b)).cast (by simp)⟩

/-- Runtime transposition uses the little-endian word representation and
does not perform any extension-field multiplications. -/
@[expose] def bitTranspose (f : Nat → W) (h : Nat) : W :=
  ⟨transposeLimb f h 0, transposeLimb f h 1, transposeLimb f h 2⟩

private theorem readTransposeLimb (f : Nat → W) (h k : Nat) (hk : k < 3) :
    limb (bitTranspose f h) k = transposeLimb f h k := by
  have e : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases e with rfl | rfl | rfl <;> rfl

theorem bitTranspose_entry (f : Nat → W) (h i : Nat) (hi : i < 192) :
    cellBit (bitTranspose f h) i = cellBit (f i) h := by
  rw [cellBit, readTransposeLimb _ _ _ (by omega), transposeLimb]
  dsimp only
  rw [BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by rw [List.length_ofFn]; omega), List.getElem_ofFn, Option.getD_some]
  dsimp only
  rw [Nat.div_add_mod]
  rfl

theorem cellBit_ext {a b : W} (h : ∀ i < 192, cellBit a i = cellBit b i) : a = b :=
  ((packBits_iff (cellBit a) a).mpr (fun _ _ => rfl)).2.symm.trans
    ((packBits_iff (cellBit a) b).mpr h).2

private theorem bitAdd (x y : Bool) :
    ofBit (x ^^ y) = (F).add (ofBit x) (ofBit y) := by
  cases x <;> cases y <;> rfl

private theorem cellBit_add (a b : W) (i : Nat) :
    cellBit ((F).add a b) i = (F).add (cellBit a i) (cellBit b i) := by
  have e : limb ((F).add a b) (i/64) = limb a (i/64) ^^^ limb b (i/64) := by
    unfold limb
    split
    · rfl
    split <;> rfl
  rw [cellBit, e, UInt64.toBitVec_xor, BitVec.getLsbD_xor, bitAdd]
  rfl

private theorem cellBit_zero (i : Nat) : cellBit (F).zero i = (F).zero := by
  have e : limb (F).zero (i/64) = 0 := by
    unfold limb
    split
    · rfl
    split <;> rfl
  rw [cellBit, e]
  change ofBit ((0#64).getLsbD (i%64)) = (F).zero
  rw [BitVec.getLsbD_zero]
  rfl

private theorem bit_swap (w x : W) (i h : Nat) :
    cellBit ((F).mul w (cellBit x i)) h = cellBit ((F).mul (cellBit w h) x) i := by
  have binary (v : W) (j : Nat) : cellBit v j = (F).zero ∨ cellBit v j = (F).one :=
    isGf192Bit_ofBit _
  rcases binary x i with a | a <;> rcases binary w h with b | b <;>
    simp only [a, b, (F).mul_zero, (F).zero_mul, (F).mul_one, (F).one_mul, cellBit_zero]

theorem bitTranspose_planes (xs : List (W × W)) (h : Nat) (_hh : h < 192) :
    bitTranspose (planes xs) h = linearPlane xs h := by
  apply cellBit_ext
  intro i hi
  rw [bitTranspose_entry _ _ i hi]
  induction xs with
  | nil => rw [planes, linearPlane, cellBit_zero, cellBit_zero]
  | cons pair xs ih =>
    obtain ⟨w,x⟩ := pair
    rw [planes, linearPlane, cellBit_add, cellBit_add, bit_swap, ih]

/-- In particular the extensions supplied by the prover need not themselves
be binary. These equations characterize exactly the extensions of the bits. -/
theorem planes_iff (xs : List (W × W)) (f : Nat → W) :
    (∀ h < 192, bitTranspose f h = linearPlane xs h) ↔ ∀ i < 192, f i = planes xs i := by
  constructor
  · intro eq i hi
    apply cellBit_ext
    intro h hh
    rw [← bitTranspose_entry f h i hi, eq h hh, ← bitTranspose_planes xs h hh,
      bitTranspose_entry _ h i hi]
  · intro eq h hh
    rw [← bitTranspose_planes xs h hh]
    apply cellBit_ext
    intro i hi
    rw [bitTranspose_entry f h i hi, bitTranspose_entry _ h i hi, eq i hi]

/-! ## One extension-field challenge and one WHIR linear form -/

@[expose] def bridgeClaim (alpha : W) (f : Nat → W) : W :=
  horner F alpha (List.ofFn fun h : Fin 192 => bitTranspose f h.val)

@[expose] def bridgeWeight (alpha w : W) : W :=
  horner F alpha (List.ofFn fun h : Fin 192 => cellBit w h.val)

@[expose] def bridgeOpening (alpha : W) : List (W × W) → W
  | [] => (F).zero
  | (w,x)::xs => (F).add ((F).mul (bridgeWeight alpha w) x) (bridgeOpening alpha xs)

private theorem horner_zero (alpha : W) (n : Nat) :
    horner F alpha (List.ofFn fun _ : Fin n => (F).zero) = (F).zero := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.ofFn_succ, horner, ih, (F).mul_zero, (F).add_zero]

private theorem horner_step (alpha x : W) {n : Nat} (u v : Fin n → W) :
    horner F alpha (List.ofFn fun h => (F).add ((F).mul (u h) x) (v h)) =
      (F).add ((F).mul (horner F alpha (List.ofFn u)) x) (horner F alpha (List.ofFn v)) := by
  induction n with
  | zero => exact (((F).add_zero _).trans ((F).zero_mul x)).symm
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ (f := u), List.ofFn_succ (f := v),
      horner, horner, horner, ih (fun h => u h.succ) (fun h => v h.succ),
      (F).left_distrib, ← (F).mul_assoc, (F).right_distrib, (F).add_four_interchange]

private theorem bridgeOpening_eq (alpha : W) (xs : List (W × W)) :
    bridgeOpening alpha xs =
      horner F alpha (List.ofFn fun h : Fin 192 => linearPlane xs h.val) := by
  induction xs with
  | nil => exact (horner_zero alpha 192).symm
  | cons pair xs ih =>
    obtain ⟨w,x⟩ := pair
    rw [bridgeOpening, ih, bridgeWeight]
    exact (horner_step alpha x (fun h : Fin 192 => cellBit w h.val)
      (fun h => linearPlane xs h.val)).symm

theorem bridge_complete (alpha : W) (xs : List (W × W)) :
    bridgeClaim alpha (planes xs) = bridgeOpening alpha xs := by
  rw [bridgeClaim, bridgeOpening_eq]
  exact congrArg (horner F alpha) (congrArg List.ofFn (funext fun h : Fin 192 =>
    bitTranspose_planes xs h.val h.isLt))

/-- All entries of f and all input cells and weights are fixed before alpha. -/
@[expose] def BridgeFlip (xs : List (W × W)) (f : Nat → W) (alpha : W) : Prop :=
  (∃ i < 192, f i ≠ planes xs i) ∧ bridgeClaim alpha f = bridgeOpening alpha xs

theorem bridge_flip_le (xs : List (W × W)) (f : Nat → W) (coins : List W)
    (nd : coins.Nodup) (flip : ∀ alpha ∈ coins, BridgeFlip xs f alpha) :
    coins.length ≤ 191 := by
  apply Nat.le_of_not_lt
  intro many
  have eq := Circuit384.horner_many F gf192_cancel
    (List.ofFn fun h : Fin 192 => bitTranspose f h.val)
    (List.ofFn fun h : Fin 192 => linearPlane xs h.val) 191
    List.length_ofFn List.length_ofFn coins nd many
    (fun alpha ha => (flip alpha ha).2.trans (bridgeOpening_eq alpha xs))
  have truePlanes := (planes_iff xs f).mp (by
    intro h hh
    have e := congrArg (fun a : List W => a[h]?) eq
    rw [List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact hh),
      List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact hh), List.getElem_ofFn,
      List.getElem_ofFn, Option.some.injEq] at e
    exact e)
  obtain ⟨alpha,ha⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos
    (Nat.lt_trans (by decide : 0 < 191) many))
  obtain ⟨i,hi,bad⟩ := (flip alpha ha).1
  exact bad (truePlanes i hi)

/-- Each address is a cell of the packed Stage-0 table. Only public weights,
addresses and the challenge are needed to produce the verifier's linear form. -/
@[expose] def bridgeLin (m : Nat) (alpha : W) (ports : List (W × Nat)) : Lin :=
  ⟨(F).zero, ports.map fun p => (bridgeWeight alpha p.1, Lin.point m p.2)⟩

theorem bridgeLin_fits (m : Nat) (alpha : W) (ports : List (W × Nat)) :
    (bridgeLin m alpha ports).Fits m := by
  intro t ht
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp ht
  exact Lin.point_length _ _

theorem bridgeLin_eval (m : Nat) (alpha : W) (ports : List (W × Nat)) (t : Tab)
    (bounds : ∀ p ∈ ports, p.2 < 2^m) :
    (bridgeLin m alpha ports).eval t =
      bridgeOpening alpha (ports.map fun p => (p.1,t p.2)) := by
  change (F).add (F).zero (Scaled.total (ports.map fun p => (bridgeWeight alpha p.1, Lin.point m p.2)) t) = _
  rw [(F).zero_add]
  induction ports with
  | nil => rfl
  | cons p ps ih =>
    rw [List.map_cons, List.map_cons, Scaled.total, Lin.mle_point _ _ _ (bounds _ (.head _)),
      bridgeOpening, ih (fun q h => bounds q (.tail _ h))]
    rfl

end Aurora.Exec.KeccakGkr384
end
