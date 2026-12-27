module

public import Aurora.Proof.ProvableCircuit
public import Aurora.Exec.CircuitField

/-!
The low coordinates choose the permutation. The high eleven coordinates
choose a bit within a state. A sumcheck endpoint gives a new point on the
permutation cube and an arbitrary linear form on the bit cube. The latter
is the same for every permutation.
-/

set_option autoImplicit false
public section
namespace Aurora.Exec.KeccakGkr384
open Aurora.Prelude Aurora.Proof.MBP Aurora.Proof.JaggedLayout
open Aurora.Proof.ProvableCircuit Aurora.Exec.FieldsSoA

abbrev Cube (n : Nat) := Fin n → Bool
abbrev Point (n : Nat) := Fin n → GF192Word
abbrev Batch (p : Nat) := Cube p → KState

variable {p n : Nat} {α R : Type}

@[inline, expose] def instances (y : Fin (n+p) → α) : Fin p → α :=
  fun i => y ⟨i.val, by omega⟩

@[inline, expose] def positions (y : Fin (n+p) → α) : Fin n → α :=
  fun i => y ⟨p+i.val, by omega⟩

@[expose] def joinPoint (j : Fin p → α) (i : Fin n → α) : Fin (n+p) → α :=
  fun k => if h : k.val < p then j ⟨k.val,h⟩ else i ⟨k.val-p,by omega⟩

theorem instances_join (j : Fin p → α) (i : Fin n → α) :
    instances (joinPoint j i) = j := by
  funext k
  simp only [instances, joinPoint, dite_eq_left k.isLt]

theorem positions_join (j : Fin p → α) (i : Fin n → α) :
    positions (joinPoint j i) = i := by
  funext k
  simp only [positions, joinPoint, dite_eq_right (Nat.not_lt.mpr (Nat.le_add_right p k.val)),
    Nat.add_sub_cancel_left]

private theorem low_cons (b : α) (y : Fin (n+p) → α) :
    instances (p := p+1) (n := n) (consFin b y) = consFin b (instances y) := by
  funext ⟨k,h⟩
  cases k <;> rfl

private theorem high_cons (b : α) (y : Fin (n+p) → α) :
    positions (p := p+1) (n := n) (consFin b y) = positions (p := p) (n := n) y := by
  funext k
  change consFin b y ⟨p+1+k.val,_⟩ = y ⟨p+k.val,_⟩
  simp only [show p+1+k.val = (p+k.val)+1 by omega]
  rfl

variable (C : CommRingModel R)

theorem split_basis (r : Fin (n+p) → R) (y : Cube (n+p)) :
    eqBasis C r y =
      C.mul (eqBasis C (instances r : Fin p → R) (instances (n := n) y))
        (eqBasis C (positions (p := p) r) (positions (p := p) y)) := by
  induction p with
  | zero =>
    change eqBasis C r y = C.mul C.one (eqBasis C (positions (p := 0) r) (positions (p := 0) y))
    rw [C.one_mul]
    have high {β : Type} (a : Fin (n+0) → β) : positions (p := 0) a = a := by
      funext i
      simp only [positions, Nat.zero_add]
      rfl
    rw [high, high]
  | succ p ih =>
    have step {m : Nat} (a : Fin (m+1) → R) (b : Cube (m+1)) :
        eqBasis C a b = C.mul (C.eq1 (headFin a) (headFin b))
          (eqBasis C (tailFin a) (tailFin b)) := rfl
    rw [step (m := n+p), ih, step (m := p), C.mul_assoc]
    have h {β : Type} (a : Fin (n+(p+1)) → β) :
        positions (p := p+1) (n := n) a = positions (p := p) (n := n) (tailFin a) := by
      rw [← high_cons (p := p) (n := n) (headFin a) (tailFin a), consFin_eta]
    rw [h r, h y]
    rfl

theorem cube_blocks (f : Cube p → Cube n → R) :
    cubeSum1 C (fun y : Cube (n+p) => f (instances (n := n) y) (positions (p := p) y)) =
      cubeSum1 C (fun j => cubeSum1 C (f j)) := by
  induction p with
  | zero =>
    change _ = cubeSum1 C (f emptyFinVec)
    apply congrArg (cubeSum1 C)
    funext y
    have h : positions (p := 0) y = y := by
      funext i
      simp only [positions, Nat.zero_add]
      rfl
    have l : instances (p := 0) (n := n) y = emptyFinVec := funext fun i => i.elim0
    rw [h,l]
  | succ p ih =>
    have step {m : Nat} (g : Cube (m+1) → R) :
        cubeSum1 C g = C.add (cubeSum1 C (fun y => g (consFin false y)))
          (cubeSum1 C (fun y => g (consFin true y))) := rfl
    rw [step (m := n+p), step (m := p)]
    simp only [low_cons, high_cons]
    rw [ih (fun j => f (consFin false j)), ih (fun j => f (consFin true j))]

theorem cube_const (r : Fin n → R) (c : R) :
    cubeSum1 C (fun y => C.mul (eqBasis C r y) c) = c := by
  induction n with
  | zero => exact C.one_mul _
  | succ n ih =>
    have side (b : Bool) :
        cubeSum1 C (fun y => C.mul (eqBasis C r (consFin b y)) c) =
          C.mul (C.eq1 (headFin r) b) c := by
      change cubeSum1 C (fun y => C.mul (C.mul (C.eq1 (headFin r) b)
        (eqBasis C (tailFin r) y)) c) = _
      simp only [C.mul_assoc]
      rw [← mul_cubeSum1, ih]
    rw [cubeSum1, side, side, ← C.right_distrib, C.eq1_sum_bool, C.one_mul]

theorem mle_blocks (r : Fin (n+p) → R) (f : Cube p → Cube n → R) :
    mle C (fun y : Cube (n+p) => f (instances (n := n) y) (positions (p := p) y)) r =
      cubeSum1 C (fun j => C.mul (eqBasis C (instances (n := n) r) j)
        (mle C (f j) (positions (p := p) r))) := by
  rw [mle_eq_cubeSum1]
  simp only [split_basis (n := n) (p := p), C.mul_assoc, mle_eq_cubeSum1, mul_cubeSum1]
  exact cube_blocks C (fun j i => C.mul (eqBasis C (instances (n := n) r) j)
    (C.mul (eqBasis C (positions (p := p) r) i) (f j i)))

/-- Separate the verifier's public weight evaluation. Only the position
table needs a dense MLE, even for a large batch. -/
theorem weight_mle (r : Fin (n+p) → R) (q : Fin p → R) (w : Cube n → R) :
    mle C (fun y : Cube (n+p) =>
      C.mul (eqBasis C q (instances (n := n) y)) (w (positions (p := p) y))) r =
      C.mul (eqAt C q (instances (n := n) r)) (mle C w (positions (p := p) r)) := by
  rw [mle_blocks C r (fun j i => C.mul (eqBasis C q j) (w i)), ← eqAt_exact,
    mle_eq_cubeSum1 C (eqBasis C q), C.mul_comm, mul_cubeSum1]
  apply congrArg (cubeSum1 C)
  funext j
  rw [C.mul_comm _ (C.mul _ _), C.mul_assoc, mle_eq_cubeSum1, mle_eq_cubeSum1,
    mul_cubeSum1 C (eqBasis C q j)]
  apply congrArg (C.mul _)
  apply congrArg (cubeSum1 C)
  funext i
  rw [← C.mul_assoc, C.mul_comm (eqBasis C _ i), C.mul_assoc]

end Aurora.Exec.KeccakGkr384
end
