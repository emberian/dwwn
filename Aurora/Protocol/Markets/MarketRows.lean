module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Exec.PrivateWorkloads

/-!
# Exact integer markets over binary rank-one constraints

The public encoder lays out operand, result and slack bits from the typed
statement. The private array contains carries. A width schedule alone fixes
all rows. No field addition is interpreted as addition of packed integers.
-/

set_option autoImplicit false

@[expose] public section
namespace Aurora.Protocol.Markets.MarketRows

open Aurora.Proof.ProvableCircuit Aurora.Exec.FieldsSoA Aurora.Exec.PrivateWorkloads

structure Eqn where
  x : Nat
  y : Nat
  z : Nat
  deriving DecidableEq, Repr

def Eqn.check (e : Eqn) : Bool := decide (e.x + e.y = e.z)

def check (es : List Eqn) : Bool := es.all Eqn.check

@[simp] theorem check_append (a b : List Eqn) : check (a ++ b) = (check a && check b) :=
  by simp only [check, List.all_append]

def addN (x y z : Nat) : List Eqn := [⟨x, y, z⟩]
def eqN (x y : Nat) : List Eqn := addN x 0 y
def leN (x y : Nat) : List Eqn := addN x (y - x) y

/-- Move negative parts across the equation before encoding the unsigned legs. -/
def addZ (x y z : Int) : List Eqn :=
  if 0 ≤ x then
    if 0 ≤ y then addN x.toNat y.toNat z.toNat ++ eqN (-z).toNat 0
    else if 0 ≤ z then addN z.toNat (-y).toNat x.toNat
    else addN x.toNat (-z).toNat (-y).toNat
  else
    if y ≤ 0 then addN (-x).toNat (-y).toNat (-z).toNat ++ eqN z.toNat 0
    else if 0 ≤ z then addN z.toNat (-x).toNat y.toNat
    else addN y.toNat (-z).toNat (-x).toNat

def eqZ (x y : Int) : List Eqn := addN x.toNat (-y).toNat (y.toNat + (-x).toNat)
def leZ (x y : Int) : List Eqn := leN (x.toNat + (-y).toNat) (y.toNat + (-x).toNat)

@[simp] theorem check_addN (x y z : Nat) : check (addN x y z) = decide (x + y = z) := by
  simp only [check, addN, Eqn.check, List.all_cons, List.all_nil, Bool.and_true]

@[simp] theorem check_eqN (x y : Nat) : check (eqN x y) = decide (x = y) := by
  rw [eqN, check_addN, Nat.add_zero]

@[simp] theorem check_leN (x y : Nat) : check (leN x y) = decide (x ≤ y) := by
  rw [leN, check_addN, decide_eq_decide]
  omega

@[simp] theorem check_addZ (x y z : Int) : check (addZ x y z) = decide (x + y = z) := by
  apply Bool.eq_iff_iff.mpr
  unfold addZ
  split <;> split
  · simp only [check_append, check_addN, check_eqN, Bool.and_eq_true, decide_eq_true_eq]
    omega
  · split <;> simp only [check_addN, decide_eq_true_eq] <;> omega
  · simp only [check_append, check_addN, check_eqN, Bool.and_eq_true, decide_eq_true_eq]
    omega
  · split <;> simp only [check_addN, decide_eq_true_eq] <;> omega

@[simp] theorem check_eqZ (x y : Int) : check (eqZ x y) = decide (x = y) := by
  rw [eqZ, check_addN, decide_eq_decide]
  omega

@[simp] theorem check_leZ (x y : Int) : check (leZ x y) = decide (x ≤ y) := by
  rw [leZ, check_leN, decide_eq_decide]
  omega

/-- Public double-and-add trace. Every doubling and every selected addend
is checked as an exact addition, including the final equality to the claim. -/
def mulN (x y z : Nat) : List Eqn :=
  if y = 0 then eqN 0 z else
    let h := x * (y / 2)
    ⟨h, h, h + h⟩ :: ⟨h + h, if y % 2 = 1 then x else 0, z⟩ :: mulN x (y / 2) h
termination_by y
decreasing_by omega

def mulLeN (x y z : Nat) : List Eqn := mulN x y (x*y) ++ leN (x*y) z

private theorem mul_step (x y : Nat) :
    x * (y / 2) + x * (y / 2) + (if y % 2 = 1 then x else 0) = x * y := by
  have h := congrArg (x * ·) (Nat.div_add_mod y 2)
  rw [Nat.mul_add, Nat.mul_left_comm x 2, Nat.two_mul] at h
  rcases (show y % 2 = 0 ∨ y % 2 = 1 by omega) with he | he <;>
    simpa only [he, Nat.mul_zero, Nat.mul_one, Nat.zero_ne_one, ↓reduceIte] using h

@[simp] theorem check_mulN (x y z : Nat) : check (mulN x y z) = decide (x * y = z) := by
  induction y using Nat.strongRecOn generalizing z with
  | ind y ih =>
    rw [mulN]
    split
    · next h => subst y; rw [check_eqN, Nat.mul_zero]
    · next h =>
      have recOk := ih (y/2) (by omega) (x * (y / 2))
      let q := x * (y / 2)
      change check (addN q q (q+q) ++
        (addN (q+q) (if y%2 = 1 then x else 0) z ++ mulN x (y/2) q)) = _
      rw [check_append, check_append, recOk, check_addN, check_addN, mul_step]
      simp

@[simp] theorem check_mulLeN (x y z : Nat) : check (mulLeN x y z) = decide (x * y ≤ z) := by
  simp only [mulLeN, check_append, check_mulN, check_leN, decide_true, Bool.true_and]

/-- The magnitude is a double-and-add proof. The separate sign equation
also checks the zero case, where a choice of sign would be ambiguous. -/
def mulZ (x y z : Int) : List Eqn :=
  mulN x.natAbs y.natAbs z.natAbs ++ eqZ (x.sign * y.sign) z.sign

@[simp] theorem check_mulZ (x y z : Int) : check (mulZ x y z) = decide (x * y = z) := by
  apply Bool.eq_iff_iff.mpr
  simp only [mulZ, check_append, check_mulN, check_eqZ, Bool.and_eq_true, decide_eq_true_eq,
    ← Int.natAbs_mul, ← Int.sign_mul]
  constructor
  · rintro ⟨ha, hs⟩
    exact (Int.sign_mul_natAbs (x*y)).symm.trans (by rw [hs, ha, Int.sign_mul_natAbs])
  · rintro rfl
    exact ⟨rfl, rfl⟩

@[simp] theorem check_flatMap {α : Type} (xs : List α) (f : α → List Eqn) :
    check (xs.flatMap f) = xs.all (fun x => check (f x)) := by
  simp only [check, List.all_flatMap]

/-! Each public triple has three equally wide banks, least significant bit
first. The final zero-carry row excludes overflow. -/

def Eqn.width (e : Eqn) : Nat := (e.x + e.y + e.z).log2 + 1

def digits (k n : Nat) : List W := (natBitsArray k n).toList

def Eqn.inputs (e : Eqn) : List W :=
  digits e.width e.x ++ (digits e.width e.y ++ digits e.width e.z)

def Eqn.carries (e : Eqn) : List W := (rippleCarriesArray e.width e.x e.y).toList

def bank (p j : Nat) := affInput (p + j)

def block (k p c : Nat) : List (GateRow W) :=
  rippleRows k (bank p) (bank (p+k)) c ++
  zeroRow (rippleCarryAff c k) ::
  (List.range k).map (fun j =>
    eqRow (rippleSumAff (bank p) (bank (p+k)) c j) (bank (p+k+k) j))

def rows : List Nat → Nat → Nat → List (GateRow W)
  | [], _, _ => []
  | k :: ks, p, c => block k p c ++ rows ks (p+k+k+k) (c+k)

def pub (es : List Eqn) : Array W := (es.flatMap Eqn.inputs).toArray
def priv (es : List Eqn) : Array W := (es.flatMap Eqn.carries).toArray

def compile (es : List Eqn) : ProvableCircuit W :=
  ⟨rows (es.map Eqn.width) 0 0, (es.flatMap Eqn.inputs).length⟩

theorem compile_width (es : List Eqn) : (compile es).numInputs = (pub es).size := by
  simp only [compile, pub, List.size_toArray]

private def Reads (a : Array W) (p : Nat) (xs : List W) : Prop :=
  ∀ j < xs.length, a[p+j]? = xs[j]?

private theorem Reads.full (xs : List W) : Reads xs.toArray 0 xs := by
  intro j _
  rw [Nat.zero_add, List.getElem?_toArray]

private theorem Reads.split {a : Array W} {p : Nat} {xs ys : List W}
    (h : Reads a p (xs ++ ys)) : Reads a p xs ∧ Reads a (p+xs.length) ys := by
  constructor
  · intro j hj
    rw [h j (by rw [List.length_append]; omega), List.getElem?_append_left hj]
  · intro j hj
    rw [Nat.add_assoc, h (xs.length+j) (by rw [List.length_append]; omega),
      List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]

private theorem digits_length (k n : Nat) : (digits k n).length = k := by
  simp [digits, natBitsArray]

private theorem carries_length (e : Eqn) : e.carries.length = e.width := by
  simp [Eqn.carries, rippleCarriesArray]

private theorem Reads.digit {a : Array W} {p k n : Nat} (h : Reads a p (digits k n))
    (w : Array W) (j : Nat) (hj : j < k) :
    evalAff (bank p j) a w = ofBit (natBit n j == 1) := by
  rw [bank, evalAff_input, h j (by rwa [digits_length])]
  simp [digits, natBitsArray, hj]

private theorem Reads.carry {w : Array W} {c : Nat} {e : Eqn} (h : Reads w c e.carries)
    (j : Nat) (hj : j < e.width) :
    w[c+j]?.getD gf192Zero =
    ofBit (decide (e.x % 2 ^ (j + 1) + e.y % 2 ^ (j + 1) ≥ 2 ^ (j + 1))) := by
  rw [h j (by rwa [carries_length])]
  simp [Eqn.carries, rippleCarriesArray, hj]

private theorem Reads.value {a : Array W} {p k n : Nat} (h : Reads a p (digits k n))
    (w : Array W) (bound : n < 2 ^ k) :
    (∀ j < k, IsGf192Bit (evalAff (bank p j) a w)) ∧ bitsEvalNat k (bank p) a w = n := by
  refine ⟨fun j hj => by rw [h.digit w j hj]; exact isGf192Bit_ofBit _, ?_⟩
  refine (bitsEvalNat_congr (b₂ := constBitAff n) ?_).trans
    (bitsEvalNat_constBitAff k n bound a w).2
  intro j hj
  rw [h.digit w j hj]
  unfold constBitAff ofBit
  split <;> rfl

/-- Two Boolean banks with the same exact integer agree bit for bit. -/
private theorem bank_inj (a w : Array W) (u v : Nat → SparseAffine W) (k : Nat)
    (hu : ∀ j < k, IsGf192Bit (evalAff (u j) a w))
    (hv : ∀ j < k, IsGf192Bit (evalAff (v j) a w))
    (he : bitsEvalNat k u a w = bitsEvalNat k v a w) :
    ∀ j < k, evalAff (u j) a w = evalAff (v j) a w := by
  induction k with
  | zero => intro j hj; omega
  | succ k ih =>
    rw [bitsEvalNat, bitsEvalNat] at he
    have top : evalAff (u k) a w = evalAff (v k) a w := by
      have d := congrArg (fun n => n / 2 ^ k) he
      simp only [Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide : 0 < 2)),
        Nat.div_eq_of_lt (bitsEvalNat_lt k u a w), Nat.div_eq_of_lt (bitsEvalNat_lt k v a w),
        Nat.zero_add] at d
      rcases hu k (Nat.lt_succ_self k) with h | h <;>
        rcases hv k (Nat.lt_succ_self k) with f | f <;> rw [h, f] at d ⊢
      all_goals
        have zero : gf192BitNat gf192Zero = 0 := gf192BitNat_ofBit false
        have one : gf192BitNat gf192One = 1 := gf192BitNat_ofBit true
        rw [zero, one] at d
        contradiction
    rw [top] at he
    intro j hj
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with lt | rfl
    · exact ih (fun i hi => hu i (Nat.lt_succ_of_lt hi))
        (fun i hi => hv i (Nat.lt_succ_of_lt hi)) (Nat.add_right_cancel he) j lt
    · exact top

private theorem block_spec (e : Eqn) (a w : Array W) (p c : Nat) (hp : Reads a p e.inputs) :
    ((∀ g ∈ block e.width p c, rowHolds g a w) → e.check = true) ∧
    (Reads w c e.carries → e.check = true → ∀ g ∈ block e.width p c, rowHolds g a w) := by
  have bound : e.x + e.y + e.z < 2 ^ e.width := Nat.lt_log2_self
  have hx : e.x < 2 ^ e.width := by omega
  have hy : e.y < 2 ^ e.width := by omega
  have hz : e.z < 2 ^ e.width := by omega
  unfold Eqn.inputs at hp
  obtain ⟨ux, rest⟩ := hp.split
  rw [digits_length] at rest
  obtain ⟨uy, uz⟩ := rest.split
  rw [digits_length] at uz
  obtain ⟨bx,vx⟩ := ux.value w hx
  obtain ⟨by',vy⟩ := uy.value w hy
  obtain ⟨bz,vz⟩ := uz.value w hz
  simp only [block, List.forall_mem_append, List.forall_mem_cons, List.forall_mem_map,
    List.mem_range, eqRow_iff, zeroRow_iff, Eqn.check, decide_eq_true_eq]
  constructor
  · rintro ⟨gates, last, sums⟩
    have h := (rippleRows_sound _ _ _ _ _ _ gates bx by').2.2
    have zero : gf192BitNat gf192Zero = 0 := gf192BitNat_ofBit false
    rw [vx, vy, bitsEvalNat_congr sums, vz, last, zero, Nat.mul_zero, Nat.add_zero] at h
    exact h
  · intro carries ok
    have gates := rippleStepRow_complete_of_vals e.width (bank p) (bank (p+e.width)) c a w
      e.x e.y (ux.digit w) (uy.digit w) carries.carry
    have last : evalAff (rippleCarryAff c e.width) a w = gf192Zero := by
      let j := (e.x + e.y + e.z).log2
      change evalAff (rippleCarryAff c (j+1)) a w = _
      rw [rippleCarryAff, evalAff_wire, carries.carry j (Nat.lt_succ_self _)]
      change ofBit (decide (e.x % 2 ^ e.width + e.y % 2 ^ e.width ≥ 2 ^ e.width)) = _
      rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy, decide_eq_false (by omega)]
      rfl
    obtain ⟨_, bs, hs⟩ := rippleRows_sound _ _ _ _ _ _ gates bx by'
    have zero : gf192BitNat gf192Zero = 0 := gf192BitNat_ofBit false
    rw [vx, vy, last, zero, Nat.mul_zero, Nat.add_zero] at hs
    exact ⟨gates, last, bank_inj a w _ _ _ bs bz (hs.symm.trans (ok.trans vz.symm))⟩

private theorem rows_spec (es : List Eqn) (a w : Array W) (p c : Nat)
    (hp : Reads a p (es.flatMap Eqn.inputs)) :
    ((∀ g ∈ rows (es.map Eqn.width) p c, rowHolds g a w) → check es = true) ∧
    (Reads w c (es.flatMap Eqn.carries) → check es = true →
      ∀ g ∈ rows (es.map Eqn.width) p c, rowHolds g a w) := by
  induction es generalizing p c with
  | nil => simp [rows, check]
  | cons e es ih =>
    rw [List.flatMap_cons] at hp
    obtain ⟨head, tail⟩ := hp.split
    simp only [Eqn.inputs, List.length_append, digits_length, ← Nat.add_assoc] at tail
    obtain ⟨sound, complete⟩ := block_spec e a w p c head
    obtain ⟨soundTail, completeTail⟩ := ih (p+e.width+e.width+e.width) (c+e.width) tail
    simp only [List.map_cons, rows, List.forall_mem_append, List.flatMap_cons, check,
      List.all_cons, Bool.and_eq_true]
    constructor
    · exact fun h => ⟨sound h.1, soundTail h.2⟩
    · intro hc ok
      obtain ⟨left, right⟩ := hc.split
      rw [carries_length] at right
      exact ⟨complete left ok.1, completeTail right ok.2⟩

/-- Arbitrary private field elements, including missing and surplus wires,
cannot turn a false arithmetic statement into a satisfying instance. -/
theorem compile_sound (es : List Eqn) (w : Array W)
    (h : (compile es).evalClear gf192RingModel (pub es) w = true) : check es = true := by
  rw [ProvableCircuit.evalClear_iff_rows] at h
  exact (rows_spec es (pub es) w 0 0 (Reads.full _)).1 h

theorem compile_iff (es : List Eqn) :
    (compile es).evalClear gf192RingModel (pub es) (priv es) = true ↔ check es = true := by
  refine ⟨compile_sound es _, fun ok => ?_⟩
  rw [ProvableCircuit.evalClear_iff_rows]
  exact (rows_spec es (pub es) (priv es) 0 0 (Reads.full _)).2 (Reads.full _) ok

theorem compile_exists_iff (es : List Eqn) :
    (∃ w, (compile es).evalClear gf192RingModel (pub es) w = true) ↔ check es = true :=
  ⟨fun ⟨w,hw⟩ => compile_sound es w hw, fun ok => ⟨priv es, (compile_iff es).mpr ok⟩⟩

/-! ## What fixes the circuit

The rows read only the width schedule; the values enter through the public array alone. So a
verifier that knows the schedule knows the circuit, and at a fixed schedule the public array
determines every equation. -/

private theorem inputs_length (e : Eqn) : e.inputs.length = 3 * e.width := by
  simp only [Eqn.inputs, List.length_append, digits_length]
  omega

private theorem flatMap_inputs_length (es : List Eqn) :
    (es.flatMap Eqn.inputs).length = ((es.map Eqn.width).map (3 * ·)).sum := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [List.flatMap_cons, List.length_append, inputs_length, ih, List.map_cons,
      List.sum_cons]

/-- Equations with the same width schedule compile to the same circuit, whatever their values. -/
theorem compile_eq_of_widths {es es' : List Eqn} (widths : es.map Eqn.width = es'.map Eqn.width) :
    compile es = compile es' := by
  simp only [compile, flatMap_inputs_length, widths]

/-- Soundness against a circuit built from any equations with the right width schedule: the
public array of `es` is the only place the values enter. -/
theorem compile_sound_of_widths (es es' : List Eqn) (widths : es'.map Eqn.width = es.map Eqn.width)
    (w : Array W) (h : (compile es').evalClear gf192RingModel (pub es) w = true) :
    check es = true :=
  compile_sound es w (compile_eq_of_widths widths ▸ h)

/-- A value below `2 ^ k` is recovered from its `k` public digits. -/
private theorem digits_inj {k n n' : Nat} (hn : n < 2 ^ k) (hn' : n' < 2 ^ k)
    (h : digits k n = digits k n') : n = n' := by
  have v := ((Reads.full (digits k n)).value #[] hn).2
  have v' := ((Reads.full (digits k n')).value #[] hn').2
  rw [h] at v
  exact v.symm.trans v'

private theorem eqn_bounds (e : Eqn) : e.x < 2 ^ e.width ∧ e.y < 2 ^ e.width ∧ e.z < 2 ^ e.width := by
  have bound : e.x + e.y + e.z < 2 ^ e.width := Nat.lt_log2_self
  omega

private theorem inputs_inj {e e' : Eqn} (widths : e.width = e'.width)
    (h : e.inputs = e'.inputs) : e = e' := by
  obtain ⟨bx, by_, bz⟩ := eqn_bounds e
  obtain ⟨bx', by', bz'⟩ := eqn_bounds e'
  rw [← widths] at bx' by' bz'
  unfold Eqn.inputs at h
  rw [← widths] at h
  obtain ⟨hx, h⟩ := List.append_inj h (by rw [digits_length, digits_length])
  obtain ⟨hy, hz⟩ := List.append_inj h (by rw [digits_length, digits_length])
  have hx := digits_inj bx bx' hx
  have hy := digits_inj by_ by' hy
  have hz := digits_inj bz bz' hz
  cases e
  cases e'
  dsimp only at hx hy hz
  rw [hx, hy, hz]

/-- At a fixed width schedule the public array determines every equation. -/
theorem pub_inj {es es' : List Eqn} (widths : es.map Eqn.width = es'.map Eqn.width)
    (h : pub es = pub es') : es = es' := by
  have flat : es.flatMap Eqn.inputs = es'.flatMap Eqn.inputs := by
    simpa [pub] using congrArg Array.toList h
  clear h
  induction es generalizing es' with
  | nil => cases es' with
    | nil => rfl
    | cons _ _ => simp at widths
  | cons e es ih => cases es' with
    | nil => simp at widths
    | cons e' es' =>
      simp only [List.map_cons, List.cons.injEq] at widths
      simp only [List.flatMap_cons] at flat
      obtain ⟨head, tail⟩ :=
        List.append_inj flat (by rw [inputs_length, inputs_length, widths.1])
      rw [inputs_inj widths.1 head, ih widths.2 tail]

/-- A signed mint at the unsigned boundary, with a one-unit shortfall in
the second book. The second claim is impossible for every carry tape. -/
theorem wide_mint_witness :
    let good := addZ (2^64) (-1) (2^64 - 1) ++ mulLeN (2^64) 3 (3*2^64)
    let bad := mulLeN (2^64) 3 (3*2^64-1)
    (compile good).evalClear gf192RingModel (pub good) (priv good) = true ∧
      ¬ ∃ w, (compile bad).evalClear gf192RingModel (pub bad) w = true := by
  intro good bad
  rw [compile_iff, compile_exists_iff]
  simp only [good, bad, check_append, check_addZ, check_mulLeN]
  decide

end Aurora.Protocol.Markets.MarketRows
end
