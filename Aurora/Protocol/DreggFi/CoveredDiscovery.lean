module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Protocol.DreggFi.DarkVenues
public import Aurora.Proof.PresSquares.Receiver
import all Aurora.Prelude.Basic

set_option autoImplicit false
set_option backward.match.sparseCases false

public section

namespace Aurora.Protocol.DreggFiSpine

open Aurora.Prelude
open Aurora.Protocol.CustodyAndDreggFi
open Aurora.Proof.LatticeBackends
open Aurora.Proof.MBP

/-!
# Covered depth-zero discovery

One polynomial packs d signed excess demands in ascending price order.
A public sample is (a, <s,a> + e) over (ℤ/q)[X]/(X^d+1). A trader selects
a fresh subset of public samples and adds a scaled curve to the body.
The evaluator sees only modular ciphertexts. It needs neither a key nor a
multiplication oracle. Decryption below specifies the combined committee
operation. Sampling, threshold sharing, authentication and zero-knowledge
realization of the admission relation are outside this correctness theorem.
-/
namespace Discovery

abbrev ModuleVec (κ d : Nat) := Fin κ → NegacyclicElem d

structure Cipher (κ d : Nat) where
  mask : ModuleVec κ d
  body : NegacyclicElem d

structure Params where
  modulus : Nat
  scale : Nat
  capacity : Nat
  maxDemand : Nat
  samples : Nat
  maxError : Nat

structure Order (r d : Nat) where
  curve : NegacyclicElem d
  coins : List (Fin r)

variable {κ d r m : Nat}

@[expose] def dot (s a : ModuleVec κ d) : NegacyclicElem d :=
  rawSis (⟨fun _ => s⟩ : ModuleSisMatrix 1 κ d) a 0

@[expose] def publicKey (p : Params) (s : ModuleVec κ d)
    (a : Fin r → ModuleVec κ d) (e : Fin r → NegacyclicElem d) (j : Fin r) :
    Cipher κ d :=
  ⟨a j, fun t => (dot s (a j) t + e j t) % p.modulus⟩

@[expose] def add (p : Params) (x y : Cipher κ d) : Cipher κ d :=
  ⟨fun j t => (x.mask j t + y.mask j t) % p.modulus,
   fun t => (x.body t + y.body t) % p.modulus⟩

@[expose] def total (p : Params) (xs : List (Cipher κ d)) : Cipher κ d :=
  xs.foldr (add p) ⟨fun _ _ => 0, fun _ => 0⟩

@[expose] def encrypt (p : Params) (key : Fin r → Cipher κ d) (w : Order r d) :
    Cipher κ d :=
  let c := total p (w.coins.map key)
  ⟨c.mask, fun t => (w.curve t * p.scale + c.body t) % p.modulus⟩

@[expose] def phase (p : Params) (s : ModuleVec κ d) (x : Cipher κ d) (t : Fin d) :=
  (x.body t - dot s x.mask t) % p.modulus

private theorem sum_mod (q : Int) : {n : Nat} → (u v : Fin n → Int) →
    (∀ i, u i % q = v i % q) →
    finSum intRingModel u % q = finSum intRingModel v % q
  | 0, _, _, _ => rfl
  | n + 1, u, v, h => by
    let i : Fin (n+1) := ⟨0, Nat.zero_lt_succ n⟩
    change (u i + finSum intRingModel (tailFin u)) % q =
      (v i + finSum intRingModel (tailFin v)) % q
    rw [Int.add_emod, h i, sum_mod q (tailFin u) (tailFin v) (fun j => h j.succ),
      ← Int.add_emod]

private theorem mul_mod (a b q : Int) : (a * (b % q)) % q = a * b % q := by
  rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]

private theorem dot_mod (s a : ModuleVec κ d) (q : Int) (t : Fin d) :
    dot s (fun j i => a j i % q) t % q = dot s a t % q := by
  unfold dot rawSis
  apply sum_mod
  intro j
  unfold negacyclicMul
  apply sum_mod
  intro i
  split
  · exact mul_mod _ _ _
  · rw [← Int.neg_mul, ← Int.neg_mul]
    exact mul_mod _ _ _

private theorem dot_add (s a b : ModuleVec κ d) (t : Fin d) :
    dot s (vecAdd a b) t = dot s a t + dot s b t := by
  have h : vecSub (vecAdd a b) b = a :=
    funext fun j => funext fun k => Int.add_sub_cancel _ _
  exact Int.sub_eq_iff_eq_add.mp ((rawSis_vecSub
    (⟨fun _ => s⟩ : ModuleSisMatrix 1 κ d) _ b 0 t).symm.trans
    (congrArg (fun z => dot s z t) h))

private theorem interchange (a b c d : Int) : a + b + (c + d) = a + c + (b + d) :=
  intRingModel.add_four_interchange a c b d

theorem phase_add (p : Params) (s : ModuleVec κ d) (x y : Cipher κ d) (t : Fin d) :
    phase p s (add p x y) t = (phase p s x t + phase p s y t) % p.modulus := by
  change ((x.body t + y.body t) % (p.modulus : Int) -
    dot s (fun j i => vecAdd x.mask y.mask j i % (p.modulus : Int)) t) %
      (p.modulus : Int) = _
  rw [Int.sub_emod, dot_mod, dot_add, Int.emod_emod, ← Int.sub_emod]
  unfold phase
  rw [← Int.add_emod, Int.sub_eq_add_neg, Int.neg_add, interchange]
  rfl

private theorem phase_total {α : Type} (p : Params) (s : ModuleVec κ d) (t : Fin d)
    (enc : α → Cipher κ d) (z : α → Int)
    (localPhase : ∀ w, phase p s (enc w) t = z w % p.modulus) (ws : List α) :
    phase p s (total p (ws.map enc)) t = (ws.map z).sum % p.modulus := by
  induction ws with
  | nil =>
    let v : ModuleVec κ d := fun _ _ => 0
    have h : vecSub v v = v := funext fun _ => funext fun _ => Int.sub_self 0
    have hz := rawSis_vecSub (⟨fun _ => s⟩ : ModuleSisMatrix 1 κ d) v v 0 t
    rw [h, Int.sub_self] at hz
    change ((0 : Int) - dot s v t) % (p.modulus : Int) = 0 % (p.modulus : Int)
    rw [show dot s v t = 0 from hz, Int.sub_self]
  | cons w ws ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons]
    change phase p s (add p (enc w) (total p (ws.map enc))) t = _
    rw [phase_add, localPhase, ih, ← Int.add_emod]

@[expose] def noise (e : Fin r → NegacyclicElem d) (w : Order r d) (t : Fin d) :=
  (w.coins.map fun j => e j t).sum

theorem phase_encrypt (p : Params) (s : ModuleVec κ d)
    (a : Fin r → ModuleVec κ d) (e : Fin r → NegacyclicElem d) (w : Order r d)
    (t : Fin d) :
    phase p s (encrypt p (publicKey p s a e) w) t =
      (w.curve t * p.scale + noise e w t) % p.modulus := by
  have point (j : Fin r) :
      phase p s (publicKey p s a e j) t = e j t % p.modulus := by
    unfold phase publicKey
    dsimp only
    rw [Int.emod_sub_emod, Int.add_comm, Int.add_sub_cancel]
  have agg := phase_total p s t (publicKey p s a e) (fun j => e j t) point w.coins
  unfold phase at agg
  unfold encrypt phase noise
  dsimp only
  rw [Int.emod_sub_emod, Int.add_sub_assoc, ← Int.add_emod_emod,
    agg, Int.add_emod_emod]

@[expose] def demand (ws : List (Order r d)) (t : Fin d) :=
  (ws.map fun w => w.curve t).sum

@[expose] def residual (e : Fin r → NegacyclicElem d) (ws : List (Order r d)) (t : Fin d) :=
  (ws.map fun w => noise e w t).sum

theorem phase_aggregate (p : Params) (s : ModuleVec κ d)
    (a : Fin r → ModuleVec κ d) (e : Fin r → NegacyclicElem d)
    (ws : List (Order r d)) (t : Fin d) :
    phase p s (total p (ws.map (encrypt p (publicKey p s a e)))) t =
      (demand ws t * p.scale + residual e ws t) % p.modulus := by
  rw [phase_total p s t _ (fun w => w.curve t * p.scale + noise e w t)
    (fun w => phase_encrypt p s a e w t)]
  apply congrArg (fun x => x % (p.modulus : Int))
  induction ws with
  | nil => simp only [List.map_nil, List.sum_nil, demand, residual, Int.zero_mul, Int.zero_add]
  | cons w ws ih =>
    simp only [demand, residual, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, Int.add_mul, interchange]

/-! ## Local admission and deterministic decoding

A fixed epoch capacity includes the cover slot. Bounds are checked before
orders arrive. Neither the offset nor the scale depends on actual occupancy.
The error bound counts every selected public sample even under full reuse
across traders. No independence or cancellation is needed.
-/

@[expose] def Params.radius (p : Params) := p.capacity * p.maxDemand
@[expose] def Params.margin (p : Params) := p.capacity * (p.samples * p.maxError)

@[expose] def checkBudget (p : Params) (κ d : Nat) : Bool :=
  decide (2 ≤ κ ∧ 0 < d ∧ p.margin + p.margin < p.scale ∧
    (p.radius + p.radius) * p.scale + p.scale ≤ p.modulus)

@[expose] def checkErrors (p : Params) (e : Fin r → NegacyclicElem d) : Bool :=
  decide (∀ j t, (e j t).natAbs ≤ p.maxError)

@[expose] def prev (i : Fin d) : Fin d :=
  ⟨i.val - 1, Nat.sub_lt_of_lt i.isLt⟩

@[expose] def admissible (p : Params) (w : Order r d) : Bool :=
  decide (0 < w.coins.length ∧ w.coins.length ≤ p.samples ∧ w.coins.Nodup ∧
    (∀ t, (w.curve t).natAbs ≤ p.maxDemand) ∧
    (List.finRange d).all (fun j => decide (w.curve j ≤ w.curve (prev j))) = true)

/-- Each contributor proves this relation locally against the same epoch
key. Only the two residue arrays are needed by the evaluator. -/
@[expose] def checkSubmission (p : Params) (key : Fin r → Cipher κ d)
    (x : Cipher κ d) (w : Order r d) : Bool :=
  let y := encrypt p key w
  admissible p w && ((List.finRange κ).all fun j =>
    (List.finRange d).all fun t => decide (x.mask j t = y.mask j t)) &&
    (List.finRange d).all fun t => decide (x.body t = y.body t)

theorem checkSubmission_sound {p : Params} {key : Fin r → Cipher κ d}
    {x : Cipher κ d} {w : Order r d} (h : checkSubmission p key x w = true) :
    admissible p w = true ∧ x = encrypt p key w := by
  simp only [checkSubmission, Bool.and_eq_true, List.all_eq_true,
    List.mem_finRange, forall_const, decide_eq_true_eq] at h
  have ext {u v : Cipher κ d} (a : u.mask = v.mask) (b : u.body = v.body) : u = v := by
    cases u
    cases v
    cases a
    cases b
    rfl
  exact ⟨h.1.1, ext (funext fun j => funext (h.1.2 j)) (funext h.2)⟩

@[expose] def decode (p : Params) (s : ModuleVec κ d) (x : Cipher κ d) (t : Fin d) :=
  ((phase p s x t + (p.radius * p.scale + p.margin : Nat)) %
    (p.modulus : Int)) / p.scale - p.radius

private theorem bounded_sum {α : Type} (xs : List α) (f : α → Int) (n b : Nat)
    (len : xs.length ≤ n) (bound : ∀ x ∈ xs, (f x).natAbs ≤ b) :
    (xs.map f).sum.natAbs ≤ n * b := by
  refine Nat.le_trans ?_ (Nat.mul_le_mul_right b len)
  clear len
  induction xs with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    rw [List.length_cons, Nat.succ_mul, Nat.add_comm, List.map_cons, List.sum_cons]
    exact Nat.le_trans (Int.natAbs_add_le _ _)
      (Nat.add_le_add (bound x List.mem_cons_self)
        (ih fun y h => bound y (List.mem_cons_of_mem x h)))

theorem preflight_bounds (p : Params) (e : Fin r → NegacyclicElem d)
    (ws : List (Order r d)) (t : Fin d)
    (err : checkErrors p e = true) (cap : ws.length ≤ p.capacity)
    (ok : ws.all (admissible p) = true) :
    (demand ws t).natAbs ≤ p.radius ∧ (residual e ws t).natAbs ≤ p.margin := by
  have localOk (w : Order r d) (hw : w ∈ ws) :=
    of_decide_eq_true (List.all_eq_true.mp ok w hw)
  refine ⟨bounded_sum ws (fun w => w.curve t) _ _ cap (fun w hw => (localOk w hw).2.2.2.1 t),
    bounded_sum ws (fun w => noise e w t) _ _ cap ?_⟩
  intro w hw
  exact bounded_sum w.coins (fun j => e j t) _ _ (localOk w hw).2.1
    (fun j _ => of_decide_eq_true err j t)

private theorem shifted (x : Int) (b : Nat) (h : x.natAbs ≤ b) :
    0 ≤ x + (b : Int) ∧ x + (b : Int) ≤ (b : Int) + b := by
  have n : -x ≤ (b : Int) := Int.le_trans Int.le_natAbs
    (Int.ofNat_le.mpr ((Int.natAbs_neg x).symm ▸ h))
  exact ⟨Int.add_nonneg_iff_neg_le'.mpr n,
    Int.add_le_add_right (Int.le_trans Int.le_natAbs (Int.ofNat_le.mpr h)) _⟩

private theorem roundtrip (p : Params) (z e : Int)
    (gap : p.margin + p.margin < p.scale)
    (room : (p.radius + p.radius) * p.scale + p.scale ≤ p.modulus)
    (mass : z.natAbs ≤ p.radius) (noiseBound : e.natAbs ≤ p.margin) :
    (((z * p.scale + e) % (p.modulus : Int) + (p.radius * p.scale + p.margin : Nat)) %
      (p.modulus : Int)) / p.scale - p.radius = z := by
  obtain ⟨z0,z1⟩ := shifted z p.radius mass
  obtain ⟨e0,e1⟩ := shifted e p.margin noiseBound
  have es : e + (p.margin : Int) < p.scale := Int.lt_of_le_of_lt e1 (Int.ofNat_lt.mpr gap)
  have sp := Int.natCast_nonneg p.scale
  have lo := Int.add_nonneg (Int.mul_nonneg z0 sp) e0
  have hi := Int.lt_of_lt_of_le
    (Int.add_lt_add_of_le_of_lt (Int.mul_le_mul_of_nonneg_right z1 sp) es)
    (Int.ofNat_le.mpr room)
  rw [Int.emod_add_emod, Int.natCast_add, Int.natCast_mul, interchange,
    ← Int.add_mul, Int.emod_eq_of_lt lo hi, Int.mul_add_ediv_right _ _
      (Int.ne_of_gt (Int.lt_of_le_of_lt e0 es)), Int.ediv_eq_zero_of_lt e0 es,
    Int.add_zero, Int.add_sub_cancel]

theorem additive_sum_correct (p : Params) (s : ModuleVec κ d)
    (a : Fin r → ModuleVec κ d) (e : Fin r → NegacyclicElem d)
    (ws : List (Order r d)) (budget : checkBudget p κ d = true)
    (err : checkErrors p e = true) (cap : ws.length ≤ p.capacity)
    (ok : ws.all (admissible p) = true) :
    decode p s (total p (ws.map (encrypt p (publicKey p s a e)))) = demand ws := by
  funext t
  unfold decode
  rw [phase_aggregate]
  obtain ⟨_,_,gap,room⟩ := of_decide_eq_true budget
  obtain ⟨mass,noiseBound⟩ := preflight_bounds p e ws t err cap ok
  exact roundtrip p _ _ gap room mass noiseBound

private theorem step_down (v : NegacyclicElem d) (h : ∀ j, v j ≤ v (prev j))
    (i j : Fin d) (le : i.val ≤ j.val) : v j ≤ v i := by
  obtain ⟨n,hn⟩ := j
  change i.val ≤ n at le
  induction n with
  | zero =>
    have eq : i = ⟨0,hn⟩ := Fin.ext (Nat.eq_zero_of_le_zero le)
    rw [eq]
    exact Int.le_refl _
  | succ n ih =>
    rcases Nat.le_or_eq_of_le_succ le with l | eq
    · exact Int.le_trans (h ⟨n+1,hn⟩) (ih (Nat.lt_of_succ_lt hn) l)
    · rw [show i = ⟨n+1,hn⟩ from Fin.ext eq]
      exact Int.le_refl _

theorem demand_monotone (p : Params) (ws : List (Order r d))
    (ok : ws.all (admissible p) = true) (i j : Fin d) (le : i.val ≤ j.val) :
    demand ws j ≤ demand ws i := by
  induction ws with
  | nil => exact Int.le_refl _
  | cons w ws ih =>
    simp only [List.all_cons, Bool.and_eq_true] at ok
    have h := (of_decide_eq_true ok.1).2.2.2.2
    exact Int.add_le_add (step_down w.curve (fun t =>
      of_decide_eq_true (List.all_eq_true.mp h t (List.mem_finRange t))) i j le) (ih ok.2)

/-! ## From local openings to a covered book

The ledger binds the price grid, the knot whose price equals the standing
quote, the already debited quote and its ciphertext before accepting orders.
The evaluator only sums the two public wire arrays. The list of plaintext
orders below is existential proof data, never a required runtime argument.
-/

open Aurora.Proof.PresSquares

@[expose] def submission (p : Params) (key : Fin r → Cipher κ d) : PresObj where
  Stmt := Cipher κ d
  Wit _ := Order r d
  Meaning x := ∃ w, checkSubmission p key x w = true

@[expose] def localRelation (p : Params) (key : Fin r → Cipher κ d) :
    Realizes (submission p key) where
  valid x w := checkSubmission p key x w = true
  exactMeaning _ := Iff.rfl

private theorem assemble (p : Params) (key : Fin r → Cipher κ d) (xs : List (Cipher κ d))
    (ok : ∀ x ∈ xs, (submission p key).Meaning x) :
    ∃ ws : List (Order r d), ws.all (admissible p) = true ∧ xs = ws.map (encrypt p key) := by
  induction xs with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons x xs ih =>
    have present : ∃ w : Order r d, checkSubmission p key x w = true :=
      (localRelation p key).exactMeaning x |>.mp (ok x List.mem_cons_self)
    obtain ⟨w,hw⟩ := present
    obtain ⟨good,wire⟩ := checkSubmission_sound hw
    obtain ⟨ws,tail,enc⟩ := ih (fun y h => ok y (List.mem_cons_of_mem x h))
    exact ⟨w::ws, by rw [List.all_cons, good, tail]; rfl, by rw [wire,enc,List.map_cons]⟩

structure Standing (m κ d : Nat) where
  quote : CoveredQuote m
  knot : Fin d
  fixed : Cipher κ d

/-- Negative excess demand supplies the entire lot at and above its ask. -/
@[expose] def Standing.order (c : Standing m κ d) (coins : List (Fin r)) : Order r d :=
  ⟨fun t => if c.knot.val ≤ t.val then -(c.quote.inventory.principal : Int) else 0, coins⟩

@[expose] def evaluate (p : Params) (c : Standing m κ d) (xs : List (Cipher κ d)) :=
  total p (c.fixed :: xs)

theorem covered_sum_correct (p : Params) (s : ModuleVec κ d)
    (a : Fin r → ModuleVec κ d) (e : Fin r → NegacyclicElem d)
    (c : Standing m κ d) (coins : List (Fin r)) (xs : List (Cipher κ d))
    (budget : checkBudget p κ d = true) (err : checkErrors p e = true)
    (cap : xs.length + 1 ≤ p.capacity)
    (fixed : checkSubmission p (publicKey p s a e) c.fixed (c.order coins) = true)
    (accepted : ∀ x ∈ xs, (submission p (publicKey p s a e)).Meaning x) :
    let opened := decode p s (evaluate p c xs)
    ∃ ws : List (Order r d), xs = ws.map (encrypt p (publicKey p s a e)) ∧
      ws.all (admissible p) = true ∧
      (∀ t, opened t = (c.order coins).curve t + demand ws t) ∧
      (∀ i j, i.val ≤ j.val → opened j ≤ opened i) ∧
      opened c.knot = -(c.quote.inventory.principal : Int) + demand ws c.knot := by
  obtain ⟨good,wire⟩ := checkSubmission_sound fixed
  obtain ⟨ws,tail,enc⟩ := assemble p _ xs accepted
  have full : (c.order coins :: ws).all (admissible p) = true := by
    rw [List.all_cons, good, tail]
    rfl
  have len : (c.order coins :: ws).length ≤ p.capacity := by
    rw [enc, List.length_map] at cap
    exact cap
  have eq : decode p s (evaluate p c xs) = demand (c.order coins :: ws) := by
    rw [evaluate, wire, enc, ← List.map_cons]
    exact additive_sum_correct p s a e _ budget err len full
  dsimp only
  rw [eq]
  refine ⟨ws,enc,tail,?_,demand_monotone p _ full,?_⟩
  · intro t
    rw [demand, List.map_cons, List.sum_cons]
    rfl
  · exact congrArg (fun v => v + demand ws c.knot)
      (ite_eq_left (Nat.le_refl c.knot.val) (t := -(c.quote.inventory.principal : Int)) (e := 0))

/-! ## What an award reveals

At the quoted knot a surplus beyond the posted lot allows dispatch to
look for a funded replacement. The LP supplies any shortfall. The buyer's
terms are independent of dispatch, even if the committee fails to open
the aggregate. The view excludes the opening, supplier receipts, latency
and reuse of inventory in later quotes.
-/

abbrev Supplier (m : Nat) := Escrow m × Nat × Account m

@[expose] def dispatchBook (c : Standing m κ d) (opening : Option (Fin d → Int))
    (book : List (Supplier m)) :=
  let search := match opening with
    | none => false
    | some z => decide (z c.knot < -(c.quote.inventory.principal : Int))
  if search then book else []

@[expose] def dispatch (H : Compress) (now : Nat) (c : Standing m κ d)
    (buyer maker : Account m) (sigs : List Hash256)
    (opening : Option (Fin d → Int)) (book : List (Supplier m)) :=
  coverFill H now c.quote buyer maker sigs (dispatchBook c opening book)

@[expose] def discoverAndFill (p : Params) (s : ModuleVec κ d)
    (H : Compress) (now : Nat) (c : Standing m κ d) (buyer maker : Account m)
    (sigs : List Hash256) (xs : List (Cipher κ d)) (book : List (Supplier m)) :=
  dispatch H now c buyer maker sigs (some (decode p s (evaluate p c xs))) book

/-- After an accepted opening, a replacement is considered exactly when
non-LP supply exceeds non-LP demand at the preassigned knot. A standing
quote fixes the buyer's terms in both branches. -/
theorem covered_dispatch_exact (p : Params) (s : ModuleVec κ d)
    (a : Fin r → ModuleVec κ d) (e : Fin r → NegacyclicElem d)
    (c : Standing m κ d) (coins : List (Fin r)) (xs : List (Cipher κ d))
    (H : Compress) (now : Nat) (buyer maker : Account m)
    (sigs : List Hash256) (book : List (Supplier m))
    (budget : checkBudget p κ d = true) (err : checkErrors p e = true)
    (cap : xs.length + 1 ≤ p.capacity)
    (fixed : checkSubmission p (publicKey p s a e) c.fixed (c.order coins) = true)
    (accepted : ∀ x ∈ xs, (submission p (publicKey p s a e)).Meaning x) :
    ∃ ws : List (Order r d), xs = ws.map (encrypt p (publicKey p s a e)) ∧
      ws.all (admissible p) = true ∧
      discoverAndFill p s H now c buyer maker sigs xs book =
        coverFill H now c.quote buyer maker sigs (if demand ws c.knot < 0 then book else []) := by
  obtain ⟨ws,enc,ok,_,_,eq⟩ :=
    covered_sum_correct p s a e c coins xs budget err cap fixed accepted
  refine ⟨ws,enc,ok,?_⟩
  have below (x y : Int) : x + y < x ↔ y < 0 := by
    exact (show x + y < x ↔ x + y < x + 0 by rw [Int.add_zero]).trans
      (Int.add_lt_add_iff_left x)
  simp only [discoverAndFill, dispatch, dispatchBook, decide_eq_true_eq, eq, below]

theorem empty_book_invariance (p : Params) (s : ModuleVec κ d)
    (H : Compress) (now : Nat) (c : Standing m κ d) (buyer maker : Account m)
    (sigs : List Hash256) (xs : List (Cipher κ d)) (book : List (Supplier m)) :
    (discoverAndFill p s H now c buyer maker sigs xs book).map Prod.fst =
      (discoverAndFill p s H now c buyer maker sigs [] []).map Prod.fst ∧
    (discoverAndFill p s H now c buyer maker sigs xs book).map Prod.fst =
      (dispatch H now c buyer maker sigs none []).map Prod.fst := by
  simp only [discoverAndFill, dispatch]
  constructor <;> exact coverFill_invariant_of_counterparty_book H now c.quote buyer maker sigs _ _

theorem funded_award (H : Compress) (now : Nat) (c : Standing m κ d)
    (buyer maker : Account m) (sigs : List Hash256)
    (opening : Option (Fin d → Int)) (book : List (Supplier m))
    (live : settleOpen now c.quote.inventory.expirySlot = true)
    (pair : c.quote.payment ≠ c.quote.inventory.asset) (pos : 0 < c.quote.price)
    (signed : ownerAuthorized H buyer sigs = true)
    (id : buyer.vault.vaultId = c.quote.buyerId)
    (escrow : c.quote.inventory.matchesOwner H maker = true)
    (sep : c.quote.inventory.vaultId ≠ c.quote.buyerId)
    (cash : c.quote.inventory.principal * c.quote.price ≤ buyer.cash c.quote.payment) :
    ∃ awarded lp supplier,
      dispatch H now c buyer maker sigs opening book = some (awarded,lp,supplier) ∧
      awarded.cash c.quote.inventory.asset =
        buyer.cash c.quote.inventory.asset + c.quote.inventory.principal ∧
      awarded.cash c.quote.payment + c.quote.inventory.principal * c.quote.price =
        buyer.cash c.quote.payment ∧ selfRefund H now c.quote.inventory maker = none := by
  unfold dispatch
  generalize dispatchBook c opening book = selected
  cases h : coverFill H now c.quote buyer maker sigs selected with
  | none =>
    unfold coverFill at h
    dsimp only at h
    rw [ite_eq_left ⟨live,pair,pos,signed,id,escrow,sep,cash⟩] at h
    cases h
  | some z => exact ⟨z.1,z.2.1,z.2.2,rfl,coverFill_funded h⟩

/-! ## Closed checks

The witness uses small parameters for reduction only. Rank two, two knots,
nonconstant masks and secret, signed nonzero noise, overlapping subsets.
The aggregate changes when a seller arrives even though the buyer's
statement does not. Publishing that aggregate would expose the difference.
-/

@[expose] def filledExample (H : Compress) : Bool :=
  let p : Params := ⟨512,13,3,4,2,1⟩
  let s : ModuleVec 2 2 := fun j t => if j.val = t.val then 1 else -1
  let a : Fin 3 → ModuleVec 2 2 := fun j k t =>
    (401 + j.val * 23 + k.val * 9 + t.val * 7 : Nat)
  let e : Fin 3 → NegacyclicElem 2 := fun _ t => if t.val = 0 then 1 else -1
  let key := publicKey p s a e
  let offer : Order 3 2 := ⟨fun t => if t.val = 0 then 0 else -4,[0,2]⟩
  let ask : Order 3 2 := ⟨fun t => if t.val = 0 then -2 else -4,[1]⟩
  let bid : Order 3 2 := ⟨fun t => if t.val = 0 then 3 else 1,[0,1]⟩
  let wallet := fun (id : UInt64) (a b : Nat) =>
    let v : BonsaiVault := ⟨id,⟨⟨0,0,0,0⟩,⟨id,0,0,0⟩,⟨4,0,0,0⟩⟩,
      default,default,0,0,0,default⟩
    refresh H (⟨v,fun i => if i.val = 0 then a else b,fun _ => 0,fun _ => 0,
      0,0,0⟩ : Account 2)
  let auth : UInt64 → List Hash256 := fun id => [⟨0,0,0,0⟩,⟨id,0,0,0⟩]
  let buyer := wallet 2 0 12
  match fundEscrow H 1 4 (wallet 1 4 0) (auth 1) 0 4,
        fundEscrow H 1 4 (wallet 3 4 0) (auth 3) 0 4 with
  | some (lp,lot), some (seller,extra) =>
    let c : Standing 2 2 2 := ⟨⟨lot,1,3,2⟩,1,encrypt p key offer⟩
    let xs := [encrypt p key ask, encrypt p key bid]
    let empty := decode p s (evaluate p c [])
    let full := decode p s (evaluate p c xs)
    let run := discoverAndFill p s H 2 c buyer lp (auth 2)
    match run [] [], run xs [(extra,3,seller)] with
    | some (u,v,none), some (u',v',some seller') =>
      decide (a 2 1 1 = 463 ∧ checkBudget p 2 2 = true ∧ checkErrors p e = true ∧
        checkSubmission p key c.fixed (c.order offer.coins) = true ∧
        checkSubmission p key (encrypt p key bid) bid = true ∧
        checkSubmission p key (encrypt p key ask) ask = true ∧
        residual e [offer,ask,bid] 1 = -5 ∧
        empty 0 = 0 ∧ empty 1 = -4 ∧ full 0 = 1 ∧ full 1 = -7 ∧
        u.cash 0 = 4 ∧ u.cash 1 = 0 ∧ u'.cash 0 = 4 ∧ u'.cash 1 = 0 ∧
        v.cash 0 = 0 ∧ v.cash 1 = 12 ∧ v'.cash 0 = 4 ∧ seller'.cash 1 = 12)
    | _, _ => false
  | _, _ => false

theorem discovery_and_award_witness : filledExample (fun a _ => a) = true := by decide

theorem rejected_boundaries :
    let p : Params := ⟨512,13,3,4,2,1⟩
    checkBudget {p with scale := 12} 2 2 = false ∧
    checkBudget {p with modulus := 324} 2 2 = false ∧
    checkBudget p 1 2 = false ∧
    checkErrors p (fun _ : Fin 1 => fun _ : Fin 2 => 2) = false ∧
    admissible p (⟨fun t => t.val,[0]⟩ : Order 3 2) = false ∧
    admissible p (⟨fun _ => 5,[0]⟩ : Order 3 2) = false ∧
    admissible p (⟨fun _ => 1,[0,0]⟩ : Order 3 2) = false := by decide

end Discovery
end Aurora.Protocol.DreggFiSpine

end
