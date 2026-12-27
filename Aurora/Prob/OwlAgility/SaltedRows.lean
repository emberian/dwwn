module
/-
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Prob.OwlAgility.Emulation
import all Aurora.Prob.OwlAgility.Emulation

/-!
# Independent salts in a classical random oracle

The left interface reads a leaf by position. The right interface queries the public
oracle directly, with a proposed salt and a payload address. The real game samples
one independent salt at each position. The ideal game samples a separate uniform
digest on first use of each position, independent of the public oracle.

The reduction samples one independent offset per leaf, then shifts the salt
coordinate at its address. For every fixed PRF key the resulting list of salts is
still uniform. The address injection ensures that each shift is well defined and
the independent function gives different positions independent samples. The
seeded-RO lemma then charges just the number of direct queries, once for the
whole tree. When payload addresses may repeat, a second theorem accounts for
collisions between salts. All games use classical, adaptive query trees.
-/

set_option autoImplicit false
public section

namespace Aurora.Prob.OwlAgility.SaltedRows
open Aurora.Prob.FinProb
open Aurora.Proof.MBP

variable {n s d r : Nat}

abbrev Test (n s d r : Nat) :=
  OracleComp (Sum (Fin n) (Fin s × Fin d))
    (SumOut (fun _ => Fin r) (fun _ => Fin r)) Bool

/-- Draw a fresh uniform salt for every position, including positions with equal data. -/
@[expose] def salts (hs : 0 < s) : (n : Nat) → SampleDist (Fin n → Fin s)
  | 0 => SampleDist.pure (fun i => Fin.elim0 i)
  | n + 1 => (uniformFin s hs).bind fun a =>
      (salts hs n).map fun t => Fin.cases (motive := fun _ => Fin s) a t

/-- Both query families address the very same lazy oracle. -/
@[expose] def route (address : Fin n → Fin d) (salt : Fin n → Fin s) :
    Test n s d r → OracleComp (RoIn (s*d)) (RoOut (s*d) r) Bool
  | .pure b => .pure b
  | .query (.inl i) cont =>
    .query (packSeedDom (salt i) (address i)) (fun y => route address salt (cont y))
  | .query (.inr (a,x)) cont =>
    .query (packSeedDom a x) (fun y => route address salt (cont y))

@[expose] def realAt (hr : 0 < r) (address : Fin n → Fin d) (t : Test n s d r)
    (salt : Fin n → Fin s) : SampleDist Bool :=
  (((lazyRoHandler (s*d) r hr).evalFrom (fun _ => none) (route address salt t)).map Prod.snd)

@[expose] def real (hs : 0 < s) (hr : 0 < r) (address : Fin n → Fin d)
    (t : Test n s d r) : SampleDist Bool :=
  (salts hs n).bind (realAt hr address t)

@[expose] def ideal (hr : 0 < r) (t : Test n s d r) : SampleDist Bool :=
  ((parHandler (lazyRoHandler n r hr) (lazyPairRoHandler s d r hr)).evalFrom
    ((fun _ => none), (fun _ => none)) t).map Prod.snd

private def shift (a b : Fin s) : Fin s :=
  if h : a.val + b.val < s then ⟨a.val + b.val, h⟩ else ⟨a.val + b.val - s, by omega⟩

private def undo (a b : Fin s) : Fin s :=
  if h : a.val ≤ b.val then ⟨b.val - a.val, by omega⟩ else ⟨s + b.val - a.val, by omega⟩

private theorem shift_undo (a b : Fin s) : shift a (undo a b) = b := by
  apply Fin.ext
  unfold shift undo
  split <;> simp only <;> split <;> simp only <;> omega

private theorem undo_shift (a b : Fin s) : undo a (shift a b) = b := by
  apply Fin.ext
  unfold undo shift
  split <;> simp only <;> split <;> simp only <;> omega

private theorem shift_comm (a b : Fin s) : shift a b = shift b a := by
  apply Fin.ext
  unfold shift
  split <;> split <;> simp only <;> omega

private theorem shift_uniform (hs : 0 < s) (k : Fin s) :
    (SampleDist.tv ((uniformFin s hs).map (shift k)) (uniformFin s hs)).num = 0 :=
  sampleDist_tv_zero_of_bijection _ _ rfl (shift k) (undo k)
    (undo_shift k) (shift_undo k) (fun _ => rfl)

private theorem salts_shift (hs : 0 < s) (k : Fin s) (n : Nat)
    (f : (Fin n → Fin s) → SampleDist Bool) :
    (SampleDist.tv ((salts hs n).bind fun t => f (fun i => shift k (t i)))
      ((salts hs n).bind f)).num = 0 := by
  induction n with
  | zero =>
    have eq : (fun t : Fin 0 → Fin s => fun i => shift k (t i)) = id :=
      funext fun _ => funext fun i => Fin.elim0 i
    have h : (fun t : Fin 0 → Fin s => f (fun i => shift k (t i))) = f :=
      funext fun t => congrArg f (congrFun eq t)
    rw [h]
    exact sampleDist_tv_self _
  | succ n ih =>
    rw [salts]
    refine tv_zero_trans (sampleDist_bind_assoc_tv_zero _ _ _) ?_
    refine tv_zero_trans ?_ (sampleDist_tv_zero_symm (sampleDist_bind_assoc_tv_zero _ _ _))
    let cons := fun (a : Fin s) (t : Fin n → Fin s) =>
      Fin.cases (motive := fun _ => Fin s) a t
    let g := fun a => ((salts hs n).map (cons a)).bind f
    have h : (SampleDist.tv (((uniformFin s hs).map (shift k)).bind g)
        ((uniformFin s hs).bind g)).num = 0 :=
      sampleDist_bind_congr_tv_zero (shift_uniform hs k) (fun _ => sampleDist_tv_self _)
    refine tv_zero_trans ?_ h
    refine tv_zero_trans ?_ (sampleDist_tv_zero_symm (sampleDist_map_bind_tv_zero _ _ _))
    refine sampleDist_bind_inner_congr_tv_zero _ fun a _ => ?_
    refine tv_zero_trans (sampleDist_map_bind_tv_zero _ _ _) ?_
    refine tv_zero_trans ?_ (sampleDist_tv_zero_symm (sampleDist_map_bind_tv_zero _ _ _))
    refine tv_zero_trans ?_ (ih (fun t => f (cons (shift k a) t)))
    refine sampleDist_bind_inner_congr_tv_zero _ fun t _ => ?_
    have e : (fun i => shift k (cons a t i)) =
        cons (shift k a) (fun i => shift k (t i)) := by
      funext i
      cases i using Fin.cases <;> rfl
    exact (congrArg f e) ▸ sampleDist_tv_self _

private theorem bind_const {α : Type} (d : SampleDist α) (e : SampleDist Bool) :
    (SampleDist.tv (d.bind fun _ => e) e).num = 0 := by
  let k := fun _ : Unit => e
  refine tv_zero_trans (sampleDist_tv_zero_symm (sampleDist_map_bind_tv_zero d (fun _ => ()) k)) ?_
  refine tv_zero_trans ?_ (sampleDist_pure_bind_tv_zero () k)
  refine sampleDist_bind_congr_tv_zero ?_ fun _ => sampleDist_tv_self _
  rw [tv_zero_iff_forall_mass]
  intro obs
  have hc : ∀ u : SampleDist Unit, u.mass obs = u.card * obs () := by
    intro u
    have he : obs = (fun _ => obs ()) := funext fun _ => rfl
    rw [he, SampleDist.mass, listSumNat_map_const, SampleDist.vals,
      List.length_map, length_finRange_eq]
  rw [hc, hc]
  ac_rfl

private def offset (address : Fin n → Fin d) (t : Fin n → Fin s) (hs : 0 < s)
    (x : Fin d) : Fin s :=
  match (finRange n).find? (fun i => decide (address i = x)) with
  | some i => t i
  | none => ⟨0,hs⟩

private theorem offset_at (address : Fin n → Fin d)
    (inj : ∀ i j, address i = address j → i = j)
    (t : Fin n → Fin s) (hs : 0 < s) (i : Fin n) :
    offset address t hs (address i) = t i := by
  unfold offset
  cases he : (finRange n).find? (fun j => decide (address j = address i)) with
  | some j =>
    have h := List.find?_some he
    have hj : address j = address i := of_decide_eq_true h
    exact congrArg t (inj j i hj)
  | none =>
    exact absurd (decide_eq_true (Eq.refl (address i))) (List.find?_eq_none.mp he i (mem_finRange i))

private def reduce (address : Fin n → Fin d) (off : Fin d → Fin s) :
    Test n s d r → OracleComp (PrfRoIn s d) (PrfRoOut s d r) Bool
  | .pure b => .pure b
  | .query (.inl i) cont => .query (.inl (address i)) fun y => reduce address off (cont y)
  | .query (.inr (a,x)) cont =>
    .query (.inr (undo (off x) a, x)) fun y => reduce address off (cont y)

private theorem reduce_budget (address : Fin n → Fin d) (off : Fin d → Fin s)
    {B : OracleBudget} {t : Test n s d r} (ht : WithinBudget B t) :
    WithinBudget B (reduce address off t) := by
  induction ht with
  | pure B b => exact .pure B b
  | queryLeft i cont _ ih => exact .queryLeft (address i) _ ih
  | queryRight ax cont _ ih =>
    rcases ax with ⟨a,x⟩
    exact .queryRight (undo (off x) a,x) _ ih

private theorem pack_eq {a b : Fin s} {x y : Fin d} :
    packSeedDom a x = packSeedDom b y ↔ a = b ∧ x = y := by
  constructor
  · intro e
    have hd := Nat.lt_of_le_of_lt (Nat.zero_le _) x.isLt
    have hv : a.val * d + x.val = b.val * d + y.val := congrArg Fin.val e
    have div : ∀ (u : Fin s) (v : Fin d), (u.val * d + v.val) / d = u.val := by
      intro u v
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hd, Nat.div_eq_of_lt v.isLt, Nat.zero_add]
    have eq : a = b := Fin.ext (by rw [← div a x, hv, div b y])
    subst b
    exact ⟨rfl, Fin.ext (Nat.add_left_cancel hv)⟩
  · rintro ⟨rfl,rfl⟩
    rfl

private def Agrees (off : Fin d → Fin s) (c C : RoCache (s*d) r) :=
  ∀ a x, c (packSeedDom a x) = C (packSeedDom (undo (off x) a) x)

private theorem Agrees.empty (off : Fin d → Fin s) :
    Agrees (r := r) off (fun _ => none) (fun _ => none) := fun _ _ => rfl

private theorem Agrees.insert {off : Fin d → Fin s} {c C : RoCache (s*d) r}
    (h : Agrees off c C) (a : Fin s) (x : Fin d) (y : Fin r) :
    Agrees off (c.insert (packSeedDom a x) y)
       (C.insert (packSeedDom (undo (off x) a) x) y) := by
  intro b z
  have iff : packSeedDom b z = packSeedDom a x ↔
      packSeedDom (undo (off z) b) z = packSeedDom (undo (off x) a) x := by
    rw [pack_eq, pack_eq]
    constructor
    · rintro ⟨rfl,rfl⟩
      exact ⟨rfl,rfl⟩
    · rintro ⟨e,rfl⟩
      have eq := congrArg (shift (off z)) e
      rw [shift_undo, shift_undo] at eq
      exact ⟨eq,rfl⟩
  simp only [RoCache.insert, iff, h b z]

private theorem onHit {α β σ τ : Type}
    (a : α) (b : β) (f : α → SampleDist (σ × Bool)) (g : β → SampleDist (τ × Bool))
    (h : (SampleDist.tv ((f a).map Prod.snd) ((g b).map Prod.snd)).num = 0) :
    (SampleDist.tv (((SampleDist.pure a).bind f).map Prod.snd)
      (((SampleDist.pure b).bind g).map Prod.snd)).num = 0 := by
  refine tv_zero_trans (sampleDist_bind_map_tv_zero _ _ Prod.snd) ?_
  refine tv_zero_trans (sampleDist_pure_bind_tv_zero a _) ?_
  refine tv_zero_trans h ?_
  apply sampleDist_tv_zero_symm
  exact tv_zero_trans (sampleDist_bind_map_tv_zero _ _ Prod.snd)
    (sampleDist_pure_bind_tv_zero b _)

private theorem onMiss {ι α β σ τ : Type}
    (u : SampleDist ι) (A : ι → α) (B : ι → β)
    (f : α → SampleDist (σ × Bool)) (g : β → SampleDist (τ × Bool))
    (h : ∀ y, (SampleDist.tv ((f (A y)).map Prod.snd) ((g (B y)).map Prod.snd)).num = 0) :
    (SampleDist.tv (((u.map A).bind f).map Prod.snd)
      (((u.map B).bind g).map Prod.snd)).num = 0 := by
  refine tv_zero_trans (sampleDist_bind_map_tv_zero _ _ Prod.snd) ?_
  refine tv_zero_trans (sampleDist_map_bind_tv_zero u _ _) ?_
  refine tv_zero_trans ?_ (sampleDist_tv_zero_symm
    (tv_zero_trans (sampleDist_bind_map_tv_zero _ _ Prod.snd)
      (sampleDist_map_bind_tv_zero u _ _)))
  exact sampleDist_bind_inner_congr_tv_zero u (fun y _ => h y)

private theorem real_caches (hs : 0 < s) (hr : 0 < r) (address : Fin n → Fin d)
    (off : Fin d → Fin s) (k : Fin s) (t : Test n s d r)
    (c C : RoCache (s*d) r) (ag : Agrees off c C) :
    (SampleDist.tv
      (((lazyRoHandler (s*d) r hr).evalFrom c
        (route address (fun i => shift (off (address i)) k) t)).map Prod.snd)
      (((realSeededRoPrf s d r hs hr).evalFrom (k,C)
        (reduce address off t)).map Prod.snd)).num = 0 := by
  induction t generalizing c C with
  | pure b => exact sampleDist_tv_self _
  | query op cont ih =>
    cases op with
    | inl i =>
      dsimp only [route, reduce, OracleHandler.evalFrom, realSeededRoPrf, lazyRoHandler]
      have atLeaf := ag (shift (off (address i)) k) (address i)
      rw [undo_shift] at atLeaf
      rw [atLeaf]
      cases C (packSeedDom k (address i)) with
      | some y => exact onHit _ _ _ _ (ih y c C ag)
      | none =>
        refine onMiss (uniformFin r hr) _ _ _ _ fun y => ?_
        apply ih y
        simpa only [undo_shift] using ag.insert (shift (off (address i)) k) (address i) y
    | inr ax =>
      rcases ax with ⟨a,x⟩
      dsimp only [route, reduce, OracleHandler.evalFrom, realSeededRoPrf, lazyRoHandler]
      rw [ag a x]
      cases C (packSeedDom (undo (off x) a) x) with
      | some y => exact onHit _ _ _ _ (ih y c C ag)
      | none =>
        refine onMiss (uniformFin r hr) _ _ _ _ fun y => ?_
        exact ih y _ _ (ag.insert a x y)

private theorem pure_map {α β : Type} (a : α) (f : α → β) :
    (SampleDist.pure a).map f = SampleDist.pure (f a) := rfl

private theorem map_map {α β γ : Type} (u : SampleDist α) (f : α → β) (g : β → γ) :
    (u.map f).map g = u.map (fun x => g (f x)) := rfl

private theorem ideal_caches (hr : 0 < r) (address : Fin n → Fin d)
    (inj : ∀ i j, address i = address j → i = j) (off : Fin d → Fin s)
    (t : Test n s d r) (f : RoCache n r) (F : RoCache d r) (c C : RoCache (s*d) r)
    (hf : ∀ i, f i = F (address i)) (ag : Agrees off c C) :
    (SampleDist.tv
      (((parHandler (lazyRoHandler n r hr) (lazyPairRoHandler s d r hr)).evalFrom
        (f,c) t).map Prod.snd)
      (((idealIndepRoPrf s d r hr).evalFrom (F,C)
        (reduce address off t)).map Prod.snd)).num = 0 := by
  induction t generalizing f F c C with
  | pure b => exact sampleDist_tv_self _
  | query op cont ih =>
    cases op with
    | inl i =>
      dsimp only [reduce, OracleHandler.evalFrom, idealIndepRoPrf, parHandler, lazyRoHandler]
      rw [hf i]
      cases F (address i) with
      | some y =>
        simp only [pure_map]
        exact onHit _ _ _ _ (ih y f F c C hf ag)
      | none =>
        simp only [map_map]
        refine onMiss (uniformFin r hr) _ _ _ _ fun y => ?_
        refine ih y _ _ c C ?_ ag
        intro j
        have h : address j = address i ↔ j = i := ⟨inj j i, congrArg address⟩
        simp only [RoCache.insert, h, hf j]
    | inr ax =>
      rcases ax with ⟨a,x⟩
      dsimp only [reduce, OracleHandler.evalFrom, idealIndepRoPrf, parHandler, lazyPairRoHandler]
      rw [ag a x]
      cases C (packSeedDom (undo (off x) a) x) with
      | some y =>
        simp only [pure_map]
        exact onHit _ _ _ _ (ih y f F c C hf ag)
      | none =>
        simp only [map_map]
        refine onMiss (uniformFin r hr) _ _ _ _ fun y => ?_
        exact ih y f F _ _ hf (ag.insert a x y)

private theorem empty_caches (hr : 0 < r) (address : Fin 0 → Fin d)
    (salt : Fin 0 → Fin s) (t : Test 0 s d r) (c : RoCache (s*d) r) :
    (SampleDist.tv
      (((lazyRoHandler (s*d) r hr).evalFrom c (route address salt t)).map Prod.snd)
      (((parHandler (lazyRoHandler 0 r hr) (lazyPairRoHandler s d r hr)).evalFrom
        ((fun _ => none),c) t).map Prod.snd)).num = 0 := by
  induction t generalizing c with
  | pure b => exact sampleDist_tv_self _
  | query op cont ih =>
    cases op with
    | inl i => exact Fin.elim0 i
    | inr ax =>
      rcases ax with ⟨a,x⟩
      dsimp only [route, OracleHandler.evalFrom, lazyRoHandler, parHandler, lazyPairRoHandler]
      cases c (packSeedDom a x) with
      | some y =>
        simp only [pure_map]
        exact onHit _ _ _ _ (ih y c)
      | none =>
        simp only [map_map]
        refine onMiss (uniformFin r hr) _ _ _ _ fun y => ?_
        exact ih y _

private theorem ideal_reduce (hr : 0 < r) (address : Fin n → Fin d)
    (inj : ∀ i j, address i = address j → i = j) (off : Fin d → Fin s)
    (t : Test n s d r) :
    (SampleDist.tv
      ((idealIndepRoPrf s d r hr).evalDist (reduce address off t)) (ideal hr t)).num = 0 := by
  unfold OracleHandler.evalDist
  refine tv_zero_trans (sampleDist_bind_map_tv_zero _ _ Prod.snd) ?_
  refine tv_zero_trans (sampleDist_product_bind_tv_zero
    (SampleDist.pure (fun _ : Fin d => (none : Option (Fin r))))
    (SampleDist.pure (fun _ : Fin (s*d) => (none : Option (Fin r)))) _) ?_
  refine tv_zero_trans (sampleDist_pure_bind_tv_zero _ _) ?_
  refine tv_zero_trans (sampleDist_pure_bind_tv_zero _ _) ?_
  exact sampleDist_tv_zero_symm
    (ideal_caches hr address inj off t _ _ _ _ (fun _ => rfl) (Agrees.empty off))

private theorem real_reduce_at (hs : 0 < s) (hr : 0 < r) (address : Fin n → Fin d)
    (inj : ∀ i j, address i = address j → i = j) (t : Test n s d r)
    (u : Fin n → Fin s) :
    (SampleDist.tv
      ((realSeededRoPrf s d r hs hr).evalDist (reduce address (offset address u hs) t))
      ((uniformFin s hs).bind fun k => realAt hr address t (fun i => shift k (u i)))).num = 0 := by
  unfold OracleHandler.evalDist
  refine tv_zero_trans (sampleDist_bind_map_tv_zero _ _ Prod.snd) ?_
  refine tv_zero_trans (sampleDist_product_bind_tv_zero (uniformFin s hs)
    (SampleDist.pure (fun _ : Fin (s*d) => (none : Option (Fin r)))) _) ?_
  refine sampleDist_bind_inner_congr_tv_zero _ fun k _ => ?_
  refine tv_zero_trans (sampleDist_pure_bind_tv_zero _ _) ?_
  have eq : (fun i => shift k (u i)) =
      (fun i => shift (offset address u hs (address i)) k) :=
    funext fun i => by rw [offset_at address inj u hs i, shift_comm]
  rw [eq]
  exact sampleDist_tv_zero_symm
    (real_caches hs hr address _ k t _ _ (Agrees.empty _))

private theorem real_reduce (hs : 0 < s) (hr : 0 < r) (address : Fin n → Fin d)
    (inj : ∀ i j, address i = address j → i = j) (t : Test n s d r) :
    (SampleDist.tv
      ((salts hs n).bind fun u =>
        (realSeededRoPrf s d r hs hr).evalDist (reduce address (offset address u hs) t))
      (real hs hr address t)).num = 0 := by
  refine tv_zero_trans (sampleDist_bind_inner_congr_tv_zero (salts hs n)
    (fun u _ => real_reduce_at hs hr address inj t u)) ?_
  refine tv_zero_trans (sampleDist_bind_comm_tv_zero (salts hs n) (uniformFin s hs)
    (fun u k => realAt hr address t (fun i => shift k (u i)))) ?_
  refine tv_zero_trans ?_ (bind_const (uniformFin s hs) (real hs hr address t))
  exact sampleDist_bind_inner_congr_tv_zero _ (fun k _ => salts_shift hs k n (realAt hr address t))

/-- For distinct addresses, a public query can name at most one target row.
The reduction pays the public query budget just once. -/
theorem tv_le_direct (hSeed : 0 < s) (hDom : 0 < d) (hRng : 0 < r)
    (address : Fin n → Fin d) (inj : ∀ i j, address i = address j → i = j)
    (Adv : Test n s d r) {qLeaf qRo : Nat} (budget : WithinBudget ⟨qLeaf,qRo⟩ Adv) :
    QProb.le (SampleDist.tv (real hSeed hRng address Adv) (ideal hRng Adv))
      (roPrfAdvBound qRo s hSeed) := by
  refine sampleDist_tv_le_of_zero_left
    (sampleDist_tv_zero_symm (real_reduce hSeed hRng address inj Adv)) ?_
  refine sampleDist_tv_le_of_zero_right
    (bind_const (salts hSeed n) (ideal hRng Adv)) ?_
  refine sampleDist_tv_bind_le_of_pointwise _ _ _ _ fun u _ => ?_
  let off := offset address u hSeed
  exact sampleDist_tv_le_of_zero_right (ideal_reduce hRng address inj off Adv)
    (roPrf_tv_le_of_withinBudget s d r hSeed hDom hRng qLeaf qRo
      (reduce address off Adv) (reduce_budget address off budget))

/-- The per-row union bound, with no loss at all for an empty set of hidden rows. -/
theorem tv_le (hSeed : 0 < s) (hDom : 0 < d) (hRng : 0 < r)
    (address : Fin n → Fin d) (inj : ∀ i j, address i = address j → i = j)
    (Adv : Test n s d r) {qLeaf qRo : Nat} (budget : WithinBudget ⟨qLeaf,qRo⟩ Adv) :
    QProb.le (SampleDist.tv (real hSeed hRng address Adv) (ideal hRng Adv))
      (roPrfAdvBound (n*qRo) s hSeed) := by
  cases n with
  | zero =>
    apply sampleDist_tv_zero_le
    unfold real
    rw [salts]
    refine tv_zero_trans (sampleDist_pure_bind_tv_zero _ _) ?_
    exact empty_caches hRng address _ Adv (fun _ => none)
  | succ n =>
    refine QProb.le_trans (tv_le_direct hSeed hDom hRng address inj Adv budget) ?_
    change qRo * s ≤ ((n+1)*qRo)*s
    rw [Nat.add_mul, Nat.one_mul]
    exact Nat.mul_le_mul_right s (Nat.le_add_left _ _)

/-! ## Untagged rows

For a hash input consisting only of a salt and a payload, equal payloads may
occur at different positions. Here the observation is a function of the entire
digest vector and may make adaptive queries to the same public random oracle.
Replacing one digest at a time charges for queries in the observation and for
every other as yet unreplaced digest. The latter charge accounts for equal salts
at equal payloads, even in the absence of a single public query.
-/

abbrev Observer (n s d r : Nat) := (Fin n → Fin r) → Test 0 s d r

@[expose] def prepend (a : Fin r) (t : Fin n → Fin r) : Fin (n+1) → Fin r :=
  Fin.cases (motive := fun _ => Fin r) a t

/-- Fill the leaf vector by evaluating each preimage through the public cache. -/
@[expose] def fill : {n : Nat} → (Fin n → Fin d) → (Fin n → Fin s) →
    Observer n s d r → Test 0 s d r
  | 0, _, _, observe => observe Fin.elim0
  | _ + 1, address, salt, observe =>
    .query (.inr (salt 0, address 0)) fun y =>
      fill (fun i => address i.succ) (fun i => salt i.succ) (fun v => observe (prepend y v))

@[expose] def publicEval (hr : 0 < r) (t : Test 0 s d r) : SampleDist Bool :=
  realAt hr Fin.elim0 t Fin.elim0

/-- Real experiment for arbitrary payloads, with independent uniform salts. -/
@[expose] def realAll (hs : 0 < s) (hr : 0 < r) (address : Fin n → Fin d)
    (observe : Observer n s d r) : SampleDist Bool :=
  (salts hs n).bind fun salt => publicEval hr (fill address salt observe)

/-- Ideal experiment. The observer receives independent, uniform leaf digests. -/
@[expose] def idealAll (hr : 0 < r) (observe : Observer n s d r) : SampleDist Bool :=
  (salts hr n).bind fun v => publicEval hr (observe v)

private theorem salts_bind_succ (hs : 0 < s) (n : Nat)
    (f : (Fin (n+1) → Fin s) → SampleDist Bool) :
    (SampleDist.tv ((salts hs (n+1)).bind f)
      ((uniformFin s hs).bind fun a => (salts hs n).bind fun t => f (prepend a t))).num = 0 := by
  rw [salts]
  refine tv_zero_trans (sampleDist_bind_assoc_tv_zero _ _ _) ?_
  exact sampleDist_bind_inner_congr_tv_zero _ fun a _ =>
    sampleDist_map_bind_tv_zero (salts hs n) (prepend a) f

private def liftPublic : Test 0 s d r → Test 1 s d r
  | .pure b => .pure b
  | .query (.inl i) _ => Fin.elim0 i
  | .query (.inr ax) cont => .query (.inr ax) fun y => liftPublic (cont y)

private def first (t : Fin r → Test 0 s d r) : Test 1 s d r :=
  .query (.inl 0) fun y => liftPublic (t y)

private theorem liftPublic_budget {t : Test 0 s d r} {B : OracleBudget}
    (ht : WithinBudget B t) : WithinBudget B (liftPublic t) := by
  induction ht with
  | pure B b => exact .pure B b
  | queryLeft i _ _ _ => exact Fin.elim0 i
  | queryRight ax cont _ ih => exact .queryRight ax _ ih

private theorem fill_budget {q : Nat} (address : Fin n → Fin d) (salt : Fin n → Fin s)
    (observe : Observer n s d r) (budget : ∀ v, WithinBudget ⟨0,q⟩ (observe v)) :
    WithinBudget ⟨0,q+n⟩ (fill address salt observe) := by
  induction n with
  | zero => exact budget _
  | succ n ih =>
    rw [fill]
    exact .queryRight _ _ (fun y => ih _ _ _ (fun v => budget (prepend y v)))

private theorem route_lift (x : Fin d) (k : Fin 1 → Fin s) (t : Test 0 s d r) :
    route (fun _ => x) k (liftPublic t) = route Fin.elim0 Fin.elim0 t := by
  induction t with
  | pure b => rfl
  | query op cont ih =>
    cases op with
    | inl i => exact Fin.elim0 i
    | inr ax =>
      rcases ax with ⟨a,z⟩
      simp only [liftPublic, route]
      exact congrArg (OracleComp.query _) (funext ih)

private theorem real_first (hs : 0 < s) (hr : 0 < r) (x : Fin d)
    (t : Fin r → Test 0 s d r) :
    (SampleDist.tv (real hs hr (fun _ => x) (first t))
      ((uniformFin s hs).bind fun a =>
        publicEval hr (.query (.inr (a,x)) t))).num = 0 := by
  unfold real
  refine tv_zero_trans (salts_bind_succ hs 0 _) ?_
  refine sampleDist_bind_inner_congr_tv_zero _ fun a _ => ?_
  rw [salts]
  refine tv_zero_trans (sampleDist_pure_bind_tv_zero _ _) ?_
  simp only [realAt, publicEval, first, route, route_lift, prepend, Fin.cases_zero]
  exact sampleDist_tv_self _

private theorem ideal_lift (hr : 0 < r) (t : Test 0 s d r)
    (f : RoCache 1 r) (c : RoCache (s*d) r) :
    (SampleDist.tv (((parHandler (lazyRoHandler 1 r hr) (lazyPairRoHandler s d r hr)).evalFrom
        (f,c) (liftPublic t)).map Prod.snd)
      (((lazyRoHandler (s*d) r hr).evalFrom c (route Fin.elim0 Fin.elim0 t)).map Prod.snd)).num =
      0 := by
  induction t generalizing c with
  | pure b => exact sampleDist_tv_self _
  | query op cont ih =>
    cases op with
    | inl i => exact Fin.elim0 i
    | inr ax =>
      rcases ax with ⟨a,x⟩
      dsimp only [route, liftPublic, OracleHandler.evalFrom, lazyRoHandler, parHandler,
        lazyPairRoHandler]
      cases c (packSeedDom a x) with
      | some y =>
        simp only [pure_map]
        exact onHit _ _ _ _ (ih y c)
      | none =>
        simp only [map_map]
        refine onMiss (uniformFin r hr) _ _ _ _ fun y => ?_
        exact ih y _

private theorem ideal_first (hr : 0 < r) (t : Fin r → Test 0 s d r) :
    (SampleDist.tv (ideal hr (first t))
      ((uniformFin r hr).bind fun y => publicEval hr (t y))).num = 0 := by
  dsimp only [first, ideal, OracleHandler.evalFrom, parHandler, lazyRoHandler]
  simp only [map_map]
  refine tv_zero_trans (sampleDist_bind_map_tv_zero _ _ Prod.snd) ?_
  refine tv_zero_trans (sampleDist_map_bind_tv_zero (uniformFin r hr) _ _) ?_
  exact sampleDist_bind_inner_congr_tv_zero _ fun y _ => ideal_lift hr (t y) _ _

private theorem swap_first (hs : 0 < s) (hd : 0 < d) (hr : 0 < r)
    (x : Fin d) (t : Fin r → Test 0 s d r) {q : Nat}
    (budget : ∀ y, WithinBudget ⟨0,q⟩ (t y)) :
    QProb.le (SampleDist.tv
      ((uniformFin s hs).bind fun a => publicEval hr (.query (.inr (a,x)) t))
      ((uniformFin r hr).bind fun y => publicEval hr (t y)))
      (roPrfAdvBound q s hs) := by
  refine sampleDist_tv_le_of_zero_left (sampleDist_tv_zero_symm (real_first hs hr x t)) ?_
  refine sampleDist_tv_le_of_zero_right (ideal_first hr t) ?_
  exact tv_le_direct hs hd hr (fun _ => x) (fun i j _ => by omega) (first t)
    (qLeaf := 1) (.queryLeft 0 _ fun y => liftPublic_budget (budget y))

private theorem first_hop (hs : 0 < s) (hd : 0 < d) (hr : 0 < r)
    (address : Fin (n+1) → Fin d) (observe : Observer (n+1) s d r)
    {q : Nat} (budget : ∀ v, WithinBudget ⟨0,q⟩ (observe v)) :
    QProb.le (SampleDist.tv (realAll hs hr address observe)
      ((uniformFin r hr).bind fun y =>
        realAll hs hr (fun i => address i.succ) (fun v => observe (prepend y v))))
      (roPrfAdvBound (q+n) s hs) := by
  let t := fun (u : Fin n → Fin s) (y : Fin r) =>
    fill (fun i : Fin n => address i.succ) u (fun v => observe (prepend y v))
  unfold realAll
  refine sampleDist_tv_le_of_zero_left (salts_bind_succ hs n _) ?_
  refine sampleDist_tv_le_of_zero_left (sampleDist_bind_comm_tv_zero
    (uniformFin s hs) (salts hs n)
    (fun a u => publicEval hr (fill address (prepend a u) observe))) ?_
  refine sampleDist_tv_le_of_zero_right (sampleDist_bind_comm_tv_zero
    (salts hs n) (uniformFin r hr) (fun u y => publicEval hr (t u y))) ?_
  refine sampleDist_tv_bind_le_of_pointwise _ _ _ _ fun u _ => ?_
  exact swap_first hs hd hr (address 0) (t u)
    (fun y => fill_budget _ u _ (fun v => budget (prepend y v)))

private theorem bound_succ (hs : 0 < s) (q n : Nat) :
    QProb.le (QProb.add (roPrfAdvBound (q+n) s hs)
      (roPrfAdvBound (n*q + n*(n-1)/2) s hs))
      (roPrfAdvBound ((n+1)*q + (n+1)*((n+1)-1)/2) s hs) := by
  have he : (n+1)*q + (n+1)*((n+1)-1)/2 = (q+n) + (n*q + n*(n-1)/2) := by
    have step : (n+1)*n = n*(n-1) + 2*n := by
      cases n with
      | zero => rfl
      | succ m =>
        rw [Nat.succ_sub_one, Nat.succ_mul (m+1), Nat.mul_succ (m+1) m]
        omega
    rw [Nat.add_sub_cancel, step, Nat.add_mul, Nat.one_mul]
    omega
  rw [he]
  unfold QProb.le QProb.add Aurora.Proof.Soundcalc.ExactRat.le Aurora.Proof.Soundcalc.ExactRat.add
  simp only [roPrfAdvBound]
  rw [← Nat.add_mul, Nat.mul_assoc]
  exact Nat.le_refl _

/-- Independent salted leaves, including repeated payloads, compared to freshly
sampled digests. No distinctness premise is required. For each pair of leaves
the extra term allows for one coincidence of their salts. -/
theorem tv_le_untagged (hSeed : 0 < s) (hDom : 0 < d) (hRng : 0 < r)
    (address : Fin n → Fin d) (observe : Observer n s d r) {qRo : Nat}
    (budget : ∀ leaves, WithinBudget ⟨0,qRo⟩ (observe leaves)) :
    QProb.le (SampleDist.tv (realAll hSeed hRng address observe) (idealAll hRng observe))
      (roPrfAdvBound (n*qRo + n*(n-1)/2) s hSeed) := by
  induction n with
  | zero =>
    apply sampleDist_tv_zero_le
    unfold realAll idealAll
    rw [salts, salts]
    refine tv_zero_trans (sampleDist_pure_bind_tv_zero _ _) ?_
    exact sampleDist_tv_zero_symm (sampleDist_pure_bind_tv_zero _ _)
  | succ n ih =>
    let middle := (uniformFin r hRng).bind fun y =>
      realAll hSeed hRng (fun i : Fin n => address i.succ) (fun v => observe (prepend y v))
    refine QProb.le_trans (sampleDistTv_triangle _ middle _) ?_
    refine QProb.le_trans ?_ (bound_succ hSeed qRo n)
    refine QProb.add_le_add (first_hop hSeed hDom hRng address observe budget) ?_
    unfold idealAll
    refine sampleDist_tv_le_of_zero_right (sampleDist_tv_zero_symm
      (salts_bind_succ hRng n _)) ?_
    exact sampleDist_tv_bind_le_of_pointwise _ _ _ _ fun y _ =>
      ih (fun i => address i.succ) (fun v => observe (prepend y v))
        (fun v => budget (prepend y v))

/-- Two equal payloads, two possible salts and two possible digests. Comparing the
two leaf digests without making any public query has a positive distinguishing
advantage. This is why the untagged bound includes a salt collision term. -/
theorem repeated_payload_zero_queries :
    let observe : Observer 2 2 1 2 := fun v => .pure (v 0 == v 1)
    (∀ v, WithinBudget ⟨0,0⟩ (observe v)) ∧
    0 < (SampleDist.tv (realAll (by decide) (by decide) (fun _ => 0) observe)
      (idealAll (by decide) observe)).num := by
  intro observe
  refine ⟨fun v => .pure _ _, ?_⟩
  simp only [observe, realAll, idealAll, salts, fill, publicEval, realAt, route,
    OracleHandler.evalFrom, lazyRoHandler, SampleDist.bind_def]
  decide

/-! ## Reading distinct keys of a uniform table, and salt collisions

A Merkle root and the Fiat–Shamir query set it fixes can depend on every leaf digest
`H (salt i, payload i)` of an unindexed salted leaf oracle `H`. Two facts let a proof
sample those digests first. Reading `n` distinct keys of a uniform table is the same
as drawing `n` fresh values and installing them at those keys
(`salts_swap_at_keys_tv_zero`). Keys built from distinct salts are distinct, and two
experiments over uniform salts that agree whenever the salts are distinct differ by at
most `n(n-1)/2` over the salt space (`salts_bind_tv_of_nodup`). -/

/-- Overwrite entry `k` of a total function table `H : Fin m → Fin r` with `y`. -/
@[expose] def updateTable {m r : Nat} (H : Fin m → Fin r) (k : Fin m) (y : Fin r) :
    Fin m → Fin r :=
  fun idx => if idx = k then y else H idx

/-- Install `n` key-value pairs `(K 0, v 0), ..., (K (n-1), v (n-1))` into `H` (`K 0` outermost). -/
@[expose] def installKeys {m r : Nat} :
    {n : Nat} → (Fin m → Fin r) → (Fin n → Fin m) → (Fin n → Fin r) → (Fin m → Fin r)
  | 0, H, _, _ => H
  | _ + 1, H, K, v =>
    updateTable (installKeys H (fun i => K i.succ) (fun i => v i.succ)) (K 0) (v 0)

theorem installKeys_at {m r : Nat} :
    ∀ {n : Nat} (H : Fin m → Fin r) (K : Fin n → Fin m) (v : Fin n → Fin r),
      (∀ i j, K i = K j → i = j) →
      ∀ j : Fin n, installKeys H K v (K j) = v j
  | 0, _, _, _, _, j => Fin.elim0 j
  | _ + 1, H, K, v, hInj, j => by
    cases j using Fin.cases with
    | zero =>
      simp [installKeys, updateTable]
    | succ j' =>
      have hNe : K j'.succ ≠ K 0 := fun h => Fin.succ_ne_zero j' (hInj j'.succ 0 h)
      simp only [installKeys, updateTable, hNe, ↓reduceIte]
      exact installKeys_at H (fun i => K i.succ) (fun i => v i.succ)
        (fun a b hab => Fin.succ_inj.mp (hInj a.succ b.succ hab)) j'

theorem installKeys_miss {m r : Nat} :
    ∀ {n : Nat} (H : Fin m → Fin r) (K : Fin n → Fin m) (v : Fin n → Fin r) (idx : Fin m),
      (∀ j : Fin n, idx ≠ K j) →
      installKeys H K v idx = H idx
  | 0, H, _, _, _, _ => rfl
  | _ + 1, H, K, v, idx, hMiss => by
    simp only [installKeys, updateTable, hMiss 0, ↓reduceIte]
    exact installKeys_miss H (fun i => K i.succ) (fun i => v i.succ) idx
      (fun j => hMiss j.succ)

theorem salts_swap_one_tv_zero {r : Nat} (hr : 0 < r) :
    ∀ (m : Nat) (k : Fin m)
      (f : Fin r → (Fin m → Fin r) → SampleDist Bool),
      (SampleDist.tv
        ((salts hr m).bind fun H => f (H k) H)
        ((salts hr m).bind fun H =>
          (uniformFin r hr).bind fun y => f y (updateTable H k y))).num = 0
  | 0, k, _ => Fin.elim0 k
  | m + 1, k, f => by
    refine tv_zero_trans (salts_bind_succ hr m _) ?_
    refine tv_zero_trans ?_ (sampleDist_tv_zero_symm (salts_bind_succ hr m _))
    cases k using Fin.cases with
    | zero =>
      have hUpd0 : ∀ (a y : Fin r) (t : Fin m → Fin r),
          updateTable (prepend a t) 0 y = prepend y t := by
        intro a y t; funext idx
        cases idx using Fin.cases with
        | zero => rfl
        | succ i =>
          have hNe : i.succ ≠ 0 := Fin.succ_ne_zero i
          simp [updateTable, hNe, prepend]
      have hDropA :
          (SampleDist.tv
            ((uniformFin r hr).bind fun a =>
              (salts hr m).bind fun t =>
                (uniformFin r hr).bind fun y => f y (updateTable (prepend a t) 0 y))
            ((salts hr m).bind fun t =>
              (uniformFin r hr).bind fun y => f y (prepend y t))).num = 0 := by
        have hRew : (fun a : Fin r => (salts hr m).bind fun t =>
            (uniformFin r hr).bind fun y => f y (updateTable (prepend a t) 0 y)) =
            (fun _ : Fin r => (salts hr m).bind fun t =>
              (uniformFin r hr).bind fun y => f y (prepend y t)) := by
          funext a; simp only [hUpd0]
        rw [hRew]
        exact bind_const (uniformFin r hr) _
      refine tv_zero_trans ?_ (sampleDist_tv_zero_symm hDropA)
      exact sampleDist_bind_comm_tv_zero (uniformFin r hr) (salts hr m)
        (fun a t => f a (prepend a t))
    | succ k' =>
      have hUpdSucc : ∀ (a y : Fin r) (t : Fin m → Fin r),
          updateTable (prepend a t) k'.succ y = prepend a (updateTable t k' y) := by
        intro a y t; funext idx
        cases idx using Fin.cases with
        | zero =>
          have hNe : (0 : Fin (m + 1)) ≠ k'.succ := (Fin.succ_ne_zero k').symm
          simp [updateTable, hNe, prepend]
        | succ i =>
          have hIff : i.succ = k'.succ ↔ i = k' := ⟨Fin.succ_inj.mp, congrArg Fin.succ⟩
          simp [updateTable, hIff, prepend]
      refine sampleDist_bind_inner_congr_tv_zero (uniformFin r hr) fun a _ => ?_
      have key := salts_swap_one_tv_zero hr m k' (fun y t => f y (prepend a t))
      simp only [prepend] at hUpdSucc key ⊢
      simpa only [hUpdSucc, Fin.cases_succ] using key

/-- Multi-key eager table swap: reading `n` distinct keys `K 0, ..., K (n-1)` from a uniform table
`H ← salts hr m` has `0` TV distance to sampling `v ← salts hr n` independently and installing
`K i ↦ v i` into `H`. -/
theorem salts_swap_at_keys_tv_zero {m r : Nat} (hr : 0 < r) :
    ∀ {n : Nat} (K : Fin n → Fin m),
      (∀ i j, K i = K j → i = j) →
      ∀ (g : (Fin n → Fin r) → (Fin m → Fin r) → SampleDist Bool),
        (SampleDist.tv
          ((salts hr m).bind fun H => g (fun i => H (K i)) H)
          ((salts hr m).bind fun H =>
            (salts hr n).bind fun v => g v (installKeys H K v))).num = 0
  | 0, K, _, g => by
    have hElim : ∀ H : Fin m → Fin r, (fun i : Fin 0 => H (K i)) = Fin.elim0 :=
      fun _ => funext fun i => Fin.elim0 i
    refine sampleDist_bind_inner_congr_tv_zero (salts hr m) fun H _ => ?_
    rw [salts, hElim H]
    exact sampleDist_tv_zero_symm (sampleDist_pure_bind_tv_zero Fin.elim0 (fun v => g v H))
  | n + 1, K, hInj, g => by
    let K' : Fin n → Fin m := fun i => K i.succ
    have hInj' : ∀ i j, K' i = K' j → i = j :=
      fun i j h => Fin.succ_inj.mp (hInj i.succ j.succ h)
    have hSplitVec : ∀ H : Fin m → Fin r,
        (fun i : Fin (n + 1) => H (K i)) = prepend (H (K 0)) (fun i => H (K' i)) := by
      intro H; funext i; cases i using Fin.cases <;> rfl
    have hMiss0 : ∀ (H : Fin m → Fin r) (y : Fin r),
        (fun i : Fin n => updateTable H (K 0) y (K' i)) = (fun i => H (K' i)) := by
      intro H y; funext i
      have hNe : K' i ≠ K 0 := fun h => Fin.succ_ne_zero i (hInj i.succ 0 h)
      simp [updateTable, hNe]
    have hStep1 := salts_swap_one_tv_zero hr m (K 0)
      (fun y H₁ => g (prepend y (fun i => H₁ (K' i))) H₁)
    have hLhs :
        ((salts hr m).bind fun H => g (fun i => H (K i)) H) =
        ((salts hr m).bind fun H => g (prepend (H (K 0)) (fun i => H (K' i))) H) := by
      congr 1; funext H; rw [hSplitVec H]
    rw [hLhs]
    refine tv_zero_trans hStep1 ?_
    have hCleanMiss :
        ((salts hr m).bind fun H =>
          (uniformFin r hr).bind fun y =>
            g (prepend y (fun i => updateTable H (K 0) y (K' i))) (updateTable H (K 0) y)) =
        ((salts hr m).bind fun H =>
          (uniformFin r hr).bind fun y =>
            g (prepend y (fun i => H (K' i))) (updateTable H (K 0) y)) := by
      congr 1; funext H; congr 1; funext y; rw [hMiss0 H y]
    rw [hCleanMiss]
    refine tv_zero_trans (sampleDist_bind_comm_tv_zero (salts hr m) (uniformFin r hr) _) ?_
    refine tv_zero_trans
      (sampleDist_bind_inner_congr_tv_zero (uniformFin r hr) fun y _ =>
        salts_swap_at_keys_tv_zero hr K' hInj'
          (fun v' H₂ => g (prepend y v') (updateTable H₂ (K 0) y))) ?_
    refine tv_zero_trans (sampleDist_bind_comm_tv_zero (uniformFin r hr) (salts hr m) _) ?_
    refine sampleDist_bind_inner_congr_tv_zero (salts hr m) fun H _ => ?_
    exact sampleDist_tv_zero_symm
      (salts_bind_succ hr n (fun v => g v (installKeys H K v)))

/-- Boolean duplicate-salt detector on `Fin n → Fin s`. -/
@[expose] def hasDupSalt {s : Nat} : {n : Nat} → (Fin n → Fin s) → Bool
  | 0, _ => false
  | n + 1, r =>
    ((finRange n).any fun i => decide (r i.succ = r 0)) ||
      hasDupSalt (fun i => r i.succ)

theorem hasDupSalt_false_inj {s : Nat} :
    ∀ {n : Nat} (r : Fin n → Fin s),
      hasDupSalt r = false → ∀ i j : Fin n, r i = r j → i = j
  | 0, _, _, i, _, _ => Fin.elim0 i
  | n + 1, r, hNoDup, i, j, hEq => by
    obtain ⟨hHead, hTail⟩ := Bool.or_eq_false_iff.mp hNoDup
    have hNeZero : ∀ k : Fin n, r k.succ ≠ r 0 := by
      intro k hk
      have hAny : ((finRange n).any fun u => decide (r u.succ = r 0)) = true :=
        List.any_eq_true.mpr ⟨k, mem_finRange k, decide_eq_true hk⟩
      exact Bool.false_ne_true (hHead.symm.trans hAny)
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => rfl
      | succ j' => exact False.elim (hNeZero j' hEq.symm)
    | succ i' =>
      cases j using Fin.cases with
      | zero => exact False.elim (hNeZero i' hEq)
      | succ j' =>
        exact congrArg Fin.succ
          (hasDupSalt_false_inj (fun u => r u.succ) hTail i' j' hEq)

private theorem sampleDist_bool_tv_num_le_den (d₁ d₂ : SampleDist Bool) :
    (SampleDist.tv d₁ d₂).num ≤ 2 * d₁.card * d₂.card := by
  have hNodupTF : VecNodup [true, false] :=
    .cons (fun h => by simp at h) (.cons (fun h => by cases h) .nil)
  have hCountTF : ∀ d : SampleDist Bool,
      countIn true d.vals + countIn false d.vals = d.card := by
    intro d
    have hLen : d.vals.length = d.card := by
      rw [SampleDist.vals, List.length_map, length_finRange_eq]
    rw [← hLen]
    induction d.vals with
    | nil => rfl
    | cons b bs ih =>
      cases b <;> simp only [countIn, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false,
        List.length_cons] <;> omega
  unfold SampleDist.tv
  dsimp only
  have hSub :
      listSumNat ((dedupList (d₁.vals ++ d₂.vals)).map fun x =>
        absDiff (countIn x d₁.vals * d₂.card) (countIn x d₂.vals * d₁.card)) ≤
      listSumNat ([true, false].map fun x =>
        absDiff (countIn x d₁.vals * d₂.card) (countIn x d₂.vals * d₁.card)) := by
    apply Nat.le_of_eq
    apply listSumNat_map_eq_of_support _ (dedupList (d₁.vals ++ d₂.vals)) [true, false]
      (nodup_dedupList _) hNodupTF
    intro y hne
    constructor
    · intro _; cases y <;> simp
    · intro _
      by_cases hy : y ∈ d₁.vals ++ d₂.vals
      · exact (mem_dedupList_iff y _).mpr hy
      · exfalso
        rw [countIn_eq_zero_of_not_mem y (fun h => hy (List.mem_append_left _ h)),
            countIn_eq_zero_of_not_mem y (fun h => hy (List.mem_append_right _ h))] at hne
        simp [absDiff] at hne
  refine Nat.le_trans hSub ?_
  simp only [List.map_cons, List.map_nil, listSumNat, Nat.add_zero]
  have c1 := hCountTF d₁
  have c2 := hCountTF d₂
  have hA : absDiff (countIn true d₁.vals * d₂.card) (countIn true d₂.vals * d₁.card) ≤
      countIn true d₁.vals * d₂.card + countIn true d₂.vals * d₁.card := by
    unfold absDiff; omega
  have hB : absDiff (countIn false d₁.vals * d₂.card) (countIn false d₂.vals * d₁.card) ≤
      countIn false d₁.vals * d₂.card + countIn false d₂.vals * d₁.card := by
    unfold absDiff; omega
  calc
    _ ≤ (countIn true d₁.vals * d₂.card + countIn true d₂.vals * d₁.card) +
        (countIn false d₁.vals * d₂.card + countIn false d₂.vals * d₁.card) :=
          Nat.add_le_add hA hB
    _ = (countIn true d₁.vals + countIn false d₁.vals) * d₂.card +
        (countIn true d₂.vals + countIn false d₂.vals) * d₁.card := by
          rw [Nat.add_mul, Nat.add_mul]; omega
    _ = 2 * d₁.card * d₂.card := by
          rw [c1, c2, Nat.mul_comm d₂.card d₁.card, Nat.mul_assoc, Nat.two_mul]

private theorem uniformFin_bind_tv_of_badList {s : Nat} (hs : 0 < s)
    (bad : List (Fin s)) (g₁ g₂ : Fin s → SampleDist Bool)
    (hGood : ∀ a : Fin s, a ∉ bad → (SampleDist.tv (g₁ a) (g₂ a)).num = 0) :
    QProb.le
      (SampleDist.tv ((uniformFin s hs).bind g₁) ((uniformFin s hs).bind g₂))
      (roPrfAdvBound bad.length s hs) := by
  let d := uniformFin s hs
  let D1 := d.bind g₁
  let D2 := d.bind g₂
  let P1 := d.period g₁
  let P2 := d.period g₂
  let supp := dedupList (D1.vals ++ D2.vals)
  have hNodup : VecNodup supp := nodup_dedupList _
  have hValsD : d.vals = finRange s := List.map_id _
  have hCardD : d.card = s := rfl
  have hCount1 : ∀ x : Bool,
      countIn x D1.vals =
        listSumNat (d.vals.map fun a => countIn x (g₁ a).vals * (P1 / (g₁ a).card)) := by
    intro x
    rw [← mass_count_local, bind_mass_local]
    unfold SampleDist.mass
    refine congrArg listSumNat (List.map_congr_left fun a _ => ?_)
    rw [← mass_count_local]
    rfl
  have hCount2 : ∀ x : Bool,
      countIn x D2.vals =
        listSumNat (d.vals.map fun a => countIn x (g₂ a).vals * (P2 / (g₂ a).card)) := by
    intro x
    rw [← mass_count_local, bind_mass_local]
    unfold SampleDist.mass
    refine congrArg listSumNat (List.map_congr_left fun a _ => ?_)
    rw [← mass_count_local]
    rfl
  have hExactNum :
      (SampleDist.tv D1 D2).num ≤
        listSumNat (d.vals.map fun a =>
          listSumNat (supp.map fun x =>
            absDiff
              (countIn x (g₁ a).vals * (P1 / (g₁ a).card) * (s * P2))
              (countIn x (g₂ a).vals * (P2 / (g₂ a).card) * (s * P1)))) := by
    unfold SampleDist.tv
    dsimp only
    rw [← listSumNat_map_swap]
    apply listSumNat_map_le
    intro x _
    have hC1 : D1.card = s * P1 := rfl
    have hC2 : D2.card = s * P2 := rfl
    rw [hCount1 x, hCount2 x, hC1, hC2,
        ← listSumNat_map_mul_right, ← listSumNat_map_mul_right]
    exact absDiff_sum_le d.vals _ _
  have hRow : ∀ a ∈ d.vals,
      listSumNat (supp.map fun x =>
        absDiff
          (countIn x (g₁ a).vals * (P1 / (g₁ a).card) * (s * P2))
          (countIn x (g₂ a).vals * (P2 / (g₂ a).card) * (s * P1))) ≤
      (if memBool a bad then 1 else 0) * (2 * s * P1 * P2) := by
    intro a ha
    have hC1 : (g₁ a).card * (P1 / (g₁ a).card) = P1 := Nat.mul_div_cancel' (period_dvd_local ha)
    have hC2 : (g₂ a).card * (P2 / (g₂ a).card) = P2 := Nat.mul_div_cancel' (period_dvd_local ha)
    let mult := s * (P1 / (g₁ a).card) * (P2 / (g₂ a).card)
    have hFactor : ∀ x : Bool,
        absDiff
          (countIn x (g₁ a).vals * (P1 / (g₁ a).card) * (s * P2))
          (countIn x (g₂ a).vals * (P2 / (g₂ a).card) * (s * P1)) =
        absDiff (countIn x (g₁ a).vals * (g₂ a).card) (countIn x (g₂ a).vals * (g₁ a).card) * mult := by
      intro x
      rw [← absDiff_mul_right]
      congr 1
      · dsimp only [mult]
        calc
          countIn x (g₁ a).vals * (P1 / (g₁ a).card) * (s * P2)
              = countIn x (g₁ a).vals * (P1 / (g₁ a).card) *
                  (s * ((g₂ a).card * (P2 / (g₂ a).card))) := by rw [hC2]
          _ = countIn x (g₁ a).vals * (g₂ a).card *
                (s * (P1 / (g₁ a).card) * (P2 / (g₂ a).card)) := by ac_rfl
      · dsimp only [mult]
        calc
          countIn x (g₂ a).vals * (P2 / (g₂ a).card) * (s * P1)
              = countIn x (g₂ a).vals * (P2 / (g₂ a).card) *
                  (s * ((g₁ a).card * (P1 / (g₁ a).card))) := by rw [hC1]
          _ = countIn x (g₂ a).vals * (g₁ a).card *
                (s * (P1 / (g₁ a).card) * (P2 / (g₂ a).card)) := by ac_rfl
    have hSumEq :
        listSumNat (supp.map fun x =>
          absDiff
            (countIn x (g₁ a).vals * (P1 / (g₁ a).card) * (s * P2))
            (countIn x (g₂ a).vals * (P2 / (g₂ a).card) * (s * P1))) =
        (SampleDist.tv (g₁ a) (g₂ a)).num * mult := by
      have hMap :
          (supp.map fun x =>
            absDiff
              (countIn x (g₁ a).vals * (P1 / (g₁ a).card) * (s * P2))
              (countIn x (g₂ a).vals * (P2 / (g₂ a).card) * (s * P1))) =
          supp.map (fun x =>
            absDiff (countIn x (g₁ a).vals * (g₂ a).card) (countIn x (g₂ a).vals * (g₁ a).card) * mult) :=
        List.map_congr_left fun x _ => hFactor x
      rw [hMap, listSumNat_map_mul_right]
      congr 1
      have hIn1 : ∀ x ∈ (g₁ a).vals, x ∈ supp := fun x hx =>
        (mem_dedupList_iff x _).mpr (List.mem_append_left _ (mem_bind_vals ha hx))
      have hIn2 : ∀ x ∈ (g₂ a).vals, x ∈ supp := fun x hx =>
        (mem_dedupList_iff x _).mpr (List.mem_append_right _ (mem_bind_vals ha hx))
      apply listSumNat_map_eq_of_support _ supp (dedupList ((g₁ a).vals ++ (g₂ a).vals))
        hNodup (nodup_dedupList _)
      intro x hne
      have hMem12 : x ∈ (g₁ a).vals ∨ x ∈ (g₂ a).vals := by
        by_cases h1 : x ∈ (g₁ a).vals
        · exact Or.inl h1
        · by_cases h2 : x ∈ (g₂ a).vals
          · exact Or.inr h2
          · exfalso
            rw [countIn_eq_zero_of_not_mem x h1, countIn_eq_zero_of_not_mem x h2] at hne
            simp [absDiff] at hne
      rcases hMem12 with hx1 | hx2
      · exact ⟨fun _ => (mem_dedupList_iff x _).mpr (List.mem_append_left _ hx1), fun _ => hIn1 x hx1⟩
      · exact ⟨fun _ => (mem_dedupList_iff x _).mpr (List.mem_append_right _ hx2), fun _ => hIn2 x hx2⟩
    rw [hSumEq]
    cases hMem : memBool a bad with
    | false =>
      have hNotIn : a ∉ bad := (memBool_eq_false_iff a bad).mp hMem
      rw [hGood a hNotIn, Nat.zero_mul]
      exact Nat.zero_le _
    | true =>
      simp only [↓reduceIte, Nat.one_mul]
      calc
        (SampleDist.tv (g₁ a) (g₂ a)).num * mult
            ≤ (2 * (g₁ a).card * (g₂ a).card) * mult :=
              Nat.mul_le_mul_right mult (sampleDist_bool_tv_num_le_den (g₁ a) (g₂ a))
        _ = 2 * s * ((g₁ a).card * (P1 / (g₁ a).card)) * ((g₂ a).card * (P2 / (g₂ a).card)) := by
              dsimp only [mult]; ac_rfl
        _ = 2 * s * P1 * P2 := by rw [hC1, hC2]
  have hCountBad : ∀ bs : List (Fin s),
      listSumNat ((finRange s).map fun a => if memBool a bs then 1 else 0) ≤ bs.length := by
    intro bs
    induction bs with
    | nil => simp [memBool, listSumNat_map_const]
    | cons b rest ih =>
      have hPt : ∀ a : Fin s,
          (if memBool a (b :: rest) then 1 else 0) ≤
          (if b = a then 1 else 0) + (if memBool a rest then 1 else 0) := by
        intro a
        by_cases hba : b = a
        · subst hba; simp [memBool]
        · have hab : a ≠ b := fun e => hba e.symm
          simp [memBool, hba, hab]
      refine Nat.le_trans (listSumNat_map_le _ _ _ fun a _ => hPt a) ?_
      rw [listSumNat_map_add,
          listSumNat_map_single (finRange s) (nodup_finRange s) b (mem_finRange b) 1,
          List.length_cons, Nat.add_comm 1]
      exact Nat.add_le_add_right ih 1
  have hNumLe : (SampleDist.tv D1 D2).num ≤ bad.length * (2 * s * P1 * P2) := by
    refine Nat.le_trans hExactNum ?_
    refine Nat.le_trans (listSumNat_map_le d.vals _ _ hRow) ?_
    rw [listSumNat_map_mul_right, hValsD]
    exact Nat.mul_le_mul_right _ (hCountBad bad)
  unfold QProb.le Aurora.Proof.Soundcalc.ExactRat.le roPrfAdvBound
  have hDenD : (SampleDist.tv D1 D2).den = 2 * (s * P1) * (s * P2) := rfl
  rw [hDenD]
  calc
    (SampleDist.tv D1 D2).num * s
        ≤ bad.length * (2 * s * P1 * P2) * s := Nat.mul_le_mul_right s hNumLe
    _ = bad.length * (2 * (s * P1) * (s * P2)) := by ac_rfl

/-- Salt-collision coupling bound: any two `SampleDist Bool` continuations `f₁, f₂` over
`r ← salts hs n` that agree (`TV = 0`) whenever `hasDupSalt r = false` have total-variation
distance at most `(n * (n - 1) / 2) / s`. -/
theorem salts_bind_tv_of_nodup {s : Nat} (hs : 0 < s) :
    ∀ (n : Nat) (f₁ f₂ : (Fin n → Fin s) → SampleDist Bool),
      (∀ r : Fin n → Fin s, hasDupSalt r = false → (SampleDist.tv (f₁ r) (f₂ r)).num = 0) →
      QProb.le
        (SampleDist.tv ((salts hs n).bind f₁) ((salts hs n).bind f₂))
        (roPrfAdvBound (n * (n - 1) / 2) s hs)
  | 0, f₁, f₂, hAgree => by
    exact sampleDist_tv_zero_le
      (sampleDist_bind_inner_congr_tv_zero (salts hs 0) (fun r _ => hAgree r rfl))
  | n + 1, f₁, f₂, hAgree => by
    let L := (salts hs n).bind fun t => (uniformFin s hs).bind fun a => f₁ (prepend a t)
    let M := (salts hs n).bind fun t =>
      if hasDupSalt t then (uniformFin s hs).bind fun a => f₁ (prepend a t)
      else (uniformFin s hs).bind fun a => f₂ (prepend a t)
    let R := (salts hs n).bind fun t => (uniformFin s hs).bind fun a => f₂ (prepend a t)
    have hL0 : (SampleDist.tv ((salts hs (n + 1)).bind f₁) L).num = 0 :=
      tv_zero_trans (salts_bind_succ hs n f₁)
        (sampleDist_bind_comm_tv_zero (uniformFin s hs) (salts hs n) _)
    have hR0 : (SampleDist.tv ((salts hs (n + 1)).bind f₂) R).num = 0 :=
      tv_zero_trans (salts_bind_succ hs n f₂)
        (sampleDist_bind_comm_tv_zero (uniformFin s hs) (salts hs n) _)
    refine sampleDist_tv_le_of_zero_left hL0
      (sampleDist_tv_le_of_zero_right (sampleDist_tv_zero_symm hR0) ?_)
    have hLM : QProb.le (SampleDist.tv L M) (roPrfAdvBound n s hs) := by
      refine sampleDist_tv_bind_le_of_pointwise (salts hs n) _ _ _ fun t _ => ?_
      cases hDup : hasDupSalt t with
      | true =>
        simp only [↓reduceIte]
        exact sampleDist_tv_zero_le (sampleDist_tv_self _)
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        let bad := (finRange n).map t
        have hLenBad : bad.length = n := by rw [List.length_map, length_finRange_eq]
        suffices h : QProb.le (SampleDist.tv ((uniformFin s hs).bind fun a => f₁ (prepend a t))
            ((uniformFin s hs).bind fun a => f₂ (prepend a t))) (roPrfAdvBound bad.length s hs) by
          rwa [hLenBad] at h
        refine uniformFin_bind_tv_of_badList hs bad
          (fun a => f₁ (prepend a t)) (fun a => f₂ (prepend a t)) fun a haNot => ?_
        apply hAgree (prepend a t)
        unfold hasDupSalt
        have hTailEq : (fun i : Fin n => prepend a t i.succ) = t :=
          funext fun _ => rfl
        rw [hTailEq, hDup, Bool.or_false]
        cases hAny : ((finRange n).any fun i => decide (prepend a t i.succ = prepend a t 0)) with
        | false => rfl
        | true =>
          obtain ⟨i, _, hEq⟩ := List.any_eq_true.mp hAny
          have hti : t i = a := of_decide_eq_true hEq
          exact False.elim (haNot (List.mem_map.mpr ⟨i, mem_finRange i, hti⟩))
    have hMR : QProb.le (SampleDist.tv M R) (roPrfAdvBound (n * (n - 1) / 2) s hs) := by
      refine salts_bind_tv_of_nodup hs n _ _ fun t ht => ?_
      simp only [ht, Bool.false_eq_true, ↓reduceIte]
      exact sampleDist_tv_self _
    have hTri := QProb.le_trans (sampleDistTv_triangle L M R) (QProb.add_le_add hLM hMR)
    have hB := bound_succ hs 0 n
    simp only [Nat.mul_zero, Nat.zero_add] at hB
    exact QProb.le_trans hTri hB

end Aurora.Prob.OwlAgility.SaltedRows
