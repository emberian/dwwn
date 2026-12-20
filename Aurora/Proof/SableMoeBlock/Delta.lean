module
/- Released under the GNU Affero General Public License v3.0. -/

public import Aurora.Proof.SableMoeBlock.Field

/-!
# Single-token GatedDeltaNet over the Sable field

The head receives vectors after normalization and query scaling, and decay
after exponentiation. The transition is the recurrent decode branch of
catgrad's deltanet helper. An opening for the next state is a demand on a
virtual matrix. It reduces to one opening on the previous state and two
vector dots. The verifier also checks the memory read that defines delta
and the readout of the new state.
-/

public section

namespace Aurora.Proof.SableMoeBlock

open Aurora.Core.Syntax Aurora.Proof.MoeFold Aurora.Proof.MBP

local notation "F" => Fp61.ringModel

abbrev DeltaState (d : Nat) := Fin d → Fin d → Fp61

@[expose] section
structure DeltaInput (d : Nat) where
  q : Fin d → Fp61
  k : Fin d → Fp61
  v : Fin d → Fp61
  decay : Fp61
  beta : Fp61

structure DeltaResidual (d : Nat) where
  k : Fin d → Fp61
  delta : Fin d → Fp61

/-- Three demands on the incoming state, one on the outgoing virtual
state and one on the readout. These scalars require authentication by
the enclosing protocol. -/
structure DeltaOpenings where
  priorUV : Fp61
  priorKV : Fp61
  priorQV : Fp61
  nextUV : Fp61
  outV : Fp61
end

variable {d : Nat}

/-- The entire payload of residual ports, in key then delta order. -/
@[expose] def DeltaResidual.payload (r : DeltaResidual d) : Array Fp61 :=
  Array.ofFn r.k ++ Array.ofFn r.delta

theorem DeltaResidual.size_payload (r : DeltaResidual d) : r.payload.size = 2 * d := by
  simp only [payload, Array.size_append, Array.size_ofFn, Nat.two_mul]

/-- Matrix read along the key dimension. -/
@[expose] def deltaRead (s : DeltaState d) (a : Fin d → Fp61) : Fin d → Fp61 :=
  fun j => rowDot F (fun i => s i j) a

@[expose] def deltaResidual (s : DeltaState d) (x : DeltaInput d) : DeltaResidual d :=
  ⟨x.k, materializeVec fun j =>
    (F).mul x.beta ((F).ringSub (x.v j) ((F).mul x.decay (deltaRead s x.k j)))⟩

@[expose] def deltaUpdate (s : DeltaState d) (decay : Fp61) (r : DeltaResidual d) :
    DeltaState d :=
  fun i j => (F).add ((F).mul decay (s i j)) ((F).mul (r.k i) (r.delta j))

@[expose] def deltaStep (s : DeltaState d) (x : DeltaInput d) :
    DeltaState d × (Fin d → Fp61) :=
  let next := deltaUpdate s x.decay (deltaResidual s x)
  (next, deltaRead next x.q)

@[expose] def deltaEval (s : DeltaState d) (u v : Fin d → Fp61) : Fp61 :=
  rowDot F (deltaRead s u) v

/-- The scalar opening of delta is shared by both pullbacks. -/
@[expose] def deltaPullAt (decay : Fp61) (k : Fin d → Fp61) (deltaV : Fp61)
    (u : Fin d → Fp61) (prior : Fp61) : Fp61 :=
  (F).add ((F).mul decay prior) ((F).mul (rowDot F k u) deltaV)

/-- No state parameter. The verifier consumes an incoming scalar claim. -/
@[expose] def deltaPull (decay : Fp61) (r : DeltaResidual d)
    (u v : Fin d → Fp61) (prior : Fp61) : Fp61 :=
  deltaPullAt decay r.k (rowDot F r.delta v) u prior

@[expose] def deltaOpenings (s next : DeltaState d) (y u v : Fin d → Fp61)
    (x : DeltaInput d) : DeltaOpenings :=
  ⟨deltaEval s u v, deltaEval s x.k v, deltaEval s x.q v,
    deltaEval next u v, rowDot F y v⟩

/-- After opening the masked delta dot, check the memory read and both
pullbacks. The key must be the very key supplied to the memory read. -/
@[expose] def verifyDeltaAt (x : DeltaInput d) (k : Fin d → Fp61) (deltaV : Fp61)
    (u v : Fin d → Fp61) (a : DeltaOpenings) : Bool :=
  (List.finRange d).all (fun i => decide (k i = x.k i)) &&
  decide (deltaV =
    (F).mul x.beta ((F).ringSub (rowDot F x.v v) ((F).mul x.decay a.priorKV))) &&
  decide (a.nextUV = deltaPullAt x.decay k deltaV u a.priorUV) &&
  decide (a.outV = deltaPullAt x.decay k deltaV x.q a.priorQV)

/-- Four vector dots, one vector comparison, constant additional field work. -/
@[expose] def verifyDelta (x : DeltaInput d) (r : DeltaResidual d)
    (u v : Fin d → Fp61) (a : DeltaOpenings) : Bool :=
  verifyDeltaAt x r.k (rowDot F r.delta v) u v a

private theorem dot_add (a b u : Fin d → Fp61) :
    rowDot F (fun i => (F).add (a i) (b i)) u = (F).add (rowDot F a u) (rowDot F b u) := by
  simp only [rowDot_innerVec]
  exact vecDot_add_left F a b u

private theorem dot_scale (c : Fp61) (a u : Fin d → Fp61) :
    rowDot F (fun i => (F).mul c (a i)) u = (F).mul c (rowDot F a u) := by
  simp only [rowDot_innerVec]
  exact vecDot_scale_left F c a u

private theorem dot_neg (a u : Fin d → Fp61) :
    rowDot F (fun i => (F).neg (a i)) u = (F).neg (rowDot F a u) := by
  have h : (fun i => (F).neg (a i)) = (fun i => (F).mul ((F).neg (F).one) (a i)) := by
    funext i
    rw [(F).ringMul_neg_left, (F).one_mul]
  rw [h, dot_scale, (F).ringMul_neg_left, (F).one_mul]

theorem deltaResidual_dot (s : DeltaState d) (x : DeltaInput d) (v : Fin d → Fp61) :
    rowDot F (deltaResidual s x).delta v =
      (F).mul x.beta ((F).ringSub (rowDot F x.v v) ((F).mul x.decay (deltaEval s x.k v))) := by
  simp only [deltaResidual, materializeVec_eq, deltaEval, Aurora.Prelude.CommRingModel.ringSub,
    dot_scale, dot_add, dot_neg]

theorem deltaPull_exact (s : DeltaState d) (decay : Fp61) (r : DeltaResidual d)
    (u v : Fin d → Fp61) :
    deltaEval (deltaUpdate s decay r) u v = deltaPull decay r u v (deltaEval s u v) := by
  have h : deltaRead (deltaUpdate s decay r) u =
      fun j => (F).add ((F).mul decay (deltaRead s u j))
        ((F).mul (rowDot F r.k u) (r.delta j)) := by
    funext j
    unfold deltaRead deltaUpdate
    rw [dot_add, dot_scale, (F).mul_comm (rowDot F r.k u)]
    have e : (fun i => (F).mul (r.k i) (r.delta j)) =
        (fun i => (F).mul (r.delta j) (r.k i)) := funext fun _ => (F).mul_comm _ _
    rw [e, dot_scale]
  rw [deltaEval, h, dot_add, dot_scale, dot_scale]
  rfl

theorem verifyDelta_exact (s next : DeltaState d) (y : Fin d → Fp61)
    (x : DeltaInput d) (r : DeltaResidual d) (u v : Fin d → Fp61) :
    verifyDelta x r u v (deltaOpenings s next y u v x) = true ↔
      r.k = x.k ∧
      rowDot F r.delta v = rowDot F (deltaResidual s x).delta v ∧
      deltaEval next u v = deltaEval (deltaUpdate s x.decay r) u v ∧
      rowDot F y v = rowDot F (deltaRead (deltaUpdate s x.decay r) x.q) v := by
  change _ ↔ _ ∧ _ ∧ _ ∧ _ = deltaEval (deltaUpdate s x.decay r) x.q v
  simp only [verifyDelta, verifyDeltaAt, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, List.mem_finRange, true_implies, and_assoc, funext_iff]
  simp only [deltaOpenings, deltaResidual_dot, deltaPull_exact, deltaPull]

theorem verifyDelta_complete (s : DeltaState d) (x : DeltaInput d) (u v : Fin d → Fp61) :
    verifyDelta x (deltaResidual s x) u v
      (deltaOpenings s (deltaStep s x).1 (deltaStep s x).2 u v x) = true :=
  (verifyDelta_exact ..).mpr ⟨rfl, rfl, rfl, rfl⟩

private theorem dot_ext {a b : Fin d → Fp61}
    (h : ∀ v, rowDot F a v = rowDot F b v) : a = b := by
  funext j
  let e := fun i => if j = i then (F).one else (F).zero
  have he (x : Fin d → Fp61) : rowDot F x e = x j := by
    rw [rowDot_innerVec, innerVec]
    refine Eq.trans ?_ (finSum_single F j x)
    apply congrArg (finSum F)
    funext i
    unfold e
    split
    · exact (F).mul_one _
    · exact (F).mul_zero _
  exact (he a).symm.trans ((h e).trans (he b))

theorem verifyDelta_iff (s next : DeltaState d) (y : Fin d → Fp61)
    (x : DeltaInput d) (r : DeltaResidual d) :
    (∀ u v, verifyDelta x r u v (deltaOpenings s next y u v x) = true) ↔
      r = deltaResidual s x ∧ (next, y) = deltaStep s x := by
  constructor
  · intro h
    have H := fun u v => (verifyDelta_exact ..).mp (h u v)
    have er : r = deltaResidual s x := by
      have hk := (H x.k x.v).1
      have hd := dot_ext fun v => (H x.k v).2.1
      cases r
      dsimp only at hk hd
      rw [hk, hd]
      rfl
    subst r
    refine ⟨rfl, Prod.ext ?_ (dot_ext fun v => (H x.k v).2.2.2)⟩
    have rows := fun u => dot_ext fun v => (H u v).2.2.1
    funext i j
    exact congrFun (dot_ext (a := fun k => next k j)
      (b := fun k => (deltaStep s x).1 k j) fun u => congrFun (rows u) j) i
  · rintro ⟨rfl, e⟩ u v
    rw [show next = _ from congrArg Prod.fst e, show y = _ from congrArg Prod.snd e]
    exact verifyDelta_complete s x u v

open Aurora.Proof.PresSquares

private theorem split_fin (p : Fin d → Prop) [DecidablePred p] :
    (∀ i, p i) ∨ ∃ i, ¬ p i := by
  cases h : (List.finRange d).any (fun i => decide (¬p i)) with
  | false =>
    left
    intro i
    exact Decidable.byContradiction fun he =>
      List.any_eq_false.mp h i (List.mem_finRange _) (decide_eq_true he)
  | true =>
    obtain ⟨i, _, hi⟩ := List.any_eq_true.mp h
    exact .inr ⟨i, of_decide_eq_true hi⟩

private theorem dot_bad (E : List Fp61) (hn : ListNodup E)
    (hu : IsUnitDiffChallengeSet F E) (a b : Fin d → Fp61)
    (i : Fin d) (hi : a i ≠ b i)
    (p : (Fin d → Fp61) → Bool)
    (h : ∀ v, p v = true → rowDot F a v = rowDot F b v) :
    ((challengeTuples E d).filter p).length ≤ E.length ^ (d - 1) := by
  let w : SpeculativePrefillWindow Fp61 :=
    ⟨d, Nat.lt_of_le_of_lt (Nat.zero_le i.val) i.isLt, 0, fun _ => ⟨0,0,0,0⟩, a, b⟩
  have hc (x v : Fin d → Fp61) : rowDot F x v = innerVec F v x := by
    rw [rowDot_innerVec, innerVec, innerVec]
    exact congrArg (finSum F) (funext fun _ => (F).mul_comm _ _)
  refine Nat.le_trans (List.Sublist.length_le ?_)
    (speculativeWindow_multiCheat_bad_bound F w ⟨i, hi⟩ E hn hu).2
  refine List.sublist_filter_iff.mpr ⟨(challengeTuples E d).filter p, List.filter_sublist, ?_⟩
  symm
  apply List.filter_eq_self.mpr
  intro v hv
  exact decide_eq_true ((hc a v).symm.trans ((h v (List.mem_filter.mp hv).2).trans (hc b v)))

/-- A false transition fixed before sampling has at most one exceptional
slice per draw. Each of the two independent vectors ranges over |E|^d
tuples. Outside a set of at most |E|^(d-1) row vectors, at most |E|^(d-1)
column vectors pass. The rank-one test thus costs at most 2/|E| for a
nonempty challenge alphabet. This bound assumes authenticated openings. -/
theorem verifyDelta_bad_bound (E : List Fp61) (hn : ListNodup E)
    (hu : IsUnitDiffChallengeSet F E) (s next : DeltaState d) (y : Fin d → Fp61)
    (x : DeltaInput d) (r : DeltaResidual d)
    (bad : ¬ (r = deltaResidual s x ∧ (next, y) = deltaStep s x)) :
    ∃ badRow : (Fin d → Fp61) → Bool,
      ((challengeTuples E d).filter badRow).length ≤ E.length ^ (d - 1) ∧
      ∀ u, badRow u = false →
        ((challengeTuples E d).filter fun v =>
          verifyDelta x r u v (deltaOpenings s next y u v x)).length ≤ E.length ^ (d - 1) := by
  have empty : ((challengeTuples E d).filter fun _ => false).length ≤ E.length ^ (d - 1) := by
    rw [List.filter_eq_nil_iff.mpr (fun _ _ => Bool.false_ne_true)]
    exact Nat.zero_le _
  rcases split_fin (fun i => r.k i = x.k i) with hk | ⟨i, hi⟩
  · rcases split_fin (fun i => r.delta i = (deltaResidual s x).delta i) with hd | ⟨i, hi⟩
    · have er : r = deltaResidual s x := by
        cases r
        have ek := funext hk
        have ed := funext hd
        dsimp only at ek ed
        rw [ek, ed]
        rfl
      subst r
      rcases split_fin (fun i => y i = (deltaStep s x).2 i) with hy | ⟨i, hi⟩
      · rcases split_fin (fun j => ∀ i, next i j = (deltaStep s x).1 i j) with hs | ⟨j, hj⟩
        · exact False.elim (bad ⟨rfl, Prod.ext (funext fun i => funext fun j => hs j i)
            (funext hy)⟩)
        · rcases split_fin (fun i => next i j = (deltaStep s x).1 i j) with h | ⟨i, hi⟩
          · exact False.elim (hj h)
          · let a := fun k => next k j
            let b := fun k => (deltaStep s x).1 k j
            refine ⟨fun u => decide (rowDot F a u = rowDot F b u),
              dot_bad E hn hu a b i hi _ (fun _ hv => of_decide_eq_true hv), ?_⟩
            intro u good
            have neq : deltaRead next u j ≠ deltaRead (deltaStep s x).1 u j := by
              intro eq
              exact Bool.false_ne_true (good.symm.trans (decide_eq_true eq))
            exact dot_bad E hn hu (deltaRead next u) (deltaRead (deltaStep s x).1 u) j neq _
              fun _ hv => ((verifyDelta_exact ..).mp hv).2.2.1
      · exact ⟨_, empty, fun _ _ => dot_bad E hn hu y (deltaStep s x).2 i hi _
          fun _ hv => ((verifyDelta_exact ..).mp hv).2.2.2⟩
    · exact ⟨_, empty, fun _ _ => dot_bad E hn hu r.delta (deltaResidual s x).delta i hi _
        fun _ hv => ((verifyDelta_exact ..).mp hv).2.1⟩
  · refine ⟨_, empty, fun u _ => ?_⟩
    rw [List.filter_eq_nil_iff.mpr (fun v _ hv =>
      hi (congrFun ((verifyDelta_exact ..).mp hv).1 i))]
    exact Nat.zero_le _


/-- Acceptance of an incorrect committed transition at the sampled demands. -/
@[expose] def DeltaFailure (s next : DeltaState d) (y : Fin d → Fp61)
    (x : DeltaInput d) (r : DeltaResidual d) (u v : Fin d → Fp61) : Prop :=
  ¬ (r = deltaResidual s x ∧ (next,y) = deltaStep s x) ∧
    verifyDelta x r u v (deltaOpenings s next y u v x) = true

private theorem two_draw_count {α : Type} (us vs : List α)
    (a : α → Bool) (b : α → α → Bool) (k : Nat)
    (hb : ∀ u, a u = false → (vs.filter (b u)).length ≤ k) :
    (us.flatMap fun u => (vs.filter fun v => a u || b u v).map (Prod.mk u)).length ≤
      (us.filter a).length * vs.length + us.length * k := by
  induction us with
  | nil => simp
  | cons u us ih =>
    rw [List.flatMap_cons, List.length_append, List.length_map, List.length_cons,
      Nat.succ_mul, List.filter_cons]
    cases h : a u with
    | false =>
      simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte]
      exact Nat.le_trans (Nat.add_le_add (hb u h) ih)
        (Nat.le_of_eq (by rw [Nat.add_comm k, Nat.add_assoc]))
    | true =>
      simp only [Bool.true_or, ↓reduceIte, List.length_cons, Nat.succ_mul]
      apply Nat.le_trans (Nat.add_le_add (List.length_filter_le _ _) ih)
      rw [Nat.add_comm vs.length, Nat.add_assoc]
      omega

/-- Unconditional two-round soundness for fixed authenticated data.
A pair outside both exceptional events cannot pass falsely. The row
events number at most |E|^(d-1), as do the column events for every good
row. At most 2 |E|^d |E|^(d-1) out of |E|^d × |E|^d pairs are covered. -/
theorem deltaFailure_bound (E : List Fp61) (hn : ListNodup E)
    (hu : IsUnitDiffChallengeSet F E) (s next : DeltaState d) (y : Fin d → Fp61)
    (x : DeltaInput d) (r : DeltaResidual d) :
    ∃ (a : (Fin d → Fp61) → Bool) (b : (Fin d → Fp61) → (Fin d → Fp61) → Bool),
      (∀ u v, DeltaFailure s next y x r u v → (a u || b u v) = true) ∧
      ((challengeTuples E d).filter a).length ≤ E.length ^ (d - 1) ∧
      (∀ u, a u = false →
        ((challengeTuples E d).filter (b u)).length ≤ E.length ^ (d - 1)) ∧
      ((challengeTuples E d).flatMap fun u =>
        ((challengeTuples E d).filter fun v => a u || b u v).map (Prod.mk u)).length ≤
        2 * (E.length ^ d * E.length ^ (d - 1)) := by
  suffices h : ∃ (a : (Fin d → Fp61) → Bool) (b : (Fin d → Fp61) → (Fin d → Fp61) → Bool),
      (∀ u v, DeltaFailure s next y x r u v → (a u || b u v) = true) ∧
      ((challengeTuples E d).filter a).length ≤ E.length ^ (d - 1) ∧
      (∀ u, a u = false →
        ((challengeTuples E d).filter (b u)).length ≤ E.length ^ (d - 1)) by
    obtain ⟨a,b,cover,ha,hb⟩ := h
    refine ⟨a,b,cover,ha,hb,?_⟩
    apply Nat.le_trans (two_draw_count _ _ a b _ hb)
    apply Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_right _ ha) (Nat.le_refl _))
    rw [challengeTuples_length, Nat.mul_comm (E.length ^ (d - 1)), Nat.two_mul]
    exact Nat.le_refl _
  by_cases ok : r = deltaResidual s x ∧ (next,y) = deltaStep s x
  · refine ⟨fun _ => false, fun _ _ => false, fun _ _ h => False.elim (h.1 ok), ?_, ?_⟩
    all_goals
      have empty : ((challengeTuples E d).filter (fun _ => false)) = [] :=
        List.filter_eq_nil_iff.mpr (fun _ _ => Bool.false_ne_true)
      simp [empty]
  · obtain ⟨a, ha, hb⟩ := verifyDelta_bad_bound E hn hu s next y x r ok
    let b := fun u v => verifyDelta x r u v (deltaOpenings s next y u v x)
    exact ⟨a, b, fun u v h => by rw [show b u v = true from h.2, Bool.or_true], ha, hb⟩

/-- A non-symmetric state with nonunit decay and learning rate. The
last two checks reject an incorrect memory dot and an old-state readout. -/
theorem deltaStep_witness :
    let pair := fun (a b : Nat) (i : Fin 2) => Fp61.ofNat (if i.val = 0 then a else b)
    let s := fun i : Fin 2 => if i.val = 0 then pair 1 2 else pair 3 4
    let x : DeltaInput 2 := ⟨pair 3 1, pair 2 1, pair 11 18, Fp61.ofNat 2, Fp61.ofNat 3⟩
    let u := pair 4 1
    let v := pair 1 2
    let a := deltaOpenings s (deltaStep s x).1 (deltaStep s x).2 u v x
    let r := deltaResidual s x
    r.payload = #[Fp61.ofNat 2, Fp61.one, Fp61.ofNat 3, Fp61.ofNat 6] ∧
    a.nextUV = Fp61.ofNat 197 ∧ a.outV = Fp61.ofNat 157 ∧
    verifyDelta x r u v a = true ∧
    verifyDelta x r u v {a with priorKV := Fp61.ofNat 20} = false ∧
    verifyDelta x r u v {a with outV := a.priorQV} = false := by
  decide

end Aurora.Proof.SableMoeBlock
