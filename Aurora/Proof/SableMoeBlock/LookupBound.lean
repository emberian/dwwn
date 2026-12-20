module
/- Released under the GNU Affero General Public License v3.0. -/

public import Aurora.Proof.SableMoeBlock.Lookup

/-! # Adaptive public-coin soundness for the two fractional sumchecks

Fix both row columns and the table multiplicities. The sender sees β and
γ before choosing either quotient. Both quotients are then fixed before
any equality challenge. The table sender may observe the complete query
tape. All sumcheck messages may depend on the preceding transcript.
-/

public section

namespace Aurora.Proof.SableMoeBlock.LogUp

open Aurora.Core.Syntax Aurora.Proof.JaggedRound Aurora.Proof.JaggedLayout
open Aurora.Proof.MBP Aurora.Proof.PresSquares Aurora.Proof.ProvableCircuit

local notation "F" => Fp61.ringModel

variable {n m : Nat}

@[expose] def pairs {α β : Type} (xs : List α) (ys : List β) : List (α × β) :=
  xs.flatMap fun x => ys.map (Prod.mk x)

private theorem pair_size {α β : Type} (xs : List α) (ys : List β) :
    (pairs xs ys).length = xs.length * ys.length := by
  unfold pairs
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.flatMap_cons, List.length_append, List.length_map, ih, List.length_cons,
      Nat.succ_mul, Nat.add_comm]

private theorem pair_count {α β : Type} (xs : List α) (ys : List β) (f : α × β → Bool) :
    ((pairs xs ys).filter f).length = countPairs xs ys (fun a b => f (a,b)) := by
  unfold pairs countPairs
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.flatMap_cons, List.filter_append, List.filter_map, List.length_append,
      List.length_map, ih, List.flatMap_cons, List.length_append]
    rfl

private theorem join_bound {α β : Type} (xs : List α) (ys : List β)
    (p : α → Bool) (f : α × β → Bool) (k a b : Nat)
    (h : (xs.filter p).length * k ≤ a * xs.length)
    (g : ∀ x, p x = false → (ys.filter (fun y => f (x,y))).length * k ≤ b * ys.length) :
    ((pairs xs ys).filter f).length * k ≤ (a+b) * (pairs xs ys).length := by
  rw [pair_count, pair_size]
  exact conditional_count_rows _ _ p _ k a b h (fun x _ => g x)

private theorem smaller {α : Type} {f g : α → Bool} (xs : List α)
    (h : ∀ x, f x = true → g x = true) : (xs.filter f).length ≤ (xs.filter g).length := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    cases e : f x with
    | true => rw [List.filter_cons_of_pos e, List.filter_cons_of_pos (h x e)]
              exact Nat.succ_le_succ ih
    | false =>
      rw [List.filter_cons_of_neg (Bool.not_eq_true _ |>.mpr e)]
      rw [List.filter_cons]
      split
      · exact Nat.le_succ_of_le ih
      · exact ih

/-- Whole adaptive challenge tapes for the first disjunct of Bad.
Uniform coin sampling is the information-theoretic game before FS. -/
theorem product_bound {n : Nat} (d : LogUpDomain n) (β γ : Fp61) (τ : Fin n → Fp61)
    (wrong : productSum F (scaled d τ) (denom d β γ) ≠ mle F d.numer τ)
    (send : Transcript Fp61 → Fp61 × Fp61) (xs : List Fp61) (nd : xs.Nodup) :
    ((coinDraws xs n).filter (fun cs =>
      checkProduct F (mle F d.numer τ) (mle F (denom d β γ)) (play send cs)
        (mle F (scaled d τ) (point F (play send cs))))).length * xs.length ≤
      2 * n * (coinDraws xs n).length :=
  jaggedPcs_sumcheck_sound F cancel_fp61 _ _ _ (fun _ => rfl) _ wrong send xs nd

/-- Whole tapes for the second disjunct, after quotient commitment. -/
theorem defect_bound {n : Nat} (d : LogUpDomain n) (β γ : Fp61)
    (wrong : ∃ i, defect d β γ i ≠ (F).zero) (xs : List Fp61) (nd : xs.Nodup) :
    ((coinDraws xs n).filter (fun cs =>
      decide (mle F (defect d β γ) (tauPoint F cs) = (F).zero))).length * xs.length ≤
      n * (coinDraws xs n).length :=
  tau_separation_bound F cancel_fp61 _ wrong xs nd

abbrev SideTape := List Fp61 × List Fp61
abbrev Tape := (Fp61 × Fp61) × SideTape × SideTape
abbrev Sender := List Fp61 → Transcript Fp61 → Fp61 × Fp61

@[expose] section
structure Strategy (n m : Nat) where
  queryQuot : Fp61 → Fp61 → Table Fp61 n
  tableQuot : Fp61 → Fp61 → Table Fp61 m
  querySend : Fp61 → Fp61 → Sender
  tableSend : Fp61 → Fp61 → SideTape → Sender
end

@[expose] def draws (xs : List Fp61) (n : Nat) :=
  pairs (coinDraws xs n) (coinDraws xs n)

@[expose] def tapes (xs : List Fp61) (n m : Nat) :=
  pairs (pairs xs xs) (pairs (draws xs n) (draws xs m))

@[expose] def side (d : LogUpDomain n) (β γ : Fp61) (send : Sender) (u : SideTape) : Bool :=
  opened ⟨β, γ, u.1, play (send u.1) u.2⟩ d

@[expose] def accept (q : LogUpDomain n) (t : LogUpDomain m) (A : Strategy n m) (r : Tape) :=
  let β := r.1.1
  let γ := r.1.2
  let x := A.queryQuot β γ
  let y := A.tableQuot β γ
  decide (cubeSum1 F x = cubeSum1 F y) &&
    side {q with quotient := x} β γ (A.querySend β γ) r.2.1 &&
    side {t with quotient := y} β γ (A.tableSend β γ r.2.1) r.2.2

private theorem side_bound (d : LogUpDomain n) (β γ : Fp61) (send : Sender)
    (xs : List Fp61) (nd : xs.Nodup) (wrong : ∃ i, defect d β γ i ≠ (F).zero) :
    ((draws xs n).filter (side d β γ send)).length * xs.length ≤ (n+2*n) * (draws xs n).length := by
  apply join_bound _ _ _ _ _ _ _ (defect_bound d β γ wrong xs nd)
  intro τ clean
  apply product_bound d β γ (tauPoint F τ) _ (send τ) xs nd
  intro eq
  have h := defect_eq d (⟨β, γ, τ, []⟩ : Coins n)
  change mle F (defect d β γ) (tauPoint F τ) =
    (F).ringSub (productSum F (scaled d (tauPoint F τ)) (denom d β γ))
      (mle F d.numer (tauPoint F τ)) at h
  rw [eq, (F).ringSub_self] at h
  exact Bool.noConfusion (clean.symm.trans (decide_eq_true h))

private theorem valid (d : LogUpDomain n) (β γ : Fp61)
    (ok : ¬∃ i, defect d β γ i ≠ (F).zero) (i : Fin n → Bool) :
    (F).mul (d.quotient i) (denom d β γ i) = d.numer i := by
  have h : defect d β γ i = (F).zero := Decidable.of_not_not (fun ne => ok ⟨i, ne⟩)
  exact ((F).neg_unique h).trans ((F).neg_neg _)

@[expose] def budget (n m : Nat) := (6*(2^n+2^m)+(2^n+2^m)) + (n+2*n + (m+2*m))

theorem adaptive_bound (q : LogUpDomain n) (t : LogUpDomain m)
    (small : n ≤ 60) (one : q.numer = fun _ => (F).one)
    (inj : ∀ i, ∀ b ∈ others q t (q.rows i), (q.rows i).pack ≠ b.pack)
    (missing : ∃ i, ∀ j, q.rows i ≠ t.rows j)
    (A : Strategy n m) (xs : List Fp61) (nd : xs.Nodup) :
    ((tapes xs n m).filter (accept q t A)).length * xs.length ≤
      budget n m * (tapes xs n m).length := by
  classical
  let bad := fun c : Fp61 × Fp61 => decide (PoleBad q t c.1 c.2)
  unfold tapes budget
  apply join_bound _ _ bad
  · rw [pair_count, pair_size]
    exact pole_bound q t small one inj xs nd _ (fun _ _ e => of_decide_eq_true e)
  rintro ⟨β,γ⟩ clean
  let Q := {q with quotient := A.queryQuot β γ}
  let T := {t with quotient := A.tableQuot β γ}
  let fail := ∃ i, defect Q β γ i ≠ (F).zero
  let first := fun u => decide fail && side Q β γ (A.querySend β γ) u
  apply join_bound _ _ first
  · by_cases h : fail
    · simpa only [first, decide_eq_true h, Bool.true_and] using
        side_bound Q β γ (A.querySend β γ) xs nd h
    · have hz : (draws xs n).filter first = [] := List.filter_eq_nil_iff.mpr
        (fun u _ e => h (of_decide_eq_true (Bool.and_eq_true_iff.mp e).1))
      rw [hz, List.length_nil, Nat.zero_mul]
      exact Nat.zero_le _
  intro u good
  by_cases h : ∃ i, defect T β γ i ≠ (F).zero
  · exact Nat.le_trans (Nat.mul_le_mul_right _ (smaller _ (fun _ e => (Bool.and_eq_true_iff.mp e).2)))
      (side_bound T β γ (A.tableSend β γ u) xs nd h)
  · have hz : (draws xs m).filter (fun v => accept q t A ((β,γ),u,v)) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro v _ e
      obtain ⟨tot, query⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp e).1
      have ok : ¬fail := fun e' => Bool.noConfusion
        (good.symm.trans (Bool.and_eq_true_iff.mpr ⟨decide_eq_true e',query⟩))
      rcases fractions_sound Q T β γ small one (of_decide_eq_true tot)
        (valid Q β γ ok) (valid T β γ h) with all | pole
      · obtain ⟨i, hi⟩ := missing
        obtain ⟨j, hj⟩ := all i
        exact hi j hj
      · exact Bool.noConfusion (clean.symm.trans (decide_eq_true pole))
    rw [hz, List.length_nil, Nat.zero_mul]
    exact Nat.zero_le _

/-- The deterministic verifier implies the counted game predicate at
its actual coins and messages. This transfer does not assume that an
arbitrary duplex permutation produces independent uniform draws. -/
theorem accept_of_verify (perm : LogUpPerm) (o : LogUpOracle) (s : LogUpStatement)
    (p : LogUpProof) (q : LogUpDomain s.queryBits) (t : LogUpDomain s.tableBits)
    (A : Strategy s.queryBits s.tableBits) (β γ : Fp61) (u v : SideTape)
    (binding : LogUpBound perm o s p {q with quotient := A.queryQuot β γ}
      {t with quotient := A.tableQuot β γ})
    (query : coins perm s p false =
      ⟨β, γ, u.1, play (A.querySend β γ u.1) u.2⟩)
    (table : coins perm s p true =
      ⟨β, γ, v.1, play (A.tableSend β γ u v.1) v.2⟩)
    (ok : verifyLogUp perm o s p = true) :
    accept q t A ((β,γ),u,v) = true := by
  simp only [verifyLogUp, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨_, totals⟩, cq⟩, ct⟩ := ok
  have qok := opened_of_check _ _ _ _ _ _ binding.1 cq
  have tok := opened_of_check _ _ _ _ _ _ binding.2 ct
  rw [query] at qok
  rw [table] at tok
  have eq := binding.1.1.symm.trans (totals.trans binding.2.1)
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨decide_eq_true eq, qok⟩, tok⟩

/-- Realizability of the opening contract. The reference oracle evaluates
the committed tensors at arbitrary points. This construction is used only
in the proof, never in the verifier. -/
theorem realizable (perm : LogUpPerm) (s : LogUpStatement) (p : LogUpProof)
    (q : LogUpDomain s.queryBits) (t : LogUpDomain s.tableBits)
    (rows : s.tableRoot ≠ s.queryRoot) (roots : p.tableQuot ≠ p.queryQuot)
    (one : q.numer = fun _ => (F).one) :
    ∃ o, LogUpBound perm o s p q t := by
  let o : LogUpOracle := {
    total := fun root _ => if root = p.queryQuot then cubeSum1 F q.quotient
      else cubeSum1 F t.quotient
    scalar := fun {n} _ τ =>
      if h : n = s.tableBits then mle F t.numer (h ▸ τ) else (F).zero
    weighted := fun {n} root τ r =>
      if root = p.queryQuot then
        if h : n = s.queryBits then mle F (scaled q (h ▸ τ)) (h ▸ r) else (F).zero
      else
        if h : n = s.tableBits then mle F (scaled t (h ▸ τ)) (h ▸ r) else (F).zero
    denominator := fun {n} root β γ r =>
      if root = s.queryRoot then
        if h : n = s.queryBits then mle F (denom q β γ) (h ▸ r) else (F).zero
      else
        if h : n = s.tableBits then mle F (denom t β γ) (h ▸ r) else (F).zero }
  exact ⟨o, by simp [LogUpBound, Bound, o, roots, rows, one]⟩

end Aurora.Proof.SableMoeBlock.LogUp
