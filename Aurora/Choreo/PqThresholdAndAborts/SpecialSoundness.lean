module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Choreo.ProtocolAndRbrTree
public import Aurora.Proof.LatticeBackends.ModuleSis

set_option autoImplicit false

public section

namespace Aurora.Choreo

open Aurora.Proof.LatticeBackends
open Aurora.Proof.MBP
open Aurora.Proof.PresSquares

variable {κ n d q B C γ β : Nat}

/-! ## Special soundness of the exact linear verification equation

The commitment here is a full module element. Equality of rounded high bits
alone would leave a rounding error in the equation below. -/

/-- Public verification at response radius `B`, before any rounding or hint encoding. -/
@[expose] def PqValid (q B : Nat) (A : ModuleSisMatrix κ n d)
    (t w : Fin κ → NegacyclicElem d) (c : NegacyclicElem d)
    (z : Fin n → NegacyclicElem d) : Prop :=
  vecInfNorm z ≤ B ∧
    ∀ i k, (q : Int) ∣ rawSis A z i k - (w i k + negacyclicMul c (t i) k)

instance (A : ModuleSisMatrix κ n d) (t w : Fin κ → NegacyclicElem d)
    (c : NegacyclicElem d) (z : Fin n → NegacyclicElem d) :
    Decidable (PqValid q B A t w c z) := by
  unfold PqValid
  infer_instance

/-- The last factor of a product can be the constant polynomial 1 even
when the coefficient type is empty. -/
private theorem pqMul_one (a : NegacyclicElem d) :
    negacyclicMul a (fun i => if i.val = 0 then 1 else 0) = a := by
  funext k
  unfold negacyclicMul
  refine Eq.trans ?_ (finSum_delta intRingModel k a)
  apply congrArg (finSum intRingModel)
  funext i
  by_cases hi : i = k
  · subst i
    simp only [Nat.le_refl, ↓reduceDIte, Nat.sub_self, ↓reduceIte, Int.mul_one]
  · have hne : i.val ≠ k.val := fun h => hi (Fin.ext h)
    have hwrap : d + k.val - i.val ≠ 0 := by omega
    rw [ite_eq_right hi]
    split
    · have hs : k.val - i.val ≠ 0 := by omega
      simp only [hs, ↓reduceIte, Int.mul_zero, intRingModel]
    · simp only [hwrap, ↓reduceIte, Int.mul_zero, Int.neg_zero, intRingModel]

theorem pqMul_comm (a b : NegacyclicElem d) : negacyclicMul a b = negacyclicMul b a := by
  have h := negacyclicMul_left_comm a b (fun i => if i.val = 0 then 1 else 0)
  rwa [pqMul_one, pqMul_one] at h

variable {A : ModuleSisMatrix κ n d} {t w : Fin κ → NegacyclicElem d}
  {c₁ c₂ : NegacyclicElem d} {z₁ z₂ : Fin n → NegacyclicElem d}

/-- Subtraction cancels the common commitment without a rank assumption,
challenge inversion, or a bound on the modulus. -/
theorem pqSignature_difference (h₁ : PqValid q B A t w c₁ z₁)
    (h₂ : PqValid q B A t w c₂ z₂) :
    vecInfNorm (vecSub z₁ z₂) ≤ 2 * B ∧
    ∀ i k, (q : Int) ∣ rawSis A (vecSub z₁ z₂) i k -
      negacyclicMul (negacyclicSub c₁ c₂) (t i) k := by
  constructor
  · rw [vecInfNorm, finMaxNat_le_iff, Nat.two_mul]
    intro j
    exact Nat.le_trans (negacyclicSub_infNorm_le _ _)
      (Nat.add_le_add ((finMaxNat_le_iff _).mp h₁.1 j) ((finMaxNat_le_iff _).mp h₂.1 j))
  · intro i k
    rw [rawSis_vecSub, pqMul_comm _ (t i), negacyclicMul_sub_right,
      pqMul_comm (t i) c₁, pqMul_comm (t i) c₂]
    have cancel (x y u v a : Int) : x - y - (u - v) = x - (a + u) - (y - (a + v)) := by
      omega
    rw [cancel _ _ _ _ (w i k)]
    exact Int.dvd_sub (h₁.2 i k) (h₂.2 i k)

/-- The column for the challenge precedes all response columns. -/
@[expose] def pqAugmentedMatrix (A : ModuleSisMatrix κ n d) (t : Fin κ → NegacyclicElem d) :
    ModuleSisMatrix κ (n + 1) d :=
  ⟨fun i => consFin (negacyclicSub (negacyclicZero d) (t i)) (A.entry i)⟩

private theorem pqAugmented_product (c : NegacyclicElem d) (z : Fin n → NegacyclicElem d)
    (i : Fin κ) (k : Fin d) :
    rawSis (pqAugmentedMatrix A t) (consFin c z) i k =
      rawSis A z i k - negacyclicMul c (t i) k := by
  change negacyclicMul (negacyclicSub (negacyclicZero d) (t i)) c k + rawSis A z i k = _
  have zero : negacyclicMul c (negacyclicZero d) k = 0 := by
    have eq : negacyclicZero d = negacyclicSub c c := by
      funext j
      exact (Int.sub_self _).symm
    rw [eq, negacyclicMul_sub_right, Int.sub_self]
  rw [pqMul_comm _ c, negacyclicMul_sub_right, zero]
  omega

private theorem pqAugmented_commit (hq : 0 < q) (h₁ : PqValid q B A t w c₁ z₁) :
    commitSis q (pqAugmentedMatrix A t) (consFin c₁ z₁) =
      fun i k => centerMod q (w i k) := by
  funext i k
  unfold commitSis
  rw [pqAugmented_product]
  have h := h₁.2 i k
  rw [Int.add_comm (w i k), ← Int.sub_sub] at h
  have he := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd h)
  have hn : (q == 0) = false := by simp only [beq_eq_false_iff_ne]; omega
  unfold centerMod
  simp only [hn, Bool.false_eq_true, ↓reduceIte, he]

/-- Distinct bounded challenges force nonzero difference modulo `q` even
when the two responses coincide. The augmented norm includes both blocks. -/
theorem pqSignature_specialSound_to_moduleSis
    (hRank : ModuleRankSafe κ) (hSlack : 2 * max (γ - β) C < q)
    (hc₁ : infNorm c₁ ≤ C) (hc₂ : infNorm c₂ ≤ C) (hne : c₁ ≠ c₂)
    (h₁ : PqValid q (γ - β) A t w c₁ z₁) (h₂ : PqValid q (γ - β) A t w c₂ z₂) :
    vecInfNorm (vecSub z₁ z₂) ≤ 2 * (γ - β) ∧
    (∀ i k, (q : Int) ∣ rawSis A (vecSub z₁ z₂) i k -
      negacyclicMul (negacyclicSub c₁ c₂) (t i) k) ∧
    IsModuleSisKernelSol q (pqAugmentedMatrix A t) (2 * max (γ - β) C)
      (vecSub (consFin c₁ z₁) (consFin c₂ z₂)) := by
  obtain ⟨norm, eq⟩ := pqSignature_difference h₁ h₂
  refine ⟨norm, eq, ?_⟩
  have bound (c : NegacyclicElem d) (z : Fin n → NegacyclicElem d)
      (hc : infNorm c ≤ C) (hz : vecInfNorm z ≤ γ - β) :
      vecInfNorm (consFin c z) ≤ max (γ - β) C := by
    change Nat.max (infNorm c) (vecInfNorm z) ≤ _
    exact Nat.max_le.mpr ⟨Nat.le_trans hc (Nat.le_max_right _ _),
      Nat.le_trans hz (Nat.le_max_left _ _)⟩
  have hq : 0 < q := Nat.lt_of_le_of_lt (Nat.zero_le _) hSlack
  exact two_transcript_moduleSis_extract_or_collision _ hRank hSlack _ _
    (bound _ _ hc₁ h₁.1) (bound _ _ hc₂ h₂.1)
    (fun e => hne (congrArg headFin e))
    ((pqAugmented_commit hq h₁).trans (pqAugmented_commit hq h₂).symm)

/-! ## Two-challenge public-coin receiver

The first challenge follows the commitment. The second follows the first
response. The receiver passes the same key and commitment to the residual
claim, whose witness supplies just the second response. -/

abbrev PqForkMsg (κ n d : Nat) :=
  (Fin κ → NegacyclicElem d) ⊕ (Fin n → NegacyclicElem d)

/-- A checked public prefix extended with the second challenge. -/
structure PqReplyStmt (κ n d : Nat) where
  key : Fin κ → NegacyclicElem d
  commitment : Fin κ → NegacyclicElem d
  first : NegacyclicElem d
  response : Fin n → NegacyclicElem d
  second : NegacyclicElem d

abbrev pqKernelPres (q B C : Nat) (A : ModuleSisMatrix κ n d) : PresObj where
  Stmt := Fin κ → NegacyclicElem d
  Meaning t := ∃ v, IsModuleSisKernelSol q (pqAugmentedMatrix A t) (2 * max B C) v
  Wit t := {v // IsModuleSisKernelSol q (pqAugmentedMatrix A t) (2 * max B C) v}

abbrev pqReplyPres (q B : Nat) (A : ModuleSisMatrix κ n d) : PresObj where
  Stmt := PqReplyStmt κ n d
  Meaning b := ∃ z, PqValid q B A b.key b.commitment b.second z
  Wit b := {z // PqValid q B A b.key b.commitment b.second z}

/-- A commitment must admit a short response to the first challenge to
remain live. A later message cannot change this condition. -/
@[expose] def pqForkLive (q B C : Nat) (A : ModuleSisMatrix κ n d)
    (t : Fin κ → NegacyclicElem d) : List (PqForkMsg κ n d × NegacyclicElem d) → Prop
  | [] => (pqKernelPres q B C A).Meaning t
  | (.inl w, c) :: _ => infNorm c ≤ C ∧ ∃ z, PqValid q B A t w c z
  | (.inr _, _) :: _ => False

variable [DecidableEq (NegacyclicElem d)]

@[expose] def pqForkReceiver (q B C : Nat) (A : ModuleSisMatrix κ n d) :
    Recv (NegacyclicElem d) (PqForkMsg κ n d)
      (pqKernelPres q B C A).Stmt (pqReplyPres q B A).Stmt where
  N := 2
  run t tr :=
    match tr with
    | [(.inl w, c₁), (.inr z₁, c₂)] =>
      if infNorm c₁ ≤ C ∧ infNorm c₂ ≤ C ∧ c₁ ≠ c₂ ∧ PqValid q B A t w c₁ z₁
      then some ⟨t, w, c₁, z₁, c₂⟩
      else none
    | _ => none

private theorem pqFork_spec {tr : List (PqForkMsg κ n d × NegacyclicElem d)}
    {b : PqReplyStmt κ n d} (h : (pqForkReceiver q B C A).run t tr = some b) :
    ∃ w c₁ z₁ c₂, tr = [(.inl w, c₁), (.inr z₁, c₂)] ∧ b = ⟨t, w, c₁, z₁, c₂⟩ ∧
      infNorm c₁ ≤ C ∧ infNorm c₂ ≤ C ∧ c₁ ≠ c₂ ∧ PqValid q B A t w c₁ z₁ := by
  dsimp only [pqForkReceiver] at h
  split at h
  · split at h
    · rename_i ok
      exact ⟨_, _, _, _, rfl, (Option.some.inj h).symm, ok⟩
    · cases h
  · cases h

/-- On a false kernel claim, two distinct live first challenges would
contradict special soundness. The bound holds constructively even for
double-negated liveness. -/
theorem pqFork_live_count_le (hRank : ModuleRankSafe κ) (hSlack : 2 * max B C < q)
    (p : List (PqForkMsg κ n d × NegacyclicElem d)) (m : PqForkMsg κ n d)
    (dead : ¬ pqForkLive q B C A t p)
    (coins : List (NegacyclicElem d)) (nd : ListNodup coins)
    (live : ∀ c ∈ coins, ¬¬ pqForkLive q B C A t (p ++ [(m, c)])) :
    coins.length ≤ if p.length = 0 then 1 else 0 := by
  cases p with
  | cons head tail =>
    cases coins with
    | nil => exact Nat.zero_le _
    | cons c cs =>
      apply False.elim
      apply live c (.head _)
      rcases head with ⟨u, r⟩
      cases u <;> exact dead
  | nil =>
    cases coins with
    | nil => exact Nat.zero_le _
    | cons c₁ cs =>
      cases cs with
      | nil => exact Nat.le_refl 1
      | cons c₂ cs =>
        have ne : c₁ ≠ c₂ := fun e => nd.1 (List.mem_cons.mpr (Or.inl e))
        apply False.elim
        apply live c₁ (.head _)
        intro h₁
        apply live c₂ (.tail _ (.head _))
        intro h₂
        cases m with
        | inr => exact h₁
        | inl w =>
          obtain ⟨hc₁, z₁, hz₁⟩ := h₁
          obtain ⟨hc₂, z₂, hz₂⟩ := h₂
          exact dead ⟨_, (pqSignature_specialSound_to_moduleSis (γ := B) (β := 0)
            hRank hSlack hc₁ hc₂ ne hz₁ hz₂).2.2⟩

/-- The source witness contains its full kernel certificate. The residual
witness must establish validity for the distinct second challenge. -/
@[expose] def pqRbrGhost (A : ModuleSisMatrix κ n d)
    (hRank : ModuleRankSafe κ) (hSlack : 2 * max B C < q) :
    RbrGhost (pqKernelPres q B C A) (pqReplyPres q B A) (pqForkReceiver q B C A) where
  Live := pqForkLive q B C A
  badCard i := if i = 0 then 1 else 0
  doomed_init _ h := h
  accept_live _ _ _ _ ran _ := by
    obtain ⟨_, _, _, _, rfl, rfl, hc, _, _, hv⟩ := pqFork_spec ran
    exact ⟨hc, _, hv⟩
  flip_bound _ p m _ dead coins nd live := pqFork_live_count_le hRank hSlack p m dead coins nd live
  pullWit t tr b ran y := ⟨vecSub (consFin b.first b.response) (consFin b.second y.val), by
    obtain ⟨w, c₁, z₁, c₂, rfl, rfl, hc₁, hc₂, ne, hz₁⟩ := pqFork_spec ran
    exact (pqSignature_specialSound_to_moduleSis (γ := B) (β := 0)
      hRank hSlack hc₁ hc₂ ne hz₁ y.property).2.2⟩

/-- Every pair satisfying the algebraic hypotheses is accepted by the
two-challenge receiver and the ghost returns its actual difference. -/
theorem pqRbrGhost_extracts_pair
    (hRank : ModuleRankSafe κ) (hSlack : 2 * max B C < q)
    (hc₁ : infNorm c₁ ≤ C) (hc₂ : infNorm c₂ ≤ C) (hne : c₁ ≠ c₂)
    (h₁ : PqValid q B A t w c₁ z₁) (h₂ : PqValid q B A t w c₂ z₂) :
    let tr : List (PqForkMsg κ n d × NegacyclicElem d) := [(.inl w, c₁), (.inr z₁, c₂)]
    ∃ ran : (pqForkReceiver q B C A).run t tr = some ⟨t, w, c₁, z₁, c₂⟩,
      ((pqRbrGhost A hRank hSlack).pullWit t tr ⟨t, w, c₁, z₁, c₂⟩ ran ⟨z₂, h₂⟩).val =
        vecSub (consFin c₁ z₁) (consFin c₂ z₂) := by
  intro tr
  refine ⟨?_, rfl⟩
  dsimp only [pqForkReceiver, tr]
  exact ite_eq_left ⟨hc₁, hc₂, hne, h₁⟩

end Aurora.Choreo

end
