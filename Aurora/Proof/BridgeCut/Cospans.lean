module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Proof.BridgeCut.BitZ
public import Aurora.Proof.BridgeCut.TracePacking
public import Aurora.Proof.PresSquares

public section

namespace Aurora.Proof.BridgeCut

open Aurora.Core
open Aurora.Core.Syntax
open Aurora.Proof.MBP
open Aurora.Proof.PresSquares

/-! ## 4. Commitment-Free `K^-` Negative Coterm Pullback (`coterm_pullback_chain_exact`) -/

/-- Finite dense/sparse linear operator `W : R^n → R^m` represented by entry map `Fin m → Fin n → R`. -/
abbrev LinOp (R : Type) (m n : Nat) := Fin m → Fin n → R

/-- Standard bilinear inner product `⟨u, v⟩ = ∑_i u_i * v_i` over any `CommRingModel R`. -/
@[expose] def innerVec {R : Type} (C : CommRingModel R) {n : Nat} (u v : Fin n → R) : R :=
  finSum C (fun i => C.mul (u i) (v i))

/-- Forward linear evaluation `(W x)_i = ∑_j W_{i,j} x_j`. -/
@[expose] def applyLin {R : Type} (C : CommRingModel R) {m n : Nat}
    (W : LinOp R m n) (x : Fin n → R) : Fin m → R :=
  fun i => finSum C (fun j => C.mul (W i j) (x j))

/-- Negative coterm transpose pullback `(W^T α)_j = ∑_i W_{i,j} α_i` (`K^-` demand propagation). -/
@[expose] def pullCoterm {R : Type} (C : CommRingModel R) {m n : Nat}
    (W : LinOp R m n) (α : Fin m → R) : Fin n → R :=
  fun j => finSum C (fun i => C.mul (W i j) (α i))

/-- **Single-Layer Adjoint Coterm Identity (`inner_applyLin_eq_pullCoterm`):**
`⟨α, W x⟩ = ⟨W^T α, x⟩` over any commutative ring `R`. -/
theorem inner_applyLin_eq_pullCoterm {R : Type} (C : CommRingModel R) {m n : Nat}
    (W : LinOp R m n) (α : Fin m → R) (x : Fin n → R) :
    innerVec C α (applyLin C W x) = innerVec C (pullCoterm C W α) x := by
  unfold innerVec applyLin pullCoterm
  have hL :
      (fun i => C.mul (α i) (finSum C (fun j => C.mul (W i j) (x j)))) =
      (fun i => finSum C (fun j => C.mul (α i) (C.mul (W i j) (x j)))) := by
    funext i; exact mul_finSum C (α i) _
  rw [hL, finSum_swap C]
  congr 1
  funext j
  rw [finSum_mul C (x j)]
  congr 1
  funext i
  rw [← C.mul_assoc, C.mul_comm (α i) (W i j)]

/-- Dimension-indexed chain of `k` linear layers `[W_1, ..., W_k]` mapping `R^n → R^m`. -/
inductive LinChain (R : Type) : Nat → Nat → Type where
  | nil  {n : Nat} : LinChain R n n
  | cons {m k n : Nat} (W : LinOp R m k) (rest : LinChain R k n) : LinChain R m n

/-- Forward evaluation of a `k`-layer linear chain `W_1 (W_2 (... (W_k x)))`. -/
@[expose] def applyLinChain {R : Type} (C : CommRingModel R) :
    {m n : Nat} → LinChain R m n → (Fin n → R) → (Fin m → R)
  | _, _, .nil, x => x
  | _, _, .cons W rest, x => applyLin C W (applyLinChain C rest x)

/-- Backward `K^-` coterm pullback `W_k^T (... (W_2^T (W_1^T α)))` with zero intermediate materialization. -/
@[expose] def pullCotermChain {R : Type} (C : CommRingModel R) :
    {m n : Nat} → LinChain R m n → (Fin m → R) → (Fin n → R)
  | _, _, .nil, α => α
  | _, _, .cons W rest, α => pullCotermChain C rest (pullCoterm C W α)

/-- Number of committed trace cells materialized per layer under `SysDPolarity` (`0` for `.neg`). -/
@[expose] def polarityCommitCells : SysDPolarity → Nat
  | .pos    => 1
  | .neg    => 0
  | .need   => 1
  | .coneed => 0

/-- Total intermediate committed trace cells along a `LinChain` evaluated at polarity `pol`. -/
@[expose] def LinChain.committedCells {R : Type} (pol : SysDPolarity) :
    {m n : Nat} → LinChain R m n → Nat
  | _, _, .nil => 0
  | _, _, .cons _ rest => polarityCommitCells pol + rest.committedCells pol

/-- **`k`-Layer Commitment-Free Coterm Pullback (`coterm_pullback_chain_exact`):**
Pulling demand `α` backward across an arbitrary `k`-layer linear chain `[W_1, ..., W_k]` yields the
exact same inner product as evaluating all `k` layers forward. -/
theorem coterm_pullback_chain_exact {R : Type} (C : CommRingModel R) :
    {m n : Nat} → (chain : LinChain R m n) → (α : Fin m → R) → (x : Fin n → R) →
      innerVec C α (applyLinChain C chain x) = innerVec C (pullCotermChain C chain α) x
  | _, _, .nil, _, _ => rfl
  | _, _, .cons W rest, α, x => by
    simp only [applyLinChain, pullCotermChain]
    rw [inner_applyLin_eq_pullCoterm C W α (applyLinChain C rest x)]
    exact coterm_pullback_chain_exact C rest (pullCoterm C W α) x

/-- Alias `pullCoterm_chain_exact` matching the pullback naming convention. -/
theorem pullCoterm_chain_exact {R : Type} (C : CommRingModel R) {m n : Nat}
    (chain : LinChain R m n) (α : Fin m → R) (x : Fin n → R) :
    innerVec C α (applyLinChain C chain x) = innerVec C (pullCotermChain C chain α) x :=
  coterm_pullback_chain_exact C chain α x

/-- **Zero Intermediate Committed Cells (`coterm_pullback_zero_commits`):**
Evaluating any `k`-layer `LinChain` in negative `K^-` coterm mode (`.neg`) commits `0` intermediate
trace cells across the entire chain. -/
theorem coterm_pullback_zero_commits {R : Type} :
    {m n : Nat} → (chain : LinChain R m n) → chain.committedCells .neg = 0
  | _, _, .nil => rfl
  | _, _, .cons _ rest => by
    simp only [LinChain.committedCells, polarityCommitCells, Nat.zero_add,
      coterm_pullback_zero_commits rest]

/-! ## 5. Heterogeneous `JointBridgeOpening` Cospan Composition (`bridgeCut_cospan_joint_extract`) -/

/-- Shared `{0,1}^m` boundary bit-slice passed across a heterogeneous `bridgeCut` cospan. -/
abbrev SharedBits := List Bool

/-- A presentation object whose witness splits cleanly into `SharedBits × PrivWit s`. -/
structure SharedBoundaryPres where
  Stmt    : Type
  Meaning : Stmt → Prop
  PrivWit : Stmt → Type

/-- Lift a `SharedBoundaryPres` into an `Aurora.Proof.PresSquares.PresObj`. -/
@[expose] def SharedBoundaryPres.toPresObj (P : SharedBoundaryPres) : PresObj where
  Stmt    := P.Stmt
  Meaning := P.Meaning
  Wit     := fun s => SharedBits × P.PrivWit s

/-- Source statement of a `bridgeCut` cospan tying a left (binary) claim and right (algebraic)
claim along one shared `{0,1}^m` boundary slice whose left and right projections agree. -/
structure BridgeCospanStmt (LStmt RStmt : Type)
    (bitsL : LStmt → SharedBits) (bitsR : RStmt → SharedBits) where
  boundaryBits : SharedBits
  leftStmt     : LStmt
  rightStmt    : RStmt
  left_align   : bitsL leftStmt = boundaryBits
  right_align  : bitsR rightStmt = boundaryBits

/-- Joint extracted witness for a `bridgeCut` cospan: carries both branch-extracted shared
bit-slices, both regime-private witnesses, and explicit proofs that BOTH `leftShared` and
`rightShared` equal `s.boundaryBits` and agree with each other (`branches_agree`). -/
structure BridgeCospanWit (P_bin P_alg : SharedBoundaryPres)
    (bitsL : P_bin.Stmt → SharedBits) (bitsR : P_alg.Stmt → SharedBits)
    (s : BridgeCospanStmt P_bin.Stmt P_alg.Stmt bitsL bitsR) where
  leftShared      : SharedBits
  rightShared     : SharedBits
  leftPriv        : P_bin.PrivWit s.leftStmt
  rightPriv       : P_alg.PrivWit s.rightStmt
  left_shared_eq  : leftShared = s.boundaryBits
  right_shared_eq : rightShared = s.boundaryBits
  branches_agree  : leftShared = rightShared

/-- Canonical shared boundary bit-slice accessor (`leftShared`, proven equal to `rightShared`). -/
@[expose] def BridgeCospanWit.shared {P_bin P_alg : SharedBoundaryPres}
    {bitsL : P_bin.Stmt → SharedBits} {bitsR : P_alg.Stmt → SharedBits}
    {s : BridgeCospanStmt P_bin.Stmt P_alg.Stmt bitsL bitsR}
    (w : BridgeCospanWit P_bin P_alg bitsL bitsR s) : SharedBits :=
  w.leftShared

theorem BridgeCospanWit.shared_eq {P_bin P_alg : SharedBoundaryPres}
    {bitsL : P_bin.Stmt → SharedBits} {bitsR : P_alg.Stmt → SharedBits}
    {s : BridgeCospanStmt P_bin.Stmt P_alg.Stmt bitsL bitsR}
    (w : BridgeCospanWit P_bin P_alg bitsL bitsR s) : w.shared = s.boundaryBits :=
  w.left_shared_eq

/-- Source cospan presentation combining `P_bin` and `P_alg` over `BridgeCospanStmt`. -/
@[expose] def cospanSrcPres (P_bin P_alg : SharedBoundaryPres)
    (bitsL : P_bin.Stmt → SharedBits) (bitsR : P_alg.Stmt → SharedBits) : PresObj where
  Stmt    := BridgeCospanStmt P_bin.Stmt P_alg.Stmt bitsL bitsR
  Meaning := fun s => P_bin.Meaning s.leftStmt ∧ P_alg.Meaning s.rightStmt
  Wit     := BridgeCospanWit P_bin P_alg bitsL bitsR

/-- Common terminal `JointOpening` statement binding both reduced claims to `boundaryBits`. -/
structure JointOpeningStmt (LOut ROut : Type) where
  boundaryBits : SharedBits
  leftOut      : LOut
  rightOut     : ROut

/-- Terminal `JointOpening` presentation object for the `bridgeCut` cospan. -/
@[expose] def jointOpeningPres (Q_bin Q_alg : PresObj) : PresObj where
  Stmt    := JointOpeningStmt Q_bin.Stmt Q_alg.Stmt
  Meaning := fun j => Q_bin.Meaning j.leftOut ∧ Q_alg.Meaning j.rightOut
  Wit     := fun j => Q_bin.Wit j.leftOut × Q_alg.Wit j.rightOut

/-- Computable sequential cospan receiver (`r_L.N + r_R.N` rounds) routing the first `r_L.N` rounds
to `r_L` and the remaining `r_R.N` rounds to `r_R`, emitting one `JointOpeningStmt`. -/
@[expose] def cospanRecv {Coin Msg LIn RIn LOut ROut : Type}
    (bitsL : LIn → SharedBits) (bitsR : RIn → SharedBits)
    (r_L : Recv Coin Msg LIn LOut) (r_R : Recv Coin Msg RIn ROut) :
    Recv Coin Msg (BridgeCospanStmt LIn RIn bitsL bitsR) (JointOpeningStmt LOut ROut) where
  N := r_L.N + r_R.N
  run s tr :=
    match r_L.run s.leftStmt (tr.take r_L.N) with
    | none => none
    | some bL =>
      match r_R.run s.rightStmt (tr.drop r_L.N) with
      | none => none
      | some bR =>
        some { boundaryBits := s.boundaryBits, leftOut := bL, rightOut := bR }

/-- Per-round RBR bad-coin bound of the composed cospan receiver. -/
@[expose] def cospanBadCard (nL : Nat) (badL badR : Nat → Nat) (i : Nat) : Nat :=
  if i < nL then badL i else badR (i - nL)

private theorem sumBadCard_cospan_aux (nL : Nat) (badL badR : Nat → Nat) :
    (k : Nat) →
      sumBadCard (cospanBadCard nL badL badR) (nL + k) =
        sumBadCard (cospanBadCard nL badL badR) nL + sumBadCard badR k
  | 0 => by simp [sumBadCard]
  | k + 1 => by
    rw [Nat.add_succ, sumBadCard, sumBadCard, sumBadCard_cospan_aux nL badL badR k]
    unfold cospanBadCard
    have hNotLt : ¬ (nL + k < nL) := by omega
    have hSub : nL + k - nL = k := by omega
    simp only [hNotLt, ↓reduceIte, hSub, Nat.add_assoc]

private theorem sumBadCard_cospan_left (nL : Nat) (badL badR : Nat → Nat) :
    (k : Nat) → k ≤ nL →
      sumBadCard (cospanBadCard nL badL badR) k = sumBadCard badL k
  | 0, _ => rfl
  | k + 1, hk => by
    have hkLe : k ≤ nL := by omega
    have hkLt : k < nL := by omega
    rw [sumBadCard, sumBadCard, sumBadCard_cospan_left nL badL badR k hkLe]
    unfold cospanBadCard
    simp only [hkLt, ↓reduceIte]

/-- **Additive RBR `badCard` Composition Across the Cospan (`cospan_badCard_sum_add`):**
The total RBR soundness budget across all `nL + nR` rounds of `cospanRecv` equals the exact sum
of the left and right RBR budgets (`sumBadCard badL nL + sumBadCard badR nR`). -/
theorem cospan_badCard_sum_add (nL nR : Nat) (badL badR : Nat → Nat) :
    sumBadCard (cospanBadCard nL badL badR) (nL + nR) =
      sumBadCard badL nL + sumBadCard badR nR := by
  rw [sumBadCard_cospan_aux, sumBadCard_cospan_left nL badL badR nL (Nat.le_refl nL)]

/-- Predicate certifying that an `RbrGhost` reduction's extracted `SharedBits` always agrees with
the statement's declared boundary bits (renamed `CospanBoundaryBinding` to avoid colliding with
`TwoStratumReceiver.BoundaryBinding`). -/
@[expose] def CospanBoundaryBinding {Coin Msg : Type} [DecidableEq Coin]
    {P : SharedBoundaryPres} {Q : PresObj} {r : Recv Coin Msg P.Stmt Q.Stmt}
    (stmtBits : P.Stmt → SharedBits) (g : RbrGhost P.toPresObj Q r) : Prop :=
  ∀ (a : P.Stmt) (tr : List (Msg × Coin)) (b : Q.Stmt) (hRun : r.run a tr = some b) (w : Q.Wit b),
    (g.pullWit a tr b hRun w).1 = stmtBits a

private theorem take_append_of_lt {α : Type} (xs ys : List α) (n : Nat) (h : xs.length < n) :
    (xs ++ ys).take n = xs ++ ys.take (n - xs.length) := by
  induction xs generalizing n with
  | nil => simp
  | cons x rest ih =>
    cases n with
    | zero => cases h
    | succ n' =>
      simp only [List.cons_append, List.take_succ_cons, List.length_cons] at h ⊢
      have h' : rest.length < n' := by omega
      have hSub : n' + 1 - (rest.length + 1) = n' - rest.length := by omega
      rw [hSub, ih n' h']

private theorem take_append_of_le {α : Type} (xs ys : List α) (n : Nat) (h : n ≤ xs.length) :
    (xs ++ ys).take n = xs.take n := by
  induction xs generalizing n with
  | nil =>
    have hn : n = 0 := by
      simp at h
      exact h
    subst hn; rfl
  | cons x rest ih =>
    cases n with
    | zero => rfl
    | succ n' =>
      simp only [List.cons_append, List.take_succ_cons, List.length_cons] at h ⊢
      exact congrArg (x :: ·) (ih n' (by omega))

private theorem drop_append_of_le {α : Type} (xs ys : List α) (n : Nat) (h : n ≤ xs.length) :
    (xs ++ ys).drop n = xs.drop n ++ ys := by
  induction xs generalizing n with
  | nil =>
    have hn : n = 0 := by
      simp at h
      exact h
    subst hn; rfl
  | cons x rest ih =>
    cases n with
    | zero => rfl
    | succ n' =>
      simp only [List.cons_append, List.drop_succ_cons, List.length_cons] at h ⊢
      exact ih n' (by omega)

private theorem drop_eq_nil_of_le {α : Type} (xs : List α) (n : Nat) (h : xs.length ≤ n) :
    xs.drop n = [] := by
  induction xs generalizing n with
  | nil => simp
  | cons x rest ih =>
    cases n with
    | zero => simp at h
    | succ n' =>
      simp only [List.drop_succ_cons, List.length_cons] at h ⊢
      exact ih n' (by omega)

private theorem take_eq_self_of_le {α : Type} (xs : List α) (n : Nat) (h : xs.length ≤ n) :
    xs.take n = xs := by
  induction xs generalizing n with
  | nil => simp
  | cons x rest ih =>
    cases n with
    | zero => simp at h
    | succ n' =>
      simp only [List.take_succ_cons, List.length_cons] at h ⊢
      exact congrArg (x :: ·) (ih n' (by omega))

/-- **Heterogeneous `bridgeCut` Cospan `RbrGhost` Composition (`cospanRbrGhost`):**
Given prefix-causal `RbrGhost` reductions `g_L` (binary regime) and `g_R` (algebraic regime)
whose extracted `SharedBits` agree with the statement's boundary bits, constructs a prefix-causal
`RbrGhost` for `cospanRecv bitsL bitsR r_L r_R` into `jointOpeningPres Q_bin Q_alg` with joint
witness extraction and additive RBR `badCard` budget. -/
@[expose] def cospanRbrGhost {Coin Msg : Type} [DecidableEq Coin]
    {P_bin P_alg : SharedBoundaryPres} {Q_bin Q_alg : PresObj}
    {r_L : Recv Coin Msg P_bin.Stmt Q_bin.Stmt}
    {r_R : Recv Coin Msg P_alg.Stmt Q_alg.Stmt}
    (g_L : RbrGhost P_bin.toPresObj Q_bin r_L)
    (g_R : RbrGhost P_alg.toPresObj Q_alg r_R)
    (bitsL : P_bin.Stmt → SharedBits) (bitsR : P_alg.Stmt → SharedBits)
    (hBindL : CospanBoundaryBinding bitsL g_L) (hBindR : CospanBoundaryBinding bitsR g_R) :
    RbrGhost (cospanSrcPres P_bin P_alg bitsL bitsR) (jointOpeningPres Q_bin Q_alg)
      (cospanRecv bitsL bitsR r_L r_R) where
  Live s pref :=
    g_L.Live s.leftStmt (pref.take r_L.N) ∧ g_R.Live s.rightStmt (pref.drop r_L.N)
  badCard := cospanBadCard r_L.N g_L.badCard g_R.badCard
  doomed_init s hNot hLive := by
    rcases hLive with ⟨hL, hR⟩
    simp only [List.take_nil, List.drop_nil] at hL hR
    have hNNL : ¬ ¬ P_bin.Meaning s.leftStmt := fun h => g_L.doomed_init _ h hL
    have hNNR : ¬ ¬ P_alg.Meaning s.rightStmt := fun h => g_R.doomed_init _ h hR
    exact hNNL (fun hPL => hNNR (fun hPR => hNot ⟨hPL, hPR⟩))
  accept_live s tr j hLen hRun hMean := by
    rcases hMean with ⟨hMeanL, hMeanR⟩
    change tr.length = r_L.N + r_R.N at hLen
    unfold cospanRecv at hRun
    dsimp only at hRun
    cases hL : r_L.run s.leftStmt (tr.take r_L.N) with
    | none => rw [hL] at hRun; cases hRun
    | some bL =>
      rw [hL] at hRun
      cases hR : r_R.run s.rightStmt (tr.drop r_L.N) with
      | none => rw [hR] at hRun; cases hRun
      | some bR =>
        rw [hR] at hRun
        injection hRun with hj
        subst hj
        have hLenL : (tr.take r_L.N).length = r_L.N := by
          rw [List.length_take]
          exact Nat.min_eq_left (by omega)
        have hLenR : (tr.drop r_L.N).length = r_R.N := by
          rw [List.length_drop]
          omega
        exact ⟨g_L.accept_live s.leftStmt (tr.take r_L.N) bL hLenL hL hMeanL,
               g_R.accept_live s.rightStmt (tr.drop r_L.N) bR hLenR hR hMeanR⟩
  flip_bound s pref m hLt hDoom L hNodup hFlip := by
    cases L with
    | nil => exact Nat.zero_le _
    | cons c₀ cs =>
      have hFlip0 := hFlip c₀ (.head _)
      by_cases hLeft : pref.length < r_L.N
      · unfold cospanBadCard
        simp only [hLeft, ↓reduceIte]
        have hTakeSelf : pref.take r_L.N = pref :=
          take_eq_self_of_le pref r_L.N (Nat.le_of_lt hLeft)
        have hDropNil : pref.drop r_L.N = [] :=
          drop_eq_nil_of_le pref r_L.N (Nat.le_of_lt hLeft)
        have hDropApp : ∀ c : Coin, (pref ++ [(m, c)]).drop r_L.N = [] := fun c =>
          drop_eq_nil_of_le (pref ++ [(m, c)]) r_L.N (by simp; omega)
        have hTakeApp : ∀ c : Coin, (pref ++ [(m, c)]).take r_L.N = pref ++ [(m, c)] := fun c =>
          take_eq_self_of_le (pref ++ [(m, c)]) r_L.N (by simp; omega)
        have hNNR : ¬ ¬ g_R.Live s.rightStmt [] := by
          intro hNotR
          exact hFlip0 (fun ⟨_, hR⟩ => by
            rw [hDropApp c₀] at hR
            exact hNotR hR)
        have hDoomL : ¬ g_L.Live s.leftStmt pref := by
          intro hLiveL
          exact hNNR (fun hLiveR => hDoom ⟨hTakeSelf.symm ▸ hLiveL, hDropNil.symm ▸ hLiveR⟩)
        refine g_L.flip_bound s.leftStmt pref m hLeft hDoomL (c₀ :: cs) hNodup ?_
        intro c hc hNotL
        exact hFlip c hc (fun ⟨hL, _⟩ => by
          rw [hTakeApp c] at hL
          exact hNotL hL)
      · unfold cospanBadCard
        simp only [hLeft, ↓reduceIte]
        have hGe : r_L.N ≤ pref.length := Nat.le_of_not_lt hLeft
        have hTakeApp : ∀ c : Coin, (pref ++ [(m, c)]).take r_L.N = pref.take r_L.N := fun c =>
          take_append_of_le pref [(m, c)] r_L.N hGe
        have hDropApp : ∀ c : Coin, (pref ++ [(m, c)]).drop r_L.N = pref.drop r_L.N ++ [(m, c)] :=
          fun c => drop_append_of_le pref [(m, c)] r_L.N hGe
        have hNNL : ¬ ¬ g_L.Live s.leftStmt (pref.take r_L.N) := by
          intro hNotL
          exact hFlip0 (fun ⟨hL, _⟩ => by
            rw [hTakeApp c₀] at hL
            exact hNotL hL)
        have hDoomR : ¬ g_R.Live s.rightStmt (pref.drop r_L.N) := by
          intro hLiveR
          exact hNNL (fun hLiveL => hDoom ⟨hLiveL, hLiveR⟩)
        have hDropLen : (pref.drop r_L.N).length = pref.length - r_L.N := List.length_drop
        have hLtR : (pref.drop r_L.N).length < r_R.N := by
          rw [hDropLen]
          change pref.length < r_L.N + r_R.N at hLt
          omega
        have hBnd := g_R.flip_bound s.rightStmt (pref.drop r_L.N) m hLtR hDoomR (c₀ :: cs) hNodup
          (fun c hc hNotR => hFlip c hc (fun ⟨_, hR⟩ => by
            rw [hDropApp c] at hR
            exact hNotR hR))
        rwa [hDropLen] at hBnd
  pullWit s tr j hRun wJoint :=
    match hL : r_L.run s.leftStmt (tr.take r_L.N) with
    | none => by
      unfold cospanRecv at hRun
      dsimp only at hRun
      rw [hL] at hRun
      cases hRun
    | some bL =>
      match hR : r_R.run s.rightStmt (tr.drop r_L.N) with
      | none => by
        unfold cospanRecv at hRun
        dsimp only at hRun
        rw [hL, hR] at hRun
        cases hRun
      | some bR =>
        have hj : j = { boundaryBits := s.boundaryBits, leftOut := bL, rightOut := bR } := by
          unfold cospanRecv at hRun
          dsimp only at hRun
          rw [hL, hR] at hRun
          injection hRun with hEq
          exact hEq.symm
        have hEqL : j.leftOut = bL := congrArg JointOpeningStmt.leftOut hj
        have hEqR : j.rightOut = bR := congrArg JointOpeningStmt.rightOut hj
        let wL : Q_bin.Wit bL := hEqL ▸ wJoint.1
        let wR : Q_alg.Wit bR := hEqR ▸ wJoint.2
        let extL := g_L.pullWit s.leftStmt (tr.take r_L.N) bL hL wL
        let extR := g_R.pullWit s.rightStmt (tr.drop r_L.N) bR hR wR
        have hLeftEq : extL.1 = s.boundaryBits :=
          (hBindL s.leftStmt (tr.take r_L.N) bL hL wL).trans s.left_align
        have hRightEq : extR.1 = s.boundaryBits :=
          (hBindR s.rightStmt (tr.drop r_L.N) bR hR wR).trans s.right_align
        { leftShared      := extL.1
          rightShared     := extR.1
          leftPriv        := extL.2
          rightPriv       := extR.2
          left_shared_eq  := hLeftEq
          right_shared_eq := hRightEq
          branches_agree  := hLeftEq.trans hRightEq.symm }

/-- **Joint Witness Extraction & Additive `badCard` Theorem (`bridgeCut_cospan_joint_extract`):**
Given an accepted `bridgeCut` cospan transcript and joint opening witness, extracts one coherent
`BridgeCospanWit` agreeing on `s.boundaryBits` for **both** the left and right presentations
(`leftShared = s.boundaryBits`, `rightShared = s.boundaryBits`, `leftShared = rightShared`),
while certifying exact additive RBR `badCard` composition. -/
theorem bridgeCut_cospan_joint_extract {Coin Msg : Type} [DecidableEq Coin]
    {P_bin P_alg : SharedBoundaryPres} {Q_bin Q_alg : PresObj}
    {r_L : Recv Coin Msg P_bin.Stmt Q_bin.Stmt}
    {r_R : Recv Coin Msg P_alg.Stmt Q_alg.Stmt}
    (g_L : RbrGhost P_bin.toPresObj Q_bin r_L)
    (g_R : RbrGhost P_alg.toPresObj Q_alg r_R)
    (bitsL : P_bin.Stmt → SharedBits) (bitsR : P_alg.Stmt → SharedBits)
    (hBindL : CospanBoundaryBinding bitsL g_L) (hBindR : CospanBoundaryBinding bitsR g_R)
    (s : BridgeCospanStmt P_bin.Stmt P_alg.Stmt bitsL bitsR) (tr : List (Msg × Coin))
    (j : JointOpeningStmt Q_bin.Stmt Q_alg.Stmt)
    (hRun : (cospanRecv bitsL bitsR r_L r_R).run s tr = some j)
    (wJoint : (jointOpeningPres Q_bin Q_alg).Wit j) :
    let g := cospanRbrGhost g_L g_R bitsL bitsR hBindL hBindR
    let wExt := g.pullWit s tr j hRun wJoint
    wExt.shared = s.boundaryBits ∧
    wExt.leftShared = s.boundaryBits ∧
    wExt.rightShared = s.boundaryBits ∧
    wExt.leftShared = wExt.rightShared ∧
    sumBadCard g.badCard (cospanRecv bitsL bitsR r_L r_R).N =
      sumBadCard g_L.badCard r_L.N + sumBadCard g_R.badCard r_R.N := by
  let g := cospanRbrGhost g_L g_R bitsL bitsR hBindL hBindR
  let wExt := g.pullWit s tr j hRun wJoint
  refine ⟨wExt.shared_eq, wExt.left_shared_eq, wExt.right_shared_eq, wExt.branches_agree, ?_⟩
  dsimp only [g, cospanRbrGhost, cospanRecv]
  exact cospan_badCard_sum_add r_L.N r_R.N g_L.badCard g_R.badCard

/-! ## 6. Closed Non-Schematic Inhabitedness Witnesses (Genuine 1-Round `Fin 4` Challenge Protocol) -/

/-- Concrete binary-regime presentation asserting a 4-bit slice packs cleanly into `GF2_64` via
`gf2_64_dualBasis4`. -/
@[expose] def binBitPackPres : SharedBoundaryPres where
  Stmt    := SharedBits
  Meaning := fun bs => bs.length = 4
  PrivWit := fun _ => GF2_64

/-- Concrete algebraic-regime presentation asserting a 4-bit slice maps cleanly to `rpow` in
`GF2_64` with `evalBitsLE bs < 64`. -/
@[expose] def algBitzPres : SharedBoundaryPres where
  Stmt    := SharedBits
  Meaning := fun bs => evalBitsLE bs < 64
  PrivWit := fun _ => GF2_64

/-- Genuine 1-round (`N := 1`) `Fin 4` challenge receiver on `SharedBits`: prover commits a target
`m : Fin 4`, verifier samples a challenge `c : Fin 4`, emitting `(bs, m, c)`. -/
@[expose] def fin4ChallengeRecv : Recv (Fin 4) (Fin 4) SharedBits (SharedBits × Fin 4 × Fin 4) where
  N := 1
  run bs tr :=
    match tr with
    | [(m, c)] => some (bs, m, c)
    | _        => none

/-- Target presentation for a 1-round `Fin 4` challenge check on a predicate `Pred : SharedBits → Prop`:
target statement `(bs, m, c)` is valid iff either `Pred bs` holds or the prover got lucky (`c = m`). -/
@[expose] def fin4ChallengeTarget (Pred : SharedBits → Prop) : PresObj where
  Stmt    := SharedBits × Fin 4 × Fin 4
  Meaning := fun t => Pred t.1 ∨ t.2.2 = t.2.1
  Wit     := fun _ => GF2_64

private theorem listNodup_singleton_bound {α : Type} [DecidableEq α] (m : α) :
    (L : List α) → ListNodup L → (∀ c ∈ L, c = m) → L.length ≤ 1
  | [], _, _ => Nat.zero_le 1
  | [_], _, _ => Nat.le_refl 1
  | c₁ :: c₂ :: rest, ⟨hNotIn, _⟩, hAll => by
    exfalso
    have h1 : c₁ = m := hAll c₁ (.head _)
    have h2 : c₂ = m := hAll c₂ (.tail _ (.head _))
    rw [h1, ← h2] at hNotIn
    exact hNotIn (.head _)

/-- Constructive 1-round `RbrGhost` (`N = 1`, `badCard 0 = 1`) for any `SharedBits` presentation
with private witness `GF2_64` over `fin4ChallengeRecv`: `flip_bound` is proved non-vacuously by
showing every flipping challenge `c ∈ L` must hit `c = m`, bounding `L.length ≤ 1`. -/
@[expose] def mkFin4ChallengeGhost (Pred : SharedBits → Prop) :
    RbrGhost
      ({ Stmt := SharedBits, Meaning := Pred, PrivWit := fun _ => GF2_64 } : SharedBoundaryPres).toPresObj
      (fin4ChallengeTarget Pred) fin4ChallengeRecv where
  Live bs pref :=
    match pref with
    | []          => Pred bs
    | (m, c) :: _ => Pred bs ∨ c = m
  badCard _ := 1
  doomed_init _ hNot hLive := hNot hLive
  accept_live bs tr out hLen hRun hMean := by
    cases tr with
    | nil => cases hLen
    | cons p rest =>
      cases rest with
      | cons _ _ =>
        change (_ :: _ :: _).length = 1 at hLen
        simp at hLen
      | nil =>
        rcases p with ⟨m, c⟩
        unfold fin4ChallengeRecv at hRun
        dsimp only at hRun
        injection hRun with hOut
        subst hOut
        exact hMean
  flip_bound bs pref m hLt hDoom L hNodup hFlip := by
    cases pref with
    | cons _ _ =>
      change (_ :: _).length < 1 at hLt
      simp at hLt
    | nil =>
      refine listNodup_singleton_bound m L hNodup ?_
      intro c hc
      have hNN := hFlip c hc
      by_cases hEq : c = m
      · exact hEq
      · exfalso
        exact hNN (fun hLive => by
          rcases hLive with hMean | hCm
          · exact hDoom hMean
          · exact hEq hCm)
  pullWit bs _ _ _ priv := (bs, priv)

/-- Genuine 1-round (`N = 1`, `badCard 0 = 1`) `RbrGhost` for `binBitPackPres`. -/
@[expose] def binBitPackFin4Ghost :
    RbrGhost binBitPackPres.toPresObj (fin4ChallengeTarget binBitPackPres.Meaning) fin4ChallengeRecv :=
  mkFin4ChallengeGhost binBitPackPres.Meaning

/-- Genuine 1-round (`N = 1`, `badCard 0 = 1`) `RbrGhost` for `algBitzPres`. -/
@[expose] def algBitzFin4Ghost :
    RbrGhost algBitzPres.toPresObj (fin4ChallengeTarget algBitzPres.Meaning) fin4ChallengeRecv :=
  mkFin4ChallengeGhost algBitzPres.Meaning

/-- Closed concrete witness establishing `CospanBoundaryBinding` on both 1-round `Fin 4` branches. -/
theorem cospanBoundaryBinding_concrete_witness :
    CospanBoundaryBinding (fun bs => bs) binBitPackFin4Ghost ∧
    CospanBoundaryBinding (fun bs => bs) algBitzFin4Ghost :=
  ⟨fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩

/-- Concrete closed witness establishing `HasOrderAtLeast` (already witnessed on `GF2_64` and `Fin 17`). -/
theorem hasOrderAtLeast_concrete_witness :
    HasOrderAtLeast GF2_64.ringModel ⟨2#64⟩ 64 :=
  gf2_64_bitz_order64_witness

/-- Concrete closed witness composing a 2-layer `LinChain` in `GF2_64` with `0` `.neg` commits. -/
theorem coterm_pullback_gf2_64_witness :
    let W₁ : LinOp GF2_64 2 2 := fun i j => if i = j then GF2_64.one else ⟨2#64⟩
    let W₂ : LinOp GF2_64 2 2 := fun i j => if i = j then ⟨3#64⟩ else GF2_64.zero
    let chain : LinChain GF2_64 2 2 := .cons W₁ (.cons W₂ .nil)
    let α : Fin 2 → GF2_64 := fun i => if i.val = 0 then GF2_64.one else ⟨5#64⟩
    let x : Fin 2 → GF2_64 := fun j => if j.val = 0 then ⟨7#64⟩ else GF2_64.one
    innerVec GF2_64.ringModel α (applyLinChain GF2_64.ringModel chain x) =
      innerVec GF2_64.ringModel (pullCotermChain GF2_64.ringModel chain α) x ∧
    chain.committedCells .neg = 0 :=
  ⟨coterm_pullback_chain_exact GF2_64.ringModel _ _ _,
   coterm_pullback_zero_commits _⟩

/-- Concrete closed `bridgeCut` cospan joint-extraction witness over `SharedBits = [true, false, true, false]`
composing two genuine 1-round (`N = 1`, `badCard 0 = 1`) `Fin 4` challenge branches into a
2-round cospan (`N = 2`, non-zero additive `sumBadCard = 2`) with verified left & right boundary agreement. -/
theorem bridgeCut_cospan_concrete_witness :
    let bits : SharedBits := [true, false, true, false]
    let mL : Fin 4 := ⟨1, by decide⟩
    let cL : Fin 4 := 2
    let mR : Fin 4 := ⟨3, by decide⟩
    let cR : Fin 4 := ⟨0, by decide⟩
    let tr : List (Fin 4 × Fin 4) := [(mL, cL), (mR, cR)]
    let s : BridgeCospanStmt SharedBits SharedBits (fun b => b) (fun b => b) :=
      { boundaryBits := bits, leftStmt := bits, rightStmt := bits,
        left_align := rfl, right_align := rfl }
    let j : JointOpeningStmt (SharedBits × Fin 4 × Fin 4) (SharedBits × Fin 4 × Fin 4) :=
      { boundaryBits := bits, leftOut := (bits, mL, cL), rightOut := (bits, mR, cR) }
    let g := cospanRbrGhost binBitPackFin4Ghost algBitzFin4Ghost (fun b => b) (fun b => b)
      cospanBoundaryBinding_concrete_witness.1 cospanBoundaryBinding_concrete_witness.2
    let rCospan := cospanRecv (fun b => b) (fun b => b) fin4ChallengeRecv fin4ChallengeRecv
    let wExt := g.pullWit s tr j rfl (GF2_64.one, bitzExpProd GF2_64.ringModel ⟨2#64⟩ bits)
    wExt.shared = bits ∧
    wExt.leftShared = bits ∧
    wExt.rightShared = bits ∧
    wExt.leftShared = wExt.rightShared ∧
    rCospan.N = 2 ∧
    sumBadCard g.badCard rCospan.N = 2 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

end Aurora.Proof.BridgeCut

end
