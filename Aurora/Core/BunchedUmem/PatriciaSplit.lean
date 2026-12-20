module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.BunchedUmem.ViewPcm

public section

namespace Aurora.Core.Umem

/-! ### 6.1 Recursive 3-Way LCP-PATRICIA `patriciaViewOp`, Guard-Stripping Support Ops, & `CritBitNode104B` -/

theorem stripGuardNibs_eq_some_imp :
    (g path rest : NibPath) →
    stripGuardNibs g path = some rest →
    path = g ++ rest
  | [], _, _, h => by cases h; rfl
  | _ :: _, [], _, h => by cases h
  | g :: gs, p :: ps, rest, h => by
    unfold stripGuardNibs at h
    split at h
    · rename_i he
      have hgp : g = p := Fin.ext he
      subst p
      exact congrArg (g :: ·) (stripGuardNibs_eq_some_imp gs ps rest h)
    · cases h

/-- Structural maximum over `Fin n → Nat` (zero `Classical.choice`). -/
@[expose] def maxFin : {n : Nat} → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n + 1, f =>
    Nat.max (f ⟨0, Nat.zero_lt_succ n⟩)
      (maxFin (fun j : Fin n => f ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩))

/-- Total compressed-guard + tree depth of a `UmemView`, bounding recursive PATRICIA splits. -/
@[expose] def umemGuardDepth : UmemView → Nat
  | .hole | .roSensory _ | .exclLeaf _ => 0
  | .capNode _ gl _ slots => gl + 1 + maxFin (fun i => umemGuardDepth (slots i))

/-- Bounded-fuel recursive 3-way LCP-PATRICIA merge (`patriciaViewOpFuel`):
performs recursive `lcpNibs` splits all the way down `.capNode` subtrees within the same
`SpaceBank` without falling back to fixed-guard `viewOp`. -/
@[expose] def patriciaViewOpFuel : Nat → UmemView → UmemView → Option UmemView
  | 0, _, _ => none
  | fuel + 1, a, b =>
    match a with
    | .hole => some b
    | .roSensory d₁ =>
      match b with
      | .hole => some (.roSensory d₁)
      | .roSensory d₂ => if d₁ = d₂ then some (.roSensory d₁) else none
      | .exclLeaf _ | .capNode _ _ _ _ => none
    | .exclLeaf k₁ =>
      match b with
      | .hole => some (.exclLeaf k₁)
      | .roSensory _ | .exclLeaf _ | .capNode _ _ _ _ => none
    | .capNode gb₁ gl₁ bank₁ s₁ =>
      match b with
      | .hole => some (.capNode gb₁ gl₁ bank₁ s₁)
      | .roSensory _ | .exclLeaf _ => none
      | .capNode gb₂ gl₂ bank₂ s₂ =>
        if !(bank₁ == bank₂) then
          none
        else
          let nibs₁ := guardBitsToNibs gb₁ gl₁
          let nibs₂ := guardBitsToNibs gb₂ gl₂
          match lcpNibs nibs₁ nibs₂ with
          | (pre, [], []) =>
            match traverseFin (fun i => patriciaViewOpFuel fuel (s₁ i) (s₂ i)) with
            | some s => some (.capNode (nibsToGuardBits pre) pre.length bank₁ s)
            | none => none
          | (pre, [], n₂ :: tail₂) =>
            let child₂ : UmemView := .capNode (nibsToGuardBits tail₂) tail₂.length bank₁ s₂
            match patriciaViewOpFuel fuel (s₁ n₂) child₂ with
            | some merged =>
              some (.capNode (nibsToGuardBits pre) pre.length bank₁
                (fun i => if i == n₂ then merged else s₁ i))
            | none => none
          | (pre, n₁ :: tail₁, []) =>
            let child₁ : UmemView := .capNode (nibsToGuardBits tail₁) tail₁.length bank₁ s₁
            match patriciaViewOpFuel fuel child₁ (s₂ n₁) with
            | some merged =>
              some (.capNode (nibsToGuardBits pre) pre.length bank₁
                (fun i => if i == n₁ then merged else s₂ i))
            | none => none
          | (pre, n₁ :: tail₁, n₂ :: tail₂) =>
            let child₁ : UmemView := .capNode (nibsToGuardBits tail₁) tail₁.length bank₁ s₁
            let child₂ : UmemView := .capNode (nibsToGuardBits tail₂) tail₂.length bank₁ s₂
            some (.capNode (nibsToGuardBits pre) pre.length bank₁
              (fun i => if i == n₁ then child₁ else if i == n₂ then child₂ else .hole))

/-- Canonical recursive LCP-PATRICIA disjoint union (`patriciaViewOp`) with exact structural
depth fuel `umemGuardDepth a + umemGuardDepth b + 1` (total structural recursion). -/
@[expose] def patriciaViewOp (a b : UmemView) : Option UmemView :=
  patriciaViewOpFuel (umemGuardDepth a + umemGuardDepth b + 1) a b

theorem patriciaViewOp_hole_left (v : UmemView) : patriciaViewOp .hole v = some v :=
  rfl

theorem patriciaViewOp_hole_right (v : UmemView) : patriciaViewOp v .hole = some v := by
  cases v <;> rfl

private theorem patriciaViewOpFuel_comm :
    (fuel : Nat) → (a b : UmemView) →
    patriciaViewOpFuel fuel a b = patriciaViewOpFuel fuel b a
  | 0, _, _ => rfl
  | fuel + 1, a, b => by
    cases a with
    | hole => cases b <;> rfl
    | roSensory d₁ =>
      cases b with
      | hole => rfl
      | roSensory d₂ =>
        unfold patriciaViewOpFuel
        by_cases h : d₁ = d₂
        · subst h; simp only [↓reduceIte]
        · have h2 : d₂ ≠ d₁ := Ne.symm h
          simp only [h, h2, ↓reduceIte]
      | exclLeaf _ | capNode _ _ _ _ => rfl
    | exclLeaf k₁ =>
      cases b <;> rfl
    | capNode gb₁ gl₁ bank₁ s₁ =>
      cases b with
      | hole | roSensory _ | exclLeaf _ => rfl
      | capNode gb₂ gl₂ bank₂ s₂ =>
        unfold patriciaViewOpFuel
        by_cases hBank : bank₁ = bank₂
        · subst hBank
          simp only [beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          have hComm := lcpNibs_comm (guardBitsToNibs gb₁ gl₁) (guardBitsToNibs gb₂ gl₂)
          cases hLcp : lcpNibs (guardBitsToNibs gb₁ gl₁) (guardBitsToNibs gb₂ gl₂) with
          | mk pre rem =>
            cases rem with
            | mk rx ry =>
              rw [hLcp] at hComm
              rw [hComm]
              cases rx with
              | nil =>
                cases ry with
                | nil =>
                  have hFn :
                      (fun i => patriciaViewOpFuel fuel (s₁ i) (s₂ i)) =
                      (fun i => patriciaViewOpFuel fuel (s₂ i) (s₁ i)) := by
                    funext i; exact patriciaViewOpFuel_comm fuel (s₁ i) (s₂ i)
                  rw [hFn]
                | cons n₂ tail₂ =>
                  dsimp only
                  rw [patriciaViewOpFuel_comm fuel (s₁ n₂)]
              | cons n₁ tail₁ =>
                cases ry with
                | nil =>
                  dsimp only
                  rw [patriciaViewOpFuel_comm fuel _ (s₂ n₁)]
                | cons n₂ tail₂ =>
                  have hNe : n₁ ≠ n₂ := lcpNibs_divergent_ne hLcp
                  dsimp only
                  congr 2
                  funext i
                  by_cases hi1 : i = n₁
                  · subst hi1
                    have h12 : (i == n₂) = false := beq_eq_false_iff_ne.mpr hNe
                    simp [h12]
                  · by_cases hi2 : i = n₂
                    · subst hi2
                      have h21 : (i == n₁) = false := beq_eq_false_iff_ne.mpr (Ne.symm hNe)
                      simp [h21]
                    · have h1 : (i == n₁) = false := beq_eq_false_iff_ne.mpr hi1
                      have h2 : (i == n₂) = false := beq_eq_false_iff_ne.mpr hi2
                      simp [h1, h2]
        · have h1 : (bank₁ == bank₂) = false := beq_eq_false_iff_ne.mpr hBank
          have h2 : (bank₂ == bank₁) = false := beq_eq_false_iff_ne.mpr (Ne.symm hBank)
          simp only [h1, h2, Bool.not_false, ↓reduceIte]

/-- **Commutativity of Recursive LCP-PATRICIA Merge (`patriciaViewOp_comm`).** -/
theorem patriciaViewOp_comm (a b : UmemView) :
    patriciaViewOp a b = patriciaViewOp b a := by
  unfold patriciaViewOp
  rw [Nat.add_comm (umemGuardDepth a) (umemGuardDepth b)]
  exact patriciaViewOpFuel_comm _ a b

-- Avoid the bit-mask matcher here. Its Nat.land implementation imports
-- choice into every definition that observes a guarded exclusive leaf.
set_option backward.match.sparseCases false in
/-- Guard-stripping exclusive-leaf query on `UmemView`, honoring every compressed `(guardBits, guardLen)`
multi-nibble prefix via `resolveGuardedView`. -/
@[expose] def guardedExclAt (p : NibPath) (v : UmemView) : Option ExclKind :=
  match resolveGuardedView p v with
  | some (.exclLeaf k) => some k
  | _ => none

theorem guardedExclAt_strips_compressed_guard
    (gNibs rest : NibPath) (idx : Nib) (bank : Nat) (slots : Fin 16 → UmemView) :
    guardedExclAt (gNibs ++ idx :: rest)
      (.capNode (nibsToGuardBits gNibs) gNibs.length bank slots) =
    guardedExclAt rest (slots idx) := by
  unfold guardedExclAt
  rw [resolveGuardedView_strips_compressed_guard]

theorem guardedExclAt_pcmCore (p : NibPath) (v : UmemView) :
    guardedExclAt p (pcmCore v) = none := by
  unfold guardedExclAt
  induction v generalizing p with
  | hole | exclLeaf _ => rfl
  | roSensory d =>
    unfold pcmCore resolveGuardedView
    cases p <;> rfl
  | capNode gb gl bank slots ih =>
    unfold pcmCore resolveGuardedView
    cases stripGuardNibs (guardBitsToNibs gb gl) p with
    | none => rfl
    | some rem =>
      cases rem with
      | nil => rfl
      | cons idx rest => exact ih idx rest

/-! ### Exact PATRICIA composition

Expose a single nibble for the proof, including inside a compressed guard. An explicit
node and a compressed singleton can have the same children, so the guard head must
also be tracked. This argument does not expand the trie at run time. -/

namespace Patricia

private theorem maxFin_ge : {n : Nat} → (f : Fin n → Nat) → (i : Fin n) → f i ≤ maxFin f
  | 0, _, i => Fin.elim0 i
  | _+1, _, ⟨0, _⟩ => Nat.le_max_left _ _
  | n+1, f, ⟨i+1, hi⟩ =>
    Nat.le_trans (maxFin_ge (fun j : Fin n => f ⟨j.val+1, Nat.succ_lt_succ j.isLt⟩)
      ⟨i, Nat.lt_of_succ_lt_succ hi⟩) (Nat.le_max_right _ _)

private theorem guard_length (b n : Nat) : (guardBitsToNibs b n).length = n := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih => simp only [guardBitsToNibs, List.length_cons, ih]

private def node (bank : Nat) (g : NibPath) (s : Nib → UmemView) : UmemView :=
  .capNode (nibsToGuardBits g) g.length bank s

private def child (bank : Nat) (g : NibPath) (s : Nib → UmemView) (i : Nib) : UmemView :=
  match g with
  | [] => s i
  | j :: js => if i = j then node bank js s else .hole

private theorem child_depth (b n bank : Nat) (s : Nib → UmemView) (i : Nib) :
    umemGuardDepth (child bank (guardBitsToNibs b n) s i) <
    umemGuardDepth (.capNode b n bank s) := by
  have hl := guard_length b n
  have hm := maxFin_ge (fun j => umemGuardDepth (s j)) i
  cases h : guardBitsToNibs b n with
  | nil => simp only [child, umemGuardDepth]; omega
  | cons j js =>
    rw [h, List.length_cons] at hl
    simp only [child]
    split <;> simp only [node, umemGuardDepth] <;> omega

private theorem fuel_stable (f g : Nat) (a b : UmemView)
    (hf : umemGuardDepth a + umemGuardDepth b < f)
    (hg : umemGuardDepth a + umemGuardDepth b < g) :
    patriciaViewOpFuel f a b = patriciaViewOpFuel g a b := by
  induction f generalizing g a b with
  | zero => omega
  | succ f ih =>
    cases g with
    | zero => omega
    | succ g =>
      cases a <;> cases b <;> first | rfl | skip
      rename_i x n bank s y m bank' t
      simp only [umemGuardDepth] at hf hg
      simp only [patriciaViewOpFuel]
      split
      · rfl
      have h := lcpNibs_reconstruct (guardBitsToNibs x n) (guardBitsToNibs y m)
      rcases hL : lcpNibs (guardBitsToNibs x n) (guardBitsToNibs y m) with ⟨p,u,v⟩
      rw [hL] at h
      have hn := congrArg List.length h.1
      have hm := congrArg List.length h.2
      simp only [List.length_append, guard_length] at hn hm
      cases u <;> cases v <;> dsimp only
      · have eq : (fun i => patriciaViewOpFuel f (s i) (t i)) =
            (fun i => patriciaViewOpFuel g (s i) (t i)) := by
          funext i
          have hs := maxFin_ge (fun j => umemGuardDepth (s j)) i
          have ht := maxFin_ge (fun j => umemGuardDepth (t j)) i
          exact ih g _ _ (by omega) (by omega)
        rw [eq]
      · rename_i j js
        have hs := maxFin_ge (fun i => umemGuardDepth (s i)) j
        rw [List.length_cons] at hm
        rw [ih g (s j) (.capNode (nibsToGuardBits js) js.length bank t)
          (by simp only [umemGuardDepth]; omega) (by simp only [umemGuardDepth]; omega)]
      · rename_i i tail
        have ht := maxFin_ge (fun j => umemGuardDepth (t j)) i
        rw [List.length_cons] at hn
        rw [ih g (.capNode (nibsToGuardBits tail) tail.length bank s) (t i)
          (by simp only [umemGuardDepth]; omega) (by simp only [umemGuardDepth]; omega)]

private theorem traverse_update (op : Nib → Option UmemView)
    (s : Nib → UmemView) (j : Nib) (h : ∀ i, i ≠ j → op i = some (s i)) :
    traverseFin op = (op j).map (fun v i => if i == j then v else s i) := by
  cases hj : op j with
  | none =>
    cases ht : traverseFin op with
    | none => rfl
    | some u =>
      have h' := traverseFin_eq_some_imp ht j
      rw [hj] at h'
      contradiction
  | some v =>
    apply traverseFin_of_all_some
    intro i
    by_cases hi : i = j
    · subst i; simp only [beq_self_eq_true, ↓reduceIte, hj]
    · simp only [beq_eq_false_iff_ne.mpr hi, Bool.false_eq_true, ↓reduceIte, h i hi]

private theorem at_lcp (x n y m bank : Nat) (s t : Nib → UmemView) (p u v : NibPath)
    (hl : lcpNibs (guardBitsToNibs x n) (guardBitsToNibs y m) = (p,u,v)) :
    patriciaViewOp (.capNode x n bank s) (.capNode y m bank t) =
    (traverseFin (fun i => patriciaViewOp (child bank u s i) (child bank v t i))).map
      (node bank p) := by
  have h := lcpNibs_reconstruct (guardBitsToNibs x n) (guardBitsToNibs y m)
  rw [hl] at h
  have hn := congrArg List.length h.1
  have hm := congrArg List.length h.2
  simp only [List.length_append, guard_length] at hn hm
  let fuel := umemGuardDepth (.capNode x n bank s) + umemGuardDepth (.capNode y m bank t)
  have rec_eq (a b) (ha : umemGuardDepth a + umemGuardDepth b < fuel) :
      patriciaViewOpFuel fuel a b = patriciaViewOp a b :=
    fuel_stable _ _ _ _ ha (Nat.lt_succ_self _)
  conv => lhs; unfold patriciaViewOp patriciaViewOpFuel
  simp only [beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hl]
  cases u <;> cases v <;> dsimp only [child]
  · have eq : (fun i => patriciaViewOpFuel fuel (s i) (t i)) =
        (fun i => patriciaViewOp (s i) (t i)) := by
      funext i
      have hs := maxFin_ge (fun j => umemGuardDepth (s j)) i
      have ht := maxFin_ge (fun j => umemGuardDepth (t j)) i
      exact rec_eq _ _ (by simp only [fuel, umemGuardDepth]; omega)
    rw [eq]
    cases traverseFin (fun i => patriciaViewOp (s i) (t i)) <;> rfl
  · rename_i j js
    have hs := maxFin_ge (fun i => umemGuardDepth (s i)) j
    rw [List.length_cons] at hm
    rw [rec_eq (s j) (.capNode (nibsToGuardBits js) js.length bank t)
      (by simp only [fuel, umemGuardDepth]; omega)]
    rw [traverse_update _ s j (fun i hi => by simp only [ite_eq_right hi, patriciaViewOp_hole_right])]
    simp only [↓reduceIte, node]
    cases patriciaViewOp (s j) (.capNode (nibsToGuardBits js) js.length bank t) <;> rfl
  · rename_i i tail
    have ht := maxFin_ge (fun j => umemGuardDepth (t j)) i
    rw [List.length_cons] at hn
    rw [rec_eq (.capNode (nibsToGuardBits tail) tail.length bank s) (t i)
      (by simp only [fuel, umemGuardDepth]; omega)]
    rw [traverse_update _ t i (fun j hj => by simp only [ite_eq_right hj, patriciaViewOp_hole_left])]
    simp only [↓reduceIte, node]
    cases patriciaViewOp (.capNode (nibsToGuardBits tail) tail.length bank s) (t i) <;> rfl
  · rename_i i tail j js
    have hne := lcpNibs_divergent_ne hl
    rw [traverseFin_of_all_some _ (fun k =>
        if k == i then node bank tail s else if k == j then node bank js t else .hole)]
    · rfl
    · intro k
      by_cases hi : k = i
      · subst k
        simp only [beq_self_eq_true, ↓reduceIte, ite_eq_right hne, patriciaViewOp_hole_right]
      · simp only [beq_iff_eq, ite_eq_right hi, patriciaViewOp_hole_left]

private def common (u v : NibPath) : NibPath := (lcpNibs u v).1

private theorem common_cons (i j : Nib) (p q : NibPath) :
    common (i :: p) (j :: q) = if i = j then i :: common p q else [] := by
  simp only [common, lcpNibs, beq_iff_eq]
  split <;> rfl

private theorem common_assoc (p q r : NibPath) :
    common (common p q) r = common p (common q r) := by
  induction p generalizing q r with
  | nil => rfl
  | cons i p ih =>
    cases q with
    | nil => rfl
    | cons j q =>
      cases r with
      | nil => cases common (i :: p) (j :: q) <;> rfl
      | cons k r =>
        by_cases hij : i = j <;> by_cases hjk : j = k
        · subst j; subst k; simp only [common_cons, ↓reduceIte, ih]
        · subst j; simp only [common_cons, hjk, ↓reduceIte]; rfl
        · subst k; simp only [common_cons, hij, ↓reduceIte]; rfl
        · simp only [common_cons, hij, hjk, ↓reduceIte]; rfl

private theorem cap_decomp (x n y m bank : Nat) (s t : Nib → UmemView) :
    let p := guardBitsToNibs x n
    let q := guardBitsToNibs y m
    let r := common p q
    let op := patriciaViewOp (.capNode x n bank s) (.capNode y m bank t)
    let atSlot := fun i => patriciaViewOp (child bank p s i) (child bank q t i)
    (∀ z, op = some z → ∃ u, z = node bank r u ∧
      ∀ i, atSlot i = some (child bank r u i)) ∧
    ((∀ i, (atSlot i).isSome = true) → op.isSome = true) := by
  dsimp only [common]
  rcases hl : lcpNibs (guardBitsToNibs x n) (guardBitsToNibs y m) with ⟨r,u,v⟩
  have h := lcpNibs_reconstruct (guardBitsToNibs x n) (guardBitsToNibs y m)
  rw [hl] at h
  rw [at_lcp _ _ _ _ _ _ _ _ _ _ hl, ← h.1, ← h.2]
  cases r with
  | nil =>
    simp only [List.nil_append]
    constructor
    · intro z hz
      obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp hz
      exact ⟨w, rfl, traverseFin_eq_some_imp hw⟩
    · intro ha
      rw [traverseFin_of_all_some _ _ (fun i => (Option.some_get (ha i)).symm)]
      rfl
  | cons j js =>
    rw [← h.1, ← h.2] at hl
    simp only [List.cons_append, lcpNibs, beq_self_eq_true, ↓reduceIte] at hl
    have hl' : lcpNibs (js ++ u) (js ++ v) = (js,u,v) := by
      rcases h' : lcpNibs (js ++ u) (js ++ v) with ⟨k,a,b⟩
      rw [h'] at hl
      simp only [Prod.mk.injEq, List.cons.injEq, true_and] at hl
      exact Prod.ext hl.1 (Prod.ext hl.2.1 hl.2.2)
    have hchild : patriciaViewOp (node bank (js ++ u) s) (node bank (js ++ v) t) =
        (traverseFin (fun i => patriciaViewOp (child bank u s i) (child bank v t i))).map
          (node bank js) :=
      at_lcp _ _ _ _ bank s t js u v (by
        rw [guardBitsToNibs_nibsToGuardBits, guardBitsToNibs_nibsToGuardBits, hl'])
    simp only [List.cons_append, child]
    constructor
    · intro z hz
      obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp hz
      refine ⟨w, rfl, fun i => ?_⟩
      by_cases hi : i = j
      · simp only [hi, ↓reduceIte, hchild]
        exact congrArg (Option.map (node bank js)) hw
      · simp only [ite_eq_right hi, patriciaViewOp_hole_left]
    · intro ha
      have hj := ha j
      simp only [↓reduceIte, hchild, Option.isSome_map] at hj
      rw [Option.isSome_map]
      exact hj

private theorem same_bank {x n y m bank bank' : Nat} {s t : Nib → UmemView} {z : UmemView}
    (h : patriciaViewOp (.capNode x n bank s) (.capNode y m bank' t) = some z) :
    bank = bank' := by
  by_cases he : bank = bank'
  · exact he
  · simp only [patriciaViewOp, patriciaViewOpFuel, beq_eq_false_iff_ne.mpr he,
      Bool.not_false, ↓reduceIte] at h
    contradiction

private theorem node_ext (bank : Nat) (g : NibPath) (s t : Nib → UmemView)
    (h : ∀ i, child bank g s i = child bank g t i) : node bank g s = node bank g t := by
  cases g with
  | nil => exact congrArg (node bank []) (funext h)
  | cons j js =>
    have hj := h j
    simp only [child, ↓reduceIte, node, UmemView.capNode.injEq, true_and] at hj
    rw [hj]

private theorem rotate (depth : Nat) (a b c ab abc : UmemView)
    (hdepth : umemGuardDepth a < depth)
    (hab : patriciaViewOp a b = some ab)
    (habc : patriciaViewOp ab c = some abc) :
    ∃ bc, patriciaViewOp b c = some bc ∧ patriciaViewOp a bc = some abc := by
  induction depth generalizing a b c ab abc with
  | zero => omega
  | succ depth ih =>
    cases a with
    | hole =>
      injection hab with he; subst ab
      exact ⟨abc, habc, rfl⟩
    | roSensory d =>
      cases b with
      | hole =>
        injection hab with he; subst ab
        exact ⟨c, rfl, habc⟩
      | exclLeaf _ | capNode _ _ _ _ => cases hab
      | roSensory d' =>
        change (if d = d' then some (.roSensory d) else none) = some ab at hab
        split at hab
        · subst d'; injection hab with he; subst ab
          refine ⟨abc, habc, ?_⟩
          have heq : abc = .roSensory d := by
            cases c with
            | hole => exact (Option.some.inj habc).symm
            | exclLeaf _ | capNode _ _ _ _ => cases habc
            | roSensory d' =>
              change (if d = d' then some (.roSensory d) else none) = some abc at habc
              split at habc
              · exact (Option.some.inj habc).symm
              · contradiction
          rw [heq]
          simp only [patriciaViewOp, patriciaViewOpFuel, ↓reduceIte]
        · contradiction
    | exclLeaf k =>
      cases b with
      | hole =>
        injection hab with he; subst ab
        exact ⟨c, rfl, habc⟩
      | roSensory _ | exclLeaf _ | capNode _ _ _ _ => cases hab
    | capNode x n bank s =>
      cases b with
      | hole =>
        injection hab with he; subst ab
        exact ⟨c, rfl, habc⟩
      | roSensory _ | exclLeaf _ => cases hab
      | capNode y m bank' t =>
        have hbank := same_bank hab
        subst bank'
        obtain ⟨v, rfl, hv⟩ := (cap_decomp x n y m bank s t).1 _ hab
        unfold node at habc
        cases c with
        | hole =>
          rw [patriciaViewOp_hole_right] at habc
          exact ⟨_, patriciaViewOp_hole_right _, hab.trans habc⟩
        | roSensory _ | exclLeaf _ => cases habc
        | capNode z l bank' u =>
          have hbank := same_bank habc
          subst bank'
          obtain ⟨w, hw, hw'⟩ := (cap_decomp _ _ z l bank v u).1 _ habc
          simp only [guardBitsToNibs_nibsToGuardBits, common_assoc] at hw hw'
          have hrec (i : Nib) :=
            ih _ _ _ _ _ (Nat.lt_of_lt_of_le (child_depth x n bank s i)
              (Nat.le_of_lt_succ hdepth)) (hv i) (hw' i)
          have hbc := (cap_decomp y m z l bank t u).2 (fun i => by
            obtain ⟨bc, h, _⟩ := hrec i
            exact Option.isSome_iff_exists.mpr ⟨bc, h⟩)
          obtain ⟨bc, hbc⟩ := Option.isSome_iff_exists.mp hbc
          obtain ⟨q, rfl, hq⟩ := (cap_decomp y m z l bank t u).1 _ hbc
          refine ⟨_, hbc, ?_⟩
          let g := common (guardBitsToNibs y m) (guardBitsToNibs z l)
          have hs (i : Nib) : patriciaViewOp (child bank (guardBitsToNibs x n) s i)
              (child bank g q i) =
              some (child bank (common (guardBitsToNibs x n) g) w i) := by
            obtain ⟨bc', h, h'⟩ := hrec i
            have he : bc' = child bank g q i := Option.some.inj (h.symm.trans (hq i))
            subst bc'
            exact h'
          have hd := cap_decomp x n (nibsToGuardBits g) g.length bank s q
          simp only [guardBitsToNibs_nibsToGuardBits] at hd
          obtain ⟨abc', habc'⟩ := Option.isSome_iff_exists.mp (hd.2 (fun i => by rw [hs]; rfl))
          obtain ⟨w', hw'', hw'''⟩ := hd.1 _ habc'
          rw [hw''] at habc'
          rw [hw]
          exact habc'.trans (congrArg some (node_ext _ _ _ _
            (fun i => Option.some.inj ((hw''' i).symm.trans (hs i)))))

private theorem nil_query (x n bank : Nat) (s : Nib → UmemView) :
    guardedExclAt [] (.capNode x n bank s) = none := by
  unfold guardedExclAt resolveGuardedView
  cases guardBitsToNibs x n <;> rfl

private theorem cons_query (x n bank : Nat) (s : Nib → UmemView) (i : Nib) (p : NibPath) :
    guardedExclAt (i :: p) (.capNode x n bank s) =
      guardedExclAt p (child bank (guardBitsToNibs x n) s i) := by
  unfold guardedExclAt
  conv => lhs; unfold resolveGuardedView
  cases guardBitsToNibs x n with
  | nil => rfl
  | cons j js =>
    by_cases hi : i = j
    · subst i
      simp only [stripGuardNibs, ↓reduceIte, child, node,
        resolveGuardedView, guardBitsToNibs_nibsToGuardBits]
      cases stripGuardNibs js p with
      | none => rfl
      | some q => cases q <;> rfl
    · have hji : j.val ≠ i.val := fun he => hi (Fin.ext he.symm)
      simp only [stripGuardNibs, ite_eq_right hji, child, ite_eq_right hi, resolveGuardedView]

end Patricia

/-- Strong partial associativity. Both bracketings produce the same tree, including
compressed guards and bank labels, or both fail. -/
theorem patriciaViewOp_assoc (a b c : UmemView) :
    (patriciaViewOp a b).bind (fun ab => patriciaViewOp ab c) =
    (patriciaViewOp b c).bind (fun bc => patriciaViewOp a bc) := by
  apply Option.ext
  intro z
  rw [Option.bind_eq_some_iff, Option.bind_eq_some_iff]
  constructor
  · rintro ⟨ab, hab, hz⟩
    exact Patricia.rotate _ a b c ab z (Nat.lt_succ_self _) hab hz
  · rintro ⟨bc, hbc, hz⟩
    rw [patriciaViewOp_comm] at hbc hz
    obtain ⟨ba, hba, hz'⟩ := Patricia.rotate _ c b a bc z (Nat.lt_succ_self _) hbc hz
    rw [patriciaViewOp_comm] at hba hz'
    exact ⟨ba, hba, hz'⟩

/-- A successful pair of left-associated joins constructs the intermediate
right-hand tree, without a separate compatibility premise. -/
theorem patriciaViewOp_reassociate {a b c ab abc : UmemView}
    (hab : patriciaViewOp a b = some ab) (habc : patriciaViewOp ab c = some abc) :
    ∃ bc, patriciaViewOp b c = some bc ∧ patriciaViewOp a bc = some abc :=
  Patricia.rotate _ a b c ab abc (Nat.lt_succ_self _) hab habc

/-- Every exclusive leaf in a successful merge has exactly one source, and neither
input loses a leaf. Paths include the entire compressed guard at every level. -/
theorem guardedExclAt_patriciaViewOp_partition (p : NibPath) {a b m : UmemView}
    (h : patriciaViewOp a b = some m) :
    match guardedExclAt p m with
    | none => guardedExclAt p a = none ∧ guardedExclAt p b = none
    | some k =>
      (guardedExclAt p a = some k ∧ guardedExclAt p b = none) ∨
      (guardedExclAt p a = none ∧ guardedExclAt p b = some k) := by
  cases a with
  | hole =>
    injection h with he; subst m
    cases guardedExclAt p b
    · exact ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
  | exclLeaf k =>
    cases b with
    | hole =>
      injection h with he; subst m
      cases guardedExclAt p (.exclLeaf k)
      · exact ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
    | roSensory _ | exclLeaf _ | capNode _ _ _ _ => cases h
  | roSensory d =>
    cases b with
    | hole =>
      injection h with he; subst m
      cases p <;> exact ⟨rfl, rfl⟩
    | roSensory e =>
      change (if d = e then some (.roSensory d) else none) = some m at h
      split at h
      · injection h with he; subst m
        cases p <;> exact ⟨rfl, rfl⟩
      · contradiction
    | exclLeaf _ | capNode _ _ _ _ => cases h
  | capNode x n bank s =>
    cases b with
    | hole =>
      injection h with he; subst m
      cases guardedExclAt p (.capNode x n bank s)
      · exact ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
    | roSensory _ | exclLeaf _ => cases h
    | capNode y l bank' t =>
      have he := Patricia.same_bank h
      subst bank'
      obtain ⟨_, rfl, hslots⟩ := (Patricia.cap_decomp x n y l bank s t).1 _ h
      unfold Patricia.node
      cases p with
      | nil => simp only [Patricia.nil_query, and_self]
      | cons i tail =>
        simp only [Patricia.cons_query, guardBitsToNibs_nibsToGuardBits]
        exact guardedExclAt_patriciaViewOp_partition tail (hslots i)
termination_by structural p

theorem guardedExclAt_patriciaViewOp_left
    (a b m : UmemView) (path : NibPath) (k : ExclKind)
    (hOp : patriciaViewOp a b = some m)
    (hAt : guardedExclAt path a = some k) :
    guardedExclAt path m = some k := by
  have h := guardedExclAt_patriciaViewOp_partition path hOp
  cases hm : guardedExclAt path m with
  | none => rw [hm] at h; rw [h.1] at hAt; contradiction
  | some j =>
    rw [hm] at h
    rcases h with ⟨hj, _⟩ | ⟨hj, _⟩
    · exact hj.symm.trans hAt
    · rw [hj] at hAt; contradiction

theorem resolveGuardedView_patriciaViewOp_left
    (a b m : UmemView) (path : NibPath) (k : ExclKind)
    (hOp : patriciaViewOp a b = some m)
    (hRes : resolveGuardedView path a = some (.exclLeaf k)) :
    resolveGuardedView path m = some (.exclLeaf k) := by
  have h := guardedExclAt_patriciaViewOp_left a b m path k hOp (by
    unfold guardedExclAt; rw [hRes])
  unfold guardedExclAt at h
  cases hres : resolveGuardedView path m with
  | none => rw [hres] at h; contradiction
  | some v =>
    rw [hres] at h
    cases v with
    | exclLeaf k' => injection h with he; subst k'; rfl
    | hole | roSensory _ | capNode _ _ _ _ => cases h

/-- Two spellings of the same exclusive path, one compressed and one explicit,
cannot be combined to make two owners. -/
theorem patriciaViewOp_rejects_guard_alias (k : ExclKind) :
    let slots := fun i : Nib => if i = 2 then UmemView.exclLeaf k else .hole
    let a := UmemView.capNode 1 1 0 slots
    let b := UmemView.capNode 0 0 0
      (fun i => if i = 1 then .capNode 0 0 0 slots else .hole)
    patriciaViewOp a b = none := by
  intro slots a b
  cases h : patriciaViewOp a b with
  | none => rfl
  | some m =>
    have hpart := guardedExclAt_patriciaViewOp_partition [1, 2] h
    cases hm : guardedExclAt [1, 2] m with
    | none =>
      rw [hm] at hpart
      have hn : some k = (none : Option ExclKind) := hpart.1
      contradiction
    | some _ =>
      rw [hm] at hpart
      rcases hpart with ⟨_, hn⟩ | ⟨hn, _⟩ <;> cases hn

/-- A divergent split below a shared guard preserves both exclusive branches.
Adding the left branch a second time fails in either grouping. -/
theorem patriciaViewOp_divergence_regression :
    let left := UmemView.capNode 0x12 2 7 (fun i => if i = 4 then .exclLeaf (.soonSlot 9 2) else .hole)
    let right := UmemView.capNode 0x13 2 7 (fun i => if i = 4 then .exclLeaf (.soonSlot 10 2) else .hole)
    let joined := patriciaViewOp left right
    joined.bind (guardedExclAt [1, 2, 4]) = some (.soonSlot 9 2) ∧
    joined.bind (guardedExclAt [1, 3, 4]) = some (.soonSlot 10 2) ∧
    joined.bind (patriciaViewOp left) = none := by
  intro left right joined
  refine ⟨rfl, rfl, ?_⟩
  unfold joined
  rw [← patriciaViewOp_assoc]
  rfl

/-! ### Ownership admission

The raw partial monoids compose spatial views. The following accounting counts
each global identity at its full multiplicity, even through PATRICIA splits.
Consequently one uniqueness check on the output also checks both inputs and
their disjointness. -/

private def slotIds {n : Nat} (s : Fin n → UmemView) : List ExclKind :=
  (List.ofFn (fun i => resourceIds (s i))).flatten

private theorem slotIds_merge {n : Nat} {s t u : Fin n → UmemView}
    (h : ∀ i, (resourceIds (u i)).Perm (resourceIds (s i) ++ resourceIds (t i))) :
    (slotIds u).Perm (slotIds s ++ slotIds t) := by
  induction n with
  | zero => simp only [slotIds, List.ofFn_zero, List.flatten_nil, List.nil_append, List.Perm.refl]
  | succ n ih =>
    have hr := ih (s := fun i => s i.succ) (t := fun i => t i.succ)
      (u := fun i => u i.succ) (fun i => h i.succ)
    unfold slotIds at hr ⊢
    simp only [List.ofFn_succ, List.flatten_cons]
    refine ((h 0).append hr).trans ?_
    simp only [List.append_assoc]
    exact List.Perm.append_left _ (List.perm_append_comm_assoc _ _ _)

private theorem flatten_single_branch {n : Nat} (j : Fin n) (xs : List ExclKind) :
    (List.ofFn (fun i : Fin n => if i = j then xs else [])).flatten = xs := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    rw [List.ofFn_succ, List.flatten_cons]
    cases j using Fin.cases with
    | zero =>
      rw [ite_eq_left rfl, List.append_right_eq_self]
      apply List.flatten_eq_nil_iff.mpr
      intro l hl
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hl
      exact ite_eq_right (Fin.succ_ne_zero i)
    | succ j =>
      simp only [ite_eq_right (Ne.symm (Fin.succ_ne_zero j)), Fin.succ_inj,
        List.nil_append, ih]

private theorem slotIds_child (bank : Nat) (g : NibPath) (s : Nib → UmemView) :
    slotIds (Patricia.child bank g s) = slotIds s := by
  cases g with
  | nil => rfl
  | cons j js =>
    have he : (fun i => resourceIds (Patricia.child bank (j :: js) s i)) =
        (fun i => if i = j then slotIds s else []) := by
      funext i
      change resourceIds (if i = j then Patricia.node bank js s else .hole) =
        (if i = j then slotIds s else [])
      split <;> rfl
    exact (congrArg (fun f : Nib → List ExclKind => (List.ofFn f).flatten) he).trans
      (flatten_single_branch j (slotIds s))

/-- The fixed-guard merge preserves the multiset of global identities. -/
theorem viewOp_resourceIds_perm {a b m : UmemView} (h : viewOp a b = some m) :
    (resourceIds m).Perm (resourceIds a ++ resourceIds b) := by
  induction a generalizing b m with
  | hole =>
    injection h with he; subst m
    exact List.Perm.refl _
  | exclLeaf k =>
    cases b with
    | hole =>
      injection h with he; subst m
      rw [show resourceIds .hole = [] from rfl, List.append_nil]
    | roSensory _ | exclLeaf _ | capNode _ _ _ _ => cases h
  | roSensory d =>
    cases b with
    | hole =>
      injection h with he; subst m
      exact List.Perm.refl _
    | roSensory e =>
      change (if d = e then some (.roSensory d) else none) = some m at h
      split at h
      · injection h with he; subst m
        exact List.Perm.refl _
      · contradiction
    | exclLeaf _ | capNode _ _ _ _ => cases h
  | capNode x n bank s ih =>
    cases b with
    | hole =>
      injection h with he; subst m
      rw [show resourceIds .hole = [] from rfl, List.append_nil]
    | roSensory _ | exclLeaf _ => cases h
    | capNode y l bank' t =>
      obtain ⟨_, _, _, u, hu, rfl⟩ :=
        (viewOp_capNode_eq_some_iff x n bank s y l bank' t m).mp h
      exact slotIds_merge (s := s) (t := t) (u := u) (fun i => ih i (hu i))

private theorem patricia_resourceIds_aux (depth : Nat) (a b m : UmemView)
    (hd : umemGuardDepth a < depth) (h : patriciaViewOp a b = some m) :
    (resourceIds m).Perm (resourceIds a ++ resourceIds b) := by
  induction depth generalizing a b m with
  | zero => omega
  | succ depth ih =>
    have raw (he : patriciaViewOp a b = viewOp a b) :=
      viewOp_resourceIds_perm (a := a) (b := b) (he.symm.trans h)
    cases a with
    | hole => exact raw rfl
    | exclLeaf _ | roSensory _ => cases b <;> exact raw rfl
    | capNode x n bank s =>
      cases b with
      | hole => exact raw rfl
      | roSensory _ | exclLeaf _ => cases h
      | capNode y l bank' t =>
        have he := Patricia.same_bank h
        subst bank'
        obtain ⟨u, rfl, slots⟩ := (Patricia.cap_decomp x n y l bank s t).1 _ h
        have hp := slotIds_merge
          (s := Patricia.child bank (guardBitsToNibs x n) s)
          (t := Patricia.child bank (guardBitsToNibs y l) t)
          (u := Patricia.child bank (Patricia.common (guardBitsToNibs x n) (guardBitsToNibs y l)) u)
          (fun i => ih _ _ _ (Nat.lt_of_lt_of_le (Patricia.child_depth x n bank s i)
            (Nat.le_of_lt_succ hd)) (slots i))
        rw [slotIds_child, slotIds_child, slotIds_child] at hp
        exact hp

/-- Retagging a guard or creating a branch changes traversal order but never
creates or drops a global identity. -/
theorem patriciaViewOp_resourceIds_perm {a b m : UmemView} (h : patriciaViewOp a b = some m) :
    (resourceIds m).Perm (resourceIds a ++ resourceIds b) :=
  patricia_resourceIds_aux _ a b m (Nat.lt_succ_self _) h

/-- A structural split of an admissible whole has two admissible, ID-disjoint
parts. Conversely, these three checks suffice to admit the recomposed whole. -/
theorem splitView_uniqueResourceIds_iff {m a b : UmemView} (h : SplitView m a b) :
    uniqueResourceIds m = true ↔
    (resourceIds a).Nodup ∧ (resourceIds b).Nodup ∧
      ∀ x ∈ resourceIds a, ∀ y ∈ resourceIds b, x ≠ y := by
  rw [uniqueResourceIds, decide_eq_true_eq, (viewOp_resourceIds_perm h).nodup_iff,
    List.nodup_append]

/-- The same global identity check applies when composing compressed paths. -/
@[expose] def checkedPatriciaViewOp (a b : UmemView) : Option UmemView :=
  (patriciaViewOp a b).filter uniqueResourceIds

private theorem checkedMerge_iff {a b m : UmemView} {r : Option UmemView}
    (hp : r = some m → (resourceIds m).Perm (resourceIds a ++ resourceIds b)) :
    r.filter uniqueResourceIds = some m ↔ r = some m ∧
    (resourceIds a).Nodup ∧ (resourceIds b).Nodup ∧
      ∀ x ∈ resourceIds a, ∀ y ∈ resourceIds b, x ≠ y := by
  rw [Option.filter_eq_some_iff, uniqueResourceIds, decide_eq_true_eq, ← List.nodup_append]
  exact ⟨fun ⟨h, hu⟩ => ⟨h, (hp h).nodup hu⟩,
    fun ⟨h, hu⟩ => ⟨h, (hp h).symm.nodup hu⟩⟩

theorem checkedViewOp_eq_some_iff {a b m : UmemView} :
    checkedViewOp a b = some m ↔ viewOp a b = some m ∧
    (resourceIds a).Nodup ∧ (resourceIds b).Nodup ∧
      ∀ x ∈ resourceIds a, ∀ y ∈ resourceIds b, x ≠ y :=
  checkedMerge_iff viewOp_resourceIds_perm

theorem checkedPatriciaViewOp_eq_some_iff {a b m : UmemView} :
    checkedPatriciaViewOp a b = some m ↔ patriciaViewOp a b = some m ∧
    (resourceIds a).Nodup ∧ (resourceIds b).Nodup ∧
      ∀ x ∈ resourceIds a, ∀ y ∈ resourceIds b, x ≠ y :=
  checkedMerge_iff patriciaViewOp_resourceIds_perm

private theorem filter_unique_bind (o : Option UmemView) (k : UmemView → Option UmemView)
    (mono : ∀ m z, k m = some z → uniqueResourceIds z = true → uniqueResourceIds m = true) :
    (o.filter uniqueResourceIds).bind (fun m => (k m).filter uniqueResourceIds) =
      (o.bind k).filter uniqueResourceIds := by
  apply Option.ext
  intro z
  simp only [Option.bind_eq_some_iff, Option.filter_eq_some_iff]
  constructor
  · rintro ⟨m, ⟨hm, _⟩, hz, hu⟩
    exact ⟨⟨m, hm, hz⟩, hu⟩
  · rintro ⟨⟨m, hm, hz⟩, hu⟩
    exact ⟨m, ⟨hm, mono m z hz hu⟩, hz, hu⟩

private theorem checkedMerge_assoc (op : UmemView → UmemView → Option UmemView)
    (hp : ∀ {a b m}, op a b = some m →
      (resourceIds m).Perm (resourceIds a ++ resourceIds b))
    (assoc : ∀ a b c, (op a b).bind (fun ab => op ab c) = (op b c).bind (op a))
    (a b c : UmemView) :
    ((op a b).filter uniqueResourceIds).bind (fun ab => (op ab c).filter uniqueResourceIds) =
    ((op b c).filter uniqueResourceIds).bind (fun bc => (op a bc).filter uniqueResourceIds) := by
  have sub {x y m} (h : op x y = some m) (hu : uniqueResourceIds m = true) :
      uniqueResourceIds x = true ∧ uniqueResourceIds y = true := by
    simp only [uniqueResourceIds, decide_eq_true_eq] at hu ⊢
    obtain ⟨hx, hy, _⟩ := List.nodup_append.mp ((hp h).nodup hu)
    exact ⟨hx, hy⟩
  rw [filter_unique_bind _ (fun ab => op ab c) (fun _ _ h hu => (sub h hu).1),
      filter_unique_bind _ (op a) (fun _ _ h hu => (sub h hu).2), assoc]

theorem checkedViewOp_assoc (a b c : UmemView) :
    (checkedViewOp a b).bind (fun ab => checkedViewOp ab c) =
    (checkedViewOp b c).bind (fun bc => checkedViewOp a bc) :=
  checkedMerge_assoc viewOp viewOp_resourceIds_perm viewOp_assoc a b c

theorem checkedPatriciaViewOp_assoc (a b c : UmemView) :
    (checkedPatriciaViewOp a b).bind (fun ab => checkedPatriciaViewOp ab c) =
    (checkedPatriciaViewOp b c).bind (fun bc => checkedPatriciaViewOp a bc) :=
  checkedMerge_assoc patriciaViewOp patriciaViewOp_resourceIds_perm patriciaViewOp_assoc a b c

/-- The structural merge succeeds at two different compressed addresses.
Only a distinct lease generation may coexist with the first lease. -/
theorem checkedPatriciaViewOp_rejects_lease_alias :
    let branch (g gen : Nat) := UmemView.capNode g 1 0
      (fun i => if i = 2 then .exclLeaf (.inFlightLease 5 gen) else .hole)
    (patriciaViewOp (branch 1 0) (branch 2 0)).isSome = true ∧
    checkedPatriciaViewOp (branch 1 0) (branch 2 0) = none ∧
    (checkedPatriciaViewOp (branch 1 0) (branch 2 1)).isSome = true := by
  exact ⟨rfl, rfl, rfl⟩

end Aurora.Core.Umem

end
