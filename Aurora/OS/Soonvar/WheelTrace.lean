module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/
public import Aurora.OS.Soonvar.LVarAndWheel

/-!
# The timing wheel wakes each timer once, at its deadline

`ClockWheel` is the hierarchical wheel of Varghese and Lauck: four levels of
64 slots, a bucket visited when the clock crosses its slot boundary, entries
not yet due filed again at a finer level. `TimerSet` below is the
specification: a clock and a list of pending `(deadline, token)` pairs, where
a tick wakes exactly the pairs whose deadline is the new time.

* `ClockWheel.tick_spec`: one tick of a well-placed wheel wakes each token as
  many times as it is pending for the new time, removes those entries, keeps
  every other entry, and leaves the wheel well placed. Cascading between
  levels is inside this statement.
* `WheelSim.run`: for every sequence of schedules, cancels and ticks, the
  wheel and the timer set produce the same wake log up to order within a tick.
* `clockWheel_wakes_exactly_once`, `clockWheel_cancelled_never_wakes`,
  `clockWheel_unscheduled_never_wakes`: counts over the wake log of a whole
  trace.
-/

public section
namespace Aurora.OS.Soonvar

/-! ## Where an entry may sit -/

theorem wheelLevelStride_cases (l : Fin 4) :
    (l.val = 0 ∧ wheelLevelStride l = 1) ∨ (l.val = 1 ∧ wheelLevelStride l = 64) ∨
    (l.val = 2 ∧ wheelLevelStride l = 4096) ∨ (l.val = 3 ∧ wheelLevelStride l = 262144) := by
  obtain ⟨v, hv⟩ := l
  match v, hv with
  | 0, _ => exact .inl ⟨rfl, rfl⟩
  | 1, _ => exact .inr (.inl ⟨rfl, rfl⟩)
  | 2, _ => exact .inr (.inr (.inl ⟨rfl, rfl⟩))
  | 3, _ => exact .inr (.inr (.inr ⟨rfl, rfl⟩))
  | n + 4, h => exact absurd h (by omega)

theorem bucket_eq_home (b : WheelBucket) (level : Fin 4) (n : Nat) (hl : b.level = level)
    (hs : b.slot.val = (n / wheelLevelStride level) % 64) : b = wheelHome level n := by
  obtain ⟨bl, bs⟩ := b
  have e : bl = level := hl
  subst e
  exact congrArg (WheelBucket.mk bl) (Fin.ext hs)

/-- An entry with deadline `d` in bucket `b` at time `now` will be visited in
time: it is not yet due, it sits in the slot named by its own digit at that
level, the slot does not come round again before the deadline's boundary, and
above level 0 that boundary is still ahead. -/
@[expose] def WheelPlaced (now : Nat) (b : WheelBucket) (d : Nat) : Prop :=
  now < d ∧ b.slot.val = (d / wheelLevelStride b.level) % 64 ∧
  d < now + 64 * wheelLevelStride b.level ∧
  (b.level.val ≠ 0 → now / wheelLevelStride b.level < d / wheelLevelStride b.level)

theorem WheelPlaced.home {now d : Nat} {b : WheelBucket} (h : WheelPlaced now b d) :
    b = wheelHome b.level d :=
  bucket_eq_home b b.level d rfl h.2.1

theorem WheelPlaced.horizon {now d : Nat} {b : WheelBucket} (h : WheelPlaced now b d) :
    d < now + 16777216 := by
  have h₃ := h.2.2.1
  rcases wheelLevelStride_cases b.level with ⟨_, st⟩ | ⟨_, st⟩ | ⟨_, st⟩ | ⟨_, st⟩ <;>
    rw [st] at h₃ <;> omega

/-- Routing files a future deadline within the horizon where it will be found. -/
theorem wheelRoute_placed (now d : Nat) (h₁ : now < d) (h₂ : d < now + 16777216) :
    WheelPlaced now (wheelRoute now d) d := by
  unfold WheelPlaced wheelRoute wheelLevelOf
  split
  · refine ⟨h₁, rfl, ?_, fun h => absurd rfl h⟩
    show d < now + 64 * 1
    omega
  · split
    · refine ⟨h₁, rfl, ?_, fun _ => ?_⟩
      · show d < now + 64 * 64
        omega
      · show now / 64 < d / 64
        omega
    · split
      · refine ⟨h₁, rfl, ?_, fun _ => ?_⟩
        · show d < now + 64 * 4096
          omega
        · show now / 4096 < d / 4096
          omega
      · refine ⟨h₁, rfl, ?_, fun _ => ?_⟩
        · show d < now + 64 * 262144
          omega
        · show now / 262144 < d / 262144
          omega

/-- A bucket the clock does not visit at the next tick keeps its entries
well placed. In particular none of them was due. -/
theorem WheelPlaced.age {now d : Nat} {b : WheelBucket} (h : WheelPlaced now b d)
    (unvisited : ¬((now + 1) % wheelLevelStride b.level = 0 ∧
      b.slot.val = ((now + 1) / wheelLevelStride b.level) % 64)) :
    WheelPlaced (now + 1) b d := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h
  unfold WheelPlaced
  rcases wheelLevelStride_cases b.level with ⟨lv, st⟩ | ⟨lv, st⟩ | ⟨lv, st⟩ | ⟨lv, st⟩
  · rw [st] at h₂ h₃ unvisited ⊢
    exact ⟨by omega, h₂, by omega, fun hne => absurd lv hne⟩
  · have h₄' := h₄ (by omega)
    rw [st] at h₂ h₃ h₄' unvisited ⊢
    exact ⟨by omega, h₂, by omega, fun _ => by omega⟩
  · have h₄' := h₄ (by omega)
    rw [st] at h₂ h₃ h₄' unvisited ⊢
    exact ⟨by omega, h₂, by omega, fun _ => by omega⟩
  · have h₄' := h₄ (by omega)
    rw [st] at h₂ h₃ h₄' unvisited ⊢
    exact ⟨by omega, h₂, by omega, fun _ => by omega⟩

/-! ## Counting -/

section Lists
variable {α : Type} [DecidableEq α]

private theorem count_cons_ite (x e : α) (l : List α) :
    (x :: l).count e = l.count e + if x = e then 1 else 0 := by
  simp [List.count_cons]

private theorem count_zero_of_forall_ne (l : List α) (e : α) (h : ∀ x ∈ l, x ≠ e) :
    l.count e = 0 := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have tail := ih (fun y hy => h y (List.mem_cons.mpr (.inr hy)))
    have head : x ≠ e := h x (List.mem_cons.mpr (.inl rfl))
    simp [count_cons_ite, tail, head]

private theorem count_filter_ite (p : α → Bool) (l : List α) (e : α) :
    (l.filter p).count e = if p e = true then l.count e else 0 := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    by_cases hp : p x = true
    · by_cases he : p e = true
      · simp [List.filter_cons, hp, he, count_cons_ite, ih]
      · have ne : x ≠ e := by
          intro same
          subst same
          exact he hp
        simp [List.filter_cons, hp, he, count_cons_ite, ih, ne]
    · by_cases he : p e = true
      · have ne : x ≠ e := by
          intro same
          subst same
          exact hp he
        simp [List.filter_cons, hp, he, count_cons_ite, ih, ne]
      · simp [List.filter_cons, hp, he, ih]

end Lists

section Count
variable {Token : Type} [DecidableEq Token]

/-- Occurrences of an entry in its four candidate buckets, one per level. -/
@[expose] def bucketsCount (g : WheelBucket → List (Nat × Token)) (e : Nat × Token) : Nat :=
  (g (wheelHome 0 e.1)).count e + (g (wheelHome 1 e.1)).count e +
  (g (wheelHome 2 e.1)).count e + (g (wheelHome 3 e.1)).count e

/-- How many times an entry is pending in a wheel. -/
@[expose] def ClockWheel.count (w : ClockWheel Token) (e : Nat × Token) : Nat :=
  bucketsCount w.buckets e

/-- Every entry is where the clock will find it. -/
@[expose] def ClockWheel.WF (w : ClockWheel Token) : Prop :=
  ∀ b x, x ∈ w.buckets b → WheelPlaced w.nowTick b x.1

private theorem fin4_swap (l : Fin 4) (f : Fin 4 → Nat) (A : Nat) :
    (if (0 : Fin 4) = l then A else f 0) + (if (1 : Fin 4) = l then A else f 1) +
    (if (2 : Fin 4) = l then A else f 2) + (if (3 : Fin 4) = l then A else f 3) + f l =
    f 0 + f 1 + f 2 + f 3 + A := by
  obtain ⟨v, hv⟩ := l
  match v, hv with
  | 0, _ =>
    show A + f 1 + f 2 + f 3 + f 0 = f 0 + f 1 + f 2 + f 3 + A
    omega
  | 1, _ =>
    show f 0 + A + f 2 + f 3 + f 1 = f 0 + f 1 + f 2 + f 3 + A
    omega
  | 2, _ =>
    show f 0 + f 1 + A + f 3 + f 2 = f 0 + f 1 + f 2 + f 3 + A
    omega
  | 3, _ =>
    show f 0 + f 1 + f 2 + A + f 3 = f 0 + f 1 + f 2 + f 3 + A
    omega
  | n + 4, h => exact absurd h (by omega)

private theorem updateKey_hit (g : WheelBucket → List (Nat × Token)) (b : WheelBucket)
    (v : List (Nat × Token)) : updateKey g b v b = v := by
  simp [updateKey, Aurora.Prelude.updateKey]

private theorem updateKey_miss (g : WheelBucket → List (Nat × Token)) (b c : WheelBucket)
    (v : List (Nat × Token)) (ne : c ≠ b) : updateKey g b v c = g c := by
  simp [updateKey, Aurora.Prelude.updateKey, ne]

/-- Replacing the content of one of an entry's own buckets. -/
theorem bucketsCount_update_home (g : WheelBucket → List (Nat × Token)) (b : WheelBucket)
    (v : List (Nat × Token)) (e : Nat × Token) (hb : b = wheelHome b.level e.1) :
    bucketsCount (updateKey g b v) e + (g b).count e = bucketsCount g e + v.count e := by
  have key : ∀ k : Fin 4, (updateKey g b v (wheelHome k e.1)).count e =
      if k = b.level then v.count e else (g (wheelHome k e.1)).count e := by
    intro k
    by_cases hk : k = b.level
    · have same : wheelHome k e.1 = b := by rw [hk]; exact hb.symm
      rw [ite_eq_left hk, same, updateKey_hit]
    · have ne : wheelHome k e.1 ≠ b := fun h => hk (congrArg WheelBucket.level h)
      rw [ite_eq_right hk, updateKey_miss g b _ v ne]
  have swap := fin4_swap b.level (fun k => (g (wheelHome k e.1)).count e) (v.count e)
  have last : (g (wheelHome b.level e.1)).count e = (g b).count e := by rw [← hb]
  have unfolded : bucketsCount (updateKey g b v) e =
      (if (0 : Fin 4) = b.level then v.count e else (g (wheelHome 0 e.1)).count e) +
      (if (1 : Fin 4) = b.level then v.count e else (g (wheelHome 1 e.1)).count e) +
      (if (2 : Fin 4) = b.level then v.count e else (g (wheelHome 2 e.1)).count e) +
      (if (3 : Fin 4) = b.level then v.count e else (g (wheelHome 3 e.1)).count e) := by
    unfold bucketsCount
    rw [key 0, key 1, key 2, key 3]
  have plain : bucketsCount g e = (g (wheelHome 0 e.1)).count e + (g (wheelHome 1 e.1)).count e +
      (g (wheelHome 2 e.1)).count e + (g (wheelHome 3 e.1)).count e := rfl
  have swap' : (if (0 : Fin 4) = b.level then v.count e else (g (wheelHome 0 e.1)).count e) +
      (if (1 : Fin 4) = b.level then v.count e else (g (wheelHome 1 e.1)).count e) +
      (if (2 : Fin 4) = b.level then v.count e else (g (wheelHome 2 e.1)).count e) +
      (if (3 : Fin 4) = b.level then v.count e else (g (wheelHome 3 e.1)).count e) +
      (g (wheelHome b.level e.1)).count e =
      (g (wheelHome 0 e.1)).count e + (g (wheelHome 1 e.1)).count e +
      (g (wheelHome 2 e.1)).count e + (g (wheelHome 3 e.1)).count e + v.count e := swap
  rw [last] at swap'
  rw [unfolded, plain]
  exact swap'

/-- Replacing the content of a bucket the entry cannot be in. -/
theorem bucketsCount_update_other (g : WheelBucket → List (Nat × Token)) (b : WheelBucket)
    (v : List (Nat × Token)) (e : Nat × Token) (hb : b ≠ wheelHome b.level e.1) :
    bucketsCount (updateKey g b v) e = bucketsCount g e := by
  have key : ∀ k : Fin 4, updateKey g b v (wheelHome k e.1) = g (wheelHome k e.1) := by
    intro k
    exact updateKey_miss g b _ v (fun h => hb (by subst h; rfl))
  unfold bucketsCount
  rw [key 0, key 1, key 2, key 3]

/-- Filing one more entry in the bucket for its own deadline at any level. -/
theorem bucketsCount_add (g : WheelBucket → List (Nat × Token)) (k : Fin 4) (x e : Nat × Token) :
    bucketsCount (updateKey g (wheelHome k x.1) (x :: g (wheelHome k x.1))) e =
      bucketsCount g e + if x = e then 1 else 0 := by
  by_cases hb : wheelHome k x.1 = wheelHome (wheelHome k x.1).level e.1
  · have upd := bucketsCount_update_home g (wheelHome k x.1) (x :: g (wheelHome k x.1)) e hb
    rw [count_cons_ite] at upd
    by_cases hx : x = e
    · rw [ite_eq_left hx] at upd
      rw [ite_eq_left hx]
      omega
    · rw [ite_eq_right hx] at upd
      rw [ite_eq_right hx]
      omega
  · have ne : x ≠ e := by
      intro same
      subst same
      exact hb rfl
    have other := bucketsCount_update_other g (wheelHome k x.1) (x :: g (wheelHome k x.1)) e hb
    simp [other, ne]

theorem ClockWheel.count_eq_zero (w : ClockWheel Token) (e : Nat × Token)
    (h : ∀ b, e ∉ w.buckets b) : w.count e = 0 := by
  have z : ∀ b, (w.buckets b).count e = 0 := fun b =>
    count_zero_of_forall_ne _ e (fun x hx same => h b (by rw [← same]; exact hx))
  have plain : w.count e = (w.buckets (wheelHome 0 e.1)).count e +
      (w.buckets (wheelHome 1 e.1)).count e + (w.buckets (wheelHome 2 e.1)).count e +
      (w.buckets (wheelHome 3 e.1)).count e := rfl
  have z₀ := z (wheelHome 0 e.1)
  have z₁ := z (wheelHome 1 e.1)
  have z₂ := z (wheelHome 2 e.1)
  have z₃ := z (wheelHome 3 e.1)
  omega

/-! ## One visited bucket -/

theorem ClockWheel.sift_due (now : Nat) (acc : ClockWheel Token) (ready : List Token)
    (x : Nat × Token) (due : x.1 ≤ now) :
    ClockWheel.sift now (acc, ready) x = (acc, x.2 :: ready) := by
  unfold ClockWheel.sift
  exact ite_eq_left due

theorem ClockWheel.sift_later (now : Nat) (acc : ClockWheel Token) (ready : List Token)
    (x : Nat × Token) (later : ¬x.1 ≤ now) :
    ClockWheel.sift now (acc, ready) x =
      ({ acc with
          buckets := updateKey acc.buckets (wheelRoute now x.1)
            (x :: acc.buckets (wheelRoute now x.1)) }, ready) := by
  unfold ClockWheel.sift
  exact ite_eq_right later

/-- Sifting a bucket's entries: the clock is unchanged, each entry not yet
due is filed once, each due entry is woken once, and nothing else moves. -/
theorem sift_fold (now : Nat) (E : List (Nat × Token)) :
    ∀ (acc : ClockWheel Token) (ready : List Token),
    (E.foldl (ClockWheel.sift now) (acc, ready)).1.nowTick = acc.nowTick ∧
    (∀ e, (E.foldl (ClockWheel.sift now) (acc, ready)).1.count e =
      acc.count e + if e.1 ≤ now then 0 else E.count e) ∧
    ((∀ x ∈ E, x.1 ≤ now → x.1 = now) → ∀ tok,
      (E.foldl (ClockWheel.sift now) (acc, ready)).2.count tok =
        ready.count tok + E.count (now, tok)) ∧
    (∀ b x, x ∈ (E.foldl (ClockWheel.sift now) (acc, ready)).1.buckets b →
      x ∈ acc.buckets b ∨ (x ∈ E ∧ now < x.1 ∧ b = wheelRoute now x.1)) := by
  induction E with
  | nil =>
    intro acc ready
    refine ⟨rfl, fun e => ?_, fun _ tok => ?_, fun b x hx => .inl hx⟩
    · show acc.count e = acc.count e + if e.1 ≤ now then 0 else ([] : List (Nat × Token)).count e
      by_cases he : e.1 ≤ now <;> simp [he]
    · show ready.count tok = ready.count tok + ([] : List (Nat × Token)).count (now, tok)
      simp
  | cons x xs ih =>
    intro acc ready
    by_cases due : x.1 ≤ now
    · have step : (x :: xs).foldl (ClockWheel.sift now) (acc, ready) =
          xs.foldl (ClockWheel.sift now) (acc, x.2 :: ready) := by
        show xs.foldl (ClockWheel.sift now) (ClockWheel.sift now (acc, ready) x) = _
        rw [ClockWheel.sift_due now acc ready x due]
      rw [step]
      obtain ⟨n, c, r, m⟩ := ih acc (x.2 :: ready)
      refine ⟨n, fun e => ?_, fun onTime tok => ?_, fun b y hy => ?_⟩
      · have ce := c e
        by_cases he : e.1 ≤ now
        · rw [ite_eq_left he] at ce
          rw [ite_eq_left he]
          exact ce
        · have ne : x ≠ e := by
            intro same
            subst same
            exact he due
          have cons := count_cons_ite x e xs
          rw [ite_eq_right ne] at cons
          rw [ite_eq_right he] at ce
          rw [ite_eq_right he]
          omega
      · have rt := r (fun y hy => onTime y (List.mem_cons.mpr (.inr hy))) tok
        have at_now : x.1 = now := onTime x (List.mem_cons.mpr (.inl rfl)) due
        have woke := count_cons_ite x.2 tok ready
        have cons := count_cons_ite x (now, tok) xs
        by_cases ht : x.2 = tok
        · have same : x = (now, tok) := Prod.ext at_now ht
          rw [ite_eq_left ht] at woke
          rw [ite_eq_left same] at cons
          omega
        · have ne : x ≠ (now, tok) := fun same => ht (congrArg Prod.snd same)
          rw [ite_eq_right ht] at woke
          rw [ite_eq_right ne] at cons
          omega
      · rcases m b y hy with old | ⟨mem, later, dest⟩
        · exact .inl old
        · exact .inr ⟨List.mem_cons.mpr (.inr mem), later, dest⟩
    · have step : (x :: xs).foldl (ClockWheel.sift now) (acc, ready) =
          xs.foldl (ClockWheel.sift now)
            ({ acc with
                buckets := updateKey acc.buckets (wheelRoute now x.1)
                  (x :: acc.buckets (wheelRoute now x.1)) }, ready) := by
        show xs.foldl (ClockWheel.sift now) (ClockWheel.sift now (acc, ready) x) = _
        rw [ClockWheel.sift_later now acc ready x due]
      rw [step]
      obtain ⟨n, c, r, m⟩ := ih { acc with
          buckets := updateKey acc.buckets (wheelRoute now x.1)
            (x :: acc.buckets (wheelRoute now x.1)) } ready
      have added : ∀ e, ({ acc with
          buckets := updateKey acc.buckets (wheelRoute now x.1)
            (x :: acc.buckets (wheelRoute now x.1)) } : ClockWheel Token).count e =
          acc.count e + if x = e then 1 else 0 :=
        fun e => bucketsCount_add acc.buckets (wheelLevelOf (x.1 - now)) x e
      refine ⟨n, fun e => ?_, fun onTime tok => ?_, fun b y hy => ?_⟩
      · have ce := c e
        have ae := added e
        have cons := count_cons_ite x e xs
        by_cases he : e.1 ≤ now
        · have ne : x ≠ e := by
            intro same
            subst same
            exact due he
          rw [ite_eq_left he] at ce
          rw [ite_eq_right ne] at ae
          rw [ite_eq_left he]
          omega
        · rw [ite_eq_right he] at ce
          rw [ite_eq_right he]
          by_cases hx : x = e
          · rw [ite_eq_left hx] at ae cons
            omega
          · rw [ite_eq_right hx] at ae cons
            omega
      · have rt := r (fun y hy => onTime y (List.mem_cons.mpr (.inr hy))) tok
        have ne : x ≠ (now, tok) := by
          intro same
          rw [same] at due
          exact due (Nat.le_refl now)
        have cons := count_cons_ite x (now, tok) xs
        rw [ite_eq_right ne] at cons
        omega
      · rcases m b y hy with old | ⟨mem, later, dest⟩
        · by_cases hb : b = wheelRoute now x.1
          · have inside : y ∈ x :: acc.buckets (wheelRoute now x.1) := by
              have moved : y ∈ updateKey acc.buckets (wheelRoute now x.1)
                (x :: acc.buckets (wheelRoute now x.1)) b := old
              rw [hb, updateKey_hit] at moved
              exact moved
            rcases List.mem_cons.mp inside with same | rest
            · refine .inr ⟨List.mem_cons.mpr (.inl same), ?_, ?_⟩
              · rw [same]; omega
              · rw [same]; exact hb
            · refine .inl ?_
              rw [hb]
              exact rest
          · have outside : y ∈ updateKey acc.buckets (wheelRoute now x.1)
                (x :: acc.buckets (wheelRoute now x.1)) b := old
            rw [updateKey_miss _ _ _ _ hb] at outside
            exact .inl outside
        · exact .inr ⟨List.mem_cons.mpr (.inr mem), later, dest⟩

/-- The state part-way through a tick of `w` at time `now`: the clock has
moved, entries at levels below `k` may still be placed for the old time, the
wheel and the wake list together hold what `w` held for the new time, and
every other entry is still pending. -/
structure TickMid (w : ClockWheel Token) (now k : Nat) (wr : ClockWheel Token × List Token) :
    Prop where
  clock : wr.1.nowTick = now + 1
  placed : ∀ b x, x ∈ wr.1.buckets b →
    WheelPlaced (now + 1) b x.1 ∨ (b.level.val < k ∧ WheelPlaced now b x.1)
  due : ∀ tok, wr.1.count (now + 1, tok) + wr.2.count tok = w.count (now + 1, tok)
  kept : ∀ e, e.1 ≠ now + 1 → wr.1.count e = w.count e

/-- One level of one tick. -/
theorem TickMid.cascade {w : ClockWheel Token} {now k : Nat}
    {wr : ClockWheel Token × List Token} (h : TickMid w now (k + 1) wr) (level : Fin 4)
    (hk : level.val = k) : TickMid w now k (ClockWheel.cascade wr level) := by
  obtain ⟨⟨nt, bk⟩, ready⟩ := wr
  obtain ⟨clock, mid, hdue, hkept⟩ := h
  have e : nt = now + 1 := clock
  subst e
  by_cases boundary : (now + 1) % wheelLevelStride level ≠ 0
  · have same : ClockWheel.cascade ((⟨now + 1, bk⟩ : ClockWheel Token), ready) level =
        (⟨now + 1, bk⟩, ready) := by
      unfold ClockWheel.cascade
      exact ite_eq_left boundary
    rw [same]
    refine ⟨rfl, fun b x hx => ?_, hdue, hkept⟩
    rcases mid b x hx with placed | ⟨lv, old⟩
    · exact .inl placed
    · by_cases below : b.level.val < k
      · exact .inr ⟨below, old⟩
      · have here : b.level = level := Fin.ext (by omega)
        refine .inl (old.age fun visited => boundary ?_)
        rw [← here]
        exact visited.1
  · have fold : ClockWheel.cascade ((⟨now + 1, bk⟩ : ClockWheel Token), ready) level =
        (bk (wheelHome level (now + 1))).foldl (ClockWheel.sift (now + 1))
          (⟨now + 1, updateKey bk (wheelHome level (now + 1)) []⟩, ready) := by
      unfold ClockWheel.cascade
      exact ite_eq_right boundary
    rw [fold]
    obtain ⟨n, c, r, m⟩ := sift_fold (now + 1) (bk (wheelHome level (now + 1)))
      ⟨now + 1, updateKey bk (wheelHome level (now + 1)) []⟩ ready
    have visitedPlaced : ∀ x ∈ bk (wheelHome level (now + 1)),
        WheelPlaced (now + 1) (wheelHome level (now + 1)) x.1 ∨
        WheelPlaced now (wheelHome level (now + 1)) x.1 := fun x hx =>
      (mid _ x hx).imp id (fun p => p.2)
    have exactDue : ∀ x ∈ bk (wheelHome level (now + 1)), x.1 ≤ now + 1 → x.1 = now + 1 := by
      intro x hx le
      rcases visitedPlaced x hx with p | p
      · have := p.1; omega
      · have := p.1; omega
    have isHome : ∀ x ∈ bk (wheelHome level (now + 1)),
        wheelHome level (now + 1) = wheelHome (wheelHome level (now + 1)).level x.1 := fun x hx =>
      (visitedPlaced x hx).elim (fun p => p.home) (fun p => p.home)
    have emptied : ∀ e,
        (⟨now + 1, updateKey bk (wheelHome level (now + 1)) []⟩ : ClockWheel Token).count e +
          (bk (wheelHome level (now + 1))).count e =
        (⟨now + 1, bk⟩ : ClockWheel Token).count e := by
      intro e
      by_cases hb : wheelHome level (now + 1) = wheelHome (wheelHome level (now + 1)).level e.1
      · have upd := bucketsCount_update_home bk (wheelHome level (now + 1)) [] e hb
        have nil : ([] : List (Nat × Token)).count e = 0 := by simp
        have lhs : (⟨now + 1, updateKey bk (wheelHome level (now + 1)) []⟩ :
            ClockWheel Token).count e = bucketsCount (updateKey bk (wheelHome level (now + 1)) []) e :=
          rfl
        have rhs : (⟨now + 1, bk⟩ : ClockWheel Token).count e = bucketsCount bk e := rfl
        omega
      · have none : (bk (wheelHome level (now + 1))).count e = 0 :=
          count_zero_of_forall_ne _ e (fun x hx same => hb (by rw [← same]; exact isHome x hx))
        have other := bucketsCount_update_other bk (wheelHome level (now + 1)) [] e hb
        have lhs : (⟨now + 1, updateKey bk (wheelHome level (now + 1)) []⟩ :
            ClockWheel Token).count e = bucketsCount (updateKey bk (wheelHome level (now + 1)) []) e :=
          rfl
        have rhs : (⟨now + 1, bk⟩ : ClockWheel Token).count e = bucketsCount bk e := rfl
        omega
    refine ⟨n, fun b x hx => ?_, fun tok => ?_, fun e ne => ?_⟩
    · rcases m b x hx with old | ⟨mem, later, dest⟩
      · by_cases hb : b = wheelHome level (now + 1)
        · have moved : x ∈ updateKey bk (wheelHome level (now + 1)) [] b := old
          rw [hb, updateKey_hit] at moved
          simp at moved
        · have moved : x ∈ updateKey bk (wheelHome level (now + 1)) [] b := old
          rw [updateKey_miss _ _ _ _ hb] at moved
          rcases mid b x moved with placed | ⟨lv, oldPlaced⟩
          · exact .inl placed
          · by_cases below : b.level.val < k
            · exact .inr ⟨below, oldPlaced⟩
            · have here : b.level = level := Fin.ext (by omega)
              refine .inl (oldPlaced.age fun visited => hb ?_)
              have slot := visited.2
              rw [here] at slot
              exact bucket_eq_home b level (now + 1) here slot
      · rw [dest]
        refine .inl (wheelRoute_placed (now + 1) x.1 later ?_)
        rcases visitedPlaced x mem with p | p
        · have := p.horizon; omega
        · have := p.horizon; omega
    · have cnt := c (now + 1, tok)
      have le : (now + 1, tok).1 ≤ now + 1 := Nat.le_refl _
      rw [ite_eq_left le] at cnt
      have rt := r exactDue tok
      have em := emptied (now + 1, tok)
      have before := hdue tok
      have before' : (⟨now + 1, bk⟩ : ClockWheel Token).count (now + 1, tok) + ready.count tok =
          w.count (now + 1, tok) := before
      omega
    · have ce := c e
      have em := emptied e
      have before : (⟨now + 1, bk⟩ : ClockWheel Token).count e = w.count e := hkept e ne
      by_cases le : e.1 ≤ now + 1
      · have none : (bk (wheelHome level (now + 1))).count e = 0 :=
          count_zero_of_forall_ne _ e (fun x hx same => by
            subst same
            exact ne (exactDue x hx le))
        rw [ite_eq_left le] at ce
        omega
      · rw [ite_eq_right le] at ce
        omega

/-- **One tick.** A well-placed wheel stays well placed, the clock advances by
one, each token is woken as many times as it was pending for the new time,
those entries are gone and every other entry is still pending. -/
theorem ClockWheel.tick_spec (w : ClockWheel Token) (wf : w.WF) :
    w.tick.1.WF ∧ w.tick.1.nowTick = w.nowTick + 1 ∧
    (∀ tok, w.tick.2.count tok = w.count (w.nowTick + 1, tok)) ∧
    (∀ e, w.tick.1.count e = if e.1 = w.nowTick + 1 then 0 else w.count e) := by
  have init : TickMid w w.nowTick (3 + 1) ({ w with nowTick := w.nowTick + 1 }, []) :=
    ⟨rfl, fun b x hx => .inr ⟨b.level.isLt, wf b x hx⟩, fun tok => by
      show w.count (w.nowTick + 1, tok) + ([] : List Token).count tok = w.count (w.nowTick + 1, tok)
      simp, fun _ _ => rfl⟩
  have l₃ : TickMid w w.nowTick (2 + 1) _ := init.cascade 3 rfl
  have l₂ : TickMid w w.nowTick (1 + 1) _ := l₃.cascade 2 rfl
  have l₁ : TickMid w w.nowTick (0 + 1) _ := l₂.cascade 1 rfl
  have l₀ : TickMid w w.nowTick 0 w.tick := l₁.cascade 0 rfl
  have placed : ∀ b x, x ∈ w.tick.1.buckets b → WheelPlaced (w.nowTick + 1) b x.1 := fun b x hx =>
    (l₀.placed b x hx).elim id (fun bad => absurd bad.1 (Nat.not_lt_zero _))
  have gone : ∀ e, e.1 = w.nowTick + 1 → w.tick.1.count e = 0 := fun e he =>
    ClockWheel.count_eq_zero _ _ (fun b mem => by
      have := (placed b e mem).1
      omega)
  refine ⟨fun b x hx => ?_, l₀.clock, fun tok => ?_, fun e => ?_⟩
  · rw [l₀.clock]
    exact placed b x hx
  · have total := l₀.due tok
    have zero := gone (w.nowTick + 1, tok) rfl
    omega
  · by_cases he : e.1 = w.nowTick + 1
    · rw [ite_eq_left he]
      exact gone e he
    · rw [ite_eq_right he]
      exact l₀.kept e he

/-! ## Schedule and cancel -/

theorem ClockWheel.schedule_eq (w : ClockWheel Token) (d : Nat) (tok : Token) :
    w.schedule d tok =
      if w.nowTick < d ∧ d - w.nowTick < wheelMaxTicks then
        some { w with
            buckets := updateKey w.buckets (wheelRoute w.nowTick d)
              ((d, tok) :: w.buckets (wheelRoute w.nowTick d)) }
      else none := by
  unfold ClockWheel.schedule clockWheelBucket
  by_cases h₁ : w.nowTick < d <;> by_cases h₂ : d - w.nowTick < wheelMaxTicks <;>
    simp [guard, h₁, h₂]

theorem ClockWheel.schedule_spec (w : ClockWheel Token) (d : Nat) (tok : Token) (wf : w.WF)
    (ok : w.nowTick < d ∧ d - w.nowTick < wheelMaxTicks) :
    ∃ w', w.schedule d tok = some w' ∧ w'.WF ∧ w'.nowTick = w.nowTick ∧
      ∀ e, w'.count e = w.count e + if (d, tok) = e then 1 else 0 := by
  refine ⟨{ w with
      buckets := updateKey w.buckets (wheelRoute w.nowTick d)
        ((d, tok) :: w.buckets (wheelRoute w.nowTick d)) }, ?_, fun b x hx => ?_, rfl, fun e =>
    bucketsCount_add w.buckets (wheelLevelOf (d - w.nowTick)) (d, tok) e⟩
  · rw [ClockWheel.schedule_eq]
    exact ite_eq_left ok
  · have moved : x ∈ updateKey w.buckets (wheelRoute w.nowTick d)
        ((d, tok) :: w.buckets (wheelRoute w.nowTick d)) b := hx
    show WheelPlaced w.nowTick b x.1
    by_cases hb : b = wheelRoute w.nowTick d
    · rw [hb, updateKey_hit] at moved
      rcases List.mem_cons.mp moved with same | rest
      · rw [same, hb]
        refine wheelRoute_placed w.nowTick d ok.1 ?_
        have near : d - w.nowTick < 16777216 := ok.2
        have ahead := ok.1
        omega
      · rw [hb]
        exact wf _ x rest
    · rw [updateKey_miss _ _ _ _ hb] at moved
      exact wf b x moved

omit [DecidableEq Token] in
theorem ClockWheel.empty_wf (start : Nat) : (ClockWheel.empty (Token := Token) start).WF :=
  fun _ _ hx => by simp [ClockWheel.empty] at hx

/-- Whatever `schedule` accepts leaves the wheel well placed. -/
theorem ClockWheel.schedule_wf (w w' : ClockWheel Token) (d : Nat) (tok : Token) (wf : w.WF)
    (accepted : w.schedule d tok = some w') : w'.WF := by
  by_cases ok : w.nowTick < d ∧ d - w.nowTick < wheelMaxTicks
  · obtain ⟨x, hx, placed, _⟩ := w.schedule_spec d tok wf ok
    rw [hx] at accepted
    cases accepted
    exact placed
  · rw [ClockWheel.schedule_eq, ite_eq_right ok] at accepted
    cases accepted

theorem ClockWheel.cancel_spec (w : ClockWheel Token) (tok : Token) (wf : w.WF) :
    (w.cancel tok).WF ∧ (w.cancel tok).nowTick = w.nowTick ∧
    ∀ e, (w.cancel tok).count e = if e.2 = tok then 0 else w.count e := by
  refine ⟨fun b x hx => wf b x (List.mem_filter.mp hx).1, rfl, fun e => ?_⟩
  have each : ∀ b, ((w.cancel tok).buckets b).count e =
      if e.2 = tok then 0 else (w.buckets b).count e := by
    intro b
    show ((w.buckets b).filter fun entry => decide (entry.2 ≠ tok)).count e = _
    rw [count_filter_ite]
    by_cases he : e.2 = tok <;> simp [he]
  have lhs : (w.cancel tok).count e =
      ((w.cancel tok).buckets (wheelHome 0 e.1)).count e +
      ((w.cancel tok).buckets (wheelHome 1 e.1)).count e +
      ((w.cancel tok).buckets (wheelHome 2 e.1)).count e +
      ((w.cancel tok).buckets (wheelHome 3 e.1)).count e := rfl
  have rhs : w.count e = (w.buckets (wheelHome 0 e.1)).count e +
      (w.buckets (wheelHome 1 e.1)).count e + (w.buckets (wheelHome 2 e.1)).count e +
      (w.buckets (wheelHome 3 e.1)).count e := rfl
  rw [lhs, each, each, each, each]
  by_cases he : e.2 = tok
  · simp [he]
  · rw [ite_eq_right he, ite_eq_right he, ite_eq_right he, ite_eq_right he, ite_eq_right he]
    exact rhs.symm

end Count

/-! ## The specification and the refinement -/

/-- A clock and the pending `(deadline, token)` pairs. -/
structure TimerSet (Token : Type) where
  nowTick : Nat
  pending : List (Nat × Token)

/-- What a caller can do to a timer facility. -/
inductive TimerOp (Token : Type) where
  | schedule (deadline : Nat) (token : Token)
  | cancel (token : Token)
  | tick

section Spec
variable {Token : Type} [DecidableEq Token]

/-- Apply one operation. The log holds `(time, token)` for each wake. A
schedule the wheel would reject (deadline not ahead, or beyond the 24-bit
horizon) changes nothing. A tick wakes exactly the pairs whose deadline is the
new time. -/
@[expose] def TimerSet.apply (s : TimerSet Token) :
    TimerOp Token → TimerSet Token × List (Nat × Token)
  | .schedule d tok =>
    (if s.nowTick < d ∧ d - s.nowTick < wheelMaxTicks then
        { s with pending := (d, tok) :: s.pending } else s, [])
  | .cancel tok => ({ s with pending := s.pending.filter fun e => e.2 ≠ tok }, [])
  | .tick =>
    ({ nowTick := s.nowTick + 1, pending := s.pending.filter fun e => e.1 ≠ s.nowTick + 1 },
      s.pending.filter fun e => e.1 = s.nowTick + 1)

@[expose] def TimerSet.run (s : TimerSet Token) :
    List (TimerOp Token) → TimerSet Token × List (Nat × Token)
  | [] => (s, [])
  | op :: ops => (((s.apply op).1.run ops).1, (s.apply op).2 ++ ((s.apply op).1.run ops).2)

@[expose] def ClockWheel.apply (w : ClockWheel Token) :
    TimerOp Token → ClockWheel Token × List (Nat × Token)
  | .schedule d tok => ((w.schedule d tok).getD w, [])
  | .cancel tok => (w.cancel tok, [])
  | .tick => (w.tick.1, w.tick.2.map fun tok => (w.nowTick + 1, tok))

@[expose] def ClockWheel.run (w : ClockWheel Token) :
    List (TimerOp Token) → ClockWheel Token × List (Nat × Token)
  | [] => (w, [])
  | op :: ops => (((w.apply op).1.run ops).1, (w.apply op).2 ++ ((w.apply op).1.run ops).2)

theorem ClockWheel.apply_wf (w : ClockWheel Token) (op : TimerOp Token) (wf : w.WF) :
    (w.apply op).1.WF := by
  cases op with
  | schedule d tok =>
    show ((w.schedule d tok).getD w).WF
    cases h : w.schedule d tok with
    | none => exact wf
    | some w' => exact w.schedule_wf w' d tok wf h
  | cancel tok => exact (w.cancel_spec tok wf).1
  | tick => exact (w.tick_spec wf).1

/-- Any trace of schedules, cancels and ticks keeps every entry where the
clock will find it. -/
theorem ClockWheel.run_wf (ops : List (TimerOp Token)) :
    ∀ w : ClockWheel Token, w.WF → (w.run ops).1.WF := by
  induction ops with
  | nil => exact fun _ wf => wf
  | cons op ops ih => exact fun w wf => ih _ (w.apply_wf op wf)

/-- The wheel holds exactly the timer set's pending pairs, each where the
clock will find it. -/
structure WheelSim (w : ClockWheel Token) (s : TimerSet Token) : Prop where
  placed : w.WF
  clock : w.nowTick = s.nowTick
  same : ∀ e, w.count e = s.pending.count e

theorem wheelSim_empty (start : Nat) :
    WheelSim (ClockWheel.empty (Token := Token) start) ⟨start, []⟩ :=
  ⟨ClockWheel.empty_wf start, rfl, fun e => by
    show bucketsCount (fun _ => []) e = ([] : List (Nat × Token)).count e
    simp [bucketsCount]⟩

private theorem count_tagged (n : Nat) (l : List Token) (x : Nat × Token) :
    (l.map fun tok => (n, tok)).count x = if x.1 = n then l.count x.2 else 0 := by
  induction l with
  | nil => by_cases hn : x.1 = n <;> simp [hn]
  | cons t ts ih =>
    have cons₁ := count_cons_ite (n, t) x (ts.map fun tok => (n, tok))
    have cons₂ := count_cons_ite t x.2 ts
    have shape : ((t :: ts).map fun tok => (n, tok)) = (n, t) :: ts.map fun tok => (n, tok) := rfl
    rw [shape, cons₁, ih]
    by_cases hn : x.1 = n
    · by_cases ht : t = x.2
      · have same : (n, t) = x := Prod.ext hn.symm ht
        rw [ite_eq_left hn, ite_eq_left hn, ite_eq_left same]
        rw [ite_eq_left ht] at cons₂
        omega
      · have ne : (n, t) ≠ x := fun same => ht (congrArg Prod.snd same)
        rw [ite_eq_left hn, ite_eq_left hn, ite_eq_right ne]
        rw [ite_eq_right ht] at cons₂
        omega
    · have ne : (n, t) ≠ x := fun same => hn (congrArg Prod.fst same).symm
      simp [hn, ne]

/-- One operation keeps the wheel and the timer set in step and gives the
same wakes. -/
theorem WheelSim.apply {w : ClockWheel Token} {s : TimerSet Token} (h : WheelSim w s)
    (op : TimerOp Token) :
    WheelSim (w.apply op).1 (s.apply op).1 ∧
      ∀ x, (w.apply op).2.count x = (s.apply op).2.count x := by
  obtain ⟨wf, clock, same⟩ := h
  cases op with
  | schedule d tok =>
    refine ⟨?_, fun _ => rfl⟩
    by_cases ok : w.nowTick < d ∧ d - w.nowTick < wheelMaxTicks
    · obtain ⟨w', is, wf', clock', cnt⟩ := ClockWheel.schedule_spec w d tok wf ok
      have ok' : s.nowTick < d ∧ d - s.nowTick < wheelMaxTicks := by rw [← clock]; exact ok
      have left : (w.apply (.schedule d tok)).1 = w' :=
        congrArg (fun o => o.getD w) is
      have right : (s.apply (.schedule d tok)).1 = { s with pending := (d, tok) :: s.pending } := by
        show (if s.nowTick < d ∧ d - s.nowTick < wheelMaxTicks then
          { s with pending := (d, tok) :: s.pending } else s) = _
        exact ite_eq_left ok'
      rw [left, right]
      refine ⟨wf', clock'.trans clock, fun e => ?_⟩
      have ce := cnt e
      have se := same e
      have cons := count_cons_ite (d, tok) e s.pending
      show w'.count e = ((d, tok) :: s.pending).count e
      by_cases hx : (d, tok) = e
      · rw [ite_eq_left hx] at ce cons
        omega
      · rw [ite_eq_right hx] at ce cons
        omega
    · have ok' : ¬(s.nowTick < d ∧ d - s.nowTick < wheelMaxTicks) := by rw [← clock]; exact ok
      have rejected := ClockWheel.schedule_eq w d tok
      rw [ite_eq_right ok] at rejected
      have left : (w.apply (.schedule d tok)).1 = w :=
        congrArg (fun o => o.getD w) rejected
      have right : (s.apply (.schedule d tok)).1 = s := by
        show (if s.nowTick < d ∧ d - s.nowTick < wheelMaxTicks then
          { s with pending := (d, tok) :: s.pending } else s) = _
        exact ite_eq_right ok'
      rw [left, right]
      exact ⟨wf, clock, same⟩
  | cancel tok =>
    refine ⟨?_, fun _ => rfl⟩
    obtain ⟨wf', clock', cnt⟩ := ClockWheel.cancel_spec w tok wf
    refine ⟨wf', clock'.trans clock, fun e => ?_⟩
    show (w.cancel tok).count e = (s.pending.filter fun x => decide (x.2 ≠ tok)).count e
    rw [cnt e, count_filter_ite, same e]
    by_cases he : e.2 = tok <;> simp [he]
  | tick =>
    obtain ⟨wf', clock', woke, kept⟩ := ClockWheel.tick_spec w wf
    refine ⟨⟨wf', clock'.trans (congrArg (· + 1) clock), fun e => ?_⟩, fun x => ?_⟩
    · show w.tick.1.count e = (s.pending.filter fun x => decide (x.1 ≠ s.nowTick + 1)).count e
      rw [kept e, count_filter_ite, same e, clock]
      by_cases he : e.1 = s.nowTick + 1 <;> simp [he]
    · show (w.tick.2.map fun tok => (w.nowTick + 1, tok)).count x =
        (s.pending.filter fun e => decide (e.1 = s.nowTick + 1)).count x
      rw [count_tagged, count_filter_ite, clock]
      by_cases hx : x.1 = s.nowTick + 1
      · have whole : (w.nowTick + 1, x.2) = x := Prod.ext (by rw [clock]; exact hx.symm) rfl
        have wk := woke x.2
        rw [whole, same x] at wk
        rw [ite_eq_left hx, wk]
        simp [hx]
      · rw [ite_eq_right hx]
        simp [hx]

/-- **Refinement.** After any sequence of schedules, cancels and ticks the
wheel still matches the timer set, and the two wake logs contain every
`(time, token)` the same number of times. -/
theorem WheelSim.run {w : ClockWheel Token} {s : TimerSet Token} (h : WheelSim w s)
    (ops : List (TimerOp Token)) :
    WheelSim (w.run ops).1 (s.run ops).1 ∧ ∀ x, (w.run ops).2.count x = (s.run ops).2.count x := by
  induction ops generalizing w s with
  | nil => exact ⟨h, fun _ => rfl⟩
  | cons op ops ih =>
    obtain ⟨next, wakes⟩ := h.apply op
    obtain ⟨final, rest⟩ := ih next
    refine ⟨final, fun x => ?_⟩
    have wx := wakes x
    have rx := rest x
    show ((w.apply op).2 ++ ((w.apply op).1.run ops).2).count x =
      ((s.apply op).2 ++ ((s.apply op).1.run ops).2).count x
    rw [List.count_append, List.count_append]
    omega

/-! ## Counting wakes over a whole trace -/

/-- The operation schedules or cancels this token. -/
@[expose] def TimerOp.mentions (tok : Token) : TimerOp Token → Prop
  | .schedule _ t => t = tok
  | .cancel t => t = tok
  | .tick => False

/-- No pending deadline has passed. -/
@[expose] def TimerSet.Fresh (s : TimerSet Token) : Prop := ∀ e ∈ s.pending, s.nowTick < e.1

private theorem fresh_count_zero {s : TimerSet Token} (fresh : s.Fresh) (n : Nat) (tok : Token)
    (past : n ≤ s.nowTick) : s.pending.count (n, tok) = 0 :=
  count_zero_of_forall_ne _ _ (fun e he same => by
    have ahead := fresh e he
    rw [same] at ahead
    exact absurd past (Nat.not_le_of_lt ahead))

private theorem silent_log {s : TimerSet Token} (fresh : s.Fresh) (n : Nat) (tok : Token) :
    ([] : List (Nat × Token)).count (n, tok) =
      if n ≤ s.nowTick then s.pending.count (n, tok) else 0 := by
  by_cases past : n ≤ s.nowTick
  · simp [past, fresh_count_zero fresh n tok past]
  · simp [past]

theorem TimerSet.apply_schedule (s : TimerSet Token) (d : Nat) (tok : Token) :
    s.apply (.schedule d tok) =
      (if s.nowTick < d ∧ d - s.nowTick < wheelMaxTicks then
        { s with pending := (d, tok) :: s.pending } else s, []) := rfl

/-- One operation that does not mention a token: its pending pairs move only
by being woken, and only when the clock reaches their deadline. -/
private theorem apply_quiet (s : TimerSet Token) (fresh : s.Fresh) (tok : Token)
    (op : TimerOp Token) (quiet : ¬op.mentions tok) :
    (s.apply op).1.Fresh ∧ s.nowTick ≤ (s.apply op).1.nowTick ∧
    ∀ n, (s.apply op).2.count (n, tok) + (s.apply op).1.pending.count (n, tok) =
        s.pending.count (n, tok) ∧
      (s.apply op).2.count (n, tok) =
        if n ≤ (s.apply op).1.nowTick then s.pending.count (n, tok) else 0 := by
  cases op with
  | schedule d t =>
    have other : t ≠ tok := quiet
    by_cases ok : s.nowTick < d ∧ d - s.nowTick < wheelMaxTicks
    · have shape : s.apply (.schedule d t) = ({ s with pending := (d, t) :: s.pending }, []) := by
        rw [TimerSet.apply_schedule, ite_eq_left ok]
      rw [shape]
      refine ⟨fun e he => ?_, Nat.le_refl _, fun n => ⟨?_, silent_log fresh n tok⟩⟩
      · rcases List.mem_cons.mp he with same | old
        · rw [same]; exact ok.1
        · exact fresh e old
      · have ne : (d, t) ≠ (n, tok) := fun same => other (congrArg Prod.snd same)
        have cons := count_cons_ite (d, t) (n, tok) s.pending
        rw [ite_eq_right ne] at cons
        show ([] : List (Nat × Token)).count (n, tok) + ((d, t) :: s.pending).count (n, tok) =
          s.pending.count (n, tok)
        have nil : ([] : List (Nat × Token)).count (n, tok) = 0 := by simp
        omega
    · have shape : s.apply (.schedule d t) = (s, []) := by
        rw [TimerSet.apply_schedule, ite_eq_right ok]
      rw [shape]
      refine ⟨fresh, Nat.le_refl _, fun n => ⟨?_, silent_log fresh n tok⟩⟩
      show ([] : List (Nat × Token)).count (n, tok) + s.pending.count (n, tok) =
        s.pending.count (n, tok)
      simp
  | cancel t =>
    have other : t ≠ tok := quiet
    refine ⟨fun e he => fresh e (List.mem_filter.mp he).1, Nat.le_refl _, fun n =>
      ⟨?_, silent_log fresh n tok⟩⟩
    have keep : decide ((n, tok).2 ≠ t) = true := decide_eq_true (fun same => other same.symm)
    have filtered := count_filter_ite (fun e : Nat × Token => decide (e.2 ≠ t)) s.pending (n, tok)
    rw [ite_eq_left keep] at filtered
    show ([] : List (Nat × Token)).count (n, tok) +
        (s.pending.filter fun e => decide (e.2 ≠ t)).count (n, tok) = s.pending.count (n, tok)
    have nil : ([] : List (Nat × Token)).count (n, tok) = 0 := by simp
    omega
  | tick =>
    refine ⟨fun e he => ?_, Nat.le_succ _, fun n => ?_⟩
    · have mem := List.mem_filter.mp he
      have ahead := fresh e mem.1
      have ne : e.1 ≠ s.nowTick + 1 := of_decide_eq_true mem.2
      show s.nowTick + 1 < e.1
      omega
    · have woken := count_filter_ite (fun e : Nat × Token => decide (e.1 = s.nowTick + 1))
        s.pending (n, tok)
      have left := count_filter_ite (fun e : Nat × Token => decide (e.1 ≠ s.nowTick + 1))
        s.pending (n, tok)
      show (s.pending.filter fun e => decide (e.1 = s.nowTick + 1)).count (n, tok) +
          (s.pending.filter fun e => decide (e.1 ≠ s.nowTick + 1)).count (n, tok) =
          s.pending.count (n, tok) ∧
        (s.pending.filter fun e => decide (e.1 = s.nowTick + 1)).count (n, tok) =
          if n ≤ s.nowTick + 1 then s.pending.count (n, tok) else 0
      by_cases at_now : n = s.nowTick + 1
      · have yes : decide ((n, tok).1 = s.nowTick + 1) = true := decide_eq_true at_now
        have no : ¬(decide ((n, tok).1 ≠ s.nowTick + 1) = true) := fun h =>
          (of_decide_eq_true h) at_now
        rw [ite_eq_left yes] at woken
        rw [ite_eq_right no] at left
        rw [ite_eq_left (Nat.le_of_eq at_now)]
        exact ⟨by omega, woken⟩
      · have no : ¬(decide ((n, tok).1 = s.nowTick + 1) = true) := fun h =>
          at_now (of_decide_eq_true h)
        have yes : decide ((n, tok).1 ≠ s.nowTick + 1) = true := decide_eq_true at_now
        rw [ite_eq_right no] at woken
        rw [ite_eq_left yes] at left
        refine ⟨by omega, ?_⟩
        by_cases past : n ≤ s.nowTick + 1
        · have zero := fresh_count_zero fresh n tok (by omega)
          rw [ite_eq_left past]
          omega
        · rw [ite_eq_right past]
          exact woken

/-- A run that never mentions a token wakes each of its pending pairs once
when the clock reaches the deadline, and leaves the rest pending. -/
theorem TimerSet.run_quiet (tok : Token) (ops : List (TimerOp Token)) :
    ∀ (s : TimerSet Token), s.Fresh → (∀ op ∈ ops, ¬op.mentions tok) →
    (s.run ops).1.Fresh ∧ s.nowTick ≤ (s.run ops).1.nowTick ∧
    ∀ n, ((s.run ops).2.count (n, tok) =
        if n ≤ (s.run ops).1.nowTick then s.pending.count (n, tok) else 0) ∧
      ((s.run ops).1.pending.count (n, tok) =
        if n ≤ (s.run ops).1.nowTick then 0 else s.pending.count (n, tok)) := by
  induction ops with
  | nil =>
    intro s fresh _
    refine ⟨fresh, Nat.le_refl _, fun n => ⟨silent_log fresh n tok, ?_⟩⟩
    show s.pending.count (n, tok) = if n ≤ s.nowTick then 0 else s.pending.count (n, tok)
    by_cases past : n ≤ s.nowTick
    · rw [ite_eq_left past]
      exact fresh_count_zero fresh n tok past
    · rw [ite_eq_right past]
  | cons op ops ih =>
    intro s fresh quiet
    obtain ⟨fresh₁, mono₁, one⟩ := apply_quiet s fresh tok op
      (quiet op (List.mem_cons.mpr (.inl rfl)))
    obtain ⟨fresh₂, mono₂, rest⟩ := ih (s.apply op).1 fresh₁
      (fun o ho => quiet o (List.mem_cons.mpr (.inr ho)))
    refine ⟨fresh₂, Nat.le_trans mono₁ mono₂, fun n => ?_⟩
    obtain ⟨conserve, woke⟩ := one n
    obtain ⟨later, left⟩ := rest n
    show ((s.apply op).2 ++ ((s.apply op).1.run ops).2).count (n, tok) =
        (if n ≤ ((s.apply op).1.run ops).1.nowTick then s.pending.count (n, tok) else 0) ∧
      ((s.apply op).1.run ops).1.pending.count (n, tok) =
        if n ≤ ((s.apply op).1.run ops).1.nowTick then 0 else s.pending.count (n, tok)
    rw [List.count_append]
    by_cases reached : n ≤ ((s.apply op).1.run ops).1.nowTick
    · rw [ite_eq_left reached] at later left
      rw [ite_eq_left reached, ite_eq_left reached]
      exact ⟨by omega, left⟩
    · have early : ¬n ≤ (s.apply op).1.nowTick := fun h => reached (Nat.le_trans h mono₂)
      rw [ite_eq_right early] at woke
      rw [ite_eq_right reached] at later left
      rw [ite_eq_right reached, ite_eq_right reached]
      exact ⟨by omega, by omega⟩

theorem TimerSet.run_append (s : TimerSet Token) (a b : List (TimerOp Token)) :
    (s.run (a ++ b)).1 = ((s.run a).1.run b).1 ∧
    (s.run (a ++ b)).2 = (s.run a).2 ++ ((s.run a).1.run b).2 := by
  induction a generalizing s with
  | nil => exact ⟨rfl, rfl⟩
  | cons op ops ih =>
    obtain ⟨st, lg⟩ := ih (s.apply op).1
    refine ⟨st, ?_⟩
    show (s.apply op).2 ++ ((s.apply op).1.run (ops ++ b)).2 =
      ((s.apply op).2 ++ ((s.apply op).1.run ops).2) ++ (((s.apply op).1.run ops).1.run b).2
    rw [lg, List.append_assoc]

/-- Scheduling a token into a set that holds none of its pairs. -/
private theorem schedule_new_token (s : TimerSet Token) (fresh : s.Fresh) (d : Nat) (tok : Token)
    (none : ∀ m, s.pending.count (m, tok) = 0)
    (ok : s.nowTick < d ∧ d - s.nowTick < wheelMaxTicks) :
    (s.apply (.schedule d tok)).1.Fresh ∧ (s.apply (.schedule d tok)).2 = [] ∧
    ∀ m, (s.apply (.schedule d tok)).1.pending.count (m, tok) = if m = d then 1 else 0 := by
  have shape : s.apply (.schedule d tok) = ({ s with pending := (d, tok) :: s.pending }, []) := by
    rw [TimerSet.apply_schedule, ite_eq_left ok]
  rw [shape]
  refine ⟨fun e he => ?_, rfl, fun m => ?_⟩
  · rcases List.mem_cons.mp he with same | old
    · rw [same]; exact ok.1
    · exact fresh e old
  · have cons := count_cons_ite (d, tok) (m, tok) s.pending
    have zero := none m
    show ((d, tok) :: s.pending).count (m, tok) = if m = d then 1 else 0
    by_cases hm : m = d
    · have same : (d, tok) = (m, tok) := by rw [hm]
      rw [ite_eq_left same] at cons
      rw [ite_eq_left hm]
      omega
    · have ne : (d, tok) ≠ (m, tok) := fun same => hm (congrArg Prod.fst same).symm
      rw [ite_eq_right ne] at cons
      rw [ite_eq_right hm]
      omega

/-- In the specification: a token scheduled once and otherwise unmentioned is
woken once, at its deadline. -/
theorem TimerSet.wakes_exactly_once (s₀ : TimerSet Token) (fresh₀ : s₀.Fresh) (d : Nat)
    (tok : Token) (none₀ : ∀ m, s₀.pending.count (m, tok) = 0) (pre post : List (TimerOp Token))
    (preQuiet : ∀ op ∈ pre, ¬op.mentions tok) (postQuiet : ∀ op ∈ post, ¬op.mentions tok)
    (ok : (s₀.run pre).1.nowTick < d ∧ d - (s₀.run pre).1.nowTick < wheelMaxTicks) :
    ∀ n, (s₀.run (pre ++ .schedule d tok :: post)).2.count (n, tok) =
      if n = d ∧ d ≤ (s₀.run (pre ++ .schedule d tok :: post)).1.nowTick then 1 else 0 := by
  intro n
  obtain ⟨st, lg⟩ := TimerSet.run_append s₀ pre (.schedule d tok :: post)
  obtain ⟨fresh₁, _, before⟩ := TimerSet.run_quiet tok pre s₀ fresh₀ preQuiet
  have none₁ : ∀ m, (s₀.run pre).1.pending.count (m, tok) = 0 := by
    intro m
    have := (before m).2
    rw [none₀ m] at this
    by_cases past : m ≤ (s₀.run pre).1.nowTick
    · rw [ite_eq_left past] at this; exact this
    · rw [ite_eq_right past] at this; exact this
  have log₁ : (s₀.run pre).2.count (n, tok) = 0 := by
    have := (before n).1
    rw [none₀ n] at this
    by_cases past : n ≤ (s₀.run pre).1.nowTick
    · rw [ite_eq_left past] at this; exact this
    · rw [ite_eq_right past] at this; exact this
  obtain ⟨fresh₂, log₂, pend₂⟩ := schedule_new_token (s₀.run pre).1 fresh₁ d tok none₁ ok
  obtain ⟨_, _, after⟩ := TimerSet.run_quiet tok post _ fresh₂ postQuiet
  have log₃ := (after n).1
  rw [pend₂ n] at log₃
  rw [st, lg, List.count_append]
  show (s₀.run pre).2.count (n, tok) +
      (((s₀.run pre).1.apply (.schedule d tok)).2 ++
        (((s₀.run pre).1.apply (.schedule d tok)).1.run post).2).count (n, tok) =
    if n = d ∧ d ≤ (((s₀.run pre).1.apply (.schedule d tok)).1.run post).1.nowTick then 1 else 0
  rw [log₂, List.nil_append]
  generalize (((s₀.run pre).1.apply (.schedule d tok)).1.run post).1.nowTick = N at log₃ ⊢
  by_cases hn : n = d
  · by_cases reached : n ≤ N
    · rw [ite_eq_left reached, ite_eq_left hn] at log₃
      rw [ite_eq_left (show n = d ∧ d ≤ N from ⟨hn, by omega⟩)]
      omega
    · rw [ite_eq_right reached] at log₃
      rw [ite_eq_right (show ¬(n = d ∧ d ≤ N) by omega)]
      omega
  · rw [ite_eq_right (fun both => hn both.1)]
    by_cases reached : n ≤ N
    · rw [ite_eq_left reached, ite_eq_right hn] at log₃
      omega
    · rw [ite_eq_right reached] at log₃
      omega

/-- In the specification: a token cancelled before the clock reaches its
deadline is never woken. -/
theorem TimerSet.cancelled_never_wakes (s₀ : TimerSet Token) (fresh₀ : s₀.Fresh) (d : Nat)
    (tok : Token) (none₀ : ∀ m, s₀.pending.count (m, tok) = 0)
    (pre mid post : List (TimerOp Token)) (preQuiet : ∀ op ∈ pre, ¬op.mentions tok)
    (midQuiet : ∀ op ∈ mid, ¬op.mentions tok) (postQuiet : ∀ op ∈ post, ¬op.mentions tok)
    (ok : (s₀.run pre).1.nowTick < d ∧ d - (s₀.run pre).1.nowTick < wheelMaxTicks)
    (inTime : (s₀.run (pre ++ .schedule d tok :: mid)).1.nowTick < d) :
    ∀ n, (s₀.run (pre ++ .schedule d tok :: (mid ++ .cancel tok :: post))).2.count (n, tok) = 0 := by
  intro n
  obtain ⟨_, lg⟩ := TimerSet.run_append s₀ pre (.schedule d tok :: (mid ++ .cancel tok :: post))
  obtain ⟨stM, _⟩ := TimerSet.run_append s₀ pre (.schedule d tok :: mid)
  obtain ⟨fresh₁, _, before⟩ := TimerSet.run_quiet tok pre s₀ fresh₀ preQuiet
  have none₁ : ∀ m, (s₀.run pre).1.pending.count (m, tok) = 0 := by
    intro m
    have := (before m).2
    rw [none₀ m] at this
    by_cases past : m ≤ (s₀.run pre).1.nowTick
    · rw [ite_eq_left past] at this; exact this
    · rw [ite_eq_right past] at this; exact this
  have log₁ : (s₀.run pre).2.count (n, tok) = 0 := by
    have := (before n).1
    rw [none₀ n] at this
    by_cases past : n ≤ (s₀.run pre).1.nowTick
    · rw [ite_eq_left past] at this; exact this
    · rw [ite_eq_right past] at this; exact this
  obtain ⟨fresh₂, log₂, pend₂⟩ := schedule_new_token (s₀.run pre).1 fresh₁ d tok none₁ ok
  obtain ⟨_, lgA⟩ := TimerSet.run_append ((s₀.run pre).1.apply (.schedule d tok)).1 mid
    (.cancel tok :: post)
  obtain ⟨fresh₃, _, during⟩ := TimerSet.run_quiet tok mid _ fresh₂ midQuiet
  have midClock : (((s₀.run pre).1.apply (.schedule d tok)).1.run mid).1.nowTick < d := by
    rw [stM] at inTime
    exact inTime
  have midLog : (((s₀.run pre).1.apply (.schedule d tok)).1.run mid).2.count (n, tok) = 0 := by
    have := (during n).1
    rw [pend₂ n] at this
    by_cases reached : n ≤ (((s₀.run pre).1.apply (.schedule d tok)).1.run mid).1.nowTick
    · have hn : ¬n = d := by omega
      rw [ite_eq_left reached, ite_eq_right hn] at this
      exact this
    · rw [ite_eq_right reached] at this
      exact this
  have cancelled : ∀ m, ((((s₀.run pre).1.apply (.schedule d tok)).1.run mid).1.apply
      (.cancel tok)).1.pending.count (m, tok) = 0 := by
    intro m
    have filtered := count_filter_ite (fun e : Nat × Token => decide (e.2 ≠ tok))
      (((s₀.run pre).1.apply (.schedule d tok)).1.run mid).1.pending (m, tok)
    have no : ¬(decide ((m, tok).2 ≠ tok) = true) := fun h => (of_decide_eq_true h) rfl
    rw [ite_eq_right no] at filtered
    exact filtered
  have fresh₄ : ((((s₀.run pre).1.apply (.schedule d tok)).1.run mid).1.apply
      (.cancel tok)).1.Fresh := fun e he => fresh₃ e (List.mem_filter.mp he).1
  obtain ⟨_, _, after⟩ := TimerSet.run_quiet tok post _ fresh₄ postQuiet
  have postLog : (((((s₀.run pre).1.apply (.schedule d tok)).1.run mid).1.apply
      (.cancel tok)).1.run post).2.count (n, tok) = 0 := by
    have := (after n).1
    rw [cancelled n] at this
    by_cases reached : n ≤ (((((s₀.run pre).1.apply (.schedule d tok)).1.run mid).1.apply
        (.cancel tok)).1.run post).1.nowTick
    · rw [ite_eq_left reached] at this; exact this
    · rw [ite_eq_right reached] at this; exact this
  rw [lg, List.count_append]
  show (s₀.run pre).2.count (n, tok) +
      (((s₀.run pre).1.apply (.schedule d tok)).2 ++
        (((s₀.run pre).1.apply (.schedule d tok)).1.run (mid ++ .cancel tok :: post)).2).count
        (n, tok) = 0
  rw [log₂, List.nil_append, lgA, List.count_append]
  show (s₀.run pre).2.count (n, tok) +
      ((((s₀.run pre).1.apply (.schedule d tok)).1.run mid).2.count (n, tok) +
        (([] : List (Nat × Token)) ++
          (((((s₀.run pre).1.apply (.schedule d tok)).1.run mid).1.apply
            (.cancel tok)).1.run post).2).count (n, tok)) = 0
  rw [List.nil_append]
  omega

private theorem empty_fresh (start : Nat) : TimerSet.Fresh (Token := Token) ⟨start, []⟩ :=
  fun _ he => by simp at he

private theorem empty_none (start : Nat) (tok : Token) :
    ∀ m, (TimerSet.pending (Token := Token) ⟨start, []⟩).count (m, tok) = 0 :=
  fun _ => by simp

/-- **Exactly once, at the deadline.** Take any trace from an empty wheel in
which a token is scheduled once, with an accepted deadline `d`, and is never
cancelled or rescheduled. In the wake log of the whole trace the token occurs
once, tagged with tick `d`, if the clock has reached `d`. It does not occur
before that, and it never occurs under another tick. -/
theorem clockWheel_wakes_exactly_once (start d : Nat) (tok : Token)
    (pre post : List (TimerOp Token))
    (preQuiet : ∀ op ∈ pre, ¬op.mentions tok) (postQuiet : ∀ op ∈ post, ¬op.mentions tok)
    (ahead : ((ClockWheel.empty (Token := Token) start).run pre).1.nowTick < d)
    (near : d - ((ClockWheel.empty (Token := Token) start).run pre).1.nowTick < wheelMaxTicks) :
    ∀ n, ((ClockWheel.empty (Token := Token) start).run
        (pre ++ .schedule d tok :: post)).2.count (n, tok) =
      if n = d ∧ d ≤ ((ClockWheel.empty (Token := Token) start).run
        (pre ++ .schedule d tok :: post)).1.nowTick then 1 else 0 := by
  intro n
  obtain ⟨simPre, _⟩ := (wheelSim_empty (Token := Token) start).run pre
  obtain ⟨simAll, logs⟩ := (wheelSim_empty (Token := Token) start).run
    (pre ++ .schedule d tok :: post)
  rw [logs (n, tok), simAll.clock]
  refine TimerSet.wakes_exactly_once ⟨start, []⟩ (empty_fresh start) d tok (empty_none start tok)
    pre post preQuiet postQuiet ?_ n
  rw [← simPre.clock]
  exact ⟨ahead, near⟩

/-- **A token that is never scheduled is never woken.** -/
theorem clockWheel_unscheduled_never_wakes (start : Nat) (tok : Token)
    (ops : List (TimerOp Token)) (quiet : ∀ op ∈ ops, ¬op.mentions tok) :
    ∀ n, ((ClockWheel.empty (Token := Token) start).run ops).2.count (n, tok) = 0 := by
  intro n
  obtain ⟨_, logs⟩ := (wheelSim_empty (Token := Token) start).run ops
  obtain ⟨_, _, counts⟩ := TimerSet.run_quiet tok ops ⟨start, []⟩ (empty_fresh start) quiet
  have log := (counts n).1
  rw [empty_none start tok n] at log
  rw [logs (n, tok)]
  by_cases reached : n ≤ (TimerSet.run (Token := Token) ⟨start, []⟩ ops).1.nowTick
  · rw [ite_eq_left reached] at log; exact log
  · rw [ite_eq_right reached] at log; exact log

/-- **A token cancelled before its deadline is never woken.** The token is
scheduled once with an accepted deadline, the clock has not reached `d` when
it is cancelled, and it is not mentioned otherwise. -/
theorem clockWheel_cancelled_never_wakes (start d : Nat) (tok : Token)
    (pre mid post : List (TimerOp Token))
    (preQuiet : ∀ op ∈ pre, ¬op.mentions tok) (midQuiet : ∀ op ∈ mid, ¬op.mentions tok)
    (postQuiet : ∀ op ∈ post, ¬op.mentions tok)
    (ahead : ((ClockWheel.empty (Token := Token) start).run pre).1.nowTick < d)
    (near : d - ((ClockWheel.empty (Token := Token) start).run pre).1.nowTick < wheelMaxTicks)
    (inTime : ((ClockWheel.empty (Token := Token) start).run
      (pre ++ .schedule d tok :: mid)).1.nowTick < d) :
    ∀ n, ((ClockWheel.empty (Token := Token) start).run
      (pre ++ .schedule d tok :: (mid ++ .cancel tok :: post))).2.count (n, tok) = 0 := by
  intro n
  obtain ⟨simPre, _⟩ := (wheelSim_empty (Token := Token) start).run pre
  obtain ⟨simMid, _⟩ := (wheelSim_empty (Token := Token) start).run (pre ++ .schedule d tok :: mid)
  obtain ⟨_, logs⟩ := (wheelSim_empty (Token := Token) start).run
    (pre ++ .schedule d tok :: (mid ++ .cancel tok :: post))
  rw [logs (n, tok)]
  refine TimerSet.cancelled_never_wakes ⟨start, []⟩ (empty_fresh start) d tok
    (empty_none start tok) pre mid post preQuiet midQuiet postQuiet ?_ ?_ n
  · rw [← simPre.clock]
    exact ⟨ahead, near⟩
  · rw [← simMid.clock]
    exact inTime

end Spec

/-- The wheel is hierarchical: a deadline 70 ticks ahead is filed at level 1,
moves to level 0 when the clock crosses its slot boundary at 128, and wakes at
130 and at no other tick. -/
theorem clockWheel_cascade_regression :
    ((ClockWheel.empty (Token := Nat) 60).run [.schedule 130 7]).1.buckets ⟨1, 2⟩ = [(130, 7)] ∧
    ((ClockWheel.empty (Token := Nat) 60).run
      (.schedule 130 7 :: List.replicate 68 .tick)).1.buckets ⟨0, 2⟩ = [(130, 7)] ∧
    ((ClockWheel.empty (Token := Nat) 60).run
      (.schedule 130 7 :: List.replicate 69 .tick)).2 = [] ∧
    ((ClockWheel.empty (Token := Nat) 60).run
      (.schedule 130 7 :: List.replicate 70 .tick)).2 = [(130, 7)] ∧
    ((ClockWheel.empty (Token := Nat) 60).run
      (.schedule 130 7 :: List.replicate 80 .tick)).2 = [(130, 7)] := by
  decide +kernel

/-- A busy trace starting at tick 60. Timer 7 is due at 130, one level up.
Around it, timer 1 fires at 65, timer 2 is cancelled, timer 3 is moved, a
schedule in the past is refused, and 80 ticks pass. -/
@[expose] def busyBefore : List (TimerOp Nat) :=
  [.schedule 65 1, .schedule 5000 2, .tick, .tick, .schedule 20 4]

@[expose] def busyAfter : List (TimerOp Nat) :=
  [.tick, .cancel 2, .schedule 131 3, .tick, .cancel 3, .schedule 300 3] ++
    List.replicate 76 .tick

/-- In that trace timer 7 wakes at tick 130, at no other tick, and once. -/
theorem clockWheel_busy_trace (n : Nat) :
    ((ClockWheel.empty 60).run (busyBefore ++ .schedule 130 7 :: busyAfter)).2.count (n, 7) =
      if n = 130 then 1 else 0 := by
  have quietBefore : ∀ op ∈ busyBefore, ¬op.mentions 7 := by
    simp [busyBefore, TimerOp.mentions]
  have quietAfter : ∀ op ∈ busyAfter, ¬op.mentions 7 := by
    simp [busyAfter, TimerOp.mentions]
  have clock : ((ClockWheel.empty (Token := Nat) 60).run
      (busyBefore ++ .schedule 130 7 :: busyAfter)).1.nowTick = 140 := by decide +kernel
  have once := clockWheel_wakes_exactly_once 60 130 7 busyBefore busyAfter quietBefore quietAfter
    (by decide +kernel) (by decide +kernel) n
  rw [clock] at once
  simpa using once

end Aurora.OS.Soonvar
end
