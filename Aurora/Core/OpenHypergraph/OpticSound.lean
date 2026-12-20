module
public import Aurora.Core.OpenHypergraph.Init

/-! # Correctness of the emitted cotangent program -/
public section
namespace Aurora.Core.OpenHypergraph
open Aurora.Prelude Aurora.Core.Syntax OSt

variable {Sig : AlgSig} {r : Sig.Regime}

private theorem below {i : Nat} {l : List Nat} (h : i ∈ l) : i < bound l := by
  induction l with
  | nil => contradiction
  | cons j l ih =>
    change i < max (j+1) (bound l)
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_left ..)
    · exact Nat.lt_of_lt_of_le (ih h) (Nat.le_max_right ..)

private structure Layout (n : Nat) (ws : List Nat) (p : Plan Sig) : Prop where
  size : p.addr.size = n
  room : n+ws.length ≤ p.next
  lt : ∀ i, i < n → p.get i < p.next
  inj : ∀ i, i < n → ∀ j, j < n → p.get i = p.get j → i = j
  apart : ∀ i, i < n → ∀ w ∈ ws, p.get i ≠ slot n ws w

private theorem start_get (n i : Nat) (ws : List Nat) (h : i < n) : (start (Sig := Sig) n ws.length).get i = i := by
  simp [start, Plan.get, Array.getD_eq_getD_getElem?, h]

private theorem start_ok (n : Nat) (ws : List Nat) : Layout n ws (start (Sig := Sig) n ws.length) := by
  refine ⟨by simp [start], Nat.le_refl _, ?_, ?_, ?_⟩
  · intro i hi
    rw [start_get n i ws hi]
    change i < n+ws.length
    omega
  · intro i hi j hj
    rw [start_get n i ws hi, start_get n j ws hj]
    exact id
  · intro i hi w hw
    rw [start_get n i ws hi]
    exact Nat.ne_of_lt (Nat.lt_of_lt_of_le hi (slot_bound hw n).1)

private theorem extend_get {n : Nat} {ws : List Nat} {p : Plan Sig} (ok : Layout n ws p)
    (s : Slope Sig) (hs : s.src < n) (i : Nat) :
    (extend (slot n ws) p s).get i = if i = s.src then p.next else p.get i := by
  simp only [Plan.get, extend, Array.getD_eq_getD_getElem?]
  by_cases eq : i = s.src
  · subst i
    rw [Array.getElem?_setIfInBounds_self_of_lt (by rw [ok.size]; exact hs)]
    simp
  · simp [Array.getElem?_setIfInBounds_ne (Ne.symm eq), eq]

private theorem extend_ok {n : Nat} {ws : List Nat} {p : Plan Sig} (ok : Layout n ws p)
    (s : Slope Sig) (hs : s.src < n) : Layout n ws (extend (slot n ws) p s) := by
  have room := ok.room
  refine ⟨by simp [extend, ok.size], Nat.le_trans room (Nat.le_add_right ..), ?_, ?_, ?_⟩
  · intro i hi
    rw [extend_get ok s hs]
    have := ok.lt i hi
    change _ < p.next+2
    split <;> omega
  · intro i hi j hj
    rw [extend_get ok s hs, extend_get ok s hs]
    have := ok.lt i hi
    have := ok.lt j hj
    split <;> split
    · omega
    · omega
    · omega
    · exact ok.inj _ hi _ hj
  · intro i hi w hw
    rw [extend_get ok s hs]
    split
    · exact Nat.ne_of_gt (Nat.lt_of_lt_of_le (slot_bound hw n).2 room)
    · exact ok.apart i hi w hw

private def Tracks (n : Nat) (ws : List Nat) (p : Plan Sig) (v u z : RegimeAssign Sig r) : Prop :=
  (∀ i, i < n → u (p.get i) = z i) ∧ (∀ w ∈ ws, u (slot n ws w) = v w)

/-- Three live wires and one tape entry, as for a shared square. -/
private theorem initial_layout :
    Layout 3 [0] (start (Sig := stdAlgSig) 3 1) ∧
    Tracks (Sig := stdAlgSig) (r := .intRing) 3 [0] (start 3 1)
      (fun _ => (3 : Int)) (fun i => if i = 3 then (3 : Int) else (0 : Int)) (fun _ => (0 : Int)) := by
  refine ⟨start_ok 3 [0], ?_, ?_⟩
  · intro i hi
    change (if (start (Sig := stdAlgSig) 3 [0].length).get i = 3 then (3 : Int) else 0) = 0
    rw [start_get 3 i [0] hi, ite_eq_right (Nat.ne_of_lt hi)]
  · intro w hw
    obtain rfl := List.mem_singleton.mp hw
    rfl

private theorem emit_one (n : Nat) (ws : List Nat) (p : Plan Sig) (s : Slope Sig) (u : RegimeAssign Sig r) :
    ∃ u', (sumW (slot n ws) p s).foldlM (step r) u = some u' ∧
      ∀ i, i ≠ p.next+1 → u' i =
        if i = p.get s.src then (Sig.ring r).add (u p.next)
          ((Sig.ring r).mul (s.atPoint r (fun w => u (slot n ws w))).2.2
            (u (if s.dst = s.src then p.next else p.get s.dst)))
        else u i := by
  rcases s with ⟨t,a,b,c⟩
  rcases c with (_ | c) | w <;>
    simp [sumW, List.foldlM_cons, step, Monomial.value,
      (Sig.ring r).one_mul, (Sig.ring r).add_zero, Slope.atPoint] <;>
    intro i hi <;> by_cases eq : i = p.get a <;>
    by_cases ht : t = r <;> simp [eq,hi,ht,(Sig.ring r).zero_mul]
private theorem run_reverse (n : Nat) (ws : List Nat) (v : RegimeAssign Sig r)
    (ss : List (Slope Sig))
    (hs : ∀ s ∈ ss, s.src < n ∧ s.dst < n ∧ ∀ w, resW s = some w → w ∈ ws)
    (p : Plan Sig) (ok : Layout n ws p) :
    let b := ss.foldl (extend (slot n ws)) p
    Layout n ws b ∧ ∀ u z, Tracks n ws b v u z →
      ∃ y, b.code.foldlM (step r) u = p.code.foldlM (step r) y ∧
        Tracks n ws p v y
          ((((ss.map (Slope.atPoint r v)).reverse).map transposeShear).foldl (shear (Sig.ring r)) z) := by
  induction ss generalizing p with
  | nil => exact ⟨ok, fun u _ h => ⟨u, rfl, h⟩⟩
  | cons s ss ih =>
    obtain ⟨ha,hb,hr⟩ := hs s List.mem_cons_self
    obtain ⟨valid, run⟩ := ih (fun e he => hs e (List.mem_cons_of_mem _ he))
      (extend (slot n ws) p s) (extend_ok ok s ha)
    refine ⟨valid, ?_⟩
    intro u z h
    obtain ⟨x, hx, ht⟩ := run u z h
    obtain ⟨y, hy, update⟩ := emit_one n ws p s x
    let d := (((ss.map (Slope.atPoint r v)).reverse).map transposeShear).foldl (shear (Sig.ring r)) z
    have hc : (s.atPoint r (fun w => x (slot n ws w))).2.2 = (s.atPoint r v).2.2 := by
      rcases s with ⟨t,a,b,c⟩
      cases c with
      | inl c => cases c <;> rfl
      | inr w => simp only [Slope.atPoint, ht.2 w (hr w rfl)]
    have src : x p.next = d s.src := by
      have := ht.1 _ ha
      rwa [extend_get ok s ha, ite_eq_left rfl] at this
    have dst : x (if s.dst = s.src then p.next else p.get s.dst) = d s.dst := by
      rw [← extend_get ok s ha]
      exact ht.1 _ hb
    refine ⟨y, ?_, ?_⟩
    · rw [List.foldl_cons, hx]
      simp only [extend, List.foldlM_append, hy]
      rfl
    · simp only [List.map_cons, List.reverse_cons, List.map_append, List.map_nil,
        List.foldl_append, List.foldl_cons, List.foldl_nil]
      change Tracks n ws p v y (shear (Sig.ring r) d (transposeShear (s.atPoint r v)))
      constructor
      · intro i hi
        have lt := ok.lt i hi
        have eq : p.get i = p.get s.src ↔ i = s.src :=
          ⟨ok.inj _ hi _ ha, congrArg p.get⟩
        rw [update _ (by omega), hc, src, dst]
        simp only [eq]
        by_cases e : i = s.src
        · subst i; simp [shear, transposeShear, Slope.atPoint]
        · have old := ht.1 i hi
          rw [extend_get ok s ha, ite_eq_right e] at old
          rw [ite_eq_right e, old]
          simp only [shear, transposeShear, Slope.atPoint]
          exact (ite_eq_right e).symm
      · intro w mem
        have lt := (slot_bound mem n).2
        have room := ok.room
        rw [update _ (by omega), ite_eq_right (Ne.symm (ok.apart _ ha _ mem))]
        exact ht.2 w mem

private theorem dot_congr (r : Sig.Regime) (ws : List Nat) (f g d : RegimeAssign Sig r)
    (h : ∀ w ∈ ws, f w = g w) : dotPorts r ws f d = dotPorts r ws g d := by
  simp only [dotPorts]
  generalize (Sig.ring r).zero = z
  induction ws generalizing z with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.foldl_cons, h w List.mem_cons_self]
    exact ih (fun i hi => h i (List.mem_cons_of_mem _ hi)) _

/-- The cotangent identity requires no assumption on the values assigned to the
tape. For a primal execution these are precisely the stored activations. -/
theorem reverse_correct (r : Sig.Regime) (mask : CutMask) (net : HNet Sig)
    (v dx q : RegimeAssign Sig r) :
    ∃ revAssign,
      evalRegime r (toOptic mask net).rev
        (((toOptic mask net).residuals.map v) ++ (net.outputs.map q)) = some revAssign ∧
      dotPorts r net.outputs q (jvpRegime r net v dx) =
        dotPorts r net.inputs revAssign dx := by
  let ws := tape mask net
  let n := width net ws
  have lt : ∀ i ∈ ws ++ net.inputs ++ net.outputs ++
      (slopes net).flatMap (fun s => [s.src,s.dst]), i < n :=
    fun _ h => Nat.lt_of_lt_of_le (below h) (Nat.le_max_right ..)
  have ho : ∀ w ∈ net.outputs, w < n := fun w h => lt w (by simp [h])
  have hs : ∀ s ∈ slopes net,
      s.src < n ∧ s.dst < n ∧ ∀ w, resW s = some w → w ∈ ws := by
    intro s hm
    have ha : ∀ i ∈ [s.src,s.dst], i < n :=
      fun i hi => lt i (List.mem_append_right _ (List.mem_flatMap.mpr ⟨s,hm,hi⟩))
    refine ⟨ha _ (by simp),ha _ (by simp),?_⟩
    intro w hit
    simp only [ws, tape, mem_dedup]
    exact List.mem_append_left _ (List.mem_filterMap.mpr ⟨s,hm,hit⟩)
  let b := (slopes net).foldl (extend (slot n ws)) (start n ws.length)
  obtain ⟨ok, run⟩ := run_reverse n ws v _ hs _ (start_ok n ws)
  have nd : ws.Nodup := dedup_nd _
  obtain ⟨u, he, tr⟩ := run _ _
    (seed_tracks r n ws net.outputs b.get v q nd ho ok.inj
      ok.apart)
  refine ⟨u, ?_, ?_⟩
  · unfold evalRegime
    rw [ite_eq_left (by simp [toOptic])]
    simp only [toOptic, List.foldlM_append, zeroSeeds_run]
    exact he
  · unfold jvpRegime
    rw [shear_dual]
    apply dot_congr
    intro w mem
    have h := lt w (by simp [mem])
    have e := tr.1 w h
    rw [start_get n w ws h] at e
    exact e.symm

end Aurora.Core.OpenHypergraph
end
