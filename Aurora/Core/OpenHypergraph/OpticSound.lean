module
public import Aurora.Core.OpenHypergraph.Init
import all Aurora.Core.OpenHypergraph.Net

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

/-- Per-port inner product pairing an explicit cotangent value for each output
occurrence (permitting distinct cotangents `[q₀, q₁]` on repeated ports `[w, w]`). -/
@[expose] def dotPortValues {Sig : AlgSig} (r : Sig.Regime) (ports : List Nat)
    (qs : List (Sig.Carrier r)) (v : RegimeAssign Sig r) : Sig.Carrier r :=
  (ports.zip qs).foldl (fun acc p => (Sig.ring r).add acc ((Sig.ring r).mul p.2 (v p.1))) (Sig.ring r).zero

theorem dotPortValues_map (r : Sig.Regime) (ports : List Nat) (q v : RegimeAssign Sig r) :
    dotPortValues r ports (ports.map q) v = dotPorts r ports q v := by
  simp only [dotPortValues, dotPorts]
  generalize (Sig.ring r).zero = acc
  induction ports generalizing acc with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.map_cons, List.zip_cons_cons, List.foldl_cons]
    exact ih _

private theorem stepOutPlan_get {n : Nat} {ws : List Nat} {p : Plan Sig}
    (ok : Layout n ws p) (r₀ : Sig.Regime) (s : SecrecyLabel) {w : Nat} (hw : w < n) (i : Nat) :
    (stepOutPlan r₀ s p w).get i = if i = w then p.next + 1 else p.get i := by
  simp only [Plan.get, stepOutPlan, Array.getD_eq_getD_getElem?]
  by_cases eq : i = w
  · subst i
    rw [Array.getElem?_setIfInBounds_self_of_lt (by rw [ok.size]; exact hw)]
    simp
  · simp [Array.getElem?_setIfInBounds_ne (Ne.symm eq), eq]

private theorem stepOutPlan_ok {n : Nat} {ws : List Nat} {p : Plan Sig}
    (ok : Layout n ws p) (r₀ : Sig.Regime) (s : SecrecyLabel) {w : Nat} (hw : w < n) :
    Layout n ws (stepOutPlan r₀ s p w) := by
  have room := ok.room
  refine ⟨by simp [stepOutPlan, ok.size], Nat.le_trans room (Nat.le_add_right ..), ?_, ?_, ?_⟩
  · intro i hi
    rw [stepOutPlan_get ok r₀ s hw]
    have := ok.lt i hi
    change _ < p.next + 2
    split <;> omega
  · intro i hi j hj
    rw [stepOutPlan_get ok r₀ s hw, stepOutPlan_get ok r₀ s hw]
    have := ok.lt i hi
    have := ok.lt j hj
    split <;> split
    · omega
    · omega
    · omega
    · exact ok.inj _ hi _ hj
  · intro i hi u hu
    rw [stepOutPlan_get ok r₀ s hw]
    split
    · have hlt := (slot_bound hu n).2
      omega
    · exact ok.apart i hi u hu

private theorem allocOutputs_layout (reg : Nat → Sig.Regime) (sec : Nat → SecrecyLabel)
    {n : Nat} {ws : List Nat} (p : Plan Sig) (ok : Layout n ws p)
    (outs : List Nat) (ho : ∀ w ∈ outs, w < n) :
    let res := allocOutputs reg sec p outs
    res.1.length = outs.length ∧
    p.next ≤ res.2.2.next ∧
    Layout n ws res.2.2 ∧
    res.1.Nodup ∧
    (∀ q ∈ res.1, (∃ i ∈ outs, q = p.get i) ∨ (p.next ≤ q ∧ q < res.2.2.next)) := by
  induction outs generalizing p with
  | nil =>
    exact ⟨rfl, Nat.le_refl _, ok, List.nodup_nil, fun _ h => nomatch h⟩
  | cons w rest ih =>
    have hw : w < n := ho w List.mem_cons_self
    have hrest : ∀ i ∈ rest, i < n := fun i hi => ho i (List.mem_cons_of_mem _ hi)
    by_cases hmem : w ∈ rest
    · simp only [allocOutputs, hmem, ↓reduceIte]
      have hnext : (stepOutPlan (reg w) (sec w) p w).next = p.next + 2 := rfl
      have ok' : Layout n ws (stepOutPlan (reg w) (sec w) p w) := stepOutPlan_ok ok (reg w) (sec w) hw
      obtain ⟨hlen, hle, hokF, hnd, hrange⟩ := ih (stepOutPlan (reg w) (sec w) p w) ok' hrest
      have hle2 : p.next + 2 ≤ (allocOutputs reg sec (stepOutPlan (reg w) (sec w) p w) rest).2.2.next := hle
      refine ⟨congrArg Nat.succ hlen, by omega, hokF, ?_, ?_⟩
      · refine List.nodup_cons.mpr ⟨?_, hnd⟩
        intro hIn
        rcases hrange p.next hIn with ⟨i, hi, hEq⟩ | ⟨hge, _⟩
        · rw [stepOutPlan_get ok _ _ hw] at hEq
          by_cases hiw : i = w
          · subst hiw; simp at hEq
          · rw [ite_eq_right hiw] at hEq
            have hlt := ok.lt i (hrest i hi)
            omega
        · change p.next + 2 ≤ p.next at hge
          omega
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | hq
        · exact Or.inr ⟨Nat.le_refl _, by omega⟩
        · rcases hrange q hq with ⟨i, hi, hEq⟩ | ⟨hge, hlt⟩
          · rw [stepOutPlan_get ok _ _ hw] at hEq
            by_cases hiw : i = w
            · subst hiw
              simp only [↓reduceIte] at hEq
              subst hEq
              exact Or.inr ⟨by omega, by omega⟩
            · rw [ite_eq_right hiw] at hEq
              exact Or.inl ⟨i, List.mem_cons_of_mem _ hi, hEq⟩
          · change p.next + 2 ≤ q at hge
            exact Or.inr ⟨by omega, hlt⟩
    · simp only [allocOutputs, hmem, ↓reduceIte]
      obtain ⟨hlen, hle, hokF, hnd, hrange⟩ := ih p ok hrest
      refine ⟨congrArg Nat.succ hlen, hle, hokF, ?_, ?_⟩
      · refine List.nodup_cons.mpr ⟨?_, hnd⟩
        intro hIn
        rcases hrange (p.get w) hIn with ⟨i, hi, hEq⟩ | ⟨hge, _⟩
        · have hiw : w = i := ok.inj w hw i (hrest i hi) hEq
          exact hmem (hiw ▸ hi)
        · have hlt := ok.lt w hw
          omega
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | hq
        · exact Or.inl ⟨w, List.mem_cons_self, rfl⟩
        · rcases hrange q hq with ⟨i, hi, hEq⟩ | ⟨hge, hlt⟩
          · exact Or.inl ⟨i, List.mem_cons_of_mem _ hi, hEq⟩
          · exact Or.inr ⟨hge, hlt⟩

private theorem nodup_map_of_inj_on {α β : Type} {f : α → β} {xs : List α} (nd : xs.Nodup)
    (inj : ∀ a ∈ xs, ∀ b ∈ xs, f a = f b → a = b) : (xs.map f).Nodup := by
  refine List.Pairwise.map f (R := fun a b => f a ≠ f b) (fun _ _ p => p)
    (List.Pairwise.imp_of_mem ?_ (List.nodup_iff_pairwise_ne.mp nd))
  intro a b ha hb ne e
  exact ne (inj a ha b hb e)

private theorem slot_map_nodup (n : Nat) {ws : List Nat} (nd : ws.Nodup) :
    (ws.map (slot n ws)).Nodup := by
  refine nodup_map_of_inj_on nd ?_
  intro a ha b hb hEq
  rw [slot_spec ha, slot_spec hb] at hEq
  have hIdx : ws.idxOf a = ws.idxOf b := Nat.add_left_cancel hEq
  have hElem := congrArg (fun k => ws[k]?) hIdx
  simpa [List.getElem?_eq_getElem, List.idxOf_lt_length_of_mem ha,
    List.idxOf_lt_length_of_mem hb, List.getElem_idxOf] using hElem

private theorem foldl_extend_ok (n : Nat) (ws : List Nat) (ss : List (Slope Sig))
    (hs : ∀ s ∈ ss, s.src < n) (p : Plan Sig) (ok : Layout n ws p) :
    Layout n ws (ss.foldl (extend (slot n ws)) p) := by
  induction ss generalizing p with
  | nil => exact ok
  | cons s ss ih =>
    exact ih (fun e he => hs e (List.mem_cons_of_mem _ he)) _
      (extend_ok ok s (hs s List.mem_cons_self))

/-- Reverse input ports are duplicate-free whenever all outputs are distinct or
the net carries at least one algebraic regime (which holds for every net with
an algebraic wire or operation). -/
theorem toOptic_rev_inputs_nodup_of (mask : CutMask) (net : HNet Sig)
    (h : net.outputs.Nodup ∨ (netRegime? net).isSome = true) :
    (toOptic mask net).rev.inputs.Nodup := by
  let ws := tape mask net
  let n := width net ws
  have lt : ∀ i ∈ ws ++ net.inputs ++ net.outputs ++
      (slopes net).flatMap (fun s => [s.src, s.dst]), i < n :=
    fun _ hm => Nat.lt_of_lt_of_le (below hm) (Nat.le_max_right ..)
  have ho : ∀ w ∈ net.outputs, w < n := fun w hm => lt w (by simp [hm])
  have hsSrc : ∀ s ∈ slopes net, s.src < n :=
    fun s hm => lt s.src (List.mem_append_right _ (List.mem_flatMap.mpr ⟨s, hm, by simp⟩))
  let b := (slopes net).foldl (extend (slot n ws)) (start n ws.length)
  have ok : Layout n ws b := foldl_extend_ok n ws (slopes net) hsSrc _ (start_ok n ws)
  have hSlotNd : (ws.map (slot n ws)).Nodup := slot_map_nodup n (dedup_nd _)
  dsimp only [toOptic]
  cases hReg : netRegime? net with
  | none =>
    simp only [hReg, Option.isSome_none, Bool.false_eq_true, or_false] at h
    have hOutNd : (net.outputs.map b.get).Nodup := by
      refine nodup_map_of_inj_on h ?_
      intro x hx y hy hEq
      exact ok.inj x (ho x hx) y (ho y hy) hEq
    refine List.nodup_append.mpr ⟨hSlotNd, hOutNd, ?_⟩
    intro x hx y hy hEq
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hy
    exact ok.apart i (ho i hi) u hu hEq.symm
  | some r₀ =>
    let labels := (net.wires.map fun w => { w with grade := .omega }).toArray
    let reg := fun (w : Nat) => ((labels[w]?).bind fun (d : WireDecl Sig) => tyRegime? d.ty).getD r₀
    let sec := fun (w : Nat) => ((labels[w]?).map WireDecl.sec).getD .hid
    obtain ⟨_, _, _, hOutNd, hRange⟩ := allocOutputs_layout reg sec b ok net.outputs ho
    refine List.nodup_append.mpr ⟨hSlotNd, hOutNd, ?_⟩
    intro x hx y hy hEq
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
    rcases hRange y hy with ⟨i, hi, rfl⟩ | ⟨hge, _⟩
    · exact ok.apart i (ho i hi) u hu hEq.symm
    · have hsb : slot n ws u < n + ws.length := (slot_bound hu n).2
      have hrm : n + ws.length ≤ b.next := ok.room
      have hEq' : slot n ws u = y := hEq
      omega

/-- A net whose output wires carry algebraic declarations gets duplicate-free reverse
input ports under `toOptic`, whether or not its outputs repeat. -/
theorem toOptic_rev_inputs_nodup (mask : CutMask) (net : HNet Sig)
    (hAlg : ∀ w ∈ net.outputs, ∃ r, (net.wires[w]?).map WireDecl.ty = some (.alg r)) :
    (toOptic mask net).rev.inputs.Nodup := by
  apply toOptic_rev_inputs_nodup_of
  cases hOut : net.outputs with
  | nil => exact Or.inl List.nodup_nil
  | cons w _ =>
    right
    obtain ⟨r₀, hw⟩ := hAlg w (hOut ▸ List.mem_cons_self)
    obtain ⟨decl, hElem, hTy⟩ := Option.map_eq_some_iff.mp hw
    have hMem : decl ∈ net.wires := List.mem_of_getElem? hElem
    have hFind : (net.wires.findSome? fun d => tyRegime? d.ty).isSome = true := by
      rw [Option.isSome_iff_exists]
      cases hFS : net.wires.findSome? (fun d => tyRegime? d.ty) with
      | some s => exact ⟨s, rfl⟩
      | none =>
        have hAll := List.findSome?_eq_none_iff.mp hFS decl hMem
        rw [hTy] at hAll
        cases hAll
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hFind
    simp [netRegime?, hs]

private theorem zipIdx_snd_lt {α : Type} :
    ∀ (xs : List α) (k : Nat) {p : α × Nat}, p ∈ xs.zipIdx k → p.2 < k + xs.length
  | [], _, _, h => nomatch h
  | _ :: xs, k, p, h => by
    rcases List.mem_cons.mp h with rfl | h
    · show k < k + (xs.length + 1)
      omega
    · have lt := zipIdx_snd_lt xs (k + 1) h
      dsimp only [List.length_cons]
      omega

private theorem step_zero_const (r s : Sig.Regime) (u : RegimeAssign Sig r) (j : Nat)
    (hz : u j = (Sig.ring r).zero) :
    step r u ⟨.const s (Sig.ring s).zero, [], [j]⟩ = some u := by
  have row : rows (Sig := Sig) ⟨.const s (Sig.ring s).zero, [], [j]⟩ =
      some [(j, [.lit s (Sig.ring s).zero])] := rfl
  have val : Monomial.value r u (.lit s (Sig.ring s).zero) = (Sig.ring r).zero := by
    change (if h : s = r then h ▸ (Sig.ring s).zero else (Sig.ring r).zero) = _
    split
    · subst s; rfl
    · rfl
  simp only [step, row]
  apply congrArg some
  funext i
  by_cases eq : i = j <;> simp [eq, hz, val, (Sig.ring r).add_zero]

private theorem zeroSeeds_run_on (r : Sig.Regime) (wires : List (WireDecl Sig))
    (seeded : List Nat) (ren : Nat → Nat) (u : RegimeAssign Sig r)
    (hz : ∀ j, j < wires.length → ren j ∉ seeded → u (ren j) = (Sig.ring r).zero) :
    (zeroSeeds wires seeded ren).foldlM (step r) u = some u := by
  have stable : ∀ e ∈ zeroSeeds wires seeded ren, step r u e = some u := by
    intro e he
    obtain ⟨p, hp, s, _, fresh, rfl⟩ := (mem_zeroSeeds wires seeded ren e).mp he
    have hlt : p.2 < wires.length := by
      have h0 := zipIdx_snd_lt wires 0 hp
      omega
    exact step_zero_const r s u (ren p.2) (hz p.2 hlt fresh)
  generalize zeroSeeds wires seeded ren = es at stable ⊢
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [List.foldlM_cons, stable e List.mem_cons_self]
    exact ih (fun f hf => stable f (List.mem_cons_of_mem e hf))

private theorem scatter_relabel_list {R : Type} (C : CommRingModel R)
    (ps : List Nat) (qs : List R) (hlen : qs.length = ps.length)
    (f : Nat → Nat) (i : Nat) (faithful : ∀ j ∈ ps, f i = f j → i = j) :
    scatter C (ps.map f) qs (f i) = scatter C ps qs i := by
  induction ps generalizing qs with
  | nil =>
    cases qs with
    | nil => rfl
    | cons _ _ => cases hlen
  | cons j ps ih =>
    cases qs with
    | nil => cases hlen
    | cons q qs =>
      have eq : f i = f j ↔ i = j := ⟨faithful j List.mem_cons_self, congrArg f⟩
      have tail := ih qs (Nat.succ.inj hlen) (fun k hk => faithful k (List.mem_cons_of_mem _ hk))
      simp only [List.map_cons, scatter, eq, tail]

private theorem allocOutputs_run (r : Sig.Regime)
    (reg : Nat → Sig.Regime) (sec : Nat → SecrecyLabel)
    {n : Nat} {ws : List Nat} (p : Plan Sig) (ok : Layout n ws p)
    (outs : List Nat) (ho : ∀ w ∈ outs, w < n)
    (qs : List (Sig.Carrier r)) (hlen : qs.length = outs.length)
    (u : RegimeAssign Sig r)
    (hu : ∀ k, (k ∈ outs.map p.get ∨ (p.next ≤ k ∧ k < (allocOutputs reg sec p outs).2.2.next)) →
      u k = scatter (Sig.ring r) (allocOutputs reg sec p outs).1 qs k) :
    ∃ u', (allocOutputs reg sec p outs).2.1.foldlM (step r) u = some u' ∧
      (∀ k, ¬(k ∈ outs.map p.get ∨ (p.next ≤ k ∧ k < (allocOutputs reg sec p outs).2.2.next)) →
        u' k = u k) ∧
      (∀ i ∈ outs, u' (p.get i) = scatter (Sig.ring r) outs qs i) := by
  induction outs generalizing p qs u with
  | nil =>
    cases qs with
    | nil => exact ⟨u, rfl, fun _ _ => rfl, fun _ h => nomatch h⟩
    | cons _ _ => cases hlen
  | cons w rest ih =>
    cases qs with
    | nil => cases hlen
    | cons q₀ qRest =>
      have hlen' : qRest.length = rest.length := Nat.succ.inj hlen
      have hw : w < n := ho w List.mem_cons_self
      have hrest : ∀ i ∈ rest, i < n := fun i hi => ho i (List.mem_cons_of_mem _ hi)
      have hLayoutFull := allocOutputs_layout reg sec p ok (w :: rest) ho
      by_cases hmem : w ∈ rest
      · have hnext : (stepOutPlan (reg w) (sec w) p w).next = p.next + 2 := rfl
        have ok' : Layout n ws (stepOutPlan (reg w) (sec w) p w) := stepOutPlan_ok ok (reg w) (sec w) hw
        obtain ⟨_, hle', _, _, _⟩ := allocOutputs_layout reg sec (stepOutPlan (reg w) (sec w) p w) ok' rest hrest
        have hle2 : p.next + 2 ≤ (allocOutputs reg sec (stepOutPlan (reg w) (sec w) p w) rest).2.2.next := hle'
        have hNdCons : (p.next :: (allocOutputs reg sec (stepOutPlan (reg w) (sec w) p w) rest).1).Nodup := by
          simpa only [allocOutputs, hmem, ↓reduceIte] using hLayoutFull.2.2.2.1
        have hNotInPorts : p.next ∉ (allocOutputs reg sec (stepOutPlan (reg w) (sec w) p w) rest).1 :=
          (List.nodup_cons.mp hNdCons).1
        have hSub : ∀ k,
            (k ∈ rest.map (stepOutPlan (reg w) (sec w) p w).get ∨ ((stepOutPlan (reg w) (sec w) p w).next ≤ k ∧ k < (allocOutputs reg sec (stepOutPlan (reg w) (sec w) p w) rest).2.2.next)) →
            (k ∈ (w :: rest).map p.get ∨ (p.next ≤ k ∧ k < (allocOutputs reg sec (stepOutPlan (reg w) (sec w) p w) rest).2.2.next)) ∧
              k ≠ p.next := by
          intro k hk
          rcases hk with hk | ⟨hge, hlt⟩
          · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hk
            rw [stepOutPlan_get ok _ _ hw]
            by_cases hiw : i = w
            · subst hiw
              simp only [↓reduceIte]
              exact ⟨Or.inr ⟨by omega, by omega⟩, by omega⟩
            · rw [ite_eq_right hiw]
              have hlt := ok.lt i (hrest i hi)
              exact ⟨Or.inl (List.mem_map_of_mem (List.mem_cons_of_mem _ hi)), by omega⟩
          · change p.next + 2 ≤ k at hge
            exact ⟨Or.inr ⟨by omega, hlt⟩, by omega⟩
        have hu' : ∀ k,
            (k ∈ rest.map (stepOutPlan (reg w) (sec w) p w).get ∨ ((stepOutPlan (reg w) (sec w) p w).next ≤ k ∧ k < (allocOutputs reg sec (stepOutPlan (reg w) (sec w) p w) rest).2.2.next)) →
            u k = scatter (Sig.ring r) (allocOutputs reg sec (stepOutPlan (reg w) (sec w) p w) rest).1 qRest k := by
          intro k hk
          obtain ⟨hOuter, hNe⟩ := hSub k hk
          have h0 := hu k (by simpa only [allocOutputs, hmem, ↓reduceIte] using hOuter)
          simpa only [allocOutputs, hmem, ↓reduceIte, scatter, hNe, ↓reduceIte] using h0
        obtain ⟨u₁, hRun1, hKeep1, hVal1⟩ := ih (stepOutPlan (reg w) (sec w) p w) ok' hrest qRest hlen' u hu'
        have hNextVal : u₁ p.next = q₀ := by
          have hNotSub : ¬(p.next ∈ rest.map (stepOutPlan (reg w) (sec w) p w).get ∨
              ((stepOutPlan (reg w) (sec w) p w).next ≤ p.next ∧ p.next < (allocOutputs reg sec (stepOutPlan (reg w) (sec w) p w) rest).2.2.next)) :=
            fun hk => (hSub p.next hk).2 rfl
          rw [hKeep1 p.next hNotSub]
          have hInOuter : p.next ∈ (w :: rest).map p.get ∨
              (p.next ≤ p.next ∧ p.next < (allocOutputs reg sec p (w :: rest)).2.2.next) := by
            right
            simp only [allocOutputs, hmem, ↓reduceIte]
            exact ⟨Nat.le_refl _, by omega⟩
          rw [hu p.next hInOuter]
          simp only [allocOutputs, hmem, ↓reduceIte, scatter, ↓reduceIte,
            scatter_outside (Sig.ring r) _ _ _ hNotInPorts, (Sig.ring r).zero_add]
        have hRestVal : u₁ (p.next + 1) = scatter (Sig.ring r) rest qRest w := by
          have hv := hVal1 w hmem
          rwa [stepOutPlan_get ok _ _ hw, ite_eq_left rfl] at hv
        let u₂ : RegimeAssign Sig r := fun j =>
          if j = p.get w then (Sig.ring r).add (u₁ p.next) ((Sig.ring r).add (u₁ (p.next + 1)) (Sig.ring r).zero) else u₁ j
        have hStepAdd : step r u₁ ⟨.add (reg w), [p.next, p.next + 1], [p.get w]⟩ = some u₂ := by
          simp only [step, rows_add, Monomial.value]
          rfl
        simp only [allocOutputs, hmem, ↓reduceIte]
        refine ⟨u₂, ?_, ?_, ?_⟩
        · rw [List.foldlM_append, hRun1]
          show List.foldlM (step r) u₁ [⟨.add (reg w), [p.next, p.next + 1], [p.get w]⟩] = some u₂
          rw [List.foldlM_cons, hStepAdd]
          rfl
        · intro k hkNot
          have hNeDst : k ≠ p.get w := fun hEq =>
            hkNot (Or.inl (hEq ▸ List.mem_map_of_mem List.mem_cons_self))
          have hNotSub : ¬(k ∈ rest.map (stepOutPlan (reg w) (sec w) p w).get ∨
              ((stepOutPlan (reg w) (sec w) p w).next ≤ k ∧ k < (allocOutputs reg sec (stepOutPlan (reg w) (sec w) p w) rest).2.2.next)) :=
            fun hk => hkNot (hSub k hk).1
          simp only [u₂, hNeDst, ↓reduceIte, hKeep1 k hNotSub]
        · intro i hi
          rcases List.mem_cons.mp hi with rfl | hi
          · simp only [u₂, ↓reduceIte, hNextVal, hRestVal, (Sig.ring r).add_zero, scatter,
              (Sig.ring r).add_comm q₀]
          · by_cases hiw : i = w
            · subst hiw
              simp only [u₂, ↓reduceIte, hNextVal, hRestVal, (Sig.ring r).add_zero, scatter,
                (Sig.ring r).add_comm q₀]
            · have hNeGet : p.get i ≠ p.get w := fun hEq =>
                hiw (ok.inj i (hrest i hi) w hw hEq)
              have hv := hVal1 i hi
              rw [stepOutPlan_get ok _ _ hw, ite_eq_right hiw] at hv
              simp only [u₂, hNeGet, ↓reduceIte, hv, scatter, hiw]
      · have hNdCons : (p.get w :: (allocOutputs reg sec p rest).1).Nodup := by
          simpa only [allocOutputs, hmem, ↓reduceIte] using hLayoutFull.2.2.2.1
        have hNotInPorts : p.get w ∉ (allocOutputs reg sec p rest).1 :=
          (List.nodup_cons.mp hNdCons).1
        have hSub : ∀ k,
            (k ∈ rest.map p.get ∨ (p.next ≤ k ∧ k < (allocOutputs reg sec p rest).2.2.next)) →
            (k ∈ (w :: rest).map p.get ∨ (p.next ≤ k ∧ k < (allocOutputs reg sec p rest).2.2.next)) ∧
              k ≠ p.get w := by
          intro k hk
          rcases hk with hk | ⟨hge, hlt⟩
          · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hk
            refine ⟨Or.inl (List.mem_map_of_mem (List.mem_cons_of_mem _ hi)), ?_⟩
            intro hEq
            have hiw : i = w := ok.inj i (hrest i hi) w hw hEq
            exact hmem (hiw ▸ hi)
          · have hltW := ok.lt w hw
            exact ⟨Or.inr ⟨hge, hlt⟩, by omega⟩
        have hu' : ∀ k,
            (k ∈ rest.map p.get ∨ (p.next ≤ k ∧ k < (allocOutputs reg sec p rest).2.2.next)) →
            u k = scatter (Sig.ring r) (allocOutputs reg sec p rest).1 qRest k := by
          intro k hk
          obtain ⟨hOuter, hNe⟩ := hSub k hk
          have h0 := hu k (by simpa only [allocOutputs, hmem, ↓reduceIte] using hOuter)
          simpa only [allocOutputs, hmem, ↓reduceIte, scatter, hNe, ↓reduceIte] using h0
        obtain ⟨u₁, hRun1, hKeep1, hVal1⟩ := ih p ok hrest qRest hlen' u hu'
        simp only [allocOutputs, hmem, ↓reduceIte]
        refine ⟨u₁, hRun1, ?_, ?_⟩
        · intro k hkNot
          exact hKeep1 k (fun hk => hkNot (hSub k hk).1)
        · intro i hi
          rcases List.mem_cons.mp hi with hiw | hi
          · rw [hiw]
            have hNotSub : ¬(p.get w ∈ rest.map p.get ∨
                (p.next ≤ p.get w ∧ p.get w < (allocOutputs reg sec p rest).2.2.next)) :=
              fun hk => (hSub (p.get w) hk).2 rfl
            rw [hKeep1 (p.get w) hNotSub]
            have hInOuter : p.get w ∈ (w :: rest).map p.get ∨
                (p.next ≤ p.get w ∧ p.get w < (allocOutputs reg sec p (w :: rest)).2.2.next) :=
              Or.inl (List.mem_map_of_mem List.mem_cons_self)
            rw [hu (p.get w) hInOuter]
            simp only [allocOutputs, hmem, ↓reduceIte, scatter, ↓reduceIte,
              scatter_outside (Sig.ring r) _ _ _ hNotInPorts, scatter_outside (Sig.ring r) rest qRest w hmem]
          · have hiw : i ≠ w := fun hEq => hmem (hEq ▸ hi)
            simp only [hVal1 i hi, scatter, hiw, ↓reduceIte]

private theorem foldl_shear_zero {R : Type} (C : CommRingModel R) (ls : List (Shear R)) :
    ls.foldl (shear C) (fun _ => C.zero) = fun _ => C.zero := by
  induction ls with
  | nil => rfl
  | cons e ls ih =>
    have h1 : shear C (fun _ => C.zero) e = fun _ => C.zero := by
      funext w
      dsimp only [shear]
      split <;> simp [C.mul_zero, C.add_zero]
    rw [List.foldl_cons, h1, ih]

private theorem foldl_shear_add {R : Type} (C : CommRingModel R) (ls : List (Shear R))
    (z₁ z₂ : Nat → R) :
    ls.foldl (shear C) (fun w => C.add (z₁ w) (z₂ w)) =
      fun w => C.add (ls.foldl (shear C) z₁ w) (ls.foldl (shear C) z₂ w) := by
  induction ls generalizing z₁ z₂ with
  | nil => rfl
  | cons e ls ih =>
    have h1 : shear C (fun w => C.add (z₁ w) (z₂ w)) e =
        fun w => C.add (shear C z₁ e w) (shear C z₂ e w) := by
      funext w
      dsimp only [shear]
      by_cases hw : w = e.1
      · simp only [hw, ↓reduceIte, C.left_distrib, C.add_four_interchange]
      · simp only [hw, ↓reduceIte]
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, h1, ih]

private theorem dotPorts_zero_left (r : Sig.Regime) (ws : List Nat) (d : RegimeAssign Sig r) :
    dotPorts r ws (fun _ => (Sig.ring r).zero) d = (Sig.ring r).zero := by
  simp only [dotPorts]
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    rw [List.foldl_cons, (Sig.ring r).zero_mul, (Sig.ring r).add_zero]
    exact ih

private theorem dotPorts_add_left (r : Sig.Regime) (ws : List Nat)
    (u₁ u₂ d : RegimeAssign Sig r) :
    dotPorts r ws (fun w => (Sig.ring r).add (u₁ w) (u₂ w)) d =
      (Sig.ring r).add (dotPorts r ws u₁ d) (dotPorts r ws u₂ d) := by
  have aux : ∀ (ps : List Nat) (a₁ a₂ : Sig.Carrier r),
      ps.foldl (fun acc w => (Sig.ring r).add acc ((Sig.ring r).mul ((Sig.ring r).add (u₁ w) (u₂ w)) (d w))) ((Sig.ring r).add a₁ a₂) =
        (Sig.ring r).add (ps.foldl (fun acc w => (Sig.ring r).add acc ((Sig.ring r).mul (u₁ w) (d w))) a₁)
              (ps.foldl (fun acc w => (Sig.ring r).add acc ((Sig.ring r).mul (u₂ w) (d w))) a₂) := by
    intro ps
    induction ps with
    | nil => intro a₁ a₂; rfl
    | cons p ps ih =>
      intro a₁ a₂
      simp only [List.foldl_cons]
      rw [(Sig.ring r).right_distrib, (Sig.ring r).add_four_interchange, ih]
  simpa only [dotPorts, (Sig.ring r).add_zero] using aux ws (Sig.ring r).zero (Sig.ring r).zero

private theorem dotPortValues_cons (r : Sig.Regime) (w : Nat) (ws : List Nat)
    (q₀ : Sig.Carrier r) (qs : List (Sig.Carrier r)) (f : RegimeAssign Sig r) :
    dotPortValues r (w :: ws) (q₀ :: qs) f =
      (Sig.ring r).add ((Sig.ring r).mul q₀ (f w)) (dotPortValues r ws qs f) := by
  have shift : ∀ (ps : List (Nat × Sig.Carrier r)) (z : Sig.Carrier r),
      ps.foldl (fun acc p => (Sig.ring r).add acc ((Sig.ring r).mul p.2 (f p.1))) z =
        (Sig.ring r).add z (ps.foldl (fun acc p => (Sig.ring r).add acc ((Sig.ring r).mul p.2 (f p.1))) (Sig.ring r).zero) := by
    intro ps
    induction ps with
    | nil => intro z; exact ((Sig.ring r).add_zero z).symm
    | cons p ps ih =>
      intro z
      rw [List.foldl_cons, List.foldl_cons, ih, ih ((Sig.ring r).add (Sig.ring r).zero _), (Sig.ring r).zero_add, (Sig.ring r).add_assoc]
  simp only [dotPortValues, List.zip_cons_cons, List.foldl_cons, (Sig.ring r).zero_add]
  exact shift (ws.zip qs) ((Sig.ring r).mul q₀ (f w))

private theorem shear_dual_ports (r : Sig.Regime) (es : List (Shear (Sig.Carrier r)))
    (ins outs : List Nat) (qs : List (Sig.Carrier r)) (hlen : qs.length = outs.length)
    (dx : RegimeAssign Sig r) :
    dotPortValues r outs qs (es.foldl (shear (Sig.ring r)) (scatter (Sig.ring r) ins (ins.map dx))) =
      dotPorts r ins (((es.reverse.map transposeShear).foldl (shear (Sig.ring r))
        (scatter (Sig.ring r) outs qs))) dx := by
  induction outs generalizing qs with
  | nil =>
    cases qs with
    | nil =>
      have hz : scatter (Sig.ring r) [] [] = fun _ => (Sig.ring r).zero := rfl
      dsimp only [dotPortValues, List.zip_nil_left, List.foldl_nil]
      rw [hz, foldl_shear_zero, dotPorts_zero_left]
    | cons _ _ => cases hlen
  | cons w rest ih =>
    cases qs with
    | nil => cases hlen
    | cons q₀ qRest =>
      have hDecomp : scatter (Sig.ring r) (w :: rest) (q₀ :: qRest) =
          fun k => (Sig.ring r).add (scatter (Sig.ring r) [w] ([w].map fun _ => q₀) k) (scatter (Sig.ring r) rest qRest k) := by
        funext k
        simp only [List.map_cons, List.map_nil, scatter]
        by_cases hkw : k = w
        · simp only [hkw, ↓reduceIte, (Sig.ring r).zero_add, (Sig.ring r).add_comm q₀]
        · simp only [hkw, ↓reduceIte, (Sig.ring r).zero_add]
      rw [hDecomp, foldl_shear_add, dotPorts_add_left,
        ← ih qRest (Nat.succ.inj hlen),
        ← shear_dual r es ins [w] dx (fun _ => q₀),
        dotPortValues_cons]
      simp only [dotPorts, List.foldl_cons, List.foldl_nil, (Sig.ring r).zero_add]

/-- Per-port cotangent pullback identity: holds for arbitrary cotangent vectors
`qs` of length `net.outputs.length` (including distinct `[q₀, q₁]` on repeated
outputs `[w, w]`). -/
theorem reverse_correct_ports (r : Sig.Regime) (mask : CutMask) (net : HNet Sig)
    (v dx : RegimeAssign Sig r) (qs : List (Sig.Carrier r))
    (hlen : qs.length = net.outputs.length) :
    ∃ revAssign,
      evalRegime r (toOptic mask net).rev
        (((toOptic mask net).residuals.map v) ++ qs) = some revAssign ∧
      dotPortValues r net.outputs qs (jvpRegime r net v dx) =
        dotPorts r net.inputs revAssign dx := by
  let ws := tape mask net
  let n := width net ws
  have lt : ∀ i ∈ ws ++ net.inputs ++ net.outputs ++
      (slopes net).flatMap (fun s => [s.src, s.dst]), i < n :=
    fun _ h => Nat.lt_of_lt_of_le (below h) (Nat.le_max_right ..)
  have ho : ∀ w ∈ net.outputs, w < n := fun w h => lt w (by simp [h])
  have hs : ∀ s ∈ slopes net,
      s.src < n ∧ s.dst < n ∧ ∀ w, resW s = some w → w ∈ ws := by
    intro s hm
    have ha : ∀ i ∈ [s.src, s.dst], i < n :=
      fun i hi => lt i (List.mem_append_right _ (List.mem_flatMap.mpr ⟨s, hm, hi⟩))
    refine ⟨ha _ (by simp), ha _ (by simp), ?_⟩
    intro w hit
    simp only [ws, tape, mem_dedup]
    exact List.mem_append_left _ (List.mem_filterMap.mpr ⟨s, hm, hit⟩)
  let b := (slopes net).foldl (extend (slot n ws)) (start n ws.length)
  obtain ⟨ok, run⟩ := run_reverse n ws v _ hs _ (start_ok n ws)
  replace ok : Layout n ws b := ok
  have nd : ws.Nodup := dedup_nd _
  have hSlotRead : ∀ (ps : List Nat) (vs : List (Sig.Carrier r)) (w : Nat),
      w ∈ ws → slot n ws w ∉ ps →
      scatter (Sig.ring r) (ws.map (slot n ws) ++ ps) (ws.map v ++ vs) (slot n ws w) = v w := by
    intro ps vs w hw hNot
    rw [scatter_append (Sig.ring r) (ws.map (slot n ws)) ps (ws.map v) vs _ (by simp),
        scatter_outside (Sig.ring r) ps vs _ hNot, (Sig.ring r).add_zero]
    have inj : ∀ j ∈ ws, slot n ws w = slot n ws j → w = j := by
      intro j hj eq
      rw [slot_spec hw, slot_spec hj] at eq
      have h := congrArg (fun k => ws[k]?) (Nat.add_left_cancel eq)
      simpa [List.getElem?_eq_getElem, List.idxOf_lt_length_of_mem hw,
        List.idxOf_lt_length_of_mem hj, List.getElem_idxOf] using h
    rw [scatter_relabel_list (Sig.ring r) ws (ws.map v) (List.length_map v) (slot n ws) w inj]
    exact scatter_nodup (Sig.ring r) ws v w nd hw
  cases hReg : netRegime? net with
  | none =>
    let seeded := ws.map (slot n ws) ++ net.outputs.map b.get
    let u₀ := scatter (Sig.ring r) seeded (ws.map v ++ qs)
    have hTracks0 : Tracks n ws b v u₀ (scatter (Sig.ring r) net.outputs qs) := by
      constructor
      · intro i hi
        have hn : b.get i ∉ ws.map (slot n ws) := by
          intro hm
          obtain ⟨w, hw, eq⟩ := List.mem_map.mp hm
          exact ok.apart i hi w hw eq.symm
        show scatter (Sig.ring r) (ws.map (slot n ws) ++ net.outputs.map b.get) (ws.map v ++ qs) (b.get i) = _
        rw [scatter_append (Sig.ring r) (ws.map (slot n ws)) (net.outputs.map b.get) (ws.map v) qs _ (by simp),
            scatter_outside (Sig.ring r) _ _ _ hn, (Sig.ring r).zero_add]
        exact scatter_relabel_list (Sig.ring r) net.outputs qs hlen b.get i
          (fun j hj => ok.inj i hi j (ho j hj))
      · intro w hw
        have hn : slot n ws w ∉ net.outputs.map b.get := by
          intro hm
          obtain ⟨i, hi, eq⟩ := List.mem_map.mp hm
          exact ok.apart i (ho i hi) w hw eq
        exact hSlotRead (net.outputs.map b.get) qs w hw hn
    obtain ⟨u, he, tr⟩ := run u₀ (scatter (Sig.ring r) net.outputs qs) hTracks0
    refine ⟨u, ?_, ?_⟩
    · unfold evalRegime
      have hLenEq : ((toOptic mask net).residuals.map v ++ qs).length =
          (toOptic mask net).rev.inputs.length := by
        simp [toOptic, hReg, hlen]
      rw [ite_eq_left hLenEq]
      simp only [toOptic, hReg, List.nil_append, List.foldlM_append]
      change ((zeroSeeds net.wires seeded b.get).foldlM (step r) u₀ >>=
          fun x => b.code.foldlM (step r) x) = some u
      rw [zeroSeeds_run r net.wires seeded b.get (ws.map v ++ qs)]
      exact he
    · unfold jvpRegime
      rw [shear_dual_ports r _ _ _ qs hlen]
      apply dot_congr
      intro w mem
      have h := lt w (by simp [mem])
      have e := tr.1 w h
      rw [start_get n w ws h] at e
      exact e.symm
  | some r₀ =>
    let labels := (net.wires.map fun w => { w with grade := .omega }).toArray
    let reg := fun (w : Nat) => ((labels[w]?).bind fun (d : WireDecl Sig) => tyRegime? d.ty).getD r₀
    let sec := fun (w : Nat) => ((labels[w]?).map WireDecl.sec).getD .hid
    obtain ⟨hOutLen, _, _, _, hRange⟩ := allocOutputs_layout reg sec b ok net.outputs ho
    let seeded := ws.map (slot n ws) ++ net.outputs.map b.get
    let ports := ws.map (slot n ws) ++ (allocOutputs reg sec b net.outputs).1
    let u₀ := scatter (Sig.ring r) ports (ws.map v ++ qs)
    have hSeeds : (zeroSeeds net.wires seeded b.get).foldlM (step r) u₀ = some u₀ := by
      apply zeroSeeds_run_on
      intro j hj hNotSeeded
      have hjN : j < n := Nat.lt_of_lt_of_le hj (Nat.le_max_left ..)
      have hNotPorts : b.get j ∉ ports := by
        intro hm
        rcases List.mem_append.mp hm with hm | hm
        · exact hNotSeeded (List.mem_append_left _ hm)
        · rcases hRange (b.get j) hm with ⟨i, hi, hEq⟩ | ⟨hge, _⟩
          · have hji : j = i := ok.inj j hjN i (ho i hi) hEq
            exact hNotSeeded (List.mem_append_right _ (List.mem_map_of_mem (hji ▸ hi)))
          · have hlt := ok.lt j hjN
            omega
      exact scatter_outside (Sig.ring r) ports (ws.map v ++ qs) (b.get j) hNotPorts
    have hu0 : ∀ k,
        (k ∈ net.outputs.map b.get ∨ (b.next ≤ k ∧ k < (allocOutputs reg sec b net.outputs).2.2.next)) →
        u₀ k = scatter (Sig.ring r) (allocOutputs reg sec b net.outputs).1 qs k := by
      intro k hk
      have hNotSlot : k ∉ ws.map (slot n ws) := by
        intro hm
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hm
        rcases hk with hk | ⟨hge, _⟩
        · obtain ⟨i, hi, hEq⟩ := List.mem_map.mp hk
          exact ok.apart i (ho i hi) u hu hEq
        · have hsb : slot n ws u < n + ws.length := (slot_bound hu n).2
          have hrm : n + ws.length ≤ b.next := ok.room
          omega
      show scatter (Sig.ring r) (ws.map (slot n ws) ++ (allocOutputs reg sec b net.outputs).1) (ws.map v ++ qs) k = _
      rw [scatter_append (Sig.ring r) (ws.map (slot n ws)) (allocOutputs reg sec b net.outputs).1 (ws.map v) qs k (by simp),
          scatter_outside (Sig.ring r) _ _ _ hNotSlot, (Sig.ring r).zero_add]
    obtain ⟨u₁, hRunOut, hKeepOut, hValOut⟩ :=
      allocOutputs_run r reg sec b ok net.outputs ho qs hlen u₀ hu0
    have hTracks1 : Tracks n ws b v u₁ (scatter (Sig.ring r) net.outputs qs) := by
      constructor
      · intro i hi
        by_cases hMemOut : i ∈ net.outputs
        · exact hValOut i hMemOut
        · have hNotS : ¬(b.get i ∈ net.outputs.map b.get ∨
              (b.next ≤ b.get i ∧ b.get i < (allocOutputs reg sec b net.outputs).2.2.next)) := by
            rintro (hm | ⟨hge, _⟩)
            · obtain ⟨j, hj, hEq⟩ := List.mem_map.mp hm
              have hij : i = j := ok.inj i hi j (ho j hj) hEq.symm
              exact hMemOut (hij ▸ hj)
            · have hlt := ok.lt i hi
              omega
          rw [hKeepOut (b.get i) hNotS]
          show scatter (Sig.ring r) ports (ws.map v ++ qs) (b.get i) = _
          have hNotPorts : b.get i ∉ ports := by
            intro hm
            rcases List.mem_append.mp hm with hm | hm
            · obtain ⟨u, hu, hEq⟩ := List.mem_map.mp hm
              exact ok.apart i hi u hu hEq.symm
            · rcases hRange (b.get i) hm with ⟨j, hj, hEq⟩ | ⟨hge, _⟩
              · have hij : i = j := ok.inj i hi j (ho j hj) hEq
                exact hMemOut (hij ▸ hj)
              · have hlt := ok.lt i hi
                omega
          rw [scatter_outside (Sig.ring r) ports _ _ hNotPorts, scatter_outside (Sig.ring r) net.outputs qs i hMemOut]
      · intro w hw
        have hNotS : ¬(slot n ws w ∈ net.outputs.map b.get ∨
            (b.next ≤ slot n ws w ∧ slot n ws w < (allocOutputs reg sec b net.outputs).2.2.next)) := by
          rintro (hm | ⟨hge, _⟩)
          · obtain ⟨i, hi, hEq⟩ := List.mem_map.mp hm
            exact ok.apart i (ho i hi) w hw hEq
          · have hsb : slot n ws w < n + ws.length := (slot_bound hw n).2
            have hrm : n + ws.length ≤ b.next := ok.room
            omega
        rw [hKeepOut (slot n ws w) hNotS]
        have hNotOutPorts : slot n ws w ∉ (allocOutputs reg sec b net.outputs).1 := by
          intro hm
          rcases hRange (slot n ws w) hm with ⟨i, hi, hEq⟩ | ⟨hge, _⟩
          · exact ok.apart i (ho i hi) w hw hEq.symm
          · have hsb : slot n ws w < n + ws.length := (slot_bound hw n).2
            have hrm : n + ws.length ≤ b.next := ok.room
            omega
        exact hSlotRead (allocOutputs reg sec b net.outputs).1 qs w hw hNotOutPorts
    obtain ⟨u, he, tr⟩ := run u₁ (scatter (Sig.ring r) net.outputs qs) hTracks1
    refine ⟨u, ?_, ?_⟩
    · unfold evalRegime
      have hLenEq : ((toOptic mask net).residuals.map v ++ qs).length =
          (toOptic mask net).rev.inputs.length := by
        simp only [toOptic, hReg, List.length_append, List.length_map, hlen]
        exact congrArg (fun t => (tape mask net).length + t) hOutLen.symm
      rw [ite_eq_left hLenEq]
      simp only [toOptic, hReg, List.foldlM_append]
      change ((zeroSeeds net.wires seeded b.get).foldlM (step r) u₀ >>=
          fun x => (allocOutputs reg sec b net.outputs).2.1.foldlM (step r) x >>= fun y => b.code.foldlM (step r) y) = some u
      rw [hSeeds]
      show ((allocOutputs reg sec b net.outputs).2.1.foldlM (step r) u₀ >>=
          fun y => b.code.foldlM (step r) y) = some u
      rw [hRunOut]
      exact he
    · unfold jvpRegime
      rw [shear_dual_ports r _ _ _ qs hlen]
      apply dot_congr
      intro w mem
      have h := lt w (by simp [mem])
      have e := tr.1 w h
      rw [start_get n w ws h] at e
      exact e.symm

/-- The cotangent identity requires no assumption on the values assigned to the
tape. For a primal execution these are precisely the stored activations. -/
theorem reverse_correct (r : Sig.Regime) (mask : CutMask) (net : HNet Sig)
    (v dx q : RegimeAssign Sig r) :
    ∃ revAssign,
      evalRegime r (toOptic mask net).rev
        (((toOptic mask net).residuals.map v) ++ (net.outputs.map q)) = some revAssign ∧
      dotPorts r net.outputs q (jvpRegime r net v dx) =
        dotPorts r net.inputs revAssign dx := by
  obtain ⟨revAssign, hRun, hDual⟩ :=
    reverse_correct_ports r mask net v dx (net.outputs.map q) (List.length_map q)
  rw [dotPortValues_map] at hDual
  exact ⟨revAssign, hRun, hDual⟩

/-- Graded fanout net `inputs = [0]`, `outputs = [0, 0]`, `edges = []` exercising
repeated `.omega` output ports on `toOptic`. -/
@[expose] def dupOutNet (r : Sig.Regime) : HNet Sig :=
  ⟨[⟨.alg r, .omega, .pub⟩], [], [0], [], [0, 0]⟩

theorem dupOutNet_graded (r : Sig.Regime) : wfGraded (toHg (dupOutNet (Sig := Sig) r)) = true := by
  rw [wfGraded, ofHg_toHg]
  rfl

/-- On the graded net `dupOutNet`, which exports wire `0` twice, the reverse net gets the two
distinct input ports `[1, 2]`, and running it on two different cotangents `q₀, q₁` puts
`q₀ + q₁` at input `0`. -/
theorem dupOutNet_optic_regression (r : Sig.Regime) (q₀ q₁ : Sig.Carrier r) :
    let net := dupOutNet (Sig := Sig) r
    let o := toOptic #[] net
    wfGraded (toHg net) = true ∧
    o.rev.inputs = [1, 2] ∧
    o.rev.inputs.Nodup ∧
    ∃ revAssign,
      evalRegime r o.rev [q₀, q₁] = some revAssign ∧
      revAssign 0 = (Sig.ring r).add q₀ q₁ := by
  have hWf := dupOutNet_graded (Sig := Sig) r
  have hNd : (toOptic #[] (dupOutNet (Sig := Sig) r)).rev.inputs.Nodup :=
    toOptic_rev_inputs_nodup #[] (dupOutNet r) (fun w hw => by
      rcases List.mem_cons.mp hw with rfl | hw
      · exact ⟨r, rfl⟩
      · rcases List.mem_singleton.mp hw with rfl
        exact ⟨r, rfl⟩)
  refine ⟨hWf, rfl, hNd, ?_⟩
  obtain ⟨revAssign, hEv, hDot⟩ :=
    reverse_correct_ports r #[] (dupOutNet (Sig := Sig) r) (fun _ => (Sig.ring r).one)
      (fun _ => (Sig.ring r).one) [q₀, q₁] rfl
  have hResNil : (toOptic #[] (dupOutNet (Sig := Sig) r)).residuals = [] :=
    linear_zero_residuals _ rfl
  rw [hResNil, List.map_nil, List.nil_append] at hEv
  refine ⟨revAssign, hEv, ?_⟩
  have hJvp : jvpRegime r (dupOutNet (Sig := Sig) r) (fun _ => (Sig.ring r).one)
      (fun _ => (Sig.ring r).one) 0 = (Sig.ring r).one := by
    show (Sig.ring r).add (Sig.ring r).zero (Sig.ring r).one = (Sig.ring r).one
    exact (Sig.ring r).zero_add _
  have hOut : (dupOutNet (Sig := Sig) r).outputs = [0, 0] := rfl
  have hIn : (dupOutNet (Sig := Sig) r).inputs = [0] := rfl
  rw [hOut, hIn] at hDot
  simp only [dotPortValues, dotPorts, List.zip_cons_cons, List.zip_nil_left,
    List.foldl_cons, List.foldl_nil, hJvp, (Sig.ring r).mul_one, (Sig.ring r).zero_add] at hDot
  exact hDot.symm

/-- The reverse net of `dupOutNet` is itself graded. It is checked at the `Fp61` regime,
where the grading check evaluates. -/
theorem dupOutNet_rev_graded_fp61 :
    wfGraded (toHg (toOptic #[] (dupOutNet (Sig := stdAlgSig) .fp61)).rev) = true := by
  rw [wfGraded, ofHg_toHg]
  rfl

end Aurora.Core.OpenHypergraph
end
