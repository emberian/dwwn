module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Lift.MachineTable.Step
public import Aurora.Meta.SkewTower.Liveness

/-!
# From region boundaries to a single ISA execution

An edge of the partial implementation executes a whole region from its
entry. Its bridge projects a path of regions to the concatenation of their
step effects. The baseline accepts a path of individual instructions at
any state. A handover joins these paths at the entire architectural state,
including memory and the remaining meter.
-/

@[expose] public section
set_option autoImplicit false

namespace Aurora.Lift.SkewMosaicCfg

open Aurora.Meta.SkewTower

variable {S E : Type}

/-- Execute exactly the requested number of instructions. A missing step
rejects the whole request, including when only the last instruction fails. -/
def iterIsa (step : S → Option (S × E)) : Nat → S → Option (S × List E)
  | 0, s => some (s, [])
  | n + 1, s =>
    match step s with
    | none => none
    | some (u, e) =>
      match iterIsa step n u with
      | none => none
      | some (t, rest) => some (t, e :: rest)

/-- Constant-stack loop for `iterIsa`. Labels accumulate in reverse and
are restored once, at the end of the requested count. -/
def iterIsaLoop (step : S → Option (S × E)) : Nat → S → List E → Option (S × List E)
  | 0, s, acc => some (s, acc.reverse)
  | n + 1, s, acc =>
    match step s with
    | none => none
    | some (u, e) => iterIsaLoop step n u (e :: acc)

theorem iterIsaLoop_eq (step : S → Option (S × E)) (n : Nat) (s : S) (acc : List E) :
    iterIsaLoop step n s acc =
      (iterIsa step n s).map fun r => (r.1, acc.reverse ++ r.2) := by
  induction n generalizing s acc with
  | zero => simp only [iterIsaLoop, iterIsa, Option.map_some, List.append_nil]
  | succ n ih =>
    rw [iterIsaLoop, iterIsa]
    cases step s with
    | none => rfl
    | some p =>
      obtain ⟨u, e⟩ := p
      dsimp only
      rw [ih]
      cases iterIsa step n u with
      | none => rfl
      | some q =>
        simp only [Option.map_some, List.reverse_cons, List.append_assoc, List.singleton_append]

def iterIsaFast (step : S → Option (S × E)) (n : Nat) (s : S) : Option (S × List E) :=
  iterIsaLoop step n s []

@[csimp] theorem iterIsa_csimp : @iterIsa = @iterIsaFast := by
  funext S E step n s
  rw [iterIsaFast, iterIsaLoop_eq]
  cases iterIsa step n s with
  | none => rfl
  | some r => simp only [Option.map_some, List.reverse_nil, List.nil_append]

/-- Evidence for a sequence of labelled transitions. The endpoints and
intermediate states occur only in the proof of a receipt. -/
inductive Path (edge : S → E → S → Prop) : S → List E → S → Prop where
  | nil (s : S) : Path edge s [] s
  | cons {s m t : S} {e : E} {es : List E} :
      edge s e m → Path edge m es t → Path edge s (e :: es) t

theorem Path.append {edge : S → E → S → Prop} {s m t : S} {xs ys : List E}
    (p : Path edge s xs m) (q : Path edge m ys t) :
    Path edge s (xs ++ ys) t := by
  induction p with
  | nil => exact q
  | cons h _ ih => exact .cons h (ih q)

/-- Each morphism stores the ordered labels and erases the validity proof. -/
abbrev pathCat (edge : S → E → S → Prop) : CompCat where
  State := S
  Hom s t := { es : List E // Path edge s es t }
  id s := ⟨[], .nil s⟩
  comp p q := ⟨p.val ++ q.val, p.property.append q.property⟩
  id_comp p := Subtype.ext (List.nil_append p.val)
  comp_id p := Subtype.ext (List.append_nil p.val)
  assoc p q r := Subtype.ext (List.append_assoc p.val q.val r.val)

def isaEdge (step : S → Option (S × E)) (s : S) (e : E) (t : S) : Prop :=
  step s = some (t, e)

theorem Path.run {step : S → Option (S × E)} {s t : S} {xs : List E}
    (p : Path (isaEdge step) s xs t) :
    iterIsa step xs.length s = some (t, xs) := by
  induction p with
  | nil => rfl
  | @cons s m t e es h _ ih =>
    change step s = some (m, e) at h
    rw [List.length_cons, iterIsa, h]
    dsimp only
    rw [ih]

theorem path_of_iterIsa {step : S → Option (S × E)} {s t : S} {xs : List E}
    (h : iterIsa step xs.length s = some (t, xs)) :
    Path (isaEdge step) s xs t := by
  induction xs generalizing s t with
  | nil =>
    change some (s, ([] : List E)) = some (t, []) at h
    have hs : s = t := (Prod.mk.inj (Option.some.inj h)).1
    subst t
    exact .nil s
  | cons e es ih =>
    rw [List.length_cons, iterIsa] at h
    cases hf : step s with
    | none => rw [hf] at h; cases h
    | some p =>
      obtain ⟨m, a⟩ := p
      rw [hf] at h
      dsimp only at h
      cases hr : iterIsa step es.length m with
      | none => rw [hr] at h; cases h
      | some q =>
        obtain ⟨u, rest⟩ := q
        rw [hr] at h
        obtain ⟨rfl, htail⟩ := Prod.mk.inj (Option.some.inj h)
        obtain ⟨rfl, rfl⟩ := List.cons.inj htail
        exact .cons (m := m) hf (ih hr)

/-- Each label of a path was produced by an edge of the path. -/
theorem Path.edge_of_mem {edge : S → E → S → Prop} {s t : S} {xs : List E}
    (p : Path edge s xs t) {e : E} (he : e ∈ xs) : ∃ m u, edge m e u := by
  induction p with
  | nil => cases he
  | @cons s m t a es h _ ih =>
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨s, m, h⟩
    · exact ih he

/-- A region schedule constrains both the entry and the events in
each chunk. The instruction semantics still determines the exact exit. -/
def regionEdge (step : S → Option (S × E)) (accept : S → List E → Prop)
    (s : S) (es : List E) (t : S) : Prop :=
  accept s es ∧ Path (isaEdge step) s es t

theorem Path.flatten {step : S → Option (S × E)} {accept : S → List E → Prop}
    {s t : S} {chunks : List (List E)}
    (p : Path (regionEdge step accept) s chunks t) :
    Path (isaEdge step) s chunks.flatten t := by
  induction p with
  | nil => exact .nil _
  | cons h _ ih => exact h.2.append ih

/-- Observation can occur at any exit, even when another invocation of
this partial implementation is unavailable there. -/
def regionImpl (step : S → Option (S × E)) (accept : S → List E → Prop) :
    SkewImpl (pathCat (isaEdge step)) (pathCat (regionEdge step accept)) where
  bridge := {
    B := pathCat (regionEdge step accept)
    abstractLeg := {
      mapState s := s
      mapHom p := ⟨p.val.flatten, p.property.flatten⟩
      map_id _ := rfl
      map_comp _ _ := Subtype.ext List.flatten_append
    }
    concreteLeg := CompFunctor.id (pathCat (regionEdge step accept))
  }
  RealizationPoint := { s : S // ∃ es, accept s es }
  ObservationPoint := S
  realizeAt s := s.val
  observeAt s := s

/-- The handover retains every effect exactly once. Its suffix begins at
the actual exit of the prefix, irrespective of the next dispatch tier. -/
theorem stitchAcceptedIsa {step : S → Option (S × E)} {s m t : S} {xs ys : List E}
    (accept : S → List E → Prop) (allowed : accept s xs)
    (hx : iterIsa step xs.length s = some (m, xs))
    (hy : iterIsa step ys.length m = some (t, ys)) :
    iterIsa step (xs ++ ys).length s = some (t, xs ++ ys) := by
  let region := regionImpl step accept
  let baseline := SkewImpl.fromStraight (Bridge.idBridge (pathCat (isaEdge step)))
  let stitched := stitchPartialSkewImpl region baseline
  let start : { u : S // ∃ es, accept u es } := ⟨s, xs, allowed⟩
  let first : (pathCat (regionEdge step accept)).Hom s m :=
    ⟨[xs], .cons (m := m) ⟨allowed, path_of_iterIsa hx⟩ (.nil m)⟩
  let rest : (pathCat (isaEdge step)).Hom m t := ⟨ys, path_of_iterIsa hy⟩
  let joint : stitched.bridge.B.Hom (stitched.realizeAt (.inl start)) (stitched.observeAt (.inr t)) :=
    HandoverBridgeHom.handover (I_fast := region) (I_base := baseline)
      (x := s) (y := t) m m first rfl rest
  let run : (pathCat (isaEdge step)).Hom s t := stitched.bridge.abstractHom joint
  have projected : run.val = xs ++ ys := by
    change (xs ++ []) ++ ys = xs ++ ys
    rw [List.append_nil]
  rw [← projected]
  exact run.property.run

/-- A single scheduled chunk suffices when only the two runs are available. -/
theorem stitchIsa {step : S → Option (S × E)} {s m t : S} {xs ys : List E}
    (hx : iterIsa step xs.length s = some (m, xs))
    (hy : iterIsa step ys.length m = some (t, ys)) :
    iterIsa step (xs ++ ys).length s = some (t, xs ++ ys) :=
  stitchAcceptedIsa (fun u es => u = s ∧ es = xs) ⟨rfl, rfl⟩ hx hy

/-- Every cut in the final trace has a common state for both segments.
Determinism fixes the state uniquely by executing the prefix. -/
theorem iterIsa_split {step : S → Option (S × E)} {s t : S} {xs ys : List E}
    (h : iterIsa step (xs ++ ys).length s = some (t, xs ++ ys)) :
    ∃ m, iterIsa step xs.length s = some (m, xs) ∧
      iterIsa step ys.length m = some (t, ys) := by
  induction xs generalizing s with
  | nil => exact ⟨s, rfl, h⟩
  | cons e xs ih =>
    have p := path_of_iterIsa h
    rw [List.cons_append] at p
    cases p with
    | cons he rest =>
      obtain ⟨m, head, tail⟩ := ih rest.run
      exact ⟨m, (Path.cons he (path_of_iterIsa head)).run, tail⟩

/-- Charges are added in program order. No subtraction or saturation
appears in the statement, so exhausting the budget cannot hide a deficit. -/
theorem iterIsa_meter (step : S → Option (S × E)) (meter : S → Nat) (charge : E → Nat)
    (law : ∀ s t e, step s = some (t, e) → meter t + charge e = meter s)
    {s t : S} {xs : List E} (h : iterIsa step xs.length s = some (t, xs)) :
    meter t + (xs.map charge).sum = meter s := by
  have p := path_of_iterIsa h
  clear h
  induction p with
  | nil => rfl
  | @cons s m t e es hs _ ih =>
    rw [List.map_cons, List.sum_cons, Nat.add_comm (charge e), ← Nat.add_assoc, ih]
    exact law s m e hs

private theorem region_meter {Sig : MachineSig} {Env : Type} (v w : Sig.Val)
    (obs : IsaStepObs Sig.Addr) (region : StepRegion Sig Env)
    (env : List Sig.Word) (rev : List (Sig.Addr × Nat)) (cost commits : Nat) (safe : Bool)
    (ptes : List Sig.Addr)
    (h : evalStepRegionAux v env rev cost commits safe region ptes = (.next w, obs)) :
    w.meter + obs.stepCycles = v.meter := by
  induction region generalizing env rev cost commits safe ptes with
  | letVal _ _ _ ih =>
    rw [evalStepRegionAux] at h
    exact ih _ _ _ _ _ _ h
  | letLoad _ _ _ _ ih =>
    dsimp only [evalStepRegionAux] at h
    split at h
    · cases h
    · exact ih _ _ _ _ _ _ h
  | specCapCheck _ _ ih =>
    rw [evalStepRegionAux] at h
    split at h
    · exact ih _ _ _ _ _ _ h
    · cases h
  | gammaMux _ _ _ ih₁ ih₂ =>
    rw [evalStepRegionAux] at h
    split at h
    · exact ih₁ _ _ _ _ _ _ h
    · exact ih₂ _ _ _ _ _ _ h
  | commit ws stores baseCost next =>
    dsimp only [evalStepRegionAux] at h
    split at h
    · cases h
    · rename_i mem' spans c d hStore
      cases hBudget : decide (cost + baseCost + c ≤ v.meter) with
      | false =>
        rw [hBudget] at h
        cases h
      | true =>
        rw [hBudget] at h
        cases next <;> cases h
        exact Nat.sub_add_cancel (of_decide_eq_true hBudget)

/-- A successful table step charges the exact sum of load, instruction
and store costs, including when a call charges more than one unit. -/
theorem table_step_meter {M : Machine} {Sig : MachineSig} (T : Table M Sig)
    (s t : M.State) (op : M.Op) (hf : M.fetch s = some op) (hm : M.step s = .next t) :
    (T.enc t).meter + (evalStepRegion (T.sem op) (T.enc s)).2.stepCycles = (T.enc s).meter := by
  have hs := T.sound s op hf
  rw [hm] at hs
  exact region_meter (T.enc s) (T.enc t) _ (T.sem op) [] [] 0 0 true []
    (Prod.ext hs.symm rfl)

end Aurora.Lift.SkewMosaicCfg
end
