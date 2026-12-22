module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Lithium.ConeBase

/-!
# Soundness of program refinement and reuse under mixin edits

The traversal visits every reachable specification exactly once. Its recorded
projection transports both automatic checks and user proofs across disjoint edits.
-/

public section

namespace Aurora.Lithium.ObligationCone

open Aurora.Core.Umem
open Aurora.Lithium


/-- The automatic certificate runs the program checker against exactly the
postcondition returned by the recorded traversal, at the declared budget. -/
theorem resolve_prog_cert (env : SpecEnv) (budget : Nat) (o : RefineOutline)
    (frame : UmemView) (rem : Nat) (cone : List Nat)
    (hCert : (checkOutlineResProj budget o).evalWithLog env = (some (frame, rem), cone)) :
    ∃ goal, resolveTargetGoal env (o.coneFuel budget) o.targetSpecIds o.ensures = some goal ∧
      checkProg budget o.program (o.owns.sep o.requires) goal = some (frame, rem) := by
  have h := congrArg Prod.fst hCert
  simp only [checkOutlineResProj, MonotoneRecordedProjection.evalWithLog, buildOutlineReadTree,
    ReadTree.evalWithLog_bind, ReadTree.evalWithLog] at h
  change (resolveTargetGoal env (o.coneFuel budget) o.targetSpecIds o.ensures).bind
    (checkProg budget o.program (o.owns.sep o.requires)) = some (frame, rem) at h
  exact Option.bind_eq_some_iff.mp h

private theorem prog_cert_implies_entails (env : SpecEnv) (budget : Nat) (o : RefineOutline)
    (frame : UmemView) (rem : Nat) (cone : List Nat)
    (hCert : (checkOutlineResProj budget o).evalWithLog env = (some (frame, rem), cone)) :
    OutlineEntailsIn env o := by
  obtain ⟨goal, hg, hc⟩ := resolve_prog_cert env budget o frame rem cone hCert
  exact ⟨budget, goal, hg, checkProg_sound budget o.program (o.owns.sep o.requires) goal frame rem hc⟩

private theorem bool_proj_of_cert (env : SpecEnv) (budget : Nat) (o : RefineOutline)
    (frame : UmemView) (rem : Nat) (cone : List Nat)
    (h : (checkOutlineResProj budget o).evalWithLog env = (some (frame, rem), cone)) :
    (checkOutlineProj budget o).evalWithLog env = (true, cone) := by
  dsimp only [checkOutlineProj, MonotoneRecordedProjection.evalWithLog]
  rw [ReadTree.evalWithLog_bind]
  change (let (a, log₁) := (checkOutlineResProj budget o).evalWithLog env
          let (b, log₂) := ReadTree.evalWithLog (.ret a.isSome) env
          (b, log₁ ++ log₂)) = (true, cone)
  rw [h]
  simp only [ReadTree.evalWithLog, Option.isSome_some, List.append_nil]

private theorem mem_seen_insert {seen : Std.TreeSet Nat} {k sid : Nat} :
    k ∈ seen.insert sid ↔ k = sid ∨ k ∈ seen := by
  rw [Std.TreeSet.mem_insert, Std.LawfulEqOrd.compare_eq_iff_eq, eq_comm (a := sid)]

/-- Reach the root of a requested contract or follow any number of its parent edges. -/
inductive SpecReachable (env : SpecEnv) (ids : List Nat) : Nat → Prop where
  | target {k} : k ∈ ids → SpecReachable env ids k
  | parent {k sd dep} : SpecReachable env ids k → env k = some sd → dep ∈ sd.parentDeps →
      SpecReachable env ids dep

private theorem seen_or_pending {visited : Std.TreeSet Nat} {ids : List Nat} {k : Nat} (hk : k ∈ ids) :
    k ∈ visited ∨ k ∈ ids.dropWhile visited.contains := by
  induction ids with
  | nil => cases hk
  | cons x xs ih =>
    rw [List.dropWhile_cons]
    split
    · rename_i h
      rcases List.mem_cons.mp hk with rfl | hm
      · exact .inl (Std.TreeSet.contains_iff_mem.mp h)
      · exact ih hm
    · exact .inr hk

private theorem extract_left {a b ab f v : UmemView} (hab : viewOp a b = some ab)
    (hf : viewOp ab f = some v) : ∃ rest, viewOp a rest = some v := by
  have h := viewOp_assoc a b f
  rw [hab, Option.bind_some, hf] at h
  obtain ⟨rest, _, hr⟩ := Option.bind_eq_some_iff.mp h.symm
  exact ⟨rest, hr⟩

/-- Newly logged IDs are fresh and distinct. Together with prior reads they cover every
pending target and every parent of each newly read specification. -/
private theorem readTree_extract (Sat : UmemView → LiAssertion → Prop)
    (split : ∀ {w a b}, Sat w (.sep a b) → ∃ x y, viewOp x y = some w ∧ Sat x a ∧ Sat y b)
    (env : SpecEnv) (owned : UmemView) (finalGoal : LiAssertion)
    (hSat : Sat owned finalGoal) (fuel : Nat) (visited : Std.TreeSet Nat) (ids : List Nat) (acc : LiAssertion)
    (cone : List Nat)
    (he : (buildConeDfs visited fuel ids acc).evalWithLog env = (some finalGoal, cone)) :
    (∃ v f, viewOp v f = some owned ∧ Sat v acc) ∧
    cone.Nodup ∧ (∀ k ∈ cone, k ∉ visited) ∧
    (∀ k ∈ ids, k ∈ visited ∨ k ∈ cone) ∧
    (∀ k ∈ cone, ∃ sd v f, env k = some sd ∧ viewOp v f = some owned ∧ Sat v sd.contract ∧
      ∀ dep ∈ sd.parentDeps, dep ∈ visited ∨ dep ∈ cone) := by
  induction fuel generalizing visited ids acc cone <;>
    unfold buildConeDfs at he <;>
    cases pending : ids.dropWhile visited.contains <;> rw [pending] at he
  case zero.cons => cases he
  case succ.cons n ih sid rest =>
    dsimp only [ReadTree.evalWithLog] at he
    cases hl : env sid with
    | none => rw [hl] at he; cases he
    | some sd =>
      rw [hl] at he
      cases hrec : (buildConeDfs (visited.insert sid) n (pushParents sd.parentDeps rest)
          (.sep acc sd.contract)).evalWithLog env with
      | mk res log =>
        dsimp only at he
        rw [hrec] at he
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
        obtain ⟨⟨v, f, hvf, hs⟩, nd, fresh, covers, extracted⟩ :=
          ih (visited.insert sid) (pushParents sd.parentDeps rest)
            (.sep acc sd.contract) log hrec
        obtain ⟨v₁, v₂, hv, hs₁, hs₂⟩ := split hs
        have shift : ∀ {k}, k ∈ visited.insert sid ∨ k ∈ log → k ∈ visited ∨ k ∈ sid :: log := by
          rintro k (hm | hm)
          · rcases mem_seen_insert.mp hm with rfl | hk
            · exact .inr (.head _)
            · exact .inl hk
          · exact .inr (.tail _ hm)
        obtain ⟨f₁, h₁⟩ := extract_left hv hvf
        obtain ⟨f₂, h₂⟩ := extract_left ((viewOp_comm _ _).trans hv) hvf
        refine ⟨⟨v₁, f₁, h₁, hs₁⟩, List.nodup_cons.mpr ⟨fun h => fresh sid h Std.TreeSet.mem_insert_self, nd⟩,
          ?_, ?_, ?_⟩
        · intro k hk
          rcases List.mem_cons.mp hk with rfl | hm
          · have h := List.head?_dropWhile_not visited.contains ids
            rw [pending] at h
            intro hmem
            exact Bool.noConfusion ((Std.TreeSet.contains_iff_mem.mpr hmem).symm.trans h)
          · exact fun h => fresh k hm (mem_seen_insert.mpr (.inr h))
        · intro k hk
          have h := seen_or_pending (visited := visited) hk
          rw [pending] at h
          rcases h with hseen | hrest
          · exact .inl hseen
          rcases List.mem_cons.mp hrest with rfl | hm
          · exact .inr (.head _)
          · exact shift (covers k (mem_pushParents.mpr (.inr hm)))
        · intro k hk
          rcases List.mem_cons.mp hk with rfl | hm
          · exact ⟨sd, v₂, f₂, hl, h₂, hs₂,
              fun d hd => shift (covers d (mem_pushParents.mpr (.inl hd)))⟩
          · obtain ⟨d, w, r, hd, hw, hs, deps⟩ := extracted k hm
            exact ⟨d, w, r, hd, hw, hs, fun t ht => shift (deps t ht)⟩

  all_goals
    obtain ⟨ha, rfl⟩ := Prod.mk.inj he
    cases Option.some.inj ha
    refine ⟨⟨owned, .hole, viewOp_hole_right _, hSat⟩, .nil, ?_, ?_, ?_⟩
    · intro _ h; cases h
    · intro k hk
      have h := seen_or_pending (visited := visited) hk
      rw [pending] at h
      exact h
    · intro _ h; cases h

/-- Extract a subview for each reachable contract, even if several paths reach it.
The corresponding first-visit log has no repeated IDs. -/
private theorem extractReachable (Sat : UmemView → LiAssertion → Prop)
    (split : ∀ {w a b}, Sat w (.sep a b) → ∃ x y, viewOp x y = some w ∧ Sat x a ∧ Sat y b)
    (env : SpecEnv) (fuel : Nat) (ids : List Nat)
    (acc finalGoal : LiAssertion) (owned : UmemView)
    (hRes : resolveTargetGoal env fuel ids acc = some finalGoal)
    (hSat : Sat owned finalGoal) :
    (∃ v f, viewOp v f = some owned ∧ Sat v acc) ∧
    ((buildOutlineReadTreeAux [] fuel ids acc).evalWithLog env).2.Nodup ∧
    (∀ sid, SpecReachable env ids sid → ∃ sd v f,
      env sid = some sd ∧ viewOp v f = some owned ∧ Sat v sd.contract) := by
  unfold resolveTargetGoal resolveTargetGoalAux at hRes
  cases he : (buildOutlineReadTreeAux [] fuel ids acc).evalWithLog env with
  | mk res log =>
    rw [he] at hRes
    change res = some finalGoal at hRes
    subst res
    obtain ⟨hAcc, nd, _, targets, extracted⟩ := readTree_extract Sat split env owned finalGoal hSat
      fuel ∅ ids acc log he
    have reached : ∀ k, SpecReachable env ids k → k ∈ log := by
      intro k hk
      induction hk with
      | target h => exact (targets _ h).resolve_left (by simp)
      | parent _ hdef hdep ih =>
        obtain ⟨_, _, _, hd, _, _, deps⟩ := extracted _ ih
        cases hd.symm.trans hdef
        exact (deps _ hdep).resolve_left (by simp)
    refine ⟨hAcc, nd, ?_⟩
    intro k hk
    obtain ⟨sd, v, f, hd, hv, hs, _⟩ := extracted _ (reached k hk)
    exact ⟨sd, v, f, hd, hv, hs⟩

/-- Extract a subview for each reachable contract, even if several paths reach it.
The corresponding first-visit log has no repeated IDs. -/
theorem liSat_resolveTargetGoal_extract_reachable (env : SpecEnv) (fuel : Nat) (ids : List Nat)
    (acc finalGoal : LiAssertion) (owned : UmemView)
    (hRes : resolveTargetGoal env fuel ids acc = some finalGoal)
    (hSat : LiSat owned finalGoal) :
    (∃ v f, viewOp v f = some owned ∧ LiSat v acc) ∧
    ((buildOutlineReadTreeAux [] fuel ids acc).evalWithLog env).2.Nodup ∧
    (∀ sid, SpecReachable env ids sid → ∃ sd v f,
      env sid = some sd ∧ viewOp v f = some owned ∧ LiSat v sd.contract) :=
  extractReachable LiSat (fun h => h) env fuel ids acc finalGoal owned hRes hSat

/-- A program postcondition reads its variables from the result of the run.
Each reachable contract holds at exactly that same result, on a part of the heap. -/
theorem machineSat_resolveTargetGoal_extract (env : SpecEnv) (fuel : Nat) (ids : List Nat)
    (acc finalGoal : LiAssertion) (owned : UmemView) (results : Array UInt64)
    (hRes : resolveTargetGoal env fuel ids acc = some finalGoal)
    (hSat : MachineSat results owned finalGoal) :
    (∃ v f, viewOp v f = some owned ∧ MachineSat results v acc) ∧
    ((buildOutlineReadTreeAux [] fuel ids acc).evalWithLog env).2.Nodup ∧
    (∀ sid, SpecReachable env ids sid → ∃ sd v f,
      env sid = some sd ∧ viewOp v f = some owned ∧ MachineSat results v sd.contract) :=
  extractReachable (MachineSat results) (fun h => h)
    env fuel ids acc finalGoal owned hRes hSat

/-- Direct-target specialization. Each requested ID has a satisfying subview, and the
accumulator also has a satisfying subview. Repeated occurrences may share one witness. -/
theorem liSat_resolveTargetGoal_extract (env : SpecEnv) :
    (fuel : Nat) → (ids : List Nat) → (acc finalGoal : LiAssertion) → (owned : UmemView) →
    resolveTargetGoal env fuel ids acc = some finalGoal →
    LiSat owned finalGoal →
    (∃ ownedAcc frameAcc : UmemView, viewOp ownedAcc frameAcc = some owned ∧ LiSat ownedAcc acc) ∧
    (∀ sid, sid ∈ ids → ∃ sd ownedSd frameSd,
      env sid = some sd ∧ viewOp ownedSd frameSd = some owned ∧ LiSat ownedSd sd.contract) := by
  intro fuel ids acc goal owned hRes hSat
  obtain ⟨ha, _, h⟩ :=
    liSat_resolveTargetGoal_extract_reachable env fuel ids acc goal owned hRes hSat
  exact ⟨ha, fun k hk => h k (.target hk)⟩

/-- **Transitive Discharge Soundness (`dischargeOutline_sound`):**
If `dischargeOutline env budget o` succeeds producing `.discharged budget frame cone`, then:
1. `(checkOutlineResProj budget o').evalWithLog env` witnesses `(some (frame, rem), cone)` with the
   exact transitive dependency cone `cone`;
2. `(checkOutlineProj budget o').evalWithLog env = (true, cone)`;
3. `OutlineEntailsIn env o'` holds for every spatial `UmemView` `v` satisfying `LiSat v (o.owns.sep o.requires)`. -/
theorem dischargeOutline_certified (env : SpecEnv) (budget : Nat) (o : RefineOutline)
    (frame : UmemView) (cone : List Nat)
    (hStat : (dischargeOutline env budget o).status = .discharged budget frame cone) :
    (∃ rem, (checkOutlineResProj budget (dischargeOutline env budget o)).evalWithLog env =
      (some (frame, rem), cone)) ∧
    (checkOutlineProj budget (dischargeOutline env budget o)).evalWithLog env = (true, cone) ∧
    OutlineEntailsIn env (dischargeOutline env budget o) := by
  unfold dischargeOutline at hStat ⊢
  cases hEval : (checkOutlineResProj budget o).evalWithLog env with
  | mk res recCone =>
    rw [hEval] at hStat
    cases res with
    | none =>
      cases hs : o.status <;> simp [hs] at hStat
    | some p =>
      rcases p with ⟨leftover, rem⟩
      dsimp only at hStat ⊢
      injection hStat with _ hFrame hCone
      subst hFrame; subst hCone
      exact ⟨⟨rem, hEval⟩, bool_proj_of_cert env budget o leftover rem recCone hEval,
        prog_cert_implies_entails env budget o leftover rem recCone hEval⟩

/-- The same result holds when a stale stored candidate is explicitly retried. -/
theorem dischargeOutline_sound (env : SpecEnv) (budget : Nat) (o : RefineOutline)
    (frame : UmemView) (cone : List Nat)
    (hStat : (dischargeOutline env budget o).status = .discharged budget frame cone) :
    (∃ rem, (checkOutlineResProj budget (dischargeOutline env budget o)).evalWithLog env =
      (some (frame, rem), cone)) ∧
    (checkOutlineProj budget (dischargeOutline env budget o)).evalWithLog env = (true, cone) ∧
    OutlineEntailsIn env (dischargeOutline env budget o) :=
  dischargeOutline_certified env budget o frame cone hStat

/-- The actual budget of a successful attempt is the one stored in the certificate. -/
theorem dischargeOutline_valid (env : SpecEnv) (b : Nat) (raw : RefineOutline) :
    TelescopeDischargedValid env [dischargeOutline env b raw] := by
  intro o ho budget frame cone hs
  obtain rfl := List.mem_singleton.mp ho
  have hb : budget = b ∧ (dischargeOutline env b raw).proofSource = .autoLi := by
    unfold dischargeOutline at hs ⊢
    cases he : (checkOutlineResProj b raw).evalWithLog env with
    | mk res log =>
      rw [he] at hs
      cases res with
      | none => cases hr : raw.status <;> simp [hr] at hs
      | some p => cases p; injection hs with h; exact ⟨h.symm, rfl⟩
  obtain ⟨rfl, src⟩ := hb
  have hc := dischargeOutline_certified env _ raw frame cone hs
  refine ⟨?_, hc.2.2⟩
  unfold OutlineCertificate
  rw [src]
  exact hc.1

/-- Soundness of multi-candidate slot resolution (`resolveOutlineCandidates_sound`):
any candidate selected by `resolveOutlineCandidates` is `.discharged` and satisfies `OutlineEntailsIn`. -/
theorem resolveOutlineCandidates_sound (env : SpecEnv) (budget : Nat) :
    (cands : List RefineOutline) → (chosen : RefineOutline) →
    resolveOutlineCandidates env budget cands = some chosen →
    chosen.status.isDischarged = true ∧ OutlineEntailsIn env chosen
  | [], _, h => by cases h
  | c :: rest, chosen, h => by
    simp only [resolveOutlineCandidates] at h
    split at h
    · rename_i ok
      obtain rfl := Option.some.inj h
      refine ⟨ok, ?_⟩
      cases hs : (dischargeOutline env budget c).status with
      | discharged b f cone => exact (dischargeOutline_valid env budget c _ (.head _) b f cone hs).2
      | openHole | blocked => rw [hs] at ok; cases ok
    · exact resolveOutlineCandidates_sound env budget rest chosen h

private theorem coneDisjoint_not_mem (cone editedIds : List Nat)
    (hDisj : coneDisjoint cone editedIds = true) :
    ∀ k, k ∈ cone → k ∉ editedIds := by
  intro k hk hEd
  have hAll := List.all_eq_true.mp hDisj k hk
  simp only [Std.TreeSet.contains_ofList] at hAll
  have hCont : editedIds.contains k = true := List.elem_eq_true_of_mem hEd
  rw [hCont] at hAll
  cases hAll

/-- **Disjoint-Edit Transitive Obligation Preservation (`disjoint_edit_preserves_obligation_sound`):**
If `env₁` and `env₂` agree outside `editedIds`, and a discharged obligation `o` has transitive
recorded cone disjoint from `editedIds`, then by `Umem.recordedProjection_frame_invariance` its
recorded-read VC check produces the exact same `(some (frame, rem), cone)` in `env₂` and
`OutlineEntailsIn env₂ o` holds **without re-running `evalLi`**. -/
theorem disjoint_edit_preserves_obligation_sound
    (env₁ env₂ : SpecEnv) (editedIds : List Nat) (budget : Nat) (o : RefineOutline)
    (frame : UmemView) (rem : Nat) (cone : List Nat)
    (hAgree : ∀ k, k ∉ editedIds → env₁ k = env₂ k)
    (hCert₁ : (checkOutlineResProj budget o).evalWithLog env₁ = (some (frame, rem), cone))
    (hDisj : coneDisjoint cone editedIds = true) :
    (checkOutlineResProj budget o).evalWithLog env₂ = (some (frame, rem), cone) ∧
    (checkOutlineProj budget o).evalWithLog env₂ = (true, cone) ∧
    OutlineEntailsIn env₂ o := by
  have hFrame := recordedProjection_frame_invariance (checkOutlineResProj budget o) env₁ env₂
    (fun k hk => by
      rw [hCert₁] at hk
      exact hAgree k (coneDisjoint_not_mem cone editedIds hDisj k hk))
  have hCert₂ : (checkOutlineResProj budget o).evalWithLog env₂ = (some (frame, rem), cone) :=
    hFrame.symm.trans hCert₁
  exact ⟨hCert₂, bool_proj_of_cert env₂ budget o frame rem cone hCert₂,
    prog_cert_implies_entails env₂ budget o frame rem cone hCert₂⟩

/-- Transport a recorded automatic check or a proof of the resolved goal.
In the semantic case, only the dependency projection is involved. -/
theorem outlineCertificate_frame (env₁ env₂ : SpecEnv) (editedIds : List Nat)
    (budget : Nat) (o : RefineOutline) (frame : UmemView) (cone : List Nat)
    (agree : ∀ k, k ∉ editedIds → env₁ k = env₂ k)
    (cert : OutlineCertificate env₁ o budget frame cone)
    (disj : coneDisjoint cone editedIds = true) :
    OutlineCertificate env₂ o budget frame cone ∧ OutlineEntailsIn env₂ o := by
  unfold OutlineCertificate at cert ⊢
  cases src : o.proofSource <;> rw [src] at cert
  · obtain ⟨r, hc⟩ := cert
    obtain ⟨hc', _, valid⟩ :=
      disjoint_edit_preserves_obligation_sound env₁ env₂ editedIds budget o frame r cone agree hc disj
    exact ⟨⟨r, hc'⟩, valid⟩
  · obtain ⟨hf, g, read, proof⟩ := cert
    have eq := recordedProjection_frame_invariance (targetProjection budget o) env₁ env₂
      (fun k hk => by
        rw [read] at hk
        exact agree k (coneDisjoint_not_mem cone editedIds disj k hk))
    have read' := eq.symm.trans read
    exact ⟨⟨hf, g, read', proof⟩, budget, g, congrArg Prod.fst read', proof⟩

private theorem filter_contains_eq_nil_iff (cone editedIds : List Nat) :
    cone.filter (fun k => editedIds.contains k) = [] ↔ coneDisjoint cone editedIds = true := by
  simp only [coneDisjoint, List.filter_eq_nil_iff, List.all_eq_true, Std.TreeSet.contains_ofList]
  constructor
  · intro h k hk
    cases hc : editedIds.contains k with
    | false => rfl
    | true => exact False.elim (h k hk hc)
  · intro h k hk hc
    have hNeg := h k hk
    rw [hc] at hNeg
    cases hNeg

/-- An edit outside the cone leaves a certified outline exactly as it was. -/
theorem reopenOutline_disjoint {editedIds : List Nat} {o : RefineOutline} {budget : Nat}
    {frame : UmemView} {cone : List Nat} (hStat : o.status = .discharged budget frame cone)
    (hDisj : coneDisjoint cone editedIds = true) : reopenOutline editedIds o = o := by
  simp only [reopenOutline, reopenBySet, Std.TreeSet.contains_ofList]
  rw [hStat]
  dsimp only
  rw [(filter_contains_eq_nil_iff cone editedIds).mpr hDisj]

/-- **Incremental Telescope Soundness (`reopenAffectedObligations_incremental_sound`):**
If `tele` is validly discharged in `env₁` and `env₁`, `env₂` agree outside `editedIds`, then:
1. Every obligation preserved as `.discharged` by `reopenAffectedObligations editedIds tele`
   remains 100% semantically valid in `env₂` without re-running `evalLi`;
2. Every `.discharged` outline whose transitive `recordedCone` is disjoint from `editedIds` is
   preserved verbatim in `reopenAffectedObligations editedIds tele`. -/
theorem reopenAffectedObligations_incremental_sound
    (env₁ env₂ : SpecEnv) (editedIds : List Nat) (tele : ProofTelescope)
    (hValid₁ : TelescopeDischargedValid env₁ tele)
    (hAgree : ∀ k, k ∉ editedIds → env₁ k = env₂ k) :
    TelescopeDischargedValid env₂ (reopenAffectedObligations editedIds tele) ∧
    (∀ o, o ∈ tele → ∀ budget frame cone,
      o.status = .discharged budget frame cone →
      coneDisjoint cone editedIds = true →
      o ∈ reopenAffectedObligations editedIds tele) := by
  constructor
  · intro o' hMem' budget frame cone hStat'
    rw [reopenAffectedObligations_eq] at hMem'
    obtain ⟨o, hMem, hEq⟩ := List.mem_map.mp hMem'
    subst hEq
    simp only [reopenOutline, reopenBySet, Std.TreeSet.contains_ofList] at hStat' ⊢
    cases hSt : o.status with
    | openHole hn eg =>
      rw [hSt] at hStat'
      dsimp only at hStat'
      rw [hSt] at hStat'
      cases hStat'
    | blocked pb pf pc pd =>
      rw [hSt] at hStat'
      cases hStat'
    | discharged b f c =>
      rw [hSt] at hStat'
      dsimp only at hStat' ⊢
      cases hFilt : c.filter (fun k => editedIds.contains k) with
      | cons d ds =>
        rw [hFilt] at hStat'
        cases hStat'
      | nil =>
        rw [hFilt] at hStat'
        dsimp only at hStat' ⊢
        rw [hSt] at hStat'
        injection hStat' with hb hf hc
        subst hb; subst hf; subst hc
        have hDisj : coneDisjoint c editedIds = true :=
          (filter_contains_eq_nil_iff c editedIds).mp hFilt
        exact outlineCertificate_frame env₁ env₂ editedIds b o f c hAgree
          (hValid₁ o hMem b f c hSt).1 hDisj
  · intro o hMem budget frame cone hStat hDisj
    rw [reopenAffectedObligations_eq]
    exact List.mem_map.mpr ⟨o, hMem, reopenOutline_disjoint hStat hDisj⟩

/-- **Dependent Mixin Framing (`mixin_override_preserves_disjoint_cones` — counterpart of
`DisplayedSelf.Mixin.Telescope.dependent_mixin_frame`):**
Applying any `SpecMixinLayer` `M` to `env` preserves every `.discharged` outline whose transitive
`recordedCone` is disjoint from `M.allModifiedIds` verbatim and 100% semantically valid in
`applySpecMixinLayer env M` without re-running `evalLi`. -/
theorem mixin_override_preserves_disjoint_cones
    (env : SpecEnv) (M : SpecMixinLayer) (tele : ProofTelescope)
    (hValid : TelescopeDischargedValid env tele) :
    TelescopeDischargedValid (applySpecMixinLayer env M)
      (reopenAffectedObligations M.allModifiedIds tele) ∧
    (∀ o, o ∈ tele → ∀ budget frame cone,
      o.status = .discharged budget frame cone →
      coneDisjoint cone M.allModifiedIds = true →
      o ∈ reopenAffectedObligations M.allModifiedIds tele) :=
  reopenAffectedObligations_incremental_sound env (applySpecMixinLayer env M)
    M.allModifiedIds tele hValid (applySpecMixinLayer_agree_outside env M)

/-- Applying the digest-assisted diff preserves validity, including when a mixin rewrites
an existing definition with an identical copy. -/
theorem reopenByDigest_valid (env : SpecEnv) (M : SpecMixinLayer) (tele : ProofTelescope)
    (h : TelescopeDischargedValid env tele) :
    TelescopeDischargedValid (applySpecMixinLayer env M)
      (reopenAffectedObligations
        (changedSpecIdsByDigest env (applySpecMixinLayer env M) M.allModifiedIds) tele) :=
  (reopenAffectedObligations_incremental_sound _ _ _ _ h (changedSpecIdsByDigest_agree env M)).1

/-- **Candidate-Preserving Exact Invalidation (`reopenOutline_blocked_exact` — counterpart of
`Obend.Slot.read_blocked_exact`):**
Whenever a `.discharged` outline has a direct OR transitive recorded dependency `k ∈ cone` in
`editedIds`, `reopenOutline editedIds o` transitions to `.blocked budget frame cone dead` preserving
its stored `(budget, frame, cone)` metadata, with `dead ≠ []`, `k ∈ dead`, and
`∀ d, d ∈ dead ↔ d ∈ cone ∧ d ∈ editedIds`. -/
theorem reopenOutline_blocked_exact
    (editedIds : List Nat) (o : RefineOutline) (budget : Nat) (frame : UmemView)
    (cone : List Nat) (k : Nat)
    (hStat : o.status = .discharged budget frame cone)
    (hkCone : k ∈ cone) (hkEd : k ∈ editedIds) :
    ∃ dead : List Nat,
      (reopenOutline editedIds o).status = .blocked budget frame cone dead ∧
      dead ≠ [] ∧ k ∈ dead ∧
      (∀ d, d ∈ dead ↔ d ∈ cone ∧ d ∈ editedIds) := by
  simp only [reopenOutline, reopenBySet, Std.TreeSet.contains_ofList]
  rw [hStat]
  dsimp only
  have hMemFilt : k ∈ cone.filter (fun x => editedIds.contains x) :=
    List.mem_filter.mpr ⟨hkCone, List.contains_iff_mem.mpr hkEd⟩
  cases hFilt : cone.filter (fun x => editedIds.contains x) with
  | nil => rw [hFilt] at hMemFilt; cases hMemFilt
  | cons d ds =>
    refine ⟨d :: ds, rfl, List.cons_ne_nil d ds, hFilt ▸ hMemFilt, ?_⟩
    intro x
    rw [← hFilt, List.mem_filter, List.contains_iff_mem]

/-- Inversion for a blocked read, with no assumption about which key was edited. -/
theorem reopenOutline_blocked_supports (edits : List Nat) (o : RefineOutline)
    (b : Nat) (f : UmemView) (cone dead : List Nat)
    (stored : o.status = .discharged b f cone)
    (blocked : (reopenOutline edits o).status = .blocked b f cone dead) :
    dead ≠ [] ∧ ∀ k, k ∈ dead ↔ k ∈ cone ∧ k ∈ edits := by
  simp only [reopenOutline, reopenBySet, Std.TreeSet.contains_ofList] at blocked
  rw [stored] at blocked
  cases he : cone.filter (fun k => edits.contains k) with
  | nil => simp only [he, stored, reduceCtorEq] at blocked
  | cons k rest =>
    simp only [he, ObligationStatus.blocked.injEq, true_and] at blocked
    subst dead
    refine ⟨List.cons_ne_nil _ _, fun i => ?_⟩
    rw [← he, List.mem_filter, List.contains_iff_mem]

/-- **Invalidation Completeness (`edited_dependency_always_reopened`):**
Whenever a `.discharged` outline has a direct OR transitive recorded dependency `k ∈ cone` that
appears in `editedIds`, `reopenOutline editedIds o` unconditionally blocks it (`isBlocked = true`,
`needsReproof = true`, `isDischarged = false`) while preserving its stored cone. -/
theorem edited_dependency_always_reopened
    (editedIds : List Nat) (o : RefineOutline) (budget : Nat) (frame : UmemView)
    (cone : List Nat) (k : Nat)
    (hStat : o.status = .discharged budget frame cone)
    (hkCone : k ∈ cone) (hkEd : k ∈ editedIds) :
    (reopenOutline editedIds o).status.isBlocked = true ∧
    (reopenOutline editedIds o).status.needsReproof = true ∧
    (reopenOutline editedIds o).status.isDischarged = false := by
  obtain ⟨dead, hBlk, _, _, _⟩ :=
    reopenOutline_blocked_exact editedIds o budget frame cone k hStat hkCone hkEd
  rw [hBlk]
  exact ⟨rfl, rfl, rfl⟩

/-- **Exact Dead-Support Attribution (`readOutline_blocked_exact` — counterpart of `Obend.Slot.read_blocked_exact`):**
When an outline reads as `.blocked dead` against `editedIds`, `dead` is non-empty and names EVERY
dependency `k ∈ cone ∩ editedIds` and nothing else. -/
theorem readOutline_blocked_exact
    (editedIds : List Nat) (o : RefineOutline) (budget : Nat) (frame : UmemView)
    (cone dead : List Nat)
    (hStat : o.status = .discharged budget frame cone)
    (hBlocked : readOutlineAgainstEdit editedIds o = .blocked dead) :
    dead ≠ [] ∧ ∀ k, k ∈ dead ↔ k ∈ cone ∧ k ∈ editedIds := by
  simp only [readOutlineAgainstEdit, reopenOutline, reopenBySet, Std.TreeSet.contains_ofList] at hBlocked
  rw [hStat] at hBlocked
  dsimp only at hBlocked
  cases hFilt : cone.filter (fun k => editedIds.contains k) with
  | nil => simp only [hFilt, hStat, reduceCtorEq] at hBlocked
  | cons d ds =>
    rw [hFilt] at hBlocked
    injection hBlocked with hEq
    subst hEq
    refine ⟨List.cons_ne_nil d ds, ?_⟩
    intro k
    rw [← hFilt, List.mem_filter, List.contains_iff_mem]

/-- Read a cached slot in priority order. The judge fixes the interface. Only
a stored discharge whose entire cone is live may be reused. No VC is evaluated. -/
@[expose] def resolveOutlineSlot (judge : RefineOutline → Bool) (editedIds : List Nat)
    (order : ProofTelescope) : Option RefineOutline :=
  order.find? fun o => judge o && o.status.isDischarged &&
    coneDisjoint o.status.recordedCone editedIds

theorem resolveOutlineSlot_sound (env₁ env₂ : SpecEnv) (judge : RefineOutline → Bool)
    (edits : List Nat) (order : ProofTelescope) (chosen : RefineOutline)
    (valid : TelescopeDischargedValid env₁ order)
    (agree : ∀ k, k ∉ edits → env₁ k = env₂ k)
    (selected : resolveOutlineSlot judge edits order = some chosen) :
    chosen ∈ order ∧ judge chosen = true ∧ chosen.status.isDischarged = true ∧
      coneDisjoint chosen.status.recordedCone edits = true ∧ OutlineEntailsIn env₂ chosen := by
  unfold resolveOutlineSlot at selected
  have hm := List.mem_of_find?_eq_some selected
  have hp := List.find?_some selected
  simp only [Bool.and_eq_true] at hp
  refine ⟨hm, hp.1.1, hp.1.2, hp.2, ?_⟩
  cases hs : chosen.status with
  | discharged b f c =>
    rw [hs] at hp
    exact (outlineCertificate_frame env₁ env₂ edits b chosen f c
      agree (valid chosen hm b f c hs).1 hp.2).2
  | openHole | blocked => rw [hs] at hp; cases hp.1.2

/-- Subsequent edits add, and never forget, the outstanding supports. -/
theorem reopenOutline_blocked_again (o : RefineOutline) (b : Nat) (f : UmemView)
    (cone old edits : List Nat) (hs : o.status = .blocked b f cone old) (k : Nat) :
    k ∈ (reopenOutline edits o).status.deadSupports ↔
      k ∈ cone ∧ (k ∈ old ∨ k ∈ edits) := by
  simp [reopenOutline, reopenBySet, hs, ObligationStatus.deadSupports]


/-- Disjoint overrides keep the exact proof-filled outline, including its
witness identity, and the proof remains valid under the new environment. -/
theorem mixin_override_preserves_semantic_hole_proof
    (env : SpecEnv) (o : RefineOutline) (p : SemanticOutlineProof env o) (M : SpecMixinLayer)
    (h : coneDisjoint (fillHoleWithProof env o p).status.recordedCone M.allModifiedIds = true) :
    let filled := fillHoleWithProof env o p
    filled ∈ reopenAffectedObligations M.allModifiedIds [filled] ∧
    OutlineEntailsIn (applySpecMixinLayer env M) filled ∧
    filled.proofSource = .provedBySemanticWitness p.holeName p.witnessDigest := by
  let filled := fillHoleWithProof env o p
  let cone := ((targetProjection p.budget o).evalWithLog env).2
  have stat : filled.status = .discharged p.budget .hole cone := rfl
  obtain ⟨valid, keep⟩ := mixin_override_preserves_disjoint_cones env M [filled]
    (fillHoleWithProof_sound env o p).2
  have kept := keep filled (.head _) p.budget .hole cone stat h
  exact ⟨kept, (valid filled kept p.budget .hole cone stat).2, rfl⟩

end Aurora.Lithium.ObligationCone

end
