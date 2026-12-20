module
public import Std.Data.TreeSet.Lemmas
public import Aurora.Lithium.Judges
public import Aurora.Core.DependentTyping.Checker
public import Aurora.Lithium.ZkBook.Rooted
public import Aurora.Proof.MBP
public import Aurora.Core.ArenaDecoder.Budget
public import Aurora.Core.ArenaDecoder.Fields

/-! Immutable tactic replay. The public input is the arena occurrence.
A submitted certificate cannot choose its own statement or domain. -/
public section
namespace Aurora.Surface
open Aurora.Core Aurora.Core.ABT Aurora.Core.Judge Aurora.Core.ArenaDecoder
open Aurora.Lithium Aurora.Proof.MBP

/-- Row-major matrices in Boolean lexicographic order. Unary layers have
two matrices and paired layers have four. Width is the left vector length. -/
abbrev LayerWire := Nat × Option Nat × List Int
abbrev ProgramWire := List Int × List LayerWire × List Int

@[expose] def decodeProgram (n : Nat) (p : ProgramWire) :
    Option (MBP Int n p.1.length) := do
  let w := p.1.length
  guard (0 < w && p.2.2.length == w)
  let layers ← p.2.1.mapM fun (i,k,entries) => do
    let entries := entries.toArray
    let mat := fun (t : Nat) (r c : Fin w) => entries[(t*w+r.val)*w+c.val]?.getD 0
    if hi : i < n then
      match k with
      | none =>
        guard (entries.size == 2*w*w)
        return Layer.unary ⟨i,hi⟩ (fun b => mat b.toNat)
      | some j =>
        guard (entries.size == 4*w*w)
        if hj : j < n then
          return Layer.pair ⟨i,hi⟩ ⟨j,hj⟩ (fun a b => mat (2*a.toNat + b.toNat))
        else none
    else none
  return ⟨p.1.get, layers, fun i => p.2.2[i.val]?.getD 0⟩

@[expose] def cube : (n : Nat) → ((Fin n → Bool) → Bool) → Bool
  | 0, f => f emptyFinVec
  | n+1, f => cube n (fun xs => f (consFin false xs)) &&
      cube n (fun xs => f (consFin true xs))

theorem cube_sound (n : Nat) (f : (Fin n → Bool) → Bool) (ok : cube n f = true) :
    ∀ x, f x = true := by
  induction n with
  | zero =>
    intro x
    have e : x = emptyFinVec := funext (fun i => Fin.elim0 i)
    rw [e]; exact ok
  | succ n ih =>
    rw [cube, Bool.and_eq_true] at ok
    intro x
    rw [← consFin_eta x]
    cases headFin x
    · exact ih _ ok.1 _
    · exact ih _ ok.2 _

@[expose] def mbpEquivalent (n : Nat) (p q : ProgramWire) : Prop :=
  ∃ a b, decodeProgram n p = some a ∧ decodeProgram n q = some b ∧
    a.IsReadOnce ∧ b.IsReadOnce ∧
    (∀ x, evalBool intRingModel a x = evalBool intRingModel b x) ∧
    ∀ z, evalMleFast intRingModel a z = evalMleFast intRingModel b z

@[expose] def mbpWork (p : ProgramWire) : Nat :=
  (1 + p.2.1.length) * p.1.length * p.1.length

/-- Exhaustive replay is deliberately budgeted before computing 2^n. -/
@[expose] def mbp_equiv (fuel n : Nat) (p q : ProgramWire) : Bool :=
  if n > fuel.log2 then false else
  if 2^n * (1 + mbpWork p + mbpWork q) > fuel then false else
  match decodeProgram n p, decodeProgram n q with
  | some a, some b =>
    vecNodupB (layersVars a.layers) && vecNodupB (layersVars b.layers) &&
      cube n (fun x => decide (evalMleFast intRingModel a (intRingModel.ofBoolVec x) =
        evalMleFast intRingModel b (intRingModel.ofBoolVec x)))
  | _, _ => false

theorem mbp_equiv_sound (fuel n : Nat) (p q : ProgramWire)
    (ok : mbp_equiv fuel n p q = true) : mbpEquivalent n p q := by
  unfold mbp_equiv at ok
  split at ok
  · cases ok
  split at ok
  · cases ok
  split at ok
  · rename_i a b ha hb
    simp only [Bool.and_eq_true] at ok
    have ra := vecNodup_of_vecNodupB ok.1.1
    have rb := vecNodup_of_vecNodupB ok.1.2
    have e : evalBool intRingModel a = evalBool intRingModel b :=
      funext fun x => by
        have point := of_decide_eq_true (cube_sound _ _ ok.2 x)
        rw [mbp_evalMleFast_eq_mle _ _ ra, mbp_evalMleFast_eq_mle _ _ rb,
          mle_agrees_on_bool, mle_agrees_on_bool] at point
        exact point
    refine ⟨a,b,ha,hb,ra,rb,congrFun e,fun z => ?_⟩
    rw [mbp_evalMleFast_eq_mle _ _ ra, mbp_evalMleFast_eq_mle _ _ rb, e]
  · cases ok

/-- Postfix ground terms, with exact arities. The stack keeps the most
recent child first. Every subtree has exactly one consumer. -/
abbrev GroundWire := List (Nat × Nat)

@[expose] def ground (w : GroundWire) : Option GroundTerm := do
  let stack ← w.foldlM (fun (s : List GroundTerm) (tag,n) => do
    let (xs,ys) := s.splitAt n
    guard (xs.length == n)
    return GroundTerm.sym tag xs.reverse :: ys) []
  let [t] := stack | none
  return t

abbrev LratWire := Nat × List (List (Nat × Bool))
abbrev FarkasWire := Nat × List (List Int × Int)
abbrev RingWire := Nat × List Poly × Poly
abbrev CcWire := Nat × List (GroundWire × GroundWire) × GroundWire × GroundWire
abbrev GoalWire := LratWire ⊕ FarkasWire ⊕ RingWire ⊕ CcWire ⊕ (Nat × ProgramWire × ProgramWire)

inductive DomainGoal where
  | bv_lrat (claim : LratClaim)
  | omega_farkas (claim : FarkasClaim)
  | ring_grobner (claim : GrobnerClaim)
  | eqsat_cc (claim : CcClaim)
  | mbp_equiv (n : Nat) (p q : ProgramWire)
  deriving DecidableEq

@[expose] def decodeDomain : GoalWire → Option DomainGoal
  | .inl (i,xs) => some (.bv_lrat ⟨i,xs.map (fun row => row.map (fun (v,b) => ⟨v,b⟩))⟩)
  | .inr (.inl (i,xs)) => some (.omega_farkas ⟨i,xs.map (fun (cs,r) => ⟨cs,r⟩)⟩)
  | .inr (.inr (.inl (i,gs,t))) => some (.ring_grobner ⟨i,gs,t⟩)
  | .inr (.inr (.inr (.inl (i,hs,x,y)))) => do
    let pairs ← hs.mapM fun (a,b) => do return (← ground a, ← ground b)
    return .eqsat_cc ⟨i,pairs,← ground x,← ground y⟩
  | .inr (.inr (.inr (.inr (n,p,q)))) => some (.mbp_equiv n p q)

@[expose] def decodeGoal (a : HomoiconicArena) (h : CamHandle) (fuel : Nat) :
    Option DomainGoal := do
  let tree ← readOccurrenceBounded a h.toNat fuel
  decodeDomain (← unpack tree)

@[expose] def DomainGoal.Holds : DomainGoal → Prop
  | .bv_lrat c => lratRupJudgeSpec.Meaning c
  | .omega_farkas c => farkasJudgeSpec.Meaning c
  | .ring_grobner c => grobnerIdealJudgeSpec.Meaning c
  | .eqsat_cc c => ccEqSatJudgeSpec.Meaning c
  | .mbp_equiv n p q => mbpEquivalent n p q

@[expose] def payloadGoal : CertCutPayload → DomainGoal
  | .lrat c _ => .bv_lrat c
  | .farkas c _ => .omega_farkas c
  | .grobner c _ => .ring_grobner c
  | .cc c _ => .eqsat_cc c

/-- MBP replay needs no witness beyond the two stored schedules. -/
inductive Evidence where
  | judge (payload : CertCutPayload)
  | enumerate

structure TacCertCut where
  goalHandle : CamHandle
  cert : Evidence

inductive TacRefusal where
  | stuckOnSealed (ids : List Nat)
  | rewriteNoOccurrence
  | stepCeilingExceeded
  | goalHandleMismatch
  | invalidCertificate
  | malformed
  | typeMismatch
  deriving DecidableEq, Repr

@[expose] def replayCut (fuel : Nat) (g : DomainGoal) : Evidence → Bool
  | .judge p => decide (payloadGoal p = g) && checkCertCutPayload .kernelOnly fuel p
  | .enumerate =>
    match g with
    | .mbp_equiv n p q => mbp_equiv fuel n p q
    | _ => false

theorem replayCut_sound (fuel : Nat) (g : DomainGoal) (e : Evidence)
    (ok : replayCut fuel g e = true) : g.Holds := by
  cases e with
  | judge p =>
    simp only [replayCut, Bool.and_eq_true, decide_eq_true_eq] at ok
    rw [← ok.1]
    have h := checkCertCutPayload_sound _ _ _ ok.2
    cases p <;> exact @h
  | enumerate =>
    cases g <;> first | exact mbp_equiv_sound _ _ _ _ ok | cases ok

@[expose] def checkGoalBoundCertCut (a : HomoiconicArena) (goal : CamHandle)
    (fuel : Nat) (cut : TacCertCut) : Except TacRefusal Unit :=
  if cut.goalHandle = goal then
    match decodeGoal a goal fuel with
    | none => if goal.toNat < a.nodes.size && !fitsBudget a goal.toNat fuel then
        .error .stepCeilingExceeded else .error .malformed
    | some g => if replayCut fuel g cut.cert then .ok () else .error .invalidCertificate
  else .error .goalHandleMismatch

theorem goalBoundCertCut_sound (a : HomoiconicArena) (goal : CamHandle)
    (fuel : Nat) (cut : TacCertCut) (ok : checkGoalBoundCertCut a goal fuel cut = .ok ()) :
    cut.goalHandle = goal ∧ ∃ g, decodeGoal a goal fuel = some g ∧ g.Holds := by
  unfold checkGoalBoundCertCut at ok
  split at ok
  · rename_i same
    split at ok
    · split at ok <;> cases ok
    · rename_i g eq
      split at ok
      · rename_i valid
        exact ⟨same,g,eq,replayCut_sound _ _ _ valid⟩
      · cases ok
  · cases ok

theorem transplanted_cert_on_wrong_goalHandle_rejected (a : HomoiconicArena)
    (goal : CamHandle) (fuel : Nat) (cut : TacCertCut) (ne : cut.goalHandle ≠ goal) :
    checkGoalBoundCertCut a goal fuel cut = .error .goalHandleMismatch := by
  rw [checkGoalBoundCertCut, ite_eq_right ne]


open Aurora.Core.DependentTyping

structure TacContext where
  arena : HomoiconicArena
  globals : Aurora.Core.ABT.GlobalEnv
  phase : UnfoldSet
  locals : DepCtx
  mode : AuroraMode
  stratum : Stratum

/-- Only entries actually used to build the successful derivation.
Failed candidates and skipped simplification lemmas are excluded. -/
abbrev UsedEntries := List CamHandle

structure RewriteAt where
  equality : CamHandle
  motive : CamHandle

inductive Tac where
  | assumption (candidates : List CamHandle)
  | rw (proof : CamHandle) (rule : RewriteAt)
  | simp (proof : CamHandle) (rules : List RewriteAt)
  | ind_cases (scrutinee motive yes no : CamHandle)
  | reflect (cut : TacCertCut)

inductive TacProof where
  | term (arena : HomoiconicArena) (proof : CamHandle)
  | cut (node : TacCertCut)

namespace TacContext

/- Accumulate each blocked symbol once, without repeatedly appending
the dependency lists of deep subterms. -/
mutual
  @[expose] def collectBlocked (u : UnfoldSet) (acc : Std.TreeSet Nat) : ABT → Std.TreeSet Nat
    | .bvar _ => acc
    | .node op kids =>
      match op with
      | .Const s => if s.isSealed && !u s.id then acc.insert s.id else acc
      | _ => blockedKids u acc kids
  @[expose] def blockedKids (u : UnfoldSet) (acc : Std.TreeSet Nat) :
      {ks : List Nat} → ScopedKids ks → Std.TreeSet Nat
    | _, .nil => acc
    | _, .cons _ t ts => blockedKids u (collectBlocked u acc t) ts
end

@[expose] def blocked (u : UnfoldSet) (t : ABT) : List Nat :=
  (collectBlocked u ∅ t).toList

@[expose] def failure (c : TacContext) (t : ABT) (reason : TacRefusal) : TacRefusal :=
  if (summaryOf t).sealSym then
    match blocked c.phase t with
    | [] => reason
    | ids => .stuckOnSealed ids
  else reason

@[expose] def read (c : TacContext) (fuel : Nat) (h : CamHandle) : Except TacRefusal ABT := do
  if h.toNat ≥ c.arena.nodes.size then throw .malformed
  unless fitsBudget c.arena h.toNat fuel do throw .stepCeilingExceeded
  let some t := c.arena.uninternABT fuel h | throw .malformed
  return t

@[expose] def synth (c : TacContext) (fuel : Nat) (t : ABT) : Except TacRefusal ABT :=
  match inferCore c.globals c.phase fuel c.locals c.stratum c.mode fuel t with
  | some (ty,_) => .ok ty
  | none => .error (c.failure t .typeMismatch)

/-- Rewrite a proof using an explicit one-hole family. Both substitutions
are capture-avoiding. A constant motive never counts as an occurrence. -/
@[expose] def transport (c : TacContext) (fuel : Nat) (proof ty : ABT)
    (rule : RewriteAt) : Except TacRefusal (ABT × ABT) := do
  let eq ← c.read fuel rule.equality
  let motive ← c.read fuel rule.motive
  let some (t,_) := inferCore c.globals c.phase fuel c.locals .zero c.mode fuel eq
    | throw (c.failure eq .typeMismatch)
  let .node .Hom (.cons 0 _ (.cons 0 u (.cons 0 v .nil))) := t
    | throw (c.failure t .typeMismatch)
  let before := substAt 0 u motive
  let after := substAt 0 v motive
  if before == after || !convCheckABT c.globals c.phase fuel ty before then
    throw (c.failure ty .rewriteNoOccurrence)
  return (mkEqElim eq motive proof, after)

/-- One ordered pass. Debit a step even for an inapplicable lemma. -/
@[expose] def simplify (c : TacContext) : Nat → List RewriteAt → ABT → ABT → UsedEntries →
    Except TacRefusal (ABT × UsedEntries)
  | _, [], p, _, used => .ok (p,used.reverse)
  | 0, _ :: _, _, _, _ => .error .stepCeilingExceeded
  | k+1, r :: rs, p, ty, used =>
    match c.transport (k+1) p ty r with
    | .ok (q,u) => c.simplify k rs q u (r.motive :: r.equality :: used)
    | .error .rewriteNoOccurrence => c.simplify k rs p ty used
    | .error e => .error e

@[expose] def assumeOne (c : TacContext) (goal : ABT) : Nat → List CamHandle →
    Except TacRefusal (ABT × UsedEntries)
  | _, [] => .error (c.failure goal .typeMismatch)
  | 0, _ :: _ => .error .stepCeilingExceeded
  | k+1, h :: hs => do
    let t ← c.read (k+1) h
    if (checkCore c.globals c.phase (k+1) c.locals c.stratum c.mode (k+1) t goal).isSome then
      return (t,[h])
    c.assumeOne goal k hs

@[expose] def build (c : TacContext) (fuel : Nat) (goal : ABT) :
    Tac → Except TacRefusal (ABT × UsedEntries)
  | .assumption hs => c.assumeOne goal fuel hs
  | .rw h r => do
    let p ← c.read fuel h
    let (q,_) ← c.transport fuel p (← c.synth fuel p) r
    return (q,[h,r.equality,r.motive])
  | .simp h rs => do
    let p ← c.read fuel h
    c.simplify fuel rs p (← c.synth fuel p) [h]
  | .ind_cases s m y n => do
    let p := mkBoolElim .pos (← c.read fuel s) (← c.read fuel m)
      (← c.read fuel y) (← c.read fuel n)
    return (p,[s,m,y,n])
  | .reflect _ => .error .malformed

/-- First use order, indexed by collision-resolved CAM slots. -/
@[expose] def support (xs : UsedEntries) : UsedEntries :=
  let (_,rev) := xs.foldl (fun (seen,acc) h =>
    if seen.contains h.toNat then (seen,acc)
    else (seen.insert h.toNat,h :: acc)) ((∅ : Std.TreeSet Nat),([] : UsedEntries))
  rev.reverse

/-- Invariant of the stable set projection. The tree indexes exactly the
already emitted handles, including repeated uses in different roles. -/
private theorem support_loop (xs : UsedEntries) (seen : Std.TreeSet Nat) (acc : UsedEntries)
    (inv : ∀ h : CamHandle, h.toNat ∈ seen ↔ h ∈ acc) (uniq : acc.Nodup) :
    let out := xs.foldl (fun (s,a) h =>
      if s.contains h.toNat then (s,a)
      else (s.insert h.toNat,h :: a)) (seen,acc)
    out.2.Nodup ∧ ∀ h, h ∈ out.2 ↔ h ∈ xs ∨ h ∈ acc := by
  induction xs generalizing seen acc with
  | nil => simpa only [List.foldl_nil,List.not_mem_nil,false_or] using
      (show acc.Nodup ∧ ∀ h, h ∈ acc ↔ h ∈ acc from ⟨uniq,fun _ => Iff.rfl⟩)
  | cons x xs ih =>
    rw [List.foldl_cons]
    dsimp only at ih ⊢
    by_cases found : x.toNat ∈ seen
    · rw [ite_eq_left (show seen.contains x.toNat = true from found)]
      obtain ⟨nd,e⟩ := ih seen acc inv uniq
      refine ⟨nd,fun h => ?_⟩
      rw [e,List.mem_cons]
      exact ⟨fun y => y.imp_left Or.inr,fun y => y.elim
        (fun z => z.elim (fun hx => Or.inr (hx.symm ▸ (inv x).mp found)) Or.inl) Or.inr⟩
    · rw [ite_eq_right (show seen.contains x.toNat ≠ true from found)]
      have next : ∀ h : CamHandle, h.toNat ∈ seen.insert x.toNat ↔ h ∈ x :: acc := by
        intro h
        rw [Std.TreeSet.mem_insert, Std.LawfulEqOrd.compare_eq_iff_eq, List.mem_cons, inv]
        have eq : x.toNat = h.toNat ↔ h = x :=
          ⟨fun e => CamHandle.ext (UInt32.toNat_inj.mp e.symm), fun e => e ▸ rfl⟩
        rw [eq]
      obtain ⟨nd,e⟩ := ih _ _ next (List.nodup_cons.mpr ⟨fun h => found ((inv x).mpr h),uniq⟩)
      refine ⟨nd,fun h => ?_⟩
      rw [e,List.mem_cons,List.mem_cons,or_assoc,or_left_comm]

theorem support_exact (xs : UsedEntries) :
    (support xs).Nodup ∧ ∀ h, h ∈ support xs ↔ h ∈ xs := by
  have h := support_loop xs ∅ [] (by intro x; simp) .nil
  unfold support
  refine ⟨(List.reverse_perm _).nodup_iff.mpr h.1,?_⟩
  simpa only [List.mem_reverse,List.not_mem_nil,or_false] using h.2

theorem synth_sound (ctx : TacContext) (fuel : Nat) (t ty : ABT)
    (ok : ctx.synth fuel t = .ok ty) :
    ∃ γ, HasType ctx.globals ctx.phase ctx.locals ctx.stratum ctx.mode γ t ty := by
  unfold synth at ok
  split at ok
  · rename_i ty' γ h
    cases ok
    exact ⟨γ,inferCore_sound fuel h⟩
  · cases ok

/-- Check the term read back from the resulting immutable arena. -/
@[expose] def finish (c : TacContext) (fuel : Nat) (goal proof : ABT) (used : UsedEntries) :
    Except TacRefusal (TacProof × UsedEntries) :=
  match c.arena.internABT? proof with
  | none => .error .stepCeilingExceeded
  | some (out,h) =>
    match out.uninternABT fuel h with
    | none => .error .stepCeilingExceeded
    | some t =>
      match checkCore c.globals c.phase fuel c.locals c.stratum c.mode fuel t goal with
      | none => .error (c.failure goal (c.failure t .typeMismatch))
      | some _ => .ok (.term out h, support used)

theorem finish_sound (c : TacContext) (fuel : Nat) (goal p : ABT) (used : UsedEntries)
    (out : HomoiconicArena) (h : CamHandle) (entries : UsedEntries)
    (ok : c.finish fuel goal p used = .ok (.term out h,entries)) :
    ∃ t γ, out.uninternABT fuel h = some t ∧
      HasType c.globals c.phase c.locals c.stratum c.mode γ t goal := by
  unfold finish at ok
  split at ok
  · cases ok
  split at ok
  · cases ok
  rename_i t readback
  split at ok
  · cases ok
  rename_i γ typed
  cases ok
  exact ⟨t,γ,readback,checkCore_sound fuel typed⟩

end TacContext

@[expose] def tacCheck (c : TacContext) (goal : CamHandle) (fuel : Nat) (tac : Tac) :
    Except TacRefusal (TacProof × UsedEntries) :=
  if fuel = 0 then .error .stepCeilingExceeded else
  match tac with
  | .reflect node =>
    match checkGoalBoundCertCut c.arena goal fuel node with
    | .error e => .error e
    | .ok () => .ok (.cut node,[])
  | _ =>
    match c.read fuel goal with
    | .error e => .error e
    | .ok target =>
      match c.build fuel target tac with
      | .error e => .error e
      | .ok (proof,used) => c.finish fuel target proof used

/-- Each successful answer is justified at the caller's own handle.
Structural terms are re-read from the returned arena and checked in the
original context. Reflective proofs entail the full decoded statement. -/
@[expose] def TacProof.ValidAt (c : TacContext) (goal : CamHandle) (fuel : Nat) :
    TacProof → Prop
  | .term out h => ∃ target t γ, c.read fuel goal = .ok target ∧
      out.uninternABT fuel h = some t ∧
      HasType c.globals c.phase c.locals c.stratum c.mode γ t target
  | .cut node => node.goalHandle = goal ∧
      ∃ g, decodeGoal c.arena goal fuel = some g ∧ g.Holds

theorem tacCheck_sound (c : TacContext) (goal : CamHandle) (fuel : Nat) (tac : Tac)
    (result : TacProof) (entries : UsedEntries)
    (ok : tacCheck c goal fuel tac = .ok (result,entries)) :
    TacProof.ValidAt c goal fuel result := by
  unfold tacCheck at ok
  split at ok
  · cases ok
  · split at ok
    · split at ok
      · cases ok
      · rename_i eq
        cases ok
        exact goalBoundCertCut_sound _ _ _ _ eq
    · split at ok
      · cases ok
      rename_i target hr
      split at ok
      · cases ok
      cases result with
      | term out h =>
        obtain ⟨t,γ,read,typed⟩ := TacContext.finish_sound _ _ _ _ _ _ _ _ ok
        exact ⟨target,t,γ,hr,read,typed⟩
      | cut node =>
        unfold TacContext.finish at ok
        repeat first | split at ok | cases ok

/-- The inferred type is returned only after check mode replays the
generated proof at that very type. -/
@[expose] def tacSynth (c : TacContext) (proof : CamHandle) (fuel : Nat)
    (rules : List RewriteAt) : Except TacRefusal (ABT × TacProof × UsedEntries) := do
  let p ← c.read fuel proof
  let (q,used) ← c.simplify fuel rules p (← c.synth fuel p) [proof]
  let ty ← c.synth fuel q
  return (ty,← c.finish fuel ty q used)

/-- Rooted replay fixes the complete public cut table entry. Surface
clients additionally require its statement to decode at the goal slot. -/
@[expose] def checkRootedAt (g : RootedGoal) (goal : CamHandle)
    (b : RootedZkAuroraBundle) (node : TacCertCut) : Bool :=
  match node.cert with
  | .enumerate => false
  | .judge payload =>
    decide (payload = b.payload) && checkRooted g b &&
      (checkGoalBoundCertCut g.arena goal g.fuel node).toOption.isSome

theorem checkRootedAt_sound (g : RootedGoal) (goal : CamHandle) (b : RootedZkAuroraBundle)
    (node : TacCertCut) (sem : GroundTerm → Prop) (sound : RootedRulesSound g sem)
    (ok : checkRootedAt g goal b node = true) :
    RootedMeaning g b sem ∧ node.cert = .judge b.payload ∧ node.goalHandle = goal ∧
      ∃ claim, decodeGoal g.arena goal g.fuel = some claim ∧ claim.Holds := by
  unfold checkRootedAt at ok
  split at ok
  · cases ok
  rename_i payload eq
  simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
  refine ⟨checkRooted_sound g b sem sound ok.1.2,eq.trans (congrArg _ ok.1.1),?_⟩
  cases h : checkGoalBoundCertCut g.arena goal g.fuel node with
  | error e => rw [h] at ok; cases ok.2
  | ok u => exact goalBoundCertCut_sound _ _ _ _ h

/-- Only a reflective tactic result can serve as the rooted packet cut. -/
@[expose] def replayRootedTactic (g : RootedGoal) (goal : CamHandle)
    (b : RootedZkAuroraBundle) (cut : TacCertCut) : Bool :=
  let ctx : TacContext := ⟨g.arena,fun _ => none,fun _ => false,[],.M0,.zero⟩
  match tacCheck ctx goal g.fuel (.reflect cut) with
  | .ok (.cut node,_) => checkRootedAt g goal b node
  | _ => false

/-- Differential replay over two different handles with identical claim
IDs. Retargeting the header must also fail the full decoded claim check. -/
@[expose] def cutReplayChecks : Bool := Id.run do
  let ring := fun c : GrobnerClaim =>
    pack (α := GoalWire) (.inr (.inr (.inl (c.claimId,c.gens,c.target))))
  let some (a,h) := HomoiconicArena.empty.internAnnotatedNode (ring sampleGrobnerClaim).val
    | return false
  let some (b,k) := a.internAnnotatedNode (ring changedGrobner).val | return false
  let cut : TacCertCut := ⟨h,.judge (.grobner sampleGrobnerClaim sampleGrobnerCert)⟩
  let ctx : TacContext := ⟨b,fun _ => none,fun _ => false,[],.M0,.one⟩
  let .ok (.cut _,[]) := tacCheck ctx h 4096 (.reflect cut) | return false
  let .error .goalHandleMismatch := tacCheck ctx k 4096 (.reflect cut) | return false
  let .error .invalidCertificate := tacCheck ctx k 4096 (.reflect {cut with goalHandle := k})
    | return false
  let p : ProgramWire := ([1],[(0,none,[2,3]),(1,none,[5,7])],[1])
  let q : ProgramWire := ([1],[(0,some 1,[10,14,15,21])],[1])
  let wire : GoalWire := .inr (.inr (.inr (.inr (2,p,q))))
  let some (a',j) := b.internAnnotatedNode (pack wire).val | return false
  let .ok _ := tacCheck {ctx with arena := a'} j 4096 (.reflect ⟨j,.enumerate⟩)
    | return false
  return !mbp_equiv 4096 2 p ([1],[(0,some 1,[10,14,15,20])],[1]) &&
    !mbp_equiv 1 2 p q

/-- Branch construction, skipping an inapplicable simplifier and exact
support of the successful assumption, including a failed candidate. -/
@[expose] def structuralReplayChecks : Bool := Id.run do
  let (a,t) := HomoiconicArena.empty.internABT (mkBool true)
  let (b,f) := a.internABT (mkBool false)
  let (d,ty) := b.internABT mkBoolTy
  let (e,refl) := d.internABT (mkRefl mkBoolTy (mkBool true))
  let ctx : TacContext := ⟨e,fun _ => none,fun _ => false,[],.M0,.one⟩
  let .ok (.term _ _,[used]) := tacCheck ctx ty 32 (.assumption [refl,t,f]) | return false
  let .ok (.term _ _,_) := tacCheck ctx ty 32 (.ind_cases t ty t f) | return false
  let .ok (.term _ _,[only]) := tacCheck ctx ty 32 (.simp t [⟨refl,ty⟩]) | return false
  let .error .rewriteNoOccurrence := tacCheck ctx ty 32 (.rw t ⟨refl,ty⟩) | return false
  let .error .stepCeilingExceeded := tacCheck ctx ty 0 (.assumption [t]) | return false
  let (a₁,sealedTy) := e.internABT (.node (.Const ⟨17,true,.M0⟩) .nil)
  let closed := {ctx with arena := a₁, globals := fun | 17 => some (mkBoolTy,true) | _ => none}
  let .error (.stuckOnSealed [17]) := tacCheck closed sealedTy 32 (.assumption [t])
    | return false
  let .ok _ := tacCheck {closed with phase := (· == 17)} sealedTy 32 (.assumption [t])
    | return false
  let lhs := mkPrimBin .add (mkPrimLit 1) (mkPrimLit 0)
  let (a₂,eq) := a₁.internABT (mkCertRing64 lhs (mkPrimLit 1))
  let (a₃,motive) := a₂.internABT (mkEq mkWord64Ty lhs (.bvar 0))
  let (a₄,proof) := a₃.internABT (mkRefl mkWord64Ty lhs)
  let (a₅,target) := a₄.internABT (mkEq mkWord64Ty lhs (mkPrimLit 1))
  let .ok (.term _ _,entries) := tacCheck {ctx with arena := a₅} target 64
    (.rw proof ⟨eq,motive⟩) | return false
  return decide (used = t ∧ only = t ∧ entries = [proof,eq,motive])



/-- Reflection accepts exactly when replay succeeds on the decoded input.
In particular the checker cannot satisfy soundness by refusing every cut. -/
theorem tacCheck_reflect_iff (ctx : TacContext) (goal : CamHandle) (fuel : Nat)
    (node : TacCertCut) :
    tacCheck ctx goal fuel (.reflect node) = .ok (.cut node,[]) ↔
      fuel ≠ 0 ∧ node.goalHandle = goal ∧
        ∃ g, decodeGoal ctx.arena goal fuel = some g ∧ replayCut fuel g node.cert = true := by
  constructor
  · unfold tacCheck
    split
    · intro e; cases e
    rename_i pos
    intro ok
    refine ⟨pos,?_⟩
    have accepted : checkGoalBoundCertCut ctx.arena goal fuel node = .ok () := by
      cases h : checkGoalBoundCertCut ctx.arena goal fuel node with
      | ok => rfl
      | error => simp only [h] at ok; cases ok
    unfold checkGoalBoundCertCut at accepted
    split at accepted
    · rename_i same
      split at accepted
      · split at accepted <;> cases accepted
      · rename_i g dec
        split at accepted
        · exact ⟨same,g,dec,‹_›⟩
        · cases accepted
    · cases accepted
  · rintro ⟨pos,same,g,dec,replayed⟩
    simp only [tacCheck, pos, ↓reduceIte, checkGoalBoundCertCut, same, dec, replayed]

theorem TacContext.read_iff (ctx : TacContext) (fuel : Nat) (h : CamHandle) (t : ABT) :
    ctx.read fuel h = .ok t ↔ h.toNat < ctx.arena.nodes.size ∧
      fitsBudget ctx.arena h.toNat fuel = true ∧ ctx.arena.uninternABT fuel h = some t := by
  unfold TacContext.read
  by_cases bound : h.toNat ≥ ctx.arena.nodes.size
  · simp only [bound,↓reduceIte,Nat.not_lt_of_ge bound,false_and]
    exact ⟨(fun e => by cases e),False.elim⟩
  have lt := Nat.lt_of_not_ge bound
  cases fit : fitsBudget ctx.arena h.toNat fuel <;>
    cases read : ctx.arena.uninternABT fuel h <;>
    simp [bound,lt,Except.bind,Bind.bind,Except.pure,pure]

end Aurora.Surface
