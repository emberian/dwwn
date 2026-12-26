module
public import Aurora.OS.Evolution.TelescopeAndSchemaLens
public import Aurora.OS.Kernel.CapSpace
public import Aurora.OS.SchedCtx
public import Aurora.Core.SpatialHeap
public import Aurora.OS.Kernel.Ratchet
public import Aurora.OS.Blender.SceneAndAffordance

/-! Ordered inheritance and governance over the same sparse IDs used by refinement.
A specification dependency contributes one ordered parent edge. -/
public section
namespace Aurora.Lithium.ObligationCone
open Aurora.Core Aurora.Core.Umem Aurora.OS

inductive C4Conflict where
  | unstratified (id : Nat)
  | incompatibleSuffix (id : Nat) (left right : List Nat)
  | precedence (id : Nat) (blocked : List (List Nat))
  | grade (id : Nat)
  deriving Repr, DecidableEq

abbrev Orders := Std.TreeMap Nat (List Nat)

namespace C4
/-- Reuse the OS merge, but exploit the checked topological presentation
to compute every row once and identify the offending node on failure. -/
@[expose] def step (suffixNode : Nat → Bool) (m : Orders) (d : SpecDef) :
    Except C4Conflict Orders := do
  if m.contains d.id || !d.parentDeps.all m.contains then throw (.unstratified d.id)
  let graph : Evolution.C4Graph := ⟨fun _ => d.parentDeps, suffixNode⟩
  let inputs := d.parentDeps.map fun p => m[p]?
  match Evolution.C4.assemble graph d.id inputs with
  | some row => return m.insert d.id row
  | none =>
    let rows := inputs.filterMap id
    let tails := rows.map (Evolution.C4.suffixPart graph)
    let longest := tails.foldl (fun a b => if a.length < b.length then b else a) []
    match tails.find? (fun xs => !xs.isSuffixOf longest) with
    | some xs => throw (.incompatibleSuffix d.id xs longest)
    | none => throw (.precedence d.id (rows ++ [d.parentDeps]))

/-- Check the complete returned table, independently of merge heuristics. -/
@[expose] def ordered (suffixNode : Nat → Bool) (m : Orders) (d : SpecDef) : Bool :=
  let xs := m.getD d.id []
  xs.head? == some d.id && Evolution.C4.uniqueOrder xs &&
    d.parentDeps.isSublist xs &&
    d.parentDeps.all (fun p => (m.getD p []).isSublist xs) &&
    xs.all (fun p => !suffixNode p || (m.getD p []).isSuffixOf xs)

end C4

@[expose] def c4Linearize (ds : List SpecDef) (suffixNode : Nat → Bool := fun _ => false) :
    Except C4Conflict Orders :=
  match ds.foldlM (C4.step suffixNode) ∅ with
  | .error e => .error e
  | .ok m =>
    if ds.all (C4.ordered suffixNode m) then .ok m
    else .error (.precedence (ds.head?.map SpecDef.id |>.getD 0) (ds.map SpecDef.parentDeps))

theorem c4Linearize_preserves_parent_order_and_monotonicity
    (ds : List SpecDef) (suffixNode : Nat → Bool) (m : Orders)
    (ok : c4Linearize ds suffixNode = .ok m) (d : SpecDef) (mem : d ∈ ds) :
    let xs := m.getD d.id []
    xs.head? = some d.id ∧ xs.Nodup ∧ d.parentDeps.Sublist xs ∧
      (∀ p ∈ d.parentDeps, (m.getD p []).Sublist xs) ∧
      ∀ p ∈ xs, suffixNode p = true → (m.getD p []).IsSuffix xs := by
  unfold c4Linearize at ok
  split at ok
  · cases ok
  split at ok
  · rename_i h
    cases ok
    have hd := List.all_eq_true.mp h d mem
    simp only [C4.ordered, Evolution.C4.uniqueOrder, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
      List.isSublist_iff_sublist, List.all_eq_true, Bool.or_eq_true,
      List.isSuffixOf_iff_suffix] at hd
    obtain ⟨⟨⟨⟨a,b⟩,c⟩,e⟩,f⟩ := hd
    exact ⟨a,b,c,e, fun p hp yes => (f p hp).resolve_left (by rw [yes]; decide)⟩
  · cases ok

@[expose] def diamondNode (i : Nat) (ps : List Nat) : SpecDef := ⟨i,"",.emp,0,ps⟩

theorem c4Linearize_rejects_crossed_diamond :
    c4Linearize [diamondNode 0 [], diamondNode 1 [], diamondNode 2 [0,1],
      diamondNode 3 [1,0], diamondNode 4 [2,3]] =
        .error (.precedence 4 [[2,0,1],[3,1,0],[2,3]]) := by rfl

theorem shared_diamond_order :
    ((c4Linearize [diamondNode 0 [], diamondNode 1 [0], diamondNode 2 [0],
      diamondNode 3 [1,2]]).toOption.map (fun m => m.getD 3 [])) = some [3,1,2,0] := by rfl

/-- Dependencies select a graded prefix environment. The field family can
inspect exactly these substituted contracts. Proofs are erased. -/
structure DependentFields extends Evolution.Telescope where
  suffixNode : Nat → Bool
  family : Nat → List (Option SpecDef) → Option SpecDef → Prop

@[expose] def DependentFields.compile (t : DependentFields) : Except C4Conflict Orders :=
  if t.toTelescope.check then c4Linearize t.fields t.suffixNode else
    let bad := t.fields.find? fun d =>
      let g := t.grade d.id
      g == .bot || !(Evolution.fieldDemand t.fields d.id t.grade).subB g
    .error (.grade ((bad.map SpecDef.id).getD 0))

@[expose] def ancestorFields (m : Orders) (id : Nat) : List Nat := m.getD id []

@[expose] def DependentFields.fieldProof (t : DependentFields) (env : SpecEnv) (d : SpecDef) : Prop :=
  t.family d.id (d.parentDeps.map env) (env d.id)

/-- A changed value is rechecked only in fields whose transitive MRO
intersects the edit. The family and graph are fixed across this substitution. -/
theorem mixin_recheck (t : DependentFields) (m : Orders) (old new : SpecEnv) (edits : List Nat)
    (ok : t.compile = .ok m)
    (base : ∀ d ∈ t.fields, t.fieldProof old d)
    (agree : ∀ k, k ∉ edits → old k = new k)
    (dirty : ∀ d ∈ t.fields, (∃ k ∈ ancestorFields m d.id, k ∈ edits) → t.fieldProof new d) :
    ∀ d ∈ t.fields, t.fieldProof new d := by
  intro d hd
  have lin : c4Linearize t.fields t.suffixNode = .ok m := by
    unfold DependentFields.compile at ok
    split at ok
    · exact ok
    · cases ok
  obtain ⟨head,_,sub,_,_⟩ :=
    c4Linearize_preserves_parent_order_and_monotonicity _ _ _ lin d hd
  by_cases changed : ∃ k ∈ ancestorFields m d.id, k ∈ edits
  · exact dirty d hd changed
  have same : ∀ k ∈ m.getD d.id [], old k = new k :=
    fun k hk => agree k fun e => changed ⟨k,hk,e⟩
  have e := base d hd
  unfold DependentFields.fieldProof at *
  rw [List.map_congr_left (fun k hk => same k (sub.subset hk)),
    same d.id (List.mem_of_mem_head? head)] at e
  exact e

/-- An amendment is an owner operation, independent of the writer's
principal. A reset removes the local clauses, leaving ancestor law intact. -/
structure Law where
  write : UmemView → UmemView → Bool
  reset : Nat → UmemView → Bool

abbrev Laws := Nat → Law

@[expose] def inherited (m : Orders) (id : Nat) (laws : Laws) (old new : UmemView) :=
  (ancestorFields m id).all fun p => (laws p).write old new

theorem inherited_never_widens (m : Orders) (id : Nat) (laws : Laws) (old new : UmemView)
    (yes : inherited m id laws old new = true) :
    ∀ p ∈ ancestorFields m id, (laws p).write old new = true :=
  List.all_eq_true.mp yes

structure Governance where
  owner : Nat
  ancestors : List Law
  clauses : List Law
  view : UmemView

@[expose] def Governance.amendable (s : Governance) : Bool :=
  (s.ancestors ++ s.clauses).all fun l => l.reset s.owner s.view

@[expose] def Governance.amend (s : Governance) (caller : Nat) (cs : List Law) :
    Option Governance :=
  let next := { s with clauses := cs }
  if caller == s.owner && s.amendable && next.amendable then some next else none

@[expose] def Governance.commit (s : Governance) (next : UmemView) : Option Governance :=
  let out := { s with view := next }
  if (s.ancestors ++ s.clauses).all (fun l => l.write s.view next) && out.amendable
    then some out else none

/-- A successfully compiled table is the only source of ancestor lists
for law installation. -/
structure CompiledFields where
  source : DependentFields
  orders : Orders
  checked : source.compile = .ok orders

@[expose] def compileFields (t : DependentFields) : Except C4Conflict CompiledFields :=
  match h : t.compile with
  | .error e => .error e
  | .ok m => .ok ⟨t,m,h⟩

@[expose] def createLaw (m : CompiledFields) (id owner : Nat) (laws : Laws)
    (view : UmemView) (cs : List Law) : Option Governance :=
  let s : Governance := ⟨owner,(ancestorFields m.orders id).map laws,cs,view⟩
  if m.orders.contains id && s.amendable then some s else none

theorem owner_reset (s : Governance) (live : s.amendable = true) :
    s.amend s.owner [] = some {s with clauses := []} := by
  have a := live
  rw [Governance.amendable, List.all_append, Bool.and_eq_true] at a
  simp only [Governance.amend, beq_self_eq_true, live, Bool.true_and]
  simp only [Governance.amendable, List.append_nil, a.1, ↓reduceIte]

theorem amendable_anti_lockout (s t : Governance) (who : Nat) (cs : List Law)
    (ok : s.amend who cs = some t) :
    t.amend t.owner [] = some {t with clauses := []} := by
  unfold Governance.amend at ok
  dsimp only at ok
  split at ok
  · rename_i h
    cases ok
    simp only [Bool.and_eq_true] at h
    exact owner_reset _ h.2
  · cases ok

theorem write_preserves_recovery (s t : Governance) (v : UmemView) (ok : s.commit v = some t) :
    (∀ l ∈ s.ancestors ++ s.clauses, l.write s.view t.view = true) ∧
    t.amend t.owner [] = some {t with clauses := []} := by
  unfold Governance.commit at ok
  dsimp only at ok
  split at ok
  · rename_i h
    simp only [Bool.and_eq_true] at h
    obtain ⟨yes,live⟩ := h
    cases ok
    exact ⟨List.all_eq_true.mp yes, owner_reset _ live⟩
  · cases ok

theorem creation_preserves_recovery (m : CompiledFields) (id owner : Nat) (laws : Laws)
    (v : UmemView) (cs : List Law) (s : Governance)
    (ok : createLaw m id owner laws v cs = some s) :
    s.amend s.owner [] = some {s with clauses := []} := by
  unfold createLaw at ok
  dsimp only at ok
  split at ok
  · rename_i live
    cases ok
    exact owner_reset _ (Bool.and_eq_true_iff.mp live).2
  · cases ok

/-- Parsed path and optional expected exclusive resource. No callback,
clock or trace can enter this query. -/
structure Want where
  path : NibPath
  expected : Option ExclKind

@[expose] def Want.poll (q : Want) (v : UmemView) : Bool :=
  match Spatial.focus q.path v, q.expected with
  | .hole, none => true
  | .exclLeaf k, some e => decide (k = e)
  | _, _ => false

/-- Reject out-of-range components instead of reducing a wire path mod 16. -/
@[expose] def parseWant (digits : List Nat) (expected : Option ExclKind) : Option Want := do
  let path ← digits.mapM fun n => if h : n < 16 then some (⟨n,h⟩ : Nib) else none
  return ⟨path,expected⟩

@[expose] def Want.affordance (q : Want) (id cap : Nat) : BlenderGrove.GatedAffordance UmemView :=
  ⟨id,.want,cap,false,fun _ => q.poll, some⟩

structure CommittedTurn where
  writer : Nat
  current : UmemView
  history : List UmemView
  banks : SpaceBankTable
  schedules : Nat → SchedCtx

@[expose] def parsedWant (q : Want) (t : CommittedTurn) := q.poll t.current

theorem parsed_want_history_free (q : Want) (a b : CommittedTurn) (h : a.current = b.current) :
    parsedWant q a = parsedWant q b := congrArg q.poll h

structure Rule where
  trigger : Nat
  whenReady : Want
  bytes : Nat
  wcet : Nat
  delivery : Nat

local instance (sc : SchedCtx) : Decidable (SchedCtxWellFormed sc) := by
  unfold SchedCtxWellFormed
  infer_instance

/-- Admission yields a separate delivery. Even a failed admission returns
the writer's complete committed turn. The principal is the account key. -/
@[expose] def Rule.reserve (r : Rule) (t : CommittedTurn) (now : Nat) :
    Option (SpaceBankEntry × SchedCtx) :=
  if r.trigger != t.writer && parsedWant r.whenReady t && isBankLive t.banks r.trigger then
    match t.banks.entries r.trigger with
    | none => none
    | some b =>
      if r.bytes ≤ b.quotaBytesRem ∧ 0 < b.quotaNodesRem ∧ 0 < r.wcet ∧
          SchedCtxWellFormed (t.schedules r.trigger) then
        (consumeWcet (t.schedules r.trigger) now r.wcet).map fun sc =>
          ({ b with quotaBytesRem := b.quotaBytesRem - r.bytes, quotaNodesRem := b.quotaNodesRem - 1 },sc)
      else none
  else none

@[expose] def crank (r : Rule) (t : CommittedTurn) (now : Nat) :
    CommittedTurn × Option Nat :=
  match r.reserve t now with
  | none => (t,none)
  | some (b,sc) =>
    ({ t with
       banks := { t.banks with entries := fun i =>
         if i = r.trigger ∧ i ≠ t.writer then some b else t.banks.entries i }
       schedules := fun i => if i = r.trigger ∧ i ≠ t.writer then sc else t.schedules i },
     some r.delivery)

theorem rule_never_debits_or_aborts_writer_turn (r : Rule) (t : CommittedTurn) (now : Nat) :
    let out := (crank r t now).1
    out.writer = t.writer ∧ out.current = t.current ∧ out.history = t.history ∧
    ∀ i, i = t.writer ∨ i ≠ r.trigger →
      out.banks.entries i = t.banks.entries i ∧ out.schedules i = t.schedules i := by
  unfold crank
  split
  · exact ⟨rfl,rfl,rfl,fun _ _ => ⟨rfl,rfl⟩⟩
  · refine ⟨rfl,rfl,rfl,fun i hi => ?_⟩
    have h : ¬(i = r.trigger ∧ i ≠ t.writer) :=
      fun e => hi.elim e.2 (fun ne => ne e.1)
    exact ⟨ite_eq_right h,ite_eq_right h⟩

theorem delivery_charged (r : Rule) (t : CommittedTurn) (now id : Nat)
    (sent : (crank r t now).2 = some id) :
    let out := (crank r t now).1
    r.trigger ≠ t.writer ∧ id = r.delivery ∧ parsedWant r.whenReady t = true ∧
    consumeWcet (t.schedules r.trigger) now r.wcet = some (out.schedules r.trigger) ∧
    0 < r.wcet ∧ (out.schedules r.trigger).headRefill now + r.wcet ≤
      (t.schedules r.trigger).headRefill now ∧
    ∃ b b', t.banks.entries r.trigger = some b ∧ out.banks.entries r.trigger = some b' ∧
      b'.quotaNodesRem + 1 = b.quotaNodesRem ∧ b'.quotaBytesRem + r.bytes = b.quotaBytesRem := by
  unfold crank Rule.reserve at sent ⊢
  split at sent
  · cases sent
  rename_i b' sc res
  cases sent
  split at res
  · rename_i admitted
    simp only [Bool.and_eq_true, bne_iff_ne] at admitted
    split at res
    · cases res
    rename_i b hb
    split at res
    · rename_i enough
      obtain ⟨sc',step,e⟩ := Option.map_eq_some_iff.mp res
      cases e
      dsimp only
      rw [ite_eq_left (And.intro rfl admitted.1.1),ite_eq_left (And.intro rfl admitted.1.1)]
      exact ⟨admitted.1.1,rfl,admitted.1.2,step,enough.2.2.1,
        consumeWcet_debits_eligible enough.2.2.2 step,b,_,hb,rfl,
        Nat.sub_add_cancel enough.2.1,Nat.sub_add_cancel enough.1⟩
    · cases res
  · cases res

/- The floor certificate and the per-turn clauses constrain the same
terminating machine state. -/
open Aurora.Core.Syntax in
theorem floor_and_inherited_write {S : AlgSig} {Φ : List (Ty S × SecrecyLabel)}
    {Δ : List (BindEntry S)} {p q : Nat} {a : Ty S} {sec : SecrecyLabel}
    {inv : a.denote → ObsState → Prop} {b : UpgradeBundle S Φ Δ p q a sec}
    (floor : FloorLiveCert inv b) (φ : PhiEnv Φ) (δ : DeltaEnv Δ)
    (st u : MachineState) (v : a.denote) (obs : StepObs)
    (run : bundleExec b φ δ st = (.ok v u,obs)) (project : ObsState → UmemView)
    (m : CompiledFields) (d : SpecDef) (member : d ∈ m.source.fields) (who : Nat) (laws : Laws) (cs : List Law) (s t : Governance)
    (created : createLaw m d.id who laws (project (obsProj st)) cs = some s)
    (accepted : s.commit (project (obsProj u)) = some t) :
    inv v (obsProj u) ∧ t.amend t.owner [] = some {t with clauses := []} ∧
    inherited m.orders d.id laws (project (obsProj st)) t.view = true ∧
    ∀ parent ∈ d.parentDeps, inherited m.orders parent laws (project (obsProj st)) t.view = true := by
  have h := write_preserves_recovery _ _ _ accepted
  refine ⟨floor.floor_preserved _ _ _ _ _ _ run,h.2,?_⟩
  unfold createLaw at created
  dsimp only at created
  split at created
  · cases created
    have child : inherited m.orders d.id laws (project (obsProj st)) t.view = true :=
      List.all_eq_true.mpr fun k hk =>
        h.1 (laws k) (List.mem_append_left _ (List.mem_map.mpr ⟨k,hk,rfl⟩))
    have lin := m.checked
    unfold DependentFields.compile at lin
    split at lin
    · have mono := (c4Linearize_preserves_parent_order_and_monotonicity _ _ _ lin d member).2.2.2.1
      exact ⟨child,fun parent hp => List.all_eq_true.mpr fun k hk =>
        inherited_never_widens _ _ _ _ _ child k ((mono parent hp).subset hk)⟩
    · cases lin
  · cases created


/- A receipt must carry the same contract as its parent. Changing the
parent alone breaks this dependent field even when the receipt is unchanged. -/
namespace Receipt
@[expose] def anchor : SpecDef := ⟨7,"anchor",.ownsBankAnchor 3 [2] 11,0,[]⟩
@[expose] def receipt : SpecDef := ⟨8,"receipt",anchor.contract,0,[7]⟩
@[expose] def tele : DependentFields where
  fields := [anchor,receipt]
  grade := fun _ => .omega
  writeLaws := []
  suffixNode := fun _ => false
  family := fun _ parents child =>
    ∀ p ∈ parents, p.map SpecDef.contract = child.map SpecDef.contract

@[expose] def state := SpecEnv.insert (SpecEnv.insert SpecEnv.empty anchor) receipt

theorem dependent_receipt :
    tele.fieldProof state receipt ∧ tele.compile.toOption.isSome = true ∧
    ¬tele.fieldProof (SpecEnv.insert state {anchor with contract := .emp}) receipt := by
  refine ⟨?_,rfl,?_⟩
  · intro p hp
    obtain rfl := List.mem_singleton.mp hp
    rfl
  · intro accepted
    have bad : some LiAssertion.emp = some anchor.contract := accepted _ (.head _)
    cases bad

end Receipt

/-- The trigger owns a live bank and one sporadic refill. A single turn
exercises both successful reservation and the writer-as-trigger refusal. -/
theorem governed_delivery :
    let account : SpaceBankEntry := ⟨none,true,64,2,0,0,0⟩
    let t : CommittedTurn := ⟨0,.hole,[],⟨0,fun _ => some account,⟨fun _ => none⟩⟩,
      fun _ => ⟨8,10,2,[⟨8,0⟩],1⟩⟩
    let r : Rule := ⟨1,⟨[],none⟩,20,3,71⟩
    let out := crank r t 0
    out.2 = some 71 ∧ (out.1.banks.entries 1).map SpaceBankEntry.quotaBytesRem = some 44 ∧
    (out.1.schedules 1).headRefill 0 = 5 ∧
    (crank {r with trigger := 0} t 0).2 = none := by
  exact ⟨rfl,rfl,rfl,rfl⟩


/-- Exact installation rule. This also excludes unauthorized changes,
even if the proposed replacement would be recoverable. -/
theorem amend_iff (s t : Governance) (caller : Nat) (cs : List Law) :
    s.amend caller cs = some t ↔
      caller = s.owner ∧ s.amendable = true ∧ t.amendable = true ∧
      t = {s with clauses := cs} := by
  constructor
  · unfold Governance.amend
    dsimp only
    split
    · rename_i h
      simp only [Bool.and_eq_true,beq_iff_eq] at h
      intro e; cases e
      exact ⟨h.1.1,h.1.2,h.2,rfl⟩
    · intro e; cases e
  · rintro ⟨rfl,live,allowed,rfl⟩
    simp only [Governance.amend, beq_self_eq_true,live,allowed,Bool.true_and,↓reduceIte]

theorem commit_iff (s : Governance) (v : UmemView) :
    s.commit v = some {s with view := v} ↔
      (∀ l ∈ s.ancestors ++ s.clauses, l.write s.view v = true) ∧
      (∀ l ∈ s.ancestors ++ s.clauses, l.reset s.owner v = true) := by
  simp only [Governance.commit, Governance.amendable, Bool.and_eq_true, List.all_eq_true]
  split
  · exact ⟨fun _ => ‹_›,fun _ => rfl⟩
  · rename_i no
    exact ⟨(fun e => by cases e), fun h => (no h).elim⟩

theorem want_exclusive_exact (q : Want) (v : UmemView) (k : ExclKind)
    (atPath : Spatial.focus q.path v = .exclLeaf k) :
    q.poll v = true ↔ q.expected = some k := by
  cases q with
  | mk path expected =>
    cases expected <;> simp [Want.poll,atPath,eq_comm]

end Aurora.Lithium.ObligationCone
