module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Lithium.ProgOutline

/-! Controlled unfolding, guided frame inference and prefix-safe durable execution. -/
public section
namespace Aurora.Lithium
open Aurora.Core Aurora.Core.Umem Aurora.Core.Syntax Aurora.Surface.Core ObligationCone

/-! ## Two ports for the existing recorded WP checker -/
inductive DepPort | iface | body deriving DecidableEq, Repr, Ord
structure TwoPortSpecNode where
  id : Nat
  ifaceContract : LiAssertion
  parentDeps : List Nat := []
  implBody? : Option SurfTerm := none
@[expose] def TwoPortSpecNode.ifaceDigest (n : TwoPortSpecNode) : UInt64 :=
  computeSpecBodyDigest n.id n.ifaceContract n.parentDeps
@[expose] def TwoPortSpecNode.bodyDigest (n : TwoPortSpecNode) := ProgramDigest.body n.implBody?
abbrev TwoPortEnv := Nat → Option TwoPortSpecNode
abbrev PortKey := Nat × DepPort
abbrev BodyPin := Option (UInt64 × Option SurfTerm)
abbrev PortValue := Option SpecDef × BodyPin
/-- Legacy SpecDef.bodyDigest here describes only the public contract. -/
@[expose] def readIface (e : TwoPortEnv) : SpecEnv := fun i =>
  (e i).map fun n => ⟨n.id, toString n.id, n.ifaceContract, n.ifaceDigest, n.parentDeps⟩
@[expose] def portEnv (e : TwoPortEnv) : PortKey → PortValue
  | (i, .iface) => (readIface e i, none)
  | (i, .body) => (none, (e i).map fun n => (n.bodyDigest, n.implBody?))
@[expose] def openSealedBody {α : Type} (u : Std.TreeSet Nat) (i : Nat)
    (pins : List (Nat × BodyPin)) (k : List (Nat × BodyPin) → ReadTree PortKey PortValue α) :=
  if u.contains i then ReadTree.read (i, .body) fun b => k ((i, b.2) :: pins) else k pins

theorem node_ports (n : TwoPortSpecNode) (e : TwoPortEnv) (h : e n.id = some n) :
    (portEnv e (n.id, .iface)).1 = some ⟨n.id, toString n.id, n.ifaceContract,
        computeSpecBodyDigest n.id n.ifaceContract n.parentDeps, n.parentDeps⟩ ∧
    (portEnv e (n.id, .body)).2 = some (ProgramDigest.body n.implBody?, n.implBody?) := by
  simp [portEnv, readIface, h, TwoPortSpecNode.ifaceDigest, TwoPortSpecNode.bodyDigest]

/-- Lift every causal lookup, including transitive reads. Open bodies are
returned with their digests so a collision cannot justify reuse. -/
@[expose] def buildTwoPortReadTree {α : Type} (unfoldSet : Std.TreeSet Nat) :
    ReadTree Nat (Option SpecDef) α → List (Nat × BodyPin) →
    ReadTree PortKey PortValue (α × List (Nat × BodyPin))
  | .ret a, pins => .ret (a, pins.reverse)
  | .read i k, pins => .read (i, .iface) fun v =>
    openSealedBody unfoldSet i pins (buildTwoPortReadTree unfoldSet (k v.1))
@[expose] def portLog (u : Std.TreeSet Nat) : List Nat → List PortKey
  | [] => []
  | i :: is => (i, .iface) :: (if u.contains i then (i, .body) :: portLog u is else portLog u is)

theorem twoPort_exact {α : Type} (e : TwoPortEnv) (u : Std.TreeSet Nat)
    (t : ReadTree Nat (Option SpecDef) α) (pins : List (Nat × BodyPin)) :
    let r := (buildTwoPortReadTree u t pins).evalWithLog (portEnv e)
    let raw := t.evalWithLog (readIface e)
    r.1.1 = raw.1 ∧ r.2 = portLog u raw.2 := by
  induction t generalizing pins with
  | ret => exact ⟨rfl, rfl⟩
  | read i k ih =>
    cases h : u.contains i <;>
      simp only [buildTwoPortReadTree, openSealedBody, ReadTree.evalWithLog, portEnv, h,
        Bool.false_eq_true, ↓reduceIte, portLog, List.cons.injEq, true_and]
    all_goals exact ih (readIface e i) _
@[expose] def checkTwoPort (e : TwoPortEnv) (u : Std.TreeSet Nat) (b : Nat) (o : RefineOutline) :=
  (buildTwoPortReadTree u (checkOutlineResProj b o).tree []).evalWithLog (portEnv e)

theorem checkTwoPort_sound (e : TwoPortEnv) (u : Std.TreeSet Nat) (b : Nat)
    (o : RefineOutline) (frame : UmemView) (rem : Nat)
    (h : (checkTwoPort e u b o).1.1 = some (frame, rem)) : OutlineEntailsIn (readIface e) o := by
  let t := (checkOutlineResProj b o).tree
  have hr := (twoPort_exact e u t []).1.symm.trans h
  obtain ⟨g, hg, hc⟩ := resolve_prog_cert _ b o frame rem (t.evalWithLog (readIface e)).2
    (Prod.ext hr rfl)
  exact ⟨b, g, hg, checkProg_sound _ _ _ _ _ _ hc⟩
@[expose] def editBody (e : TwoPortEnv) (f : Nat) (body : Option SurfTerm) : TwoPortEnv :=
  fun i => if i = f then (e i).map fun n => { n with implBody? := body } else e i

/-- Transport the old telescope proof directly. The complete cache record,
including opened bodies and their read order, survives for every opaque caller. -/
theorem private_body_edit_preserves_all_opaque_callers (e : TwoPortEnv) (f : Nat)
    (body : Option SurfTerm) : let e' := editBody e f body
    readIface e' = readIface e ∧
    (∀ tele, ValidProofTelescope (readIface e) tele → ValidProofTelescope (readIface e') tele) ∧
    ∀ (u : Std.TreeSet Nat), u.contains f = false → ∀ b o,
      (f, DepPort.body) ∉ (checkTwoPort e u b o).2 ∧ checkTwoPort e u b o = checkTwoPort e' u b o := by
  let e' := editBody e f body
  have hi : readIface e' = readIface e := by
    funext i; simp only [readIface, e', editBody]
    split <;> cases e i <;> rfl
  refine ⟨hi, fun tele h => hi.symm ▸ h, ?_⟩
  intro u hf b o
  have miss : (f, DepPort.body) ∉ (checkTwoPort e u b o).2 := by
    unfold checkTwoPort; rw [(twoPort_exact ..).2]
    generalize (ReadTree.evalWithLog _ _).2 = ids
    induction ids with
    | nil => simp [portLog]
    | cons i is ih =>
      by_cases h : f = i
      · subst i; simp [portLog, hf, ih]
      · cases h' : u.contains i <;> simp [portLog, h', h, ih]
  refine ⟨miss, readTree_frame_invariance _ _ _ ?_⟩
  rintro ⟨i, p⟩ hm
  cases p with
  | iface => exact Prod.ext (congrFun hi.symm i) rfl
  | body =>
    have ne : i ≠ f := by intro he; subst i; exact miss hm
    simp only [portEnv, editBody, ite_eq_right ne]
/-- Revalidate the body portion of a cached result without invoking WP. -/
@[expose] def bodyPinsCurrent (e : TwoPortEnv) (pins : List (Nat × BodyPin)) : Bool :=
  pins.all fun p => decide ((portEnv e (p.1, .body)).2 = p.2)

theorem bodyPinsCurrent_iff (e : TwoPortEnv) (pins : List (Nat × BodyPin)) :
    bodyPinsCurrent e pins = true ↔ ∀ p ∈ pins, (portEnv e (p.1, .body)).2 = p.2 := by
  simp only [bodyPinsCurrent, List.all_eq_true, decide_eq_true_eq]

@[expose] def twoPortExample : TwoPortEnv :=
  fun i => some ⟨i, .emp, if i = 2 then [1] else [], some (.ret .litUnit)⟩

@[expose] def twoPortCaller : RefineOutline := { handoff with targetSpecIds := [2] }

set_option maxRecDepth 16384 in
/-- A caller of contract 2, which depends on contract 1. Only when the body of
1 is unfolded does an edit of that body make the cached result stale. -/
theorem twoPort_witness :
    let u : Std.TreeSet Nat := (∅ : Std.TreeSet Nat).insert 1
    OutlineEntailsIn (readIface twoPortExample) twoPortCaller ∧
    (checkTwoPort twoPortExample ∅ 64 twoPortCaller).2 = [(2, .iface), (1, .iface)] ∧
    (checkTwoPort twoPortExample u 64 twoPortCaller).2 =
      [(2, .iface), (1, .iface), (1, .body)] ∧
    bodyPinsCurrent (editBody twoPortExample 1 none)
      (checkTwoPort twoPortExample ∅ 64 twoPortCaller).1.2 = true ∧
    bodyPinsCurrent (editBody twoPortExample 1 none)
      (checkTwoPort twoPortExample u 64 twoPortCaller).1.2 = false := by
  have ok : (checkTwoPort twoPortExample ∅ 64 twoPortCaller).1.1.isSome = true := by
    decide +kernel
  obtain ⟨⟨f, r⟩, h⟩ := Option.isSome_iff_exists.mp ok
  exact ⟨checkTwoPort_sound _ _ _ _ f r h, by decide +kernel⟩

/-! ## Guided frame inference. Consume available resources left to right.
Pure claims are deferred, even when their supplied certificate fails. -/
abbrev InferencePlan := Nat × UmemView × LiAssertion × List PureClaim
@[expose] def inferLeaf (g : LiAssertion) (n : Nat) (v : UmemView)
    (cs : List PureClaim) : InferencePlan :=
  match evalPlain (n + 1) v g with
  | some (rest, fuel) => (fuel, rest, .emp, cs)
  | none => (n, v, g, cs)
@[expose] def inferPlain : LiAssertion → Nat → UmemView → List PureClaim → Option InferencePlan
  | _, 0, _, _ => none
  | .sep a b, n + 1, v, cs => do
    let (m, u, x, ds) ← inferPlain a n v cs
    let (k, w, y, es) ← inferPlain b m u ds
    return (k, w, .sep x y, es)
  | .pureRel c, n + 1, v, cs => some (n, v, .emp, c :: cs)
  | .pureEq a b, n + 1, v, cs =>
    some (n, v, .emp, .eqExpr (.const a.toNat) (.const b.toNat) :: cs)
  | g, n + 1, v, cs => some (inferLeaf g n v cs)

/-- Follow existing compressed guards. A subsequent check of the whole
demand rejects any off-guard or wrong-bank path hidden by this projection. -/
@[expose] def alignMissing : UmemView → UmemView → UmemView
  | .capNode gb gl bank slots, t =>
    match resolveGuardedView (guardBitsToNibs gb gl) t with
    | some (.capNode _ _ _ sub) =>
      .capNode gb gl bank fun i => alignMissing (slots i) (sub i)
    | _ => .hole
  | _, t => t

/-- Check the missing footprint against the *original* heap. Neither a
conflicting leaf nor a previously consumed exclusive can be invented. -/
@[expose] def evalLiInfer (budget : Nat) (vHave : UmemView) (goal : LiAssertion) :
    Option (UmemView × LiAssertion × List PureClaim) := do
  let g ← introduceWands budget goal
  let (_, rest, a, cs) ← inferPlain g budget vHave []
  let abd ← synthPreViewAt (max (rootBank vHave) (bankHint a)) a
  let aligned := alignMissing vHave abd
  let _ ← evalLi budget aligned a; let _ ← viewOp vHave aligned
  return (rest, a, cs.reverse)

private def Supplies (v : UmemView) (g : LiAssertion) (rest : UmemView) (a : LiAssertion) : Prop :=
  ∀ abd whole, LiSat abd a → viewOp v abd = some whole →
    ∃ used, viewOp used rest = some whole ∧ LiSat used g

private theorem supplies_have {v rest used : UmemView} {g : LiAssertion}
    (op : viewOp used rest = some v) (sat : LiSat used g) : Supplies v g rest .emp := by
  rintro abd whole ha h
  rw [show abd = .hole from ha, viewOp_hole_right] at h
  cases h; exact ⟨_, op, sat⟩

private theorem supplies_slot : Supplies (.exclLeaf (.soonSlot 7 1)) (.ownsSoonSlot [] 7 1) .hole .emp :=
  supplies_have (viewOp_hole_right _) (by intro q; cases q <;> rfl)

private theorem supplies_sep {v u w : UmemView} {a b x y : LiAssertion}
    (l : Supplies v a u x) (r : Supplies u b w y) : Supplies v (.sep a b) w (.sep x y) := by
  rintro abd whole ⟨ax, ay, split, hx, hy⟩ op
  obtain ⟨vx, hvx, hvxy⟩ := li_reassociate_rev split op
  obtain ⟨va, hva, hsa⟩ := l ax vx hx hvx
  obtain ⟨uy, huy, h⟩ := li_reassociate hva hvxy
  obtain ⟨vb, hvb, hsb⟩ := r ay uy hy huy
  obtain ⟨used, hu, hop⟩ := li_reassociate_rev hvb h
  exact ⟨used, hop, va, vb, hu, hsa, hsb⟩

private theorem inferLeaf_sound (g : LiAssertion) (n : Nat) (v : UmemView) (cs : List PureClaim) :
    ∀ {k w a ds}, inferLeaf g n v cs = (k, w, a, ds) → (∀ c ∈ ds, PureClaim.Valid c) →
      (∀ c ∈ cs, PureClaim.Valid c) ∧ Supplies v g w a := by
  intro k w a ds he valid; unfold inferLeaf at he; split at he
  · rename_i h; cases he
    obtain ⟨u, hu, hs⟩ := evalPlain_sound g _ _ _ _ h
    exact ⟨valid, supplies_have hu hs⟩
  · cases he; exact ⟨valid, fun abd _ ha op => ⟨abd, (viewOp_comm ..).trans op, ha⟩⟩

private theorem inferPlain_sound (g : LiAssertion) (n : Nat) (v : UmemView) (cs : List PureClaim)
    (k : Nat) (w : UmemView) (a : LiAssertion) (ds : List PureClaim)
    (h : inferPlain g n v cs = some (k, w, a, ds)) (valid : ∀ c ∈ ds, PureClaim.Valid c) :
    (∀ c ∈ cs, PureClaim.Valid c) ∧ Supplies v g w a := by
  induction g generalizing n v cs k w a ds <;> cases n <;>
    simp only [inferPlain, Option.some.injEq, reduceCtorEq] at h
  case sep l r ihl ihr succ =>
    obtain ⟨⟨m, u, x, es⟩, hl, ht⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨j, t, y, fs⟩, hr, he⟩ := Option.bind_eq_some_iff.mp ht
    cases he
    obtain ⟨hv, sy⟩ := ihr _ _ _ _ _ _ _ hr valid
    obtain ⟨hc, sx⟩ := ihl _ _ _ _ _ _ _ hl hv
    exact ⟨hc, supplies_sep sx sy⟩
  case pureRel c =>
    cases h
    exact ⟨fun _ hm => valid _ (.tail _ hm),
      supplies_have (viewOp_hole_left _) ⟨rfl, valid _ (.head _)⟩⟩
  case pureEq x y =>
    cases h; have he := valid _ (.head _) (fun _ => 0)
    exact ⟨fun _ hm => valid _ (.tail _ hm),
      supplies_have (viewOp_hole_left _) ⟨rfl, UInt64.toNat_inj.mp (Int.ofNat_inj.mp he)⟩⟩
  all_goals exact inferLeaf_sound _ _ _ _ h valid
/-- Soundness uses semantic validity of the deferred claims. The checker
need not be complete for those claims or for their certificate budgets. -/
theorem evalLiInfer_sound (budget : Nat) (vHave : UmemView) (goal : LiAssertion)
    (vRem : UmemView) (abduced : LiAssertion) (pureVCs : List PureClaim)
    (h : evalLiInfer budget vHave goal = some (vRem, abduced, pureVCs))
    (valid : ∀ c ∈ pureVCs, PureClaim.Valid c) (vAbd vJoined : UmemView)
    (ha : LiSat vAbd abduced) (hop : viewOp vHave vAbd = some vJoined) :
    (∃ used, viewOp used vRem = some vJoined ∧ LiSat used goal) ∧
    ∀ residual, LiSat vRem residual → LiSat vJoined (.sep goal residual) := by
  simp only [evalLiInfer, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨g, hw, ⟨k, w, a, ds⟩, hi, _, _, _, _, _, _, he⟩ := h; cases he
  obtain ⟨used, op, sat⟩ := (inferPlain_sound _ _ _ _ k _ _ ds hi
    (fun c hc => valid c (List.mem_reverse.mpr hc))).2 _ _ ha hop
  have hg := introduceWands_sound budget goal hw sat
  exact ⟨⟨used, op, hg⟩, fun _ hr => ⟨used, _, op, hg, hr⟩⟩

theorem evalLiInfer_realizable {n v g rest a cs}
    (h : evalLiInfer n v g = some (rest, a, cs)) :
    ∃ abd whole, LiSat abd a ∧ viewOp v abd = some whole := by
  simp only [evalLiInfer, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, _, ⟨_, _, _, _⟩, _, _, _, ⟨_, _⟩, check, _, join, he⟩ := h; cases he
  obtain ⟨u, split, sat⟩ := evalLi_sound _ _ _ _ _ check
  obtain ⟨w, hw, _⟩ := li_reassociate_rev split join
  exact ⟨u, w, sat, hw⟩

theorem infer_bank_and_slot :
    let missing := LiAssertion.sep (.ownsBankAnchor 7 [1] 40) (.ownsSoonSlot [2] 8 3)
    let goal := LiAssertion.sep missing (.pureEq 42 42)
    let claims := [PureClaim.eqExpr (.const 42) (.const 42)]
    evalLiInfer 8 .hole goal = some (.hole, .sep missing .emp, claims) ∧
    ((synthPreView missing).bind fun v => evalLi 8 v goal).isSome = true ∧
    (∃ v, LiSat v (.sep goal .emp)) ∧
    evalLiInfer 8 .hole (.sep missing missing) = none ∧
    let v := UmemView.capNode 10 1 7 fun i => if i = 1 then .exclLeaf (.soonSlot 8 3) else .hole
    let h := LiAssertion.ownsBankAnchor 7 [10, 2] 40
    (evalLiInfer 3 v (.sep (.ownsSoonSlot [10, 1] 8 3) h)).map (·.2.1) = some (.sep .emp h) ∧
    evalLiInfer 3 v (.ownsBankAnchor 7 [11, 2] 40) = none := by
  intro missing goal claims
  have ok : evalLiInfer 8 .hole goal = some (.hole, .sep missing .emp, claims) := rfl
  obtain ⟨a, v, ha, hv⟩ := evalLiInfer_realizable ok
  have sat := evalLiInfer_sound _ _ _ _ _ _ ok (by simp [claims, PureClaim.Valid]) a v ha hv
  exact ⟨ok, rfl, ⟨v, sat.2 .emp rfl⟩, rfl, rfl, rfl⟩

/-! ## WPC. Each (bank, path) denotes one 512-byte tear domain.
Words model sector contents abstractly. A torn sector cannot be read as
either candidate. The volatile load result is forgotten on power loss. -/
@[expose] section
inductive DurCell where
  | durable (word : UInt64)
  | pendingUnfenced (oldWord newWord : UInt64)
  | torn512 (oldWord newWord : UInt64)
  deriving DecidableEq, Repr
end
structure DurView where
  disk : Nat → NibPath → DurCell
  loaded : Option UInt64 := none
@[expose] def crashTear : DurCell → DurCell
  | .pendingUnfenced a b => .torn512 a b
  | c => c
@[expose] def crashTearView (s : DurView) : DurView :=
  ⟨fun b p => crashTear (s.disk b p), none⟩

theorem crashTearView_idem (s : DurView) : crashTearView (crashTearView s) = crashTearView s := by
  dsimp only [crashTearView]; congr 1; funext b p
  cases s.disk b p <;> rfl
@[expose] def DurView.put (s : DurView) (b : Nat) (p : NibPath) (v : DurCell) : DurView :=
  { s with disk := fun i q => if i = b ∧ q = p then v else s.disk i q }
/-- A commit acts as a global ordering barrier. It never repairs a torn sector. -/
@[expose] def DurView.flush (s : DurView) : DurView :=
  {s with disk := fun b p => match s.disk b p with | .pendingUnfenced _ w => .durable w | c => c}

theorem DurView.flush_pending (s : DurView) (b : Nat) (p : NibPath) (old w : UInt64)
    (h : s.disk b p = .pendingUnfenced old w) : s.flush.disk b p = .durable w := by
  simp only [flush, h]
/-! ## Ground values of the storage interpreter

The core machine has no volatile cache and no crash, so storage effects are
interpreted here, over closed programs and this value domain. -/

inductive SpatialValue where
  | unit
  | word (v : UInt64)
  | bit (b : Bool)
  | addr (v : UInt64)
  | cap (node bank : Nat) (rights : UInt8)
  | pair (a b : SpatialValue)
  deriving DecidableEq, Repr

abbrev ProgEnv := String → Option SpatialValue

@[expose] def bindVal (env : ProgEnv) (x : String) (a : SpatialValue) : ProgEnv :=
  fun y => if x == y then some a else env y

@[expose] def readExpr (env : ProgEnv) : SurfExpr → Option SpatialValue
  | .litUnit => some .unit
  | .litWord64 w => some (.word w)
  | .litBool b => some (.bit b)
  | .litAddr a => some (.addr a)
  | .litCap n b r => some (.cap n b r)
  -- Surface elaboration checks downPos before execution. The spatial
  -- environment stores only the payload of each committed cell.
  | .var x | .consumeUniq x | .readCell x => env x
  | .bvBin op a b => do
    let .word x ← readExpr env a | none
    let .word y ← readExpr env b | none
    some (.word (UInt64.ofBitVec (evalBvBin op x.toBitVec y.toBitVec)))
  | .ult64 a b => do
    let .word x ← readExpr env a | none
    let .word y ← readExpr env b | none
    some (.bit (decide (x < y)))
  | .wordToAddr a => do
    let .word x ← readExpr env a | none
    some (.addr x)
  | .addrOffset a off => do
    let .addr x ← readExpr env a | none
    some (.addr (x + off))
  | .pair a b => do
    let x ← readExpr env a
    some (.pair x (← readExpr env b))
  | _ => none

/-- Words are public, and a private region cannot supply one. -/
@[expose] def accessAllowed (space : Nat) (addr : UInt64) (write : Bool) : Bool :=
  Aurora.Core.Spatial.alignedWord addr.toBitVec &&
    (write || (Aurora.Core.Spatial.regionSec space).le .pub)

@[expose] def capAddress (env : ProgEnv) (bank space : Nat) (cap addr : SurfExpr)
    (width : Nat) (rights : UInt8) : Option (UInt64 × ByteWidth) := do
  let .cap _ b bits ← readExpr env cap | none
  let .addr a ← readExpr env addr | none
  guard (b == bank && space == bank && u8And bits rights == rights)
  return (a, ← (parseByteWidth width).toOption)

/-- Capability-authorized 64-bit payload at the start of a 512-byte sector. -/
@[expose] def sectorPath (env : ProgEnv) (bank space : Nat) (cap addr : SurfExpr)
    (width : Nat) (rights : UInt8) : Option NibPath := do
  let (a, .b8) ← capAddress env bank space cap addr width rights | none
  guard (a % 512 == 0)
  guard (accessAllowed space a (rights == 0x03))
  return Aurora.Core.Spatial.radix (a / 512).toNat
/-- Record each pre-operation view with its charge, most recent first. -/
structure DurTrace where
  now : DurView
  history : List (DurView × Nat) := []
@[expose] def DurTrace.before (tr : DurTrace) := tr.history.map Prod.fst
@[expose] def DurTrace.charges (tr : DurTrace) := tr.history.map Prod.snd
@[expose] def DurTrace.ticks (tr : DurTrace) := tr.charges.sum
@[expose] def DurTrace.advance (tr : DurTrace) (t : DurView) (cost : Nat) : DurTrace :=
  ⟨t, (tr.now, cost) :: tr.history⟩

/-- Executable storage effects shared with the surface interpreter. -/
structure DurStep where
  exec : DurTrace → Option DurTrace
@[expose] def DurStep.seq (a b : DurStep) : DurStep := ⟨fun t => do
  let u ← a.exec t; let v ← b.exec { now := u.now }
  return { v with history := List.reverseAux v.history.reverse ((u.now, 0) :: u.history) }⟩
@[expose] def DurStep.writeUnfenced (b : Nat) (p : NibPath) (w : UInt64) : DurStep := ⟨fun t =>
  match t.now.disk b p with
  | .durable old | .pendingUnfenced old _ => some (t.advance (t.now.put b p (.pendingUnfenced old w)) 2)
  | _ => none⟩
@[expose] def DurStep.flushFence (b : Nat) (p : NibPath) : DurStep := ⟨fun t =>
  match t.now.flush.disk b p with
  | .durable w => some (t.advance (t.now.put b p (.durable w)) 3)
  | _ => none⟩
@[expose] def DurStep.readDurable (b : Nat) (p : NibPath) : DurStep := ⟨fun t =>
  match t.now.disk b p with
  | .durable w => some (t.advance {t.now with loaded := some w} 1)
  | _ => none⟩
/-- Repeated writes retain the last durable value. Reads require a fence. -/
@[expose] def durExec (env : ProgEnv) (tr : DurTrace) : SurfTerm → Option (SpatialValue × DurTrace)
  | .ret e => do return (← readExpr env e, tr)
  | .letPhi x _ rhs body => do
    let (v, t) ← durExec env tr rhs; durExec (bindVal env x v) t body
  | .letNeed x _ _ _ e k | .letInfer x e k => do durExec (bindVal env x (← readExpr env e)) tr k
  | .capStore b sp c a e w body => do
    let .word value ← readExpr env e | none
    durExec env (← (DurStep.writeUnfenced b (← sectorPath env b sp c a w 0x03) value).exec tr) body
  | .shiftCommit _ _ x _ _ _ rhs body => do
    durExec (bindVal env x (← readExpr env rhs)) (tr.advance tr.now.flush 3) body
  | .capLoad b sp c a w x _ body => do
    let t ← (DurStep.readDurable b (← sectorPath env b sp c a w 0x01)).exec tr
    let some value := t.now.loaded | none
    durExec (bindVal env x (.word value)) t body
  | _ => none

@[expose] def durability (d : SurfTerm) : DurStep := ⟨fun t =>
  match elabSurfTerm [] d with
  | .ok _ => (durExec (fun _ => none) t d).map Prod.snd
  | .error _ => none⟩
@[expose] def DurStep.run (d : DurStep) (s : DurView) := d.exec {now := s}
abbrev runDur (d : SurfTerm) := (durability d).run
@[expose] def spend : List Nat → Nat → Option Nat
  | [], n => some n
  | c :: cs, n => if c ≤ n then spend cs (n - c) else none

private theorem spend_sound (cs : List Nat) (n r : Nat) (h : spend cs n = some r) :
    cs.sum + r = n := by
  induction cs generalizing n with
  | nil => cases h; exact Nat.zero_add _
  | cons c cs ih =>
    rw [spend] at h; split at h
    · rename_i hc; rw [List.sum_cons, Nat.add_assoc, ih _ h, Nat.add_sub_of_le hc]
    · cases h
@[expose] def wpcProg (inv : DurView → Bool) (d : DurStep) (s : DurView)
    (n : Nat) : Option (DurView × Nat) := do
  let tr ← d.run s; let r ← spend tr.charges.reverse n
  if (s :: tr.now :: tr.before).all (fun z => inv (crashTearView z)) then some (tr.now, r) else none

theorem wpcProg_sound (inv : DurView → Bool) (d : DurStep) (s : DurView) (n : Nat)
    (t : DurView) (r : Nat) (h : wpcProg inv d s n = some (t, r)) :
    ∃ tr, d.exec {now := s} = some tr ∧ tr.now = t ∧ (tr.history.map Prod.snd).sum + r = n ∧
      ∀ z ∈ s :: tr.now :: tr.before, inv (crashTearView z) = true := by
  simp only [wpcProg, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨tr, run, k, cost, h⟩ := h
  split at h
  · rename_i ok; cases h
    exact ⟨tr, run, rfl, by simpa [DurTrace.charges] using spend_sound _ _ _ cost, List.all_eq_true.mp ok⟩
  · cases h
abbrev wpcSurfTerm (inv : DurView → Bool) (d : SurfTerm) := wpcProg inv (durability d)
theorem wpcSurfTerm_sound (inv : DurView → Bool) (d : SurfTerm) (s : DurView) (n : Nat)
    (t : DurView) (r : Nat) (h : wpcSurfTerm inv d s n = some (t, r)) :
    ∃ tr, runDur d s = some tr ∧ tr.now = t ∧ tr.ticks + r = n ∧
      ∀ z ∈ s :: tr.now :: tr.before, inv (crashTearView z) = true :=
  wpcProg_sound inv (durability d) s n t r h
@[expose] def DurStep.checkWpc (n : Nat) (inv post : DurView → Bool) (d : DurStep) (s : DurView) :=
  (wpcProg inv d s n).any fun x => post x.1

theorem DurStep.wpc_sound (n : Nat) (inv post : DurView → Bool) (d : DurStep) (s : DurView)
    (h : d.checkWpc n inv post s = true) :
    ∃ tr, d.run s = some tr ∧ post tr.now = true ∧ tr.ticks ≤ n ∧
      ∀ z ∈ s :: tr.now :: tr.before, inv (crashTearView z) = true := by
  obtain ⟨⟨t, r⟩, hw, hp⟩ := (Option.any_eq_true _ _).mp h
  obtain ⟨tr, run, final, cost, safe⟩ := wpcProg_sound inv d s n t r hw
  exact ⟨tr, run, by rw [final]; exact hp, cost ▸ Nat.le_add_right _ _, safe⟩

@[expose] def checkWpc (budgetWcet : Nat) (crashInv postInv : DurView → Bool) (d : SurfTerm) :=
  DurStep.checkWpc budgetWcet crashInv postInv (durability d)
theorem wpc_sound (n : Nat) (inv post : DurView → Bool) (d : SurfTerm) (s : DurView)
    (h : checkWpc n inv post d s = true) :
    ∃ tr, runDur d s = some tr ∧ post tr.now = true ∧ tr.ticks ≤ n ∧
      ∀ z ∈ s :: tr.now :: tr.before, inv (crashTearView z) = true :=
  DurStep.wpc_sound n inv post (durability d) s h

/-- Both normal runs succeed. Only an early fence protects pointer publication. -/
@[expose] def publish (early : Bool) : SurfTerm :=
  let cap := SurfExpr.litCap 1 1 3
  let fence := fun tag x => SurfTerm.shiftCommit .localProver tag x .omega .pub .unit .litUnit
  let pointer := SurfTerm.capStore 1 1 cap (.litAddr 512) (.litWord64 1) 8
    (fence 2 "published" (.capLoad 1 1 cap (.litAddr 0) 8 "v" .lin (.ret (.var "v"))))
  .letPhi "data" .word64 (.ret (.litWord64 42))
    (.letInfer "target" (.litAddr 0)
      (.capStore 1 1 cap (.var "target") (.var "data") 8
        (if early then fence 1 "prepared" pointer else pointer)))
@[expose] def pointerSafe (s : DurView) : Bool :=
  decide (s.disk 1 [1] = .durable 0) || decide (s.disk 1 [0] = .durable 42)
@[expose] def publishPost (t : DurView) : Bool :=
  t.loaded == some 42 && decide (t.disk 1 [1] = .durable 1)

theorem local_fence :
    let s : DurView := ⟨fun _ _ => .durable 0, none⟩
    let a := DurStep.writeUnfenced 1 [0] 42
    (a.seq (.readDurable 1 [0])).run s = none ∧
    DurStep.checkWpc 6 pointerSafe (fun t => t.loaded == some 42)
      (a.seq (.seq (.flushFence 1 [0]) (.readDurable 1 [0]))) s = true := ⟨rfl, rfl⟩
theorem missing_fence_fails_mid_execution :
    let s : DurView := ⟨fun _ _ => .durable 0, none⟩
    let mid := (s.put 1 [0] (.pendingUnfenced 0 42)).put 1 [1] (.pendingUnfenced 0 1)
    checkWpc 11 pointerSafe publishPost (publish true) s = true ∧
    (∃ tr, runDur (publish true) s = some tr ∧ publishPost tr.now = true ∧ tr.ticks ≤ 11 ∧
      ∀ z ∈ s :: tr.now :: tr.before, pointerSafe (crashTearView z) = true) ∧
    checkWpc 10 pointerSafe publishPost (publish true) s = false ∧
    (runDur (publish false) s).any
      (fun t => publishPost t.now && pointerSafe (crashTearView t.now)) = true ∧
    (runDur (publish false) s).bind (fun t => t.before[1]?) = some mid ∧
    pointerSafe (crashTearView mid) = false ∧
    checkWpc 11 pointerSafe publishPost (publish false) s = false :=
  ⟨rfl, wpc_sound 11 pointerSafe publishPost (publish true) _ rfl, rfl, rfl, rfl, rfl, rfl⟩
end Aurora.Lithium
