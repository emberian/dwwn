module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/
public import Aurora.Lithium.ConeSoundness
public import Aurora.OS.Evolution.OrderedC4

/-!
# Inherited write obligations and mixed-version buckets

A telescope adds custody grades to the existing stratified Lithium declarations.
An inherited law is a discharged refinement outline. The parent order comes
from the class graph, while the support of a proof comes from its actual reads.

The schema checker distinguishes payloads from authority. Bucket data live
beside the spatial view, which determines access by compressed radix address.
-/

@[expose] public section
namespace Aurora.OS.Evolution

open Aurora.Core Aurora.Core.Umem Aurora.Lithium.ObligationCone

/-- A closure scales its dependencies by its own grade. An erased
consumer may inspect any field at compile time. A runtime consumer
cannot observe erased data or capture a linear field for repeated use. -/
def fieldDemand (fields : List SpecDef) (field : Nat) (grade : Nat → FIPGrade) : FIPGrade :=
  fields.foldl (fun acc d => d.parentDeps.foldl
    (fun a k =>
      if k = field then
        let consumer := grade d.id
        let supply := grade field
        let use := if supply == .zero && consumer != .zero then FIPGrade.bot else consumer.mul supply
        a.add use
      else a) acc) .zero

structure Telescope where
  fields : List SpecDef
  grade : Nat → FIPGrade
  writeLaws : ProofTelescope

def Telescope.check (t : Telescope) : Bool :=
  wfSpecTeleB [] t.fields && t.fields.all fun d =>
    let g := t.grade d.id
    g != .bot && (fieldDemand t.fields d.id t.grade).subB g

def Telescope.Valid (t : Telescope) : Prop :=
  t.check = true ∧ ValidProofTelescope (SpecEnv.ofList t.fields) t.writeLaws

theorem Telescope.graded {t : Telescope} (h : t.Valid) :
    WfSpecTele [] t.fields ∧ ∀ d ∈ t.fields,
      t.grade d.id ≠ .bot ∧
      (fieldDemand t.fields d.id t.grade).SubFIP (t.grade d.id) := by
  obtain ⟨wf, gs⟩ := Bool.and_eq_true_iff.mp h.1
  refine ⟨wf, fun d hd => ?_⟩
  obtain ⟨ok, sub⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp gs d hd)
  exact ⟨bne_iff_ne.mp ok, sub⟩

/-- A blocked proof still remembers its cone but cannot authorize a write. -/
def fieldObligationCone (law : RefineOutline) : List Nat :=
  law.status.recordedCone

/-- The proposed program must discharge every applicable law. In
particular, an open hole or a blocked parent cannot be bypassed. -/
def AdmitsWrite (env : SpecEnv) (laws : Nat → ProofTelescope) (order : List Nat)
    (program : Aurora.Surface.Core.SurfTerm) : Prop :=
  ∀ k ∈ order, ∀ o ∈ laws k, o.program = some program ∧
    ∃ b f cone, o.status = .discharged b f cone ∧
      OutlineCertificate env o b f cone ∧ OutlineEntailsIn env o

theorem inherited_never_widens {g : C4Graph} {fuel root p : Nat} {order : List Nat}
    {env : SpecEnv} {laws : Nat → ProofTelescope} {program : Aurora.Surface.Core.SurfTerm}
    (lin : c4Linearize g (fuel + 1) root = some order) (parent : p ∈ g.parents root)
    (ok : AdmitsWrite env laws order program) :
    ∃ inherited, c4Linearize g fuel p = some inherited ∧
      AdmitsWrite env laws inherited program := by
  obtain ⟨m, hm, sub⟩ := c4_monotone lin parent
  exact ⟨m, hm, fun k hk => ok k (sub.subset hk)⟩

/-- Editing a field outside the read cone retains the original program,
proof source, frame and semantic postcondition in the edited environment. -/
theorem fieldObligationCone_reuse (t : Telescope) (valid : t.Valid) (edit : SpecMixinLayer)
    (law : RefineOutline) (member : law ∈ t.writeLaws) (budget : Nat) (frame : UmemView)
    (doneLaw : law.status = .discharged budget frame (fieldObligationCone law))
    (apart : coneDisjoint (fieldObligationCone law) edit.allModifiedIds = true) :
    let env := applySpecMixinLayer (SpecEnv.ofList t.fields) edit
    law ∈ reopenAffectedObligations edit.allModifiedIds t.writeLaws ∧
      OutlineCertificate env law budget frame (fieldObligationCone law) ∧
      OutlineEntailsIn env law := by
  obtain ⟨patched, keep⟩ :=
    mixin_override_preserves_disjoint_cones _ edit _ valid.2
  have mem := keep law member budget frame _ doneLaw apart
  exact ⟨mem, patched law mem budget frame _ doneLaw⟩

/-- The same frame argument transports the entire conjunction along
the selected ancestor order. No search or re-execution is required. -/
theorem inherited_write_after_mixin (t : Telescope) (edit : SpecMixinLayer)
    (laws : Nat → ProofTelescope) (order : List Nat) (program : Aurora.Surface.Core.SurfTerm)
    (ok : AdmitsWrite (SpecEnv.ofList t.fields) laws order program)
    (apart : ∀ k ∈ order, ∀ o ∈ laws k,
      coneDisjoint (fieldObligationCone o) edit.allModifiedIds = true) :
    AdmitsWrite (applySpecMixinLayer (SpecEnv.ofList t.fields) edit) laws order program := by
  intro k hk o mem
  obtain ⟨prog, b, f, c, doneLaw, cert, _⟩ := ok k hk o mem
  have disj := apart k hk o mem
  unfold fieldObligationCone at disj
  rw [doneLaw] at disj
  exact ⟨prog, b, f, c, doneLaw, outlineCertificate_frame _ _ _ _ _ _ _
    (applySpecMixinLayer_agree_outside _ edit) cert disj⟩

/-- After an unrelated edit, every direct parent still admits the
program under the complete ordered conjunction of its inherited laws. -/
theorem parent_after_disjoint_edit {g : C4Graph} {fuel root p : Nat} {order : List Nat}
    (lin : c4Linearize g (fuel + 1) root = some order) (parent : p ∈ g.parents root)
    (t : Telescope) (edit : SpecMixinLayer) (laws : Nat → ProofTelescope)
    (program : Aurora.Surface.Core.SurfTerm)
    (ok : AdmitsWrite (SpecEnv.ofList t.fields) laws order program)
    (apart : ∀ k ∈ order, ∀ o ∈ laws k,
      coneDisjoint (fieldObligationCone o) edit.allModifiedIds = true) :
    ∃ inherited, c4Linearize g fuel p = some inherited ∧
      AdmitsWrite (applySpecMixinLayer (SpecEnv.ofList t.fields) edit) laws inherited program :=
  inherited_never_widens lin parent
    (inherited_write_after_mixin t edit laws order program ok apart)

theorem field_demand_controls :
    let field : SpecDef := ⟨1, "hold", .emp, 0, []⟩
    let claim : SpecDef := ⟨2, "claim", .emp, 0, [1]⟩
    let extra : SpecDef := ⟨3, "duplicate", .emp, 0, [1]⟩
    fieldDemand [field, claim] 1 (fun _ => .linExact) = .linExact ∧
    fieldDemand [field, claim, extra] 1 (fun _ => .linExact) = .bot ∧
    fieldDemand [field, claim, extra] 1 (fun _ => .omega) = .omega ∧
    Telescope.check ⟨[field, claim], fun i => if i == 1 then .linExact else .omega, []⟩ = false ∧
    Telescope.check ⟨[field, claim], fun i => if i == 1 then .zero else .omega, []⟩ = false :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-! ## Polarized schema transport -/

/-- Complements are part of each stored representation. This is the
lossless case of a symmetric edit lens. Edits are endomorphisms of the
respective rows, including their complements. -/
structure SymmetricEditLens (A B : Type) where
  forward : A → B
  backward : B → A
  oldRoundtrip : ∀ a, backward (forward a) = a
  newRoundtrip : ∀ b, forward (backward b) = b

variable {A B : Type}

def SymmetricEditLens.push (l : SymmetricEditLens A B) (edit : A → A) (b : B) : B :=
  l.forward (edit (l.backward b))

def SymmetricEditLens.pull (l : SymmetricEditLens A B) (edit : B → B) (a : A) : A :=
  l.backward (edit (l.forward a))

theorem SymmetricEditLens.editLaws (l : SymmetricEditLens A B)
    (f g : A → A) (u v : B → B) :
    l.push id = id ∧ l.pull id = id ∧
    l.push (f ∘ g) = l.push f ∘ l.push g ∧ l.pull (u ∘ v) = l.pull u ∘ l.pull v ∧
    l.pull (l.push f) = f ∧ l.push (l.pull u) = u := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> funext x <;>
    simp only [push, pull, id_eq, Function.comp_apply, l.oldRoundtrip, l.newRoundtrip]

structure Payload (A : Type) where
  known : A
  unknownFields : ByteArray

def Payload.map (f : A → B) (row : Payload A) : Payload B :=
  ⟨f row.known, row.unknownFields⟩

def positiveData (l : SymmetricEditLens A B) : SymmetricEditLens (Payload A) (Payload B) where
  forward := Payload.map l.forward
  backward := Payload.map l.backward
  oldRoundtrip := by intro a; simp only [Payload.map, l.oldRoundtrip]
  newRoundtrip := by intro b; simp only [Payload.map, l.newRoundtrip]

/-- An old reader may change the known data of a new row. Even repeated
old-reader edits preserve the entire unknown byte string. -/
theorem positiveData_roundtrip (l : SymmetricEditLens A B) (row : Payload B)
    (edit : A → A) :
    ((positiveData l).push (Payload.map edit) row).unknownFields = row.unknownFields ∧
    (positiveData l).forward ((positiveData l).backward row) = row :=
  ⟨rfl, (positiveData l).newRoundtrip row⟩

/-- Stable wire ids denote request coordinates. A mandatory caveat
places an upper bound on the corresponding coordinate. -/
structure Caveat where
  key : Nat
  mustUnderstand : Bool
  ceiling : Nat

structure Schema where
  tags : List Nat
  caveats : List Caveat

inductive SchemaPolarity where
  | positiveData
  | negativeAuthority

/-- No wildcard tags or renaming. Stable wire ids give an injection
which the destination must cover exhaustively. -/
def coversTags (src dst : Schema) : Bool :=
  decide src.tags.Nodup && decide dst.tags.Nodup &&
    src.tags.all (fun tag => dst.tags.contains tag)

def preservesCaveat (dst : Schema) (c : Caveat) : Bool :=
  dst.caveats.any fun d =>
    (d.key == c.key && d.mustUnderstand) && decide (d.ceiling ≤ c.ceiling)

def checkSchema (polarity : SchemaPolarity) (src dst : Schema) : Bool :=
  coversTags src dst &&
    match polarity with
    | .positiveData => src.caveats.isEmpty && dst.caveats.isEmpty
    | .negativeAuthority =>
      dst.tags.all (fun tag => src.tags.contains tag) &&
      src.caveats.all fun c => !c.mustUnderstand || preservesCaveat dst c

theorem exhaustive_tags {p : SchemaPolarity} {src dst : Schema}
    (h : checkSchema p src dst = true) :
    src.tags.Nodup ∧ dst.tags.Nodup ∧ ∀ t ∈ src.tags, t ∈ dst.tags := by
  have cover := (Bool.and_eq_true_iff.mp h).1
  simp only [coversTags, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.contains_iff_mem] at cover
  exact ⟨cover.1.1, cover.1.2, cover.2⟩

theorem mandatory_preserved {src dst : Schema}
    (h : checkSchema .negativeAuthority src dst = true) {c : Caveat}
    (hc : c ∈ src.caveats) (req : c.mustUnderstand = true) :
    ∃ d ∈ dst.caveats, d.key = c.key ∧ d.mustUnderstand = true ∧ d.ceiling ≤ c.ceiling := by
  have hit := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).2).2 c hc
  simp only [req, Bool.not_true, Bool.false_or, preservesCaveat, List.any_eq_true,
    Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hit
  obtain ⟨d, hd, ⟨eq, must⟩, le⟩ := hit
  exact ⟨d, hd, eq, must, le⟩

/-- This refusal is static. It quantifies over every wire key, including
keys unknown to the migrating implementation. -/
theorem negative_authority_drops_caveat_rejected (src dst : Schema) (c : Caveat)
    (hc : c ∈ src.caveats) (req : c.mustUnderstand = true)
    (lost : ∀ d ∈ dst.caveats, d.key = c.key → d.mustUnderstand = false) :
    checkSchema .negativeAuthority src dst = false := by
  cases ok : checkSchema .negativeAuthority src dst with
  | false => rfl
  | true =>
    obtain ⟨d, hd, key, must, _⟩ := mandatory_preserved ok hc req
    rw [lost d hd key] at must
    cases must

/-- Requests use stable coordinates, separate from editable payloads. -/
structure Request where
  tag : Nat
  value : Nat → Nat

def Schema.Allows (s : Schema) (request : Request) : Prop :=
  request.tag ∈ s.tags ∧
    ∀ c ∈ s.caveats, c.mustUnderstand = true → request.value c.key ≤ c.ceiling

def Schema.permit (s : Schema) (request : Request) : Bool :=
  s.tags.contains request.tag &&
    s.caveats.all fun c => !c.mustUnderstand || decide (request.value c.key ≤ c.ceiling)

theorem Schema.permit_sound {s : Schema} {request : Request}
    (ok : s.permit request = true) : s.Allows request := by
  obtain ⟨tag, rest⟩ := Bool.and_eq_true_iff.mp ok
  refine ⟨List.contains_iff_mem.mp tag, ?_⟩
  intro c hc req
  have hit := List.all_eq_true.mp rest c hc
  rw [req] at hit
  exact of_decide_eq_true hit

/-- Authority pulls back. For every request, satisfaction of the new
mandatory caveats implies satisfaction of all previous mandatory caveats. -/
theorem negativeAuthority_contravariant {src dst : Schema}
    (h : checkSchema .negativeAuthority src dst = true) (request : Request)
    (new : dst.Allows request) : src.Allows request := by
  have tags := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).2).1
  refine ⟨List.contains_iff_mem.mp (List.all_eq_true.mp tags _ new.1), ?_⟩
  intro c hc req
  obtain ⟨d, hd, key, must, le⟩ := mandatory_preserved h hc req
  rw [← key]
  exact Nat.le_trans (new.2 d hd must) le

theorem schema_controls :
    let old : Schema := ⟨[1,2], [⟨19,true,8⟩]⟩
    checkSchema .negativeAuthority old ⟨[1,2], [⟨19,true,5⟩]⟩ = true ∧
    checkSchema .negativeAuthority old ⟨[1,2,3], [⟨19,true,5⟩]⟩ = false ∧
    checkSchema .negativeAuthority old ⟨[1,2], [⟨19,true,9⟩]⟩ = false ∧
    checkSchema .negativeAuthority old ⟨[1,2], [⟨19,false,5⟩]⟩ = false ∧
    checkSchema .negativeAuthority old ⟨[1,2], []⟩ = false ∧
    checkSchema .positiveData old ⟨[1,2], []⟩ = false ∧
    checkSchema .positiveData ⟨[1,2], []⟩ ⟨[1], []⟩ = false := by decide

/-! ## On-touch upgrade of exclusive buckets -/

/-- The finite backing table for a set of owned pages. Each access
requires the corresponding exclusive page in this turn's spatial view.
A caller can neither allocate in a hole nor mutate a linear protocol slot. -/
abbrev Buckets (X : Type) := List (NibPath × X)
abbrev BucketMap (X : Type) := NibPath → Option X

inductive Operation (A B : Type) where
  | readOld
  | readNew
  | editOld (change : A → A)
  | editNew (change : B → B)

/-- Each turn supplies the permissions it owns at that time.
The observable result includes the updated row for a successful write
and an explicit miss for a denied or absent bucket. -/
structure Turn (A B : Type) where
  owned : UmemView
  path : NibPath
  op : Operation A B

set_option backward.match.sparseCases false in
def Turn.permitted (turn : Turn A B) : Bool :=
  match guardedExclAt turn.path turn.owned with
  | some (.rwTwistPage _) => true
  | _ => false

/-- Same-schema edits run directly. Old edits on an already migrated
bucket take the edit lens in the reverse direction first. -/
def eagerEdit (l : SymmetricEditLens A B) (op : Operation A B) (b : B) : B × (A ⊕ B) :=
  match op with
  | .readOld => (b, .inl (l.backward b))
  | .readNew => (b, .inr b)
  | .editOld f =>
    let a := f (l.backward b)
    (l.forward a, .inl a)
  | .editNew g =>
    let b' := g b
    (b', .inr b')

/-- A pending old row services an old client directly and converts
only the result. A new client touches the converted row. -/
def lazyEdit (l : SymmetricEditLens A B) (op : Operation A B) :
    (A ⊕ B) → (A ⊕ B) × (A ⊕ B)
  | .inl a =>
    match op with
    | .readOld => (.inr (l.forward a), .inl a)
    | .readNew =>
      let b := l.forward a
      (.inr b, .inr b)
    | .editOld f =>
      let a' := f a
      (.inr (l.forward a'), .inl a')
    | .editNew g =>
      let b' := g (l.forward a)
      (.inr b', .inr b')
  | .inr b =>
    let (b', reply) := eagerEdit l op b
    (.inr b', reply)

def materialize (l : SymmetricEditLens A B) : (A ⊕ B) → B
  | .inl a => l.forward a
  | .inr b => b

theorem lazyEdit_simulates (l : SymmetricEditLens A B) (op : Operation A B) (x : A ⊕ B) :
    eagerEdit l op (materialize l x) =
      (materialize l (lazyEdit l op x).1, (lazyEdit l op x).2) := by
  cases x with
  | inl a => cases op <;> simp only [materialize, eagerEdit, lazyEdit, l.oldRoundtrip]
  | inr b => rfl

variable {X : Type}

def bucketRun (edit : Operation A B → X → X × (A ⊕ B)) :
    BucketMap X → List (Turn A B) → List (Option (A ⊕ B)) × BucketMap X
  | m, [] => ([], m)
  | m, t :: ts =>
    match if t.permitted then m t.path else none with
    | none =>
      let rest := bucketRun edit m ts
      (none :: rest.1, rest.2)
    | some x =>
      let next := edit t.op x
      let rest := bucketRun edit (Aurora.Prelude.updateKey m t.path (some next.1)) ts
      (some next.2 :: rest.1, rest.2)

def materializeMap (l : SymmetricEditLens A B) (m : BucketMap (A ⊕ B)) : BucketMap B :=
  fun k => (m k).map (materialize l)

theorem materialize_update (l : SymmetricEditLens A B) (m : BucketMap (A ⊕ B))
    (k : NibPath) (x : A ⊕ B) :
    materializeMap l (Aurora.Prelude.updateKey m k (some x)) =
      Aurora.Prelude.updateKey (materializeMap l m) k (some (materialize l x)) := by
  funext p
  unfold materializeMap Aurora.Prelude.updateKey
  by_cases hp : p = k <;> simp only [hp, ↓reduceIte, Option.map_some]

/-- Simulation starts on *any* mix of old and new rows, including a
partially completed migration resumed after a previous turn. -/
theorem bucketRun_simulates (l : SymmetricEditLens A B) (m : BucketMap (A ⊕ B))
    (trace : List (Turn A B)) :
    bucketRun (eagerEdit l) (materializeMap l m) trace =
      ((bucketRun (lazyEdit l) m trace).1, materializeMap l (bucketRun (lazyEdit l) m trace).2) := by
  induction trace generalizing m with
  | nil => rfl
  | cons t ts ih =>
    have hit : (if t.permitted then materializeMap l m t.path else none) =
        (if t.permitted then m t.path else none).map (materialize l) := by
      cases t.permitted <;> rfl
    rw [bucketRun, bucketRun, hit]
    cases h : (if t.permitted then m t.path else none) with
    | none => simp only [Option.map_none, ih]
    | some x =>
      simp only [Option.map_some, lazyEdit_simulates, ← materialize_update, ih]

-- Use the constructive path comparison shared by point updates.
local instance : BEq NibPath := ⟨fun p q => decide (p = q)⟩

def inspectRows (rows : Buckets A) (k : NibPath) : Option A := rows.lookup k

/-- The lazy path captures the old backing table in constant time.
Only the first successful access converts a row. -/
def lazyUpgrade (rows : Buckets A) : BucketMap (A ⊕ B) :=
  fun k => (rows.lookup k).map Sum.inl

/-- The reference implementation traverses and converts the entire
backing table before servicing the first request. -/
def eagerUpgrade (l : SymmetricEditLens A B) (rows : Buckets A) : BucketMap B :=
  let migrated := rows.map fun row => (row.1, l.forward row.2)
  fun k => migrated.lookup k

theorem eagerUpgrade_materializes (l : SymmetricEditLens A B) (rows : Buckets A) :
    eagerUpgrade l rows = materializeMap l (lazyUpgrade rows) := by
  funext k
  unfold eagerUpgrade materializeMap lazyUpgrade
  induction rows with
  | nil => rfl
  | cons row rows ih =>
    rcases row with ⟨p, a⟩
    simp only [List.map_cons, List.lookup_cons]
    split
    · rfl
    · exact ih

/-- Full trace equality, including read results, echoed writes, denials
and the entire final observable state. No restriction on path aliasing,
order, edit functions or changes to ownership between turns. -/
theorem lazyUpgrade_obs_eq_eagerUpgrade (l : SymmetricEditLens A B) (rows : Buckets A)
    (trace : List (Turn A B)) :
    let result := bucketRun (lazyEdit l) (lazyUpgrade rows) trace
    (result.1, materializeMap l result.2) =
      bucketRun (eagerEdit l) (eagerUpgrade l rows) trace := by
  rw [eagerUpgrade_materializes]
  exact (bucketRun_simulates l _ _).symm

/-- A client edits only its known fields. Bytes belonging to other
versions remain inside the stored complement. -/
def Turn.payload (t : Turn A B) : Turn (Payload A) (Payload B) :=
  ⟨t.owned, t.path, match t.op with
    | .readOld => .readOld
    | .readNew => .readNew
    | .editOld f => .editOld (Payload.map f)
    | .editNew g => .editNew (Payload.map g)⟩

theorem unknownFields_preserved (l : SymmetricEditLens A B)
    (trace : List (Turn A B)) (m : BucketMap (Payload B)) (k : NibPath) :
    ((bucketRun (eagerEdit (positiveData l)) m (trace.map Turn.payload)).2 k).map
      Payload.unknownFields = (m k).map Payload.unknownFields := by
  induction trace generalizing m with
  | nil => rfl
  | cons t ts ih =>
    rw [List.map_cons, bucketRun]
    cases hit : (if t.payload.permitted then m t.payload.path else none) with
    | none => exact ih m
    | some row =>
      dsimp only
      rw [ih]
      unfold Aurora.Prelude.updateKey
      split
      · rename_i same
        rw [same]
        split at hit
        · rw [hit]
          cases t with
          | mk owned path op => cases op <;> rfl
        · cases hit
      · rfl

/-- A migration is only installed if its wire schema passes the
polarity check. The caller chooses old and new payload codecs. -/
def installUpgrade (src dst : Schema)
    (l : SymmetricEditLens A B) (rows : Buckets (Payload A))
    (trace : List (Turn A B)) :=
  if checkSchema .positiveData src dst then
    some (bucketRun (lazyEdit (positiveData l)) (lazyUpgrade rows) (trace.map Turn.payload))
  else none

theorem installed_unknownFields {src dst : Schema}
    (l : SymmetricEditLens A B) (rows : Buckets (Payload A)) (trace : List (Turn A B))
    (result) (ok : installUpgrade src dst l rows trace = some result) (k : NibPath) :
    (materializeMap (positiveData l) result.2 k).map Payload.unknownFields =
      (inspectRows rows k).map Payload.unknownFields := by
  unfold installUpgrade at ok
  split at ok
  · cases ok
    have sim := congrArg Prod.snd
      (lazyUpgrade_obs_eq_eagerUpgrade (positiveData l) rows (trace.map Turn.payload))
    dsimp only at sim
    rw [sim, unknownFields_preserved, eagerUpgrade_materializes]
    unfold materializeMap lazyUpgrade inspectRows
    cases rows.lookup k <;> rfl
  · cases ok

/-- Switch the known pair's layout. The old reader increments the
first field, an attempted write through a slot is denied, and the new
reader observes just the increment and the original extension bytes. -/
def swapLayout : SymmetricEditLens (Nat × Nat) (Nat × Nat) :=
  ⟨Prod.swap, Prod.swap, fun _ => rfl, fun _ => rfl⟩

theorem migration_controls (bytes : ByteArray) :
    let page : UmemView := .exclLeaf (.rwTwistPage 8)
    let slot : UmemView := .exclLeaf (.soonSlot 0 1)
    let rows : Buckets (Payload (Nat × Nat)) := [([], ⟨(2,7), bytes⟩)]
    let trace : List (Turn (Nat × Nat) (Nat × Nat)) :=
      [⟨page, [], .editOld (fun x => (x.1 + 1, x.2))⟩,
       ⟨slot, [], .editNew (fun _ => (0,0))⟩, ⟨page, [], .readNew⟩]
    (installUpgrade ⟨[1], []⟩ ⟨[1,2], []⟩ swapLayout rows trace).map Prod.fst =
      some [some (.inl ⟨(3,7), bytes⟩), none, some (.inr ⟨(7,3), bytes⟩)] := by rfl

/-! ## Fail-closed authority transactions -/

/-- Representations may change. The request's stable tag and all
coordinates are protected against renaming by the migration. -/
structure AuthorityLens (A B : Type) extends SymmetricEditLens A B where
  oldRequest : A → Request
  newRequest : B → Request
  pullback : ∀ b, oldRequest (backward b) = newRequest b

def AuthorityLens.request (l : AuthorityLens A B) : (A ⊕ B) → Request
  | .inl a => l.oldRequest a
  | .inr b => l.newRequest b

theorem AuthorityLens.materialize_request (l : AuthorityLens A B) (x : A ⊕ B) :
    l.newRequest (materialize l.toSymmetricEditLens x) = l.request x := by
  cases x with
  | inr _ => rfl
  | inl a =>
    have h := l.pullback (l.forward a)
    rw [l.oldRoundtrip] at h
    exact h.symm

/-- Each successful write echoes the committed row, including the
request it carries. Check the whole transaction before publishing
any replies or its new state. Untouched buckets remain unforced. -/
def installAuthority (src dst : Schema) (l : AuthorityLens A B) (rows : Buckets A)
    (trace : List (Turn A B)) :=
  if checkSchema .negativeAuthority src dst then
    let result := bucketRun (lazyEdit l.toSymmetricEditLens) (lazyUpgrade rows) trace
    if result.1.all (fun reply => match reply with
        | none => true
        | some x => dst.permit (l.request x)) then some result else none
  else none

theorem installedAuthority_sound {src dst : Schema} (l : AuthorityLens A B)
    (rows : Buckets A) (trace : List (Turn A B)) (result)
    (ok : installAuthority src dst l rows trace = some result) :
    (∀ x, some x ∈ result.1 →
      let b := materialize l.toSymmetricEditLens x
      dst.Allows (l.newRequest b) ∧ src.Allows (l.oldRequest (l.backward b))) ∧
    (result.1, materializeMap l.toSymmetricEditLens result.2) =
      bucketRun (eagerEdit l.toSymmetricEditLens) (eagerUpgrade l.toSymmetricEditLens rows) trace := by
  unfold installAuthority at ok
  split at ok
  · rename_i passed
    dsimp only at ok
    split at ok
    · rename_i checked
      cases ok
      refine ⟨?_, lazyUpgrade_obs_eq_eagerUpgrade _ _ _⟩
      intro x hx
      have grant : dst.Allows (l.request x) :=
        Schema.permit_sound (List.all_eq_true.mp checked _ hx)
      dsimp only
      rw [l.pullback, l.materialize_request]
      exact ⟨grant, negativeAuthority_contravariant passed _ grant⟩
    · cases ok
  · cases ok

def taggedAuthority : AuthorityLens (Nat × Nat) (Nat × Nat) where
  toSymmetricEditLens := swapLayout
  oldRequest a := ⟨a.1, fun _ => a.2⟩
  newRequest b := ⟨b.2, fun _ => b.1⟩
  pullback _ := rfl

/-- No unchecked operation may pass by preceding a valid final edit. -/
theorem authority_transaction_controls :
    let page : UmemView := .exclLeaf (.rwTwistPage 8)
    let src : Schema := ⟨[4], [⟨2, true, 8⟩]⟩
    let dst : Schema := ⟨[4], [⟨2, true, 5⟩]⟩
    let applyEdit := fun value => installAuthority src dst taggedAuthority [([], (4,2))]
      [⟨page, [], .editNew (fun _ => value)⟩, ⟨page, [], .editOld (fun _ => (4,4))⟩]
    (applyEdit (5,4)).isSome = true ∧
      applyEdit (6,4) = none ∧ applyEdit (5,3) = none :=
  ⟨rfl, rfl, rfl⟩

/-- A request at the new boundary can still be projected to the old
layout. A larger amount, though valid under the old law, is rejected. -/
theorem boundary_authority :
    Schema.Allows ⟨[4], [⟨2, true, 5⟩]⟩ (taggedAuthority.newRequest (5,4)) ∧
    Schema.Allows ⟨[4], [⟨2, true, 8⟩]⟩ (taggedAuthority.oldRequest (4,5)) ∧
    Schema.permit ⟨[4], [⟨2, true, 5⟩]⟩ (taggedAuthority.newRequest (6,4)) = false := by
  have boundary : Schema.Allows ⟨[4], [⟨2, true, 5⟩]⟩ (taggedAuthority.newRequest (5,4)) :=
    Schema.permit_sound rfl
  exact ⟨boundary, negativeAuthority_contravariant rfl _ boundary, rfl⟩

/-! ### A diamond with one inherited authority check

The common base owns the write law. Both parents must preserve its
bank anchor after a store, even when telemetry changes shape.
-/

namespace DiamondWrite

def fields : List SpecDef :=
  [⟨10, "anchor", .ownsBankAnchor 7 [3] 42, 10, []⟩,
   ⟨11, "receipt", .emp, 11, [10]⟩,
   ⟨12, "telemetry", .emp, 12, []⟩]

def edit : SpecMixinLayer := { overrides := [⟨12, "telemetry", .pureRel (.eqExpr (.const 0) (.const 0)), 13, []⟩] }

def store : Aurora.Surface.Core.SurfTerm :=
  .capStore 7 7 (.litCap 3 7 3) (.litAddr 24) (.litWord64 42) 8 (.ret .litUnit)

def obligation : RefineOutline :=
  { nodeId := 13, name := "write", program := some store
    owns := .ownsBankAnchor 7 [3] 40, requires := .emp
    ensures := .emp
    targetSpecIds := [11], status := .openHole "write" .emp }

def checked := dischargeOutline (SpecEnv.ofList fields) 64 obligation

def tele : Telescope :=
  ⟨fields, fun _ => .omega, [checked]⟩

def laws (k : Nat) : ProofTelescope := if k == 3 then tele.writeLaws else []

theorem law_mem {k : Nat} {o : RefineOutline} (h : o ∈ laws k) : o = checked := by
  unfold laws at h
  split at h
  · exact List.mem_singleton.mp h
  · cases h

set_option maxRecDepth 4096 in
theorem certificate : ∃ f, checked.status = .discharged 64 f [11, 10] :=
  ObligationStatus.discharged_of_certified (by decide +kernel)

set_option maxRecDepth 4096 in
theorem accepted :
    tele.Valid ∧ fieldObligationCone checked = [11, 10] ∧
    AdmitsWrite (SpecEnv.ofList fields) laws [0, 1, 2, 3] store := by
  have valid : tele.Valid :=
    ⟨rfl, dischargeOutline_valid (SpecEnv.ofList fields) 64 obligation⟩
  obtain ⟨f, hf⟩ := certificate
  have cone : fieldObligationCone checked = [11, 10] := by rw [fieldObligationCone, hf]; rfl
  refine ⟨valid, cone, ?_⟩
  intro k _ o ho
  obtain rfl := law_mem ho
  exact ⟨dischargeOutline_program _ _ obligation, 64, f, [11, 10], hf, valid.2 checked (.head _) 64 f _ hf⟩

theorem retained :
    ∀ p ∈ diamond.parents 0, ∃ order,
      c4Linearize diamond 2 p = some order ∧
      AdmitsWrite (applySpecMixinLayer (SpecEnv.ofList fields) edit) laws order store := by
  intro p hp
  refine parent_after_disjoint_edit c4_diamond hp tele edit laws store accepted.2.2 ?_
  intro k _ o ho
  rw [law_mem ho, accepted.2.1]
  rfl

def residual : UmemView :=
  match checked.status with
  | .discharged _ frame _ => frame
  | _ => .hole

set_option maxRecDepth 4096 in
/-- The concrete store retains its certificate under the telemetry edit. -/
theorem store_after_edit :
    ValidProofTelescope (SpecEnv.ofList fields) tele.writeLaws ∧
    TelescopeDischargedValid (applySpecMixinLayer (SpecEnv.ofList fields) edit)
      (reopenAffectedObligations edit.allModifiedIds tele.writeLaws) ∧
    OutlineCertificate (applySpecMixinLayer (SpecEnv.ofList fields) edit) checked 64
      residual [11,10] := by
  have valid := accepted.1
  obtain ⟨f, hf⟩ := certificate
  have doneLaw : checked.status = .discharged 64 f (fieldObligationCone checked) := by
    rw [accepted.2.1]
    exact hf
  have keep := fieldObligationCone_reuse tele valid edit checked (.head _) 64 f doneLaw
    (by rw [accepted.2.1]; rfl)
  have cert := keep.2.1
  rw [accepted.2.1] at cert
  unfold residual
  rw [hf]
  exact ⟨valid.2, (mixin_override_preserves_disjoint_cones _ edit _ valid.2).1, cert⟩

open Aurora.Lithium

def anchor (n : UInt64) := ExclKind.anchoredCell (u64ToBytes8 n)

def holdSlot (i : Nib) : UmemView :=
  if i = 3 then .hole else if i = 4 then .exclLeaf (.soonSlot 9 1) else .hole

def owned : UmemView :=
  .capNode 0 0 7 (fun i => if i = 3 then .exclLeaf (anchor 40) else .hole)

def holdFrame : UmemView := .capNode 0 0 7 holdSlot

def combined : UmemView :=
  .capNode 0 0 7 (fun i => if i = 3 then .exclLeaf (anchor 40) else holdSlot i)

/-- The write changes exactly the bank anchor, in the owned part and in the
whole. The sibling one-shot continuation stays in the frame at its generation. -/
theorem framed_store :
    viewOp owned holdFrame = some combined ∧
    viewOp (writeExcl [3] (some (anchor 42)) owned) holdFrame =
      some (writeExcl [3] (some (anchor 42)) combined) ∧
    guardedExclAt [3] (writeExcl [3] (some (anchor 42)) combined) = some (anchor 42) ∧
    guardedExclAt [4] (writeExcl [3] (some (anchor 42)) combined) = some (.soonSlot 9 1) := by
  have split : viewOp owned holdFrame = some combined := by
    refine viewOp_capNode_of_slots _ _ _ _ _ _ ?_
    intro i
    by_cases h : i = 3
    · subst i; rfl
    · simp only [h, ↓reduceIte, viewOp_hole_left]
  exact ⟨split, viewOp_writeExcl [3] (some (anchor 42)) owned holdFrame combined (anchor 40) rfl split,
    rfl, rfl⟩

end DiamondWrite

end Aurora.OS.Evolution
