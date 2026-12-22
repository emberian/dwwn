module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/
public import Aurora.Lithium.Verify
public import Aurora.Lithium.PreView

/-!
# Program obligations

An obligation with an implementation is a triple about `evalSem` of the
elaborated body. `MachineSat` reads its contracts on the heap of the machine
model: an anchor in bank `b` at radix path `p` is the aligned word at address
`8 * p` of space `b`, a slot is the slot of that index at its one path, and
variable `i` of a pure relation is word `i` of the encoded result. Contracts
about sensory cells, twist pages, reuse credits and wands have no reading for
programs and are refused.

`checkProg` turns the contracts into cells and tokens, runs the symbolic
executor on the body and accepts when nothing is left to prove. Both arms of
every branch are checked, also under a literal condition. An obligation with
no implementation is an entailment between assertions, decided by `evalLi`.
-/
public section
namespace Aurora.Lithium
open Aurora.Core Aurora.Core.Umem Aurora.Core.Syntax Aurora.Core.Spatial Aurora.Surface.Core
open Sym ObligationCone

/-! ## Contracts on the machine heap -/

/-- The word a radix path names. -/
@[expose] def wordAt (p : NibPath) : BitVec 64 := BitVec.ofNat 64 (8 * radixValue p)

/-- The path is the one the machine model uses for that word. -/
@[expose] def canonicalPath (p : NibPath) : Bool :=
  decide (radix (radixValue p) = p) && decide (8 * radixValue p < 2 ^ 64)

@[expose] def MachineSat (results : Array UInt64) : UmemView → LiAssertion → Prop
  | w, .emp => w = .hole
  | w, .pureEq a b => a = b ∧ w = .hole
  | w, .pureRel c => (c.bindLoads results).Valid ∧ w = .hole
  | w, .ownsAnchor p r =>
    canonicalPath p = true ∧ Owns [.word ⟨0, wordAt p, r.toBitVec⟩] w
  | w, .ownsBankAnchor b p r =>
    canonicalPath p = true ∧ Owns [.word ⟨b, wordAt p, r.toBitVec⟩] w
  | w, .ownsSoonSlot p i g => p = slotPath i ∧ Owns [.slot ⟨i, g, .free⟩] w
  | w, .ownsParked p i g => p = slotPath i ∧ Owns [.slot ⟨i, g, .parked⟩] w
  | w, .ownsLease p i g => p = slotPath i ∧ Owns [.slot ⟨i, g, .leased⟩] w
  | w, .sep P Q => ∃ x y, viewOp x y = some w ∧ MachineSat results x P ∧ MachineSat results y Q
  | _, _ => False

structure Footprint where
  cells : List Cell := []
  tokens : List SlotToken := []
  claims : List PureClaim := []

@[expose] def Footprint.atoms (f : Footprint) : List Atom :=
  f.cells.map .word ++ f.tokens.map .slot

@[expose] def LiAssertion.footprint : LiAssertion → Option Footprint
  | .emp => some {}
  | .pureEq a b => if a = b then some {} else none
  | .pureRel c => some { claims := [c] }
  | .ownsAnchor p r =>
    if canonicalPath p then some { cells := [⟨0, wordAt p, r.toBitVec⟩] } else none
  | .ownsBankAnchor b p r =>
    if canonicalPath p then some { cells := [⟨b, wordAt p, r.toBitVec⟩] } else none
  | .ownsSoonSlot p i g => if p = slotPath i then some { tokens := [⟨i, g, .free⟩] } else none
  | .ownsParked p i g => if p = slotPath i then some { tokens := [⟨i, g, .parked⟩] } else none
  | .ownsLease p i g => if p = slotPath i then some { tokens := [⟨i, g, .leased⟩] } else none
  | .sep P Q => do
    let x ← P.footprint
    let y ← Q.footprint
    return ⟨x.cells ++ y.cells, x.tokens ++ y.tokens, x.claims ++ y.claims⟩
  | _ => none

private theorem atoms_append (x y : Footprint) :
    (Footprint.atoms ⟨x.cells ++ y.cells, x.tokens ++ y.tokens, x.claims ++ y.claims⟩).Perm
      (x.atoms ++ y.atoms) := by
  simp only [Footprint.atoms, List.map_append, List.append_assoc]
  exact List.Perm.append_left _ (List.perm_append_comm_assoc _ _ _)

/-- A footprint is all that a contract says about the machine heap. -/
theorem footprint_iff (results : Array UInt64) : (A : LiAssertion) → {f : Footprint} →
    (w : UmemView) → A.footprint = some f →
    (MachineSat results w A ↔ (∀ c ∈ f.claims, (c.bindLoads results).Valid) ∧ Owns f.atoms w)
  | .emp, f, w, h => by
    cases h
    exact ⟨fun hw => ⟨fun _ hc => (nomatch hc), hw⟩, fun hw => hw.2⟩
  | .pureEq a b, f, w, h => by
    simp only [LiAssertion.footprint] at h
    split at h
    · next e => cases h; exact ⟨fun hw => ⟨fun _ hc => (nomatch hc), hw.2⟩, fun hw => ⟨e, hw.2⟩⟩
    · cases h
  | .pureRel c, f, w, h => by
    cases h
    refine ⟨fun hw => ⟨fun d hd => ?_, hw.2⟩, fun hw => ⟨hw.1 c (.head _), hw.2⟩⟩
    rw [List.mem_singleton.mp hd]
    exact hw.1
  | .ownsAnchor p r, f, w, h => by
    simp only [LiAssertion.footprint] at h
    split at h
    · next e => cases h; exact ⟨fun hw => ⟨fun _ hc => (nomatch hc), hw.2⟩, fun hw => ⟨e, hw.2⟩⟩
    · cases h
  | .ownsBankAnchor b p r, f, w, h => by
    simp only [LiAssertion.footprint] at h
    split at h
    · next e => cases h; exact ⟨fun hw => ⟨fun _ hc => (nomatch hc), hw.2⟩, fun hw => ⟨e, hw.2⟩⟩
    · cases h
  | .ownsSoonSlot p i g, f, w, h => by
    simp only [LiAssertion.footprint] at h
    split at h
    · next e => cases h; exact ⟨fun hw => ⟨fun _ hc => (nomatch hc), hw.2⟩, fun hw => ⟨e, hw.2⟩⟩
    · cases h
  | .ownsParked p i g, f, w, h => by
    simp only [LiAssertion.footprint] at h
    split at h
    · next e => cases h; exact ⟨fun hw => ⟨fun _ hc => (nomatch hc), hw.2⟩, fun hw => ⟨e, hw.2⟩⟩
    · cases h
  | .ownsLease p i g, f, w, h => by
    simp only [LiAssertion.footprint] at h
    split at h
    · next e => cases h; exact ⟨fun hw => ⟨fun _ hc => (nomatch hc), hw.2⟩, fun hw => ⟨e, hw.2⟩⟩
    · cases h
  | .sep P Q, f, w, h => by
    obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨y, hy, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    constructor
    · rintro ⟨u, v, huv, hu, hv⟩
      obtain ⟨cu, ou⟩ := (footprint_iff results P u hx).mp hu
      obtain ⟨cv, ov⟩ := (footprint_iff results Q v hy).mp hv
      refine ⟨fun c hc => ?_, (ou.append ov huv).perm (atoms_append x y).symm⟩
      exact (List.mem_append.mp hc).elim (cu c) (cv c)
    · rintro ⟨claims, owns⟩
      obtain ⟨u, v, ou, ov, huv⟩ := (owns.perm (atoms_append x y)).divide
      exact ⟨u, v, huv,
        (footprint_iff results P u hx).mpr ⟨fun c hc => claims c (List.mem_append_left _ hc), ou⟩,
        (footprint_iff results Q v hy).mpr ⟨fun c hc => claims c (List.mem_append_right _ hc), ov⟩⟩

/-! ## The triple -/

/-- For every machine with at least `meter` units left whose owned heap
satisfies `pre`, and every frame, evaluating the elaborated body returns, the
frame is intact and the owned heap satisfies `post` at the returned words.
Nothing owned is left over. -/
@[expose] def ProgHoare (meter : Nat) (body : SurfTerm) (pre post : LiAssertion) : Prop :=
  ∃ e : ElaboratedTerm [], elabSurfTerm [] body = .ok e ∧
    ∀ (s : MachineState) (own frame total : UmemView),
      MachineSat #[] own pre → meter ≤ s.meter →
      viewOp own frame = some total → concreteUmemHeapModel.realizes s total →
      ∃ (v : e.ty.toCore.denote) (s' : MachineState) (own' total' : UmemView),
        (evalSem .nil .nil s e.term).1 = .ok v s' ∧
        viewOp own' frame = some total' ∧ concreteUmemHeapModel.realizes s' total' ∧
        concreteUmemHeapModel.intact frame s s' ∧ s.meter ≤ s'.meter + meter ∧
        MachineSat (e.ty.toCore.encodeWords v).toArray own' post

/-- The body of a triple is well typed with exact use of its bindings, and a
public result does not depend on hidden data. -/
theorem ProgHoare.admitted {meter : Nat} {body : SurfTerm} {pre post : LiAssertion}
    (h : ProgHoare meter body pre post) :
    ∃ e, elabSurfTerm [] body = .ok e ∧ e.term.exactBindings = true ∧
      (e.sec = .pub → e.term.isIfcSafe = true) :=
  let ⟨e, he, _⟩ := h
  ⟨e, he, elabSurfTerm_exact he, fun hp => elabSurfTerm_ifc he hp⟩

@[expose] def ProgEntails (meter : Nat) (program : Option SurfTerm) (pre post : LiAssertion) :
    Prop :=
  match program with
  | none => ∀ v, LiSat v pre → ∃ owned frame, viewOp owned frame = some v ∧
      LiSat owned post ∧ hasExcl frame = false
  | some body => ProgHoare meter body pre post

/-- Some heap satisfies the precondition, in the reading that applies. -/
@[expose] def PreInhabited (program : Option SurfTerm) (pre : LiAssertion) : Prop :=
  match program with
  | none => ∃ v, LiSat v pre
  | some _ => ∃ v, MachineSat #[] v pre

/-! ## The check -/

/-- Accept a final state that is exactly the footprint. The result must be a
ground value, on which the pure claims are decided. -/
@[expose] def meets {ty : Ty stdAlgSig} (budget : Nat) (post : Footprint) :
    SVal ty → Ctx → Option (List Obl) := fun v c =>
  if v.bounded 0 = true ∧ c.spent ≤ budget ∧ c.slots.isPerm post.tokens = true ∧
      post.claims.all (fun q =>
        (q.bindLoads (ty.encodeWords (v.den fun _ => 0)).toArray).check budget) = true then
    (matchCells [] c.path (post.cells.map fun x => ⟨x.space, .lit x.addr, .lit x.val⟩) c.heap).bind
      fun r => if r.1.isEmpty then some r.2 else none
  else none

@[expose] def checkBody (budget : Nat) (body : SurfTerm) (pre post : LiAssertion) :
    Option (List Obl) := do
  let p ← pre.footprint
  let q ← post.footprint
  if p.claims.all (fun c => (c.bindLoads #[]).check budget) && p.atoms.all Atom.aligned &&
      (joinAtoms p.atoms).isSome then
    match elabSurfTerm [] body with
    | .error _ => none
    | .ok e =>
      sexec e.term .nil .nil
        { heap := p.cells.map fun x => ⟨x.space, .lit x.addr, .lit x.val⟩
          path := [], nv := 0, spent := 0, budget, loops := [], slots := p.tokens, bothArms := true }
        (meets budget q)
  else none

@[expose] def checkProg (budget : Nat) (program : Option SurfTerm)
    (pre post : LiAssertion) : Option (UmemView × Nat) :=
  match program with
  | some body => if checkBody budget body pre post = some [] then some (.hole, budget) else none
  | none => (synthCheckedPreView budget pre).bind fun v => evalLiNoExclDrop budget v post

private theorem ground_cells (ρ : Val) (cs : List Cell) :
    heapDen ρ (cs.map fun x => ⟨x.space, .lit x.addr, .lit x.val⟩) = cs := by
  rw [heapDen, List.map_map]
  exact List.map_id cs

private theorem meets_sound {ty : Ty stdAlgSig} {budget M : Nat} {ρ : Val} {A : LiAssertion}
    {post : Footprint} (hpost : A.footprint = some post) :
    KSound 0 M ρ (meets (ty := ty) budget post)
      (fun v s w => M ≤ s.meter + budget ∧ MachineSat (ty.encodeWords v).toArray w A) := by
  intro v c os hk all _ ρ' s w _ sat
  unfold meets at hk
  split at hk
  · next guards =>
    obtain ⟨ground, spent, slots, claims⟩ := guards
    obtain ⟨r, hr, hk⟩ := Option.bind_eq_some_iff.mp hk
    split at hk
    · next empty =>
      cases hk
      have same : v.den ρ' = v.den fun _ => 0 :=
        SVal.den_congr (n := 0) (fun _ h => absurd h (Nat.not_lt_zero _)) v ground
      have perm := matchCells_sound hr all sat.path
      rw [ground_cells, List.isEmpty_iff.mp empty, show heapDen ρ' [] = [] from rfl,
        List.append_nil] at perm
      refine ⟨Nat.le_trans sat.meter (Nat.add_le_add_left spent _),
        (footprint_iff _ A w hpost).mpr ⟨fun q hq => ?_, ?_⟩⟩
      · rw [same]
        exact PureClaim.check_sound _ budget (List.all_eq_true.mp claims q hq)
      · exact (sat.owns.perm (ownDen_perm perm)).perm
          (((List.isPerm_iff.mp slots).map _).append_left _)
    · cases hk
  · cases hk

theorem checkBody_sound {budget : Nat} {body : SurfTerm} {pre post : LiAssertion}
    (h : checkBody budget body pre post = some []) :
    (∃ v, MachineSat #[] v pre) ∧ ProgHoare budget body pre post := by
  obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨q, hq, h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  case isFalse => cases h
  next guards =>
  simp only [Bool.and_eq_true] at guards
  obtain ⟨⟨claims, aligned⟩, joined⟩ := guards
  obtain ⟨heap, hheap⟩ := Option.isSome_iff_exists.mp joined
  refine ⟨⟨heap, (footprint_iff _ pre heap hp).mpr ⟨fun c hc =>
    PureClaim.check_sound _ budget (List.all_eq_true.mp claims c hc),
    Owns.of_join aligned hheap⟩⟩, ?_⟩
  split at h
  · cases h
  · next e he =>
    refine ⟨e, he, fun s own frame total hpre meter split real => ?_⟩
    have wp := sexec_sound e.term .nil .nil _ _ [] h allHold_nil s.meter (fun _ => 0) s own _
      ⟨by
        rw [ownDen, ground_cells]
        exact ((footprint_iff _ pre own hp).mp hpre).2, (fun _ hx => nomatch hx),
        Nat.le_add_right _ _, meter⟩ (meets_sound hq) frame total split real
    dsimp only at wp
    obtain ⟨own', total', hs, hr, hi, v, s', out, sat⟩ := wp
    have run : (evalSem .nil .nil s e.term).1 = .ok v s' := out
    rw [out] at hr hi
    exact ⟨v, s', own', total', run, hs, hr, hi, sat⟩

/-- A successful automatic judgment always has a pre-state. Even false
arithmetic premises cannot produce a vacuous success. -/
theorem checkProg_inhabited (budget : Nat) (program : Option SurfTerm)
    (pre post : LiAssertion) (left : UmemView) (rem : Nat)
    (h : checkProg budget program pre post = some (left, rem)) : PreInhabited program pre := by
  cases program with
  | some body =>
    simp only [checkProg] at h
    split at h
    · next ok => exact (checkBody_sound ok).1
    · cases h
  | none =>
    obtain ⟨s, hs, _⟩ := Option.bind_eq_some_iff.mp h
    exact ⟨s, (synthCheckedPreView_sound budget pre s hs).2⟩

theorem checkProg_sound (budget : Nat) (program : Option SurfTerm)
    (pre post : LiAssertion) (left : UmemView) (rem : Nat)
    (h : checkProg budget program pre post = some (left, rem)) :
    ProgEntails budget program pre post := by
  cases program with
  | some body =>
    simp only [checkProg] at h
    split at h
    · next ok => exact (checkBody_sound ok).2
    · cases h
  | none =>
    obtain ⟨s, hs, hv⟩ := Option.bind_eq_some_iff.mp h
    exact evalLiNoExclDrop_transfer pre post budget s left rem
      (synthCheckedPreView_sound budget pre s hs).1 hv

end Aurora.Lithium
