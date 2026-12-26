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
variable `i` of a pure relation is word `i` of the encoded result. The machine
keeps the generation of a slot in a 64-bit register, so a slot contract names a
generation below `2 ^ 64`. Contracts about sensory cells, twist pages, reuse
credits and wands have no reading for programs and are refused.

Every view that satisfies a contract is then the owned heap of a machine
(`MachineSat.realizable`), and an accepted program comes with such a view and
a machine at every meter that realizes it (`PreInhabited`).

`checkProg` turns the contracts into cells and tokens, runs the symbolic
executor on the body and accepts when nothing is left to prove. Both arms of
every branch are checked, also under a literal condition. An obligation with
no implementation is an entailment between assertions, decided by `evalLi`.
-/
public section
set_option autoImplicit false
set_option backward.match.sparseCases false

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
  | w, .ownsSoonSlot p i g => p = slotPath i ∧ g < 2 ^ 64 ∧ Owns [.slot ⟨i, g, .free⟩] w
  | w, .ownsParked p i g => p = slotPath i ∧ g < 2 ^ 64 ∧ Owns [.slot ⟨i, g, .parked⟩] w
  | w, .ownsLease p i g => p = slotPath i ∧ g < 2 ^ 64 ∧ Owns [.slot ⟨i, g, .leased⟩] w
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
  | .ownsSoonSlot p i g =>
    if p = slotPath i ∧ g < 2 ^ 64 then some { tokens := [⟨i, g, .free⟩] } else none
  | .ownsParked p i g =>
    if p = slotPath i ∧ g < 2 ^ 64 then some { tokens := [⟨i, g, .parked⟩] } else none
  | .ownsLease p i g =>
    if p = slotPath i ∧ g < 2 ^ 64 then some { tokens := [⟨i, g, .leased⟩] } else none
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
    · next e =>
      cases h
      exact ⟨fun hw => ⟨fun _ hc => (nomatch hc), hw.2.2⟩, fun hw => ⟨e.1, e.2, hw.2⟩⟩
    · cases h
  | .ownsParked p i g, f, w, h => by
    simp only [LiAssertion.footprint] at h
    split at h
    · next e =>
      cases h
      exact ⟨fun hw => ⟨fun _ hc => (nomatch hc), hw.2.2⟩, fun hw => ⟨e.1, e.2, hw.2⟩⟩
    · cases h
  | .ownsLease p i g, f, w, h => by
    simp only [LiAssertion.footprint] at h
    split at h
    · next e =>
      cases h
      exact ⟨fun hw => ⟨fun _ hc => (nomatch hc), hw.2.2⟩, fun hw => ⟨e.1, e.2, hw.2⟩⟩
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

/-- The slot generations of a footprint are values of a 64-bit register. -/
theorem footprint_gens : (A : LiAssertion) → {f : Footprint} → A.footprint = some f →
    ∀ t ∈ f.tokens, t.gen < 2 ^ 64
  | .emp, f, h => by
    cases h
    exact fun _ ht => (nomatch ht)
  | .pureEq a b, f, h => by
    simp only [LiAssertion.footprint] at h
    split at h
    · cases h
      exact fun _ ht => (nomatch ht)
    · cases h
  | .pureRel c, f, h => by
    cases h
    exact fun _ ht => (nomatch ht)
  | .ownsAnchor p r, f, h => by
    simp only [LiAssertion.footprint] at h
    split at h
    · cases h
      exact fun _ ht => (nomatch ht)
    · cases h
  | .ownsBankAnchor b p r, f, h => by
    simp only [LiAssertion.footprint] at h
    split at h
    · cases h
      exact fun _ ht => (nomatch ht)
    · cases h
  | .ownsSoonSlot p i g, f, h => by
    simp only [LiAssertion.footprint] at h
    split at h
    · next e =>
      cases h
      intro t ht
      obtain rfl := List.mem_singleton.mp ht
      exact e.2
    · cases h
  | .ownsParked p i g, f, h => by
    simp only [LiAssertion.footprint] at h
    split at h
    · next e =>
      cases h
      intro t ht
      obtain rfl := List.mem_singleton.mp ht
      exact e.2
    · cases h
  | .ownsLease p i g, f, h => by
    simp only [LiAssertion.footprint] at h
    split at h
    · next e =>
      cases h
      intro t ht
      obtain rfl := List.mem_singleton.mp ht
      exact e.2
    · cases h
  | .sep P Q, f, h => by
    obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨y, hy, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    intro t ht
    exact (List.mem_append.mp ht).elim (footprint_gens P hx t) (footprint_gens Q hy t)

/-- A contract that some view satisfies has a footprint. -/
theorem MachineSat.footprint_some (results : Array UInt64) : (A : LiAssertion) →
    (w : UmemView) → MachineSat results w A → ∃ f, A.footprint = some f
  | .emp, _, _ => ⟨{}, rfl⟩
  | .pureEq a b, _, h => ⟨{}, by simp only [LiAssertion.footprint, ite_eq_left h.1]⟩
  | .pureRel c, _, _ => ⟨{ claims := [c] }, rfl⟩
  | .ownsAnchor p r, _, h =>
    ⟨{ cells := [⟨0, wordAt p, r.toBitVec⟩] }, by
      simp only [LiAssertion.footprint, ite_eq_left h.1]⟩
  | .ownsBankAnchor b p r, _, h =>
    ⟨{ cells := [⟨b, wordAt p, r.toBitVec⟩] }, by
      simp only [LiAssertion.footprint, ite_eq_left h.1]⟩
  | .ownsSoonSlot p i g, _, h =>
    ⟨{ tokens := [⟨i, g, .free⟩] }, by
      simp only [LiAssertion.footprint,
        ite_eq_left (show p = slotPath i ∧ g < 2 ^ 64 from ⟨h.1, h.2.1⟩)]⟩
  | .ownsParked p i g, _, h =>
    ⟨{ tokens := [⟨i, g, .parked⟩] }, by
      simp only [LiAssertion.footprint,
        ite_eq_left (show p = slotPath i ∧ g < 2 ^ 64 from ⟨h.1, h.2.1⟩)]⟩
  | .ownsLease p i g, _, h =>
    ⟨{ tokens := [⟨i, g, .leased⟩] }, by
      simp only [LiAssertion.footprint,
        ite_eq_left (show p = slotPath i ∧ g < 2 ^ 64 from ⟨h.1, h.2.1⟩)]⟩
  | .sep P Q, _, h => by
    obtain ⟨x, y, _, hx, hy⟩ := h
    obtain ⟨fx, hfx⟩ := MachineSat.footprint_some results P x hx
    obtain ⟨fy, hfy⟩ := MachineSat.footprint_some results Q y hy
    exact ⟨_, Option.bind_eq_some_iff.mpr
      ⟨fx, hfx, Option.bind_eq_some_iff.mpr ⟨fy, hfy, rfl⟩⟩⟩
  | .holdsSensory _ _, _, h => False.elim h
  | .ownsTwistPage _ _, _, h => False.elim h
  | .ownsReuseCredit _ _, _, h => False.elim h
  | .wand _ _, _, h => False.elim h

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

/-- An implemented obligation has one owned view that can be realized with
any initial meter. These are the machine and split premises of `ProgHoare`.
An assertion-only obligation retains its ordinary view semantics. -/
@[expose] def PreInhabited (program : Option SurfTerm) (pre : LiAssertion) : Prop :=
  match program with
  | none => ∃ v, LiSat v pre
  | some _ => ∃ own, MachineSat #[] own pre ∧
      ∀ meter, ∃ (s : MachineState) (frame total : UmemView), s.meter = meter ∧
        viewOp own frame = some total ∧ concreteUmemHeapModel.realizes s total

/-- Assigned slots use generation/status register pairs. Status one
satisfies the live requirement for all three ownership phases. -/
private def generationWord : UmemView → BitVec 64
  | .exclLeaf (.soonSlot _ g)
  | .exclLeaf (.parkedSlot _ g)
  | .exclLeaf (.inFlightLease _ g) => BitVec.ofNat 64 g
  | _ => 0

private def Footprint.machine (f : Footprint) (own : UmemView) (meter : Nat) : MachineState where
  pc := 0
  regs := fun r => if r % 2 = 1 then 1 else generationWord (focus (slotPath (r / 2)) own)
  mem := fun sp addr =>
    ((f.cells.find? fun c => decide (c.space = sp ∧ c.addr = addr)).map Cell.val).getD 0
  transcript := []
  squeezeCursor := 0
  meter := meter

/-- Disjoint ownership makes a lookup by bank and address unambiguous.
The generation check makes each register encoding exact. -/
private theorem Footprint.machine_realizes {f : Footprint} {own : UmemView} (meter : Nat)
    (owned : Owns f.atoms own)
    (fits : f.tokens.all (fun t => decide (t.gen < 2 ^ 64)) = true) :
    concreteUmemHeapModel.realizes (f.machine own meter) own := by
  unfold Footprint.atoms at owned
  obtain ⟨words, slots, hw, hs, joined⟩ := owned.divide
  refine realizes_join (CellsSat.realized hw ?_) (Owns.realized hs ?_) joined
  · rintro ⟨sp, addr, val⟩ hc
    change ((f.cells.find? fun c => decide (c.space = sp ∧ c.addr = addr)).map Cell.val).getD 0 = val
    cases hit : f.cells.find? (fun c => decide (c.space = sp ∧ c.addr = addr)) with
    | none =>
      exact False.elim (List.find?_eq_none.mp hit _ hc (decide_eq_true ⟨rfl, rfl⟩))
    | some c =>
      obtain ⟨sp', addr', val'⟩ := c
      have key : sp' = sp ∧ addr' = addr :=
        of_decide_eq_true (List.find?_some (p := fun c : Cell =>
          decide (c.space = sp ∧ c.addr = addr)) hit)
      obtain ⟨rfl, rfl⟩ := key
      exact CellsSat.value_unique hw hw (List.mem_of_find?_eq_some hit) hc
  · intro a ha _
    obtain ⟨⟨i, g, ph⟩, ht, rfl⟩ := List.mem_map.mp ha
    have atSlot : focus (slotPath i) own = .exclLeaf (SlotToken.kind ⟨i, g, ph⟩) :=
      (owned.owned (List.mem_append_right _ (List.mem_map_of_mem (f := Atom.slot) ht))).2
    have bound : g < 2 ^ 64 := of_decide_eq_true (List.all_eq_true.mp fits _ ht)
    have gen : ((f.machine own meter).regs (2 * i)).toNat = g := by
      have even : 2 * i % 2 = 0 := by omega
      have index : 2 * i / 2 = i := by omega
      simp only [machine, even, Nat.zero_ne_one, ↓reduceIte, index, atSlot]
      cases ph <;> simp only [SlotToken.kind, generationWord, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound]
    have live : (f.machine own meter).regs (2 * i + 1) = 1 := by
      have odd : (2 * i + 1) % 2 = 1 := by omega
      simp only [machine, odd, ↓reduceIte]
    cases ph with
    | free => exact .soon i g gen live
    | parked => exact .parked i g gen live
    | leased => exact .dma i g gen (.inl live)

/-- Every view that satisfies a contract is the owned heap of a machine, at any
meter. The bound on generations in `MachineSat` is what makes this hold: a view
owning the free slot `0` at generation `2 ^ 64` is the heap of no machine,
since `Models.soon` reads that generation as the value of register `0`. -/
theorem MachineSat.realizable {results : Array UInt64} {own : UmemView} {A : LiAssertion}
    (h : MachineSat results own A) (meter : Nat) :
    ∃ s : MachineState, s.meter = meter ∧ concreteUmemHeapModel.realizes s own := by
  obtain ⟨f, hf⟩ := MachineSat.footprint_some results A own h
  exact ⟨f.machine own meter, rfl,
    Footprint.machine_realizes meter ((footprint_iff results A own hf).mp h).2
      (List.all_eq_true.mpr fun t ht => decide_eq_true (footprint_gens A hf t ht))⟩

/-- A triple whose precondition is inhabited has a run: on a machine with
exactly `meter` units the body returns within the meter, and the owned heap at
the end satisfies the postcondition. -/
theorem ProgHoare.runs {meter : Nat} {body : SurfTerm} {pre post : LiAssertion}
    (h : ProgHoare meter body pre post) (inh : PreInhabited (some body) pre) :
    ∃ (e : ElaboratedTerm []) (s : MachineState) (v : e.ty.toCore.denote)
      (s' : MachineState) (own' : UmemView),
      elabSurfTerm [] body = .ok e ∧ s.meter = meter ∧
      (evalSem .nil .nil s e.term).1 = .ok v s' ∧ s.meter ≤ s'.meter + meter ∧
      MachineSat (e.ty.toCore.encodeWords v).toArray own' post := by
  obtain ⟨e, he, run⟩ := h
  obtain ⟨own, sat, funds⟩ := inh
  obtain ⟨s, frame, total, hm, split, real⟩ := funds meter
  obtain ⟨v, s', own', total', out, _, _, _, spent, post'⟩ :=
    run s own frame total sat (Nat.le_of_eq hm.symm) split real
  exact ⟨e, s, v, s', own', he, hm, out, spent, post'⟩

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

private theorem sprop_eval_iff (ρ : Val) : (p : SProp) → (p.eval ρ = true ↔ p.den ρ)
  | .tt => ⟨fun _ => trivial, fun _ => rfl⟩
  | .ff => ⟨fun h => Bool.false_ne_true h, fun h => False.elim h⟩
  | .eq _ _ => beq_iff_eq
  | .ult _ _ => Iff.rfl
  | .not q => by
    constructor
    · intro h hq
      have hFalse : q.eval ρ = false := by
        cases hqEval : q.eval ρ <;> simp [SProp.eval, hqEval] at h ⊢
      have hTrue : q.eval ρ = true := (sprop_eval_iff ρ q).mpr hq
      exact Bool.false_ne_true (hFalse.symm.trans hTrue)
    · intro hnq
      cases hq : q.eval ρ with
      | false => simp [SProp.eval, hq]
      | true => exact False.elim (hnq ((sprop_eval_iff ρ q).mp hq))

/-- Extract an explicit finite upper bound on logical variable `0` from path hypotheses
when it lies within `budget`. -/
@[expose] def findVar0UpperBound (budget : Nat) : List SProp → Option Nat
  | [] => none
  | h :: rest =>
    match h with
    | .not (.ult (.lit b) (.var 0)) =>
      if b.toNat ≤ budget then some b.toNat else findVar0UpperBound budget rest
    | .ult (.var 0) (.lit b) =>
      if 0 < b.toNat ∧ b.toNat - 1 ≤ budget then some (b.toNat - 1)
      else findVar0UpperBound budget rest
    | _ => findVar0UpperBound budget rest

private theorem findVar0UpperBound_sound {budget lim : Nat} {hyps : List SProp} {ρ : Val}
    (hFind : findVar0UpperBound budget hyps = some lim)
    (hHyps : ∀ p ∈ hyps, p.den ρ) :
    (ρ 0).toNat ≤ lim := by
  induction hyps with
  | nil => cases hFind
  | cons hd tl ih =>
    have hHd := hHyps hd (.head _)
    have hTl : ∀ p ∈ tl, p.den ρ := fun p hp => hHyps p (.tail _ hp)
    dsimp only [findVar0UpperBound] at hFind
    cases hd with
    | tt | ff | eq _ _ => exact ih hFind hTl
    | ult a b =>
      cases a with
      | lit _ | bin _ _ _ | mask _ _ => exact ih hFind hTl
      | var idx =>
        cases idx with
        | succ _ => exact ih hFind hTl
        | zero =>
          cases b with
          | var _ | bin _ _ _ | mask _ _ => exact ih hFind hTl
          | lit bv =>
            change (if 0 < bv.toNat ∧ bv.toNat - 1 ≤ budget then some (bv.toNat - 1)
              else findVar0UpperBound budget tl) = some lim at hFind
            by_cases hc : 0 < bv.toNat ∧ bv.toNat - 1 ≤ budget
            · rw [ite_eq_left hc] at hFind
              cases hFind
              have hLt : (ρ 0).toNat < bv.toNat := of_decide_eq_true hHd
              omega
            · rw [ite_eq_right hc] at hFind
              exact ih hFind hTl
    | not inner =>
      cases inner with
      | tt | ff | eq _ _ | not _ => exact ih hFind hTl
      | ult a b =>
        cases a with
        | var _ | bin _ _ _ | mask _ _ => exact ih hFind hTl
        | lit bv =>
          cases b with
          | lit _ | bin _ _ _ | mask _ _ => exact ih hFind hTl
          | var idx =>
            cases idx with
            | succ _ => exact ih hFind hTl
            | zero =>
              by_cases hc : bv.toNat ≤ budget
              · simp only [hc, ↓reduceIte, Option.some.injEq] at hFind
                have hNotLt : ¬ (bv.toNat < (ρ 0).toNat) := fun hLt =>
                  hHd (decide_eq_true hLt)
                omega
              · simp only [hc, ↓reduceIte] at hFind
                exact ih hFind hTl

@[expose] def evalOblAt (o : Obl) (ρ : Val) : Bool :=
  !(o.hyps.all (fun p => p.eval ρ)) || o.goal.eval ρ

private theorem evalOblAt_sound {n : Nat} {o : Obl} {ρ₀ ρ : Val}
    (hHypsB : o.hyps.all (fun p => p.bounded n) = true)
    (hGoalB : o.goal.bounded n = true)
    (ag : Agree n ρ₀ ρ)
    (hEval : evalOblAt o ρ₀ = true)
    (hHyps : ∀ p ∈ o.hyps, p.den ρ) :
    o.goal.den ρ := by
  have hAllEval : o.hyps.all (fun p => p.eval ρ₀) = true := by
    apply List.all_eq_true.mpr
    intro p hp
    have hpb : p.bounded n = true := List.all_eq_true.mp hHypsB p hp
    exact (sprop_eval_iff ρ₀ p).mpr ((SProp.den_congr ag p hpb).mpr (hHyps p hp))
  unfold evalOblAt at hEval
  rw [hAllEval] at hEval
  simp only [Bool.not_true, Bool.false_or] at hEval
  exact (SProp.den_congr ag o.goal hGoalB).mp ((sprop_eval_iff ρ₀ o.goal).mp hEval)

/-- Decidable check discharging ground (`0`-variable) and bounded-range `1`-variable obligations
emitted by `loopExec` and `meets`. -/
@[expose] def decideBoundedObl (budget : Nat) (o : Obl) : Bool :=
  (o.hyps.all (fun p => p.bounded 0) && o.goal.bounded 0 && evalOblAt o (fun _ => 0)) ||
  (o.hyps.all (fun p => p.bounded 1) && o.goal.bounded 1 &&
    match findVar0UpperBound budget o.hyps with
    | some lim => (List.range (lim + 1)).all (fun k => evalOblAt o (fun _ => BitVec.ofNat 64 k))
    | none => false)

private theorem decideBoundedObl_sound {budget : Nat} {o : Obl}
    (h : decideBoundedObl budget o = true) : o.Holds := by
  intro ρ hHyps
  unfold decideBoundedObl at h
  rcases Bool.or_eq_true_iff.mp h with h0 | h1
  · simp only [Bool.and_eq_true] at h0
    exact evalOblAt_sound h0.1.1 h0.1.2 (fun _ hi => False.elim (Nat.not_lt_zero _ hi)) h0.2 hHyps
  · simp only [Bool.and_eq_true] at h1
    rcases h1 with ⟨⟨hHB, hGB⟩, hRange⟩
    cases hFind : findVar0UpperBound budget o.hyps with
    | none => rw [hFind] at hRange; cases hRange
    | some lim =>
      rw [hFind] at hRange
      have hLe : (ρ 0).toNat ≤ lim := findVar0UpperBound_sound hFind hHyps
      have hMem : (ρ 0).toNat ∈ List.range (lim + 1) :=
        List.mem_range.mpr (Nat.lt_succ_of_le hLe)
      have hAtK : evalOblAt o (fun _ => BitVec.ofNat 64 (ρ 0).toNat) = true :=
        List.all_eq_true.mp hRange (ρ 0).toNat hMem
      have hAg : Agree 1 (fun _ => BitVec.ofNat 64 (ρ 0).toNat) ρ := by
        intro i hi
        obtain rfl : i = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hi)
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (ρ 0).isLt]
      exact evalOblAt_sound hHB hGB hAg hAtK hHyps

private theorem filter_decideBoundedObl_allHold {budget : Nat} {os : List Obl}
    (hRem : AllHold (os.filter (fun o => !(decideBoundedObl budget o)))) : AllHold os := by
  intro o ho
  cases hDec : decideBoundedObl budget o with
  | true => exact decideBoundedObl_sound hDec
  | false =>
    exact hRem o (List.mem_filter.mpr ⟨ho, by simp [hDec]⟩)

/-- Run symbolic execution on `body` with supplied loop invariants `loops`, filtering out
pure obligations discharged by `decideBoundedObl`. -/
@[expose] def checkBodyWithLoops (budget : Nat) (loops : List LoopSpec)
    (body : SurfTerm) (pre post : LiAssertion) : Option (List Obl) := do
  let p ← pre.footprint
  let q ← post.footprint
  if p.claims.all (fun c => (c.bindLoads #[]).check budget) && p.atoms.all Atom.aligned &&
      (joinAtoms p.atoms).isSome then
    match elabSurfTerm [] body with
    | .error _ => none
    | .ok e =>
      let os ← sexec e.term .nil .nil
        { heap := p.cells.map fun x => ⟨x.space, .lit x.addr, .lit x.val⟩
          path := [], nv := 0, spent := 0, budget, loops, slots := p.tokens, bothArms := true }
        (meets budget q)
      return os.filter (fun o => !(decideBoundedObl budget o))
  else none

@[expose] def checkBody (budget : Nat) (body : SurfTerm) (pre post : LiAssertion) :
    Option (List Obl) :=
  checkBodyWithLoops budget [] body pre post

@[expose] def checkProgWithLoops (budget : Nat) (loops : List LoopSpec)
    (program : Option SurfTerm) (pre post : LiAssertion) : Option (UmemView × Nat) :=
  match program with
  | some body =>
    if checkBodyWithLoops budget loops body pre post = some [] then some (.hole, budget) else none
  | none => (synthCheckedPreView budget pre).bind fun v => evalLiNoExclDrop budget v post

@[expose] def checkProg (budget : Nat) (program : Option SurfTerm)
    (pre post : LiAssertion) : Option (UmemView × Nat) :=
  checkProgWithLoops budget [] program pre post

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

theorem checkBodyWithLoops_obls_sound {budget : Nat} {loops : List LoopSpec} {body : SurfTerm}
    {pre post : LiAssertion} {os : List Obl}
    (h : checkBodyWithLoops budget loops body pre post = some os) (all : AllHold os) :
    PreInhabited (some body) pre ∧ ProgHoare budget body pre post := by
  obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨q, hq, h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  case isFalse => cases h
  next guards =>
  simp only [Bool.and_eq_true] at guards
  obtain ⟨⟨claims, aligned⟩, joined⟩ := guards
  have fits : p.tokens.all (fun t => decide (t.gen < 2 ^ 64)) = true :=
    List.all_eq_true.mpr fun t ht => decide_eq_true (footprint_gens pre hp t ht)
  obtain ⟨heap, hheap⟩ := Option.isSome_iff_exists.mp joined
  have owned := Owns.of_join aligned hheap
  refine ⟨⟨heap, (footprint_iff _ pre heap hp).mpr ⟨fun c hc =>
    PureClaim.check_sound _ budget (List.all_eq_true.mp claims c hc),
    owned⟩, fun meter => ⟨p.machine heap meter, .hole, heap, rfl, viewOp_hole_right heap,
      Footprint.machine_realizes meter owned fits⟩⟩, ?_⟩
  split at h
  · cases h
  · next e he =>
    obtain ⟨rawOs, hSexec, hFilt⟩ := Option.bind_eq_some_iff.mp h
    cases Option.some.inj hFilt
    have allRaw : AllHold rawOs := filter_decideBoundedObl_allHold all
    refine ⟨e, he, fun s own frame total hpre meter split real => ?_⟩
    have wp := sexec_sound e.term .nil .nil _ _ rawOs hSexec allRaw s.meter (fun _ => 0) s own _
      ⟨by
        rw [ownDen, ground_cells]
        exact ((footprint_iff _ pre own hp).mp hpre).2, (fun _ hx => nomatch hx),
        Nat.le_add_right _ _, meter⟩ (meets_sound hq) frame total split real
    dsimp only at wp
    obtain ⟨own', total', hs, hr, hi, v, s', out, sat⟩ := wp
    have run : (evalSem .nil .nil s e.term).1 = .ok v s' := out
    rw [out] at hr hi
    exact ⟨v, s', own', total', run, hs, hr, hi, sat⟩

theorem checkBodyWithLoops_sound {budget : Nat} {loops : List LoopSpec} {body : SurfTerm}
    {pre post : LiAssertion}
    (h : checkBodyWithLoops budget loops body pre post = some []) :
    PreInhabited (some body) pre ∧ ProgHoare budget body pre post :=
  checkBodyWithLoops_obls_sound h allHold_nil

theorem checkBody_sound {budget : Nat} {body : SurfTerm} {pre post : LiAssertion}
    (h : checkBody budget body pre post = some []) :
    PreInhabited (some body) pre ∧ ProgHoare budget body pre post :=
  checkBodyWithLoops_sound h

/-- A successful automatic judgment with loop invariants always has an inhabited pre-state. -/
theorem checkProgWithLoops_inhabited (budget : Nat) (loops : List LoopSpec)
    (program : Option SurfTerm) (pre post : LiAssertion) (left : UmemView) (rem : Nat)
    (h : checkProgWithLoops budget loops program pre post = some (left, rem)) :
    PreInhabited program pre := by
  cases program with
  | some body =>
    simp only [checkProgWithLoops] at h
    split at h
    · next ok => exact (checkBodyWithLoops_sound ok).1
    · cases h
  | none =>
    obtain ⟨s, hs, _⟩ := Option.bind_eq_some_iff.mp h
    exact ⟨s, (synthCheckedPreView_sound budget pre s hs).2⟩

/-- Even an arbitrary frame cannot supply a generation outside the
register range. This rejects the oversized slot before executing any body. -/
theorem checkProgWithLoops_oversized_slot_rejected (budget : Nat) (loops : List LoopSpec)
    (body : SurfTerm) (post : LiAssertion) (i g : Nat) (large : 2 ^ 64 ≤ g) :
    checkProgWithLoops budget loops (some body) (.ownsSoonSlot (slotPath i) i g) post = none := by
  cases h : checkProgWithLoops budget loops (some body) (.ownsSoonSlot (slotPath i) i g) post with
  | none => rfl
  | some pair =>
    obtain ⟨left, rem⟩ := pair
    obtain ⟨own, sat, funds⟩ := checkProgWithLoops_inhabited budget loops (some body) _ _ left rem h
    obtain ⟨s, frame, total, _, split, real⟩ := funds budget
    have focusSlot : focus (slotPath i) total = .exclLeaf (.soonSlot i g) :=
      (exclusive_focus split (sat.2.2.owned (List.mem_cons_self ..)).2).2
    have model := real (slotPath i)
    rw [focusSlot] at model
    generalize slotPath i = p at model
    cases model with
    | soon _ _ gen _ =>
      exact False.elim (Nat.not_lt_of_ge large (gen ▸ (s.regs (2 * i)).isLt))

/-- Changing just the generation across the word boundary changes admission. -/
theorem checkBody_slot_generation_boundary :
    let keep := fun g => LiAssertion.ownsSoonSlot (slotPath 0) 0 g
    checkBody 1 (.ret .litUnit) (keep (2 ^ 64 - 1)) (keep (2 ^ 64 - 1)) = some [] ∧
    checkBody 1 (.ret .litUnit) (keep (2 ^ 64)) (keep (2 ^ 64)) = none := by
  decide +kernel

theorem checkProgWithLoops_sound (budget : Nat) (loops : List LoopSpec)
    (program : Option SurfTerm) (pre post : LiAssertion) (left : UmemView) (rem : Nat)
    (h : checkProgWithLoops budget loops program pre post = some (left, rem)) :
    ProgEntails budget program pre post := by
  cases program with
  | some body =>
    simp only [checkProgWithLoops] at h
    split at h
    · next ok => exact (checkBodyWithLoops_sound ok).2
    · cases h
  | none =>
    obtain ⟨s, hs, hv⟩ := Option.bind_eq_some_iff.mp h
    exact evalLiNoExclDrop_transfer pre post budget s left rem
      (synthCheckedPreView_sound budget pre s hs).1 hv

/-- A successful automatic judgment always has a pre-state, for a program a
machine that meets the premises of the triple. Neither false arithmetic
premises nor a generation no register holds can produce a vacuous success. -/
theorem checkProg_inhabited (budget : Nat) (program : Option SurfTerm)
    (pre post : LiAssertion) (left : UmemView) (rem : Nat)
    (h : checkProg budget program pre post = some (left, rem)) :
    PreInhabited program pre :=
  checkProgWithLoops_inhabited budget [] program pre post left rem h

theorem checkProg_sound (budget : Nat) (program : Option SurfTerm)
    (pre post : LiAssertion) (left : UmemView) (rem : Nat)
    (h : checkProg budget program pre post = some (left, rem)) :
    ProgEntails budget program pre post :=
  checkProgWithLoops_sound budget [] program pre post left rem h

/-! ## Closed `thetaLoop` Bank-Cell Accumulation Witness -/

/-- Concrete surface `thetaLoop` accumulating `stepDelta` into bank `1` anchor `[3]`
(byte address `24`) across `iters` iterations and returning `iters`. -/
@[expose] def thetaBankAccumBody (fuel : Nat) (iters stepDelta : UInt64) : SurfTerm :=
  .thetaLoop fuel 0 (.litWord64 0) "i" .lin
    (.letNeed "cur" .omega .pub .word64 (.var "i")
      (.ifMux (.ult64 (.var "cur") (.litWord64 iters))
        (.capLoad 1 1 (.litCap 3 1 1) (.litAddr 24) 8 "w" .lin
          (.capStore 1 1 (.litCap 3 1 3) (.litAddr 24)
            (.bvBin .add (.var "w") (.litWord64 stepDelta)) 8
            (.ret (.inl (.bvBin .add (.var "cur") (.litWord64 1)) .word64))))
        (.ret (.inr .word64 (.litWord64 iters)))))
    "done" .lin (.ret (.var "done"))

/-- Loop invariant for `thetaBankAccumBody`: `var 0` is the trip index `i ≤ iters`,
bank `1` cell `24` holds `i * stepDelta + initVal`, and `iters - i` decreases per iteration. -/
@[expose] def thetaBankAccumLoopSpec (iters stepDelta initVal : BitVec 64) : LoopSpec where
  nvars   := 1
  acc     := ⟨.word 64, .word (.var 0)⟩
  heap    := [⟨1, .lit 24, .bin .add (.bin .mul (.var 0) (.lit stepDelta)) (.lit initVal)⟩]
  pure    := [.not (.ult (.lit iters) (.var 0))]
  measure := .bin .sub (.lit iters) (.var 0)
  memOps  := 2

@[expose] def thetaBankAccumPre : LiAssertion :=
  .ownsBankAnchor 1 [3] 40

@[expose] def thetaBankAccumPost : LiAssertion :=
  .sep (.ownsBankAnchor 1 [3] 64) (.pureRel (.eqExpr (.var 0) (.const 2)))

set_option maxRecDepth 16384 in
theorem thetaBankAccum_checked :
    checkBodyWithLoops 64 [thetaBankAccumLoopSpec 2 12 40]
      (thetaBankAccumBody 8 2 12) thetaBankAccumPre thetaBankAccumPost = some [] := by
  decide +kernel

theorem thetaBankAccum_prog_checked :
    checkProgWithLoops 64 [thetaBankAccumLoopSpec 2 12 40]
      (some (thetaBankAccumBody 8 2 12)) thetaBankAccumPre thetaBankAccumPost =
      some (.hole, 64) := by
  simp only [checkProgWithLoops, thetaBankAccum_checked, ↓reduceIte]

/-- Closed verified `ProgHoare` witness on a real `thetaLoop` mutating an owned bank cell
(`40 + 2 * 12 = 64`) and preserving any disjoint `UmemView` frame, with a machine
at every meter that meets its premises. -/
theorem thetaBankAccum_hoare_witness :
    PreInhabited (some (thetaBankAccumBody 8 2 12)) thetaBankAccumPre ∧
    ProgHoare 64 (thetaBankAccumBody 8 2 12) thetaBankAccumPre thetaBankAccumPost :=
  ⟨checkProgWithLoops_inhabited 64 [thetaBankAccumLoopSpec 2 12 40]
     (some (thetaBankAccumBody 8 2 12)) thetaBankAccumPre thetaBankAccumPost .hole 64
     thetaBankAccum_prog_checked,
   checkProgWithLoops_sound 64 [thetaBankAccumLoopSpec 2 12 40]
     (some (thetaBankAccumBody 8 2 12)) thetaBankAccumPre thetaBankAccumPost .hole 64
     thetaBankAccum_prog_checked⟩

end Aurora.Lithium
