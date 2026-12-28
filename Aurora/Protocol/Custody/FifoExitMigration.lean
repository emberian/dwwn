module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Protocol.Custody.FifoCollection
public import Aurora.OS.Evolution.ReflectiveEqSatRatchet

/-!
# Migrating a FIFO payout table at a signed settlement boundary

Both implementations are at a crossing point after every atomic call.
Return takes no extra transition. During a cut only collection is enabled.
The implementation is fixed here in Lean. This is a local admission rule,
not a claim about the first-order programs in the boxed-vault wire format.
-/

set_option autoImplicit false
@[expose] public section

namespace Aurora.Protocol.CustodyAndSettlement.ChainSealed.Collection

open Aurora.Prelude (Hash256)
open Aurora.Meta.SkewTower Aurora.Proof.SkewPresBridge Aurora.OS.Evolution

/-- State reached by the actual guarded action, including refusal. -/
def finish (s : Ordered) (w : Evidence) : Ordered :=
  ((collectOrdered s w).map Prod.fst).getD s

inductive Path : Ordered → Ordered → Prop
  | idle (s) : Path s s
  | claim (s w) : Path s (finish s w)
  | comp {s t u} : Path s t → Path t u → Path s u

theorem Path.rows {s t : Ordered} (f : Path s t) : t.rows = s.rows := by
  induction f with
  | idle => rfl
  | claim s w => rw [finish, ordered_rule]; split <;> rfl
  | comp _ _ a b => exact b.trans a

abbrev orderedCat : CompCat where
  State := Ordered
  Hom s t := PLift (Path s t)
  id s := ⟨.idle s⟩
  comp f g := ⟨.comp f.down g.down⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

abbrev indexedCat : CompCat where
  State := Indexed
  Hom s t := PLift (Path (unpack s) (unpack t))
  id s := ⟨.idle (unpack s)⟩
  comp f g := ⟨.comp f.down g.down⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

abbrev orderedWit : WitnessFiber orderedCat where
  Wit _ := Evidence
  Valid s w := Authenticated s.rows[w.index]? w
  stepWit _ w := w
  stepWit_valid f _ h := by rw [f.down.rows]; exact h

abbrev indexedWit : WitnessFiber indexedCat where
  Wit _ := Evidence
  Valid s w := Authenticated s.rows[w.index]? w
  stepWit _ w := w
  stepWit_valid f w h := by
    have rows := f.down.rows
    simp only [unpack] at rows
    rw [← Array.getElem?_toList, rows, Array.getElem?_toList]
    exact h

/-- The floor is indexed by a particular holder. Spent evidence remains
authentic but its exit step can only return the existing consumed state. -/
abbrev floor (n : Nat) (w : Evidence) : AbstractFloorSpec orderedCat where
  FloorInv s := s.rows.length = n ∧ Authenticated s.rows[w.index]? w
  WitA := orderedWit
  ExitTarget s := s.market.ledger.spent w.due.dest.tag = true
  floor_step h f := by rw [f.down.rows]; exact h
  exitStep s h :=
    let f := Path.claim s w
    ⟨finish s w, ⟨f⟩, ⟨by
      refine ⟨by rw [f.rows]; exact h, ?_⟩
      rw [finish, ordered_rule]
      cases spent : s.market.ledger.spent w.due.dest.tag <;>
        simp only [h.2, true_and, ↓reduceIte, Bool.true_eq_false, Option.map_some,
          Option.map_none, Option.getD_some, Option.getD_none, burn, beq_self_eq_true,
          Bool.or_true, spent]⟩⟩

abbrev orderedBundle (n : Nat) : ConcreteSkewBundle orderedCat orderedCat where
  impl := SkewImpl.fromStraight (Bridge.idBridge orderedCat)
  measureCost := n+1
  wcetCeiling := n+1
  obsSlackWcet := 0
  WitC := orderedWit
  allowC := noSlack orderedCat

def oldLive (n : Nat) (w : Evidence) : SkewFloorLiveCert (floor n w) (orderedBundle n) where
  allowA := noSlack orderedCat
  allowA_preserves_exit _ ok h := ok.stateEq ▸ h
  observe _ {z} f := ⟨z, f, orderedCat.id z, ⟨rfl, rfl⟩, rfl⟩
  interp := { lift := fun _ _ f => ⟨f, rfl⟩, agree := fun f g _ => by cases f; cases g; rfl }
  realize _ {z} f := ⟨z, f, orderedCat.id z, ⟨rfl, rfl⟩, rfl⟩
  seedObs a := ⟨a, ⟨rfl⟩⟩
  witBridge := SkewWitnessBridge.ofTotal
    (fun _ a => a) (fun _ _ h => h) (fun _ a => a) (fun _ _ h => h)

abbrev indexBridge : Bridge orderedCat indexedCat where
  B := orderedCat
  abstractLeg := CompFunctor.id orderedCat
  concreteLeg := {
    mapState := index
    mapHom := fun f => ⟨by rw [unpack_index, unpack_index]; exact f.down⟩
    map_id := fun _ => rfl
    map_comp := fun _ _ => rfl
  }

abbrev indexedBundle : ConcreteSkewBundle orderedCat indexedCat where
  impl := SkewImpl.fromStraight indexBridge
  measureCost := 1
  wcetCeiling := 1
  obsSlackWcet := 0
  WitC := indexedWit
  allowC := noSlack indexedCat

theorem index_unpack (s : Indexed) : index (unpack s) = s := by
  simp only [index, unpack, Array.toArray_toList]

theorem read_index (s : Ordered) (i : Nat) :
    (index s).rows[i]? = s.rows[i]? := List.getElem?_toArray

/-- Worst-case *lookup* probes. The old bound is attained at the first
out-of-range index. The cost excludes authentication, spent-set access and
transfer, which are the same on both paths. Conversion writes n rows once. -/
theorem lookup_cost (s : Ordered) (i : Nat) :
    (walk s.rows i).2 ≤ (orderedBundle s.rows.length).wcetCeiling ∧
    (walk s.rows s.rows.length).2 = (orderedBundle s.rows.length).measureCost ∧
    (index s).rows[i]? = (walk s.rows i).1 ∧
    (index s).rows.size = s.rows.length := by
  rw [walk_spec, walk_spec, Nat.min_self, read_index]
  exact ⟨Nat.succ_le_succ (Nat.min_le_right _ _), rfl, rfl, List.size_toArray⟩

/-- A header mentions only a pre-rotation instance, physical and logical
cursors and budgets. The receiver constructs all rows from its own state. -/
structure Header where
  installed : Hash256
  batches : Nat
  positions : Nat
  drop : Nat
  copyBudget : Nat
  deriving DecidableEq

def words (n : Nat) (h : Header) : Option RatchetWords :=
  RatchetWords.ofNat? (orderedBundle n).measureCost indexedBundle.measureCost h.drop
    (orderedBundle n).wcetCeiling indexedBundle.wcetCeiling
    (orderedBundle n).obsSlackWcet indexedBundle.obsSlackWcet n h.copyBudget

def admit (s : Ordered) (h : Header) : Bool :=
  decide (h.installed = s.venue.instanceId ∧ h.batches = s.market.pipeline.clearCursor ∧
    h.positions = s.rows.length) && (words s.rows.length h).isSome

theorem admission (s : Ordered) (h : Header) :
    admit s h = true ↔ h.installed = s.venue.instanceId ∧
      h.batches = s.market.pipeline.clearCursor ∧ h.positions = s.rows.length ∧
      ∃ w, words s.rows.length h = some w := by
  simp only [admit, Bool.and_eq_true, decide_eq_true_eq, Option.isSome_iff_exists, and_assoc]

theorem bounds {s : Ordered} {h : Header} (ok : admit s h = true) :
    0 < h.drop ∧ 1 + h.drop ≤ s.rows.length + 1 ∧ s.rows.length ≤ h.copyBudget := by
  obtain ⟨_, _, _, w, made⟩ := (admission s h).mp ok
  obtain ⟨verified, old, next, drop, _, _, _, _, writes, budget⟩ :=
    RatchetWords.ofNat?_sound made
  have b := (RatchetWords.check_iff w).mp verified
  rw [drop, old, next, writes, budget] at b
  exact ⟨b.1, b.2.1, b.2.2.2.2⟩

theorem pull_path (s : Ordered) (t : Indexed)
    (f : Path (unpack (index s)) (unpack t)) : Path s (unpack t) := by
  rw [unpack_index] at f; exact f

theorem index_auth (s : Ordered) (w : Evidence) :
    Authenticated (index s).rows[w.index]? w ↔ Authenticated s.rows[w.index]? w := by
  rw [read_index]

theorem idle_eq {x y : indexedCat.State} (eq : x = y) (f : indexedCat.Hom x y) :
    eq ▸ indexedCat.id x = f := by
  subst y; cases f; rfl

def ratchet (s : Ordered) (h : Header) (ok : admit s h = true) (w : Evidence) :
    SkewParetoRatchet (floor s.rows.length w) (orderedBundle s.rows.length) indexedBundle where
  requiredDrop := h.drop
  drop_pos := (bounds ok).1
  cost_strict := (bounds ok).2.1
  wcet_noninc := Nat.le_add_left 1 _
  obsSlack_noninc := Nat.le_refl _
  allowA := noSlack orderedCat
  allowA_preserves_exit _ h' e := h'.stateEq ▸ e
  observeNew r {z} f :=
    have eq : z = index (unpack z) := (index_unpack z).symm
    let slack : indexedCat.Hom z (index (unpack z)) :=
      ⟨by rw [unpack_index]; exact .idle _⟩
    ⟨unpack z, ⟨pull_path r z f.down⟩, slack, ⟨eq, idle_eq eq slack⟩, rfl⟩
  interpNew := {
    lift := fun r o f => ⟨⟨(unpack_index o) ▸ pull_path r (index o) f.down⟩, by cases f; rfl⟩
    agree := fun f g _ => by cases f; cases g; rfl
  }
  realizeNew _ {z} f := ⟨z, f, orderedCat.id z, ⟨rfl, rfl⟩, rfl⟩
  seedObsNew a := ⟨a, ⟨rfl⟩⟩
  witBridgeNew := SkewWitnessBridge.ofTotal
    (fun _ a => a)
    (fun r a => (index_auth r a).mpr)
    (fun _ a => a)
    (fun r a => (index_auth r a).mp)

/-- Installation requires no holder secret. An unsuccessful call keeps the
original implementation and all its rights. -/
def install (s : Ordered) (h : Header) : Ordered ⊕ Indexed :=
  if admit s h then .inr (index s) else .inl s

theorem refused (s : Ordered) (h : Header) :
    install s h = .inl s ↔ admit s h = false := by
  cases e : admit s h <;> simp [install, e]

/-- Private computation by an existing holder. The evidence travels via
the witness bridge. Its destination is independent of which holder ran it. -/
def carry (s : Ordered) (h : Header) (w : Evidence) : Option (Indexed × Evidence) :=
  if ok : admit s h = true then
    (migrateInFlight (oldLive s.rows.length w) (ratchet s h ok w)
      (.atRealization (orderedBundle s.rows.length) s w)).map fun t => (t.cur, t.wit)
  else none

theorem carry_exact (s : Ordered) (h : Header) (w : Evidence) :
    carry s h w = if admit s h then some (index s, w) else none := by
  unfold carry
  split <;> rfl

/-- The live transport of *this* evidence and execution of its exit have
the same endpoints as installation followed by a checked array claim. -/
def LiveClaim (s : Ordered) (h : Header) (ok : admit s h = true) (w : Evidence) : Prop :=
  let live := oldLive s.rows.length w
  let cert := ratchet s h ok w
  let before := InFlightSkewState.atRealization (orderedBundle s.rows.length) s w
  let after := InFlightSkewState.atRealization indexedBundle s w
  migrateInFlight live cert before = some after ∧
    after.Sound (floor s.rows.length w) ∧
    ∃ hf : (floor s.rows.length w).FloorInv s,
      ∃ ex : LiveExitExecution indexedBundle (index s),
        executeLiveExit (transportSkewFloorLive cert live) after hf = some ex ∧
        ex.concreteWit = w ∧
        ex.arriveReal = finish s w ∧
        (index ex.arriveReal).market.ledger.spent w.due.dest.tag = true ∧
        ((collect (index s) w).map Prod.fst).getD (index s) = index ex.arriveReal

/-- An exact outcome for each old receipt, with no additional cooperation
by its owner, the issuer or a second holder. -/
structure Preserved {C : Committee} {p : Market C} (law : OpeningLaw p) (c : Chain C)
    (g : Pool) (s : Ordered) (h : Header) (t : Indexed) (w : Evidence) : Prop where
  source : h.installed = s.venue.instanceId
  cursors : h.batches = s.market.pipeline.clearCursor ∧ h.positions = frontier c h.batches
  positive : 0 < h.positions
  state : t.market = s.market ∧ t.venue = s.venue ∧ t.rows.toList = s.rows
  issued : Issued law c g s.venue w.index w.due
  evidence : carry s h w = some (t, w) ∧ Authenticated t.rows[w.index]? w
  live : ∃ ok : admit s h = true, LiveClaim s h ok w
  spent : ∀ tag, t.market.ledger.spent tag = s.market.ledger.spent tag
  exactResult : ∀ u, collect t u = (collectOrdered s u).map (fun (z, q) => (index z, q))
  stale : s.market.ledger.spent w.due.dest.tag = true → collect t w = none
  fresh : s.market.ledger.spent w.due.dest.tag = false →
    let paid := burn t w.due.dest.tag
    collect t w = some (paid, w.due) ∧
      (∀ u : Evidence, u.due.dest.tag = w.due.dest.tag → collect paid u = none) ∧
      (∀ u : Evidence, Authenticated s.rows[u.index]? u → w.index ≠ u.index →
        s.market.ledger.spent u.due.dest.tag = false →
        collect paid u = some (burn paid u.due.dest.tag, u.due))

theorem liveClaim (s : Ordered) (h : Header) (ok : admit s h = true) (w : Evidence)
    (owned : Authenticated s.rows[w.index]? w) : LiveClaim s h ok w := by
  unfold LiveClaim
  intro live cert before after
  have initial : before.Sound (floor s.rows.length w) := ⟨⟨rfl, owned⟩, owned⟩
  have moved : migrateInFlight live cert before = some after := rfl
  obtain ⟨t, run, _, _, sound⟩ := migrateInFlight_sound live cert before initial
  have same : t = after := Option.some.inj (run.symm.trans moved)
  subst t
  let next := transportSkewFloorLive cert live
  obtain ⟨ex, executed, _, _, consumed, _, _⟩ := executeLiveExit_sound next after sound
  have endpoint : ex.arriveReal = finish s w := by
    rw [← Option.get_of_eq_some (by rfl) executed]
    exact congrArg (fun x => finish x w) (unpack_index s)
  refine ⟨moved, sound, sound.1, ex, executed, ?_, endpoint, consumed, ?_⟩
  · rw [← Option.get_of_eq_some (by rfl) executed]; rfl
  · rw [endpoint, collect_index, finish]
    cases collectOrdered s w <;> rfl

/-- A positive installation is the actual table conversion, even for
queries for which no evidence exists. -/
theorem installed_iff (s : Ordered) (h : Header) (t : Indexed) :
    install s h = .inr t ↔ admit s h = true ∧ t = index s := by
  unfold install
  split
  · next a => simp only [a, true_and, Sum.inr.injEq, eq_comm]
  · next no => exact iff_of_false (by intro e; cases e) (fun g => no g.1)

/-- Any admitted cut of any reachable history. A holder supplies only the
old receipt and key. No equality about the successor or its witnesses is
an input. The frame is on the *same* market and its shared spent predicate. -/
theorem migrated {C : Committee} {p : Market C} {c : Chain C} {g : Pool}
    (law : OpeningLaw p) {s : Ordered} {h : Header} {t : Indexed} {w : Evidence}
    (history : History p c g s) (installed : install s h = .inr t)
    (owned : Authenticated s.rows[w.index]? w) : Preserved law c g s h t w := by
  obtain ⟨ok, rfl⟩ := (installed_iff s h t).mp installed
  have facts := history.facts law
  obtain ⟨src, batch, pos, _⟩ := (admission s h).mp ok
  have key := (index_auth s w).mpr owned
  refine ⟨src, ⟨batch, by rw [batch, pos, facts.width]⟩, ?_,
    ⟨rfl, rfl, List.toList_toArray⟩, facts.issued w.index w.due owned.1,
    ⟨by rw [carry_exact, ite_eq_left ok], key⟩, ⟨ok, liveClaim _ _ ok _ owned⟩,
    fun _ => rfl, collect_index s, ?_, ?_⟩
  · rw [pos]
    exact Nat.lt_of_le_of_lt (Nat.zero_le _) (List.getElem?_eq_some_iff.mp owned.1).choose
  · intro used
    rw [collect_index, ordered_rule, used]
    simp only [Bool.true_eq_false, and_false, ↓reduceIte, Option.map_none]
  · intro fresh paid
    have claimed : collect (index s) w = some (paid, w.due) :=
      (collect_iff _ _ _ _).mpr ⟨key, fresh, rfl, rfl⟩
    obtain ⟨_, _, rows, _, replay, frame⟩ := collected _ _ _ _ claimed
    refine ⟨claimed, replay, ?_⟩
    intro u auth other unspent
    have separate := facts.separate law owned auth other
    apply (collect_iff _ _ _ _).mpr
    exact ⟨by rw [rows]; exact (index_auth s u).mpr auth,
      (frame _ (Ne.symm separate)).trans unspent, rfl, rfl⟩

end Aurora.Protocol.CustodyAndSettlement.ChainSealed.Collection
end
