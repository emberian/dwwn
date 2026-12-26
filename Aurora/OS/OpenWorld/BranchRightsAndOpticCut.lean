module
public import Aurora.OS.Soonvar.LVarAndWheel
public import Aurora.OS.OpenWorld.ReactiveTrigger
public import Aurora.OS.OpenWorld.OpticRecovery

/-!
# Counterfactual choice and coordination boundaries

An offer is an edge of the triangle. The three replies come from ONE
world, possibly correlated. A target and private randomness precede
the world. Counts include multiplicities, so no independence of edge
replies or uniformity of strategy choices is assumed.

The calculation follows the finite-offer experiment in BranchRights.
The fractional chromatic number of the triangle is 3. The half bound
comes instead from the marginal of a single irrevocably chosen edge.
-/
public section
namespace Aurora.OS.OpenWorld
open Aurora.Core Aurora.Core.Syntax Aurora.OS.Soonvar

namespace Specker

inductive Vertex where
  | x | y | z
  deriving DecidableEq, Repr

open Vertex

/-- Arm v offers the pair (v, next v). -/
@[expose] def nextVertex : Vertex → Vertex
  | x => y
  | y => z
  | z => x

@[expose] def index : Vertex → Nat
  | x => 0
  | y => 1
  | z => 2

abbrev World := Vertex → Bool

@[expose] def answer (w : World) (arm : Vertex) : Vertex :=
  if w arm then arm else nextVertex arm

@[expose] def hit (v arm : Vertex) (w : World) : Bool :=
  decide (answer w arm = v)

/-- Legal replies are built into World. Only the two incident marginals
are constrained. Nonincident targets can never win. -/
structure Fair (worlds : List World) : Prop where
  live : worlds ≠ []
  half : ∀ v arm, v = arm ∨ v = nextVertex arm →
    2 * worlds.countP (hit v arm) = worlds.length

/-- First reserve the arm, then issue its reply. Both acceptance and
rejection return zero remaining permission. The local snapshot contains
no copy of this external ticket. -/
@[expose] def reserve (br : BranchRights) (ticket : FIPGrade) (arm : Vertex) :
    Option (FIPGrade × Vertex) :=
  if ticket = .linExact ∧ br.allowsArm (index arm) then some (.zero, arm) else none

theorem reserve_consumes (br : BranchRights) (ticket : FIPGrade) (arm : Vertex)
    (remaining : FIPGrade) (selected : Vertex)
    (ok : reserve br ticket arm = some (remaining, selected)) :
    ticket = .linExact ∧ selected = arm ∧ remaining = .zero ∧
      ∀ other, reserve br remaining other = none := by
  unfold reserve at ok
  split at ok
  · next h =>
    cases ok
    exact ⟨h.1, rfl, rfl, fun _ => by simp [reserve]⟩
  · contradiction

/-- Every deterministic policy has an initial arm (or abstains) and
an arbitrary post-reply decision. Private coins select such policies. -/
structure Strategy where
  choice : Option Vertex
  accept : Vertex → Bool

@[expose] def win (br : BranchRights) (v : Vertex) (s : Strategy) (w : World) : Bool :=
  match s.choice.bind (reserve br .linExact) with
  | none => false
  | some (_, arm) => hit v arm w && s.accept (answer w arm)

theorem precommit_bound (br : BranchRights) (v : Vertex) (s : Strategy)
    {worlds : List World} (fair : Fair worlds) :
    2 * worlds.countP (win br v s) ≤ worlds.length := by
  unfold win
  cases h : s.choice.bind (reserve br .linExact) with
  | none => simp
  | some pair =>
    rcases pair with ⟨_, arm⟩
    by_cases inc : v = arm ∨ v = nextVertex arm
    · rw [← fair.half v arm inc]
      exact Nat.mul_le_mul_left _ (List.countP_mono_left fun _ _ ok =>
        (Bool.and_eq_true _ _).mp ok |>.1)
    · have no : ∀ w, hit v arm w = false := by
        intro w
        unfold hit answer
        split
        · exact decide_eq_false (fun eq => inc (.inl eq.symm))
        · exact decide_eq_false (fun eq => inc (.inr eq.symm))
      simp [no]

/-- Arbitrary finite randomization independent of the hidden world.
Multiplicity gives the exact product measure, without rounding. -/
theorem linExact_preview_blocks_specker_free_option (br : BranchRights) (v : Vertex)
    (policies : List Strategy) {worlds : List World} (fair : Fair worlds) :
    2 * (policies.map fun s => worlds.countP (win br v s)).sum ≤
      policies.length * worlds.length := by
  induction policies with
  | nil => simp
  | cons s ss ih =>
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul ss.length, Nat.mul_add]
    rw [Nat.add_comm (_ * worlds.length) worlds.length]
    exact Nat.add_le_add (precommit_bound br v s fair) ih

@[expose] def openMenu (br : BranchRights) : Bool :=
  AuroraMode.K.capabilities.rightMultiConcl && canSnapshotMultiShot br &&
    br.allowsArm 0 && br.allowsArm 1 && br.allowsArm 2

theorem openMenu_iff (br : BranchRights) :
    openMenu br = true ↔ Umem.pcmCore br.heldView = br.heldView ∧
      ∀ v, br.allowsArm (index v) = true := by
  rw [← branchRights_snapshot_iff_pcmCore]
  simp only [openMenu, Bool.and_eq_true]
  constructor
  · rintro ⟨⟨⟨⟨_, snapshot⟩, a⟩, b⟩, c⟩
    exact ⟨snapshot, fun v => by cases v <;> assumption⟩
  · rintro ⟨snapshot, menu⟩
    exact ⟨⟨⟨⟨rfl, snapshot⟩, menu x⟩, menu y⟩, menu z⟩

/-- Counterfactual host: inspect local forks, then reserve a single
hitting offer. No resampling when the chosen arm commits. -/
@[expose] def preview (br : BranchRights) (v : Vertex) (w : World) : Bool :=
  openMenu br &&
    win br v ⟨[x,y,z].find? (fun arm => hit v arm w), fun _ => true⟩ w

theorem preview_exact (br : BranchRights) (menu : openMenu br = true)
    (v : Vertex) (w : World) :
    preview br v w = (hit v x w || hit v y w || hit v z w) := by
  have rights := menu
  simp only [openMenu, Bool.and_eq_true] at rights
  obtain ⟨⟨⟨_, ax⟩, ay⟩, az⟩ := rights
  cases hx : hit v x w <;> cases hy : hit v y w <;> cases hz : hit v z w <;>
    simp [preview, menu, win, List.find?, reserve, index, ax, ay, az, hx, hy, hz]

private theorem coverage (br : BranchRights) (menu : openMenu br = true) (w : World) :
    2 ≤ (preview br x w).toNat + (preview br y w).toNat + (preview br z w).toNat := by
  rw [preview_exact br menu, preview_exact br menu, preview_exact br menu]
  cases a : w x <;> cases b : w y <;> cases c : w z <;>
    simp only [hit, answer, a, b, c, nextVertex] <;> decide

/-- Even an adversarial coupling cannot protect all three singleton
objectives. The target is fixed outside the count over worlds. -/
theorem preview_lower_bound (br : BranchRights) (menu : openMenu br = true)
    (ws : List World) :
    ∃ v, 2 * ws.length ≤ 3 * ws.countP (preview br v) := by
  have total : 2 * ws.length ≤ ws.countP (preview br x) +
      ws.countP (preview br y) + ws.countP (preview br z) := by
    induction ws with
    | nil => simp
    | cons w ws ih =>
      have h := coverage br menu w
      simp only [List.length_cons, List.countP_cons]
      cases hx : preview br x w <;> cases hy : preview br y w <;>
        cases hz : preview br z w <;> simp [hx, hy, hz] at h ⊢ <;> omega
  by_cases hx : 2 * ws.length ≤ 3 * ws.countP (preview br x)
  · exact ⟨x,hx⟩
  by_cases hy : 2 * ws.length ≤ 3 * ws.countP (preview br y)
  · exact ⟨y,hy⟩
  exact ⟨z, by omega⟩

/-- Pick a uniformly omitted target. Orient the one free edge fairly. -/
@[expose] def omitVertex (v : Vertex) (bit : Bool) : World := fun arm =>
  if arm = v then false else if nextVertex arm = v then true else bit

@[expose] def symmetric : List World :=
  [x,y,z].flatMap fun v => [omitVertex v false, omitVertex v true]

theorem symmetric_fair : Fair symmetric := by
  constructor
  · intro h
    have : symmetric.length = 6 := by decide
    simp [h] at this
  · intro v arm
    cases v <;> cases arm <;> decide

theorem preview_attains_two_thirds (br : BranchRights) (menu : openMenu br = true)
    (v : Vertex) :
    3 * symmetric.countP (preview br v) = 2 * symmetric.length ∧
    symmetric.length < 2 * symmetric.countP (preview br v) := by
  rw [funext (preview_exact br menu v)]
  cases v <;> decide

/-- Every independent colour class in C₃ is empty or a singleton.
This proves the exact minimum m/b over positive b-fold colourings. -/
@[expose] def covers (cs : List (Option Vertex)) (b : Nat) : Prop :=
  ∀ v, cs.countP (fun c => decide (c = some v)) ≥ b

theorem fractional_chromatic_three :
    covers [some x, some y, some z] 1 ∧
    ∀ cs b, covers cs b → 3 * b ≤ cs.length := by
  refine ⟨fun v => by cases v <;> decide, ?_⟩
  intro cs b h
  have total : cs.countP (fun c => decide (c = some x)) +
      cs.countP (fun c => decide (c = some y)) +
      cs.countP (fun c => decide (c = some z)) ≤ cs.length := by
    clear h
    induction cs with
    | nil => simp
    | cons c cs ih =>
      rcases c with _ | (_ | _ | _) <;>
        simp <;> omega
  have a := h x
  have b' := h y
  have c := h z
  omega

theorem precommit_attains_half (br : BranchRights) (menu : openMenu br = true)
    (v : Vertex) {ws : List World} (fair : Fair ws) :
    2 * ws.countP (win br v ⟨some v, fun _ => true⟩) = ws.length := by
  simp only [openMenu, Bool.and_eq_true] at menu
  obtain ⟨⟨⟨_, ax⟩, ay⟩, az⟩ := menu
  have h := fair.half v v (.inl rfl)
  have e : win br v ⟨some v, fun _ => true⟩ = hit v v := by
    funext w
    cases v <;> simp [win, reserve, index, ax, ay, az]
  rw [e, h]

theorem openMenu_witness : openMenu ⟨7#64, .hole⟩ = true := by decide

end Specker


/-- Pairwise closure, including preservation of the segment on the next sync.
The join is explicit so that different LVar lattices can share a carrier. -/
@[expose] def SegmentedIConfluent {S F : Type} (σ : S → F) (I : S → Prop)
    (join : S → S → S) : Prop :=
  ∀ a b, I a → I b → σ a = σ b →
    I (join a b) ∧ σ (join a b) = σ a

/-- One monotonically increasing total per single-writer device.
Allocation changes require a new generation, including transfers back
to an earlier distribution. -/
structure Escrow (n : Nat) (L : Type) where
  generation : Nat
  quota : Vector Nat n
  spent : Vector Nat n
  bound : L

namespace Escrow
variable {n : Nat} {L : Type}

@[expose] def segment (a : Escrow n L) := (a.generation, a.quota)

/-- The common feasible ceiling witnesses compatibility. Arbitrary
non-top bounds need not be jointly compatible. -/
@[expose] def valid (lat : LVarLattice L) (budget : Nat) (ceiling : L)
    (a : Escrow n L) : Prop :=
  a.quota.toList.sum = budget ∧ (∀ i : Fin n, a.spent[i] ≤ a.quota[i]) ∧
  lat.isTop ceiling = false ∧ lat.le a.bound ceiling

@[expose] def join (lat : LVarLattice L) (a b : Escrow n L) : Escrow n L :=
  { generation := max a.generation b.generation
    quota := Vector.ofFn (fun i => max a.quota[i] b.quota[i])
    spent := Vector.ofFn (fun i => max a.spent[i] b.spent[i])
    bound := lat.join a.bound b.bound }

theorem join_comm (lat : LVarLattice L) (a b : Escrow n L) :
    join lat a b = join lat b a := by
  simp only [join, Nat.max_comm, lat.join_comm]

theorem budget_segmented (lat : LVarLattice L) (budget : Nat) (ceiling : L) :
    SegmentedIConfluent (segment (n := n) (L := L)) (valid lat budget ceiling) (join lat) := by
  intro a b ha hb same
  obtain ⟨gen, q⟩ := Prod.mk.inj same
  have merged : (join lat a b).quota = a.quota := by
    apply Vector.ext
    intro i hi
    simp [join, ← q]
  refine ⟨⟨by rw [merged, ha.1], ?_, ha.2.2.1,
    lat.join_le_of_le ha.2.2.2 hb.2.2.2⟩, ?_⟩
  · intro i
    rw [merged]
    simp only [join, Fin.getElem_fin, Vector.getElem_ofFn]
    exact Nat.max_le.mpr ⟨ha.2.1 i, by rw [q]; exact hb.2.1 i⟩
  · unfold segment
    rw [merged]
    exact Prod.ext (show max a.generation b.generation = a.generation by simp [gen]) rfl

/-- Debit only the issuer's own row. No blind subtraction on underflow. -/
@[expose] def spend (a : Escrow n L) (i : Fin n) (amount : Nat) : Option (Escrow n L) :=
  let total := a.spent[i] + amount
  if total ≤ a.quota[i] then some { a with spent := a.spent.set i.val total i.isLt }
  else none

theorem spend_admission (a : Escrow n L) (i : Fin n) (amount : Nat) :
    (a.spend i amount).isSome = true ↔ a.spent[i] + amount ≤ a.quota[i] := by
  unfold spend
  dsimp only
  split <;> simp_all

theorem spend_preserves (lat : LVarLattice L) (budget : Nat) (ceiling : L)
    (a b : Escrow n L) (i : Fin n) (amount : Nat)
    (ha : valid lat budget ceiling a) (ok : a.spend i amount = some b) :
    valid lat budget ceiling b ∧ b.segment = a.segment ∧
    b.spent[i] = a.spent[i] + amount := by
  unfold spend at ok
  dsimp only at ok
  split at ok
  · next h =>
    cases ok
    refine ⟨⟨ha.1, ?_, ha.2.2⟩, rfl, by simp⟩
    intro j
    by_cases eq : j = i
    · subst j
      simpa using h
    · simpa [Vector.getElem_set, Fin.val_inj, Ne.symm eq] using ha.2.1 j
  · contradiction

/-- Two independent local spends survive in full, in either delivery order. -/
theorem distinct_spends_survive (lat : LVarLattice L) (a b c : Escrow n L)
    (i j : Fin n) (x y : Nat) (ne : i ≠ j)
    (left : a.spend i x = some b) (right : a.spend j y = some c) :
    join lat b c = join lat c b ∧ (join lat b c).spent[i] = a.spent[i] + x ∧
      (join lat b c).spent[j] = a.spent[j] + y := by
  refine ⟨join_comm lat b c, ?_⟩
  unfold spend at left right
  dsimp only at left right
  split at left
  · split at right
    · cases left
      cases right
      simp [join, Vector.getElem_set, Fin.val_inj, ne, Ne.symm ne]
    · contradiction
  · contradiction

/-- Reject the entire transfer at a seam. In a shared segment use the
kernel's LVar put, which also rejects conflicts outside a certified cone. -/
@[expose] def sync [DecidableEq L] (lat : LVarLattice L) (slot : SoonvarState L)
    (a b : Escrow n L) : Option (Escrow n L × SoonvarState L) :=
  if a.segment = b.segment then
    match narrowLVar lat slot (lat.join a.bound b.bound) with
    | .ok next => some (join lat a b, next)
    | .error _ => none
  else none

theorem cross_fiber_fail_closed [DecidableEq L] (lat : LVarLattice L)
    (slot : SoonvarState L) (a b : Escrow n L) (ne : a.segment ≠ b.segment) :
    sync lat slot a b = none := by
  rw [sync, ite_eq_right ne]

theorem sync_comm [DecidableEq L] (lat : LVarLattice L)
    (slot : SoonvarState L) (a b : Escrow n L) :
    sync lat slot a b = sync lat slot b a := by
  unfold sync
  simp only [eq_comm (a := a.segment), lat.join_comm a.bound, join_comm lat a]

theorem sync_local [DecidableEq L] (lat : LVarLattice L)
    (slot : SoonvarState L) (a b : Escrow n L) (budget : Nat) (ceiling : L)
    (ha : valid lat budget ceiling a) (hb : valid lat budget ceiling b)
    (same : a.segment = b.segment) (live : slot.frozen = false)
    (base : lat.le slot.currentBound ceiling) :
    ∃ merged next, sync lat slot a b = some (merged, next) ∧
      valid lat budget ceiling merged ∧ merged.segment = a.segment ∧
      next.currentBound = lat.join slot.currentBound merged.bound ∧
      next.anchorTouches = slot.anchorTouches := by
  obtain ⟨ok, stays⟩ := budget_segmented lat budget ceiling a b ha hb same
  have le := lat.join_le_of_le base ok.2.2.2
  have safe : lat.isTop (lat.join slot.currentBound (lat.join a.bound b.bound)) = false := by
    apply Bool.eq_false_iff.mpr
    intro bad
    have danger := lat.top_closed _ ceiling bad
    rw [show lat.join (lat.join slot.currentBound (lat.join a.bound b.bound)) ceiling =
      ceiling from le, ha.2.2.1] at danger
    contradiction
  refine ⟨join lat a b, {slot with currentBound := lat.join slot.currentBound (lat.join a.bound b.bound)}, ?_, ok, stays, rfl, rfl⟩
  simp only [sync, same, ↓reduceIte, narrowLVar, putLVar, live, safe, Bool.false_eq_true]

@[expose] def twoDevices : Escrow 2 Nat := ⟨1, #v[4,6], Vector.replicate 2 0, 1⟩

theorem valid_witness : valid natMaxLattice 10 8 twoDevices := by
  exact ⟨by decide, fun i => by simp [twoDevices], rfl, rfl⟩

/-- Without the segment check two valid allocations create money. -/
theorem global_join_overallocates :
    let other := { twoDevices with quota := #v[6,4] }
    valid natMaxLattice 10 8 other ∧
    (join natMaxLattice twoDevices other).quota.toList.sum > 10 := by
  intro other
  exact ⟨⟨by decide, fun i => by simp [other, twoDevices], rfl, rfl⟩, by decide⟩

end Escrow

section ThresholdDelivery
variable {Sig : AlgSig} {Φ : List (Ty Sig × SecrecyLabel)}
  {p q : Nat} {state payload : Ty Sig} [DecidableEq payload.denote]

/-- Pin the filter to the contract before publishing a narrowing.
Each journal sequence can enter the callback at most once. -/
@[expose] def ReactiveTrigger.onThreshold
    (t : ReactiveTrigger Sig Φ p q state payload) (lat : LVarLattice payload.denote)
    (c : SoonvarContract payload.denote) : ReactiveTrigger Sig Φ p q state payload :=
  { t with accepts := fun v => decide (lat.le c.guardThreshold v) }

/-- A successful threshold crossing passes the joined value to the actual
metered resumption. Host touches remain constant and replay is inert. -/
theorem threshold_delivery (t : ReactiveTrigger Sig Φ p q state payload)
    (lat : LVarLattice payload.denote) (st next : SoonvarState payload.denote)
    (d : payload.denote) (ok : narrowLVar lat st d = .ok next)
    (cross : lat.le st.contract.guardThreshold (lat.join st.currentBound d))
    (s : ReactiveTrigger.Receiver) (seq : Nat) (e : ReactiveTrigger.Delivery Sig Φ payload)
    (charged : SchedCtx)
    (live : isBankGenerationLive e.banks t.callback.ownerBank t.callback.ownerGeneration = true)
    (fresh : s.window.seen seq = false) (wf : SchedCtxWellFormed s.schedule)
    (mono : s.lastRun ≤ e.tick)
    (debit : consumeWcet s.schedule e.tick t.callback.continuationBudget = some charged) :
    let sub := t.onThreshold lat st.contract
    let msg := { e with value := next.currentBound }
    let post : ReactiveTrigger.Receiver := ⟨s.window.record seq, charged, e.tick⟩
    next.anchorTouches = st.anchorTouches ∧
    sub.deliver s t.streamId seq msg = (post, some (t.evaluate msg)) ∧
    sub.deliver post t.streamId seq msg = (post, none) := by
  intro sub msg post
  have accepts : sub.accepts msg.value = true := by
    change decide (lat.le st.contract.guardThreshold next.currentBound) = true
    rw [(narrowLVar_success lat st d next ok).1]
    exact decide_eq_true cross
  exact ⟨narrowLVar_zero_anchor lat st d next ok,
    sub.deliver_charged s seq msg charged ⟨accepts, live⟩ fresh wf mono debit,
    sub.replay_rejected post _ _ _ ((s.window.seen_record seq seq fresh).mpr (.inr (.inl rfl)))⟩

end ThresholdDelivery

end Aurora.OS.OpenWorld
