module

public import Aurora.Core.SpatialReplace
public import Aurora.Core.SpatialSingleton

/-! Exact ownership of the next pad stream. The live view is kept by the
caller across resumptions. Restoring a machine snapshot does not restore
that view. Nonce discipline does not establish randomness of the tape. -/
public section
namespace Aurora.Core.Spatial
open Syntax Umem

/-- Only the exact live ticket at its canonical address supplies a use.
Retirement leaves evidence in place and supplies no further use. -/
@[expose] def padGrade (n : Nat) (w : UmemView) : FIPGrade :=
  if guardedExclAt (padPath n) w = some (.padTicket n) then .linExact else .zero

@[expose] def PadReady (s : MachineState) (w : UmemView) : Prop :=
  padGrade s.blindNonce w = .linExact ∧
  (∃ stream, s.padTape s.blindNonce = some stream) ∧ s.blindCommit = defaultBlindCommit

@[expose] def retirePad (s : MachineState) (w : UmemView) : UmemView :=
  replaceLeaf (padPath s.blindNonce) (.retiredPad s.blindNonce) w

variable {s t : MachineState} {w f z : UmemView}

theorem PadReady.ticket (h : PadReady s w) :
    focus (padPath s.blindNonce) w = .exclLeaf (.padTicket s.blindNonce) := by
  apply focus_excl_iff.mpr
  have grade := h.1
  unfold padGrade at grade
  split at grade
  · assumption
  · cases grade

theorem PadReady.exact_use (h : PadReady s w) :
    ¬ FIPGrade.SubFIP .zero (padGrade s.blindNonce w) ∧
    ¬ FIPGrade.SubFIP .omega (padGrade s.blindNonce w) ∧
    FIPGrade.SubFIP .lin (padGrade s.blindNonce w) := by
  rw [h.1]
  exact FIPGrade.linExact_neither_droppable_nor_duplicable

theorem no_unprovisioned_pad (w : UmemView) {s : MachineState}
    (missing : s.padTape s.blindNonce = none) : ¬ PadReady s w := by
  rintro ⟨_,⟨_,hp⟩,_⟩
  rw [missing] at hp
  cases hp

/-- For every holder, including local commits of hidden payloads, the
authorized blinder uses mode 1 and binds the entire encoded payload. -/
theorem PadReady.binding (h : PadReady s w) (tag : UInt64) (phase : Nat)
    (holder : CommitHolder) (xs ys : List UInt64)
    (eq : s.blindCommit tag phase holder xs (s.padTape s.blindNonce) =
          s.blindCommit tag phase holder ys (s.padTape s.blindNonce)) :
    xs = ys := by
  obtain ⟨stream,provisioned⟩ := h.2.1
  rw [h.2.2, provisioned] at eq
  exact defaultBlindCommit_injective tag phase holder stream xs ys eq

/-- A split cannot authorize both arms of a fork with the same nonce. -/
theorem pad_fork_rejected (left : PadReady s w) (right : PadReady t f)
    (same : t.blindNonce = s.blindNonce) : viewOp w f = none := by
  cases hs : viewOp w f with
  | none => rfl
  | some z =>
    have ticket := right.ticket
    rw [same, (exclusive_focus hs left.ticket).1] at ticket
    cases ticket

/-- The exact ticket is exchanged under an arbitrary frame. All other
tickets are either already retired or strictly ahead of this nonce. -/
theorem pad_update (h : PadReady s w) (hm : t.mem = s.mem) (hg : t.regs = s.regs)
    (hn : t.blindNonce = s.blindNonce + 1) (split : viewOp w f = some z)
    (hr : concreteUmemHeapModel.realizes s z) :
    ∃ z', viewOp (retirePad s w) f = some z' ∧ concreteUmemHeapModel.realizes t z' ∧
      concreteUmemHeapModel.intact f s t := by
  refine ⟨retirePad s z, replace_split split h.ticket, ?_, ?_⟩
  · apply replace_models (exclusive_focus split h.ticket).2
    · exact .retired _ (by rw [hn]; exact Nat.lt_succ_self _)
    · intro p away
      apply (hr p).transfer hg
      · intro i a _
        rw [hm]
      · rw [hn]
        exact Nat.le_succ _
      · intro n atPath future
        rw [hn]
        exact Nat.lt_of_le_of_ne future (fun eq => away (atPath.trans (congrArg padPath eq.symm)))
  · exact ⟨fun _ _ _ => by rw [hm], fun _ _ => by rw [hg]; exact ⟨rfl,rfl⟩⟩

theorem retired_pad_rejected (h : PadReady s w) (same : t.blindNonce = s.blindNonce) :
    ¬ PadReady t (retirePad s w) := by
  intro replay
  have ticket := replay.ticket
  rw [same, retirePad, focus_replace h.ticket] at ticket
  cases ticket

/-- A saved branch with its *original* view also fails admission against
any live heap at or beyond the next nonce, even with a different frame. -/
theorem saved_pad_rejected (spent : s.blindNonce < t.blindNonce)
    (split : viewOp w f = some z) (live : concreteUmemHeapModel.realizes t z) :
    ¬ PadReady s w := by
  intro replay
  have model := live (padPath s.blindNonce)
  rw [(exclusive_focus split replay.ticket).2] at model
  generalize padPath s.blindNonce = p at model
  cases model with
  | fresh _ future => exact Nat.not_le_of_gt spent future

/-- An admission trace uses the same check and successor as each
blinded edge of the compiler. The proposed machine states may be arbitrary
snapshots, in any order. Only the caller's live ownership is threaded. -/
inductive PadHistory : UmemView → List MachineState → Prop where
  | nil {v} : PadHistory v []
  | cons {v st more} : PadReady st v → PadHistory (retirePad st v) more →
      PadHistory v (st :: more)

/-- No exchange can recreate a valid ticket. -/
private theorem ticket_before {n : Nat} (h : PadReady s w)
    (ticket : focus (padPath n) (retirePad s w) = .exclLeaf (.padTicket n)) :
    focus (padPath n) w = .exclLeaf (.padTicket n) := by
  have hx := guardedReads_writeExcl _ (some (.retiredPad s.blindNonce)) _ _
    (focus_excl_iff.mp h.ticket) (padPath n)
  split at hx
  · have bad : some (.padTicket n) = (some (.retiredPad s.blindNonce) : Option ExclKind) :=
      (focus_excl_iff.mp ticket).symm.trans (congrArg Prod.fst hx)
    cases bad
  · exact focus_excl_iff.mpr ((congrArg Prod.fst hx).symm.trans (focus_excl_iff.mp ticket))

theorem PadHistory.no_reuse {snapshots : List MachineState} (h : PadHistory w snapshots) :
    (snapshots.map MachineState.blindNonce).Nodup ∧
    ∀ n ∈ snapshots.map MachineState.blindNonce,
      focus (padPath n) w = .exclLeaf (.padTicket n) := by
  induction h with
  | nil => exact ⟨.nil, fun _ h => nomatch h⟩
  | cons ready _ ih =>
    obtain ⟨unique, prior⟩ := ih
    rw [List.map_cons, List.nodup_cons]
    refine ⟨⟨?_,unique⟩,?_⟩
    · intro reused
      have bad := prior _ reused
      rw [retirePad,focus_replace ready.ticket] at bad
      cases bad
    · intro n hn
      rcases List.mem_cons.mp hn with rfl | used
      · exact ready.ticket
      · exact ticket_before ready (prior n used)

/-- Retirement changes only the selected ticket, even under a compressed guard. -/
theorem PadReady.preserve {n : Nat} {k : ExclKind} (h : PadReady s w)
    (ne : n ≠ s.blindNonce) (other : focus (padPath n) w = .exclLeaf k) :
    focus (padPath n) (retirePad s w) = .exclLeaf k := by
  have diff : padPath n ≠ padPath s.blindNonce :=
    fun e => ne (radix_injective (List.cons.inj e).2)
  have eq := guardedReads_writeExcl _ (some (.retiredPad s.blindNonce)) _ _
    (focus_excl_iff.mp h.ticket) (padPath n)
  rw [ite_eq_right diff] at eq
  exact focus_excl_iff.mpr ((congrArg Prod.fst eq).trans (focus_excl_iff.mp other))

/-- Two adjacent tickets in one radix tree. Their streams can be arbitrary.
The absence of a third stream is independent of retirement of the first two. -/
@[expose] def padPairInitial (p q : BlindPads) : MachineState :=
  { ipcInitial with padTape := fun n =>
      if n = 0 then some p else if n = 1 then some q else none }

@[expose] def padPairOwn : UmemView :=
  node fun i =>
    if i = 2 then node fun j =>
      if j = 0 then .exclLeaf (.padTicket 0)
      else if j = 1 then .exclLeaf (.padTicket 1) else .hole
    else .hole

theorem pad_pair_realized (p q : BlindPads) :
    concreteUmemHeapModel.realizes (padPairInitial p q) padPairOwn := by
  change Located (padPairInitial p q) [] padPairOwn
  unfold padPairOwn
  apply located_node
  intro i
  split
  · subst i
    apply located_node
    intro j
    split
    · subst j
      exact located_leaf (.fresh 0 (Nat.zero_le _))
    · split
      · subst j
        exact located_leaf (.fresh 1 (Nat.zero_le _))
      · exact located_empty
  · exact located_empty

/-- A concrete provisioned entry, parametric in the entire pad stream. -/
@[expose] def padInitial (stream : BlindPads) : MachineState :=
  { ipcInitial with padTape := fun n => if n = 0 then some stream else none }

/-- Provisioning a second stream changes only the lookup at nonce one.
Neither fixture supplies an implicit stream after its last ticket. -/
theorem pad_tape_bounds (p q : BlindPads) (n : Nat) :
    (padInitial p).padTape (n+1) = none ∧
    (padPairInitial p q).padTape (n+2) = none := by
  simp only [padInitial,padPairInitial,Nat.succ_ne_zero,Nat.succ.injEq,↓reduceIte,true_and]

@[expose] def padOwn : UmemView := singleton (padPath 0) (.padTicket 0)

theorem pad_ready (stream : BlindPads) : PadReady (padInitial stream) padOwn :=
  ⟨rfl,⟨stream,rfl⟩,rfl⟩

theorem pad_realized (stream : BlindPads) :
    concreteUmemHeapModel.realizes (padInitial stream) padOwn :=
  realizes_singleton (.fresh 0 (Nat.le_refl _))

/-- A closed, physically backed nonempty history. The stream here is a
deterministic test fixture, not an entropy source. -/
theorem pad_history_live :
    PadReady (padInitial (fun _ => 37)) padOwn ∧
    PadHistory padOwn [padInitial (fun _ => 37)] ∧
    concreteUmemHeapModel.realizes (padInitial (fun _ => 37)) padOwn :=
  ⟨pad_ready _,.cons (pad_ready _) .nil,pad_realized _⟩

end Aurora.Core.Spatial
