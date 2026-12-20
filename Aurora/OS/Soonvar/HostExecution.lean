module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.OS.Soonvar.HostMembrane

/-!
# Executable anchorcalls and Mode A host-tree transitions

The host owns both the sorted opening and its root. A read replays exactly the requested
suffix of its most recent deltas. A turn atomically spends and emits through the same
two downcalls available independently. Failure returns no new ledger or caller state.
-/

public section

namespace Aurora.OS.Soonvar

/-- Per-domain host snapshot. The bounded journal is newest first. Each entry stores
the root *before* the insertion and the delta containing the root *after* it.
Only the host provides `pendingIo`, a single-use receipt from the actual external
transfer. An anchorcall cannot create a receipt or change the observed amounts. -/
structure HostLedger where
  roots   : SpineRoots4
  spent   : List ScopedNullifier
  balance : Nat
  journal : List (Hash256 × GapDelta) := []
  pendingIo : Option HostIoEscrow := none

/-- Every successful call returns the resulting roots in `host`, the metered caller
state and, for `sysReadRoots`, a refreshed gap witness. -/
structure AnchorResult (L : Type) where
  host    : HostLedger
  slot    : SoonvarState L
  witness : Option StatelessGapWitness

namespace HostLedger

@[expose] def opens (host : HostLedger) (H : Compress) : Bool :=
  isStrictlySorted host.spent && equalDigest host.roots.rGap (spentRoot H host.spent)

/-- Transparent equality over the full root and every scoped key, including
their order and multiplicity. -/
@[expose] def sameDeltas (a b : List GapDelta) : Bool :=
  a.isEqv b fun x y =>
    equalDigest x.newRoot y.newRoot &&
    decide (x.insertedKeys.map ScopedNullifier.orderKey = y.insertedKeys.map ScopedNullifier.orderKey)

theorem sameDeltas_iff (a b : List GapDelta) : sameDeltas a b = true ↔ a = b := by
  unfold sameDeltas
  induction a generalizing b with
  | nil => cases b <;> simp [List.isEqv]
  | cons x xs ih =>
    cases b with
    | nil => simp [List.isEqv]
    | cons y ys =>
      cases x
      cases y
      rw [List.isEqv_cons_cons, Bool.and_eq_true, ih]
      simp only [Bool.and_eq_true, equalDigest_iff, decide_eq_true_eq,
        List.map_inj_right (f := ScopedNullifier.orderKey) (fun _ _ h => ScopedNullifier.orderKey_injective h),
        List.cons.injEq, GapDelta.mk.injEq, and_comm]

/-- The host selects the trusted root independently of the supplied witness. A client requesting
zero deltas must already be at the head. -/
@[expose] def readBase (host : HostLedger) (ds : List GapDelta) : Option Hash256 :=
  if ds.length ≤ gapRingCapacity then
    let entries := (host.journal.take ds.length).reverse
    if sameDeltas (entries.map Prod.snd) ds then
      some (entries.head?.map Prod.fst |>.getD host.roots.rGap)
    else none
  else none

theorem readBase_iff (host : HostLedger) (ds : List GapDelta) (base : Hash256) :
    host.readBase ds = some base ↔
      ds.length ≤ gapRingCapacity ∧
      (host.journal.take ds.length).reverse.map Prod.snd = ds ∧
      ((host.journal.take ds.length).reverse.head?.map Prod.fst).getD host.roots.rGap = base := by
  simp only [readBase, Option.ite_none_right_eq_some, sameDeltas_iff, Option.some.injEq]

/-- Also check the actual host set. Gap safety then holds for arbitrary `H` without
assuming injectivity of the compression function. -/
@[expose] def readRoots (host : HostLedger) (H : Compress)
    (baseSpent : List ScopedNullifier) (w : StatelessGapWitness) (ds : List GapDelta) :
    Option StatelessGapWitness :=
  if host.opens H && host.spent.all (fun nf => gapNonOverlapping w.gap nf.orderKey) then
    (host.readBase ds).bind fun base =>
      fastForwardGapWitness H base host.roots.rGap baseSpent w ds
  else none

/-- Mode A callers can submit nullifiers in any order. Sorting retains duplicates,
which are rejected by the same strict check used by the Mode B receiver. -/
@[expose] def ordered (nfs : List ScopedNullifier) : List ScopedNullifier :=
  nfs.mergeSort (fun a b => decide (a.orderKey ≤ b.orderKey))

@[expose] def recordBurn (host : HostLedger) (H : Compress)
    (batch merged : List ScopedNullifier) : HostLedger :=
  let root := spentRoot H merged
  let delta : GapDelta := ⟨batch, root⟩
  { host with
    roots := { host.roots with rGap := root }
    spent := merged
    journal := if batch.isEmpty then host.journal
      else ((host.roots.rGap, delta) :: host.journal).take gapRingCapacity }

@[expose] def burn (host : HostLedger) (H : Compress) (nfs : List ScopedNullifier) :
    Option HostLedger :=
  let batch := ordered nfs
  if host.opens H && isStrictlySorted batch then
    (mergeSortedNullifiers host.spent batch).map (host.recordBurn H batch)
  else none

@[expose] def emit (host : HostLedger) (H : Compress) (batch : CommitBatch) : HostLedger :=
  { host with roots := { host.roots with rTct := applyEmitCommits H host.roots.rTct batch } }

@[expose] def settle (host : HostLedger) (io : HostIoEscrow) : Option HostLedger :=
  if host.pendingIo = some io ∧ io.domainBalance = host.balance then
    (applyFlashSandwich io).map fun balance =>
      { host with balance := balance, pendingIo := none }
  else none

end HostLedger

/-- Each accepted host downcall costs one anchor touch, even a read. The host has
no way to narrow the LVar or update its escrow during one of these calls. -/
@[expose] def execAnchorcall {L : Type} (H : Compress) (host : HostLedger)
    (st : SoonvarState L) (call : Anchorcall) : Option (AnchorResult L) :=
  let touched := { st with anchorTouches := st.anchorTouches + 1 }
  match call with
  | .sysReadRoots base w ds =>
    (host.readRoots H base w ds).map fun fresh => ⟨host, touched, some fresh⟩
  | .sysBurnNullifiers nfs => (host.burn H nfs).map fun next => ⟨next, touched, none⟩
  | .sysEmitCommits batch => some ⟨host.emit H batch, touched, none⟩
  | .sysHostIo io => (host.settle io).map fun next => ⟨next, touched, none⟩

/-- The external DA root is the other input of `SYS_EMIT_COMMITS`. The statement's
post-root must bind it together with the ordered output commitments. This verifies
the host transition, leaving validation of a user program's proof to the receiver. -/
@[expose] def verifyModeATurn {L : Type} (H : Compress) (host : HostLedger)
    (st : SoonvarState L) (daRoot : Hash256) (s : ModeATurnStmt) : Option (AnchorResult L) :=
  if equalDigest s.vk (verifyModeVkDomain .modeA_lairTurn) &&
      equalDigest s.preTctRoot host.roots.rTct then
    (execAnchorcall H host st (.sysBurnNullifiers s.nullifiers)).bind fun burned =>
      (execAnchorcall H burned.host burned.slot (.sysEmitCommits ⟨s.commits, daRoot⟩)).bind
        fun issued => if equalDigest s.postTctRoot issued.host.roots.rTct then some issued else none
  else none

theorem execAnchorcall_metered {L : Type} (H : Compress) (host : HostLedger)
    (st : SoonvarState L) (call : Anchorcall) (out : AnchorResult L)
    (h : execAnchorcall H host st call = some out) :
    out.slot = { st with anchorTouches := st.anchorTouches + 1 } := by
  cases call <;> simp only [execAnchorcall, Option.map_eq_some_iff, Option.some.injEq] at h
  · obtain ⟨_, _, rfl⟩ := h
    rfl
  · obtain ⟨_, _, rfl⟩ := h
    rfl
  · cases h
    rfl
  · obtain ⟨_, _, rfl⟩ := h
    rfl

theorem execAnchorcall_read_sound {L : Type} (H : Compress) (host : HostLedger)
    (st : SoonvarState L) (baseSpent : List ScopedNullifier) (w : StatelessGapWitness)
    (ds : List GapDelta) (out : AnchorResult L)
    (h : execAnchorcall H host st (.sysReadRoots baseSpent w ds) = some out) :
    out.host = host ∧ out.slot.anchorTouches = st.anchorTouches + 1 ∧
    host.readBase ds = some w.epochRoot ∧ ds.length ≤ gapRingCapacity ∧
    (host.journal.take ds.length).reverse.map Prod.snd = ds ∧
    out.witness = some { w with epochRoot := host.roots.rGap } ∧
    w.queryKey ∉ host.spent ∧ host.roots.rGap = spentRoot H host.spent := by
  simp only [execAnchorcall, Option.map_eq_some_iff] at h
  obtain ⟨fresh, hr, rfl⟩ := h
  unfold HostLedger.readRoots at hr
  split at hr
  · next valid =>
      obtain ⟨base, hb, hf⟩ := Option.bind_eq_some_iff.mp hr
      obtain ⟨hlen, hepoch, _, hquery, hgap, hcov, _⟩ :=
        statelessGap_fastForward_preserves_nonMembership H base host.roots.rGap
          baseSpent w fresh ds hf
      simp only [HostLedger.opens, Bool.and_eq_true, List.all_eq_true, equalDigest_iff] at valid
      refine ⟨rfl, rfl, by rw [hepoch, hb], hlen,
        ((HostLedger.readBase_iff host ds base).mp hb).2.1, ?_, ?_, valid.1.2⟩
      · unfold fastForwardGapWitness at hf
        split at hf
        · cases hf
          rfl
        · contradiction
      · intro hin
        have outside := valid.2 _ hin
        simp only [gapNonOverlapping, decide_eq_true_eq] at outside
        simp only [GapInterval.covers, hgap, hquery, decide_eq_true_eq] at hcov
        omega
  · contradiction

theorem execAnchorcall_io_solvent {L : Type} (H : Compress) (host : HostLedger)
    (st : SoonvarState L) (io : HostIoEscrow) (out : AnchorResult L)
    (h : execAnchorcall H host st (.sysHostIo io) = some out) :
    host.pendingIo = some io ∧ io.domainBalance = host.balance ∧
    host.balance ≤ out.host.balance ∧ io.minReturnFloor ≤ io.returned ∧
    out.host = { host with balance := host.balance + (io.returned - io.borrowed), pendingIo := none } := by
  simp only [execAnchorcall, Option.map_eq_some_iff] at h
  obtain ⟨next, hs, rfl⟩ := h
  unfold HostLedger.settle at hs
  split at hs
  · next guards =>
      obtain ⟨receipt, balance⟩ := guards
      obtain ⟨post, hp, rfl⟩ := Option.map_eq_some_iff.mp hs
      obtain ⟨hmono, hmin, hpost⟩ := flashSandwich_net_solvent io post hp
      rw [balance] at hmono hpost
      exact ⟨receipt, balance, hmono, hmin, by rw [hpost]⟩
  · contradiction

/-- No second settlement can succeed until the host records another receipt,
even when the first transfer returned exactly the amount borrowed. -/
theorem execAnchorcall_io_no_replay {L : Type} (H : Compress) (host : HostLedger)
    (st : SoonvarState L) (io retry : HostIoEscrow) (out : AnchorResult L)
    (h : execAnchorcall H host st (.sysHostIo io) = some out) :
    execAnchorcall H out.host out.slot (.sysHostIo retry) = none := by
  obtain ⟨_, _, _, _, consumed⟩ := execAnchorcall_io_solvent H host st io out h
  rw [consumed]
  simp only [execAnchorcall, HostLedger.settle, reduceCtorEq, false_and, ↓reduceIte, Option.map_none]

/-- An accepted burn is also an authenticated gap delta. Reuse the Mode B proof to
obtain exact membership and duplicate rejection for the *original* input order. -/
theorem HostLedger.burn_sound (H : Compress) (host : HostLedger)
    (nfs : List ScopedNullifier) (post : HostLedger) (h : host.burn H nfs = some post) :
    host.opens H = true ∧ (host.spent ++ nfs).Nodup ∧ post.opens H = true ∧
    (∀ z, z ∈ post.spent ↔ z ∈ host.spent ++ nfs) ∧
    post = host.recordBurn H (ordered nfs) post.spent := by
  unfold burn at h
  dsimp only at h
  split at h
  · next cond =>
      obtain ⟨valid, sorted⟩ := Bool.and_eq_true_iff.mp cond
      obtain ⟨merged, hm, rfl⟩ := Option.map_eq_some_iff.mp h
      let d : GapDelta := ⟨ordered nfs, spentRoot H merged⟩
      have step : d.advance H host.spent = some merged := by
        simp only [d, GapDelta.advance, sorted, hm, equalDigest_iff, ↓reduceIte]
      obtain ⟨nd, hs, mem, _⟩ :=
        d.advance_sound H host.spent merged (Bool.and_eq_true_iff.mp valid).1 step
      have hp : (host.spent ++ ordered nfs).Perm (host.spent ++ nfs) :=
        List.Perm.append_left _ (List.mergeSort_perm _ _)
      refine ⟨valid, hp.nodup_iff.mp nd, ?_, fun z => (mem z).trans hp.mem_iff, rfl⟩
      simp only [opens, recordBurn, hs, Bool.true_and, equalDigest_iff]
  · contradiction

/-- Exact acceptance criterion. The pre-root and VK are checked against the host
and Mode A domain, and the post-root is computed from the whole commitment batch.
No state escapes on any rejected turn, even one rejected after the burn. -/
theorem verifyModeATurn_iff {L : Type} (H : Compress) (host : HostLedger)
    (st : SoonvarState L) (da : Hash256) (s : ModeATurnStmt) (out : AnchorResult L) :
    verifyModeATurn H host st da s = some out ↔
      s.vk = verifyModeVkDomain .modeA_lairTurn ∧ s.preTctRoot = host.roots.rTct ∧
      ∃ burned, host.burn H s.nullifiers = some burned ∧
        s.postTctRoot = applyEmitCommits H burned.roots.rTct ⟨s.commits, da⟩ ∧
        ⟨burned.emit H ⟨s.commits, da⟩, { st with anchorTouches := st.anchorTouches + 2 }, none⟩ = out := by
  simp only [verifyModeATurn, execAnchorcall, Option.bind_map, Option.bind_some,
    Option.ite_none_right_eq_some, Option.bind_eq_some_iff, Function.comp_apply,
    Bool.and_eq_true, equalDigest_iff, Option.some.injEq, and_assoc, HostLedger.emit]

/-- Every successful turn preserves the rest of the spine, updates both roots,
and consumes all its nullifiers exactly once. -/
theorem verifyModeATurn_sound {L : Type} (H : Compress) (host : HostLedger)
    (st : SoonvarState L) (da : Hash256) (s : ModeATurnStmt) (out : AnchorResult L)
    (h : verifyModeATurn H host st da s = some out) :
    s.vk = verifyModeVkDomain .modeA_lairTurn ∧ s.preTctRoot = host.roots.rTct ∧
    s.postTctRoot = applyEmitCommits H s.preTctRoot ⟨s.commits, da⟩ ∧
    out.host.roots = { host.roots with rGap := spentRoot H out.host.spent, rTct := s.postTctRoot } ∧
    (host.spent ++ s.nullifiers).Nodup ∧
    (∀ z, z ∈ out.host.spent ↔ z ∈ host.spent ++ s.nullifiers) ∧
    out.host.opens H = true ∧ out.host.balance = host.balance ∧
    out.slot.anchorTouches = st.anchorTouches + 2 := by
  obtain ⟨vk, pre, burned, hb, post, rfl⟩ := (verifyModeATurn_iff H host st da s out).mp h
  obtain ⟨_, nd, valid, mem, eq⟩ := HostLedger.burn_sound H host _ burned hb
  refine ⟨vk, pre, ?_, ?_, nd, mem, valid, ?_, rfl⟩
  · rw [pre, post, eq]
    rfl
  · rw [post, eq]
    rfl
  · rw [eq]
    rfl

/-- The call uses the slot returned by the local update. Hence the first nonlocal
operation touches the anchor once, regardless of how the bound was narrowed. -/
theorem narrowLVar_then_anchor {L : Type} [DecidableEq L] (lat : LVarLattice L)
    (H : Compress) (host : HostLedger) (st narrowed : SoonvarState L) (delta : L)
    (call : Anchorcall) (out : AnchorResult L)
    (localStep : narrowLVar lat st delta = .ok narrowed)
    (hostStep : execAnchorcall H host narrowed call = some out) :
    narrowed.anchorTouches = st.anchorTouches ∧ out.slot.anchorTouches = st.anchorTouches + 1 ∧
    out.slot.currentBound = narrowed.currentBound := by
  have untouched := narrowLVar_zero_anchor lat st delta narrowed localStep
  rw [execAnchorcall_metered H host narrowed call out hostStep]
  exact ⟨untouched, congrArg Nat.succ untouched, rfl⟩

/-- Replay per-transaction statements. Each pair carries the corresponding DA root.
The empty chain also validates the host opening. -/
@[expose] def runModeATurns {L : Type} (H : Compress) :
    HostLedger → SoonvarState L → List (Hash256 × ModeATurnStmt) → Option (AnchorResult L)
  | host, st, [] => if host.opens H then some ⟨host, st, none⟩ else none
  | host, st, (da, s) :: rest =>
    (verifyModeATurn H host st da s).bind fun next => runModeATurns H next.host next.slot rest

/-- A turn cannot replay a spend after any number of intermediate turns. The same
execution binds the ordered commitment history and charges exactly two calls per turn. -/
theorem runModeATurns_sound {L : Type} (H : Compress) (host : HostLedger)
    (st : SoonvarState L) (chain : List (Hash256 × ModeATurnStmt)) (out : AnchorResult L)
    (h : runModeATurns H host st chain = some out) :
    out.host.opens H = true ∧
    (host.spent ++ chain.flatMap (fun t => t.2.nullifiers)).Nodup ∧
    (∀ z, z ∈ out.host.spent ↔ z ∈ host.spent ++ chain.flatMap (fun t => t.2.nullifiers)) ∧
    out.host.roots.rTct = chain.foldl (fun r t => applyEmitCommits H r ⟨t.2.commits, t.1⟩)
      host.roots.rTct ∧
    out.slot.anchorTouches = st.anchorTouches + 2 * chain.length := by
  induction chain generalizing host st with
  | nil =>
    rw [runModeATurns] at h
    split at h
    · next valid =>
        cases h
        rw [List.flatMap_nil, List.append_nil]
        exact ⟨valid, strictlySorted_nodup _ (Bool.and_eq_true_iff.mp valid).1, fun _ => Iff.rfl,
          rfl, rfl⟩
    · contradiction
  | cons t rest ih =>
    obtain ⟨da, s⟩ := t
    rw [runModeATurns] at h
    obtain ⟨next, hnext, hrest⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, pre, post, roots, nd, hm, _, _, meter⟩ :=
      verifyModeATurn_sound H host st da s next hnext
    obtain ⟨valid, all, mem, tct, calls⟩ := ih next.host next.slot hrest
    obtain ⟨_, tail, disjoint⟩ := List.nodup_append.mp all
    rw [List.flatMap_cons, ← List.append_assoc]
    refine ⟨valid, List.nodup_append.mpr ⟨nd, tail, fun a ha => disjoint a ((hm a).mpr ha)⟩,
      ?_, ?_, ?_⟩
    · intro z
      rw [mem, List.mem_append, hm, ← List.mem_append]
    · simp only [tct, roots, List.foldl_cons, post, pre]
    · rw [calls, meter, List.length_cons]
      omega

namespace Regression

@[expose] def anchorHost : HostLedger := ⟨testSpine 0 [], [], 20, [], some ⟨20, 6, 8, 7⟩⟩

@[expose] def anchorTurn : ModeATurnStmt :=
  ⟨verifyModeVkDomain .modeA_lairTurn, testWord 1,
    applyEmitCommits testCompress (testWord 1) ⟨[testWord 11], testWord 9⟩,
    [testNF 5, testNF 3], [testWord 11]⟩

/-- Start unsorted, read from the old gap root after the turn, then borrow and
settle against the resulting state. These calls touch the same slot four times. -/
@[expose] def anchorTrace : Option (AnchorResult Nat) := do
  let turned ← verifyModeATurn testCompress anchorHost (testPending 12) (testWord 9) anchorTurn
  let delta : GapDelta := ⟨[testNF 3, testNF 5], spentRoot testCompress [testNF 3, testNF 5]⟩
  let w : StatelessGapWitness := ⟨⟨6, 10⟩, testNF 7, anchorHost.roots.rGap⟩
  let read ← execAnchorcall testCompress turned.host turned.slot (.sysReadRoots [] w [delta])
  execAnchorcall testCompress read.host read.slot (.sysHostIo ⟨20, 6, 8, 7⟩)

theorem modeA_anchor_trace :
    anchorTrace.map (fun out => (out.host.balance, out.slot.anchorTouches,
      out.host.spent.map (fun nf => nf.payload.w0))) = some (22, 4, [3, 5]) := by
  simp only [anchorTrace, verifyModeATurn, execAnchorcall, anchorHost, anchorTurn,
    HostLedger.burn, HostLedger.ordered, List.mergeSort_pair, HostLedger.readRoots,
    fastForwardGapWitness, checkGapTransitions, GapDelta.advance, mergeSortedNullifiers]
  decide

theorem modeA_rejects_changed_inputs :
    let attempt := fun s => (verifyModeATurn testCompress anchorHost (testPending 12) (testWord 9) s).isNone
    attempt { anchorTurn with vk := verifyModeVkDomain .modeB_spineRotate } = true ∧
    attempt { anchorTurn with preTctRoot := testWord 0 } = true ∧
    attempt { anchorTurn with postTctRoot := testWord 0 } = true ∧
    attempt { anchorTurn with commits := [testWord 12] } = true ∧
    attempt { anchorTurn with nullifiers := [testNF 3, testNF 3] } = true ∧
    (verifyModeATurn testCompress anchorHost (testPending 12) (testWord 8) anchorTurn).isNone = true := by
  simp only [verifyModeATurn, execAnchorcall, anchorHost, anchorTurn,
    HostLedger.burn, HostLedger.ordered, List.mergeSort_pair, mergeSortedNullifiers]
  decide

theorem anchor_reads_zero_payload :
    let w : StatelessGapWitness := ⟨⟨0, 2⟩, testNF 0, anchorHost.roots.rGap⟩
    let read := execAnchorcall testCompress anchorHost (testPending 12) (.sysReadRoots [] w [])
    read.map (fun out => out.slot.anchorTouches) = some 1 := by
  decide

theorem anchor_rejects_forged_io_and_gap :
    let rejected := fun op => (execAnchorcall testCompress anchorHost (testPending 12) op).isNone
    rejected (.sysHostIo ⟨99, 80, 90, 70⟩) = true ∧
    rejected (.sysHostIo ⟨20, 6, 1000, 7⟩) = true ∧
    rejected (.sysHostIo ⟨20, 1, 8, 7⟩) = true ∧
    rejected (.sysHostIo ⟨20, 6, 8, 1⟩) = true ∧
    rejected (.sysHostIo ⟨20, 7, 6, 5⟩) = true ∧
    rejected (.sysReadRoots [] ⟨⟨6, 10⟩, testNF 7, anchorHost.roots.rGap⟩
      [⟨[], anchorHost.roots.rGap⟩]) = true := by
  decide

/-- An exact refund leaves the balance unchanged. Only receipt consumption
can distinguish the replay here. -/
theorem anchor_neutral_settlement_no_replay :
    let io : HostIoEscrow := ⟨20, 6, 6, 5⟩
    let host := { anchorHost with pendingIo := some io }
    let settled := execAnchorcall testCompress host (testPending 12) (.sysHostIo io)
    settled.isSome = true ∧
      (settled.bind fun out => execAnchorcall testCompress out.host out.slot (.sysHostIo io)).isNone = true := by
  decide

end Regression

end Aurora.OS.Soonvar
end
