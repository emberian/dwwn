module
public import Aurora.Core.OpenHypergraph
import all Aurora.Core.OpenHypergraph.Net
public import Aurora.OS.Soonvar.SlotBridge
public import Aurora.Core.BunchedUmem.GuardedWrite

/-!
# Offline settlement of a graded optic

The DA code below is fractional repetition. Each wire is absent at fewer
than k providers, so *any* k distinct survivors cover the entire tape.
This costs more storage than an MDS code but needs no field assumption on
the signature. Roots authenticate the indexed chunks. Availability assumes
honest delivery by the survivors, and does not assume collision freedom or
that any particular provider stays online. The exit needs no chunks at all.

The capital at risk is the owner's escrowed bounty. The solver's separate
grief bond is burned on timeout. Only software continuations are admitted
here, so no DMA fence is outstanding at the refund deadline.
-/

public section
namespace Aurora.OS.OpenWorld
open Aurora.Core Aurora.Core.Syntax Aurora.Core.Umem Aurora.Core.OpenHypergraph
open Aurora.OS.Soonvar
open Aurora.Prelude (Digest384 digest384Eq digest384Eq_eq_true_iff)

variable {n : Nat} {A : Type}

structure Striping (n : Nat) where
  k_of_n : Nat
  possible : k_of_n ≤ n
  omitted : Nat → List (Fin n)
  cover : ∀ w, (omitted w).length < k_of_n

abbrev Chunk (A : Type) := List (Option A)
abbrev ChunkRoot (n : Nat) (A : Type) := Fin n → Chunk A → Digest384

/-- A cold bearer can only invoke the canonical abort for this generation.
The kernel directory, never the bearer, supplies the claimant and amount. -/
structure RecoveryManifest (n : Nat) extends Striping n where
  chunkRoots : Vector Digest384 n
  fundedRetentionThroughEra : Nat
  exitCapsule : Nat × Nat

@[expose] def Striping.encode (p : Striping n) (ws : List Nat) (v : Nat → A)
    (i : Fin n) : Chunk A :=
  ws.map fun w => if i ∈ p.omitted w then none else some (v w)

@[expose] def Striping.decode (p : Striping n) (live : List (Fin n)) :
    List Nat → (Fin n → Chunk A) → Option (List A)
  | [], _ => some []
  | w :: ws, chunks => do
    let i ← live.find? (fun j => decide (j ∉ p.omitted w))
    let x ← (chunks i).head?.join
    let xs ← p.decode live ws (fun j => (chunks j).tail)
    return x :: xs

theorem Striping.decode_survivors (p : Striping n) (live : List (Fin n))
    (unique : live.Nodup) (quorum : p.k_of_n ≤ live.length)
    (ws : List Nat) (v : Nat → A) (chunks : Fin n → Chunk A)
    (delivered : ∀ i ∈ live, chunks i = p.encode ws v i) :
    p.decode live ws chunks = some (ws.map v) := by
  induction ws generalizing chunks with
  | nil => rfl
  | cons w ws ih =>
    have tail : ∀ i ∈ live, (chunks i).tail = p.encode ws v i := by
      intro i hi
      rw [delivered i hi]
      rfl
    unfold decode
    cases found : live.find? (fun j => decide (j ∉ p.omitted w)) with
    | none =>
      have subset : live ⊆ p.omitted w := by
        intro j hj
        apply Decidable.byContradiction; intro absent
        exact List.find?_eq_none.mp found j hj (decide_eq_true absent)
      exact False.elim ((Nat.not_lt_of_ge (Nat.le_trans quorum
        (unique.length_le_of_subset subset))) (p.cover w))
    | some i =>
      have present : i ∉ p.omitted w := by simpa only [decide_eq_true_eq] using List.find?_some found
      have head : (chunks i).head?.join = some (v w) := by
        rw [delivered i (List.mem_of_find?_eq_some found)]
        simp only [encode, List.map_cons, present, ↓reduceIte, List.head?_cons, Option.join]
        rfl
      simp only [head, ih _ tail, List.map_cons, pure, bind, Option.bind]

@[expose] def Striping.seal (p : Striping n) (root : ChunkRoot n A)
    (chunks : Fin n → Chunk A) (through : Nat) (ticket : Nat × Nat) :
    RecoveryManifest n :=
  ⟨p, Vector.ofFn (fun i => root i (chunks i)), through, ticket⟩

@[expose] def RecoveryManifest.pull (m : RecoveryManifest n) (root : ChunkRoot n A)
    (now : Nat) (live : List (Fin n)) (ws : List Nat) (chunks : Fin n → Chunk A) :
    Option (List A) :=
  if now ≤ m.fundedRetentionThroughEra ∧ live.Nodup ∧ m.k_of_n ≤ live.length ∧
      live.all (fun i => digest384Eq (root i (chunks i)) m.chunkRoots[i.val]) then
    m.decode live ws chunks
  else none

theorem pull_survivors (p : Striping n) (root : ChunkRoot n A) (now through : Nat)
    (ticket : Nat × Nat) (live : List (Fin n)) (ws : List Nat) (v : Nat → A)
    (chunks : Fin n → Chunk A) (funded : now ≤ through) (unique : live.Nodup)
    (quorum : p.k_of_n ≤ live.length) (delivered : ∀ i ∈ live, chunks i = p.encode ws v i) :
    (p.seal root (p.encode ws v) through ticket).pull root now live ws chunks =
      some (ws.map v) := by
  unfold RecoveryManifest.pull
  rw [ite_eq_left]
  · exact p.decode_survivors live unique quorum ws v chunks delivered
  · refine ⟨funded, unique, quorum, List.all_eq_true.mpr ?_⟩
    intro i hi
    rw [digest384Eq_eq_true_iff, delivered i hi]
    simp only [Striping.seal, Vector.getElem_ofFn]

variable {Sig : AlgSig} {r : Sig.Regime} {Φ : List (Ty Sig × SecrecyLabel)}
  {pIn pOut : Nat} {S P : Ty Sig}

/-- Addresses are assigned by the workspace. At the park boundary consumed
pads are represented by tombstones, never by spendable copies. -/
structure PortLayout (A : Type) where
  port : Nat → NibPath
  residual : Nat → NibPath
  pad : Nat → NibPath
  digest : Nat → A → ByteArray

@[expose] def PortLayout.backed (layout : PortLayout (Sig.Carrier r)) (net : HNet Sig)
    (mask : CutMask) (v : RegimeAssign Sig r) (released held : UmemView) : Bool :=
  hasExcl held &&
  (net.outputs.all fun w =>
    decide ((net.wires[w]?).map WireDecl.sec = some .pub) &&
    decide (guardedSensoryAt (layout.port w) released = some (layout.digest w (v w)))) &&
  ((toOptic mask net).residuals.all fun w =>
    decide ((net.wires[w]?).map WireDecl.sec = some .pub) &&
    decide (w ∉ net.padInputs) &&
    decide (guardedSensoryAt (layout.residual w) held = some (layout.digest w (v w))) &&
    decide (guardedSensoryAt (layout.residual w) released = none)) &&
  (net.padInputs.all fun w =>
    decide (guardedExclAt (layout.pad w) held = some (.retiredPad w)) &&
    decide (.padTicket w ∈ resourceIds held))

/-- Only a successful, graded forward evaluation may release the listed
ports and disperse the residual values. No whole valuation is sent. -/
@[expose] def disperseOptic (r : Sig.Regime) (mask : CutMask) (net : HNet Sig)
    (x : List (Sig.Carrier r)) (layout : PortLayout (Sig.Carrier r))
    (released held : UmemView) (p : Striping n) :
    Option (List (Sig.Carrier r) × Vector (Chunk (Sig.Carrier r)) n) :=
  if wfGraded (toHg net) then
    let optic := toOptic mask net
    (evalRegime r optic.fwd x).bind fun v =>
      if layout.backed net mask v released held then
        some (net.outputs.map v, Vector.ofFn (p.encode optic.residuals v))
      else none
  else none

/-- The canonical spine's no-tape law extends to the provider payloads.
Even a nonempty net needs no residual bytes when its edges are linear
and no input was requested explicitly. The manifest still names the slot. -/
theorem linear_dispersal_empty (r : Sig.Regime) (net : HNet Sig)
    (x : List (Sig.Carrier r)) (layout : PortLayout (Sig.Carrier r))
    (released held : UmemView) (p : Striping n) (reply : List (Sig.Carrier r))
    (chunks : Vector (Chunk (Sig.Carrier r)) n)
    (linear : net.edges.all (fun e => e.op.isZeroResidual) = true)
    (ok : disperseOptic r #[] net x layout released held p = some (reply, chunks)) :
    ∀ i : Fin n, chunks[i.val] = [] := by
  let spine : HypergraphOpticSpine Sig := stdHypergraphOpticSpine Sig
  have empty : (toOptic #[] net).residuals = [] := spine.linear_zero_residuals net linear
  unfold disperseOptic at ok
  split at ok
  case isFalse => contradiction
  obtain ⟨v, _, sent⟩ := Option.bind_eq_some_iff.mp ok
  split at sent
  case isFalse => contradiction
  cases sent
  intro i
  rw [Vector.getElem_ofFn, empty]
  rfl

/-- An admitted transaction emits a public reply and n indexed messages.
The kernel entry and exit capsule stay in the authenticated directory. -/
structure PendingCut (Sig : AlgSig) (r : Sig.Regime) (n : Nat)
    (Φ : List (Ty Sig × SecrecyLabel)) (pIn pOut : Nat) (S P : Ty Sig) where
  entry : ParkedSoonvar Sig Φ pIn pOut S P
  manifest : RecoveryManifest n
  reply : List (Sig.Carrier r)
  outgoing : Vector (Chunk (Sig.Carrier r)) n

/-- Commit dispersal and the generational park together. Require retention
through the actual skew-safe wake, including the full 2δ grace period. -/
@[expose] def parkOpticCut (r : Sig.Regime) (mask : CutMask) (net : HNet Sig)
    (x : List (Sig.Carrier r)) (layout : PortLayout (Sig.Carrier r))
    (p : Striping n) (root : ChunkRoot n (Sig.Carrier r)) (through : Nat)
    (lat : LVarLattice P.denote) (wheel : ClockWheel (Nat × Nat))
    (contract : SoonvarContract P.denote) (banks : SpaceBankTable)
    (slot : SoonSlotCell Sig Φ pIn pOut S P)
    (index owner ownerGen budget : Nat) (released held total : UmemView)
    (splitView : SplitView total released held)
    (resumeTerm : Term Sig ((P, .pub) :: Φ) [] pIn pOut S .pub)
    (abortState : S.denote) :
    Option (ClockWheel (Nat × Nat) × PendingCut Sig r n Φ pIn pOut S P) :=
  if contract.expiryEra + 2 * contract.skewDelta ≤ through then
    (disperseOptic r mask net x layout released held p).bind fun sent =>
      (parkSoonvarInSlot lat wheel contract banks slot index owner ownerGen budget false
        released held total splitView resumeTerm abortState).bind fun admitted =>
        admitted.2.cell.pending.map fun callback =>
          let manifest := p.seal root (fun i => sent.2[i.val]) through (index, callback.gen)
          (admitted.1, ⟨admitted.2, manifest, sent.1, sent.2⟩)
  else none

/-- The stored resumption is really linear, and every blinding edge
corresponds to exactly one use of a hidden pad with exclusive evidence
on the retained side of the split. -/
theorem parked_wire_ownership (net : HNet Sig) (mask : CutMask)
    (layout : PortLayout (Sig.Carrier r)) (v : RegimeAssign Sig r)
    (released held : UmemView) (graded : wfGraded (toHg net) = true)
    (backed : layout.backed net mask v released held = true)
    (separate : ∀ x ∈ resourceIds released, ∀ y ∈ resourceIds held, x ≠ y) :
    resumptionGrade held = .linExact ∧
    (∀ w ∈ net.outputs, (net.wires[w]?).map WireDecl.sec = some .pub ∧
      guardedSensoryAt (layout.port w) released = some (layout.digest w (v w))) ∧
    (∀ w ∈ (toOptic mask net).residuals, (net.wires[w]?).map WireDecl.sec = some .pub ∧
      w ∉ net.padInputs ∧
      guardedSensoryAt (layout.residual w) held = some (layout.digest w (v w)) ∧
      guardedSensoryAt (layout.residual w) released = none) ∧
    ∀ e ∈ net.edges, ∀ s holder tag ph, e.op = .blindCommit s holder tag ph →
      ∃ msg pad, e.srcs = [msg, pad] ∧
        net.wires[pad]? = some ⟨.alg s, .linExact, .hid⟩ ∧
        (readPorts net).count pad = 1 ∧
        guardedExclAt (layout.pad pad) held = some (.retiredPad pad) ∧
        .padTicket pad ∉ resourceIds released := by
  simp only [PortLayout.backed, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at backed
  obtain ⟨⟨⟨linear, pub⟩, tape⟩, pads⟩ := backed
  refine ⟨by rw [resumptionGrade, ite_eq_left linear], pub, ?_, ?_⟩
  · intro w hw
    exact ⟨(tape w hw).1.1.1, (tape w hw).1.1.2, (tape w hw).1.2, (tape w hw).2⟩
  · intro e he s holder tag ph op
    obtain ⟨msg, pad, shape, mem, grade, count⟩ :=
      (blindPads_count net graded).2 e he s holder tag ph op
    obtain ⟨spent, retained⟩ := pads pad mem
    exact ⟨msg, pad, shape, grade, count, spent, fun h => separate _ h _ retained rfl⟩

/-- A software slot returned by actual kernel admission has no deferred DMA
state. These fields are needed for the availability proof, not just safety. -/
private theorem software_slot
    (lat : LVarLattice P.denote) (wheel : ClockWheel (Nat × Nat))
    (contract : SoonvarContract P.denote) (banks : SpaceBankTable)
    (slot : SoonSlotCell Sig Φ pIn pOut S P)
    (index owner ownerGen budget : Nat) (released held total : UmemView)
    (splitView : SplitView total released held)
    (resumeTerm : Term Sig ((P, .pub) :: Φ) [] pIn pOut S .pub)
    (abortState : S.denote) (next : ClockWheel (Nat × Nat))
    (e : ParkedSoonvar Sig Φ pIn pOut S P)
    (ok : parkSoonvarInSlot lat wheel contract banks slot index owner ownerGen budget false
      released held total splitView resumeTerm abortState = some (next, e)) :
    e.cell.lease.needsDrainFence = false ∧ e.cell.deferred = none := by
  unfold parkSoonvarInSlot at ok
  split at ok
  case isFalse => contradiction
  obtain ⟨⟨cell, gen⟩, parked, timed⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨clock, state⟩, _, eq⟩ := Option.map_eq_some_iff.mp timed
  change (clock, ParkedSoonvar.mk cell state) = (next, e) at eq
  cases eq
  unfold parkSoonSlot at parked
  split at parked
  case isTrue => contradiction
  rename_i accepted
  split at parked
  case h_1 => contradiction
  cases parked
  refine ⟨rfl, ?_⟩
  change slot.deferred = none
  cases hd : slot.deferred with
  | none => rfl
  | some _ => simp [hd] at accepted

/-- The live invariant is about actual directory contents and actual
outgoing bytes. The proof parameter v is absent at settlement. -/
structure PendingCut.Live (c : PendingCut Sig r n Φ pIn pOut S P)
    (mask : CutMask) (net : HNet Sig) (v : RegimeAssign Sig r)
    (root : ChunkRoot n (Sig.Carrier r)) (lat : LVarLattice P.denote)
    (contract : SoonvarContract P.denote)
    (cb : DelimitedResumption Sig Φ pIn pOut S P) : Prop where
  graded : wfGraded (toHg net) = true
  funded : contract.expiryEra + 2 * contract.skewDelta ≤ c.manifest.fundedRetentionThroughEra
  escrow : c.entry.state = ⟨contract, lat.bot, false, .openPending, 0,
    contract.bounty, contract.griefBond, 0, 0, 0⟩
  software : cb.hasDmaInFlight = false
  linear : resumptionGrade cb.pHeld = .linExact
  cell : c.entry.cell = cb.liveSlot c.entry.cell.schedule c.entry.cell.lastRun
  exit : c.manifest.exitCapsule = (cb.slotIdx, cb.gen)
  release : c.reply = net.outputs.map v
  encoded : ∀ i : Fin n, c.outgoing[i.val] =
    c.manifest.toStriping.encode (toOptic mask net).residuals v i
  roots : c.manifest.chunkRoots = Vector.ofFn (fun i => root i c.outgoing[i.val])

private theorem software_shape
    (s : SoonSlotCell Sig Φ pIn pOut S P)
    (cb : DelimitedResumption Sig Φ pIn pOut S P)
    (present : s.pending = some cb) (inflight : s.lease.state = .inFlight cb.gen)
    (fence : s.lease.needsDrainFence = false) (software : cb.hasDmaInFlight = false)
    (deferral : s.deferred = none) :
    s = cb.liveSlot s.schedule s.lastRun := by
  obtain ⟨⟨d, lease⟩, p, sc, t, de⟩ := s
  dsimp only at present inflight fence deferral
  subst d p lease de
  simp only [DelimitedResumption.liveSlot, software]

theorem parkOpticCut_live (r : Sig.Regime) (mask : CutMask) (net : HNet Sig)
    (x : List (Sig.Carrier r)) (layout : PortLayout (Sig.Carrier r))
    (p : Striping n) (root : ChunkRoot n (Sig.Carrier r)) (through : Nat)
    (lat : LVarLattice P.denote) (wheel : ClockWheel (Nat × Nat))
    (contract : SoonvarContract P.denote) (banks : SpaceBankTable)
    (slot : SoonSlotCell Sig Φ pIn pOut S P)
    (index owner ownerGen budget : Nat) (released held total : UmemView)
    (splitView : SplitView total released held)
    (resumeTerm : Term Sig ((P, .pub) :: Φ) [] pIn pOut S .pub)
    (abortState : S.denote) (next : ClockWheel (Nat × Nat))
    (cut : PendingCut Sig r n Φ pIn pOut S P)
    (ok : parkOpticCut r mask net x layout p root through lat wheel contract banks slot
      index owner ownerGen budget released held total splitView resumeTerm abortState =
        some (next, cut)) :
    ∃ v cb, evalRegime r (toOptic mask net).fwd x = some v ∧
      cut.Live mask net v root lat contract cb ∧ cb.pReleased = released ∧ cb.pHeld = held ∧
      layout.backed net mask v released held = true ∧
      (∀ i ∈ resourceIds released, ∀ j ∈ resourceIds held, i ≠ j) ∧
      wheel.schedule (contract.expiryEra + 2 * contract.skewDelta) cut.manifest.exitCapsule =
        some next := by
  unfold parkOpticCut at ok
  split at ok
  case isFalse => contradiction
  rename_i funded
  obtain ⟨sent, send, parked⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨clock, e⟩, park, result⟩ := Option.bind_eq_some_iff.mp parked
  obtain ⟨cb, present, eq⟩ := Option.map_eq_some_iff.mp result
  unfold disperseOptic at send
  split at send
  case isFalse => contradiction
  rename_i graded
  obtain ⟨v, run, sentEq⟩ := Option.bind_eq_some_iff.mp send
  split at sentEq
  case isFalse => contradiction
  rename_i backed
  cases sentEq
  cases eq
  obtain ⟨_, _, escrow, gen, wake, inflight, pending, _, _, sep⟩ :=
    parkSoonvarInSlot_spec lat wheel contract banks slot index owner ownerGen budget false
      released held total splitView resumeTerm abortState clock e park
  obtain ⟨fence, deferral⟩ := software_slot lat wheel contract banks slot index owner
    ownerGen budget released held total splitView resumeTerm abortState clock e park
  change e.cell.pending = some cb at present
  rw [present] at pending
  cases pending
  refine ⟨v, ⟨index, gen, owner, ownerGen, budget, false, released, held, resumeTerm, abortState⟩,
    run, ?_, rfl, rfl, backed, sep, wake⟩
  refine ⟨graded, funded, escrow, rfl,
    (parked_wire_ownership net mask layout v released held graded backed sep).1,
    ?_, rfl, rfl, ?_, rfl⟩
  · exact software_shape e.cell _ present inflight fence rfl deferral
  · intro i
    dsimp only [Striping.seal]
    rw [Vector.getElem_ofFn]

variable [DecidableEq P.denote]

/-- Timeout uses the same escrow transition and kernel abort as any other
Soonvar. It takes no solver action, live DA handle or online owner proof. -/
@[expose] def coldExit (H : Soonvar.Compress) (lat : LVarLattice P.denote)
    (clock : ClockWheel (Nat × Nat)) (banks : SpaceBankTable)
    (entry : ParkedSoonvar Sig Φ pIn pOut S P) (m : RecoveryManifest n)
    (φ : PhiEnv Φ) (st : MachineState) :=
  dispatchSoonvar H lat clock banks entry m.exitCapsule .expireSlash φ st

theorem offlineAlice_full_principal
    {c : PendingCut Sig r n Φ pIn pOut S P} {mask : CutMask} {net : HNet Sig}
    {v : RegimeAssign Sig r} {root : ChunkRoot n (Sig.Carrier r)}
    {lat : LVarLattice P.denote} {contract : SoonvarContract P.denote}
    {cb : DelimitedResumption Sig Φ pIn pOut S P}
    (live : c.Live mask net v root lat contract cb)
    (H : Soonvar.Compress) (clock : ClockWheel (Nat × Nat)) (banks : SpaceBankTable)
    (φ : PhiEnv Φ) (st : MachineState)
    (expired : contract.expiryEra + 2 * contract.skewDelta ≤ clock.nowTick) :
    ∃ final post, coldExit H lat clock banks c.entry c.manifest φ st =
      some (final, .finished post cb.pHeld (.ok cb.abortState st, StepObs.empty)) ∧
      final.status = .slashedExpired ∧ final.ownerPayout = contract.bounty ∧
      final.escrowedBounty = 0 ∧ final.burnedStake = contract.griefBond ∧
      post.pending = none ∧ post.lease.state = .idle (cb.gen + 1) := by
  have past : clockWheelExpired clock.nowTick contract.expiryEra contract.skewDelta = true :=
    decide_eq_true expired
  have done := soonSlot_abort_software_returns_held cb c.entry.cell.schedule
    c.entry.cell.lastRun live.software st
  unfold coldExit dispatchSoonvar
  rw [live.exit, live.cell, live.escrow]
  simp only [show (cb.liveSlot c.entry.cell.schedule c.entry.cell.lastRun).pending = some cb
    from rfl, Option.bind, and_self, ↓reduceIte, settleOrSlashPendingCut, past, done, commitDispatch]
  exact ⟨_, _, rfl, rfl, Nat.zero_add _, rfl, Nat.zero_add _, rfl, rfl⟩

/-- Bob's input consists of the certified program, the capsule, surviving
indexed chunks and his cotangent. No access to Alice's valuation. -/
@[expose] def pullReverse (r : Sig.Regime) (net : HNet Sig) (mask : CutMask)
    (m : RecoveryManifest n) (root : ChunkRoot n (Sig.Carrier r))
    (now : Nat) (ids : List (Fin n)) (chunks : Fin n → Chunk (Sig.Carrier r))
    (q : RegimeAssign Sig r) : Option (RegimeAssign Sig r) :=
  let optic : HOptic Sig := toOptic mask net
  (m.pull root now ids optic.residuals chunks).bind fun tape =>
    evalRegime r optic.rev (tape ++ net.outputs.map q)

omit [DecidableEq P.denote] in
theorem PendingCut.Live.reverse_from_any_quorum
    {c : PendingCut Sig r n Φ pIn pOut S P} {mask : CutMask} {net : HNet Sig}
    {v : RegimeAssign Sig r} {root : ChunkRoot n (Sig.Carrier r)}
    {lat : LVarLattice P.denote} {contract : SoonvarContract P.denote}
    {cb : DelimitedResumption Sig Φ pIn pOut S P}
    (live : c.Live mask net v root lat contract cb)
    (now : Nat) (ids : List (Fin n)) (chunks : Fin n → Chunk (Sig.Carrier r))
    (q dx : RegimeAssign Sig r)
    (early : now < contract.expiryEra + 2 * contract.skewDelta)
    (unique : ids.Nodup) (quorum : c.manifest.k_of_n ≤ ids.length)
    (delivered : ∀ i ∈ ids, chunks i = c.outgoing[i.val]) :
    ∃ b, pullReverse r net mask c.manifest root now ids chunks q = some b ∧
      dotPorts r net.outputs q (jvpRegime r net v dx) = dotPorts r net.inputs b dx := by
  let p := c.manifest.toStriping
  let ws := (toOptic mask net).residuals
  have intact : ∀ i ∈ ids, chunks i = p.encode ws v i :=
    fun i hi => (delivered i hi).trans (live.encoded i)
  have same : p.seal root (p.encode ws v) c.manifest.fundedRetentionThroughEra
      c.manifest.exitCapsule = c.manifest := by
    have eq : (fun i : Fin n => c.outgoing[i.val]) = p.encode ws v := funext live.encoded
    rw [Striping.seal, ← eq, ← live.roots]
  have pull := pull_survivors p root now _ c.manifest.exitCapsule ids ws v chunks
    (Nat.le_trans (Nat.le_of_lt early) live.funded) unique quorum intact
  rw [same] at pull
  obtain ⟨b, rev, adj⟩ := reverse_correct r mask net v dx q
  refine ⟨b, ?_, adj⟩
  dsimp only [pullReverse]
  rw [pull]
  exact rev

/-- The program and its payload encoder are fixed by the host. A fill pays
only if the reverse image passes the pinned opening and the kernel closes
the continuation. The result keeps the continuation's actual trap or reply. -/
@[expose] def settleOptic (r : Sig.Regime) (net : HNet Sig) (mask : CutMask)
    (m : RecoveryManifest n) (root : ChunkRoot n (Sig.Carrier r))
    (ids : List (Fin n)) (chunks : Fin n → Chunk (Sig.Carrier r))
    (q : RegimeAssign Sig r) (payload : List (Sig.Carrier r) → P.denote)
    (vk lockHash salt : Soonvar.Hash256)
    (H : Soonvar.Compress) (lat : LVarLattice P.denote)
    (clock : ClockWheel (Nat × Nat)) (banks : SpaceBankTable)
    (entry : ParkedSoonvar Sig Φ pIn pOut S P) (φ : PhiEnv Φ) (st : MachineState) :
    Option (RegimeAssign Sig r × SoonvarState P.denote ×
      SlotOpResult Sig Φ pIn pOut S P) :=
  (pullReverse r net mask m root clock.nowTick ids chunks q).bind fun b =>
    (dispatchSoonvar H lat clock banks entry m.exitCapsule
      (.fill (payload (net.inputs.map b)) vk lockHash salt) φ st).bind fun result =>
      match result.2 with
      | .finished .. => if result.1.status = .filled then some (b, result) else none
      | _ => none

private theorem dispatched_fill_pays
    (entry : ParkedSoonvar Sig Φ pIn pOut S P)
    (lat : LVarLattice P.denote) (contract : SoonvarContract P.denote)
    (escrow : entry.state = ⟨contract, lat.bot, false, .openPending, 0,
      contract.bounty, contract.griefBond, 0, 0, 0⟩)
    (value : P.denote) (vk lockHash salt : Soonvar.Hash256)
    (ticket : Nat × Nat) (H : Soonvar.Compress)
    (clock : ClockWheel (Nat × Nat)) (banks : SpaceBankTable)
    (φ : PhiEnv Φ) (st : MachineState)
    (final : SoonvarState P.denote) (out : SlotOpResult Sig Φ pIn pOut S P)
    (ok : dispatchSoonvar H lat clock banks entry ticket (.fill value vk lockHash salt)
      φ st = some (final, out)) :
    final.currentBound = value ∧ final.solverPayout = contract.bounty + contract.griefBond ∧
    final.escrowedBounty = 0 ∧ final.escrowedBond = 0 := by
  unfold dispatchSoonvar at ok
  obtain ⟨callback, _, result⟩ := Option.bind_eq_some_iff.mp ok
  split at result
  case isFalse => contradiction
  rw [escrow] at result
  cases valid : validFillAction H lat clock
      ⟨contract, lat.bot, false, .openPending, 0, contract.bounty, contract.griefBond, 0, 0, 0⟩
      value vk lockHash salt <;>
    simp only [settleOrSlashPendingCut, valid, Bool.false_eq_true, ↓reduceIte] at result
  case false => contradiction
  unfold commitDispatch at result
  split at result <;> first | contradiction | cases result
  all_goals exact ⟨lat.bot_join value, congrArg (· + contract.griefBond) (Nat.zero_add contract.bounty), rfl, rfl⟩

/-- From any paid-up quorum Bob obtains the correct pullback. If the
opening, schedule or authority check fails, there is no intermediate
debit, and the generation is recoverable at expiry without another read. -/
theorem offlineAlice_settle_or_recover
    {c : PendingCut Sig r n Φ pIn pOut S P} {mask : CutMask} {net : HNet Sig}
    {v : RegimeAssign Sig r} {root : ChunkRoot n (Sig.Carrier r)}
    {lat : LVarLattice P.denote} {contract : SoonvarContract P.denote}
    {cb : DelimitedResumption Sig Φ pIn pOut S P}
    (live : c.Live mask net v root lat contract cb)
    (ids : List (Fin n)) (chunks : Fin n → Chunk (Sig.Carrier r))
    (q dx : RegimeAssign Sig r) (payload : List (Sig.Carrier r) → P.denote)
    (vk lockHash salt : Soonvar.Hash256)
    (H : Soonvar.Compress) (clock : ClockWheel (Nat × Nat)) (banks : SpaceBankTable)
    (φ : PhiEnv Φ) (st : MachineState)
    (early : clock.nowTick < contract.expiryEra + 2 * contract.skewDelta)
    (unique : ids.Nodup) (quorum : c.manifest.k_of_n ≤ ids.length)
    (delivered : ∀ i ∈ ids, chunks i = c.outgoing[i.val]) :
    let attempt := settleOptic r net mask c.manifest root ids chunks q payload vk lockHash salt
      H lat clock banks c.entry φ st
    (∃ b final post view response, attempt = some (b, final, .finished post view response) ∧
      dotPorts r net.outputs q (jvpRegime r net v dx) = dotPorts r net.inputs b dx ∧
      final.status = .filled ∧ final.totalValue = c.entry.state.totalValue ∧
      final.currentBound = payload (net.inputs.map b) ∧
      final.solverPayout = contract.bounty + contract.griefBond ∧
      final.escrowedBounty = 0 ∧ final.escrowedBond = 0 ∧ post.pending = none) ∨
    (attempt = none ∧ ∀ (later : ClockWheel (Nat × Nat)) banks' st',
      contract.expiryEra + 2 * contract.skewDelta ≤ later.nowTick →
      ∃ final post, coldExit H lat later banks' c.entry c.manifest φ st' =
        some (final, .finished post cb.pHeld (.ok cb.abortState st', StepObs.empty)) ∧
        final.ownerPayout = contract.bounty ∧ post.pending = none) := by
  intro attempt
  obtain ⟨b, pull, adj⟩ := live.reverse_from_any_quorum clock.nowTick ids chunks q dx
    early unique quorum delivered
  cases result : attempt with
  | none =>
    refine .inr ⟨rfl, ?_⟩
    intro later banks' st' past
    obtain ⟨final, post, refund, _, paid, _, _, closed, _⟩ :=
      offlineAlice_full_principal live H later banks' φ st' past
    exact ⟨final, post, refund, paid, closed⟩
  | some answer =>
    unfold attempt settleOptic at result
    obtain ⟨b', bEq, accepted⟩ := Option.bind_eq_some_iff.mp result
    rw [pull] at bEq
    cases bEq
    obtain ⟨⟨final, action⟩, dispatch, eq⟩ := Option.bind_eq_some_iff.mp accepted
    cases action <;> first | contradiction | skip
    rename_i post view response
    dsimp only at eq
    split at eq
    case isFalse => contradiction
    rename_i filled
    cases eq
    obtain ⟨_, _, conserved, settled⟩ := dispatchSoonvar_sound H lat clock banks c.entry
      c.manifest.exitCapsule _ φ st final _ dispatch
    rcases settled with ⟨_, resumed⟩ | ⟨expired, _⟩
    · obtain ⟨plug, paid, clear, bond⟩ := dispatched_fill_pays c.entry lat contract live.escrow
        _ _ _ _ _ _ _ _ _ _ _ _ dispatch
      exact .inl ⟨b, final, post, view, response, rfl, adj, filled, conserved, plug, paid, clear, bond,
        terminalResume_closed _ _ _ _ _ _ _ _ _ _ resumed.symm⟩
    · change final.status = .filled at filled
      rw [expired] at filled
      contradiction

namespace Regression
open Aurora.OS.Soonvar.Regression

/-- The sole input is published and copied into the tape at a different
address. One provider omits that coordinate, any two of three recover it. -/
@[expose] def pass : HNet stdAlgSig :=
  ⟨[⟨.alg .gf2, .lin, .pub⟩], [], [0], [], [0]⟩

@[expose] def stripe : Striping 3 :=
  ⟨2, by decide, fun _ => [0], fun _ => by decide⟩

@[expose] def testRoot : ChunkRoot 3 Bool :=
  fun i xs => ⟨i.val.toUInt64, xs.length.toUInt64,
    (match xs with | some true :: _ => 2 | some false :: _ => 1 | _ => 0), 0, 0, 0⟩

@[expose] def cb : DelimitedResumption stdAlgSig [] 0 0 .bool .bool :=
  ⟨5, 7, 0, 3, 1, false,
    .capNode 0 0 0 (fun i => if i.val = 0 then .roSensory ⟨#[1]⟩ else .hole),
    .capNode 0 0 0 (fun i => if i.val = 1 then .roSensory ⟨#[1]⟩
      else if i.val = 2 then .exclLeaf (.soonSlot 5 7) else .hole),
    .ret (Nat.le_refl 0) (.phiVar (.here rfl) .nil), false⟩

@[expose] def exampleCut : PendingCut stdAlgSig .gf2 3 [] 0 0 .bool .bool :=
  let messages := Vector.ofFn (stripe.encode [0] (fun _ => true))
  ⟨⟨cb.liveSlot ⟨1, 10, 1, [⟨1, 0⟩], 0⟩ 0,
    ⟨boolContract, false, false, .openPending, 0, 4, 2, 0, 0, 0⟩⟩,
    stripe.seal testRoot (fun i => messages[i.val]) 10 (5, 7), [true], messages⟩

theorem live_witness :
    exampleCut.Live #[true] pass (fun _ => true) testRoot boolLattice boolContract cb :=
  ⟨by rw [wfGraded, ofHg_toHg]; rfl, Nat.le_refl _, rfl, rfl, rfl, rfl, rfl, rfl,
    fun i => Vector.getElem_ofFn (f := stripe.encode [0] (fun _ => true)) i.isLt, rfl⟩


/-- One provider is absent, another omits the only wire. Losing the
remaining copy, or counting one provider twice, prevents a fill. -/
@[expose] def run (ids : List (Fin 3)) (st : MachineState) :
    Option (Bool × Nat × Nat) := do
  let _ : DecidableEq (Ty.bool (Sig := stdAlgSig)).denote := inferInstanceAs (DecidableEq Bool)
  let (_, final, .finished post _ (.ok value _, _)) ← settleOptic (Sig := stdAlgSig) (P := .bool)
    .gf2 pass #[true] exampleCut.manifest testRoot ids
    (fun i => exampleCut.outgoing[i.val]) (fun _ => true) (fun xs => xs.headD false)
    (testWord 0) (testWord 2) (testWord 9) testCompress boolLattice (.empty 1)
    (soonSlotExampleBanks 3) exampleCut.entry .nil st | none
  return (value, final.solverPayout, post.lease.curGen)

theorem two_of_three (st : MachineState) :
    run [0, 2] st = some (true, 6, 8) ∧ run [2] st = none ∧ run [2, 2] st = none :=
  ⟨rfl, rfl, rfl⟩

end Regression

end Aurora.OS.OpenWorld
end
