module

public import Aurora.Protocol.Agency.VeriFssDoram
public import Aurora.Proof.MoeFold.CommonsMind
public import Aurora.OS.Soonvar.LVarAndWheel
public import Aurora.OS.Kernel.CapSpace
public import Aurora.OS.Kernel.Ratchet
public import Aurora.OS.Evolution.ZkAuroraRatchetWeld
public import Aurora.Protocol.DreggFi.CoveredDecision
public import Aurora.Evolution.RatchetGate
public import Aurora.Exec.KeccakDuplexMerkle.Merkle384

set_option autoImplicit false

public section
namespace Aurora.Protocol.Agency

open Aurora.Prelude Aurora.Core Aurora.Core.Syntax Aurora.OS Aurora.OS.Soonvar
open Aurora.Proof.MoeFold Aurora.Exec.KeccakDuplexMerkle

/-! External mail is a funded, single-use slot per sender bank. The bank identifier
comes from the authenticated caller. Moving quota into the mind grows its capacity
by exactly the sender's debit. The floor is never a fallback funding source. -/

structure Mail where
  digest : Hash256
  gas : Nat
  deriving DecidableEq

structure Mailbox where
  mind : CommonsMindState
  senders : SpaceBankTable
  slots : Nat → Option Mail

@[expose] def funded (b : Mailbox) (i : Nat) (m : Mail) : Bool :=
  isBankLive b.senders i && (b.slots i).isNone && decide (0 < m.gas) &&
    (b.senders.entries i).any (fun e => decide (m.gas ≤ e.quotaBytesRem))

@[expose] def deposit (b : Mailbox) (i : Nat) (m : Mail) : Mailbox :=
  let s := b.mind
  { mind := { s with
      sExt := s.sExt + m.gas
      totalBankCap := s.totalBankCap + m.gas
      bankConserved := by have := s.bankConserved; omega }
    senders := { b.senders with
      entries := fun j =>
        if j = i then (b.senders.entries j).map fun e =>
          { e with quotaBytesRem := e.quotaBytesRem - m.gas }
        else b.senders.entries j }
    slots := fun j => if j = i then some m else b.slots j }

@[expose] def postMail (b : Mailbox) (i : Nat) (m : Mail) : Mailbox :=
  if funded b i m then deposit b i m else b

theorem postMail_escrow (b : Mailbox) (i : Nat) (m : Mail) (e : SpaceBankEntry)
    (entry : b.senders.entries i = some e) (ok : funded b i m = true) :
    let b' := postMail b i m
    b'.slots i = some m ∧ b'.mind.sExt = b.mind.sExt + m.gas ∧
      ∃ e', b'.senders.entries i = some e' ∧ e'.quotaBytesRem + m.gas = e.quotaBytesRem := by
  have enough : m.gas ≤ e.quotaBytesRem := by
    have h := (Bool.and_eq_true_iff.mp ok).2
    simpa [entry] using h
  simp [postMail, ok, deposit, entry, Nat.sub_add_cancel enough]

theorem postMail_replay_rejected (b : Mailbox) (i : Nat) (m m' : Mail)
    (ok : funded b i m = true) :
    postMail (postMail b i m) i m' = postMail b i m := by
  have acc : postMail b i m = deposit b i m := ite_eq_left ok
  rw [acc]
  have full : funded (deposit b i m) i m' = false := by simp [funded, deposit]
  rw [postMail, ite_eq_right (by simp [full])]

private theorem live_after_deposit (b : Mailbox) (i : Nat) (m : Mail) (fuel j : Nat) :
    isBankLiveAux (deposit b i m).senders.entries fuel j =
      isBankLiveAux b.senders.entries fuel j := by
  induction fuel generalizing j with
  | zero => rfl
  | succ fuel ih =>
    simp only [isBankLiveAux]
    have gen (k g : Nat) :
        ((deposit b i m).senders.entries k).any (fun p => p.generation == g) =
          (b.senders.entries k).any (fun p => p.generation == g) := by
      by_cases eq : k = i
      · subst k; cases h : b.senders.entries i <;> simp [deposit, h]
      · cases h : b.senders.entries k <;>
        simp only [deposit, eq, h, ↓reduceIte, Option.map, Option.any]
    have entry : (deposit b i m).senders.entries j =
        if j = i then (b.senders.entries j).map fun e =>
          { e with quotaBytesRem := e.quotaBytesRem - m.gas }
        else b.senders.entries j := rfl
    rw [entry]
    cases h : b.senders.entries j with
    | none => simp
    | some e =>
      cases hp : e.parentBank <;> by_cases eq : j = i <;>
        simp only [Option.map, hp, ih, gen, ↓reduceIte, eq]

private theorem funded_other (b : Mailbox) (i j : Nat) (m n : Mail) (ne : j ≠ i) :
    funded (deposit b i m) j n = funded b j n := by
  unfold funded isBankLive
  rw [live_after_deposit]
  simp [deposit, ne]

/-- Independent funded posts commute even if their banks share ancestors. -/
theorem postMail_confluent (b : Mailbox) (i j : Nat) (m n : Mail) (ne : i ≠ j) :
    postMail (postMail b i m) j n = postMail (postMail b j n) i m := by
  unfold postMail
  cases hi : funded b i m <;> cases hj : funded b j n <;>
    simp only [Bool.false_eq_true, ↓reduceIte, funded_other b i j m n (Ne.symm ne),
      funded_other b j i n m ne, hi, hj]
  unfold deposit
  dsimp only
  congr 1
  · congr 1 <;> omega
  · congr 1
    funext k
    split <;> split <;> first | rfl | grind
  · funext k
    split <;> split <;> first | rfl | grind

/-- Reserve a whole job before attempting it. Failure burns only that slot's
escrow. Unused quota returns to inbox storage, never to treasury. -/
@[expose] def runExternal (b : Mailbox) (i : Nat) (turn : InboxTurn) : Mailbox :=
  match b.slots i with
  | none => b
  | some m =>
    if enough : m.gas ≤ b.mind.sExt then
      let s := b.mind
      let charge := match turn with
        | .failedTurn gas => gas
        | .externalMessage bytes fee => bytes + fee
        | .spamBurst count bytes => count * bytes
        | .drainInbox _ => 0
      let burn := min m.gas charge
      { b with
        slots := fun j => if j = i then none else b.slots j
        mind := { s with sExt := s.sExt - m.gas
                         sInbox := s.sInbox + (m.gas - burn)
                         bankConserved := by have : m.gas ≤ s.sExt := enough; have := s.bankConserved; omega } }
    else b

inductive Traffic where
  | post (sender : Nat) (mail : Mail)
  | attempt (sender : Nat) (turn : InboxTurn)

@[expose] def receiveTraffic (b : Mailbox) : Traffic → Mailbox
  | .post i m => postMail b i m
  | .attempt i t => runExternal b i t

theorem commonsMind_spam_never_depletes_S_floor (b : Mailbox) (xs : List Traffic) :
    let after := xs.foldl receiveTraffic b
    after.mind.sFloor = b.mind.sFloor ∧ after.mind.vrfSeed = b.mind.vrfSeed ∧
      after.mind.clockEpoch = b.mind.clockEpoch ∧
      after.mind.cortexStage0Root = b.mind.cortexStage0Root := by
  induction xs generalizing b with
  | nil => exact ⟨rfl,rfl,rfl,rfl⟩
  | cons t ts ih =>
    obtain ⟨a,c,d,e⟩ := ih (receiveTraffic b t)
    refine ⟨a.trans ?_, c.trans ?_, d.trans ?_, e.trans ?_⟩
    all_goals
      cases t with
      | post i m => simp only [receiveTraffic, postMail]; split <;> rfl
      | attempt i turn =>
        simp only [receiveTraffic, runExternal]
        split
        · rfl
        · split <;> rfl

/-! Codeword-is-storage. The verifier gets the observed public rows from DA,
independently of the proposer. Checking a successful decode as well as distance
rules out "unique but unrecoverable" updates. No availability after the public
snapshot disappears is assumed or proved. -/

variable {height : Nat} (code : TensorZodaCode UInt64 (2^height))

@[expose] def stageRoot (x : code.Cortex) : Digest384 :=
  root384 height fun j =>
    if h : j < 2^height then keccakLeafHash384 #[code.encode x ⟨j,h⟩] else default

structure Publication where
  cortex : Digest384
  whir : Digest384
  storage : Digest384

abbrev Rows (h : Nat) := Fin (2^h) → Option UInt64

structure Board where
  read : Digest384 → Rows height
  decode : Rows height → Option code.Cortex
  errors : Nat

@[expose] def rootWords (r : Digest384) := [r.w0,r.w1,r.w2,r.w3,r.w4,r.w5]

@[expose] def resumeCortex (da : Board code) (p : Publication) :=
  da.decode (da.read p.storage)

@[expose] def publish (da : Board code) (s : CommonsMindState)
    (next : code.Cortex) (p : Publication) : Option CommonsMindState :=
  let view := da.read p.storage
  if p.cortex = p.whir ∧ p.whir = p.storage ∧ p.storage = stageRoot code next ∧
      2 * da.errors < code.minDist ∧
      mismatchCount (code.encode next) view ≤ da.errors then
    match da.decode view with
    | none => none
    | some recovered =>
      if mismatchCount (code.encode recovered) view ≤ da.errors then
        some { s with cortexStage0Root := rootWords p.cortex, clockEpoch := s.clockEpoch + 1 }
      else none
  else none

theorem publish_recoverable (da : Board code) (s : CommonsMindState) (next : code.Cortex)
    (radius : 2 * da.errors < code.minDist)
    (enough : mismatchCount (code.encode next) (da.read (stageRoot code next)) ≤ da.errors)
    (decoded : da.decode (da.read (stageRoot code next)) = some next) :
    let r := stageRoot code next
    publish code da s next ⟨r,r,r⟩ =
      some { s with cortexStage0Root := rootWords r, clockEpoch := s.clockEpoch + 1 } := by
  simp [publish, radius, enough, decoded]

theorem stageRoot_single_row (single : TensorZodaCode UInt64 (2^0)) (x : single.Cortex) :
    stageRoot single x = keccakLeafHash384 #[single.encode x ⟨0,by decide⟩] := rfl

theorem antiWithholding_keeper_handoff_live (da : Board code) (s after : CommonsMindState)
    (next : code.Cortex) (p : Publication) (ok : publish code da s next p = some after) :
    after.cortexStage0Root = rootWords (stageRoot code next) ∧
    p.cortex = p.whir ∧ p.whir = p.storage ∧
    after.clockEpoch = s.clockEpoch + 1 ∧ resumeCortex code da p = some next := by
  unfold publish at ok
  dsimp only at ok
  split at ok
  · next h =>
    obtain ⟨a,b,c,d,e⟩ := h
    cases hd : da.decode (da.read p.storage) with
    | none => simp [hd] at ok
    | some y =>
      rw [hd] at ok
      simp only at ok
      split at ok
      · next good =>
        cases ok
        have heq := commonsMind_stage0_da_unique_recovery code _ _ d next y e good
        exact ⟨congrArg rootWords (a.trans (b.trans c)), a,b,rfl,
          hd.trans (congrArg some heq.symm)⟩
      · cases ok
  · cases ok

theorem withheld_cortex_rejected (da : Board code) (s : CommonsMindState)
    (next : code.Cortex) (p : Publication) (missing : resumeCortex code da p = none) :
    publish code da s next p = none := by
  unfold resumeCortex at missing
  simp [publish, missing]

theorem forged_whir_rejected (da : Board code) (s : CommonsMindState)
    (next : code.Cortex) (p : Publication) (bad : p.cortex ≠ p.whir) :
    publish code da s next p = none := by simp [publish, bad]

/-! Seal the prompt before the beacon. Failover walks a cyclic order from
the VRF winner and keeps the same frozen input. Exhaustion hibernates.
The clock and beacon are consensus inputs, never keeper arguments. -/

structure Frontier where
  constitution : Hash256
  cortex : List UInt64
  inbox : Hash256
  epoch : Nat
  deriving DecidableEq

structure Lease (v : ClockWheelVrf) where
  frozen : Frontier
  seed : UInt64
  rank : Nat
  deadline : Nat
  slashed : List (Fin v.numKeepers)

variable (v : ClockWheelVrf)

@[expose] def sealFrontier (s : CommonsMindState) (constitution inbox : Hash256) : Frontier :=
  ⟨constitution,s.cortexStage0Root,inbox,s.clockEpoch⟩

@[expose] def startLease (f : Frontier) (beacon : UInt64) (now span : Nat) : Lease v :=
  ⟨f,beacon,0,now + span + 1,[]⟩

@[expose] def ranked (w : Lease v) : Fin v.numKeepers :=
  ⟨((v.winnerKeeper w.seed w.frozen.epoch).val + w.rank) % v.numKeepers,
    Nat.mod_lt _ v.hPos⟩

@[expose] def active (w : Lease v) (now : Nat) : Option (Fin v.numKeepers) :=
  if w.rank < v.numKeepers ∧ now < w.deadline then some (ranked v w) else none

theorem first_rank_is_vrf_winner (f : Frontier) (beacon : UInt64) (now span : Nat) :
    active v (startLease v f beacon now span) now = some (v.winnerKeeper beacon f.epoch) := by
  simp [active, startLease, ranked, v.hPos, Nat.mod_eq_of_lt (v.winnerKeeper beacon f.epoch).isLt]; omega

theorem lease_single_keeper (w : Lease v) (now : Nat) (a b : Fin v.numKeepers)
    (ha : active v w now = some a) (hb : active v w now = some b) : a = b :=
  Option.some.inj (ha.symm.trans hb)

@[expose] def onTick (w : Lease v) (clock : ClockWheel Nat) (span : Nat) : Lease v :=
  if w.rank < v.numKeepers ∧ clockWheelExpired clock.nowTick w.deadline 0 = true then
    { w with
      rank := w.rank + 1
      deadline := clock.nowTick + span + 1
      slashed := ranked v w :: w.slashed }
  else w

theorem silence_slashes_and_advances (w : Lease v) (clock : ClockWheel Nat) (span : Nat)
    (due : w.deadline ≤ clock.nowTick) (live : w.rank < v.numKeepers) :
    let w' := onTick v w clock span
    w'.slashed = ranked v w :: w.slashed ∧ w'.rank = w.rank + 1 ∧
    w'.frozen = w.frozen ∧ w'.seed = w.seed ∧
    active v w' clock.nowTick =
      if w.rank + 1 < v.numKeepers then some (ranked v w') else none := by
  simp [onTick, clockWheelExpired, live, due, active, show clock.nowTick < clock.nowTick + span + 1 by omega]

theorem rank_no_reroll (w : Lease v) (clock : ClockWheel Nat) (span : Nat)
    (due : w.deadline ≤ clock.nowTick) (live : w.rank < v.numKeepers)
    (many : 1 < v.numKeepers) :
    ranked v (onTick v w clock span) ≠ ranked v w := by
  simp only [onTick, live, clockWheelExpired, Nat.mul_zero, Nat.add_zero,
    decide_eq_true due, and_self, ↓reduceIte, ranked, ne_eq, Fin.mk.injEq]
  rw [← Nat.add_assoc, Nat.add_mod _ 1, Nat.mod_eq_of_lt many]
  have h := Nat.mod_lt ((v.winnerKeeper w.seed w.frozen.epoch).val + w.rank) v.hPos
  rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt h) with lt | eq
  · rw [Nat.mod_eq_of_lt lt]; omega
  · rw [Nat.succ_eq_add_one] at eq; rw [eq, Nat.mod_self]; omega

/-! A ratcheted executable mandate. Installation consumes the registered
governance decision. Reimbursements execute the installed term instead of
requiring a cost-reducing code upgrade on every payment. Register 0 is the
approved debit and registers 1..4 designate its beneficiary. -/

open Aurora.Evolution Aurora.Protocol.DreggFiSpine Aurora.Core.Judge Aurora.Core.Umem

structure Treasury where
  balance : Nat
  reserve : Nat
  limit : Nat
  paid : Hash256 → Nat

@[expose] def PreservesFloorReserve (before after : Treasury) : Prop :=
  after.reserve = before.reserve ∧ before.reserve ≤ after.balance

@[expose] def pay (t : Treasury) (keeper : Hash256) (amount : Nat) : Option Treasury :=
  if amount ≤ t.limit ∧ amount + t.reserve ≤ t.balance then
    some { t with
      balance := t.balance - amount
      paid := fun k => t.paid k + (if k = keeper then amount else 0) }
  else none

theorem pay_conservation (t t' : Treasury) (k : Hash256) (n : Nat) (ok : pay t k n = some t') :
    PreservesFloorReserve t t' ∧ n ≤ t.limit ∧ t'.balance + n = t.balance ∧
    t'.paid k = t.paid k + n ∧ ∀ j, j ≠ k → t'.paid j = t.paid j := by
  unfold pay at ok
  split at ok
  · cases ok
    simp [PreservesFloorReserve]
    grind
  · cases ok

theorem reserve_breach_rejected (t : Treasury) (k : Hash256) (n : Nat)
    (bad : t.balance < n + t.reserve) : pay t k n = none := by
  simp [pay, Nat.not_le_of_lt bad]

open Aurora.Lithium

variable {Φ : List (Ty stdAlgSig × SecrecyLabel)}
  {Δ : List (BindEntry stdAlgSig)} {pIn pOut : Nat} {retTy : Ty stdAlgSig} {sec : SecrecyLabel}
  {FloorInv : retTy.denote → ObsState → Prop} {grid : Nat}
  {old : UpgradeBundle stdAlgSig Φ Δ pIn pOut retTy sec}

structure Mandate (inv : retTy.denote → ObsState → Prop)
    (base : UpgradeBundle stdAlgSig Φ Δ pIn pOut retTy sec) (policy : FutarchyPolicy)
    (generation seats : Nat) where
  live : FloorLiveCert inv base
  claim : UpgradeClaim
  submission : RatchetSubmission inv base
  vote : FutarchyDecisionPermit seats
  install : GovernanceInstall
  accepted : RatchetGate base claim.goal.trust claim.goal.fuel claim.cost submission
    policy policy.close generation install.parameters vote = some install
  packet : RootedZkAuroraBundle
  cap : Nat
  initial : MachineState
  sourcePayload : Ty stdAlgSig
  targetPayload : Ty stdAlgSig
  adapter : SyntacticMigrationAdapter stdAlgSig Φ pIn pOut retTy retTy sourcePayload targetPayload
  parked : DelimitedResumption stdAlgSig Φ pIn pOut retTy sourcePayload
  resumed : DelimitedResumption stdAlgSig Φ pIn pOut retTy targetPayload
  moved : FloorLiveCert inv submission.candidate
  replayed : verifyPermissionlessZkRatchetUpgrade base live submission claim packet cap initial
    adapter parked = some (moved,resumed)

variable {policy : FutarchyPolicy} {generation : Nat}
  (auth : Mandate FloorInv old policy generation grid)

/-- The host supplies its active policy and generation. Neither checker
can issue a mandate on its own, and late submissions cannot backdate a vote. -/
@[expose] def admitMandate {a b : Ty stdAlgSig} (base : UpgradeBundle stdAlgSig Φ Δ pIn pOut retTy sec)
    (live : FloorLiveCert FloorInv base) (registered : FutarchyPolicy)
    (epoch now : Nat) (params : Hash256) (voting : FutarchyDecisionPermit grid)
    (sub : RatchetSubmission FloorInv base) (claim : UpgradeClaim)
    (packet : RootedZkAuroraBundle) (cap : Nat) (initial : MachineState)
    (adapter : SyntacticMigrationAdapter stdAlgSig Φ pIn pOut retTy retTy a b)
    (parked : DelimitedResumption stdAlgSig Φ pIn pOut retTy a) :
    Option (Mandate FloorInv base registered epoch grid) :=
  match voteOk : RatchetGate base claim.goal.trust claim.goal.fuel claim.cost sub
      registered now epoch params voting with
  | none => none
  | some install =>
    match replay : verifyPermissionlessZkRatchetUpgrade base live sub claim packet cap
        initial adapter parked with
    | none => none
    | some (moved,resumed) =>
      some ⟨live,claim,sub,voting,install,by
        obtain ⟨_,time,_,_,_,bound,_⟩ := RatchetGate_sound base voteOk
        have eq : install.parameters = params := congrArg GovernanceInstall.parameters bound
        rw [eq, ← time]
        exact voteOk, packet,cap,initial,a,b,adapter,parked,resumed,moved,replay⟩

/-- Both checkers operate on the same candidate and the same cost claim.
The continuation cannot be silently dropped or replaced on installation. -/
theorem governance_replay (Sem : GroundTerm → Prop)
    (sound : RootedRulesSound auth.claim.goal Sem) :
    Sem (upgradeConclusion auth.claim.cost) ∧
      migrateResumption auth.adapter auth.parked = some auth.resumed ∧
      auth.resumed.pHeld = auth.parked.pHeld ∧
      auth.resumed.pReleased = auth.parked.pReleased := by
  obtain ⟨_,meaning,_,_,_,_,_,_,_,migration,held,released,_⟩ :=
    verifyPermissionlessZkRatchetUpgrade_sound old auth.live auth.submission auth.claim
      auth.packet auth.cap auth.initial auth.adapter auth.parked Sem sound auth.moved
      auth.resumed auth.replayed
  exact ⟨meaning,migration,held,released⟩

include auth in
theorem governance_keeps_genesis_exit :
    ∃ st obs, bundleExec auth.submission.candidate auth.live.exitPhi auth.live.exitDelta
      auth.live.exitState = (.ok auth.live.exitValue st, obs) ∧ obsProj st = auth.live.exitObs :=
  (RatchetGate_exit old auth.live auth.accepted).2

@[expose] def beneficiary (s : MachineState) : Hash256 :=
  ⟨UInt64.ofNat (s.regs 1).toNat,UInt64.ofNat (s.regs 2).toNat,UInt64.ofNat (s.regs 3).toNat,UInt64.ofNat (s.regs 4).toNat⟩

/-- The environment, machine and bank come from the consensus pre-state.
The keeper supplies neither a payment amount nor a recipient address. -/
@[expose] def executeMandate (φ : PhiEnv Φ) (δ : DeltaEnv Δ) (st : MachineState)
    (t : Treasury) : Option (MachineState × Treasury) :=
  match (bundleExec auth.submission.candidate φ δ st).1 with
  | .ok _ out =>
    (pay t (beneficiary out) (out.regs 0).toNat).map fun t' => (out,t')
  | _ => none

theorem every_spend_ratchet_and_floor (φ : PhiEnv Φ) (δ : DeltaEnv Δ) (st out : MachineState)
    (t t' : Treasury) (ok : executeMandate auth φ δ st t = some (out,t')) :
    auth.install.code = termStructuralDigest auth.submission.candidate.term ∧
    (∃ value obs, evalSem φ δ st auth.submission.candidate.term = (.ok value out,obs) ∧
      FloorInv value (obsProj out)) ∧
    PreservesFloorReserve t t' ∧ t'.balance + (out.regs 0).toNat = t.balance ∧
    t'.paid (beneficiary out) = t.paid (beneficiary out) + (out.regs 0).toNat := by
  obtain ⟨_,_,_,_,_,installed,_⟩ := RatchetGate_sound old auth.accepted
  unfold executeMandate at ok
  cases h : bundleExec auth.submission.candidate φ δ st with
  | mk outcome obs =>
    rw [h] at ok
    cases outcome with
    | trapped reason state => cases ok
    | ok result state =>
      simp only [Option.map_eq_some_iff, Prod.mk.injEq] at ok
      obtain ⟨p,paid,rfl,rfl⟩ := ok
      obtain ⟨floor,_,conserve,credit,_⟩ := pay_conservation _ _ _ _ paid
      exact ⟨congrArg GovernanceInstall.code installed, ⟨result,obs,h,
        (RatchetGate_exit old auth.live auth.accepted).1 φ δ st result state obs h⟩,
        floor,conserve,credit⟩

/-- A fixed evaluator consumes the sealed input and beacon. A timeout can
change the executor but cannot select another completion. -/
@[expose] def finishEpisode (w : Lease v) (clock : ClockWheel Nat) (sender : Fin v.numKeepers)
    (s : CommonsMindState) (da : Board code) (p : Publication)
    (evaluate : Frontier → UInt64 → code.Cortex) : Option CommonsMindState :=
  if active v w clock.nowTick = some sender ∧ w.frozen.epoch = s.clockEpoch ∧
      w.frozen.cortex = s.cortexStage0Root ∧ w.frozen.constitution = auth.install.code then
    publish code da { s with vrfSeed := w.seed } (evaluate w.frozen w.seed) p
  else none

theorem finished_episode_exact (w : Lease v) (clock : ClockWheel Nat) (sender : Fin v.numKeepers)
    (s s' : CommonsMindState) (da : Board code) (p : Publication)
    (evaluate : Frontier → UInt64 → code.Cortex)
    (ok : finishEpisode code v auth w clock sender s da p evaluate = some s') :
    active v w clock.nowTick = some sender ∧ s'.clockEpoch = w.frozen.epoch + 1 ∧
    resumeCortex code da p = some (evaluate w.frozen w.seed) ∧
    finishEpisode code v auth w clock sender s' da p evaluate = none := by
  unfold finishEpisode at ok
  split at ok
  · next valid =>
    obtain ⟨a,b,_,_⟩ := valid
    obtain ⟨_,_,_,epoch,resume⟩ := antiWithholding_keeper_handoff_live code da _ _ _ _ ok
    change s'.clockEpoch = s.clockEpoch + 1 at epoch
    refine ⟨a, by omega, resume, ?_⟩
    simp [finishEpisode, show w.frozen.epoch ≠ s'.clockEpoch by omega]
  · cases ok

inductive Phase (wheel : ClockWheelVrf) where
  | idle
  | sealed (input : Frontier)
  | running (lease : Lease wheel)

/-- Consensus state. While a turn is in progress new mail can queue, but
the sealed input, evaluator and public randomness cannot be resubmitted. -/
structure CommonsMind (depth : Nat) where
  box : Mailbox
  treasury : Treasury
  bonds : Fin v.numKeepers → Nat
  forfeited : Nat
  machine : MachineState
  rag : MaliciousTreeRam depth
  phase : Phase v
  evaluate : Frontier → UInt64 → code.Cortex
  inboxRoot : (Nat → Option Mail) → Hash256

variable {depth : Nat}

@[expose] def freezeInbox (c : CommonsMind code v depth) : Option (CommonsMind code v depth) :=
  match c.phase with
  | .idle =>
    let f := sealFrontier c.box.mind auth.install.code (c.inboxRoot c.box.slots)
    some { c with phase := .sealed f }
  | _ => none

@[expose] def drawBeacon (c : CommonsMind code v depth) (seed : UInt64)
    (clock : ClockWheel Nat) (span : Nat) : Option (CommonsMind code v depth) :=
  match c.phase with
  | .sealed f => some { c with phase := .running (startLease v f seed clock.nowTick span) }
  | _ => none

@[expose] def tickMind (c : CommonsMind code v depth) (clock : ClockWheel Nat)
    (span : Nat) : CommonsMind code v depth :=
  match c.phase with
  | .running w =>
    let next := onTick v w clock span
    if next.rank = w.rank then c else
      let loser := ranked v w
      { c with
        phase := .running next
        bonds := fun k => if k = loser then 0 else c.bonds k
        forfeited := c.forfeited + c.bonds loser }
  | _ => c

theorem silent_keeper_forfeits_bond (c : CommonsMind code v depth) (clock : ClockWheel Nat)
    (span : Nat) (w : Lease v) (running : c.phase = .running w)
    (due : w.deadline ≤ clock.nowTick) (live : w.rank < v.numKeepers) :
    let next := tickMind code v c clock span
    next.phase = .running (onTick v w clock span) ∧
    next.bonds (ranked v w) = 0 ∧
    next.forfeited = c.forfeited + c.bonds (ranked v w) ∧
    next.treasury = c.treasury ∧
    ∀ k, k ≠ ranked v w → next.bonds k = c.bonds k := by
  have advanced := (silence_slashes_and_advances v w clock span due live).2.1
  simp [tickMind, running, advanced]
  grind

theorem idle_can_start (c : CommonsMind code v depth) (seed : UInt64)
    (clock : ClockWheel Nat) (span : Nat) (idle : c.phase = .idle) :
    let f := sealFrontier c.box.mind auth.install.code (c.inboxRoot c.box.slots)
    (freezeInbox code v auth c).bind (fun sealedMind =>
      drawBeacon code v sealedMind seed clock span) =
      some { c with phase := .running (startLease v f seed clock.nowTick span) } := by
  simp [freezeInbox, idle, drawBeacon]

theorem beacon_cannot_be_redrawn (c c' : CommonsMind code v depth) (x y : UInt64)
    (clock clock' : ClockWheel Nat) (a b : Nat) (ok : drawBeacon code v c x clock a = some c') :
    drawBeacon code v (tickMind code v c' clock' b) y clock' b = none ∧
    freezeInbox code v auth (tickMind code v c' clock' b) = none := by
  unfold drawBeacon at ok
  split at ok <;> cases ok
  simp only [tickMind]
  split <;> exact ⟨rfl,rfl⟩

/-- Execute, publish, pay and apply an optional key erasure in a single
transition. Environments and revocation policy belong to the installed
program. No partial payment is returned if any check fails. -/
@[expose] def commitTurn (c : CommonsMind code v depth) (clock : ClockWheel Nat)
    (sender : Fin v.numKeepers) (da : Board code) (p : Publication)
    (φ : PhiEnv Φ) (δ : DeltaEnv Δ)
    (revoke : MachineState → Option (Node depth)) : Option (CommonsMind code v depth) :=
  match c.phase with
  | .running w => do
    let s ← finishEpisode code v auth w clock sender c.box.mind da p c.evaluate
    let (machine,treasury) ← executeMandate auth φ δ c.machine c.treasury
    let ram := match revoke machine with
      | some id => shredRagLeafKey c.rag id
      | none => c.rag
    return { c with
      box := { c.box with mind := s }
      phase := .idle
      machine, treasury, rag := ram }
  | _ => none

theorem commitTurn_atomic (c next : CommonsMind code v depth) (clock : ClockWheel Nat)
    (sender : Fin v.numKeepers) (da : Board code) (p : Publication)
    (φ : PhiEnv Φ) (δ : DeltaEnv Δ) (revoke : MachineState → Option (Node depth))
    (ok : commitTurn code v auth c clock sender da p φ δ revoke = some next) :
    (∃ w, c.phase = .running w ∧ active v w clock.nowTick = some sender ∧
      resumeCortex code da p = some (c.evaluate w.frozen w.seed)) ∧
    PreservesFloorReserve c.treasury next.treasury ∧ next.phase = .idle ∧
    ∀ id, revoke next.machine = some id → readRag next.rag id = none := by
  unfold commitTurn at ok
  cases h : c.phase with
  | idle => simp [h] at ok
  | sealed f => simp [h] at ok
  | running w =>
    simp only [h, Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at ok
    obtain ⟨s,step,⟨out,t⟩,paid,rfl⟩ := ok
    obtain ⟨winner,_,recovered,_⟩ := finished_episode_exact code v auth w clock sender _ _ da p _ step
    have reserve := (every_spend_ratchet_and_floor auth φ δ _ _ _ _ paid).2.2.1
    refine ⟨⟨w,rfl,winner,recovered⟩,reserve,rfl,?_⟩
    intro id erasure
    change revoke out = some id at erasure
    simp [erasure, shredRagLeafKey_revoked]

end Aurora.Protocol.Agency
end
