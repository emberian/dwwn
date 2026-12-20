module

public import Aurora.Prelude.Basic
public import Aul4.Translation.RadixWalk

/-!
# Confidential attach, descriptor ownership and receiver reservations

This profile consumes the *results* of SPDM 1.3 mutual authentication,
PCIe 6.0 IDE stream provisioning and CXL 3.1 TSP target configuration.
The control channel carries verified receipts. Packet verification is
parameterized by the installed key service. No cryptographic or wire-format
correctness is assumed of untrusted packet fields. One Link is one fresh
key lifetime. ERROR is absorbing, reattachment requires a new lifetime.

The 64-position replay policy and the fail-closed policy for all host
configuration writes are local choices. The TSP primary session owns the
pool binding, while integrity is checked on every transfer including the
target address, sequence, credit and payload digest.
-/

set_option autoImplicit false

@[expose] public section
namespace Aurora.Hardware.Fabric
open Aurora.Prelude

/-- Age zero is the highest accepted counter. Initially no positions are set.
Compute ages in Nat so a UInt64 wrap cannot move the window backwards. -/
structure Window where
  high : UInt64
  bits : Vector Bool 64

def Window.empty : Window := ⟨0, Vector.replicate 64 false⟩

def Window.blocked (w : Window) (n : Nat) : Bool :=
  if n > w.high.toNat then false
  else if h : w.high.toNat - n < 64 then w.bits[w.high.toNat - n] else true

def Window.record (w : Window) (x : UInt64) : Window :=
  let hi := if w.high.toNat ≤ x.toNat then x else w.high
  ⟨hi, Vector.ofFn fun i =>
    let n := hi.toNat - i.val
    decide (i.val ≤ hi.toNat) && (decide (n = x.toNat) || w.blocked n)⟩

/-- The first packet may use any counter, including zero. -/
theorem window_boot (x : UInt64) :
    Window.empty.high = 0 ∧ Window.empty.blocked x.toNat = false := by
  have hi : Window.empty.high.toNat = 0 := rfl
  refine ⟨rfl, ?_⟩
  rw [Window.blocked]
  split
  · rfl
  · have zero : x.toNat = 0 := by omega
    rw [zero]
    rfl

/-- Exact sliding semantics including out-of-order admission, gaps and eviction. -/
theorem record_spec (w : Window) (x n : UInt64) :
    (w.record x).blocked n.toNat = true ↔
      n.toNat + 64 ≤ (w.record x).high.toNat ∨ n.toNat = x.toNat ∨
      w.blocked n.toNat = true := by
  let hi := (w.record x).high.toNat
  have old : w.high.toNat ≤ hi := by
    unfold hi Window.record
    dsimp only
    split <;> omega
  have cur : x.toNat ≤ hi := by
    unfold hi Window.record
    dsimp only
    split <;> omega
  by_cases ahead : n.toNat > hi
  · have future : n.toNat > w.high.toNat := by omega
    rw [Window.blocked, ite_eq_left ahead, Window.blocked, ite_eq_left future]
    simp only [Bool.false_eq_true, or_false]
    exact iff_of_false id (by omega)
  rw [Window.blocked, ite_eq_right ahead]
  by_cases live : hi - n.toNat < 64
  · rw [dite_eq_left live]
    simp only [Window.record, Vector.getElem_ofFn]
    change (decide (hi - n.toNat ≤ hi) &&
      (decide (hi - (hi - n.toNat) = x.toNat) || w.blocked (hi - (hi - n.toNat)))) = true ↔
      n.toNat + 64 ≤ hi ∨ n.toNat = x.toNat ∨ w.blocked n.toNat = true
    rw [show hi - (hi - n.toNat) = n.toNat by omega]
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Nat.sub_le,
      true_and, show ¬ n.toNat + 64 ≤ hi by omega, false_or]
  · rw [dite_eq_right live]
    exact iff_of_true rfl (.inl (by change n.toNat + 64 ≤ hi; omega))

structure Credit where
  trafficClass : Fin 8
  creditNonce : Nat
  deriving DecidableEq, Repr

inductive Kind | mmio | dma | pool
  deriving DecidableEq, Repr

/-- Expected IDE key slot, interface and fresh SPDM session binding. -/
structure Binding where
  transcript : Digest384
  tdi : UInt32
  stream : UInt32
  keyEpoch : UInt64
  deriving DecidableEq

def Binding.matches (a b : Binding) : Bool :=
  digest384Eq a.transcript b.transcript &&
    decide (a.tdi = b.tdi ∧ a.stream = b.stream ∧ a.keyEpoch = b.keyEpoch)

theorem Binding.matches_spec (a b : Binding) : a.matches b = true ↔ a = b := by
  cases a
  cases b
  simp only [Binding.matches, Bool.and_eq_true, digest384Eq_eq_true_iff, decide_eq_true_eq,
    Binding.mk.injEq]

def quoteMatches (a : Option Digest384) (d : Digest384) : Bool :=
  match a with
  | some x => digest384Eq x d
  | none => false

theorem quoteMatches_spec (a : Option Digest384) (d : Digest384) :
    quoteMatches a d = true ↔ a = some d := by
  cases a <;> simp [quoteMatches, digest384Eq_eq_true_iff]

structure Packet where
  kind : Kind
  stream : UInt32
  address : UInt64
  bytes : UInt64
  encrypted : Bool
  tdi : UInt32
  keyEpoch : UInt64
  counter : UInt64
  poolId : Option UInt32
  credit : Option Credit
  payload : Digest384
  tag : BitVec 128

structure Policy where
  binding : Binding
  config : Digest384
  poolId : UInt32
  /-- Trusted IDE receiver result for this exact transfer and key binding. -/
  verify : Binding → Packet → Bool

inductive Phase | configUnlocked | configLocked | run | error
  deriving DecidableEq

inductive Stage
  | detached
  | authenticated
  | secured
  | locked (startNonce : Digest384)
  | active (tsp : Bool)
  | failed

structure Link where
  policy : Policy
  stage : Stage
  window : Window

def boot (p : Policy) : Link := ⟨p, .detached, .empty⟩

def Link.phase (l : Link) : Phase :=
  match l.stage with
  | .locked _ => .configLocked
  | .active _ => .run
  | .failed => .error
  | _ => .configUnlocked

/-- Each SPDM result is absent on failed verification and otherwise names
the same negotiated session transcript, as checked independently at each end.
Arm, lock, start and bind are secure-channel receipts, not host writes. -/
inductive Control
  | attest (requester responder : Option Digest384)
  | armIde (key : Binding)
  | lock (tdi : UInt32) (report nonce : Digest384)
  | start (nonce : Digest384)
  | bindTsp (primary : Digest384) (stream poolId : UInt32)
  | hostWrite (offset value : UInt32)

def advance (p : Policy) : Stage → Control → Stage
  | .detached, .attest a b =>
    if quoteMatches a p.binding.transcript ∧ quoteMatches b p.binding.transcript then .authenticated else .failed
  | .authenticated, .armIde key => if key.matches p.binding then .secured else .failed
  | .secured, .lock tdi report nonce =>
    if tdi = p.binding.tdi ∧ digest384Eq report p.config then .locked nonce else .failed
  | .locked expected, .start nonce => if digest384Eq nonce expected then .active false else .failed
  | .active b, .bindTsp primary stream pool =>
    if b = false ∧ digest384Eq primary p.binding.transcript ∧ stream = p.binding.stream ∧ pool = p.poolId then
      .active true else .failed
  | _, _ => .failed

def control (l : Link) (event : Control) : Link :=
  { l with stage := advance l.policy l.stage event }

def attach (p : Policy) (events : List Control) : Link :=
  events.foldl control (boot p)

/-- Reachable stages imply successful mutual authentication, the correct
IDE binding and an interface report paired with its own START nonce. -/
def Evidence (p : Policy) (es : List Control) (s : Stage) : Prop :=
  let auth := Control.attest (some p.binding.transcript) (some p.binding.transcript) ∈ es
  let secure := auth ∧ Control.armIde p.binding ∈ es
  let locked := fun n => secure ∧ Control.lock p.binding.tdi p.config n ∈ es
  match s with
  | .detached | .failed => True
  | .authenticated => auth
  | .secured => secure
  | .locked n => locked n
  | .active tsp => (∃ n, locked n ∧ Control.start n ∈ es) ∧ (tsp = true →
      Control.bindTsp p.binding.transcript p.binding.stream p.poolId ∈ es)

private theorem advance_evidence (p : Policy) (es : List Control) (s : Stage) (e : Control)
    (h : Evidence p es s) : Evidence p (es ++ [e]) (advance p s e) := by
  cases s <;> cases e <;> simp only [advance, Evidence, quoteMatches_spec, Binding.matches_spec, digest384Eq_eq_true_iff] at h ⊢
  all_goals first | trivial | (split <;> simp [List.mem_append] <;> grind)

theorem attach_evidence (p : Policy) (es : List Control) :
    (attach p es).policy = p ∧ Evidence p es (attach p es).stage := by
  suffices aux : ∀ (l : Link) (xs : List Control), l.policy = p → Evidence p xs l.stage →
      (es.foldl control l).policy = p ∧ Evidence p (xs ++ es) (es.foldl control l).stage by
    simpa only [List.nil_append, attach] using aux (boot p) [] rfl trivial
  induction es with
  | nil => simp; exact fun _ _ hp he => ⟨hp, he⟩
  | cons e es ih =>
    intro l xs policy valid
    have h : Evidence p (xs ++ [e]) (control l e).stage := by
      simp only [control, policy]
      exact advance_evidence p xs l.stage e valid
    simpa only [List.append_assoc, List.singleton_append, List.foldl_cons] using
      ih (control l e) (xs ++ [e]) policy h

def targetOk (l : Link) (p : Packet) : Bool :=
  match p.kind with
  | .pool =>
    match l.stage with
    | .active true => decide (p.poolId = some l.policy.poolId)
    | _ => false
  | .mmio | .dma => p.poolId.isNone

/-- Only the accepted branch updates replay state or grants exposure.
Length and address use a half-open range with no machine-word wrap. -/
def receive (l : Link) (p : Packet) : Option Link :=
  let k := l.policy.binding
  if p.encrypted = true ∧ l.phase = .run ∧ p.stream = k.stream ∧ p.tdi = k.tdi ∧
      p.keyEpoch = k.keyEpoch ∧ 0 < p.bytes.toNat ∧ p.address.toNat + p.bytes.toNat ≤ 2^64 ∧
      targetOk l p = true ∧ l.policy.verify k p = true ∧ l.window.blocked p.counter.toNat = false
  then some { l with window := l.window.record p.counter }
  else none

theorem tdisp_unencrypted_or_unlocked_mmio_dma_rejected (link : Link) (p : Packet)
    (bad : p.encrypted = false ∨ link.phase ≠ .run) : receive link p = none := by
  rcases bad with h | h <;> simp [receive, h]

theorem tdisp_host_config_write_forces_error_and_locks_dma
    (link : Link) (offset value : UInt32) (p : Packet) (h : link.phase = .run) :
    (control link (.hostWrite offset value)).phase = .error ∧
    receive (control link (.hostWrite offset value)) p = none := by
  have err : (control link (.hostWrite offset value)).phase = .error := by
    unfold Link.phase at h
    cases hs : link.stage <;> simp [hs, Link.phase, control, advance] at h ⊢
  exact ⟨err, tdisp_unencrypted_or_unlocked_mmio_dma_rejected _ _ (.inr (by rw [err]; decide))⟩

theorem error_sticky (l : Link) (es : List Control) (bad : l.phase = .error) :
    (es.foldl control l).phase = .error := by
  induction es generalizing l with
  | nil => exact bad
  | cons e es ih =>
    apply ih
    unfold Link.phase at bad
    cases h : l.stage <;> simp [h, Link.phase, control, advance] at bad ⊢

/-- Successful exposure from boot requires both SPDM receipts, the
correct key installation and a nonce-matched LOCK/START pair. -/
theorem receive_from_attach {policy : Policy} {es : List Control} {p : Packet} {next : Link}
    (ok : receive (attach policy es) p = some next) :
    Control.attest (some policy.binding.transcript) (some policy.binding.transcript) ∈ es ∧
    Control.armIde policy.binding ∈ es ∧
    (∃ n, Control.lock policy.binding.tdi policy.config n ∈ es ∧ Control.start n ∈ es) ∧
    p.stream = policy.binding.stream ∧ p.tdi = policy.binding.tdi ∧
    p.keyEpoch = policy.binding.keyEpoch ∧ policy.verify policy.binding p = true := by
  obtain ⟨installed, receipts⟩ := attach_evidence policy es
  simp only [receive, installed] at ok
  split at ok
  · rename_i checks
    obtain ⟨_, phase, stream, tdi, epoch, _, _, _, verified, _⟩ := checks
    cases h : (attach policy es).stage <;> simp [Link.phase, h] at phase
    rw [h] at receipts
    obtain ⟨⟨n, ⟨⟨auth, key⟩, lock⟩, start⟩, _⟩ := receipts
    exact ⟨auth, key, ⟨n, lock, start⟩, stream, tdi, epoch, verified⟩
  · cases ok

theorem pool_requires_tsp {l next : Link} {p : Packet}
    (pool : p.kind = .pool) (ok : receive l p = some next) :
    l.stage = .active true ∧ p.poolId = some l.policy.poolId ∧
      p.stream = l.policy.binding.stream ∧ l.policy.verify l.policy.binding p = true := by
  simp only [receive] at ok
  split at ok
  · rename_i good
    obtain ⟨_, _, stream, _, _, _, _, target, verified, _⟩ := good
    refine ⟨?_, ?_, stream, verified⟩ <;>
      simp only [targetOk, pool] at target <;> split at target <;> simp_all
  · cases ok

inductive Traffic : Link → Link → Prop
  | refl (l : Link) : Traffic l l
  | packet {a b c : Link} {p : Packet} : Traffic a b → receive b p = some c → Traffic a c
  | configure {a b : Link} (e : Control) : Traffic a b → Traffic a (control b e)

private theorem replay_monotone {a b : Link} (run : Traffic a b) (x : UInt64)
    (h : a.window.blocked x.toNat = true) : b.window.blocked x.toNat = true := by
  induction run with
  | refl => exact h
  | configure _ _ ih => exact ih
  | packet _ ok ih =>
    simp only [receive] at ok
    split at ok
    · cases ok
      exact (record_spec ..).mpr (.inr (.inr ih))
    · cases ok

/-- No amount of other traffic or configuration can re-admit a counter,
even when its bit has aged out of the window. -/
theorem ide_no_replay {a b c : Link} {p : Packet}
    (ok : receive a p = some b) (run : Traffic b c) (q : Packet)
    (same : q.counter = p.counter) : receive c q = none := by
  have blocked : b.window.blocked p.counter.toNat = true := by
    simp only [receive] at ok
    split at ok
    · cases ok
      exact (record_spec ..).mpr (.inr (.inl rfl))
    · cases ok
  simp [receive, same, replay_monotone run _ blocked]

/-! ## Receiver-owned credits

Each reservation escrows one fixed-size buffer. The class is part of the
token, while the nonce is unique across classes within a given binding.
Only the issuer waits for space. A receiver can always consume a pending
reservation or drain a resident packet without another port's credit.
-/

structure Pool where
  owner : Binding
  capacity : Nat
  slotBytes : UInt64
  nextNonce : Nat
  pending : List Credit
  resident : List Credit

def Pool.empty (k : Binding) (n : Nat) (size : UInt64) : Pool :=
  ⟨k, n, size, 0, [], []⟩

def Pool.load (q : Pool) := q.pending.length + q.resident.length
def Pool.rank (q : Pool) := 2 * q.pending.length + q.resident.length

def reserve (q : Pool) (tc : Fin 8) : Option (Credit × Pool) :=
  let t := Credit.mk tc q.nextNonce
  if q.load < q.capacity then
    some (t, { q with pending := t :: q.pending, nextNonce := q.nextNonce + 1 })
  else none

def arrive (q : Pool) (t : Credit) : Option Pool :=
  if t ∈ q.pending then
    some { q with pending := q.pending.erase t, resident := q.resident ++ [t] }
  else none

def drain (q : Pool) : Option Pool :=
  match q.resident with
  | [] => none
  | _ :: rest => some { q with resident := rest }

inductive PoolRun : Pool → Prop
  | boot (k : Binding) (cap : Nat) (size : UInt64) : PoolRun (.empty k cap size)
  | issued {q q' : Pool} {tc : Fin 8} {t : Credit} :
      PoolRun q → reserve q tc = some (t,q') → PoolRun q'
  | received {q q' : Pool} {t : Credit} :
      PoolRun q → arrive q t = some q' → PoolRun q'
  | drained {q q' : Pool} : PoolRun q → drain q = some q' → PoolRun q'

/-- A grant carries the requested class and the issuer's exact next nonce.
It consumes one buffer immediately, before any data has crossed the link. -/
theorem reserve_issued {q q' : Pool} {tc : Fin 8} {t : Credit}
    (ok : reserve q tc = some (t, q')) :
    t.trafficClass = tc ∧ t.creditNonce = q.nextNonce ∧ q'.nextNonce = t.creditNonce + 1 ∧
    q'.pending = t :: q.pending ∧ q'.load = q.load + 1 ∧ q'.load ≤ q.capacity := by
  simp only [reserve] at ok
  split at ok
  · rename_i room
    cases ok
    refine ⟨rfl, rfl, rfl, rfl, ?_⟩
    simp only [Pool.load, List.length_cons] at room ⊢
    omega
  · cases ok

theorem pool_invariant {q : Pool} (run : PoolRun q) :
    q.load ≤ q.capacity ∧ q.pending.Nodup ∧ ∀ t ∈ q.pending, t.creditNonce < q.nextNonce := by
  induction run with
  | boot => exact ⟨Nat.zero_le _, .nil, by simp [Pool.empty]⟩
  | @issued prior _ tc _ _ ok ih =>
    simp only [reserve] at ok
    split at ok
    · rename_i room
      cases ok
      have fresh : Credit.mk tc prior.nextNonce ∉ prior.pending :=
        fun mem => Nat.lt_irrefl _ (ih.2.2 _ mem)
      refine ⟨?_, List.nodup_cons.mpr ⟨fresh, ih.2.1⟩, ?_⟩
      · simp only [Pool.load, List.length_cons] at room ⊢
        omega
      · exact List.forall_mem_cons.mpr ⟨Nat.lt_succ_self _, fun u m => Nat.lt_succ_of_lt (ih.2.2 u m)⟩
    · cases ok
  | received _ ok ih =>
    unfold arrive at ok
    split at ok
    · rename_i mem
      cases ok
      refine ⟨?_, ih.2.1.erase _, fun u m => ih.2.2 u (List.mem_of_mem_erase m)⟩
      have pos := List.length_pos_of_mem mem
      have cap := ih.1
      simp only [Pool.load, List.length_erase_of_mem mem, List.length_append,
        List.length_cons, List.length_nil] at cap ⊢
      omega
    · cases ok
  | drained _ ok ih =>
    unfold drain at ok
    split at ok
    · cases ok
    · rename_i _ _ eq
      cases ok
      refine ⟨?_, ih.2⟩
      have cap := ih.1
      simp only [Pool.load, eq, List.length_cons] at cap ⊢
      omega

theorem credit_spent_once {q q' : Pool} {t : Credit} (run : PoolRun q)
    (ok : arrive q t = some q') : arrive q' t = none := by
  unfold arrive at ok
  split at ok
  · cases ok
    simp [arrive, (pool_invariant run).2.1.not_mem_erase]
  · cases ok

/-- Progress excludes cycles in the receiver drain path. New reservations
may add work. Network delivery and fair scheduling are external obligations. -/
theorem credit_roce_zero_buffer_overflow_and_acyclic_progress {q : Pool} (run : PoolRun q) :
    q.load ≤ q.capacity ∧
    (∀ t ∈ q.pending, ∃ next, arrive q t = some next ∧ next.rank < q.rank ∧
      next.resident.length ≤ q.capacity) ∧
    (q.resident ≠ [] → ∃ next, drain q = some next ∧ next.rank < q.rank) := by
  have cap := (pool_invariant run).1
  refine ⟨cap, ?_, ?_⟩
  · intro t hit
    unfold arrive
    rw [ite_eq_left hit]
    refine ⟨_, rfl, ?_⟩
    have pos := List.length_pos_of_mem hit
    simp only [Pool.rank, Pool.load, List.length_append, List.length_erase_of_mem hit,
      List.length_cons, List.length_nil] at cap ⊢
    omega
  · intro nonempty
    unfold drain
    cases eq : q.resident with
    | nil => exact False.elim (nonempty eq)
    | cons t ts =>
      refine ⟨_, rfl, ?_⟩
      simp only [Pool.rank, eq, List.length_cons]
      omega

/-- Packet acceptance, credit redemption and replay update commit together. -/
def deliver (l : Link) (p : Packet) (q : Pool) (token : Credit) : Option (Link × Pool) :=
  if q.owner.matches l.policy.binding ∧ p.credit = some token ∧ p.bytes ≤ q.slotBytes then
    (receive l p).bind fun next => (arrive q token).map fun q' => (next,q')
  else none

theorem deliver_receive {l : Link} {p : Packet} {q : Pool} {token : Credit} {l' : Link} {q' : Pool}
    (ok : deliver l p q token = some (l', q')) : receive l p = some l' := by
  unfold deliver at ok
  split at ok
  · obtain ⟨_, got, rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_, _, eq⟩ := Option.map_eq_some_iff.mp rest
    cases eq
    exact got
  · cases ok

theorem deliver_admitted {l : Link} {p : Packet} {q : Pool} {token : Credit} {l' : Link} {q' : Pool}
    (run : PoolRun q) (ok : deliver l p q token = some (l', q')) :
    p.credit = some token ∧ p.bytes ≤ q.slotBytes ∧ PoolRun q' ∧ q'.load ≤ q'.capacity ∧
    arrive q' token = none := by
  unfold deliver at ok
  split at ok
  · rename_i checks
    obtain ⟨_, _, rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_, transfer, eq⟩ := Option.map_eq_some_iff.mp rest
    cases eq
    have post := PoolRun.received run transfer
    exact ⟨checks.2.1, checks.2.2, post, (pool_invariant post).1, credit_spent_once run transfer⟩
  · cases ok

/-! ## Executable boundary controls -/

def sampleBinding : Binding := ⟨⟨1,2,3,4,5,6⟩, 1, 7, 2⟩
def sampleCredit : Credit := ⟨2, 0⟩
def samplePolicy : Policy :=
  ⟨sampleBinding, ⟨7,8,9,10,11,12⟩, 42, fun _ p => decide (p.tag = 99)⟩

def sampleEvents : List Control :=
  let k := sampleBinding
  let n : Digest384 := ⟨1,3,5,7,9,11⟩
  [.attest (some k.transcript) (some k.transcript),
    .armIde k, .lock k.tdi samplePolicy.config n, .start n, .bindTsp k.transcript 7 42]

def sampleLink : Link := attach samplePolicy sampleEvents

def samplePool : Pool := ⟨sampleBinding, 1, 4096, 1, [sampleCredit], []⟩
def samplePacket : Packet :=
  ⟨.dma, 7, 0x40000, 4096, true, 1, 2, 100, none, some sampleCredit, ⟨3,1,4,1,5,9⟩, 99⟩

theorem sample_deliver : (deliver sampleLink samplePacket samplePool sampleCredit).isSome = true := by decide

theorem credit_controls :
    PoolRun samplePool ∧ (reserve samplePool 1).isNone = true ∧
    (arrive samplePool ⟨1,0⟩).isNone = true ∧
    (deliver sampleLink { samplePacket with bytes := 4097 } samplePool sampleCredit).isNone = true :=
  ⟨.issued (tc := 2) (t := sampleCredit) (.boot sampleBinding 1 4096) rfl, by decide, by decide, by decide⟩

theorem attach_controls :
    (attach samplePolicy [.attest (some sampleBinding.transcript) none]).phase = .error ∧
    (receive sampleLink { samplePacket with tag := 0 }).isNone = true ∧
    (receive sampleLink { samplePacket with kind := .pool, poolId := some 42 }).isSome = true ∧
    (receive sampleLink { samplePacket with kind := .pool, poolId := some 43 }).isNone = true ∧
    (receive (control sampleLink (.hostWrite 8 0)) samplePacket).isNone = true :=
  by decide

theorem replay_controls :
    let w := Window.empty.record 100
    w.blocked 37 = false ∧ w.blocked 36 = true ∧ w.blocked 100 = true ∧
      (w.record 37).blocked 100 = true ∧ (w.record 37).blocked 37 = true ∧
      (w.record 0xffffffffffffffff).blocked 0 = true := by decide

/-! ## sDDF driver authority and queue conservation

The CPU path walks the canonical user page tables, including the access
mode requested by the driver. The final frame check is mandatory even for
a superpage hit and even if the manifest lists a payload as a descriptor.
This is driver authority, separate from the device's DMA lease.
-/

inductive Driver | nicSddfDriverPD | nvmeZnsSddfDriverPD
  deriving DecidableEq

structure Layout where
  root : Driver → Nat
  descriptorFrames : Driver → List Nat
  payloadFrames : List Nat

def driverAccess (layout : Layout) (pd : Driver) (mem : Aul4.PhysMem)
    (va : UInt64) (write : Bool) : Option Nat :=
  let spec := { Aul4.sv39Spec with access := if write then .store else .load }
  let walk := Aul4.walkOneStagePageTrace spec (layout.root pd) mem (va.toNat / 4096)
  walk.1.bind fun pt =>
    let pa := pt.physPageBase + va.toNat % 4096
    if pa / 4096 ∈ layout.descriptorFrames pd ∧ pa / 4096 ∉ layout.payloadFrames
    then some pa else none

theorem driver_descriptor_only {layout : Layout} {pd : Driver} {mem : Aul4.PhysMem}
    {va : UInt64} {write : Bool} {pa : Nat}
    (ok : driverAccess layout pd mem va write = some pa) :
    pa / 4096 ∈ layout.descriptorFrames pd ∧ pa / 4096 ∉ layout.payloadFrames := by
  simp only [driverAccess] at ok
  obtain ⟨_, _, hit⟩ := Option.bind_eq_some_iff.mp ok
  split at hit
  · cases hit
    assumption
  · cases hit

theorem payload_unreachable (l : Layout) (pd : Driver) (mem : Aul4.PhysMem)
    (va : UInt64) (pa : Nat) (payload : pa / 4096 ∈ l.payloadFrames) :
    driverAccess l pd mem va false ≠ some pa ∧ driverAccess l pd mem va true ≠ some pa :=
  ⟨fun ok => (driver_descriptor_only ok).2 payload, fun ok => (driver_descriptor_only ok).2 payload⟩

inductive Port | rx | tx | storage
  deriving DecidableEq

def Port.driver : Port → Driver
  | .rx | .tx => .nicSddfDriverPD
  | .storage => .nvmeZnsSddfDriverPD

/-- FIFO views of the two bounded rings. Repeated slot IDs are counted,
never silently identified. The doorbell address is fixed by the layout. -/
structure Rings where
  doorbell : UInt64
  capacity : Nat
  available : List UInt16
  used : List UInt16

def Rings.copies (r : Rings) (id : UInt16) :=
  r.available.count id + r.used.count id

inductive Move | submit | complete
  deriving DecidableEq

abbrev Queues := Port → Rings

/-- This receiver shares one slot namespace across NIC RX/TX and storage.
A duplicate available entry may remain queued but cannot acquire a second
live lease until the original owner returns it. -/
def freeSlot (qs : Queues) (id : UInt16) : Bool :=
  decide (id ∉ (qs .rx).used ∧ id ∉ (qs .tx).used ∧ id ∉ (qs .storage).used)

def move (qs : Queues) (port : Port) : Move → Option Rings
  | .submit =>
    let r := qs port
    match r.available with
    | [] => none
    | id :: rest =>
      if r.used.length < r.capacity ∧ freeSlot qs id then
        some { r with available := rest, used := r.used ++ [id] } else none
  | .complete =>
    let r := qs port
    match r.used with
    | [] => none
    | id :: rest =>
      if r.available.length < r.capacity then
        some { r with used := rest, available := r.available ++ [id] } else none

theorem move_conserves {qs : Queues} {port : Port} {r' : Rings} {op : Move}
    (ok : move qs port op = some r') (id : UInt16) :
    r'.copies id = (qs port).copies id ∧ r'.doorbell = (qs port).doorbell ∧
    r'.capacity = (qs port).capacity ∧
    ((qs port).available.length ≤ (qs port).capacity ∧ (qs port).used.length ≤ (qs port).capacity →
      r'.available.length ≤ r'.capacity ∧ r'.used.length ≤ r'.capacity) := by
  cases op <;> simp only [move] at ok <;> split at ok
  all_goals first | cases ok | (split at ok <;> cases ok)
  all_goals simp_all [Rings.copies, List.count_cons] <;> omega

def ringStep (layout : Layout) (mem : Aul4.PhysMem) (qs : Queues) (port : Port)
    (op : Move) : Option (Nat × Queues) :=
  (driverAccess layout port.driver mem (qs port).doorbell true).bind fun pa =>
    (move qs port op).map fun r => (pa, fun i => if i = port then r else qs i)

theorem ringStep_sound {layout : Layout} {mem : Aul4.PhysMem} {qs qs' : Queues}
    {port : Port} {op : Move} {pa : Nat} (ok : ringStep layout mem qs port op = some (pa,qs')) :
    (pa / 4096 ∈ layout.descriptorFrames port.driver ∧ pa / 4096 ∉ layout.payloadFrames) ∧
    ∀ k id, (qs' k).copies id = (qs k).copies id := by
  obtain ⟨_, access, transfer⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_, moved, eq⟩ := Option.map_eq_some_iff.mp transfer
  cases eq
  refine ⟨driver_descriptor_only access, ?_⟩
  intro k id
  by_cases same : k = port
  · subst k
    simpa using (move_conserves moved id).1
  · simp [same]

theorem ringStep_submit_fresh {layout : Layout} {mem : Aul4.PhysMem} {qs qs' : Queues}
    {port : Port} {pa : Nat} (ok : ringStep layout mem qs port .submit = some (pa,qs')) :
    ∃ id rest, (qs port).available = id :: rest ∧ (∀ k, id ∉ (qs k).used) ∧
      (qs' port).used = (qs port).used ++ [id] ∧ (qs' port).available = rest := by
  obtain ⟨_, _, transfer⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_, moved, eq⟩ := Option.map_eq_some_iff.mp transfer
  cases eq
  simp only [move] at moved
  split at moved
  · cases moved
  · rename_i id rest head
    split at moved
    · rename_i gate
      cases moved
      have fresh := of_decide_eq_true (show decide (id ∉ (qs .rx).used ∧
        id ∉ (qs .tx).used ∧ id ∉ (qs .storage).used) = true from gate.2)
      refine ⟨id, rest, head, ?_, by simp, by simp⟩
      intro k
      cases k
      · exact fresh.1
      · exact fresh.2.1
      · exact fresh.2.2
    · cases moved

inductive QueueRun (layout : Layout) (init : Queues) : Queues → Prop
  | boot : QueueRun layout init init
  | step {qs qs' : Queues} {mem : Aul4.PhysMem} {port : Port} {op : Move} {pa : Nat} :
      QueueRun layout init qs → ringStep layout mem qs port op = some (pa,qs') →
      QueueRun layout init qs'

/-- Even if the page tables change between any two operations, every
per-port buffer ID has exactly its original multiplicity. -/
theorem ring_ownership {layout : Layout} {init final : Queues}
    (run : QueueRun layout init final) (k : Port) (id : UInt16) :
    (final k).copies id = (init k).copies id := by
  induction run with
  | boot => rfl
  | step _ ok ih => exact ((ringStep_sound ok).2 k id).trans ih

/-- A user-writable 1 GiB identity superpage deliberately aliases both
payload and descriptor PFNs. The aperture cuts it back to one frame. -/
def sampleLayout : Layout := ⟨fun _ => 0, fun _ => [1,2], [2]⟩
def sampleMem : Aul4.PhysMem := fun a => if a = 0 then 0xd7 else 0
def sampleQueues : Queues := fun _ => ⟨4096, 4, [3,1,3], []⟩

/-- Same 4 KiB offset in the next 1 GiB virtual range. The absent
root PTE must prevent an otherwise permitted physical-frame alias. -/
theorem unmapped_superpage_rejected :
    driverAccess sampleLayout .nicSddfDriverPD sampleMem 0x40001000 true = none := by decide

theorem descriptor_controls :
    driverAccess sampleLayout .nicSddfDriverPD sampleMem 0x1fff true = some 0x1fff ∧
    driverAccess sampleLayout .nicSddfDriverPD sampleMem 0x2000 false = none ∧
    driverAccess sampleLayout .nvmeZnsSddfDriverPD sampleMem 0x2000 true = none ∧
    (ringStep sampleLayout sampleMem sampleQueues .storage .submit).isSome = true ∧
    (sampleQueues .storage).copies 3 = 2 := by decide

theorem duplicate_in_flight_rejected :
    let once := ringStep sampleLayout sampleMem sampleQueues .storage .submit
    let twice := once.bind fun r => ringStep sampleLayout sampleMem r.2 .storage .submit
    twice.isSome = true ∧
    (once.bind fun r => ringStep sampleLayout sampleMem r.2 .tx .submit).isNone = true ∧
    (twice.bind fun r => ringStep sampleLayout sampleMem r.2 .storage .submit).isNone = true ∧
    (twice.bind fun r => (ringStep sampleLayout sampleMem r.2 .storage .complete).bind
      fun s => ringStep sampleLayout sampleMem s.2 .storage .submit).isSome = true := by decide

theorem sample_attachment_and_traffic :
    Evidence samplePolicy sampleEvents sampleLink.stage ∧
    ∃ l q, Traffic sampleLink l ∧ PoolRun q ∧
      deliver sampleLink samplePacket samplePool sampleCredit = some (l, q) ∧
      receive l samplePacket = none := by
  obtain ⟨⟨l, q⟩, ok⟩ := Option.isSome_iff_exists.mp sample_deliver
  have delivered := deliver_receive ok
  have post := deliver_admitted credit_controls.1 ok
  exact ⟨(attach_evidence samplePolicy sampleEvents).2, l, q, .packet (.refl _) delivered,
    post.2.2.1, ok, ide_no_replay delivered (.refl _) _ rfl⟩

theorem sample_queue_run :
    ∃ qs, QueueRun sampleLayout sampleQueues qs ∧ (qs .storage).used = [3] ∧
      (qs .storage).copies 3 = 2 ∧ (qs .tx).used = [] := by
  let after : Queues := fun k =>
    if k = .storage then ⟨4096, 4, [1,3], [3]⟩ else sampleQueues k
  exact ⟨after, .step (mem := sampleMem) (port := .storage) (op := .submit) (pa := 4096)
    .boot rfl, rfl, rfl, rfl⟩

end Aurora.Hardware.Fabric
end
