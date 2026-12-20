module

public import Aurora.MicroKernel.AurmC99Replay
public import Aurora.MicroKernel.AurmRulesDigest

/-!
# AURM byte input and fixed-width replay

The machine shares the wire grammar and instruction semantics with the
kernel. The representation relation covers every byte string. In particular
no caller has to supply a well-formedness or successful-decoding hypothesis.
A caller-supplied pin selects mode 1, with Keccak over the original rule bytes.

The simulation boundary is the Lean machine. No correspondence between
compiled pointers or C memory layout and Lean arrays is assumed or proved.
-/

public section
namespace Aurora.MicroKernel.AuroracMicro
open Aurora.Core Aurora.Core.Judge Aurora.Prelude

namespace C99

private theorem cam_length {bs : ByteArray} {n pos next : Nat} {acc xs : Array AurmCamNode}
    (h : decodeCamNodesLoop bs n pos acc = some (xs, next)) : xs.size = acc.size + n := by
  induction n generalizing pos acc with
  | zero => rw [decodeCamNodesLoop] at h; cases Option.some.inj h; rfl
  | succ n ih =>
    rw [decodeCamNodesLoop] at h
    obtain ⟨⟨nd, p⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    rw [ih (pos := p) (acc := acc.push nd) h, Array.size_push]
    omega

private theorem array_length {α : Type} {f : Nat → Nat → Option (α × Nat)}
    {n pos next : Nat} {acc xs : Array α}
    (h : decodeArrayWith f n pos acc = some (xs, next)) : xs.size = acc.size + n := by
  induction n generalizing pos acc with
  | zero => rw [decodeArrayWith] at h; cases Option.some.inj h; rfl
  | succ n ih =>
    rw [decodeArrayWith] at h
    obtain ⟨⟨x, p⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
    rw [ih (pos := p) (acc := acc.push x) h, Array.size_push]
    omega

private theorem env_length {bs : ByteArray} {nc n pos next : Nat} {xs : Array AurmEnvEntry}
    (h : decodeEnvLoop bs nc n pos #[] = some (xs, next)) : xs.size = n := by
  unfold decodeEnvLoop at h
  obtain ⟨⟨es, p⟩, he, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  change some (es, p) = some _ at h
  cases Option.some.inj h
  simpa only [Array.size_empty, Nat.zero_add] using array_length he

private theorem list_length {α : Type} {f : Nat → Option (α × Nat)}
    {n pos next : Nat} {acc xs : List α}
    (h : decodeListWith f n pos acc = some (xs, next)) : xs.length = acc.length + n := by
  induction n generalizing pos acc with
  | zero => rw [decodeListWith] at h; cases Option.some.inj h; exact List.length_reverse
  | succ n ih =>
    rw [decodeListWith] at h
    cases he : f pos with
    | none => rw [he] at h; cases h
    | some x =>
      obtain ⟨x,p⟩ := x
      rw [he] at h
      rw [ih (pos := p) (acc := x :: acc) h, List.length_cons]
      omega

/-- The ground phase flattens child arrays into a single uint16_t buffer. -/
@[expose] def groundSlots (xs : Array GroundNode) : Nat :=
  xs.foldl (fun n nd => n + nd.childHandles.size) 0

private theorem ground_arity {bs : ByteArray} {i pos next : Nat} {x : GroundNode}
    (h : decodeGNode bs i pos = some (x, next)) : x.childHandles.size ≤ MAX_ARITY := by
  unfold decodeGNode at h
  obtain ⟨⟨_, _⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨_, _⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, bound, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨_, _⟩, kids, h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  unfold decodeU16ArrayLt at kids
  simpa only [array_length kids, Array.size_empty, Nat.zero_add] using wireGuard_of_some bound

private theorem ground_slots {bs : ByteArray} {n pos next : Nat} {acc xs : Array GroundNode}
    (h : decodeArrayWith (decodeGNode bs) n pos acc = some (xs, next)) :
    groundSlots xs ≤ groundSlots acc + n * MAX_ARITY := by
  induction n generalizing pos acc with
  | zero =>
    rw [decodeArrayWith] at h
    cases h
    exact Nat.le_add_right _ _
  | succ n ih =>
    rw [decodeArrayWith] at h
    obtain ⟨⟨nd, p⟩, entry, h⟩ := Option.bind_eq_some_iff.mp h
    have step : groundSlots (acc.push nd) = groundSlots acc + nd.childHandles.size := by
      simp [groundSlots]
    have bound := ground_arity entry
    have total := ih (pos := p) (acc := acc.push nd) h
    rw [step] at total
    rw [Nat.succ_mul]
    omega

structure FitsCtx (bs : ByteArray) (b : AurmBundle) : Prop where
  input : bs.size ≤ 16384
  arena : b.maxArenaBytes ≤ AURM_MAX_ARENA_BYTES
  lob : b.lobBudget < UInt32.size
  cam : b.camNodes.size ≤ MAX_CAM_NODES
  env : b.envEntries.size ≤ MAX_ENV_ENTRIES
  conv : b.convSteps.size ≤ MAX_CONV_STEPS
  ground : b.groundArena.nodes.size ≤ MAX_GNODES
  children : groundSlots b.groundArena.nodes ≤ 2048
  rules : b.rules.length ≤ MAX_RULES
  deriv : b.derivSteps.size ≤ MAX_DERIV_STEPS
  edges : b.edgeCount ≤ 2048
  schema : b.schemaCount ≤ 256
  used : b.usedArenaBytes bs.size ≤ b.maxArenaBytes

/-- All capacities are consequences of parsing. Prefix lengths are proved
from the decoder loops so that a count field cannot stand in for the
length of the table produced. -/
theorem decode_fits {flags : UInt8} {bs : ByteArray} {b : AurmBundle}
    (ok : decodeAurmWithFlags flags bs = some b) : FitsCtx bs b := by
  unfold decodeAurmWithFlags at ok
  obtain ⟨⟨b', start, stop⟩, h, eq⟩ := Option.map_eq_some_iff.mp ok
  change b' = b at eq
  subst b'
  unfold decodeAurmWithBounds at h
  obtain ⟨_, input, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨_, _⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨_, _⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨_, _⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨_, _⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨_, _⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨_, _⟩, lob, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨_, _⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, header, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨_, _⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, nc, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨_, _⟩, cams, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨_, _⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, ne, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨_, _⟩, envs, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨_, _⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨_, _⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨_, _⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, nv, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨_, _⟩, convs, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨_, _⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, ng, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨_, _⟩, gs, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨_, _⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, nr, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨_, _⟩, rs, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨_, _⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨_, _⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, nd, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨_, _⟩, ds, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, quota, h⟩ := Option.bind_eq_some_iff.mp h
  cases Option.some.inj h
  have hm := wireGuard_of_some header
  have hv := wireGuard_of_some nv
  have hd := wireGuard_of_some nd
  have hq := wireGuard_of_some quota
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hm hv hd hq
  unfold decodeConvStepsLoop at convs
  unfold decodeDerivStepsLoop at ds
  unfold decodeRulesLoop at rs
  unfold decodeGNodesLoop at gs
  refine ⟨wireGuard_of_some input, hm.2, rdU32_bound lob, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hq.1.1.2, hq.1.2, hq.2⟩
  · simpa only [cam_length cams, Array.size_empty, Nat.zero_add] using wireGuard_of_some nc
  · simpa only [env_length envs] using wireGuard_of_some ne
  · simpa only [array_length convs, Array.size_empty, Nat.zero_add] using hv.1.1.2
  · simpa only [array_length gs, Array.size_empty, Nat.zero_add] using wireGuard_of_some ng
  · have bound := ground_slots gs
    have small := Nat.mul_le_mul_right MAX_ARITY (wireGuard_of_some ng)
    exact Nat.le_trans bound (Nat.add_le_add_left small (groundSlots #[]))
  · simpa only [list_length rs, List.length_nil, Nat.zero_add] using wireGuard_of_some nr
  · simpa only [array_length ds, Array.size_empty, Nat.zero_add] using hd.1.2

/-- The C expression is evaluated in uint32_t throughout. -/
@[expose] def watermark (b : AurmBundle) (len : Nat) : UInt32 :=
  UInt32.ofNat len + UInt32.ofNat b.camNodes.size * 48 + UInt32.ofNat b.edgeCount * 10 +
    UInt32.ofNat b.envEntries.size * 8 + UInt32.ofNat b.convSteps.size * 4 +
    UInt32.ofNat b.groundArena.nodes.size * 24 + UInt32.ofNat b.rules.length * 28 +
    UInt32.ofNat b.schemaCount * 10 + UInt32.ofNat b.derivSteps.size * 2 +
    (if b.hasPoly then 49152 else 0)

/-- Even the maximum resident counts fit before the watermark is compared
against the caller's cap. This argument does not use the final quota test. -/
theorem watermark_exact {bs : ByteArray} {b : AurmBundle} (fit : FitsCtx bs b) :
    (watermark b bs.size).toNat = b.usedArenaBytes bs.size := by
  have eq : watermark b bs.size = UInt32.ofNat (b.usedArenaBytes bs.size) := by
    unfold watermark AurmBundle.usedArenaBytes
    simp only [UInt32.ofNat_add, UInt32.ofNat_mul]
    split <;> rfl
  rw [eq]
  apply UInt32.toNat_ofNat_of_lt'
  have h₀ := fit.input
  have h₁ : b.camNodes.size ≤ 1024 := fit.cam
  have h₂ := fit.edges
  have h₃ : b.envEntries.size ≤ 64 := fit.env
  have h₄ : b.convSteps.size ≤ 1024 := fit.conv
  have h₅ : b.groundArena.nodes.size ≤ 256 := fit.ground
  have h₆ : b.rules.length ≤ 32 := fit.rules
  have h₇ := fit.schema
  have h₈ : b.derivSteps.size ≤ 256 := fit.deriv
  change _ < 4294967296
  unfold AurmBundle.usedArenaBytes
  split <;> omega

@[expose] def run (bs : ByteArray) (b : AurmBundle) (rules : List RuleSchema) : Bool :=
  decide (groundSlots b.groundArena.nodes ≤ 2048) && schemaBuffersFit b && b.reflectionContextOk && ruleTableEq b.rules rules &&
  decide ((watermark b bs.size).toNat ≤ (UInt32.ofNat b.maxArenaBytes).toNat) &&
  decide ((UInt32.ofNat b.maxArenaBytes).toNat ≤ AURM_MAX_ARENA_BYTES) &&
  decide (∀ i : Fin b.camNodes.size, camNodeChildrenLt i.val (b.camNodes[i]'i.isLt) = true) &&
  (conversions b == some (b.targetConvLhsH, b.targetConvRhsH)) &&
  (derivations b rules == some b.targetConclH)

theorem run_correct {bs : ByteArray} {b : AurmBundle} (rules : List RuleSchema)
    (fit : FitsCtx bs b) : run bs b rules = verifyDecoded b bs.size rules := by
  have cap : b.maxArenaBytes < UInt32.size := Nat.lt_of_le_of_lt fit.arena (by decide)
  unfold run verifyDecoded
  rw [decide_eq_true fit.children, Bool.true_and, schemaBuffersFit_of_schemaCount fit.schema,
      Bool.true_and, conversions_correct b fit.cam, derivations_correct b rules fit.ground fit.lob,
      UInt32.toNat_ofNat_of_lt' cap, watermark_exact fit]

end C99

/-- The optional independent pin selects the flag byte and authority policy. -/
@[expose] def aurmC99VerifyBytes (bs : ByteArray) (pin : Option Digest384 := none) : Bool :=
  match pin with
  | none =>
    match decodeAurmWithFlags 0 bs with
    | none => false
    | some b => C99.run bs b (trustedKernelRules b.targetConvLhsH b.targetConvRhsH)
  | some expected =>
    match decodeAurmWithBounds 1 bs with
    | none => false
    | some (b, start, stop) =>
      digest384Eq (rawRulesDigestAt bs start stop) expected && C99.run bs b b.rules

theorem aurmC99VerifyBytes_iff_verifyAurmBundleBytes (bs : ByteArray)
    (pin : Option Digest384 := none) :
    aurmC99VerifyBytes bs pin = true ↔
      (match pin with
       | none => verifyAurmBundle bs
       | some expected => verifyAurmBundleWithRuleDigest expected bs) = true := by
  cases pin with
  | none =>
    simp only [aurmC99VerifyBytes, verifyAurmBundle, decodeAurm]
    cases h : decodeAurmWithFlags 0 bs with
    | none => rfl
    | some b => simp only [C99.run_correct _ (C99.decode_fits h)]
  | some expected =>
    simp only [aurmC99VerifyBytes, verifyAurmBundleWithRuleDigest, decodeAurmWithFlags]
    cases h : decodeAurmWithBounds 1 bs with
    | none => rfl
    | some out =>
      obtain ⟨b, start, stop⟩ := out
      have ok : decodeAurmWithFlags 1 bs = some b := by rw [decodeAurmWithFlags, h]; rfl
      simp only [Option.map_some, rawRulesDigestAt_eq h, C99.run_correct _ (C99.decode_fits ok)]

/-- A closed witness exercises both nonempty tapes and the same fixed-width
state as the universal simulation. -/
theorem c99_diamond :
    aurmC99VerifyBytes testBundle1_validDiamondSweep = true ∧
    ∃ b, decodeAurm testBundle1_validDiamondSweep = some b ∧
      C99.FitsCtx testBundle1_validDiamondSweep b := by
  obtain ⟨b, hd, _⟩ := verifyAurmBundle_sound eqGroundSem _ testBundle1_accepted
  exact ⟨(aurmC99VerifyBytes_iff_verifyAurmBundleBytes _ none).mpr testBundle1_accepted,
    b, hd, C99.decode_fits hd⟩

end Aurora.MicroKernel.AuroracMicro
end
