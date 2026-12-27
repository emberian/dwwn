module

public import Aurora.Exec.KeccakGkr384.FirstFold
public import Aurora.Exec.KeccakGkr384.Codec

/-!
The list of round constants is traversed backwards. The prover evaluates
the remaining forward prefix on the supplied inputs. Only the claims and
the sumcheck messages enter the transcript.
-/

set_option autoImplicit false
set_option backward.match.sparseCases false
public section
namespace Aurora.Exec.KeccakGkr384
open Aurora.Prelude Aurora.Exec.FieldsSoA
open Aurora.Exec.Scaled (W)
open Aurora.Proof.MBP Aurora.Proof.JaggedLayout Aurora.Proof.ProvableCircuit
open Aurora.Target.ChainPackage.KeccakSchedule

variable {p : Nat}

@[expose] def prefixState (rs : List UInt64) (s : Batch p) : Batch p :=
  fun j => rs.reverse.foldl roundS (s j)

theorem prefix_cons (rc : UInt64) (rs : List UInt64) (s : Batch p) :
    prefixState (rc :: rs) s = fun j => roundS (prefixState rs s j) rc := by
  funext j
  rw [prefixState, List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil]
  rfl

theorem prefix_full (s : Batch p) :
    prefixState roundConstants.reverse s = fun j => keccakF1600 (s j) := by
  funext j
  rw [prefixState, List.reverse_reverse, roundConstants_eq]

@[expose] def sendLayers (s : Batch p) : List UInt64 → Claim p → List LayerProof × Claim p
  | [], c => ([],c)
  | rc :: rs, c =>
    let m := proveRoundBits c.seed rc (prefixState rs s) c.weights
    let rest := sendLayers s rs (c.next rc m)
    (m :: rest.1, rest.2)

@[expose] def checkLayers : List UInt64 → Claim p → List LayerProof → Option (Claim p)
  | [], c, [] => some c
  | rc :: rs, c, m :: ms =>
    if c.check m then checkLayers rs (c.next rc m) ms else none
  | _, _, _ => none

/-- Each constructor points to a specific layer of the replay. The current
case names an actual prefix flip or a lost terminal mismatch, and the tail
case propagates a false claim through an accepted layer. -/
inductive RoundFlip (s : Batch p) : List UInt64 → Claim p → List LayerProof → Prop
  | here {rc rs c m ms}
      (dead : ¬ Claim.Valid c (prefixState (rc :: rs) s))
      (flip : LayerBad c.seed (roundColumns rc (prefixState rs s) c.weights) c.value m) :
      RoundFlip s (rc :: rs) c (m :: ms)
  | later {rc rs c m ms}
      (dead : ¬ Claim.Valid c (prefixState (rc :: rs) s))
      (accepted : c.check m = true)
      (next : RoundFlip s rs (c.next rc m) ms) :
      RoundFlip s (rc :: rs) c (m :: ms)

theorem send_shape (s : Batch p) (rs : List UInt64) (c : Claim p) :
    (sendLayers s rs c).1.length = rs.length ∧
    ∀ m ∈ (sendLayers s rs c).1, m.messages.length = 11+p := by
  induction rs generalizing c with
  | nil => exact ⟨rfl, fun _ h => nomatch h⟩
  | cons rc rs ih =>
    rw [sendLayers, proveRoundBits_eq, proveRound]
    simp only [List.length_cons, (ih _).1, List.forall_mem_cons]
    exact ⟨trivial, proveLayer_length .., (ih _).2⟩

theorem send_complete (s : Batch p) (rs : List UInt64) (c : Claim p)
    (h : c.Valid (prefixState rs s)) :
    let m := sendLayers s rs c
    checkLayers rs c m.1 = some m.2 ∧ m.2.Valid s := by
  induction rs generalizing c with
  | nil => exact ⟨rfl,h⟩
  | cons rc rs ih =>
    rw [prefix_cons] at h
    obtain ⟨ok,next⟩ := round_complete rc (prefixState rs s) c h
    simp only [sendLayers, proveRoundBits_eq, proveRound, checkLayers, ok, ↓reduceIte]
    exact ih _ next

theorem check_sound (s : Batch p) (rs : List UInt64) (c endClaim : Claim p)
    (ms : List LayerProof) (ok : checkLayers rs c ms = some endClaim)
    (bad : ¬ c.Valid (prefixState rs s)) :
    RoundFlip s rs c ms ∨ ¬ endClaim.Valid s := by
  induction rs generalizing c ms with
  | nil =>
    cases ms with
    | nil =>
      rw [checkLayers, Option.some.injEq] at ok
      subst endClaim
      exact .inr bad
    | cons => cases ok
  | cons rc rs ih =>
    cases ms with
    | nil => cases ok
    | cons m ms =>
      rw [checkLayers] at ok
      split at ok
      · rename_i pass
        have dead := bad
        rw [prefix_cons] at dead
        rcases round_sound rc (prefixState rs s) c m pass dead with flip | next
        · exact .inl (.here bad flip)
        exact (ih _ _ ok next).imp_left fun b => .later bad pass b
      · cases ok

/-- The dimension is encoded by a prefix of one word per coordinate. -/
@[expose] def start (p : Nat) (st root : Digest384) : Digest384 :=
  CircuitFS.step st 0x4b474b52535441 (CircuitFS.words root ++ List.replicate p 1)

@[expose] def outputPoint (p : Nat) (st root : Digest384) : Point (11+p) :=
  Circuit384.separation (11+p) (start p st root)

@[expose] def outputWeights (p : Nat) (st root : Digest384) : Weights p :=
  let q := outputPoint p st root
  ⟨instances (n := 11) q, eqBasis gf192RingModel (positions (p := p) q)⟩

theorem output_eval (st root : Digest384) (s : Batch p) :
    (outputWeights p st root).eval s =
      mle gf192RingModel (stateTable s) (outputPoint p st root) := by
  rw [Weights.eval_table, mle_eq_cubeSum1]
  apply congrArg (cubeSum1 gf192RingModel)
  funext y
  rw [split_basis (p := p) (n := 11)]
  rfl

@[expose] def initial (p : Nat) (st root : Digest384) (v : W) : Claim p :=
  ⟨CircuitFS.step (start p st root) 0x4b474b524f5554 (Scaled.limbs v),
    outputWeights p st root, v⟩

end Aurora.Exec.KeccakGkr384
end
