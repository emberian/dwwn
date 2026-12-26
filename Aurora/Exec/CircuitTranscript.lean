module

public import Aurora.Exec.CircuitInstance
public import Aurora.Exec.CircuitSigma
public import Aurora.Exec.CircuitPads
public import Aurora.Exec.WhirStages384

set_option autoImplicit false
set_option backward.match.sparseCases false
public section

namespace Aurora.Exec.Circuit384
open Aurora.Prelude Aurora.Exec.FieldsSoA Aurora.Exec.KeccakDuplexMerkle
open Aurora.Exec.Scaled (W Tab limbs)
open Aurora.Proof.ProvableCircuit
open Aurora.Proof.PresSquares (playState)
open Aurora.Exec.CircuitFS (step sample words)

/-- No sender-supplied coins, unmasked evaluations or pad bank. `maskEval`
is the evaluation `σ` of the full-cube companion mask table `f_mask` under
the public terminal linear functional `l.terms`, absorbed before squeezing
nonzero `γ := Scaled384.outside (maskBatchSeed ...)`. -/
structure CircuitProof384 where
  root : Digest384
  messages : List (Words W)
  opening : Opening W
  response : Response
  maskEval : W
  stages : List Scaled384.Stage

@[expose] def tripleWords (p : Words W) := limbs p.1 ++ limbs p.2.1 ++ limbs p.2.2

@[expose] def beginProof (s : CircuitDynamicStatement) (root : Digest384) :=
  step s.digest 0x524F4F54 (words root)

@[expose] def separation (d : Nat) (seed : Digest384) : Fin d → W :=
  let ts := (List.range d).map fun i => sample (step seed 0x544155 [UInt64.ofNat i])
  tauPoint gf192RingModel ts

@[expose] def nextRound (seed : Digest384) (p : Words W) :=
  step seed 0x43554249 (tripleWords p)

/-- The prover binds each masked message before learning the next coordinate. -/
@[expose] def sendRounds (p : Pads W) :
    Nat → ColumnState W → Digest384 → List (Words W)
  | 0, _, _ => []
  | k+1, st, seed =>
    let msg := emitColumns gf192RingModel p st
    let s := nextRound seed msg
    msg :: sendRounds p k (stepColumns gf192RingModel st msg (sample s)) s

/-- The pad index advances even if the caller requests more messages
than the remaining depth. At depth zero the unmasked message is zero. -/
@[expose] def sendRoundsArray (p : Pads W) :
    Nat → Nat → Nat → ColumnArrays W → Digest384 → List (Words W)
  | 0, _, _, _, _ => []
  | k+1, i, 0, a, seed =>
    let z := gf192RingModel.zero
    let msg := plus gf192RingModel (z, z, z) (p.round i)
    msg :: sendRoundsArray p k (i+1) 0 a (nextRound seed msg)
  | k+1, i, m+1, a, seed =>
    let msg := plus gf192RingModel (honestWordsArray gf192RingModel m a) (p.round i)
    let s := nextRound seed msg
    msg :: sendRoundsArray p k (i+1) m (bindColsArray gf192RingModel m a (sample s)) s

theorem sendRoundsArray_eq (p : Pads W) (k i m : Nat) (a : ColumnArrays W) (seed : Digest384) :
    sendRoundsArray p k i m a seed =
      sendRounds p k (i, ⟨m, ColumnArrays.view gf192RingModel m a⟩) seed := by
  induction k generalizing i m a seed with
  | zero => rfl
  | succ k ih =>
    cases m with
    | zero => simp only [sendRoundsArray, sendRounds, ih, emitColumns, stepColumns, nextWords]
    | succ m =>
      simp only [sendRoundsArray, sendRounds, ih, emitColumns, stepColumns, nextWords,
        view_bindColsArray, honestWordsArray_eq]

@[expose] def sendRoundsFast (p : Pads W) :
    Nat → ColumnState W → Digest384 → List (Words W)
  | 0, _, _ => []
  | k+1, (i, ⟨m, f⟩), seed => sendRoundsArray p (k+1) i m (ColumnArrays.pack f) seed

@[csimp] theorem sendRounds_csimp : sendRounds = sendRoundsFast := by
  funext p k st seed
  rcases st with ⟨i, m, f⟩
  cases k with
  | zero => rfl
  | succ k => rw [sendRoundsFast, sendRoundsArray_eq, ColumnArrays.view_pack]

@[expose] def replayRounds : Digest384 → List (Words W) → Digest384 × RoundLog W
  | seed, [] => (seed,[])
  | seed, msg::ms =>
    let s := nextRound seed msg
    let out := replayRounds s ms
    (out.1,(msg,sample s)::out.2)

theorem replay_messages (seed : Digest384) (ms : List (Words W)) :
    (replayRounds seed ms).2.map Prod.fst = ms := by
  induction ms generalizing seed with
  | nil => rfl
  | cons msg ms ih => rw [replayRounds, List.map_cons, ih]

theorem send_length (p : Pads W) (d : Nat) (st : ColumnState W) (seed : Digest384) :
    (sendRounds p d st seed).length = d := by
  induction d generalizing st seed with
  | zero => rfl
  | succ d ih => rw [sendRounds, List.length_cons, ih]

private theorem send_play (p : Pads W) (d : Nat) (st : ColumnState W) (seed : Digest384)
    (acc : RoundLog W) :
    let tr := (replayRounds seed (sendRounds p d st seed)).2
    playState (fun s _ => emitColumns gf192RingModel p s) (stepColumns gf192RingModel)
      st acc (tr.map Prod.snd) = acc.reverse ++ tr := by
  induction d generalizing st seed acc with
  | zero => exact (List.append_nil _).symm
  | succ d ih =>
    simp only [sendRounds, replayRounds, List.map_cons, playState]
    rw [ih, List.reverse_cons, List.append_assoc]
    rfl

/-- The framed sender realizes the existing zerocheck prover with its
actual tape, including empty and non-power-of-two circuits. -/
theorem send_prover (s : CircuitDynamicStatement) (wit : Array W) (p : Pads W)
    (seed : Digest384) :
    let τ := separation s.circuit.depth seed
    let cols := columns gf192RingModel s.circuit s.pubInputs wit τ
    let ms := sendRounds p s.circuit.depth (0,⟨s.circuit.depth,cols⟩) seed
    let tr := (replayRounds seed ms).2
    proveCircuitZerocheck gf192RingModel s.circuit s.pubInputs wit τ p (tr.map Prod.snd) =
      ⟨tr, oracleOpening gf192RingModel cols p (tr.map Prod.snd)⟩ := by
  intro τ cols ms tr
  have played : playColumns gf192RingModel cols p (tr.map Prod.snd) = tr :=
    send_play p s.circuit.depth (0,⟨s.circuit.depth,cols⟩) seed []
  change CircuitProof.mk (playColumns gf192RingModel cols p (tr.map Prod.snd))
    (oracleOpening gf192RingModel cols p
      ((playColumns gf192RingModel cols p (tr.map Prod.snd)).map Prod.snd)) = _
  rw [played]

@[expose] def maskSeed (seed : Digest384) (o : Opening W) (k0 k1 : W) :=
  step seed 0x5345414C (tripleWords o.hats ++ limbs o.correction ++ limbs k0 ++ limbs k1)

@[expose] def batchSeed (seed : Digest384) (o : Opening W) (z : Response) :=
  step (maskSeed seed o z.k0 z.k1) 0x42415443 (limbs z.ra ++ limbs z.rb)

/-- Absorb `σ = maskEval` after `response` (`0x4d534b` = `"MSK"`). -/
@[expose] def maskBatchSeed (seed : Digest384) (o : Opening W) (z : Response) (sigma : W) :=
  step (batchSeed seed o z) 0x4d534b (limbs sigma)

/-- Nonzero companion-mask combiner `γ` with `γ.w2 ≠ 0` (`0` retries). -/
@[expose] def maskGamma (seed : Digest384) (o : Opening W) (z : Response) (sigma : W) : W :=
  Scaled384.outside (maskBatchSeed seed o z sigma)

theorem maskGamma_ne_zero (seed : Digest384) (o : Opening W) (z : Response) (sigma : W) :
    maskGamma seed o z sigma ≠ gf192Zero :=
  Scaled384.outside_ne_zero _

/-- Combined terminal scalar target `l.offset + γ * σ` for `f_wit + γ • f_mask`. -/
@[expose] def maskedTarget (offset gamma sigma : W) : W :=
  gf192AddExec offset (gf192MulExec gamma sigma)

/-- Every masked terminal coordinate and the correction enter the same
linear constraint on the very first oracle. -/
@[expose] def terminal (s : CircuitDynamicStatement) (τ : Fin s.circuit.depth → W)
    (seed : Digest384) (xs : List W) (o : Opening W) (z : Response) : Lin :=
  let x := tauPoint gf192RingModel (m := s.circuit.depth) xs
  let l := linearColumns s.depth s.numWires s.circuit s.pubInputs x
  let mask := linearPadClaim s.depth s.numWires xs
  batch s.depth s.base l.1 l.2.1 l.2.2 mask (eqAt gf192RingModel τ x)
    (sample (maskSeed seed o z.k0 z.k1)) (sample (batchSeed seed o z)) o z

theorem terminal_fits (s : CircuitDynamicStatement) (τ : Fin s.circuit.depth → W)
    (seed : Digest384) (xs : List W) (o : Opening W) (z : Response) :
    (terminal s τ seed xs o z).Fits s.depth := by
  let x := tauPoint gf192RingModel (m := s.circuit.depth) xs
  obtain ⟨a,b,c⟩ := linearColumns_fits s.depth s.numWires s.circuit s.pubInputs x
  exact batch_fits _ _ _ _ _ _ _ _ _ _ _ a b c (linearPadClaim_fits _ _ xs)

end Aurora.Exec.Circuit384

end
