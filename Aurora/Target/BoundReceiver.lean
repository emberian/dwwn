module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Target.TwoStratumReceiver
public import Aurora.Target.ChainSponge

set_option autoImplicit false

public section

namespace Aurora.Target.ChainPackage

open Aurora.Prelude
open Aurora.Core.Syntax
open Aurora.Target.Receiver

/-! ## Runtime provenance

Public words belong to the statement authenticated by the caller. Proof
words are untrusted. A proof word cannot be a direct algebraic source.
A path consumes four leaf words and four more per sibling, in little-endian
lane order. Its root is read only from public input. -/

inductive DynShellOp where
  | absorbPublicSlice (start count : Nat)
  | absorbProofSlice (start count : Nat)
  | squeezeChallenge256 (tag : UInt64)
  | verifyMerkle256Dyn (leafOff rootOff siblingsOff : Nat) (directions : List Bool)
  deriving DecidableEq, Repr

inductive BoundInputSource where
  | authenticatedCalldata (wordIdx : Nat)
  | squeezedChallenge (squeezeIdx : Nat)
  | squeezedChallengeLimb (squeezeIdx : Nat) (limb : Fin 4)
  | verifiedMerkleLeaf (leafIdx : Nat) (limb : Fin 4)
  deriving DecidableEq, Repr

structure BoundTwoStratumProg (R : Type) where
  prog : TwoStratumProg R
  sources : List BoundInputSource
  pubWords : Nat := 0
  proofWords : Nat := 0
  dynShell : List DynShellOp := []
  deriving DecidableEq, Repr

@[expose] def digestLanes (d : Hash256) : List UInt64 := [d.w0,d.w1,d.w2,d.w3]

@[expose] def digestAt (words : List UInt64) (i : Nat) : Option Hash256 :=
  match words.drop i with
  | a::b::c::d::_ => some ⟨a,b,c,d⟩
  | _ => none

@[expose] def challengeDigest (xs : List UInt64) (cursor : Nat) : Hash256 :=
  Aurora.Exec.KeccakDuplexMerkle.keccak256Bytes (chainFrame xs cursor)

@[expose] def DynShellOp.inRange (n m : Nat) : DynShellOp → Bool
  | .absorbPublicSlice i k => decide (i + k ≤ n)
  | .absorbProofSlice i k => decide (i + k ≤ m)
  | .squeezeChallenge256 _ => true
  | .verifyMerkle256Dyn l r s ds =>
    decide (l + 4 ≤ m ∧ r + 4 ≤ n ∧ s + 4 * ds.length ≤ m)

@[expose] def checkDynShell {R : Type} (p : BoundTwoStratumProg R) : Bool :=
  let squeezes := p.dynShell.countP fun op => match op with
    | .squeezeChallenge256 _ => true
    | _ => false
  let openings := p.dynShell.countP fun op => match op with
    | .verifyMerkle256Dyn .. => true
    | _ => false
  p.prog.shell.isEmpty && p.prog.bindings.isEmpty &&
  checkVProgWellScoped p.sources.length p.prog.vops &&
  p.dynShell.all (DynShellOp.inRange p.pubWords p.proofWords) &&
  p.sources.all fun src => match src with
    | .squeezedChallenge i | .squeezedChallengeLimb i _ => decide (i < squeezes)
    | .verifiedMerkleLeaf i _ => decide (i < openings)
    | .authenticatedCalldata i => p.dynShell.any fun op => match op with
      | .absorbPublicSlice start count => decide (start ≤ i ∧ i < start + count)
      | _ => false

structure ShellEvents where
  transcript : List UInt64 := []
  challenges : Array Hash256 := #[]
  leaves : Array Hash256 := #[]
  deriving Repr

@[expose] def stepShell (pub proof : List UInt64) (t : ShellEvents) (op : DynShellOp) :
    Option ShellEvents := do
  guard (op.inRange pub.length proof.length)
  match op with
  | .absorbPublicSlice i k =>
    return { t with transcript := t.transcript ++ (pub.drop i).take k }
  | .absorbProofSlice i k =>
    return { t with transcript := t.transcript ++ (proof.drop i).take k }
  | .squeezeChallenge256 tag =>
    let msg := t.transcript ++ [tag]
    let d := challengeDigest msg t.challenges.size
    return { t with transcript := msg ++ digestLanes d, challenges := t.challenges.push d }
  | .verifyMerkle256Dyn l r s directions =>
    let leaf ← digestAt proof l
    let root ← digestAt pub r
    let path ← directions.zipIdx.mapM fun (right,i) => do
      return MerkleStep256.mk (← digestAt proof (s+4*i)) right
    guard (verifyMerklePath256 defaultCompress256 leaf root path)
    return { t with leaves := t.leaves.push leaf }

theorem verified_leaf_requires_opening (pub proof : List UInt64) (t u : ShellEvents)
    (l r s : Nat) (ds : List Bool)
    (h : stepShell pub proof t (.verifyMerkle256Dyn l r s ds) = some u) :
    ∃ leaf root path, digestAt proof l = some leaf ∧ digestAt pub r = some root ∧
      (ds.zipIdx.mapM (fun (right,i) => do
        return MerkleStep256.mk (← digestAt proof (s + 4*i)) right) : Option _) = some path ∧
      verifyMerklePath256 defaultCompress256 leaf root path = true ∧
      u.leaves = t.leaves.push leaf := by
  simp only [stepShell, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨_,_,leaf,hl,root,hr,path,hpath,_,ok,eqn⟩ := h
  cases eqn
  refine ⟨leaf,root,path,hl,hr,hpath,?_,rfl⟩
  simp [guard] at ok
  exact ok

/-- Full challenges and explicit limb projections are distinct. Scalar
embeddings that cannot represent a full challenge can refuse that source. -/
@[expose] def resolveSource {R : Type} (word : UInt64 → R) (wide : Hash256 → Option R)
    (pub : List UInt64) (t : ShellEvents) : BoundInputSource → Option R
  | .authenticatedCalldata i => pub[i]?.map word
  | .squeezedChallenge i => t.challenges[i]?.bind wide
  | .squeezedChallengeLimb i j => do return word (← (digestLanes (← t.challenges[i]?))[j.val]?)
  | .verifiedMerkleLeaf i j => do return word (← (digestLanes (← t.leaves[i]?))[j.val]?)

@[expose] def resolveBoundInputs {R : Type} (word : UInt64 → R) (wide : Hash256 → Option R)
    (pub proof : List UInt64) (p : BoundTwoStratumProg R) :
    Option (ShellEvents × List R) := do
  guard (checkDynShell p && pub.length == p.pubWords && proof.length == p.proofWords)
  let t ← p.dynShell.foldlM (stepShell pub proof) {}
  let ws ← p.sources.mapM (resolveSource word wide pub t)
  return (t, ws)

@[expose] def evalTwoStratumBound {R H : Type} (word : UInt64 → R)
    (wide : Hash256 → Option R) (A : ReceiverAlg R H) (pub proof : List UInt64)
    (p : BoundTwoStratumProg R) : TwoStratumResult H :=
  match resolveBoundInputs word wide pub proof p with
  | none => ⟨⟨[], 0, false⟩, [], false, false⟩
  | some (t, ws) =>
    let (tape, ok) := evalVProgAlg A (ws.map A.ofConst) p.prog.vops
    ⟨⟨t.transcript, t.challenges.size, true⟩, tape, ok, ok⟩

theorem twoStratumBound_receive_hom {R H₁ H₂ : Type}
    (word : UInt64 → R) (wide : Hash256 → Option R)
    {A₁ : ReceiverAlg R H₁} {A₂ : ReceiverAlg R H₂}
    (φ : ReceiverHom A₁ A₂) (pub proof : List UInt64) (p : BoundTwoStratumProg R) :
    let r₁ := evalTwoStratumBound word wide A₁ pub proof p
    let r₂ := evalTwoStratumBound word wide A₂ pub proof p
    r₂.shellOut = r₁.shellOut ∧ r₂.wireTape = r₁.wireTape.map φ.map ∧
      (r₁.accepted = true → r₂.accepted = true) := by
  dsimp only [evalTwoStratumBound]
  cases resolveBoundInputs word wide pub proof p with
  | none => exact ⟨rfl, rfl, id⟩
  | some pair =>
    obtain ⟨t, ws⟩ := pair
    have h := evalVProgAlg_hom φ (ws.map A₁.ofConst) p.prog.vops
    rw [List.map_map, show φ.map ∘ A₁.ofConst = A₂.ofConst from funext φ.map_ofConst] at h
    exact ⟨rfl, h⟩

/-- Resolve all words before allocating any mask. An invalid shell returns
an empty tape, a zero cursor and an explicit rejection. -/
@[expose] def evalBoundVeil {R : Type} [DecidableEq R] (word : UInt64 → R)
    (wide : Hash256 → Option R) (C : CommRingModel R) (pads : Nat → R)
    (pub proof : List UInt64) (p : BoundTwoStratumProg R) :
    ShellState × VeilTapeState R :=
  match resolveBoundInputs word wide pub proof p with
  | none => (⟨[], 0, false⟩, { ok := false })
  | some (t, ws) =>
    (⟨t.transcript, t.challenges.size, true⟩, evalVProgVeil C pads ws p.prog.vops)

/-- The dynamic shell and verdict agree in both directions. Freshness is
measured on actual output masks and the counters include each attempted
operation, including assertions after an arithmetic failure. -/
theorem bound_veil_plain_counts {R : Type} [DecidableEq R]
    (word : UInt64 → R) (wide : Hash256 → Option R)
    (C : CommRingModel R) (pads : Nat → R)
    (pub proof : List UInt64) (p : BoundTwoStratumProg R) :
    let v := evalBoundVeil word wide C pads pub proof p
    let plain := evalTwoStratumBound word wide (plainReceiverAlg C) pub proof p
    v.1 = plain.shellOut ∧ v.2.opened C pads = (plain.wireTape, plain.accepted) ∧
      v.2.allocated = List.range v.2.nextPad ∧ v.2.allocated.Nodup ∧
      v.2.counts = (if plain.shellOut.ok then countVProgOps p.prog.vops else ⟨0, 0, 0⟩) := by
  dsimp only [evalBoundVeil, evalTwoStratumBound]
  cases resolveBoundInputs word wide pub proof p with
  | none => exact ⟨rfl, rfl, rfl, List.nodup_nil, rfl⟩
  | some x =>
    obtain ⟨_, ws⟩ := x
    obtain ⟨slots, fresh, _, _, counts, agree⟩ :=
      evalVProgVeil_fresh_pads_and_refine C pads ws p.prog.vops
    refine ⟨rfl, ?_, slots, fresh, counts⟩
    dsimp only
    rw [agree, evalVProgAlg_plain_eq, show (plainReceiverAlg C).ofConst = id from rfl, List.map_id]

@[expose] def openedProductFold {R : Type} (three five : R) : BoundTwoStratumProg R :=
  { prog := ⟨[], [], productFoldVops three five⟩
    sources := [.verifiedMerkleLeaf 0 0,.verifiedMerkleLeaf 0 1,
                .verifiedMerkleLeaf 0 2,.verifiedMerkleLeaf 0 3]
    pubWords := 4, proofWords := 8
    dynShell := [.absorbProofSlice 0 4, .squeezeChallenge256 0x4155524f5241,
                 .verifyMerkle256Dyn 0 0 4 [true]] }

@[expose] def demoBoundU64 : BoundTwoStratumProg UInt64 := openedProductFold 3 5

@[expose] def demoRootWords (leaf : Hash256) : List UInt64 :=
  digestLanes (defaultCompress256 leaf demoSib0)

@[expose] def demoProofWords (leaf : Hash256) : List UInt64 :=
  digestLanes leaf ++ digestLanes demoSib0

@[expose] def runBoundDemo (pub proof : List UInt64) : TwoStratumResult UInt64 :=
  evalTwoStratumBound id (fun _ => none) (plainReceiverAlg u64RingModel) pub proof demoBoundU64

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem shell_bound_rejects_unauthenticated_witness :
    (evalVProg u64RingModel [1,2,2,13] demoVopsU64).2 = true ∧
    (runBoundDemo (demoRootWords ⟨7,11,77,76⟩) (demoProofWords ⟨1,2,2,13⟩)).accepted = false := by
  refine ⟨by decide, ?_⟩
  have bad : verifyMerklePath256 defaultCompress256 ⟨1,2,2,13⟩
      (defaultCompress256 ⟨7,11,77,76⟩ demoSib0) [⟨demoSib0,true⟩] = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    have neq : (defaultCompress256 ⟨1,2,2,13⟩ demoSib0).w0 ≠
        (defaultCompress256 ⟨7,11,77,76⟩ demoSib0).w0 := by decide +kernel
    exact neq (congrArg Hash256.w0 (eq_of_beq h))
  have failed : ∀ t, stepShell (demoRootWords ⟨7,11,77,76⟩) (demoProofWords ⟨1,2,2,13⟩)
      t (.verifyMerkle256Dyn 0 0 4 [true]) = none := by
    intro t
    change ((guard (verifyMerklePath256 defaultCompress256 ⟨1,2,2,13⟩
        (defaultCompress256 ⟨7,11,77,76⟩ demoSib0) [⟨demoSib0,true⟩] = true) : Option Unit)
      >>= fun _ => some {t with leaves := t.leaves.push ⟨1,2,2,13⟩}) = none
    rw [bad]
    rfl
  let pub := demoRootWords ⟨7,11,77,76⟩
  let proof := demoProofWords ⟨1,2,2,13⟩
  have noTrace : demoBoundU64.dynShell.foldlM (stepShell pub proof) {} = none := by
    let initial : List DynShellOp := [.absorbProofSlice 0 4, .squeezeChallenge256 0x4155524f5241]
    change (initial ++ [DynShellOp.verifyMerkle256Dyn 0 0 4 [true]]).foldlM (stepShell pub proof) {} = none
    rw [List.foldlM_append]
    cases initial.foldlM (stepShell pub proof) ({} : ShellEvents) with
    | none => rfl
    | some t =>
      change (stepShell pub proof t (.verifyMerkle256Dyn 0 0 4 [true]) >>= fun u => some u) = none
      rw [show stepShell pub proof t (.verifyMerkle256Dyn 0 0 4 [true]) = none from failed t]
      rfl
  have noInputs : resolveBoundInputs id (fun _ => none) pub proof demoBoundU64 = none := by
    unfold resolveBoundInputs
    simp only [noTrace, Option.bind_eq_bind, Option.bind_none]
    cases (guard ((checkDynShell demoBoundU64 && pub.length == demoBoundU64.pubWords &&
      proof.length == demoBoundU64.proofWords) = true) : Option Unit) <;> rfl
  change (runBoundDemo pub proof).accepted = false
  rw [runBoundDemo, evalTwoStratumBound, noInputs]

end Aurora.Target.ChainPackage
end
