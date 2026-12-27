module
/-
Copyright (c) 2026. Released under the GNU Affero General Public License v3.0.
-/
public import Aurora.Proof.SpartanLeafCount
public import Aurora.Proof.SpartanPorts
public import Aurora.Proof.SpartanTranscript

/-!
# A local rank-one proof with one deferred matrix claim

The same receiver consumes an interactive public-coin trace or a deterministic
replay. The prover commits once. The public coordinates and the terminal
packed evaluation all open that commitment. The verifier does not read the
matrix or witness. The tree settles the emitted matrix claim.
-/
set_option autoImplicit false
public section
namespace Aurora.Proof.VirtualSpartanMosaic
open Aurora.Prelude Aurora.Exec Aurora.Proof.MBP
open Aurora.Exec.Scaled (W)
open Aurora.Exec.Circuit384 (gf192_cancel)
open Aurora.Exec.FieldsSoA (gf192RingModel)
open Aurora.Proof.ProvableCircuit Aurora.Proof.MosaicHolography
open Spartan
local notation "F" => gf192RingModel

variable {L : MosaicSubcubeLayout} {n : Nat}

@[expose] def Spartan.LocalSpartanSat (s : LeafStatement L n) (M : Matrix W n)
    (p : LeafPorts) (tables : Tables W) : Prop :=
  rows (derived F s.segA tables M) (derived F s.segB tables M) (derived F s.segC tables M) ∧
  PortsBound L s.start p tables

@[expose] def LeafStatement.batched (s : LeafStatement L n) (r : LeafTrace n) :=
  combine s.segA s.segB s.segC r.eta

@[expose] def LeafStatement.inner (s : LeafStatement L n) (r : LeafTrace n) :=
  reduceVirtualToMosaicAndHolo F (s.batched r) (atPoint F r.tr)

@[expose] def verifyLeafMosaic384 (s : LeafStatement L n) (p : LeafPorts) (root : Digest384)
    (r : LeafTrace n) : Option (HoloStructureClaim W n) :=
  if n ≤ 18 ∧ 0 < L.ambientVars ∧ L.ambientVars ≤ 18 ∧
      check r.tau r.tr r.hats = true ∧ r.inner.length = (s.inner r).N then
    ((s.inner r).run (mix r.hats r.eta) r.inner).bind fun out =>
      if hash256EqB out.holo.vk s.implVk && verifyPorts L.ambientVars s.start p root r.ports &&
          verifyMosaicOpening384 r.opening root out.pointG out.valueG then some out.holo
      else none
  else none

theorem verifyLeafMosaic384_replay (s : LeafStatement L n) (p : LeafPorts) (root : Digest384)
    (r : LeafTrace n) (c : HoloStructureClaim W n) (ok : verifyLeafMosaic384 s p root r = some c) :
    c.vk = s.implVk ∧ check r.tau r.tr r.hats = true ∧ r.inner.length = (s.inner r).N ∧
    verifyPorts L.ambientVars s.start p root r.ports = true ∧
    ∃ out, (s.inner r).run (mix r.hats r.eta) r.inner = some out ∧ out.holo = c ∧
      verifyMosaicOpening384 r.opening root out.pointG out.valueG = true := by
  unfold verifyLeafMosaic384 at ok
  split at ok
  · rename_i h
    obtain ⟨out,ran,ok⟩ := Option.bind_eq_some_iff.mp ok
    split at ok
    · rename_i good
      cases ok
      simp only [Bool.and_eq_true,hash256EqB_eq_true_iff] at good
      exact ⟨good.1.1,h.2.2.2.1,h.2.2.2.2,good.1.2,out,ran,rfl,good.2⟩
    · contradiction
  · contradiction

/-- Conditional only on the two terminal evaluations. In particular, truth
of a single linear combination is not used as truth of its three terms. -/
theorem LeafStatement.back (s : LeafStatement L n) (r : LeafTrace n)
    (tables : Tables W) (M : Matrix W n) (out : VirtualOutput W L n)
    (ok : check r.tau r.tr r.hats = true) (len : r.inner.length = (s.inner r).N)
    (ran : (s.inner r).run (mix r.hats r.eta) r.inner = some out)
    (key : out.holo.vk = s.implVk) (holds : out.holo.Holds F M)
    (exactG : mle F (packMosaicTable F L tables) out.pointG = out.valueG) :
    rows (derived F s.segA tables M) (derived F s.segB tables M) (derived F s.segC tables M) ∨
      leafBad s tables M r := by
  let α := atPoint F (m := n) r.tr
  let v := evalTriple s.segA s.segB s.segC tables M α
  by_cases hv : v = r.hats
  · exact (check_sound _ _ _ r.tau r.tr r.hats ok hv.symm).imp id (fun h => .inl h)
  right
  by_cases clean : NoRbrRoundFlip
      ((virtualSpartan_rbrGhost F gf192_cancel (s.batched r) α tables M).Live
        (mix r.hats r.eta)) r.inner
  · have eq := reduceVirtual_sound F gf192_cancel (s.batched r) α tables M (mix r.hats r.eta)
      r.inner out len ran exactG key holds clean
    rw [batched,mle_combine] at eq
    exact .inr (.inl ⟨hv,eq⟩)
  · exact .inr (.inr clean)

/-- WHIR failures remain separate from public-coin polynomial errors. -/
@[expose] def LeafMosaicEvent (s : LeafStatement L n) (p : LeafPorts) (r : LeafTrace n)
    (M : Matrix W n) (tables : Tables W) (salt : Nat → Digest384) (decode : Scaled384.Decoder)
    (decodeSalt : Nat → Digest384 → Nat → Digest384) : Prop :=
  let G := packMosaicTable F L tables
  leafBad s tables M r ∨ PortEvent L s.start p tables salt decode decodeSalt r.ports ∨
    ∃ out, (s.inner r).run (mix r.hats r.eta) r.inner = some out ∧
      (MosaicOpeningEvent false r.opening G salt out.pointG out.valueG decode decodeSalt ∨
        MosaicOpeningEvent true r.opening G salt out.pointG out.valueG decode decodeSalt)

theorem verifyLeafMosaic384_sound (s : LeafStatement L n) (p : LeafPorts) (r : LeafTrace n)
    (M : Matrix W n) (tables : Tables W) (salt : Nat → Digest384) (decode : Scaled384.Decoder)
    (decodeSalt : Nat → Digest384 → Nat → Digest384) (c : HoloStructureClaim W n)
    (ok : verifyLeafMosaic384 s p (commitMosaic384 (packMosaicTable F L tables) salt) r = some c)
    (holds : c.Holds F M) :
    LocalSpartanSat s M p tables ∨ LeafMosaicEvent s p r M tables salt decode decodeSalt := by
  obtain ⟨key,checked,len,ports,out,ran,rfl,opened⟩ := verifyLeafMosaic384_replay s p _ r c ok
  rcases verifyPorts_sound L s.start p tables salt decode decodeSalt _ ports with hp | failure
  · rcases verifyMosaicOpening384_sound _ _ salt _ _ decode decodeSalt opened with eq | event
    · exact (s.back r tables M out checked len ran key holds eq.symm).imp
        (fun good => ⟨good,hp⟩) (fun bad => .inl bad)
    · exact .inr (.inr (.inr ⟨out,ran,event⟩))
  · exact .inr (.inr (.inl failure))

@[expose] def LeafStatement.columns (s : LeafStatement L n) (M : Matrix W n) (tables : Tables W) :=
  cols (derived F s.segA tables M) (derived F s.segB tables M) (derived F s.segC tables M)

@[expose] def LeafStatement.sendLeaf (s : LeafStatement L n) (M : Matrix W n)
    (tables : Tables W) (r : OuterMessages n) : RootMessages L n :=
  sendInner (combine s.segA s.segB s.segC r.eta) (atPoint F r.tr) tables M (mle2 F M) r.seed

@[expose] def proveLeafMosaic384 (s : LeafStatement L n) (p : LeafPorts)
    (M : Matrix W n) (tables : Tables W) (salts : Scaled384.SaltSource) : LeafProof :=
  let G := packMosaicTable F L tables
  let r := s.sendOuter p (commitMosaic384 G (salts 0)) (s.columns M tables)
  let i := s.sendLeaf M tables r
  ⟨r.ms, r.hats, i.pairs, proveMosaicOpening384 G salts i.z, provePorts s.start p G salts⟩

@[expose] def LeafStatement.Nondegenerate (s : LeafStatement L n) (p : LeafPorts)
    (M : Matrix W n) (tables : Tables W) (root : Digest384) : Prop :=
  let r := s.sendOuter p root (s.columns M tables)
  (s.sendLeaf M tables r).Nondegenerate (combine s.segA s.segB s.segC r.eta)

theorem verifyLeafMosaic384_complete (s : LeafStatement L n) (p : LeafPorts)
    (M : Matrix W n) (tables : Tables W) (salts : Scaled384.SaltSource)
    (hn : n ≤ 18) (lo : 0 < L.ambientVars) (hi : L.ambientVars ≤ 18)
    (sat : LocalSpartanSat s M p tables)
    (nz : s.Nondegenerate p M tables (commitMosaic384 (packMosaicTable F L tables) (salts 0))) :
    let root := commitMosaic384 (packMosaicTable F L tables) (salts 0)
    ∃ c, verifyLeafMosaic384 s p root (s.fsTrace p root (proveLeafMosaic384 s p M tables salts)) =
      some c ∧ c.vk = s.implVk ∧ c.Holds F M := by
  intro root
  let G := packMosaicTable F L tables
  let f := s.columns M tables
  let r := s.sendOuter p root f
  let d := combine s.segA s.segB s.segC r.eta
  let α := atPoint F (m := n) r.tr
  let i := s.sendLeaf M tables r
  obtain ⟨len,played,hats⟩ := s.sendOuter_spec p root f
  have outer : check r.tau r.tr r.hats = true := by
    have good := check_complete _ _ _ r.tau sat.1 (r.tr.map Prod.snd) len
    dsimp only at good
    erw [played, ← hats] at good
    exact good
  have eq : mix r.hats r.eta = mle F (derived F d tables M) α := by
    rw [hats,mle_combine]
    rfl
  obtain ⟨size,c,key,holds,run⟩ := sendInner_spec d α (mix r.hats r.eta) tables M
    (mle2 F M) r.seed (fun _ _ => rfl) eq
  have weights : (sendInner d α tables M (mle2 F M) r.seed).Nondegenerate d := nz
  rw [ite_eq_left weights] at run
  have ports := verifyPorts_complete L s.start p tables salts lo hi sat.2
  have opened := verifyMosaicOpening384_complete G salts i.z lo hi
  refine ⟨c,?_,key,holds⟩
  let tr := JaggedOpening.replay r.seed i.pairs
  change verifyLeafMosaic384 s p root
    ⟨r.tau,r.tr,r.hats,r.eta,tr,proveMosaicOpening384 G salts i.z,provePorts s.start p G salts⟩ = _
  rw [verifyLeafMosaic384,ite_eq_left ⟨hn,lo,hi,outer,size⟩]
  change ((reduceVirtualToMosaicAndHolo F d α).run (mix r.hats r.eta) tr).bind _ = _
  erw [run,Option.bind_some]
  exact ite_eq_left (Bool.and_eq_true_iff.mpr
    ⟨Bool.and_eq_true_iff.mpr ⟨(hash256EqB_eq_true_iff _ _).mpr key,ports⟩,opened⟩)

end Aurora.Proof.VirtualSpartanMosaic
end
