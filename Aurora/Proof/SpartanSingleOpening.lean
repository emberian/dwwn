module
/-
Copyright (c) 2026. Released under the GNU Affero General Public License v3.0.
-/
public import Aurora.Proof.SpartanPortFold
import all Aurora.Proof.VirtualSpartanMosaic

/-!
# A Spartan leaf with one WHIR opening

The post-inner seed commits to the entire inner transcript and its packed
claim. The port slice was already absorbed in the leaf statement. We check
the last product by multiplication, including when its public weight is zero.
-/
set_option autoImplicit false
public section
namespace Aurora.Proof.VirtualSpartanMosaic
open Aurora.Prelude Aurora.Exec Aurora.Exec.FieldsSoA
open Aurora.Exec.Scaled (W limbs)
open Aurora.Proof.MBP Aurora.Proof.MosaicHolography
open Aurora.Proof.JaggedRound (Table Transcript checkProduct point)
open Aurora.Proof.ProvableCircuit
open Aurora.Proof.PresSquares
open Spartan
local notation "F" => gf192RingModel

variable {L : MosaicSubcubeLayout} {n k : Nat}

structure CompactLeafProof where
  outer : List (Words W)
  hats : Words W
  pairs : List (W × W)
  portFold : List (W × W)
  opening : ByteArray
  deriving Inhabited

/-- A separate domain from the scheduled WHIR opening. The width is
length-delimited even across layouts, before the fixed-size field words. -/
@[expose] def foldFrame (z : Fin k → W) (v : W) :=
  JaggedOpening.natWords k ++ mosaicOpeningFrame z v

@[expose] def foldSeed (post : Digest384) (z : Fin k → W) (v : W) :=
  CircuitFS.step post 0x5350415254464f4c (foldFrame z v)

/-- A second frame can follow without a delimiter. Recovering the width
fixes exactly how many limbs to consume. -/
theorem foldFrame_append_inj {j : Nat} (z : Fin k → W) (y : Fin j → W)
    (v w : W) (xs ys : List UInt64)
    (h : foldFrame z v ++ xs = foldFrame y w ++ ys) :
    k = j ∧ v = w ∧ HEq z y ∧ xs = ys := by
  rw [foldFrame,foldFrame,List.append_assoc,List.append_assoc] at h
  obtain ⟨rfl,h⟩ := JaggedOpening.natWords_append_inj _ _ _ _ h
  have len : (mosaicOpeningFrame z v).length = (mosaicOpeningFrame y w).length := by
    simp only [mosaicOpeningFrame,List.length_append,Circuit384.flatMap_limbs_length,
      List.length_cons,List.length_ofFn]
  obtain ⟨frames,rest⟩ := u64_list_append_inj _ _ _ _ len h
  obtain ⟨_,_,values,points⟩ := mosaicOpeningFrame_full_injective default default z y v w
    (congrArg (CircuitFS.words default ++ ·) frames)
  exact ⟨rfl,values,points,rest⟩

theorem foldSeed_binding {j : Nat} (a b : Digest384) (z : Fin k → W) (y : Fin j → W)
    (v w : W) (eq : foldSeed a z v = foldSeed b y w) :
    (a = b ∧ k = j ∧ v = w ∧ HEq z y) ∨
      (CircuitFS.words a ++ foldFrame z v ≠ CircuitFS.words b ++ foldFrame y w ∧
        CircuitFS.step a 0x5350415254464f4c (foldFrame z v) =
          CircuitFS.step b 0x5350415254464f4c (foldFrame y w)) := by
  by_cases h : CircuitFS.words a ++ foldFrame z v = CircuitFS.words b ++ foldFrame y w
  · obtain ⟨rfl, frames⟩ := RootStatement.rootWords_append_inj _ _ _ _ h
    obtain ⟨len,values,points,_⟩ := foldFrame_append_inj z y v w [] []
      (by rw [List.append_nil,List.append_nil,frames])
    exact .inl ⟨rfl,len,values,points⟩
  · exact .inr ⟨h,eq⟩

/-- WHIR takes the field value as an external argument. Carry it in the
first 24 bytes of the opening, followed by precisely one stage stream. -/
@[expose] def packOpening (v : W) (raw : ByteArray) :=
  (wordsLE (limbs v)).toByteArray ++ raw

@[expose] def unpackOpening (bytes : ByteArray) : Option (W × ByteArray) := do
  let ws ← WitnessFree.bytesToWordsLEArray (bytes.extract 0 24)
  let v ← WitnessFree.readGF192At ws 0
  return (v, bytes.extract 24 bytes.size)

theorem unpackOpening_pack (v : W) (raw : ByteArray) :
    unpackOpening (packOpening v raw) = some (v,raw) := by
  have n : 24 = (wordsLE (limbs v)).toByteArray.size := by
    rw [List.size_toByteArray, wordsLE_len]
    rfl
  rw [unpackOpening,packOpening,ByteArray.extract_append_eq_left n,
    ByteArray.extract_append_eq_right n ByteArray.size_append,
    WitnessFree.bytesToWordsLEArray_wordsLE]
  rfl

namespace CompactLeafProof

/-- Reuse the original outer and inner trace. Only the one stage stream
survives in the trace and there is no port proof list to parse. -/
@[expose] def replayHead (raw : CompactLeafProof) (s : LeafStatement L n) (p : LeafPorts)
    (root : Digest384) (opening : ByteArray) : LeafTrace n × Digest384 :=
  let start := s.leafSeed p root
  let tau := Circuit384.separation n start
  let outer := Circuit384.replayRounds (LeafStatement.outerSeed start tau) raw.outer
  let batch := LeafStatement.hatsSeed outer.1 raw.hats
  let seed := LeafStatement.innerSeed batch
  (⟨tau,outer.2,raw.hats,CircuitFS.sample batch,JaggedOpening.replay seed raw.pairs,
    opening,[]⟩, raw.pairs.foldl JaggedOpening.nextRound seed)

theorem replayHead_eq (raw : CompactLeafProof) (s : LeafStatement L n) (p : LeafPorts)
    (root : Digest384) (opening : ByteArray) :
    (raw.replayHead s p root opening).1 =
      s.fsTrace p root ⟨raw.outer,raw.hats,raw.pairs,opening,[]⟩ := rfl

@[expose] def draw (raw : CompactLeafProof) (post : Digest384) (out : VirtualOutput W L n) :=
  let seed := foldSeed post out.pointG out.valueG
  (CircuitFS.sample seed, JaggedOpening.replay seed raw.portFold)

end CompactLeafProof

@[expose] def foldPoints (s : LeafStatement L n) (p : LeafPorts) (out : VirtualOutput W L n) :=
  out.pointG :: portPoints L.ambientVars s.start (portWords p).length

abbrev FoldDraw (L : MosaicSubcubeLayout) (n : Nat) :=
  VirtualOutput W L n → W × Transcript W

/-- The public-coin receiver and deterministic replay share all checks. -/
@[expose] def verifySingleTrace (s : LeafStatement L n) (p : LeafPorts) (root : Digest384)
    (r : LeafTrace n) (draw : FoldDraw L n) (w : W) : Option (HoloStructureClaim W n) :=
  if n ≤ 18 ∧ 0 < L.ambientVars ∧ L.ambientVars ≤ 18 ∧
      s.start + (portWords p).length ≤ 2^L.ambientVars ∧
      check r.tau r.tr r.hats = true ∧ r.inner.length = (s.inner r).N then
    ((s.inner r).run (mix r.hats r.eta) r.inner).bind fun out =>
      let γ := (draw out).1
      let tr := (draw out).2
      if hash256EqB out.holo.vk s.implVk &&
          checkProduct F (horner F γ (out.valueG :: portWords p))
            (foldWeightFast (foldPoints s p out) γ) tr w &&
          verifyMosaicOpening384 r.opening root (point F (m := L.ambientVars) tr) w
      then some out.holo else none
  else none

@[expose] def verifyLeafSingleOpening384 (s : LeafStatement L n) (p : LeafPorts)
    (root : Digest384) (raw : CompactLeafProof) : Option (HoloStructureClaim W n) :=
  (unpackOpening raw.opening).bind fun vw =>
    let (r,post) := raw.replayHead s p root vw.2
    verifySingleTrace s p root r (raw.draw post) vw.1

@[expose] def proveLeafSingleOpening384 (s : LeafStatement L n) (p : LeafPorts)
    (M : Matrix W n) (tables : Tables W) (salts : Scaled384.SaltSource) : CompactLeafProof :=
  let G := packMosaicTable F L tables
  let r := s.sendOuter p (commitMosaic384 G (salts 0)) (s.columns M tables)
  let i := s.sendLeaf M tables r
  let post := i.pairs.foldl JaggedOpening.nextRound r.seed
  let seed := foldSeed post i.z (mle F G i.z)
  let ms := sendFold G i.z s.start (portWords p).length seed
  let z := point F (m := L.ambientVars) (JaggedOpening.replay seed ms)
  ⟨r.ms,r.hats,i.pairs,ms,packOpening (mle F G z) (proveMosaicOpening384 G salts z)⟩

/-- No additional nondegeneracy premise is needed for the port fold. -/
theorem verifyLeafSingleOpening384_complete (s : LeafStatement L n) (p : LeafPorts)
    (M : Matrix W n) (tables : Tables W) (salts : Scaled384.SaltSource)
    (hn : n ≤ 18) (lo : 0 < L.ambientVars) (hi : L.ambientVars ≤ 18)
    (sat : LocalSpartanSat s M p tables)
    (nz : s.Nondegenerate p M tables (commitMosaic384 (packMosaicTable F L tables) (salts 0))) :
    let root := commitMosaic384 (packMosaicTable F L tables) (salts 0)
    ∃ c, verifyLeafSingleOpening384 s p root (proveLeafSingleOpening384 s p M tables salts) =
      some c ∧ c.vk = s.implVk ∧ c.Holds F M := by
  intro root
  let G := packMosaicTable F L tables
  let r := s.sendOuter p root (s.columns M tables)
  let d := combine s.segA s.segB s.segC r.eta
  let α := atPoint F (m := n) r.tr
  let i := s.sendLeaf M tables r
  obtain ⟨len,played,hats⟩ := s.sendOuter_spec p root (s.columns M tables)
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
  let post := i.pairs.foldl JaggedOpening.nextRound r.seed
  let seed := foldSeed post i.z (mle F G i.z)
  let γ := CircuitFS.sample seed
  let zs := i.z :: portPoints L.ambientVars s.start (portWords p).length
  let ms := sendFold G i.z s.start (portWords p).length seed
  let tr := JaggedOpening.replay seed ms
  let z := point F (m := L.ambientVars) tr
  let opening := proveMosaicOpening384 G salts z
  have folded : checkProduct F (horner F γ (mle F G i.z :: portWords p))
      (foldWeightFast zs γ) tr (mle F G z) = true := by
    have values : zs.map (mle F G) = mle F G i.z :: portWords p :=
      congrArg (mle F G i.z :: ·) ((portPoints_read G s.start _).mpr sat.2.2)
    rw [← values, ← foldWeight_sum]
    simp only [z,tr,ms,sendFold_eq _ _ _ _ _ sat.2.1]
    exact decide_eq_true (replay_product G (foldWeight zs γ) _ (foldWeight_eval zs γ) seed)
  refine ⟨c,?_,key,holds⟩
  rw [proveLeafSingleOpening384,verifyLeafSingleOpening384]
  dsimp only
  rw [unpackOpening_pack,Option.bind_some]
  let inner := JaggedOpening.replay r.seed i.pairs
  change verifySingleTrace s p root ⟨r.tau,r.tr,r.hats,r.eta,inner,opening,[]⟩
    _ (mle F G z) = _
  rw [verifySingleTrace,ite_eq_left ⟨hn,lo,hi,sat.2.1,outer,size⟩]
  change ((reduceVirtualToMosaicAndHolo F d α).run (mix r.hats r.eta) inner).bind _ = _
  erw [run,Option.bind_some]
  exact ite_eq_left (Bool.and_eq_true_iff.mpr
    ⟨Bool.and_eq_true_iff.mpr ⟨(hash256EqB_eq_true_iff _ _).mpr key,folded⟩,
      verifyMosaicOpening384_complete G salts z lo hi⟩)

/-- The first disjunct only charges the old leaf event when a row is
false. A false port on an otherwise correct witness needs only the fold. -/
@[expose] def SingleBad (s : LeafStatement L n) (p : LeafPorts) (M : Matrix W n)
    (tables : Tables W) (r : LeafTrace n) (draw : FoldDraw L n) : Prop :=
  ((¬ rows (derived F s.segA tables M) (derived F s.segB tables M)
    (derived F s.segC tables M)) ∧ leafBad s tables M r) ∨
  ∃ out, (s.inner r).run (mix r.hats r.eta) r.inner = some out ∧
    FoldBad (packMosaicTable F L tables) (foldPoints s p out) (out.valueG :: portWords p)
      (draw out).1 (draw out).2

/-- One authenticated terminal evaluation. The Boolean distinguishes the
two failure modes of the same scheduled opening. -/
@[expose] def SingleOpeningEvent (s : LeafStatement L n) (r : LeafTrace n)
    (draw : FoldDraw L n) (w : W) (tables : Tables W) (salt : Nat → Digest384)
    (decode : Scaled384.Decoder) (decodeSalt : Nat → Digest384 → Nat → Digest384) : Prop :=
  ∃ out, (s.inner r).run (mix r.hats r.eta) r.inner = some out ∧
    ∃ collision, MosaicOpeningEvent collision r.opening (packMosaicTable F L tables) salt
      (point F (draw out).2) w decode decodeSalt

theorem verifySingleTrace_sound (s : LeafStatement L n) (p : LeafPorts)
    (r : LeafTrace n) (draw : FoldDraw L n) (w : W)
    (M : Matrix W n) (tables : Tables W) (salt : Nat → Digest384)
    (decode : Scaled384.Decoder) (decodeSalt : Nat → Digest384 → Nat → Digest384)
    (c : HoloStructureClaim W n)
    (ok : verifySingleTrace s p (commitMosaic384 (packMosaicTable F L tables) salt)
      r draw w = some c) (holds : c.Holds F M) :
    LocalSpartanSat s M p tables ∨ SingleBad s p M tables r draw ∨
      SingleOpeningEvent s r draw w tables salt decode decodeSalt := by
  rw [verifySingleTrace] at ok
  split at ok
  · rename_i h
    obtain ⟨_,_,_,fit,checked,len⟩ := h
    obtain ⟨out,ran,ok⟩ := Option.bind_eq_some_iff.mp ok
    dsimp only at ok
    split at ok
    · rename_i passed
      cases ok
      simp only [Bool.and_eq_true,hash256EqB_eq_true_iff] at passed
      obtain ⟨⟨key,folded⟩,opened⟩ := passed
      let G := packMosaicTable F L tables
      rcases verifyMosaicOpening384_sound _ G salt _ w decode decodeSalt opened with
        exactW | ev | ev
      · rw [exactW] at folded
        rcases fold_back G _ _ _ _ folded with all | bad
        · rw [foldPoints,List.map_cons,List.cons.injEq,portPoints_read] at all
          have ports : PortsBound L s.start p tables := ⟨fit,all.2⟩
          by_cases rowsOk : rows (derived F s.segA tables M) (derived F s.segB tables M)
              (derived F s.segC tables M)
          · exact .inl ⟨rowsOk,ports⟩
          exact .inr (.inl (.inl ⟨rowsOk,(s.back r tables M out checked len ran key holds
            all.1).resolve_left rowsOk⟩))
        · exact .inr (.inl (.inr ⟨out,ran,bad⟩))
      · exact .inr (.inr ⟨out,ran,false,ev⟩)
      · exact .inr (.inr ⟨out,ran,true,ev⟩)
    · contradiction
  · contradiction

theorem verifyLeafSingleOpening384_sound (s : LeafStatement L n) (p : LeafPorts)
    (raw : CompactLeafProof) (M : Matrix W n) (tables : Tables W) (salt : Nat → Digest384)
    (decode : Scaled384.Decoder) (decodeSalt : Nat → Digest384 → Nat → Digest384)
    (c : HoloStructureClaim W n)
    (ok : verifyLeafSingleOpening384 s p (commitMosaic384 (packMosaicTable F L tables) salt)
      raw = some c) (holds : c.Holds F M) :
    LocalSpartanSat s M p tables ∨
      ∃ vw, unpackOpening raw.opening = some vw ∧
        let head := raw.replayHead s p (commitMosaic384 (packMosaicTable F L tables) salt) vw.2
        let draw := raw.draw head.2
        SingleBad s p M tables head.1 draw ∨
          SingleOpeningEvent s head.1 draw vw.1 tables salt decode decodeSalt := by
  obtain ⟨vw,h,accepted⟩ := Option.bind_eq_some_iff.mp ok
  exact (verifySingleTrace_sound s p _ _ _ M tables salt decode decodeSalt c accepted holds).imp
    id (fun bad => ⟨vw,h,bad⟩)

/-! ## Independent public coins -/

abbrev SingleTape := LeafTape × W × List W

/-- Allow the sender to see the entire old transcript and γ, and only
completed rounds of the fold. The opening and its value can depend on all coins. -/
structure SingleSender (n : Nat) where
  head : LeafStrategy n
  fold : LeafTape → W → Transcript W → W × W
  finalValue : SingleTape → W
  opening : SingleTape → ByteArray

@[expose] def SingleSender.headTrace (a : SingleSender n) (t : SingleTape) :=
  { playLeaf a.head t.1 with opening := a.opening t, ports := [] }

@[expose] def SingleSender.foldTrace (a : SingleSender n) (t : SingleTape) : FoldDraw L n :=
  fun _ => (t.2.1,play (a.fold t.1 t.2.1) t.2.2)

@[expose] def singleDraws (pool : List W) (n k : Nat) :=
  drawPairs (draws pool n k) (foldDraws pool k)

@[expose] def singleCharge (n k m : Nat) :=
  (4*n + 2 + 2*(n + k + (n+n))) + (m + 2*k)

private theorem length_points (i m : Nat) : (portPoints k i m).length = m := by
  induction m generalizing i with
  | zero => rfl
  | succ m ih => rw [portPoints,List.length_cons,ih]

theorem singleBad_bound (s : LeafStatement L n) (p : LeafPorts) (M : Matrix W n)
    (tables : Tables W) (a : SingleSender n) (pool : List W) (nd : pool.Nodup)
    (test : SingleTape → Bool)
    (covers : ∀ t ∈ singleDraws pool n L.ambientVars, test t = true →
      SingleBad s p M tables (a.headTrace t) (a.foldTrace t)) :
    let d := singleDraws pool n L.ambientVars
    (d.filter test).length * pool.length ≤
      singleCharge n L.ambientVars (portWords p).length * d.length := by
  intro d
  classical
  let wrong := ¬ rows (derived F s.segA tables M) (derived F s.segB tables M)
    (derived F s.segC tables M)
  let first := fun t => decide (wrong ∧ leafBad s tables M (playLeaf a.head t))
  unfold singleCharge
  refine drawPairs_bound _ _ first _ _ _ _ ?_ ?_
  · by_cases h : wrong
    · exact leafBad_bound s tables M h a.head pool nd first
        (fun _ _ yes => (of_decide_eq_true yes).2)
    rw [List.filter_eq_nil_iff.mpr (fun _ _ yes => h (of_decide_eq_true yes).1),
      List.length_nil,Nat.zero_mul]
    exact Nat.zero_le _
  intro t mem clean
  let r := playLeaf a.head t
  have bad : ∀ u ∈ foldDraws pool L.ambientVars, test (t,u) = true →
      ∃ out, (s.inner r).run (mix r.hats r.eta) r.inner = some out ∧
        FoldBad (packMosaicTable F L tables) (foldPoints s p out) (out.valueG :: portWords p)
          u.1 (play (a.fold t u.1) u.2) := by
    intro u hu yes
    exact (covers (t,u) (mem_drawPairs.mpr ⟨mem,hu⟩) yes).resolve_left
      (of_decide_eq_false clean)
  cases run : (s.inner r).run (mix r.hats r.eta) r.inner with
  | none =>
    rw [List.filter_eq_nil_iff.mpr ?_,List.length_nil,Nat.zero_mul]
    · exact Nat.zero_le _
    intro u hu yes
    obtain ⟨out,ran,_⟩ := bad u hu yes
    rw [run] at ran
    contradiction
  | some out =>
    refine foldBad_bound (packMosaicTable F L tables) (foldPoints s p out)
      (out.valueG :: portWords p) (by rw [foldPoints,List.length_cons,length_points,
        List.length_cons]) (a.fold t) pool nd _ ?_
    intro u hu yes
    obtain ⟨other,ran,ev⟩ := bad u hu yes
    rw [run] at ran
    cases ran
    exact ev

/-- Any subset of accepting public-coin tapes for a false statement with
the matrix claim settled and without a WHIR event satisfies this bound. -/
theorem verifyLeafSingleOpening384_finite_pool_bound (s : LeafStatement L n) (p : LeafPorts)
    (M : Matrix W n) (tables : Tables W) (salt : Nat → Digest384)
    (decode : Scaled384.Decoder) (decodeSalt : Nat → Digest384 → Nat → Digest384)
    (wrong : ¬ LocalSpartanSat s M p tables) (a : SingleSender n)
    (pool : List W) (nd : pool.Nodup) (test : SingleTape → Bool)
    (covers : ∀ t ∈ singleDraws pool n L.ambientVars, test t = true →
      ∃ c, verifySingleTrace s p (commitMosaic384 (packMosaicTable F L tables) salt)
          (a.headTrace t) (a.foldTrace t) (a.finalValue t) = some c ∧ c.Holds F M ∧
        ¬ SingleOpeningEvent s (a.headTrace t) (a.foldTrace t) (a.finalValue t)
          tables salt decode decodeSalt) :
    let d := singleDraws pool n L.ambientVars
    (d.filter test).length * pool.length ≤
      singleCharge n L.ambientVars (portWords p).length * d.length := by
  refine singleBad_bound s p M tables a pool nd test ?_
  intro t ht yes
  obtain ⟨c,ok,holds,no⟩ := covers t ht yes
  exact ((verifySingleTrace_sound s p _ _ _ M tables salt decode decodeSalt c ok holds).resolve_left
    wrong).resolve_right no

/-! ## Leaf wire sizes

For a fixed statement the three round counts and the number of ports are
known. The terminal opening consumes the remaining bytes. Only the old
per-port openings need individual length prefixes.
-/

@[expose] def leafHeader (outer : List (Words W)) (hats : Words W) (pairs : List (W × W)) :=
  (wordsLE (outer.flatMap Circuit384.tripleWords ++ Circuit384.tripleWords hats ++
    pairs.flatMap Circuit384.Wire.pairWords)).toByteArray

@[expose] def LeafProof.wire (r : LeafProof) : ByteArray :=
  let head := leafHeader r.outer r.hats r.pairs
  (r.ports.foldl (fun acc bytes =>
    acc ++ (wordsLE (JaggedOpening.natWords bytes.size)).toByteArray ++ bytes) head) ++ r.opening

@[expose] def CompactLeafProof.wire (r : CompactLeafProof) : ByteArray :=
  leafHeader r.outer r.hats r.pairs ++
    (wordsLE (r.portFold.flatMap Circuit384.Wire.pairWords)).toByteArray ++ r.opening

end Aurora.Proof.VirtualSpartanMosaic
end
