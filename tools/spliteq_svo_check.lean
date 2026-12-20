/- SPDX-License-Identifier: AGPL-3.0-only
Run with lake env lean --run tools/spliteq_svo_check.lean after building Aurora.Proof.SableMoeBlock and Aurora.Exec.KeccakDuplexMerkle.DuplexSponge.
Add m and seed arguments to compare both provers and print the linear transcript
in the same format as the independent Python oracle and C99 benchmark.
-/
import Aurora.Exec.StreamingSvoProver
import Aurora.Proof.SableMoeBlock
import Aurora.Exec.KeccakDuplexMerkle.DuplexSponge

namespace HybridFixture

open Aurora.Prelude Aurora.Core.Syntax Aurora.Proof.SableMoeBlock
open Aurora.Proof.MBP Aurora.Proof.JaggedRound Aurora.Proof.JaggedLayout
open Aurora.Proof.ProvableCircuit Aurora.Proof.OcpMxfp4AndTopK
open Aurora.Exec.KeccakDuplexMerkle Aurora.Exec.StreamingSvoProver
open Aurora.Proof.QromDuplex

open Aurora.Proof.SplitEqSvoSumcheck
/- A two-head, single-KV group and a recurrent decode share the same
projection and fractional proof paths. The evaluation oracles below are
ideal. The deterministic pads and small matrices are test vectors only. -/
local notation "F" => Fp61.ringModel
def H : LogUpPerm := keccakPerm25
def addr (n : UInt64) : Digest384 := ⟨n,0,0,0,0,0⟩
def z : MxLayer := ⟨addr 0,0,0⟩
def one : MxLayer := ⟨addr 1,0,0⟩
def expert : GatedExpert := ⟨z,z,z,0⟩
def group : KeyGroup 1 := ⟨z,z,fun _ => 1, List.replicate 3 (fun _ => 0,fun _ => 0), some ⟨#[1],#[true],some 0⟩, [⟨z,z,fun _ => 1⟩,⟨z,z,fun _ => 1⟩]⟩
def spec : HybridSpec 2 1 1 1 :=
  ⟨8,1,fun _ => 1,fun _ => 1,0,fun _ => 0,fun _ => 0,0,[group],one,
   z,1,fun _ => expert,expert,z⟩

def cell (k : Nat) {n : Nat} (i : Fin n) := if i.val = 0 then Fp61.ofNat k else Fp61.zero
def t : DeltaInput 2 := ⟨cell 1,cell 2,cell 7,Fp61.one,Fp61.one⟩
def prior : DeltaState 2 := fun i j => Fp61.mul (cell 1 i) (cell 1 j)
def inp : Channels 2 := fun _ => 3
def pads : FieldVec 2 := fun _ => Fp61.ofNat 19
def ts : List SableTaggedRow :=
  [⟨1,0,0,0,0,0,0⟩,⟨2,0,1,0,0,0,0⟩,⟨3,0,1,0,0,0,0⟩,⟨4,0,16384,0,0,0,0⟩]
def model : HybridModel :=
  ⟨fun root => if root = one.root then #[unitBlock 128] else #[uniformBlock 0 127], ts⟩
def inv (x : Fp61) : Fp61 :=
  ((List.range 61).foldl (fun p i =>
    (if (fp61Mod - 2).testBit i then Fp61.mul p.1 p.2 else p.1, Fp61.mul p.2 p.2))
      (Fp61.one,x)).1
def asRows {n : Nat} (xs : List SableTaggedRow) : Table SableTaggedRow n :=
  HybridProof.queryTable n (HybridProof.queryWords xs)
def multiplicities (qs : List SableTaggedRow) :=
  let padded := LogUp.flatten (asRows (n := circuitDepth qs.length) qs)
  ts.map fun r => Fp61.ofNat (padded.count r)

def domain (s : LogUpStatement) (qs : List SableTaggedRow)
    (table : Bool) (n : Nat) : LogUpDomain n :=
  let state := LogUp.initial H s
  let β := LogUp.sample state false
  let γ := LogUp.sample state true
  let rows : Table SableTaggedRow n := asRows (if table then ts else qs)
  let mult := multiplicities qs
  let numer : Table Fp61 n := fun i =>
    if table then mult.getD (cubeIndex i) Fp61.zero else Fp61.one
  ⟨rows,numer,fun i => Fp61.mul (numer i) (inv ((F).ringSub γ ((rows i).pack β)))⟩

def messages : {n : Nat} → Table Fp61 n → Table Fp61 n →
    WordDuplexState → List (Fp61 × Fp61)
  | 0, _, _, _ => []
  | n+1, f, g, st =>
    let x := honestRound F f g
    let st' := LogUp.frame H st 0x4c4f47555004 (Fp61.encodeWords x.1 ++ Fp61.encodeWords x.2)
    let c := LogUp.sample st' false
    x :: messages (n := n) (bindFirst F f c) (bindFirst F g c) st'

def send (s : LogUpStatement) (qs : List SableTaggedRow)
    (p : LogUpProof) (table : Bool) : List (Fp61 × Fp61) :=
  let n := if table then s.tableBits else s.queryBits
  let d := domain s qs table n
  let v := LogUp.initial H s
  let st := LogUp.frame H v 0x4c4f47555002
    (LogUp.lanes p.queryQuot ++ LogUp.lanes p.tableQuot ++ [if table then 1 else 0])
  let t' := LogUp.draw H n st
  messages (LogUp.scaled d (tauPoint F t'.1))
    (LogUp.denom d (LogUp.sample v false) (LogUp.sample v true)) t'.2

def quotRoot (s : LogUpStatement) (qs : List SableTaggedRow) (table : Bool) : Digest384 :=
  let n := if table then s.tableBits else s.queryBits
  let d := domain s qs table n
  HybridProof.digest H (if table then 0x61 else 0x60)
    ((List.range (2^n)).flatMap fun j => Fp61.encodeWords (d.quotient (fun i => j.testBit i.val)))

def fractions (s : LogUpStatement) (qs : List SableTaggedRow) : LogUpProof :=
  let p : LogUpProof := ⟨quotRoot s qs false,quotRoot s qs true,[],[]⟩
  ⟨p.queryQuot,p.tableQuot,send s qs p false,send s qs p true⟩

def oracle (s : LogUpStatement) (qs : List SableTaggedRow) (p : LogUpProof) : LogUpOracle :=
  { total := fun root n => cubeSum1 F (domain s qs (decide (root = p.tableQuot)) n).quotient
    scalar := fun {n} _ τ => mle F (domain s qs true n).numer τ
    weighted := fun {n} root τ r =>
      mle F (LogUp.scaled (domain s qs (decide (root = p.tableQuot)) n) τ) r
    denominator := fun {n} root β γ r =>
      mle F (LogUp.denom (domain s qs (decide (root = s.tableRoot)) n) β γ) r }

def openings (s : LogUpStatement) (qs : List SableTaggedRow) (p : LogUpProof) : HybridOpenings :=
  { weight := fun root cs => some (if root = one.root then fullEq Word.model cs 0 else Word.ofField Fp61.zero)
    lookup := oracle s qs p
    pad := fun _ v => rowDot F (fun _ => Fp61.ofNat 19) v
    previous := fun _ u v => deltaEval (fun i j => Fp61.mul (cell 1 i) (cell 1 j)) u v
    successor := fun _ u v => deltaEval (fun i j => Fp61.mul (cell 11 i) (cell 1 j)) u v }

def run (recurrent : Bool) :=
  let s : HybridStatement 2 1 1 1 :=
    ⟨spec,addr (if recurrent then 5 else 6),
     HybridProof.digest H 0x62 (HybridProof.queryWords ts),2,if recurrent then some t else none⟩
  let out := (evalSableHybridBlock s model prior inp).2
  let y := if recurrent then (deltaStep prior t).2 else fun _ => Fp61.zero
  let claims : HybridSource := ⟨fun _ _ root _ i => if root = one.root ∧ i.val = 0 then y 0 else Fp61.zero,
    fun tag _ => if tag = 4 then 16384 else if tag = 1 then 0 else 1⟩
  let rs := s.run claims inp y
  let qs := rs.reads
  let p : HybridProof 2 :=
    ⟨claims,fun _ => [], HybridProof.digest H 0x63 ((multiplicities qs).flatMap Fp61.encodeWords),
     ⟨addr 7,addr 8,[],[]⟩,addr 9, maskResidual pads (deltaResidual prior t).delta,y⟩
  let stmt := p.statement H s qs
  let f := fractions stmt qs
  let st := LogUp.initial H stmt
  let mkMx := fun (d : ProjectionDemand) =>
    let r := circuitDepth d.rows + circuitDepth d.cols
    (List.range r).foldl (fun (ms : MxLinearProof) _ =>
      let prev := {p with projection := fun _ => ms}
      let coins := prev.tape H st d
      (proveMxLinear (model.weights d.root) d.x coins.1
        (coins.2 ++ List.replicate (r-ms.length) Fp61.zero) 2).take (ms.length+1)) []
  let key := fun (z : ProjectionDemand) => (z.root, z.rows, z.cols, List.ofFn z.x)
  let prepared := rs.products.map (fun z => (key z, mkMx z))
  let proof := {p with fractions := f, projection := fun z =>
    (prepared.find? (fun a => decide (a.1 = key z))).map Prod.snd |>.getD []}
  let o := openings stmt qs f
  let check := fun (o' : HybridOpenings) (p' : HybridProof 2) (z' : Channels 2) =>
    verifySuccinctSableHybridBlock H o' s inp z' p'
  let badF := { f with queryMsgs := f.queryMsgs.map fun z => (Fp61.add z.1 Fp61.one,z.2) }
  (List.ofFn out,qs.length,rs.products.length,f.queryMsgs.length,f.tableMsgs.length,
    [check o proof out,
     check o proof (fun i => out i + 1),
     check o {proof with fractions := badF} out,
     check {o with weight := fun root _ => some (Word.ofField (if root = one.root then Fp61.zero else Fp61.one))} proof out,
     check {o with weight := fun _ _ => none} proof out,
     check o {proof with multRoot := addr 33} out,
     check o {proof with projection := fun _ => []} out] ++
    (if recurrent then
      [check {o with pad := fun _ _ => Fp61.zero} proof out,
       check {o with successor := fun _ _ _ => Fp61.zero} proof out,
       check o {proof with maskedDelta := fun _ => Fp61.zero} out,
       check o {proof with readout := fun _ => Fp61.zero} out] else []))

def checkBranches : IO Unit := do
  for recurrent in [true, false] do
    let (out, reads, products, q, t, results) := run recurrent
    let expected := if recurrent then ([14,3],4,9,2,2) else ([3,3],14,15,4,2)
    unless (out,reads,products,q,t) = expected do
      throw <| IO.userError s!"unexpected hybrid trace {repr (out,reads,products,q,t)}"
    unless results = true :: List.replicate (if recurrent then 10 else 6) false do
      throw <| IO.userError s!"unexpected verifier decisions {repr results}"
  IO.println "PASS hybrid GQA/QSA, recurrent step and 16 transcript mutations"

end HybridFixture

open Aurora.Exec.StreamingSvoProver

private def draw (s : UInt64) : UInt64 :=
  let s := s ^^^ (s <<< 13)
  let s := s ^^^ (s >>> 7)
  s ^^^ (s <<< 17)

private def check (bytes : ByteArray) (w c : Array UInt64) (x : Option (Array UInt64))
    (expected : Transcript UInt64) : IO Unit := do
  let dense := proveSumcheckNaiveExec bytes w c x
  unless dense = expected do throw <| IO.userError s!"dense mismatch {repr dense}"
  for k in [:w.size+2] do
    let packed := proveSumcheckSplitEqSvoExec bytes w c x k
    unless packed = expected do throw <| IO.userError s!"packed mismatch at k={k} {repr packed}"

private def sample (m : Nat) (seed : UInt64) : ByteArray × Array UInt64 × Array UInt64 := Id.run do
  let mut s := seed
  let mut bytes := ByteArray.empty
  for _ in [:(2^m + 1)/2] do
    s := draw s
    bytes := bytes.push s.toUInt8
  let mut w := #[]
  let mut c := #[]
  for _ in [:m] do
    s := draw s
    w := w.push s
  for _ in [:m] do
    s := draw s
    c := c.push s
  return (bytes, w, c)

def main (args : List String) : IO Unit := do
  if let [size, seed] := args then
    let some m := size.toNat? | throw <| IO.userError "invalid dimension"
    let some z := seed.toNat? | throw <| IO.userError "invalid seed"
    let (bytes,w,c) := sample m z.toUInt64
    let dense := proveSumcheckNaiveExec bytes w c
    for k in [4,5] do
      unless dense = proveSumcheckSplitEqSvoExec bytes w c none k do
        throw <| IO.userError s!"packed mismatch at k={k}"
    for g in dense.messages do
      unless g.c3 == 0 do throw <| IO.userError "unexpected cubic coefficient"
      IO.println s!"{g.c0} {g.c1} {g.c2}"
    IO.println dense.claim
    return
  HybridFixture.checkBranches
  -- C99 benchmark seed 1, m = 5. Expected values from the Python oracle.
  let (bytes,w,c) := sample 5 1
  check bytes w c none
    ⟨[⟨1792145376977278570, 636937343417030218, 789798374843468921, 0⟩,
      ⟨844112259129209164, 408410986700339160, 2108794975289494245, 0⟩,
      ⟨417591172638230473, 762931196788439098, 2104746029241622873, 0⟩,
      ⟨1450984334569561073, 1501704309613721336, 1788925895595937894, 0⟩,
      ⟨1160965166287402568, 1052767707130149961, 1242032278173540250, 0⟩],
     584451545910196037⟩
  -- Independently fold the full equality table, Q and X at t = 0,1,2,3
  -- and interpolate the resulting four sums. The initial claim is 3036.
  check ⟨#[0x10,0x3a,0xe5,0x8f]⟩ #[2,3,7] #[5,11,13] (some #[1,2,3,4,5,6,7,8])
    ⟨[⟨2076,2287828610704203555,6188,1110⟩,
      ⟨130480,2287828610703711161,398664,94640⟩,
      ⟨2287828610678906801,2287828610635131769,251282752,37233560⟩], 123345568640⟩
  check ⟨#[0xf8]⟩ #[] #[] none ⟨[], 0⟩
  check ⟨#[0x07]⟩ #[] #[] (some #[2]) ⟨[], 24⟩
  IO.println "PASS linear, cubic and zero-variable sumchecks across all cut points"
