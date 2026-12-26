module

public import Aurora.Exec.CircuitFS
public import Aurora.Exec.ProverInterface
public import Aurora.Exec.WhirAlgebra
public import Aurora.Proof.ProvableCircuit

set_option autoImplicit false
set_option backward.match.sparseCases false
public section

namespace Aurora.Exec.Circuit384
open Aurora.Prelude Aurora.Exec.FieldsSoA Aurora.Exec.KeccakDuplexMerkle
open Aurora.Exec.Scaled (W Tab limbs)
open Aurora.Proof.ProvableCircuit
open Aurora.Core.Syntax Aurora.Target.Receiver

/-- The shipped opening profile: every WHIR stage opens `2^8 = 256` stratified
rows, or the whole folded domain once it is smaller. -/
@[expose] def shippedLogQueries : Nat := 8

/-- Four rows per stage, for mutation suites and quick regression runs. Its
sampling charge is `(5/8)^4`: it carries no security claim, and a statement
at this profile has a different digest from the shipped one. -/
@[expose] def testLogQueries : Nat := 2

/-- The circuit, public input vector, wire arity, boundary checks and the
opening profile are fixed by the caller before any commitment or randomness
exists. The proof bytes cannot select or lower the query budget. -/
structure CircuitDynamicStatement where
  circuit : ProvableCircuit W
  pubInputs : Array W
  numWires : Nat
  shell : List ShellOp := []
  logQueries : Nat := shippedLogQueries

structure CircuitDynamicWitness where
  privWires : Array W
  hidingSalt : Digest384

/-- Each boundary kind has its own tag in the statement digest. -/
@[expose] def boundaryTag : BoundaryKind → UInt64
  | .committedCell => 1
  | .authenticatedInput => 3
  | .virtualWire => 4
  | .sharedNode => 5

@[expose] def publicOpWords : ShellOp → List UInt64
  | .checkBoundary kind a b => boundaryTag kind :: Scaled.digest a ++ Scaled.digest b
  | .verifyMerkle256 leaf root path =>
    [2] ++ Scaled.digest leaf ++ Scaled.digest root ++ [UInt64.ofNat path.length] ++
      path.flatMap fun p => Scaled.digest p.sibling ++ [if p.isRight then 1 else 0]
  | _ => []

@[expose] def publicOpAllowed : ShellOp → Bool
  | .checkBoundary _ _ _ => true
  | .verifyMerkle256 _ _ path => decide (path.length ≤ 64)
  | _ => false

@[expose] def affineWords (a : SparseAffine W) : List UInt64 :=
  let entry := fun (x : Nat × W) => UInt64.ofNat x.1 :: limbs x.2
  limbs a.offset ++ [UInt64.ofNat a.inputs.length,UInt64.ofNat a.wires.length] ++
    a.inputs.flatMap entry ++ a.wires.flatMap entry

namespace CircuitDynamicStatement

@[expose] def words (s : CircuitDynamicStatement) : List UInt64 :=
  [0x33534D54525541, UInt64.ofNat s.numWires, UInt64.ofNat s.pubInputs.size,
     UInt64.ofNat s.circuit.rows.length, UInt64.ofNat s.shell.length,
     UInt64.ofNat s.logQueries] ++
  s.pubInputs.toList.flatMap limbs ++ s.shell.flatMap publicOpWords ++
  s.circuit.rows.flatMap fun g => affineWords g.left ++ affineWords g.right ++ affineWords g.out

@[expose] def digest (s : CircuitDynamicStatement) :=
  CircuitFS.step ⟨0,0,0,0,0,0⟩ 0x53544D54 s.words

@[expose] def base (s : CircuitDynamicStatement) := s.numWires + 3*s.circuit.depth

/-- Query budget of each WHIR stage. -/
@[expose] def queries (s : CircuitDynamicStatement) := 2^s.logQueries

theorem queries_pos (s : CircuitDynamicStatement) : 0 < s.queries := Nat.pow_pos (by decide)

/-- The profile on which the 128-bit claims are stated. -/
@[expose] def shipped (s : CircuitDynamicStatement) : Bool := s.logQueries == shippedLogQueries

/-- Untrusted CLI inputs and the fixed-buffer C verifier retain their 8 MiB
statement limit and 16,384-cell bank. -/
@[expose] def transportBank : Nat := 16384
@[expose] def transportWords : Nat := 1048576

/-- Typed statements may use the low half of a dimension-22 cube, reserving
three pads for each of the 21 cubic rounds and seven terminal cells. -/
@[expose] def maxBank : Nat := 2^21 - 70

/-- Maximum number of 64-bit words absorbed for a typed statement. -/
@[expose] def maxWords : Nat := 2^29

/-- Keep at least half the cube (`x_{top} = 1`) for Stage-0 coset pads and
guarantee `2^(remain depth - 1) ≥ queries` high-half coset pads per column. -/
@[expose] def depth (s : CircuitDynamicStatement) :=
  max (max 8 (s.logQueries + 5)) (1 + circuitDepth (s.base + 7))

@[expose] def shellOk (s : CircuitDynamicStatement) :=
  s.shell.all publicOpAllowed &&
    (evalShellProg keccakCompress256 keccakDuplexSponge initVerifyShellState s.shell).ok

@[expose] def admitted (s : CircuitDynamicStatement) : Bool :=
  let fits := fun (a : SparseAffine W) =>
    (a.inputs.all fun t => decide (t.1 < s.pubInputs.size)) &&
    (a.wires.all fun t => decide (t.1 < s.numWires))
  decide (s.pubInputs.size = s.circuit.numInputs ∧ s.numWires ≤ maxBank ∧
    s.pubInputs.size ≤ maxBank ∧ s.circuit.rows.length ≤ maxBank) &&
    (s.circuit.rows.all fun g => fits g.left && fits g.right && fits g.out) &&
    s.shellOk && decide (s.words.length ≤ maxWords) && decide (s.logQueries ≤ shippedLogQueries)

end CircuitDynamicStatement

/-! ## Word counts -/

@[expose] def affineWordCount (a : SparseAffine W) : Nat :=
  5 + 4 * a.inputs.length + 4 * a.wires.length

@[expose] def rowsWordCount (rows : List (GateRow W)) : Nat :=
  rows.foldr (fun g acc =>
    affineWordCount g.left + affineWordCount g.right + affineWordCount g.out + acc) 0

/-- One sparse term: its index word and three coefficient limbs. -/
@[expose] def termWords (t : Nat × W) : List UInt64 := UInt64.ofNat t.1 :: limbs t.2

/-- One Merkle step: four sibling limbs and the direction word. -/
@[expose] def stepWords (p : MerkleStep256) : List UInt64 :=
  Scaled.digest p.sibling ++ [if p.isRight then 1 else 0]

@[expose] def gateWords (g : GateRow W) : List UInt64 :=
  affineWords g.left ++ affineWords g.right ++ affineWords g.out

theorem affineWords_eq (a : SparseAffine W) :
    affineWords a = limbs a.offset ++
      [UInt64.ofNat a.inputs.length, UInt64.ofNat a.wires.length] ++
      a.inputs.flatMap termWords ++ a.wires.flatMap termWords := rfl

theorem CircuitDynamicStatement.words_eq (s : CircuitDynamicStatement) :
    s.words = [0x33534D54525541, UInt64.ofNat s.numWires, UInt64.ofNat s.pubInputs.size,
       UInt64.ofNat s.circuit.rows.length, UInt64.ofNat s.shell.length,
       UInt64.ofNat s.logQueries] ++
      s.pubInputs.toList.flatMap limbs ++ s.shell.flatMap publicOpWords ++
      s.circuit.rows.flatMap gateWords := rfl

theorem flatMap_limbs_length (xs : List W) : (xs.flatMap limbs).length = 3 * xs.length := by
  simp only [List.length_flatMap, limbs,
    List.length_cons, List.length_nil, List.map_const', List.sum_replicate_nat]
  rw [Nat.mul_comm]

theorem flatMap_termWords_length (ts : List (Nat × W)) :
    (ts.flatMap termWords).length = 4 * ts.length := by
  simp only [List.length_flatMap, termWords, limbs,
    List.length_cons, List.length_nil, List.map_const', List.sum_replicate_nat]
  rw [Nat.mul_comm]

theorem affineWords_length (a : SparseAffine W) :
    (affineWords a).length = affineWordCount a := by
  rw [affineWords_eq]
  simp only [List.length_append, flatMap_termWords_length, affineWordCount]
  change 3 + 2 + 4 * a.inputs.length + 4 * a.wires.length = _
  omega

theorem gateWords_length (g : GateRow W) :
    (gateWords g).length =
      affineWordCount g.left + affineWordCount g.right + affineWordCount g.out := by
  rw [gateWords, List.length_append, List.length_append, affineWords_length,
    affineWords_length, affineWords_length]

theorem rowsWords_length :
    ∀ (rows : List (GateRow W)), (rows.flatMap gateWords).length = rowsWordCount rows
  | [] => rfl
  | g :: rows => by
    rw [List.flatMap_cons, List.length_append, gateWords_length, rowsWords_length rows]
    rfl

theorem CircuitDynamicStatement.words_length (s : CircuitDynamicStatement) :
    s.words.length =
      6 + 3 * s.pubInputs.size + (s.shell.flatMap publicOpWords).length +
        rowsWordCount s.circuit.rows := by
  rw [s.words_eq]
  simp only [List.length_append, flatMap_limbs_length, Array.length_toList, rowsWords_length]
  rfl

namespace CircuitDynamicStatement

/-- Count the serialized statement in one pass over the row list, without
building any of the row encodings. -/
@[expose] def streamLength (s : CircuitDynamicStatement) : Nat :=
  s.circuit.rows.foldl (fun n g =>
    n + (affineWordCount g.left + affineWordCount g.right + affineWordCount g.out))
      (6 + 3 * s.pubInputs.size + (s.shell.flatMap publicOpWords).length)

theorem words_length_stream (s : CircuitDynamicStatement) : s.words.length = s.streamLength := by
  rw [s.words_length, streamLength]
  generalize s.circuit.rows = rs
  generalize 6 + 3 * s.pubInputs.size + (s.shell.flatMap publicOpWords).length = n
  induction rs generalizing n with
  | nil => exact Nat.add_zero _
  | cons g gs ih =>
    rw [List.foldl_cons, ← ih, Nat.add_assoc]
    rfl

private theorem absorb_fold (d : ExecDuplex) (xs : List UInt64) :
    execDuplexAbsorbList d xs = xs.foldl execDuplexAbsorbWord d := by
  induction xs generalizing d with
  | nil => rfl
  | cons x xs ih => rw [execDuplexAbsorbList, List.foldl_cons, ih]

@[inline, expose] def absorbField (d : ExecDuplex) (x : W) : ExecDuplex :=
  execDuplexAbsorbWord (execDuplexAbsorbWord (execDuplexAbsorbWord d x.w0) x.w1) x.w2

@[inline, expose] def absorbTerm (d : ExecDuplex) (t : Nat × W) : ExecDuplex :=
  absorbField (execDuplexAbsorbWord d (UInt64.ofNat t.1)) t.2

@[expose] def absorbAffine (d : ExecDuplex) (a : SparseAffine W) : ExecDuplex :=
  let d := absorbField d a.offset
  let d := execDuplexAbsorbWord d (UInt64.ofNat a.inputs.length)
  let d := execDuplexAbsorbWord d (UInt64.ofNat a.wires.length)
  a.wires.foldl absorbTerm (a.inputs.foldl absorbTerm d)

/-- Stream the statement frame in exactly the order used by the word codec.
Even across a row boundary the duplex cursor is carried, never reset. -/
@[expose] def digestStream (s : CircuitDynamicStatement) : Digest384 :=
  let d := execDuplexAbsorbList execDuplexInit
    [0x324653525541, 0x53544D54, UInt64.ofNat s.streamLength, 0,0,0,0,0,0,
     0x33534D54525541, UInt64.ofNat s.numWires, UInt64.ofNat s.pubInputs.size,
     UInt64.ofNat s.circuit.rows.length, UInt64.ofNat s.shell.length,
     UInt64.ofNat s.logQueries]
  let d := s.pubInputs.foldl absorbField d
  let d := s.shell.foldl (fun d op => execDuplexAbsorbList d (publicOpWords op)) d
  let d := s.circuit.rows.foldl (fun d g =>
    absorbAffine (absorbAffine (absorbAffine d g.left) g.right) g.out) d
  let out := (execDuplexSqueezeBlock d).st
  ⟨out.a00,out.a01,out.a02,out.a03,out.a04,out.a05⟩

@[csimp] theorem digest_eq_stream : digest = digestStream := by
  funext s
  rw [digest, CircuitFS.step, s.words_length_stream, s.words_eq]
  simp only [CircuitFS.words,
    gateWords, affineWords_eq, termWords, limbs, digestStream, absorbAffine, absorbField,
    absorb_fold, List.foldl_append, List.foldl_flatMap, List.foldl_cons,
    List.foldl_nil, Array.foldl_toList]
  rfl

@[expose] def admittedStream (s : CircuitDynamicStatement) : Bool :=
  let fits := fun (a : SparseAffine W) =>
    (a.inputs.all fun t => decide (t.1 < s.pubInputs.size)) &&
    (a.wires.all fun t => decide (t.1 < s.numWires))
  decide (s.pubInputs.size = s.circuit.numInputs ∧ s.numWires ≤ maxBank ∧
    s.pubInputs.size ≤ maxBank ∧ s.circuit.rows.length ≤ maxBank) &&
    (s.circuit.rows.all fun g => fits g.left && fits g.right && fits g.out) &&
    s.shellOk && decide (s.streamLength ≤ maxWords) && decide (s.logQueries ≤ shippedLogQueries)

@[csimp] theorem admitted_eq_stream : admitted = admittedStream := by
  funext s
  rw [admittedStream, ← words_length_stream]
  rfl

theorem low_half_capacity (s : CircuitDynamicStatement) : s.base + 7 ≤ 2^(s.depth - 1) := by
  refine Nat.le_trans (circuitDepth_fits _) (Nat.pow_le_pow_right (by decide) ?_)
  have h1 : 1 + circuitDepth (s.base + 7) ≤ s.depth := Nat.le_max_right _ _
  omega

theorem capacity (s : CircuitDynamicStatement) : s.base + 7 ≤ 2^s.depth :=
  Nat.le_trans s.low_half_capacity (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))

theorem depth_ge_eight (s : CircuitDynamicStatement) : 8 ≤ s.depth :=
  Nat.le_trans (Nat.le_max_left 8 _) (Nat.le_max_left _ _)

theorem stage0_pad_floor (s : CircuitDynamicStatement) :
    s.queries ≤ 2^((s.depth - 4) - 1) := by
  apply Nat.pow_le_pow_right (by decide)
  have h1 : s.logQueries + 5 ≤ s.depth :=
    Nat.le_trans (Nat.le_max_right 8 (s.logQueries + 5)) (Nat.le_max_left _ _)
  omega

theorem bounds (s : CircuitDynamicStatement) (ok : s.admitted = true) :
    s.circuit.depth ≤ 21 ∧ 0 < s.depth ∧ s.depth ≤ 22 := by
  have ha := of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1).1).1
  have hq : s.logQueries ≤ 8 := of_decide_eq_true (Bool.and_eq_true_iff.mp ok).2
  have hd : s.circuit.depth ≤ 21 := circuitDepth_minimal
    (Nat.le_trans ha.2.2.2 (show maxBank ≤ 2^21 by decide))
  have hc : s.base + 7 ≤ 2^21 := Nat.le_trans
    (Nat.add_le_add_right (Nat.add_le_add ha.2.1 (Nat.mul_le_mul_left 3 hd)) 7)
    (show maxBank + 3*21 + 7 ≤ 2^21 by decide)
  refine ⟨hd, Nat.lt_of_lt_of_le (show 0 < 8 by decide) s.depth_ge_eight,
    Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨by decide, by omega⟩,
      Nat.add_le_add_left (circuitDepth_minimal hc) 1⟩⟩

theorem queries_le (s : CircuitDynamicStatement) (ok : s.admitted = true) : s.queries ≤ 256 :=
  Nat.pow_le_pow_right (by decide) (of_decide_eq_true (Bool.and_eq_true_iff.mp ok).2)

end CircuitDynamicStatement

@[expose] def ValidCircuitWitness (s : CircuitDynamicStatement) (w : CircuitDynamicWitness) : Bool :=
  s.admitted && decide (w.privWires.size = s.numWires) &&
    s.circuit.evalClear gf192RingModel s.pubInputs w.privWires

theorem valid_change_salt (s : CircuitDynamicStatement) (w : CircuitDynamicWitness) (r : Digest384) :
    ValidCircuitWitness s { w with hidingSalt := r } = ValidCircuitWitness s w := rfl

/-- Compile a scoped receiver at the product-only arity. Reject a stale
full-tape arity before it can enter the statement digest. -/
@[expose] def ofReceiver (prog : TwoStratumProg W) (pub : Array W) (numWires : Nat)
    (logQueries : Nat := shippedLogQueries) : Option CircuitDynamicStatement :=
  if checkVProgWellScoped pub.size prog.vops && decide (numWires = countMulOps prog.vops) then
    some { circuit := compileVProgOptic gf192RingModel pub.size prog.vops, pubInputs := pub,
           numWires := numWires, shell := prog.shell, logQueries := logQueries }
  else none

@[expose] def receiverWitness (prog : TwoStratumProg W) (pub : Array W) (salt : Digest384) :
    CircuitDynamicWitness :=
  ⟨opticWires gf192RingModel pub.toList prog.vops,salt⟩

theorem valid_receiver (prog : TwoStratumProg W) (pub : Array W) (n : Nat)
    (s : CircuitDynamicStatement) (w : CircuitDynamicWitness) {k : Nat}
    (compiled : ofReceiver prog pub n k = some s) (valid : ValidCircuitWitness s w = true) :
    (evalTwoStratum keccakCompress256 keccakDuplexSponge (plainReceiverAlg gf192RingModel)
      initVerifyShellState pub.toList prog).accepted = true := by
  unfold ofReceiver at compiled
  split at compiled
  · cases compiled
    obtain ⟨⟨adm,_⟩,clear⟩ := Bool.and_eq_true_iff.mp valid |>.imp_left Bool.and_eq_true_iff.mp
    have sh := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
      (Bool.and_eq_true_iff.mp adm).1).1).2
    simp only [evalTwoStratum, Bool.and_eq_true, evalVProgAlg_plain_eq]
    refine ⟨(Bool.and_eq_true_iff.mp sh).2,
      (compileVProgOptic_iff_evalVProg gf192RingModel pub.size prog.vops pub.toList).mp ⟨w.privWires,?_⟩⟩
    rw [Array.toArray_toList]
    exact clear
  · cases compiled

/-- The committed private vector has the inferred arity and is a valid
witness for every admitted receiver whose kernel accepts. -/
theorem valid_receiverWitness (prog : TwoStratumProg W) (pub : Array W) (n : Nat)
    (s : CircuitDynamicStatement) (salt : Digest384) {k : Nat}
    (compiled : ofReceiver prog pub n k = some s) :
    ValidCircuitWitness s (receiverWitness prog pub salt) = true ↔ s.admitted = true ∧
      (evalVProg gf192RingModel pub.toList prog.vops).2 = true := by
  unfold ofReceiver at compiled
  split at compiled
  · next h =>
    have hn := of_decide_eq_true (Bool.and_eq_true_iff.mp h).2
    cases compiled
    have e := opticWires_complete gf192RingModel pub.size prog.vops pub.toList
    rw [Array.toArray_toList] at e
    simp only [ValidCircuitWitness, receiverWitness, opticWires_size, hn, decide_true,
      Bool.and_true, Bool.and_eq_true, e]
  · cases compiled

end Aurora.Exec.Circuit384

end
