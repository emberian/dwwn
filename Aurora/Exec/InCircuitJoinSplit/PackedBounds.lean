module

public import Aurora.Exec.InCircuitJoinSplit.PackedLayout
public import Aurora.Exec.KeccakGkr384.LaneWire
import all Aurora.Exec.InCircuitJoinSplit.NoteFootprint

/-!
# Capacity of the authenticated packed JoinSplit

Every row fits the same public and private banks. The last four lane
constraints each read 512 private words. The final 34 openings each read
one packed column across the padded permutation batch.
-/

set_option autoImplicit false
public section
namespace Aurora.Exec.InCircuitJoinSplit.AuthenticatedPacked
open Aurora.Prelude Aurora.Exec.FieldsSoA Aurora.Exec.Circuit384
open Aurora.Exec.PrivateWorkloads Aurora.Proof.ProvableCircuit
open Aurora.Protocol.CustodyAndSettlement Aurora.Exec.KeccakGkr384
open Packed (width exponent width_bounds)
open Footprint (Bound Small LaneOk amount_ok balance_bound distinct_bound)

theorem numWires_le (d : Nat) (hd : d ≤ pool5Depth) : numWires d ≤ 4000 := by
  have hw := (width_bounds d hd).2
  change d ≤ 16 at hd
  unfold numWires laneOff flagOff indexOff
  omega

private theorem spend_bound {n d b r k j c t : Nat} {amount : Lane}
    (root asset nf : Hash256) (hb : b+119+17*d ≤ n) (hr : r+35+5*d ≤ n)
    (hk : k+8 ≤ n) (hj : j+32 ≤ n) (hc : c+1024+16*d ≤ n) (ht : t+d ≤ n)
    (hv : LaneOk n amount) :
    Bound n (106+(27*d+68)) (60000+(20000*d+4000))
      (inputPathRows d b r k j c t root asset nf amount) := by
  have first := front_bound (b := b) (r := r) asset nf (by omega) (by omega) hk hj hv
  have rest := path_bound (d := d) root hb hr hc ht (Footprint.index_ok hj)
    (digest_ok (r := r+15) (by omega))
  exact first.append rest

theorem rows_bound (d : Nat) (h : Header) (hd : d ≤ pool5Depth) :
    Bound (numWires d) (1194+54*d+width d) 1900000 (rows d h) := by
  let n := numWires d
  let k := laneOff d
  let j := indexOff d
  let t := flagOff d
  let r := k+32
  let c := k+512
  let x := 768+17*(7+d)
  let y := r+5*(7+d)
  obtain ⟨lo,hi⟩ := width_bounds d hd
  change d ≤ 16 at hd
  change 20+2*d ≤ width d at lo
  have e : 2^(exponent d) = width d := rfl
  have reserve : n = k+2048 := rfl
  have flags : k = t+2*d := rfl
  have inds : t = j+64 := rfl
  have boundary : j = 768+17*width d := rfl
  have bal := balance_bound (w := n) (by omega)
  have ne := distinct_bound n h.nf0 h.nf1
  have pad := pad_bound (p := exponent d) (u := r+5*width d) (n := n)
    (by omega) (by omega)
  have a := spend_bound (n := n) (d := d) (b := 768) (r := r) (k := k) (j := j)
    (c := c) (t := t) h.root h.asset h.nf0 (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (amount_ok (off := 0) (by omega))
  have b := spend_bound (n := n) (d := d) (b := x) (r := y) (k := k+8) (j := j+32)
    (c := c+16*d) (t := t+d) h.root h.asset h.nf1 (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (amount_ok (off := 64) (by omega))
  have f := output_bound (n := n) (b := x+17*(7+d)) (r := y+5*(7+d)) (k := k+16)
    h.asset h.cm0 (by omega) (by omega) (by omega) (amount_ok (off := 128) (by omega))
  have g := output_bound (n := n) (b := x+17*(7+d)+51) (r := y+5*(7+d)+15) (k := k+24)
    h.asset h.cm1 (by omega) (by omega) (by omega) (amount_ok (off := 192) (by omega))
  have all := bal.append (ne.append (pad.append (a.append (b.append (f.append g)))))
  exact ⟨all.fits,all.len.trans (by omega),Nat.le_trans all.words (by omega)⟩

private theorem lane_bound {n off : Nat} (prev : Digest384) (shift : Bool) (a : Low64)
    (fits : off+(if shift then 3 else 1)*2^9 ≤ n) :
    Bound n (if shift then 3 else 1) (2063*(if shift then 3 else 1))
      (laneRows prev off 9 shift a) := by
  apply Bound.of_rows (m := 2063) (laneRows_length ..)
  intro g hg
  obtain ⟨alpha,start,ws,f,rfl,len,high⟩ := laneRows_mem prev off 9 shift a g hg
  have col : Small n 512 (bridgeAffine alpha (lanePorts start ws)) := by
    constructor
    · simp only [Footprint.fitsAff,bridgeAffine,List.all_nil,Bool.true_and,
        List.all_eq_true,List.forall_mem_map,decide_eq_true_eq]
      intro p hp
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hp
      dsimp only
      omega
    · simp only [bridgeAffine,List.length_nil,List.length_map,lanePorts,List.length_ofFn,len]
      exact Nat.le_refl _
  exact Footprint.fit ((Footprint.const n _).add col) (Footprint.one n) (Footprint.zero n)

private theorem laneStatement_bound (d : Nat) (h : Header) (q : Nat) (hd : d ≤ pool5Depth)
    (root : Digest384) (a b : Low64) :
    Bound (numWires d) (1198+54*d+width d) 1908252
      (laneStatement (statement d h q) (laneOff d) root a b).circuit.rows := by
  let prev := lanePrev (statement d h q) root
  have lo := lane_bound (n := numWires d) (off := laneOff d) prev false a
    (by change laneOff d + 512 ≤ laneOff d + 2048; omega)
  have hi := lane_bound (n := numWires d) (off := laneOff d+512) prev true b
    (by change laneOff d + 512 + 1536 ≤ laneOff d + 2048; omega)
  have all := (rows_bound d h hd).append (lo.append hi)
  refine ⟨all.fits,all.len.trans ?_,all.words⟩
  change 1194+54*d+width d+(1+3) = _
  omega

theorem layout (d : Nat) (h : Header) (q : Nat) (hd : d ≤ pool5Depth)
    (hq : q ≤ shippedLogQueries) (root : Digest384) (a b : Low64) :
    let z := laneStatement (statement d h q) (laneOff d) root a b
    z.admitted = true ∧ z.circuit.rows.length + 34 ≤ CircuitDynamicStatement.maxBank ∧
      z.words.length + 17*(15+4*2^(exponent d)) + 17*(15+4*2^(exponent d)) ≤
        CircuitDynamicStatement.maxWords := by
  intro z
  have bank := laneStatement_bound d h q hd root a b
  have len : z.circuit.rows.length = 1198+54*d+width d := bank.len
  have cost : rowsWordCount z.circuit.rows ≤ 1908252 := bank.words
  have wires : z.numWires ≤ 4000 := numWires_le d hd
  have high : width d ≤ 64 := (width_bounds d hd).2
  have sz : z.pubInputs.size = 27 := h.inputs_size
  have shell : (z.shell.flatMap publicOpWords).length = 0 := rfl
  have words : z.words.length ≤ 1908339 := by rw [z.words_length]; omega
  have mb : CircuitDynamicStatement.maxBank = 2097082 := by decide
  have mw : CircuitDynamicStatement.maxWords = 536870912 := by decide
  change d ≤ 16 at hd
  refine ⟨?_,by omega,?_⟩
  · simp only [CircuitDynamicStatement.admitted,Bool.and_eq_true,decide_eq_true_eq]
    refine ⟨⟨⟨⟨⟨sz,by omega,by omega,by omega⟩,?_⟩,rfl⟩,by omega⟩,hq⟩
    rw [sz]
    exact bank.fits
  · change 2^(exponent d) ≤ 64 at high
    omega

private theorem shipped_depth (s : CircuitDynamicStatement)
    (nw : s.numWires ≤ 4000) (nr : s.circuit.rows.length ≤ 4096)
    (hq : s.logQueries = shippedLogQueries) : s.depth = 13 := by
  have rounds : s.circuit.depth ≤ 12 := circuitDepth_minimal nr
  have cap : s.base + 7 ≤ 4096 := by
    rw [CircuitDynamicStatement.base]
    omega
  have fit : circuitDepth (s.base + 7) ≤ 12 := circuitDepth_minimal cap
  rw [CircuitDynamicStatement.depth,hq]
  change max 13 (1 + circuitDepth (s.base + 7)) = 13
  exact Nat.max_eq_left (by omega)

private theorem bound_size (z : CircuitDynamicStatement) (d : Nat)
    (root prev : Digest384) (ws us : List W) (fs gs : PlaneBatch)
    (nw : z.numWires ≤ 4000) (nr : z.circuit.rows.length = 1198+54*d+width d)
    (hq : z.logQueries = shippedLogQueries) (hd : d ≤ pool5Depth) :
    let t := boundStatement z root prev 768 ws us fs gs
    t.numWires ≤ 4000 ∧ t.circuit.rows.length = 1232+54*d+width d ∧ t.depth = 13 := by
  intro t
  have len : t.circuit.rows.length = 1232+54*d+width d := by
    simp only [t,boundStatement,withBinding,List.length_append,bindingRows_length,nr]
    omega
  have hi := (width_bounds d hd).2
  change d ≤ 16 at hd
  have cap : t.circuit.rows.length ≤ 4096 := by rw [len]; omega
  exact ⟨nw,len,shipped_depth t nw cap hq⟩

/-- The two added column openings reserve 34 rows regardless of their values.
Even with all sixteen levels present, the final commitment uses two tables
of 8192 entries at the shipped query budget. -/
theorem committed_layout (d : Nat) (h : Header) (hd : d ≤ pool5Depth)
    (root prev : Digest384) (a b : Low64) (ws us : List W) (fs gs : PlaneBatch) :
    let z := laneStatement (statement d h shippedLogQueries) (laneOff d) root a b
    let t := boundStatement z root prev 768 ws us fs gs
    t.numWires ≤ 4000 ∧ t.circuit.rows.length = 1232+54*d+width d ∧ t.depth = 13 := by
  intro z t
  exact bound_size z d root prev ws us fs gs (numWires_le d hd)
    (laneStatement_bound d h shippedLogQueries hd root a b).len rfl hd

private theorem wires_mono {d e : Nat} (lt : d < e) : numWires d < numWires e := by
  have fit : Packed.calls d ≤ 2^(exponent e) :=
    Nat.le_trans (by unfold Packed.calls; omega : Packed.calls d ≤ Packed.calls e)
      (circuitDepth_fits _)
  have hw : width d ≤ width e :=
    Nat.pow_le_pow_right (by decide) (circuitDepth_minimal fit)
  unfold numWires laneOff flagOff indexOff
  omega

/-- The wire count alone determines the path depth. Public inputs identify
the header, and the opening profile is serialized independently. -/
theorem identify {d e q r : Nat} {h k : Header} {root root' : Digest384}
    {a b a' b' : Low64}
    (eq : laneStatement (statement d h q) (laneOff d) root a b =
      laneStatement (statement e k r) (laneOff e) root' a' b') :
    d = e ∧ h = k ∧ q = r := by
  have nw : numWires d = numWires e := congrArg CircuitDynamicStatement.numWires eq
  refine ⟨?_,Header.inputs_injective (congrArg CircuitDynamicStatement.pubInputs eq),
    congrArg CircuitDynamicStatement.logQueries eq⟩
  exact Nat.le_antisymm (Nat.le_of_not_lt fun l => (Nat.ne_of_lt (wires_mono l)) nw.symm)
    (Nat.le_of_not_lt fun l => (Nat.ne_of_lt (wires_mono l)) nw)

end Aurora.Exec.InCircuitJoinSplit.AuthenticatedPacked
end
