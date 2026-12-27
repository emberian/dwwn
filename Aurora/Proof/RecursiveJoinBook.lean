module
/-
Copyright (c) 2026. Released under the GNU Affero General Public License v3.0.
-/
public import Aurora.Proof.WarpCodewordAcc
public import Aurora.Exec.CircuitKnowledgeWire
public import Aurora.Exec.AprofWords
public import Aurora.Exec.CircuitStatementCodec
public import Aurora.Target.BoundReceiver

public import Aurora.Exec.WitnessFreeReceiver
public import Aurora.Exec.Horner
public import Aurora.Exec.ScalableWhirBench

set_option autoImplicit false
set_option backward.match.sparseCases false
public section
namespace Aurora.Proof.RecursiveJoinBook.Plain
open Aurora.Prelude Aurora.Exec Aurora.Exec.FieldsSoA Aurora.Exec.Circuit384
open Aurora.Exec.Scaled (W Tab)
open Aurora.Proof.ProvableCircuit

/-! ## One committed table for transparent rank-one arguments

The proof names the exact public statement and the root before drawing
the separation vector. The prover stores private wires and zero extension
only. The three unmasked gate evaluations enter a second frame before the
linear batch challenge and all of WHIR. This proves rank-one equations,
with the statement's public shell. It does not attest private shell calls.
-/

structure Argument where
  root : Digest384
  messages : List (Words W)
  values : Words W
  stages : List Scaled384.Stage

@[expose] def noPads : Pads W :=
  ⟨fun _ => (gf192Zero,gf192Zero,gf192Zero), (gf192Zero,gf192Zero,gf192Zero)⟩

@[expose] def initial (s : CircuitDynamicStatement) (rt : Digest384) :=
  CircuitFS.step s.digest 0x504c41494e (CircuitFS.words rt)

@[expose] def bindValues (seed : Digest384) (v : Words W) :=
  CircuitFS.step seed 0x504c414243 (tripleWords v)

@[expose] def linearBatch (z : Words Lin) (v : Words W) (b : W) : Lin :=
  (z.1.add (.const v.1)).add (.scale b
    ((z.2.1.add (.const v.2.1)).add (.scale b (z.2.2.add (.const v.2.2)))))

@[expose] def constraint (s : CircuitDynamicStatement) (tr : RoundLog W)
    (seed : Digest384) (v : Words W) : Lin :=
  linearBatch (linearColumns s.depth s.numWires s.circuit s.pubInputs
    (atPoint gf192RingModel tr)) v (CircuitFS.sample seed)

@[expose] def make (s : CircuitDynamicStatement) (w : Array W) : Argument :=
  let f : Tab := fun i => w[i]?.getD gf192Zero
  let tree := Scaled384.commit s.depth 2 [f]
  let init := initial s tree.tree.root
  let τ := separation s.circuit.depth init
  let cols := columns gf192RingModel s.circuit s.pubInputs w τ
  let msgs := sendRounds noPads s.circuit.depth (0,⟨s.circuit.depth,cols⟩) init
  let log := replayRounds init msgs
  let v := atColumns gf192RingModel cols (atPoint gf192RingModel log.2)
  let seed := bindValues log.1 v
  let l := constraint s log.2 seed v
  ⟨tree.tree.root, msgs, v, Scaled384.proveScheduled s.depth s.depth 2 s.queries seed
    l.terms l.offset [gf192One] tree f⟩

/-! ## Tight transport budget for the single committed column

A path can consume one sibling per level while it is alone. In the
upper log₂(q) levels there are fewer positions than queries. Use the
number of remaining heap positions to bound that part of the queue. -/
namespace Budget
open Steiner384 Aurora.Exec.KeccakDuplexMerkle

private def span (b : Nat) : Nat → List Entry → Prop
  | a, [] => a ≤ b
  | a, e::xs => a ≤ e.1 ∧ span b (e.1+1) xs

private theorem room {b a : Nat} {xs : List Entry} (s : span b a xs) :
    a + xs.length ≤ b := by
  induction xs generalizing a with
  | nil => exact s
  | cons e xs ih =>
    obtain ⟨lo,tail⟩ := s
    have := ih tail
    rw [List.length_cons]
    omega

private theorem widen {a b c d : Nat} {xs : List Entry} (s : span b a xs)
    (left : c ≤ a) (right : b ≤ d) : span d c xs := by
  induction xs generalizing a c with
  | nil => exact Nat.le_trans left (Nat.le_trans s right)
  | cons e xs ih => exact ⟨Nat.le_trans left s.1,ih s.2 (Nat.le_refl _)⟩

private theorem push {a b : Nat} {xs : List Entry} (s : span b a xs)
    (e : Entry) (ok : b ≤ e.1) : span (e.1+1) a (xs ++ [e]) := by
  induction xs generalizing a with
  | nil => exact ⟨Nat.le_trans s ok,Nat.le_refl _⟩
  | cons x xs ih => exact ⟨s.1,ih s.2⟩

private theorem skip {p h : Nat} {xs : List Entry}
    (s : span (2^h*2) (p+1) xs) (one : ¬ paired p xs = true) :
    span (2^h*2) (2*(p/2+1)) xs := by
  cases xs with
  | nil =>
    change p+1 ≤ 2^h*2 at s
    change 2*(p/2+1) ≤ 2^h*2
    omega
  | cons e xs =>
    simp only [paired,List.headD_cons,Bool.and_eq_true,beq_iff_eq] at one
    have lo := s.1
    exact ⟨by omega,s.2⟩

private theorem advance {p h : Nat} {xs : List Entry}
    (s : span (2^h*2) (p+1) xs) (two : paired p xs = true) :
    span (2^h*2) (2*(p/2+1)) xs.tail ∧ xs.tail.length + 1 = xs.length := by
  cases xs with
  | nil => simp [paired] at two
  | cons e xs =>
    simp only [paired,List.headD_cons,Bool.and_eq_true,beq_iff_eq] at two
    rw [List.tail_cons,show 2*(p/2+1) = e.1+1 by omega]
    exact ⟨s.2,rfl⟩

private theorem consumed (rt : Digest384) (k h i : Nat) (q next : List Entry)
    (aux : List Digest384) (cur : span (2^h*2) (2^h+2*i) q)
    (old : span (2^(h-1)+i) (2^(h-1)) next.reverse)
    (ok : (Steiner384.run keccakCompress384 rt false h q next aux []).1 = true) :
    aux.length + q.length + 2*next.length ≤ 2^(min k h) + (h-k)*(q.length+next.length) := by
  cases h with
  | zero =>
    rw [Steiner384.run.eq_def] at ok
    have e := List.isEmpty_iff.mp (Bool.and_eq_true_iff.mp ok).1
    have r := room cur
    have n := room old
    simp only [e,Nat.pow_zero,Nat.zero_sub,List.length_reverse,Nat.min_zero,
      List.length_nil,Nat.zero_mul] at r n ⊢
    omega
  | succ h =>
    simp only [Nat.add_sub_cancel] at old
    have limit : i ≤ 2^h := by
      have size := room cur
      rw [Nat.pow_succ] at size
      omega
    cases hq : q with
    | nil =>
      rw [hq,Steiner384.run.eq_def] at ok
      have ih := consumed rt k h 0 next.reverse [] aux (by
        simp only [Nat.mul_zero,Nat.add_zero]
        exact widen old (Nat.le_refl _) (by omega)) (by simp [span]) ok
      have n := room old
      simp only [List.length_reverse,List.length_nil,Nat.add_zero,Nat.zero_add,Nat.mul_zero] at ih n ⊢
      by_cases low : k ≤ h
      · rw [Nat.min_eq_left low] at ih
        rw [Nat.min_eq_left (by omega : k ≤ h+1),show h+1-k = h-k+1 by omega,Nat.succ_mul (h-k) next.length]
        omega
      · rw [Nat.min_eq_right (by omega : h ≤ k),Nat.sub_eq_zero_of_le (by omega : h ≤ k),
          Nat.zero_mul] at ih
        rw [Nat.min_eq_right (by omega : h+1 ≤ k),Nat.pow_succ]
        omega
    | cons e xs =>
      rw [hq] at cur ok
      obtain ⟨p,x⟩ := e
      have lo : 2^(h+1)+2*i ≤ p := cur.1
      rw [Nat.pow_succ] at lo
      let j := p/2+1-2^h
      have j1 : 2^h+j = p/2+1 := by unfold j; omega
      have j2 : 2^(h+1)+2*j = 2*(p/2+1) := by rw [Nat.pow_succ]; omega
      have move (c : Call) : span (2^(h+1-1)+j) (2^(h+1-1))
          (Steiner384.parent keccakCompress384 p c :: next).reverse := by
        rw [Nat.add_sub_cancel,j1,List.reverse_cons]
        exact push old (Steiner384.parent keccakCompress384 p c) (show 2^h+i ≤ p/2 by omega)
      rw [Steiner384.run.eq_def] at ok
      dsimp only at ok
      split at ok
      · rename_i pair
        obtain ⟨bound,len⟩ := advance cur.2 pair
        rw [← j2] at bound
        have ih := consumed rt k (h+1) j xs.tail _ aux bound (move _) ok
        simp only [List.length_cons] at ih ⊢
        rw [show xs.tail.length + (next.length+1) = xs.length + next.length by omega] at ih
        exact Nat.le_trans (by omega : aux.length + (xs.length+1) + 2*next.length ≤
          2^(min k (h+1)) + (h+1-k)*(xs.length + next.length))
          (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _)
      · rename_i noPair
        cases aux with
        | nil => cases ok
        | cons y ys =>
          have bound := skip cur.2 noPair
          rw [← j2] at bound
          have ih := consumed rt k (h+1) j xs _ ys bound (move _) ok
          simp only [List.length_cons] at ih ⊢
          rw [show xs.length + (next.length+1) = xs.length+1 + next.length by omega] at ih
          omega
termination_by (h,q.length)
decreasing_by all_goals simp_wf <;> first | omega | rw [hq,List.length_cons]; omega

private theorem initial (b a : Nat) (xs : List Nat) (ys : List Digest384)
    (ord : Steiner384.ordered b a xs = true) (lo : a ≤ b) :
    span (b*2) (b+a) (xs.zipWith (fun i d => (b+i,d)) ys) := by
  induction xs generalizing a ys with
  | nil => change b+a ≤ b*2; omega
  | cons p xs ih =>
    cases ys with
    | nil => change b+a ≤ b*2; omega
    | cons y ys =>
      simp only [Steiner384.ordered,Bool.and_eq_true,decide_eq_true_eq] at ord
      exact ⟨show b+a ≤ b+p by omega,by
        rw [Nat.add_assoc]; exact ih _ _ ord.2 ord.1.2⟩

theorem path_bound (h : Nat) (is : Array Nat) (rt : Digest384)
    (leaves : Array Digest384) (mp : SteinerMultiproof384)
    (ok : checkSteiner384 h is rt leaves mp = true)
    (k : Nat) (pow : is.size = 2^k) (le : k ≤ h) :
    mp.auxHashes.size ≤ (h-k)*is.size := by
  simp only [checkSteiner384,verifySteiner384SinglePass,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨height,idx⟩,⟨⟨⟨_,len⟩,ord⟩,good⟩⟩ := ok
  have bound := consumed rt k mp.height 0 (queue mp leaves) [] mp.auxHashes.toList
    (initial _ 0 _ _ ord (Nat.zero_le _)) (by simp [span]) good
  simp only [queue,List.length_zipWith,Array.length_toList,len,idx,height,Nat.min_self,
    List.length_nil,Nat.add_zero,Nat.mul_zero,Nat.min_eq_left le,← pow] at bound
  omega
end Budget


/-- Width measured in UInt64 lanes. The only data-dependent length, the
number of auxiliary hashes, is absorbed in a fixed zero-padded section. -/
@[expose] def slots (s : CircuitDynamicStatement) : Nat :=
  if s.depth ≤ 16 then (s.depth + 3) / 4 else 6

namespace Budget
open Aurora.Exec.Scaled (width remain grow Weights)
open Aurora.Exec.Scaled384 (Stage stageCount verifyScheduled)

@[expose] def oneStage (w h k : Nat) :=
  6*w + 10 + (3*2^w + 7 + 6*(h-min k h)) * stageCount h 0 (2^k)

@[expose] def packed (k : Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | fuel+1, m, rate =>
    oneStage (width m) (remain m + rate) k +
      if remain m = 0 then 0 else packed k fuel (remain m) (grow rate)

private theorem count_eq (h k : Nat) :
    stageCount h 0 (2^k) = 2^(min k h) := by
  unfold stageCount
  rw [Nat.add_zero]
  rcases Nat.le_total k h with l|l
  · rw [Nat.min_eq_left l,Nat.min_eq_left (Nat.pow_le_pow_right (by decide) l)]
  · rw [Nat.min_eq_right l,Nat.min_eq_right (Nat.pow_le_pow_right (by decide) l)]

private theorem single (w h k : Nat) (a : Stage) (rt : Digest384) (is : List Nat)
    (msgs : a.messages.length = w) (size : is.length = stageCount h 0 (2^k))
    (ok : Scaled384.authentic w h 1 rt is a.opening = true) :
    (Wire.stageWords a).length ≤ oneStage w h k := by
  have sh := Wire.shape w h _ rt is a msgs size ok
  have aux := path_bound h is.toArray rt _ _ (Bool.and_eq_true_iff.mp ok).2
    (min k h) (by rw [List.size_toArray,size,count_eq]) (Nat.min_le_right _ _)
  rw [List.size_toArray (as := is),size] at aux
  have rows : ∀ r ∈ a.opening.rows, (Wire.rowWords r).length = 3 * 2^w := by
    intro r hr
    obtain ⟨rlen,clen⟩ := sh.rows r hr
    unfold Wire.rowWords
    rw [Wire.flat_size (fun col => col.flatMap Scaled.limbs) (3*2^w) r, rlen,Nat.mul_one]
    intro col hc
    rw [Wire.flat_size Scaled.limbs 3 col (fun _ _ => rfl),clen col hc]
  simp only [Wire.stageWords, List.length_append,
    Wire.flat_size Wire.pairWords 6 a.messages (fun _ _ => rfl),
    Wire.flat_size Wire.rowWords _ _ rows,
    Wire.flat_size CircuitFS.words 6 a.opening.salts (fun _ _ => rfl),
    Wire.flat_size Wire.indexWords 1 a.opening.path.indices.toList (fun _ _ => rfl),
    Wire.flat_size CircuitFS.words 6 a.opening.path.auxHashes.toList (fun _ _ => rfl),
    sh.msgs,sh.opened,sh.salted,sh.indices,Array.length_toList,
    show (CircuitFS.words a.root).length = 6 from rfl,
    show (Scaled.limbs a.ood).length = 3 from rfl,
    show (Wire.indexWords a.opening.path.auxHashes.size).length = 1 from rfl]
  unfold oneStage
  rw [Nat.add_mul,Nat.add_mul,Nat.mul_assoc 6 (h - min k h)]
  omega

theorem packed_le (k fuel m rate : Nat) (seed : Digest384) (ws : Weights)
    (v : W) (root : Digest384) (as : List Stage)
    (ok : verifyScheduled fuel m rate (2^k) seed ws v [gf192One] root as = true) :
    (as.flatMap Wire.stageWords).length ≤ packed k fuel m rate := by
  induction fuel generalizing m rate seed ws v root as with
  | zero => cases ok
  | succ fuel ih =>
    cases as with
    | nil => cases ok
    | cons a rest =>
      rw [verifyScheduled] at ok
      cases he : Scaled384.replaySC (width m) seed ws v a.messages with
      | none => rw [he] at ok; cases ok
      | some out =>
        obtain ⟨s,w,x,rs⟩ := out
        rw [he] at ok
        obtain ⟨auth,tail⟩ := Bool.and_eq_true_iff.mp ok
        have head := single (width m) (remain m+rate) k a root _
          (Scaled384.replaySC_trace he).1 (Scaled384.indices_length _ _ _ _ _ _) auth
        rw [List.flatMap_cons,List.length_append,packed]
        refine Nat.add_le_add head ?_
        dsimp only at tail
        split at tail
        · rename_i last
          have e := List.isEmpty_iff.mp (Bool.and_eq_true_iff.mp tail).1
          subst rest
          exact Nat.zero_le _
        · rename_i more
          rw [ite_eq_right more]
          exact ih _ _ _ _ _ _ _ tail

end Budget

@[expose] def stageSpace (s : CircuitDynamicStatement) :=
  Budget.packed s.logQueries s.depth s.depth 2


@[expose] def proofWords (s : CircuitDynamicStatement) :=
  22 + 9 * s.circuit.depth + stageSpace s

@[expose] def magic : UInt64 := 0x314e49414c505541

@[expose] def encode (s : CircuitDynamicStatement) (p : Argument) : List UInt64 :=
  let stages := p.stages.flatMap Wire.stageWords
  magic :: (CircuitFS.words s.digest ++ CircuitFS.words p.root ++
    p.messages.flatMap tripleWords ++ tripleWords p.values ++ stages ++
    List.replicate (stageSpace s - stages.length) 0)

@[expose] def parse (s : CircuitDynamicStatement) (raw : List UInt64) : Option Argument := do
  guard (Scaled.fits (proofWords s) raw)
  let tag :: xs := raw | none
  guard (tag = magic)
  let (digest,xs) ← Wire.readHash xs
  guard (digest = s.digest)
  let (root,xs) ← Wire.readHash xs
  let (messages,xs) ← Wire.many Wire.readTriple s.circuit.depth xs
  let (values,xs) ← Wire.readTriple xs
  let (stages,xs) ← Wire.readStages s.queries s.depth s.depth 2 xs
  guard (xs.all (· == 0))
  return ⟨root,messages,values,stages⟩

abbrev Equation := W × W × W × W × W

@[expose] def equation (e : Equation) : Bool :=
  decide (e.2.2.2.2 = gf192MulExec e.2.2.2.1
    (defect gf192RingModel (e.1,e.2.1,e.2.2.1)))

/-- Validate all authenticated openings before returning the operands
of the cubic check. Both callers consume the same replay. -/
@[expose] def openColumns (s : CircuitDynamicStatement) (p : Argument) : Option Equation :=
  let init := initial s p.root
  let log := replayRounds init p.messages
  let seed := bindValues log.1 p.values
  let l := constraint s log.2 seed p.values
  if Scaled384.verifyScheduled s.depth s.depth 2 s.queries seed l.terms l.offset
      [gf192One] p.root p.stages then
    let τ := separation s.circuit.depth init
    some (p.values.1, p.values.2.1, p.values.2.2,
      eqAt gf192RingModel τ (atPoint gf192RingModel log.2), replay gf192RingModel gf192Zero log.2)
  else none

@[expose] def operands (s : CircuitDynamicStatement) (raw : List UInt64) : Option Equation :=
  if s.admitted then (parse s raw).bind (openColumns s) else none

@[expose] def verify (s : CircuitDynamicStatement) (raw : List UInt64) : Bool :=
  ((operands s raw).map equation).getD false

@[expose] def prove (s : CircuitDynamicStatement) (w : Array W) : Option (List UInt64) :=
  if s.admitted && decide (w.size = s.numWires) && s.circuit.evalClear gf192RingModel s.pubInputs w
  then some (encode s (make s w)) else none

theorem verify_iff (s : CircuitDynamicStatement) (raw : List UInt64) :
    verify s raw = true ↔ ∃ e, operands s raw = some e ∧ equation e = true := by
  cases h : operands s raw <;> simp [verify,h]

theorem verify_size (s : CircuitDynamicStatement) (raw : List UInt64)
    (ok : verify s raw = true) : raw.length = proofWords s := by
  obtain ⟨e,h,_⟩ := (verify_iff s raw).mp ok
  unfold operands at h
  split at h
  · obtain ⟨p,parsed,_⟩ := Option.bind_eq_some_iff.mp h
    by_cases fit : Scaled.fits (proofWords s) raw = true
    · exact (Scaled.fits_iff _ _).mp fit
    · simp [parse,guard,fit] at parsed
      cases parsed
  · contradiction

private theorem batch_fits (s : CircuitDynamicStatement) (tr : RoundLog W)
    (seed : Digest384) (v : Words W) : (constraint s tr seed v).Fits s.depth := by
  obtain ⟨a,b,c⟩ := linearColumns_fits s.depth s.numWires s.circuit s.pubInputs
    (atPoint gf192RingModel tr)
  exact (a.add (.const _ _)).add (.scale _ ((b.add (.const _ _)).add (.scale _ (c.add (.const _ _)))))

private theorem batch_eval (z : Words Lin) (f : Tab) (β : W) :
    (linearBatch z (evalWords z f) β).eval f = gf192Zero := by
  simp only [linearBatch,Lin.eval_add,Lin.eval_const,Lin.eval_scale,evalWords]
  let C := gf192RingModel
  have cancel (x : W) : gf192AddExec x x = gf192Zero := C.add_left_neg x
  have mul (x : W) : gf192MulExec x gf192Zero = gf192Zero := C.mul_zero x
  rw [cancel,cancel,cancel,mul,cancel,mul,cancel]

private theorem pad_zero (xs : List W) : padClaim gf192RingModel noPads xs = gf192Zero := by
  let C := gf192RingModel
  have h (x : W) : decode C C.zero (C.zero,C.zero,C.zero) x = C.zero := by
    have neg : C.neg C.zero = C.zero := rfl
    simp only [decode,FoldCore.evalCubic,FoldCore.reconstructG1,C.add_zero,neg,C.zero_mul]
  suffices ∀ i, (xs.foldl (padStep C noPads) (i,C.zero)).2 = C.zero from this 0
  induction xs with
  | nil => exact fun _ => rfl
  | cons x xs ih =>
    intro i
    change (xs.foldl (padStep C noPads) (i+1,decode C C.zero (C.zero,C.zero,C.zero) x)).2 = _
    rw [h]
    exact ih _

private theorem honest_equation (s : CircuitDynamicStatement) (w : Array W) (init : Digest384)
    (clear : s.circuit.evalClear gf192RingModel s.pubInputs w = true) :
    let τ := separation s.circuit.depth init
    let cols := columns gf192RingModel s.circuit s.pubInputs w τ
    let ms := sendRounds noPads s.circuit.depth (0,⟨s.circuit.depth,cols⟩) init
    let tr := (replayRounds init ms).2
    let x := atPoint gf192RingModel (m := s.circuit.depth) tr
    replay gf192RingModel gf192Zero tr =
      gf192MulExec (eqAt gf192RingModel τ x) (defect gf192RingModel (atColumns gf192RingModel cols x)) := by
  intro τ cols ms tr x
  have len : tr.length = s.circuit.depth := by
    rw [← List.length_map (f := Prod.fst) (as := tr)]
    exact (congrArg List.length (replay_messages init ms)).trans (send_length _ _ _ _)
  have ok := verifyCircuitZerocheck_of_opening gf192RingModel s.circuit s.pubInputs w τ noPads
    (tr.map Prod.snd) (fun _ _ _ _ _ => true) clear (by rw [List.length_map,len]) rfl
  rw [send_prover s w noPads init] at ok
  have result := of_decide_eq_true (Bool.and_eq_true_iff.mp ok).2
  change replay gf192RingModel gf192Zero tr =
    readSeal gf192RingModel (eqAt gf192RingModel τ x)
      (oracleOpening gf192RingModel cols noPads (tr.map Prod.snd)) at result
  rw [opening_exact gf192RingModel s.circuit s.pubInputs w τ noPads tr len,
    maskedSum, pad_zero, residual_final _ _ tr len] at result
  change replay gf192RingModel gf192Zero tr =
    gf192RingModel.add (gf192RingModel.mul (Aurora.Proof.MBP.mle gf192RingModel
      (Aurora.Proof.MBP.eqBasis gf192RingModel τ) x) _) gf192RingModel.zero at result
  rw [gf192RingModel.add_zero,eqAt_exact] at result
  exact result

private theorem honest_whir (s : CircuitDynamicStatement) (w : Array W)
    (τ : Fin s.circuit.depth → W) (tr : RoundLog W) (seed : Digest384)
    (adm : s.admitted = true) (size : w.size = s.numWires) :
    let f : Tab := fun i => w[i]?.getD gf192Zero
    let tree := Scaled384.commit s.depth 2 [f]
    let x := atPoint gf192RingModel (m := s.circuit.depth) tr
    let v := atColumns gf192RingModel (columns gf192RingModel s.circuit s.pubInputs w τ) x
    let l := constraint s tr seed v
    Scaled384.verifyScheduled s.depth s.depth 2 s.queries seed l.terms l.offset
      [gf192One] tree.tree.root (Scaled384.proveScheduled s.depth s.depth 2 s.queries seed
        l.terms l.offset [gf192One] tree f) = true := by
  intro f tree x v l
  have fits : w.size ≤ 2^s.depth := by
    rw [size]
    exact Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) s.capacity
  have val : evalWords (linearColumns s.depth s.numWires s.circuit s.pubInputs x) f = v := by
    have h := eval_linearColumns s.depth s.circuit s.pubInputs w τ x f fits (fun _ _ => rfl)
    rw [size] at h
    exact h
  have ok : l.eval f = gf192Zero := by
    have h := batch_eval (linearColumns s.depth s.numWires s.circuit s.pubInputs x) f
      (CircuitFS.sample seed)
    rw [val] at h
    exact h
  obtain ⟨_,pos,cap⟩ := s.bounds adm
  have whir := Scaled384.steps_complete s.depth s.depth 2 s.queries seed l.terms [gf192One]
    [f] pos (Nat.le_refl _) rfl (batch_fits s tr seed v)
    (Nat.le_trans (Nat.add_le_add_right cap 2) (by decide)) s.queries_pos
  have target : Scaled.total l.terms f = l.offset := (gf192RingModel.neg_unique ok).symm
  dsimp only at whir
  rw [Scaled.weighted_one,target] at whir
  exact whir

private theorem padded_read (s : CircuitDynamicStatement) (p : Argument)
    (adm : s.admitted = true) (msgs : p.messages.length = s.circuit.depth)
    (seed : Digest384) (l : Lin)
    (ok : Scaled384.verifyScheduled s.depth s.depth 2 s.queries seed l.terms l.offset
      [gf192One] p.root p.stages = true) :
    parse s (encode s p) = some p := by
  let tail := p.stages.flatMap Wire.stageWords
  let pad := List.replicate (stageSpace s - tail.length) (0 : UInt64)
  obtain ⟨_,pos,cap⟩ := s.bounds adm
  have lim : s.depth ≤ 4 * slots s ∧ Wire.StageBudget true s.depth 2 (slots s) := by
    simp only [slots, Wire.StageBudget, ↓reduceIte]
    split <;> omega
  have bound := Nat.le_trans (s.queries_le adm) (by decide : 256 ≤ 65536)
  obtain ⟨read,_⟩ := Wire.read_profile_append true s.queries s.depth s.depth 2
    (slots s) seed l.terms l.offset [gf192One] p.root p.stages pos lim.1 lim.2 bound ok pad
  have short : tail.length ≤ stageSpace s := Budget.packed_le s.logQueries s.depth s.depth 2 seed l.terms l.offset p.root p.stages ok
  have fit : Scaled.fits (proofWords s) (encode s p) = true := by
    rw [Scaled.fits_iff]
    simp only [encode, List.length_cons, List.length_append, List.length_replicate,
      Wire.flat_size tripleWords 9 p.messages (fun _ _ => rfl), msgs,
      show (CircuitFS.words s.digest).length = 6 from rfl,
      show (CircuitFS.words p.root).length = 6 from rfl,
      show (tripleWords p.values).length = 9 from rfl, proofWords]
    unfold tail at short
    omega
  have zeros : pad.all (· == 0) = true :=
    List.all_eq_true.mpr fun _ h => beq_iff_eq.mpr (List.eq_of_mem_replicate h)
  have msg := Wire.many_read Wire.readTriple tripleWords p.messages (fun t _ => Wire.triple_read t)
  rw [msgs] at msg
  change Wire.readStages s.queries s.depth s.depth 2 (tail ++ pad) = some (p.stages,pad) at read
  unfold parse
  rw [fit]
  change (do
    let _ ← (guard (true = true) : Option Unit)
    let tag :: xs := magic :: (CircuitFS.words s.digest ++ CircuitFS.words p.root ++
      p.messages.flatMap tripleWords ++ tripleWords p.values ++ tail ++ pad) | none
    guard (tag = magic)
    let (d,xs) ← Wire.readHash xs
    guard (d = s.digest)
    let (root,xs) ← Wire.readHash xs
    let (messages,xs) ← Wire.many Wire.readTriple s.circuit.depth xs
    let (values,xs) ← Wire.readTriple xs
    let (stages,xs) ← Wire.readStages s.queries s.depth s.depth 2 xs
    guard (xs.all (· == 0))
    return (⟨root,messages,values,stages⟩ : Argument)) = some p
  simp only [List.append_assoc, guard, ↓reduceIte, Wire.readHash_words, msg,
    Wire.triple_read, read, zeros, Option.bind_eq_bind, Option.bind_some]
  rfl

private theorem verify_encoded (s : CircuitDynamicStatement) (p : Argument)
    (adm : s.admitted = true) (len : p.messages.length = s.circuit.depth) :
    let init := initial s p.root
    let τ := separation s.circuit.depth init
    let log := replayRounds init p.messages
    let seed := bindValues log.1 p.values
    let l := constraint s log.2 seed p.values
    Scaled384.verifyScheduled s.depth s.depth 2 s.queries seed l.terms l.offset
      [gf192One] p.root p.stages = true →
    replay gf192RingModel gf192Zero log.2 =
      gf192MulExec (eqAt gf192RingModel τ (atPoint gf192RingModel log.2))
        (defect gf192RingModel p.values) →
    verify s (encode s p) = true ∧ parse s (encode s p) = some p := by
  intro init τ log seed l whir eq
  have rd := padded_read s p adm len seed l whir
  refine ⟨?_,rd⟩
  rw [verify, operands, ite_eq_left adm, rd, Option.bind_some, openColumns,
    ite_eq_left whir, Option.map_some, Option.getD_some, equation, decide_eq_true_eq]
  exact eq

/-- Exact wire completeness for every admitted circuit, including an
empty gate list. Verification receives only the statement and padded words. -/
theorem prove_complete (s : CircuitDynamicStatement) (w : Array W)
    (adm : s.admitted = true) (size : w.size = s.numWires)
    (clear : s.circuit.evalClear gf192RingModel s.pubInputs w = true) :
    ∃ raw, prove s w = some raw ∧ raw.length = proofWords s ∧
      verify s raw = true ∧ parse s raw = some (make s w) := by
  let p := make s w
  have accepted := verify_encoded s p adm (send_length _ _ _ _)
  dsimp only [p,make] at accepted
  let f : Tab := fun i => w[i]?.getD gf192Zero
  let init := initial s (Scaled384.commit s.depth 2 [f]).tree.root
  let τ := separation s.circuit.depth init
  obtain ⟨pass,rd⟩ := accepted (honest_whir s w τ _ _ adm size) (honest_equation s w init clear)
  refine ⟨encode s p, ?_, verify_size _ _ pass, pass, rd⟩
  have good := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨adm,decide_eq_true size⟩,clear⟩
  rw [prove,ite_eq_left good]

/-- Extract the private bank only. Neither the padding region nor any
WHIR-derived cells can supply additional private wires. -/
@[expose] def wires (s : CircuitDynamicStatement) (f : Tab) : Array W :=
  Array.ofFn (fun i : Fin s.numWires => f i.val)

theorem wires_size (s : CircuitDynamicStatement) (f : Tab) :
    (wires s f).size = s.numWires := Array.size_ofFn

private theorem many_length {α : Type} (get : Wire.Reader α) (n : Nat) (raw : Wire.Stream)
    (vals : List α) (rest : Wire.Stream) (ok : Wire.many get n raw = some (vals,rest)) :
    vals.length = n := by
  induction n generalizing raw vals with
  | zero =>
    rw [Wire.many] at ok
    cases ok
    rfl
  | succ n ih =>
    rw [Wire.many] at ok
    obtain ⟨⟨_,_⟩,_,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨⟨_,_⟩,h,ok⟩ := Option.bind_eq_some_iff.mp ok
    cases ok
    exact congrArg Nat.succ (ih _ _ h)

private theorem parse_length (s : CircuitDynamicStatement) (raw : Wire.Stream)
    (p : Argument) (ok : parse s raw = some p) : p.messages.length = s.circuit.depth := by
  unfold parse at ok
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  cases raw with
  | nil => cases ok
  | cons _ _ =>
    obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨⟨_,_⟩,_,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨⟨_,_⟩,_,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨⟨_,_⟩,h,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨⟨_,_⟩,_,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨⟨_,_⟩,_,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
    cases ok
    exact many_length _ _ _ _ _ h

/-- The candidate fails the clear equations, yet the one-table replay
has a WHIR event, a cancellation in the terminal batch, a separation
zero or a recovery in a particular cubic round. -/
@[expose] def Bad (s : CircuitDynamicStatement) (p : Argument) (f : Tab)
    (decoder : Scaled384.Decoder) : Prop :=
  let t := initial s p.root
  let log := replayRounds t p.messages
  let seed := bindValues log.1 p.values
  let l := constraint s log.2 seed p.values
  let τ := separation s.circuit.depth t
  let cols := columns gf192RingModel s.circuit s.pubInputs (wires s f) τ
  let hit := fun b => Scaled384.StageEvent b decoder s.queries s.depth 2 seed
    l.terms l.offset [gf192One] [f] p.root p.stages
  s.circuit.evalClear gf192RingModel s.pubInputs (wires s f) = false ∧
    ((hit false ∨ hit true) ∨
     (l.offset = Scaled.total l.terms f ∧
       p.values ≠ atColumns gf192RingModel cols (atPoint gf192RingModel log.2)) ∨
     total gf192RingModel cols = gf192Zero ∨
     ∃ pre msg x suf, log.2 = pre ++ (msg,x) :: suf ∧ pre.length < s.circuit.depth ∧
       replay gf192RingModel gf192Zero pre ≠ maskedSum gf192RingModel cols noPads pre ∧
       replay gf192RingModel gf192Zero (pre ++ [(msg,x)]) =
         maskedSum gf192RingModel cols noPads (pre ++ [(msg,x)]))

set_option maxHeartbeats 800000 in
/-- A pointwise partition for any candidate, in particular the output
of a decoder fixed before the challenges. Charging the events still
requires the corresponding decoding and transcript hypotheses. -/
theorem verify_cover (s : CircuitDynamicStatement) (raw : List UInt64)
    (f : Tab) (decoder : Scaled384.Decoder) (ok : verify s raw = true) :
    s.circuit.evalClear gf192RingModel s.pubInputs (wires s f) = true ∨
      ∃ p, parse s raw = some p ∧ Bad s p f decoder := by
  cases valid : s.circuit.evalClear gf192RingModel s.pubInputs (wires s f) with
  | true => exact .inl rfl
  | false =>
    obtain ⟨e,h,eq⟩ := (verify_iff s raw).mp ok
    unfold operands at h
    split at h
    case isFalse => contradiction
    obtain ⟨p,parsed,op⟩ := Option.bind_eq_some_iff.mp h
    refine .inr ⟨p,parsed,valid,?_⟩
    let t := initial s p.root
    let log := replayRounds t p.messages
    let seed := bindValues log.1 p.values
    let l := constraint s log.2 seed p.values
    let τ := separation s.circuit.depth t
    let w := wires s f
    let cols := columns gf192RingModel s.circuit s.pubInputs w τ
    let tr := log.2
    let x := atPoint gf192RingModel (m := s.circuit.depth) tr
    unfold openColumns at op
    dsimp only at op
    split at op
    case isFalse => contradiction
    rename_i whir
    cases op
    by_cases batch : l.offset = Scaled.total l.terms f
    · right
      by_cases values : p.values = atColumns gf192RingModel cols x
      · right
        have len : tr.length = s.circuit.depth := by
          rw [← List.length_map (f := Prod.fst) (as := tr)]
          exact (congrArg List.length (replay_messages t p.messages)).trans (parse_length _ _ _ parsed)
        let cs := tr.map Prod.snd
        let o := oracleOpening gf192RingModel cols noPads cs
        let auth := matchOpening s.circuit s.pubInputs τ cs o
        apply acceptance_collision gf192RingModel s.circuit s.pubInputs w τ noPads auth
          (matchOpening_bound gf192RingModel s.circuit s.pubInputs w τ cs noPads τ) cs ⟨tr,o⟩
        refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
          ⟨Bool.and_eq_true_iff.mpr ⟨decide_eq_true rfl,decide_eq_true len⟩,
            decide_eq_true ⟨rfl,rfl,rfl,rfl,rfl⟩⟩,decide_eq_true ?_⟩
        have terminal : replay gf192RingModel gf192Zero tr =
            gf192MulExec (eqAt gf192RingModel τ x) (defect gf192RingModel p.values) :=
          of_decide_eq_true eq
        change replay gf192RingModel gf192Zero tr =
          readSeal gf192RingModel (eqAt gf192RingModel τ x)
            (oracleOpening gf192RingModel cols noPads (tr.map Prod.snd))
        rw [opening_exact gf192RingModel s.circuit s.pubInputs w τ noPads tr len,
          maskedSum,pad_zero,residual_final _ _ tr len]
        change replay gf192RingModel gf192Zero tr =
          gf192RingModel.add (gf192RingModel.mul (Aurora.Proof.MBP.mle gf192RingModel
            (Aurora.Proof.MBP.eqBasis gf192RingModel τ) x) _) gf192RingModel.zero
        rw [gf192RingModel.add_zero,eqAt_exact]
        rw [values] at terminal
        exact terminal
      · exact .inl ⟨batch,values⟩
    · left
      apply Scaled384.steps_sound s.depth s.depth 2 s.queries seed l.terms l.offset
        [gf192One] [f] p.root p.stages decoder rfl whir
      rw [Scaled.weighted_one]
      exact batch

/-- Once the columns and claimed values are fixed, at most two distinct
choices of the batching scalar can hide a discrepancy. This bound is
over field draws, independently of how the transcript is instantiated. -/
theorem terminal_false_le (s : CircuitDynamicStatement) (f : Tab)
    (τ x : Fin s.circuit.depth → W) (v : Words W) (coins : List W) (nd : coins.Nodup)
    (bad : v ≠ atColumns gf192RingModel
      (columns gf192RingModel s.circuit s.pubInputs (wires s f) τ) x) :
    let z := linearColumns s.depth s.numWires s.circuit s.pubInputs x
    (coins.filter fun β =>
      let l := linearBatch z v β
      decide (l.offset = Scaled.total l.terms f)).length ≤ 2 := by
  intro z
  let w := wires s f
  have size : w.size ≤ 2^s.depth := by
    rw [show w.size = s.numWires from wires_size _ _]
    exact Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) s.capacity
  have bound (i : Nat) (h : i < w.size) : f i = w[i]?.getD gf192Zero := by
    rw [Array.getElem?_eq_getElem h,Option.getD_some]
    simp only [w,wires,Array.getElem_ofFn]
  have eval := eval_linearColumns s.depth s.circuit s.pubInputs w τ x f size bound
  unfold w at eval
  rw [wires_size] at eval
  let C := gf192RingModel
  let ls := [C.add (z.1.eval f) v.1,C.add (z.2.1.eval f) v.2.1,C.add (z.2.2.eval f) v.2.2]
  let test := fun β => let l := linearBatch z v β; decide (l.offset = Scaled.total l.terms f)
  let pts := coins.filter test
  apply Nat.le_of_not_lt
  intro many
  have len : (pts.take 3).length = 3 := by rw [List.length_take,Nat.min_eq_left many]
  have same : ls = [C.zero,C.zero,C.zero] := by
    refine horner_agreement_cancel C (pts.take 3) ls _ len.symm len.symm
      ((List.Pairwise.take (List.nodup_iff_pairwise_ne.mp (nd.filter test))).imp ?_) ?_
    · intro r x ne a b eq
      have nz : C.ringSub x r ≠ C.zero :=
        fun h => ne ((C.neg_unique h).trans (C.neg_neg r)).symm
      exact gf192_cancel _ _ _ nz ((C.mul_comm a _).trans (eq.trans (C.mul_comm _ b)))
    · intro β h
      let l := linearBatch z v β
      have checked : l.offset = Scaled.total l.terms f :=
        of_decide_eq_true (List.mem_filter.mp (List.mem_of_mem_take h)).2
      have zero : l.eval f = gf192Zero := by
        rw [Lin.eval, ← checked]
        exact C.add_left_neg _
      simp only [l,linearBatch,Lin.eval_add,Lin.eval_scale,Lin.eval_const] at zero
      simp only [ls,horner,C.mul_zero,C.add_zero]
      exact zero
  simp only [ls,List.cons.injEq,and_true] at same
  apply bad
  rw [← eval]
  exact Prod.ext (C.neg_unique same.1).symm
    (Prod.ext (C.neg_unique same.2.1).symm (C.neg_unique same.2.2).symm)

end Aurora.Proof.RecursiveJoinBook.Plain
end

public section
namespace Aurora.Proof.RecursiveJoinBook

open Aurora.Prelude Aurora.Core.Syntax Aurora.Target.Receiver
open Aurora.Exec Aurora.Exec.FieldsSoA Aurora.Exec.KeccakDuplexMerkle
open Aurora.Exec.Circuit384
open Aurora.Exec.Scaled (W limbs digest)
open Aurora.Proof.ProvableCircuit Aurora.Proof.MosaicHolography
open Aurora.Proof.ArbitraryVkTreePcd

/-! ## Fixed-width public data and verification keys

The header names the program whose proof follows. A leaf uses the digest
of its registered circuit. A join uses a digest of the compiled rows,
the leaf allowlist, the port schedule, the join domains and the public
geometry. The value of the header is never a constant in those rows. -/

structure RootFrontier (ν k : Nat) where
  programVk : Hash256
  inputsDigest : Hash256
  ramPreRoot : Hash256
  ramPostRoot : Hash256
  slots : Vector (Option (Claim W ν)) k

variable {ν k : Nat}

@[expose] def slotWidth (ν : Nat) := 8 + 6 * ν
@[expose] def frontWidth (ν k : Nat) := 16 + k * slotWidth ν

@[expose] def slotWords : Option (Claim W ν) → List UInt64
  | none => List.replicate (slotWidth ν) 0
  | some c => 1 :: holoClaimWords c

@[expose] def RootFrontier.words (f : RootFrontier ν k) :=
  digest f.programVk ++ digest f.inputsDigest ++ digest f.ramPreRoot ++
    digest f.ramPostRoot ++ f.slots.toList.flatMap slotWords

theorem RootFrontier.width (f : RootFrontier ν k) :
    f.words.length = frontWidth ν k := by
  have sz : ∀ x ∈ f.slots.toList, (slotWords x).length = slotWidth ν := by
    intro x _
    cases x with
    | none => exact List.length_replicate
    | some c =>
      rw [slotWords, List.length_cons, holoClaimWords_length, slotWidth]
      omega
  rw [words,List.length_append, Wire.flat_size slotWords _ _ sz, Vector.length_toList,
    Nat.mul_comm (slotWidth ν)]
  rfl

@[expose] def RootFrontier.pending (f : RootFrontier ν k) : PendingVkClaims W ν :=
  f.slots.toList.filterMap id

@[expose] def RootFrontier.canonical (f : RootFrontier ν k) : Bool :=
  let xs := f.pending
  decide ((xs.map HoloStructureClaim.vk).Nodup) &&
    f.slots.toList.map Option.isSome == (List.range k).map (fun i => decide (i < xs.length))

@[expose] def packSlots (k : Nat) (xs : PendingVkClaims W ν) :
    Vector (Option (Claim W ν)) k := Vector.ofFn fun i => xs[i.val]?

theorem packSlots_exact (xs : PendingVkClaims W ν) (fit : xs.length ≤ k) :
    (packSlots k xs).toList.filterMap id = xs := by
  have h : (packSlots k xs).toList = List.ofFn (fun i : Fin k => xs[i.val]?) := by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp [packSlots]
  rw [h]
  clear h
  induction k generalizing xs with
  | zero =>
    have eq := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero fit)
    simp [eq]
  | succ k ih =>
    rw [List.ofFn_succ]
    cases xs with
    | nil => simp
    | cons x xs =>
      simp only [List.length_cons] at fit
      simpa using congrArg (List.cons x) (ih xs (Nat.le_of_succ_le_succ fit))

/-- Each public limb is embedded injectively in the low subfield. -/
@[inline, expose] def embed (u : UInt64) : W := ⟨u,0,0⟩

structure LeafKey where
  circuit : ProvableCircuit W
  numWires : Nat
  logQueries : Nat := shippedLogQueries
  shell : List ShellOp := []

@[expose] def LeafKey.statement (a : LeafKey) (f : RootFrontier ν k) :
    CircuitDynamicStatement :=
  ⟨a.circuit, (f.words.map embed).toArray, a.numWires, a.shell, a.logQueries⟩

@[expose] def LeafKey.vk (a : LeafKey) : Hash256 :=
  let tmpl : CircuitDynamicStatement := ⟨a.circuit,#[],a.numWires,a.shell,a.logQueries⟩
  keccakLeafHash256 (0x4c454146564b3031 :: UInt64.ofNat a.circuit.numInputs :: tmpl.words).toArray

structure Registration (ν k : Nat) where
  leaves : List LeafKey
  keys : Registry ν
  logQueries : Nat := shippedLogQueries

/-! Indices in the existing VOp tape. All inputs are loaded before arithmetic.
Private inputs are placed after the fixed public prefix. -/
namespace Kernel

abbrev Emit := StateM (Nat × Array (VOp W))

@[expose] def write (op : VOp W) : Emit Nat := do
  let (i,ops) ← get
  set (nextVDef i op, ops.push op)
  return i

@[expose] def equal (a b : Nat) : Emit Unit := do
  let d ← write (.subWires a b)
  discard <| write (.assertZero d)

@[expose] def zero (a : Nat) : Emit Unit := do
  discard <| write (.assertZero a)

@[expose] def flag (a : Nat) : Emit Unit := do
  equal a (← write (.mulWires a a))

@[expose] def slots (ν k start one : Nat) : Emit Unit := do
  for i in [:k] do
    let a := start + 16 + i * slotWidth ν
    flag a
    let off ← write (.addWires a one)
    for j in [1:slotWidth ν] do
      zero (← write (.mulWires off (a+j)))

/-- One selector per allowed key and one for self. Pairwise exclusion
prevents an odd number of set bits from summing to one in characteristic two. -/
@[expose] def child (keys : List Hash256) (start width one : Nat) : Emit Unit := do
  let sel := start + width
  let mut sum := sel
  flag sel
  for i in [:keys.length] do
    let bit := sel+1+i
    flag bit
    zero (← write (.mulWires sum bit))
    sum ← write (.addWires sum bit)
  equal sum one
  for j in [:4] do
    let mut vk ← write (.mulWires sel j)
    for (a,i) in keys.zipIdx do
      let term ← write (.scaleWire (embed ((digest a)[j]?.getD 0)) (sel+1+i))
      vk ← write (.addWires vk term)
    equal vk (start+j)
  let a := sel + 1 + keys.length
  let ab ← write (.mulWires a (a+1))
  let d ← write (.subWires ab (a+2))
  equal (← write (.mulWires (a+3) d)) (a+4)

/-- Replay a matching job. Each round reads the two supplied coefficients,
the duplex draw and the two incoming coordinates. Unused jobs use zero
coefficients and zero terminal values. -/
@[expose] def merge (ν start one : Nat) : Emit Unit := do
  let ρ := start+2
  let mut s ← write (.addWires start (← write (.mulWires ρ (start+1))))
  let mut u := one
  let mut v := one
  for i in [:ν+ν] do
    let a := start + 4 + 5*i
    let c := a+1
    let x := a+2
    let b ← write (.addWires s c)
    let tail ← write (.addWires b (← write (.mulWires x c)))
    s ← write (.addWires a (← write (.mulWires x tail)))
    let t ← write (.addWires one x)
    u ← write (.mulWires u (← write (.addWires t (a+3))))
    v ← write (.mulWires v (← write (.addWires t (a+4))))
  let w ← write (.addWires u (← write (.mulWires ρ v)))
  equal s (← write (.mulWires (start+3) w))

@[expose] def childWidth (r : Registration ν k) :=
  frontWidth ν k + 1 + r.leaves.length + 5

@[expose] def portWidth (r : Registration ν k) :=
  2 * childWidth r + (frontWidth ν k - 12) + k * (4 + 10*ν)

@[expose] def program (r : Registration ν k) : TwoStratumProg W :=
  let m := frontWidth ν k
  let w := childWidth r
  let n := m + portWidth r
  let lhs := m
  let rhs := m+w
  let outs := m+w+w
  let build : Emit Unit := do
    let one ← write (.loadConst gf192One)
    for i in [0,lhs,rhs] do slots ν k i one
    for i in [lhs,rhs] do child (r.leaves.map LeafKey.vk) i m one
    for j in [:4] do
      equal (8+j) (lhs+8+j)
      equal (12+j) (rhs+12+j)
      equal (lhs+12+j) (rhs+8+j)
      equal (4+j) (outs+j)
    for i in [:k * slotWidth ν] do equal (16+i) (outs+4+i)
    for i in [:k] do merge ν (outs+(m-12)+i*(4+10*ν)) one
  let inputs := (Array.range n).map VOp.loadInput
  ⟨[],[],(build.run (n,inputs)).2.2.toList⟩

/-- Move the private input suffix into the assignment bank before the
products. This keeps the *only* public inputs equal to the frontier. -/
@[expose] def splitForm (m privateCount : Nat) (a : SparseAffine W) : SparseAffine W :=
  let (pub,priv) := a.inputs.partition (fun p => decide (p.1 < m))
  ⟨a.offset,pub,priv.map (fun p => (p.1-m,p.2)) ++
    a.wires.map (fun p => (privateCount+p.1,p.2))⟩

@[expose] def circuit (r : Registration ν k) : ProvableCircuit W :=
  let m := frontWidth ν k
  let n := portWidth r
  let c := compileVProgOptic gf192RingModel (m+n) (program r).vops
  let split := splitForm m n
  ⟨c.rows.map (fun g => ⟨split g.left,split g.right,split g.out⟩),m⟩

@[expose] def wires (r : Registration ν k) : Nat :=
  portWidth r + countMulOps (program r).vops

end Kernel

/-! ## Join input digests

A join compresses its children's input digests with one Keccak-f[1600]
call on `x ‖ y ‖ domain ‖ pad`, as `defaultCompress256` does, except that
the domain byte names the kinds of both children. A wallet's input digest
is whatever its circuit exposes, so it may equal the output of a join.
With the kinds inside the hashed block, a wallet digest can stand in for a
join subtree only through two distinct permutation inputs with one output. -/

/-- Lane 8: domain byte `0x10 + 2·left + right`, then the pad byte `0x01`.
The generic Merkle domain `0x01` of `defaultCompress256` is not among them. -/
@[expose] def joinDomain (l r : Bool) : UInt64 :=
  0x0110 ^^^ (if l then 2 else 0) ^^^ (if r then 1 else 0)

theorem joinDomain_inj {a b c d : Bool} (h : joinDomain a b = joinDomain c d) :
    a = c ∧ b = d := by
  revert h
  cases a <;> cases b <;> cases c <;> cases d <;> decide

@[expose] def joinState (l r : Bool) (x y : Hash256) : KState :=
  { zeroKState with
    a00 := x.w0, a01 := x.w1, a02 := x.w2, a03 := x.w3,
    a04 := y.w0, a05 := y.w1, a06 := y.w2, a07 := y.w3,
    a08 := joinDomain l r, a16 := 0x8000000000000000 }

/-- The first four output lanes, as in every 256-bit compression here. -/
@[expose] def squeeze256 (s : KState) : Hash256 := ⟨s.a00, s.a01, s.a02, s.a03⟩

@[expose] def joinCompress256 (l r : Bool) (x y : Hash256) : Hash256 :=
  squeeze256 (keccakF1600 (joinState l r x y))

/-- The complete input of one join compression. -/
structure JoinInput where
  left : Bool
  right : Bool
  x : Hash256
  y : Hash256
  deriving DecidableEq, Repr

@[expose] def JoinInput.state (a : JoinInput) := joinState a.left a.right a.x a.y

theorem JoinInput.state_inj {a b : JoinInput} (h : a.state = b.state) : a = b := by
  obtain ⟨l,r,⟨x0,x1,x2,x3⟩,⟨y0,y1,y2,y3⟩⟩ := a
  obtain ⟨l',r',⟨x0',x1',x2',x3'⟩,⟨y0',y1',y2',y3'⟩⟩ := b
  obtain ⟨rfl,rfl⟩ := joinDomain_inj (congrArg KState.a08 h)
  have e0 : x0 = x0' := congrArg KState.a00 h
  have e1 : x1 = x1' := congrArg KState.a01 h
  have e2 : x2 = x2' := congrArg KState.a02 h
  have e3 : x3 = x3' := congrArg KState.a03 h
  have f0 : y0 = y0' := congrArg KState.a04 h
  have f1 : y1 = y1' := congrArg KState.a05 h
  have f2 : y2 = y2' := congrArg KState.a06 h
  have f3 : y3 = y3' := congrArg KState.a07 h
  subst e0 e1 e2 e3 f0 f1 f2 f3
  rfl

/-- A Keccak-f[1600] collision on the 256-bit squeeze between two specified
computations: two distinct permutation input states, one from each list
of join inputs, whose outputs agree in lanes 0 to 3. Limiting the witness
to those inputs keeps it meaningful for a finite digest type. -/
@[expose] def JoinCollision (xs ys : List JoinInput) : Prop :=
  ∃ a ∈ xs, ∃ b ∈ ys, a.state ≠ b.state ∧
    squeeze256 (keccakF1600 a.state) = squeeze256 (keccakF1600 b.state)

/-- The shape of a tree of joins with its ordered leaf digests. -/
inductive InputTree where
  | leaf (digest : Hash256)
  | node (l r : InputTree)
  deriving DecidableEq, Repr

namespace InputTree

@[expose] def isJoin : InputTree → Bool
  | leaf _ => false
  | node .. => true

@[expose] def root : InputTree → Hash256
  | leaf d => d
  | node l r => joinCompress256 l.isJoin r.isJoin l.root r.root

@[expose] def calls : InputTree → List JoinInput
  | leaf _ => []
  | node l r => ⟨l.isJoin,r.isJoin,l.root,r.root⟩ :: (l.calls ++ r.calls)

@[expose] def leaves : InputTree → List Hash256
  | leaf d => [d]
  | node l r => l.leaves ++ r.leaves

/-- Equal roots of two trees of one kind give one tree: the same shape and
the same ordered leaves. Otherwise the two computations contain a join
collision. Neither shape nor leaf count is a premise. -/
theorem binding (t u : InputTree) (kind : t.isJoin = u.isJoin) (same : t.root = u.root) :
    t = u ∨ JoinCollision t.calls u.calls := by
  have mono {xs ys xs' ys' : List JoinInput} (h : JoinCollision xs ys)
      (left : ∀ p ∈ xs, p ∈ xs') (right : ∀ p ∈ ys, p ∈ ys') : JoinCollision xs' ys' := by
    obtain ⟨a,ha,b,hb,ne,eq⟩ := h
    exact ⟨a,left _ ha,b,right _ hb,ne,eq⟩
  induction t generalizing u with
  | leaf d =>
    cases u with
    | leaf e => exact .inl (congrArg leaf same)
    | node => cases kind
  | node l h il ih =>
    cases u with
    | leaf => cases kind
    | node a b =>
      by_cases eq : (⟨l.isJoin,h.isJoin,l.root,h.root⟩ : JoinInput) =
          ⟨a.isJoin,b.isJoin,a.root,b.root⟩
      · obtain ⟨k1,k2,r1,r2⟩ := JoinInput.mk.inj eq
        rcases il a k1 r1 with e1 | c1
        · rcases ih b k2 r2 with e2 | c2
          · exact .inl (by rw [e1,e2])
          · exact .inr (mono c2 (fun _ hx => .tail _ (List.mem_append_right _ hx))
              (fun _ hy => .tail _ (List.mem_append_right _ hy)))
        · exact .inr (mono c1 (fun _ hx => .tail _ (List.mem_append_left _ hx))
            (fun _ hy => .tail _ (List.mem_append_left _ hy)))
      · exact .inr ⟨_,.head _,_,.head _,fun e => eq (JoinInput.state_inj e),same⟩

end InputTree

/-- The descriptor and the executor instantiate the same four operations.
The descriptor uses the four wire indices in place of a concrete digest.
Each triple is input root, RAM pre-root and RAM post-root respectively.
The Merkle check runs under `joinCompress256` of the two child kinds. -/
@[expose] def shellChecks (x y f : Hash256 × Hash256 × Hash256) : List ShellOp :=
  [.verifyMerkle256 x.1 f.1 [⟨y.1,true⟩],
   .checkBoundary .sharedNode x.2.2 y.2.1,
   .checkBoundary .authenticatedInput f.2.1 x.2.1,
   .checkBoundary .authenticatedInput f.2.2 y.2.2]

@[expose] def shellDescriptor (r : Registration ν k) : List UInt64 :=
  let lanes := fun i : Nat => Hash256.mk i.toUInt64 (i+1).toUInt64 (i+2).toUInt64 (i+3).toUInt64
  let ports := fun i : Nat => (lanes (i+4),lanes (i+8),lanes (i+12))
  let n := frontWidth ν k
  (shellChecks (ports n) (ports (n + Kernel.childWidth r)) (ports 0)).flatMap publicOpWords

@[expose] def nodeShell (x y f : RootFrontier ν k) : List ShellOp :=
  let ports := fun a : RootFrontier ν k => (a.inputsDigest,a.ramPreRoot,a.ramPostRoot)
  shellChecks (ports x) (ports y) (ports f)

@[expose] def leftTag : UInt64 := 0x4a4f494e4c
@[expose] def rightTag : UInt64 := 0x4a4f494e52
@[expose] def pairTag : UInt64 := 0x4a4f494e4653

/-- The static descriptor commits to the operation schedule and the complete
sparse rows, without specializing any public word. -/
@[expose] def joinStatement (r : Registration ν k) (pub : Array W) : CircuitDynamicStatement :=
  ⟨Kernel.circuit r, pub, Kernel.wires r, [], r.logQueries⟩

@[expose] def bookWords (r : Registration ν k) :=
  let header := [0x4a4f494e424b3031, 2, UInt64.ofNat ν, UInt64.ofNat k,
    UInt64.ofNat (frontWidth ν k), UInt64.ofNat (Kernel.childWidth r),
    UInt64.ofNat (Kernel.portWidth r), Plain.magic]
  let domains := [leftTag,rightTag,pairTag,joinDomain false false,joinDomain false true,
    joinDomain true false,joinDomain true true]
  header ++ domains ++ shellDescriptor r ++ JaggedOpening.natWords r.leaves.length ++
    r.leaves.flatMap (fun a => digest a.vk) ++ digest r.keys.spec.semVk ++
    JaggedOpening.natWords r.keys.gears.length ++ r.keys.gears.flatMap (fun g => digest g.digest) ++ (joinStatement r #[]).words

@[expose] def joinBookVk (r : Registration ν k) := keccakLeafHash256 (bookWords r).toArray

@[expose] def statement (r : Registration ν k) (f : RootFrontier ν k) :=
  joinStatement r (f.words.map embed).toArray

@[expose] def recognizes (r : Registration ν k) (selfVk : Hash256)
    (isJoin : Bool) (programVk : Hash256) : Bool :=
  if isJoin then programVk == selfVk
  else programVk != selfVk && r.leaves.any (fun a => a.vk == programVk)

/-- Specializing the header changes the statement only. In particular the
rows checking a recursive child use the same digest at every height. -/
theorem selfVk_fixedPoint (r : Registration ν k) (f : RootFrontier ν k) (h : Hash256) :
    let self := joinBookVk r
    (statement r {f with programVk := h}).circuit = (statement r f).circuit ∧
    (statement r {f with programVk := h}).numWires = (statement r f).numWires ∧
    (recognizes r self true h = true ↔ h = self) ∧
    recognizes r self false self = false := by
  exact ⟨rfl,rfl,beq_iff_eq,by simp [recognizes]⟩

structure RootProof (r : Registration ν k) where
  words : Array UInt64
  capacity : words.size = Plain.proofWords (joinStatement r #[])

@[expose] def encodeRoot (r : Registration ν k) (f : RootFrontier ν k) (p : RootProof r) :=
  wordsLE (f.words ++ p.words.toList)

/-! ## Receipt byte boundary

Both counts come from the registration. The decoder reads exactly that
many bytes and consumes no lengths supplied by the sender. -/

@[expose] def readPoint (ν : Nat) : Wire.Reader (Fin ν → W) := fun xs => do
  let (ys,rest) ← Wire.many Wire.readField ν xs
  return ((fun i => ys.toArray[i.val]?.getD gf192Zero),rest)

theorem readPoint_words (p : Fin ν → W) (rest : Wire.Stream) :
    readPoint ν ((List.ofFn p).flatMap limbs ++ rest) = some (p,rest) := by
  have many := Wire.many_read Wire.readField limbs (List.ofFn p)
    (fun x _ => Wire.readField_limbs x) rest
  rw [List.length_ofFn] at many
  simp only [readPoint,many,Option.bind_eq_bind,Option.bind_some,Option.pure_def]
  congr 2
  funext i
  simp [i.isLt]

@[expose] def readSlot (ν : Nat) : Wire.Reader (Option (Claim W ν))
  | [] => none
  | tag::xs => do
    if tag = 0 then
      if xs.take (7 + 6*ν) = List.replicate (7 + 6*ν) 0 then
        return (none,xs.drop (7 + 6*ν))
      else none
    else if tag = 1 then
      let (vk,xs) ← Wire.readHash256 xs
      let (a,xs) ← readPoint ν xs
      let (b,xs) ← readPoint ν xs
      let (c,xs) ← Wire.readField xs
      return (some ⟨vk,a,b,c⟩,xs)
    else none

theorem readSlot_words (c : Option (Claim W ν)) (rest : Wire.Stream) :
    readSlot ν (slotWords c ++ rest) = some (c,rest) := by
  cases c with
  | none =>
    have w : slotWidth ν = 7 + 6*ν + 1 := by unfold slotWidth; omega
    have len : (List.replicate (7+6*ν) (0 : UInt64)).length = 7+6*ν := List.length_replicate
    simp only [slotWords,w,List.replicate_succ,List.cons_append,readSlot,↓reduceIte]
    rw [List.take_left' len,List.drop_left' len]
    simp
  | some c =>
    change readSlot ν ((1 :: (digest c.vk ++ (List.ofFn c.alpha).flatMap limbs ++
      (List.ofFn c.beta).flatMap limbs ++ limbs c.gamma)) ++ rest) = _
    simp only [List.cons_append, List.append_assoc,readSlot,show (1 : UInt64) ≠ 0 by decide,
      ↓reduceIte, Wire.readHash256_digest,readPoint_words,Wire.readField_limbs,
      Option.bind_eq_bind, Option.bind_some, Option.pure_def]

@[expose] def readFront (ν k : Nat) : Wire.Reader (RootFrontier ν k) := fun xs => do
  let (vk,xs) ← Wire.readHash256 xs
  let (d,xs) ← Wire.readHash256 xs
  let (pre,xs) ← Wire.readHash256 xs
  let (post,xs) ← Wire.readHash256 xs
  let (slots,xs) ← Wire.many (readSlot ν) k xs
  if h : slots.length = k then
    return (⟨vk,d,pre,post,⟨slots.toArray,by simpa using h⟩⟩,xs)
  else none

theorem readFront_words (f : RootFrontier ν k) (rest : Wire.Stream) :
    readFront ν k (f.words ++ rest) = some (f,rest) := by
  have many := Wire.many_read (readSlot ν) slotWords f.slots.toList
    (fun c _ => readSlot_words c) rest
  rw [Vector.length_toList] at many
  simp only [readFront,RootFrontier.words,List.append_assoc,Wire.readHash256_digest,many,
    Option.bind_eq_bind, Option.bind_some, Option.pure_def, Vector.length_toList,↓reduceDIte]
  simp [Vector.toList]

@[expose] def decodeRoot (r : Registration ν k) (raw : ByteArray) :
    Option (RootFrontier ν k × RootProof r) := do
  let n := Plain.proofWords (joinStatement r #[])
  if raw.size = (frontWidth ν k + n) * 8 then
    let xs ← WitnessFree.bytesToWordsLEArray raw
    let (f,ws) ← readFront ν k xs
    if h : ws.length = n then
      return (f,⟨ws.toArray,by simpa using h⟩)
    else none
  else none

theorem decodeRoot_encodeRoot (r : Registration ν k) (f : RootFrontier ν k) (p : RootProof r) :
    decodeRoot r (encodeRoot r f p).toByteArray = some (f,p) := by
  have size : (encodeRoot r f p).toByteArray.size =
      (frontWidth ν k + Plain.proofWords (joinStatement r #[])) * 8 := by
    simp [encodeRoot,wordsLE_len,RootFrontier.width,p.capacity]
  unfold encodeRoot at size ⊢
  simp only [decodeRoot,size,↓reduceIte,WitnessFree.bytesToWordsLEArray_wordsLE,
    Option.bind_eq_bind,Option.bind_some,readFront_words,Array.length_toList,p.capacity,
    ↓reduceDIte,Option.pure_def,Array.toArray_toList]

/-- These checks cover only public data and algebraic equations. Shell
port provenance is required separately by the tree theorem. -/
structure AlgebraicRootChecks where
  recognized : Bool
  canonical : Bool
  argument : Bool
  discharged : Bool

@[expose] def AlgebraicRootChecks.passed (c : AlgebraicRootChecks) : Bool :=
  c.recognized && c.canonical && c.argument && c.discharged

/-- This checks the rank-one argument and discharges the pending claims.
The private Shell obligations live in 'runPorts' below. Soundness for a
tree requires their authenticated execution. A bare algebraic acceptance
must not be used as a proof of that execution. -/
@[expose] def verifySuccinctRoot (r : Registration ν k) (f : RootFrontier ν k)
    (p : RootProof r) : AlgebraicRootChecks :=
  ⟨f.programVk == joinBookVk r, f.canonical,
    Plain.verify (statement r f) p.words.toList, f.pending.all (discharge r.keys)⟩

/-- Logical verifier calls on a full valid proof, excluding registry
construction. Replaying the same FS frame twice counts once. A stratum
opens one leaf, then all stratum roots participate in the upper tree. -/
structure Schedule where
  frames : Nat
  rows : Nat
  compressions : Nat
  deriving DecidableEq, Repr

@[expose] def stageSchedule (q : Nat) : Nat → Nat → Nat → Schedule
  | 0, _, _ => ⟨0,0,0⟩
  | fuel+1, m, rate =>
    let n := Scaled.remain m
    let count := Scaled384.stageCount n rate q
    let paths := count * (n + rate - Nat.log2 count) + (count - 1)
    let rest := if n == 0 then (⟨0,1,0⟩ : Schedule) else
      stageSchedule q fuel n (Scaled.grow rate)
    ⟨Scaled.width m + 2 + count + (if n == 0 then 0 else 1) + rest.frames,
      count + rest.rows, paths + rest.compressions⟩

@[expose] def verifierSchedule (s : CircuitDynamicStatement) : Schedule :=
  let a := stageSchedule s.queries s.depth s.depth 2
  {a with frames := 3 + 2 * s.circuit.depth + a.frames}

/-! ## The work of `Plain.verify`, read off its own replay

`stageWork` walks `Scaled384.verifyScheduled` stage by stage on the same
replayed seeds, sampled indices and openings. In each stage it counts one
`scNext` frame per sumcheck message (`replaySC_trace`: the stage seed is
the fold of `scNext` over the messages), the DEEP draw and the query seed,
one `queryWord` frame per sampled index, and the batching frame of
`continueWith` on a non-final stage. The DEEP draw and the query seed
recomputed by `continueWith` and `finish` count once. Rows are the leaf
digests `authentic` hashes, plus the constant row `finish` hashes.
Compressions are the recorded calls of the very Steiner run `authentic`
performs, the log `steiner384Calls` that the binding theorems use. -/

@[expose] def stageWork (q : Nat) : Nat → Nat → Nat → Digest384 → Scaled.Weights → W →
    List W → Digest384 → List Scaled384.Stage → Schedule
  | 0, _, _, _, _, _, _, _, _ => ⟨0,0,0⟩
  | _+1, _, _, _, _, _, _, _, [] => ⟨0,0,0⟩
  | fuel+1, m, rate, seed, ws, v, cs, root, a::rest =>
    match Scaled384.replaySC (Scaled.width m) seed ws v a.messages with
    | none => ⟨0,0,0⟩
    | some (s,ws',v',rs) =>
      let n := Scaled.remain m
      let count := Scaled384.stageCount n rate q
      let is := Scaled384.indices n rate count s a.root a.ood
      let leaves := Scaled384.leafDigests a.opening
      let calls := steiner384Calls keccakCompress384 root leaves a.opening.path
      let next := if n = 0 then (⟨0,1,0⟩ : Schedule) else
        let z := Scaled384.continueWith n rate count s cs rs a ws' v'
        stageWork q fuel n (Scaled.grow rate) z.1 z.2.1 z.2.2 [gf192One] a.root rest
      ⟨a.messages.length + 2 + is.length + (if n = 0 then 0 else 1) + next.frames,
        leaves.size + next.rows, calls.length + next.compressions⟩

/-- Work of `Plain.verify` on its input words. Besides the stages there
are the statement digest, the root frame, the value frame, one separation
frame per coordinate and one frame per cubic message. -/
@[expose] def Plain.work (s : CircuitDynamicStatement) (raw : List UInt64) : Option Schedule :=
  if s.admitted then (Plain.parse s raw).map fun p =>
    let log := replayRounds (Plain.initial s p.root) p.messages
    let seed := Plain.bindValues log.1 p.values
    let l := Plain.constraint s log.2 seed p.values
    let w := stageWork s.queries s.depth s.depth 2 seed l.terms l.offset [gf192One] p.root p.stages
    {w with frames := 3 + (List.range s.circuit.depth).length + p.messages.length + w.frames}
  else none

namespace Work
open Steiner384

/-- Recording the calls does not change the decision. -/
private theorem run_log (H : Hash) (rt : Digest384) : ∀ (h : Nat) (q next : List Entry)
    (aux : List Digest384) (cs ds : List Call),
    (run H rt true h q next aux cs).1 = (run H rt false h q next aux ds).1
  | 0, _, _, _, _, _ => by unfold run; try dsimp only
  | h+1, [], next, aux, cs, ds => by
    unfold run
    try dsimp only
    exact run_log H rt h next.reverse [] aux cs ds
  | h+1, (p,x)::xs, next, aux, cs, ds => by
    unfold run
    try dsimp only
    by_cases pair : paired p xs = true
    · simp only [pair, ↓reduceIte]
      exact run_log H rt (h+1) xs.tail _ aux _ _
    · simp only [pair, ↓reduceIte, Bool.false_eq_true]
      cases aux with
      | nil => rfl
      | cons y ys => exact run_log H rt (h+1) xs _ ys _ _
termination_by h q _ _ _ _ => (h, q.length)
decreasing_by all_goals simp_wf <;> (try simp only [List.length_tail]) <;> omega

/-- Each call merges two live positions or spends one auxiliary digest,
and an accepting run ends with at least one live position. -/
private theorem run_calls (H : Hash) (rt : Digest384) : ∀ (h : Nat) (q next : List Entry)
    (aux : List Digest384) (cs : List Call),
    (run H rt true h q next aux cs).1 = true → q ≠ [] ∨ next ≠ [] →
    (run H rt true h q next aux cs).2.length + 1 ≤
      cs.length + q.length + next.length + aux.length
  | 0, q, next, aux, cs, _, live => by
    unfold run
    try dsimp only
    rcases live with l | l
    · have := List.length_pos_iff.mpr l; omega
    · have := List.length_pos_iff.mpr l; omega
  | h+1, [], next, aux, cs, ok, live => by
    unfold run at ok ⊢
    try dsimp only at ok ⊢
    have l : next ≠ [] := live.resolve_left (fun e => e rfl)
    have ih := run_calls H rt h next.reverse [] aux cs ok
      (.inl (fun e => l (List.reverse_eq_nil_iff.mp e)))
    simp only [List.length_reverse, List.length_nil, Nat.add_zero] at ih ⊢
    omega
  | h+1, (p,x)::xs, next, aux, cs, ok, _ => by
    unfold run at ok ⊢
    try dsimp only at ok ⊢
    by_cases pair : paired p xs = true
    · simp only [pair, ↓reduceIte] at ok ⊢
      have ne : xs ≠ [] := by
        rintro rfl
        simp [paired] at pair
      have ih := run_calls H rt (h+1) xs.tail _ aux _ ok (.inr (List.cons_ne_nil _ _))
      have tl : xs.tail.length + 1 = xs.length := by
        have := List.length_pos_iff.mpr ne
        rw [List.length_tail]; omega
      simp only [record, ↓reduceIte, List.length_cons] at ih ⊢
      omega
    · simp only [pair, ↓reduceIte, Bool.false_eq_true] at ok ⊢
      cases aux with
      | nil => cases ok
      | cons y ys =>
        have ih := run_calls H rt (h+1) xs _ ys _ ok (.inr (List.cons_ne_nil _ _))
        simp only [record, ↓reduceIte, List.length_cons] at ih ⊢
        omega
termination_by h q _ _ _ _ _ => (h, q.length)
decreasing_by all_goals simp_wf <;> (try simp only [List.length_tail]) <;> omega

/-- An accepted opening hashes one leaf per index, and its recorded
compressions number at most the indices plus the auxiliary digests,
minus the single root. -/
theorem authentic_calls (w h cnt : Nat) (rt : Digest384) (is : List Nat)
    (a : Scaled384.Opening) (ok : Scaled384.authentic w h cnt rt is a = true) :
    (Scaled384.leafDigests a).size = is.length ∧
    (steiner384Calls keccakCompress384 rt (Scaled384.leafDigests a) a.path).length + 1 ≤
      is.length + a.path.auxHashes.size := by
  simp only [Scaled384.authentic, checkSteiner384, Bool.and_eq_true, beq_iff_eq,
    Scaled.fits_iff] at ok
  obtain ⟨⟨⟨rows,salts⟩,_⟩,⟨_,idx⟩,pass⟩ := ok
  have len : (Scaled384.leafDigests a).size = is.length := by
    simp [Scaled384.leafDigests,rows,salts]
  refine ⟨len,?_⟩
  simp only [verifySteiner384SinglePass, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at pass
  obtain ⟨⟨⟨⟨_,pos⟩,_⟩,_⟩,good⟩ := pass
  have qlen : (queue a.path (Scaled384.leafDigests a)).length = is.length := by
    simp [queue, idx, len]
  have live : queue a.path (Scaled384.leafDigests a) ≠ [] := by
    intro e
    have := congrArg List.length e
    rw [qlen, List.length_nil] at this
    rw [idx, List.size_toArray, this] at pos
    exact Nat.lt_irrefl 0 pos
  have b := run_calls keccakCompress384 rt a.path.height (queue a.path (Scaled384.leafDigests a))
    [] a.path.auxHashes.toList [] ((run_log _ _ _ _ _ _ _ []).trans good) (.inl live)
  unfold steiner384Calls
  simp only [qlen, List.length_nil, Array.length_toList, Nat.zero_add, Nat.add_zero] at b
  exact b

private theorem count_pow (n rate K : Nat) :
    Scaled384.stageCount n rate (2^K) = 2^(min K (n+rate)) := by
  unfold Scaled384.stageCount
  rcases Nat.le_total K (n+rate) with l|l
  · rw [Nat.min_eq_left l, Nat.min_eq_left (Nat.pow_le_pow_right (by decide) l)]
  · rw [Nat.min_eq_right l, Nat.min_eq_right (Nat.pow_le_pow_right (by decide) l)]

/-- On every accepted stage list the counted frames and rows equal the
schedule, and the recorded compressions are at most the schedule. -/
theorem stageWork_le (q K : Nat) (hq : q = 2^K) : ∀ (fuel m rate : Nat) (seed : Digest384)
    (ws : Scaled.Weights) (v : W) (cs : List W) (root : Digest384) (as : List Scaled384.Stage),
    Scaled384.verifyScheduled fuel m rate q seed ws v cs root as = true →
    (stageWork q fuel m rate seed ws v cs root as).frames = (stageSchedule q fuel m rate).frames ∧
      (stageWork q fuel m rate seed ws v cs root as).rows = (stageSchedule q fuel m rate).rows ∧
      (stageWork q fuel m rate seed ws v cs root as).compressions ≤
        (stageSchedule q fuel m rate).compressions
  | 0, _, _, _, _, _, _, _, _, ok => by cases ok
  | _+1, _, _, _, _, _, _, _, [], ok => by cases ok
  | fuel+1, m, rate, seed, ws, v, cs, root, a::rest, ok => by
    rw [Scaled384.verifyScheduled] at ok
    cases he : Scaled384.replaySC (Scaled.width m) seed ws v a.messages with
    | none => rw [he] at ok; cases ok
    | some out =>
      obtain ⟨s,ws',v',rs⟩ := out
      rw [he] at ok
      obtain ⟨auth,tail⟩ := Bool.and_eq_true_iff.mp ok
      have count : Scaled384.stageCount (Scaled.remain m) rate q =
          2^(min K (Scaled.remain m + rate)) := by
        rw [hq]; exact count_pow (Scaled.remain m) rate K
      have msgs := (Scaled384.replaySC_trace he).1
      have idx := Scaled384.indices_length (Scaled.remain m) rate
        (Scaled384.stageCount (Scaled.remain m) rate q) s a.root a.ood
      obtain ⟨rows,calls⟩ := authentic_calls _ _ _ _ _ _ auth
      have size : (Scaled384.indices (Scaled.remain m) rate
          (Scaled384.stageCount (Scaled.remain m) rate q) s a.root a.ood).toArray.size =
          2^(min K (Scaled.remain m + rate)) := by
        rw [List.size_toArray, idx, count]
      have aux := Plain.Budget.path_bound _ _ root _ _ (Bool.and_eq_true_iff.mp auth).2
        (min K (Scaled.remain m + rate)) size (Nat.min_le_right _ _)
      rw [size] at aux
      rw [idx, count] at rows calls
      have paths : (steiner384Calls keccakCompress384 root (Scaled384.leafDigests a.opening)
          a.opening.path).length ≤ 2^(min K (Scaled.remain m + rate)) *
            (Scaled.remain m + rate - Nat.log2 (2^(min K (Scaled.remain m + rate)))) +
            (2^(min K (Scaled.remain m + rate)) - 1) := by
        rw [Nat.log2_two_pow, Nat.mul_comm (2^(min K (Scaled.remain m + rate)))]
        have := Nat.one_le_two_pow (n := min K (Scaled.remain m + rate))
        omega
      rw [stageWork, stageSchedule, he]
      dsimp only at tail ⊢
      rw [msgs, idx, count, rows]
      rw [count] at tail
      by_cases last : Scaled.remain m = 0
      · simp only [last, ↓reduceIte, beq_self_eq_true] at paths ⊢
        exact ⟨trivial, trivial, by omega⟩
      · have nb : (Scaled.remain m == 0) = false := beq_eq_false_iff_ne.mpr last
        simp only [last, nb, ↓reduceIte, Bool.false_eq_true] at tail ⊢
        obtain ⟨f,r,c⟩ := stageWork_le q K hq fuel _ _ _ _ _ _ _ rest tail
        exact ⟨by rw [f], by rw [r], Nat.add_le_add paths c⟩

end Work

/-- Measured work of the executable `Plain.verify` on any accepted input:
the frames and rows it computes equal `verifierSchedule`, and its Merkle
compressions are at most the schedule, with equality exactly when every
opening uses the full `(h - log₂ q) · q` auxiliary digests. -/
theorem Plain.verify_work (s : CircuitDynamicStatement) (raw : List UInt64)
    (ok : Plain.verify s raw = true) :
    ∃ w, Plain.work s raw = some w ∧ w.frames = (verifierSchedule s).frames ∧
      w.rows = (verifierSchedule s).rows ∧ w.compressions ≤ (verifierSchedule s).compressions := by
  obtain ⟨e,h,_⟩ := (Plain.verify_iff s raw).mp ok
  unfold Plain.operands at h
  split at h
  case isFalse => contradiction
  rename_i adm
  obtain ⟨p,parsed,op⟩ := Option.bind_eq_some_iff.mp h
  unfold Plain.openColumns at op
  dsimp only at op
  split at op
  case isFalse => contradiction
  rename_i whir
  have len := Plain.parse_length s raw p parsed
  obtain ⟨f,r,c⟩ := Work.stageWork_le s.queries s.logQueries rfl _ _ _ _ _ _ _ _ _ whir
  rw [Plain.work, ite_eq_left adm, parsed, Option.map_some]
  refine ⟨_, rfl, ?_, r, c⟩
  dsimp only
  simp only [verifierSchedule, List.length_range, len]
  rw [f]
  omega

/-- The packet width, and the measured work of the executable root verifier
on every accepted packet, depend on the registration only. The frames and
rows the verifier computes are exactly those of `verifierSchedule` of the
unspecialized join statement, and its compressions are at most it. Neither
the frontier, nor the depth or width of the tree below the root, enters.
Data-dependent early rejection and machine timing are outside this statement. -/
theorem verifySuccinctRoot_cost_independent_of_depth (r : Registration ν k)
    (x y : RootFrontier ν k) (a b : RootProof r) :
    (encodeRoot r x a).length =
      (frontWidth ν k + Plain.proofWords (joinStatement r #[])) * 8 ∧
    (encodeRoot r y b).length = (encodeRoot r x a).length ∧
    ((verifySuccinctRoot r x a).passed = true →
      ∃ w, Plain.work (statement r x) a.words.toList = some w ∧
        w.frames = (verifierSchedule (joinStatement r #[])).frames ∧
        w.rows = (verifierSchedule (joinStatement r #[])).rows ∧
        w.compressions ≤ (verifierSchedule (joinStatement r #[])).compressions) ∧
    x.pending.length ≤ k ∧ y.pending.length ≤ k := by
  have bound (f : RootFrontier ν k) : f.pending.length ≤ k := by
    simpa [RootFrontier.pending] using List.length_filterMap_le id f.slots.toList
  have work (ok : (verifySuccinctRoot r x a).passed = true) := by
    simp only [AlgebraicRootChecks.passed, verifySuccinctRoot, Bool.and_eq_true] at ok
    exact Plain.verify_work (statement r x) a.words.toList ok.1.2
  simp only [encodeRoot, wordsLE_len, List.length_append, RootFrontier.width,
    Array.length_toList, RootProof.capacity]
  exact ⟨trivial,trivial,work,bound x,bound y⟩

inductive ChildProof (r : Registration ν k) where
  | wallet (raw : ByteArray)
  | join (p : RootProof r)

structure Child (r : Registration ν k) where
  front : RootFrontier ν k
  proof : ChildProof r

variable {r : Registration ν k}

@[expose] def Child.isJoin (c : Child r) : Bool :=
  match c.proof with
  | .wallet _ => false
  | .join _ => true

@[expose] def Child.key (c : Child r) :=
  r.leaves.find? (fun a => a.vk == c.front.programVk)

/-- The wallet verifier checks its ordinary two-bank byte proof. Only
the five terminal operands and the authenticated header enter the parent's
algebra. Move the additive SealC correction to the running-value side. -/
@[expose] def walletOperands (s : CircuitDynamicStatement) (raw : ByteArray) :
    Option Plain.Equation := do
  let p ← decodeCircuit384 s raw
  guard (verifyCircuitDynamic384 s p)
  let init := beginProof s p.root
  let tr := (replayRounds init p.messages).2
  let w := eqAt gf192RingModel (separation s.circuit.depth init) (atPoint gf192RingModel tr)
  let v := p.opening.hats
  return (v.1,v.2.1,v.2.2,w,
    gf192AddExec (replay gf192RingModel gf192Zero tr) p.opening.correction)

@[expose] def Child.open (c : Child r) : Option Plain.Equation :=
  if c.front.canonical && recognizes r (joinBookVk r) c.isJoin c.front.programVk then
    match c.proof with
    | .wallet raw => c.key.bind fun a => walletOperands (a.statement c.front) raw
    | .join p => Plain.operands (statement r c.front) p.words.toList
  else none

@[expose] def Child.ports (c : Child r) (e : Plain.Equation) : List W :=
  let bit := fun b : Bool => if b then gf192One else gf192Zero
  c.front.words.map embed ++ [bit c.isJoin] ++
    r.leaves.map (fun a => bit (!c.isJoin && a.vk == c.front.programVk)) ++
    [e.1,e.2.1,e.2.2.1,e.2.2.2.1,e.2.2.2.2]

structure JoinWitness (r : Registration ν k) where
  left : Child r
  right : Child r
  ms : Receipt W

@[expose] def childFrame (c : Child r) : List UInt64 :=
  (if c.isJoin then 2 else 0) :: c.front.words

@[expose] def joinSeed (l h : Child r) :=
  let a := CircuitFS.step default leftTag (childFrame l)
  let b := CircuitFS.step a rightTag (childFrame h)
  CircuitFS.step b pairTag (digest (joinBookVk r))

/-- Only actual frames with the same domain tag are compared. -/
@[expose] def FrameCollision (tag : UInt64) (s t : Digest384) (x y : List UInt64) : Prop :=
  (s ≠ t ∨ x ≠ y) ∧ CircuitFS.step s tag x = CircuitFS.step t tag y

@[expose] def SeedCollision (a b c d : Child r) : Prop :=
  let l := CircuitFS.step default leftTag (childFrame a)
  let u := CircuitFS.step default leftTag (childFrame c)
  let h := CircuitFS.step l rightTag (childFrame b)
  let v := CircuitFS.step u rightTag (childFrame d)
  let key := digest (joinBookVk r)
  FrameCollision leftTag default default (childFrame a) (childFrame c) ∨
  FrameCollision rightTag l u (childFrame b) (childFrame d) ∨
  FrameCollision pairTag h v key key

theorem joinSeed_binding (a b c d : Child r) (eq : joinSeed a b = joinSeed c d) :
    (childFrame a = childFrame c ∧ childFrame b = childFrame d) ∨ SeedCollision a b c d := by
  let l := CircuitFS.step default leftTag (childFrame a)
  let u := CircuitFS.step default leftTag (childFrame c)
  let h := CircuitFS.step l rightTag (childFrame b)
  let v := CircuitFS.step u rightTag (childFrame d)
  by_cases hv : h = v
  · by_cases lu : l = u
    · by_cases ac : childFrame a = childFrame c
      · by_cases bd : childFrame b = childFrame d
        · exact .inl ⟨ac,bd⟩
        · exact .inr (.inr (.inl ⟨.inr bd,hv⟩))
      · exact .inr (.inl ⟨.inr ac,lu⟩)
    · exact .inr (.inr (.inl ⟨.inl lu,hv⟩))
  · exact .inr (.inr (.inr ⟨.inl hv,eq⟩))

@[expose] def joinJobs (l h : Child r) := align l.front.pending h.front.pending

@[expose] def joinWitness (l h : Child r) : JoinWitness r :=
  ⟨l,h,(proposeJobsFS384 r.keys [] (joinSeed l h) (joinJobs l h)).messages⟩

@[expose] def joinReplay (w : JoinWitness r) :=
  checkJobsFS384 [] (joinSeed w.left w.right) (joinJobs w.left w.right) w.ms

@[expose] def mergeWires (e : Merge W ν) : List W :=
  let coords := fun c : Claim W ν => List.ofFn c.alpha ++ List.ofFn c.beta
  [e.left.gamma,e.right.gamma,e.rho,e.gamma] ++
    (e.tr.zip ((coords e.left).zip (coords e.right))).flatMap fun
      | (((a,b),x),u,v) => [a,b,x,u,v]

@[expose] def parent (w : JoinWitness r) (z : Replay W ν) : RootFrontier ν k :=
  let l := w.left.front
  let h := w.right.front
  ⟨joinBookVk r, joinCompress256 w.left.isJoin w.right.isJoin l.inputsDigest h.inputsDigest,
    l.ramPreRoot, h.ramPostRoot, packSlots k z.pending⟩

@[expose] def portValues (w : JoinWitness r) (z : Replay W ν) (a b : Plain.Equation) :
    List W :=
  let f := parent w z
  w.left.ports a ++ w.right.ports b ++
    ((digest f.inputsDigest ++ f.slots.toList.flatMap slotWords).map embed) ++
    z.events.flatMap mergeWires ++ List.replicate ((k-z.events.length)*(4+10*ν)) gf192Zero

structure NodeRun (r : Registration ν k) where
  front : RootFrontier ν k
  events : List (Merge W ν)
  assignment : Array W

/-- Execute both child proof readers and all local obligations. There is
no recursive call. In particular, joining two already proved receipts
does not require their children or their private wallet assignments. -/
@[expose] def runPorts (w : JoinWitness r) : Option (NodeRun r) := do
  let a ← w.left.open
  let b ← w.right.open
  let z ← joinReplay w
  let f := parent w z
  if Plain.equation a && Plain.equation b && z.rest.isEmpty &&
      decide (z.pending.length ≤ k) && decide (z.events.length ≤ k) &&
      f.canonical && w.left.front.ramPostRoot == w.right.front.ramPreRoot then
    let ports := portValues w z a b
    let inputs := (f.words.map embed) ++ ports
    let prog := {Kernel.program r with shell := nodeShell w.left.front w.right.front f}
    let run := evalTwoStratum (joinCompress256 w.left.isJoin w.right.isJoin) keccakDuplexSponge
      (plainReceiverAlg gf192RingModel)
      initVerifyShellState inputs prog
    if Scaled.fits (Kernel.portWidth r) ports && checkVProgWellScoped inputs.length prog.vops &&
        run.accepted then
      return ⟨f,z.events,ports.toArray ++ opticWires gf192RingModel inputs prog.vops⟩
    else none
  else none

@[expose] def proveJoin (w : JoinWitness r) : Option (RootFrontier ν k × RootProof r) := do
  let u ← runPorts w
  let raw ← Plain.prove (statement r u.front) u.assignment
  if h : raw.length = Plain.proofWords (joinStatement r #[]) then
    return (u.front,⟨raw.toArray, by simpa using h⟩)
  else none

@[expose] def asChild (p : RootFrontier ν k × RootProof r) : Child r := ⟨p.1,.join p.2⟩

/-! ## What is certified by a tree of local executions

The history and pre-challenge observations are extraction data only.
The algebraic proof by itself does not supply a history. -/

@[expose] def Child.checked (c : Child r) : Prop :=
  ∃ a, c.open = some a ∧ Plain.equation a = true

theorem runPorts_spec (w : JoinWitness r) (u : NodeRun r) (ok : runPorts w = some u) :
    w.left.checked ∧ w.right.checked ∧
    w.left.front.ramPostRoot = w.right.front.ramPreRoot ∧
    ∃ z, joinReplay w = some z ∧ z.rest = [] ∧ z.pending.length ≤ k ∧
      u.front = parent w z ∧ u.events = z.events := by
  simp only [runPorts, Option.bind_eq_bind, Option.bind_eq_some_iff] at ok
  obtain ⟨a,ha,b,hb,z,hz,ok⟩ := ok
  split at ok
  · rename_i h
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.isEmpty_iff] at h
    obtain ⟨⟨⟨⟨⟨⟨ea,eb⟩,rest⟩,fit⟩,_⟩,_⟩,ram⟩ := h
    split at ok
    · cases ok
      exact ⟨⟨a,ha,ea⟩,⟨b,hb,eb⟩,ram,z,hz,rest,fit,rfl,rfl⟩
    · cases ok
  · cases ok

/-- A local opening of the proof's single commitment to the actual
assignment produced by the two child readers. No equality to honest
prover bytes or choice of the prover's messages is assumed. -/
@[expose] def PortOpening (w : JoinWitness r) (f : RootFrontier ν k) (p : RootProof r) : Prop :=
  ∃ u, runPorts w = some u ∧ u.front = f ∧
    ∃ arg, Plain.parse (statement r f) p.words.toList = some arg ∧
      arg.root = (Scaled384.commit (statement r f).depth 2
        [fun i => u.assignment[i]?.getD gf192Zero]).tree.root

theorem join_zero_inner_masks (s : CircuitDynamicStatement) (w : Array W) :
    (Plain.make s w).root =
      (Scaled384.commit s.depth 2 [fun i : Nat => w[i]?.getD gf192Zero]).tree.root ∧
    Plain.noPads = ⟨fun _ => (gf192Zero,gf192Zero,gf192Zero),(gf192Zero,gf192Zero,gf192Zero)⟩ :=
  by
    constructor
    · dsimp only [Plain.make]
    · rfl

private theorem produced (s : CircuitDynamicStatement) (w : Array W) (raw : List UInt64)
    (ok : Plain.prove s w = some raw) :
    Plain.verify s raw = true ∧ Plain.parse s raw = some (Plain.make s w) := by
  have h : s.admitted = true ∧ w.size = s.numWires ∧
      s.circuit.evalClear gf192RingModel s.pubInputs w = true := by
    unfold Plain.prove at ok
    split at ok
    · rename_i h
      simp only [Bool.and_eq_true,decide_eq_true_eq] at h
      exact ⟨h.1.1,h.1.2,h.2⟩
    · cases ok
  obtain ⟨b,hb,_,honest⟩ := Plain.prove_complete s w h.1 h.2.1 h.2.2
  exact Option.some.inj (hb.symm.trans ok) ▸ honest

theorem proveJoin_ports (w : JoinWitness r) (f : RootFrontier ν k) (p : RootProof r)
    (made : proveJoin w = some (f,p)) :
    PortOpening w f p ∧ Plain.verify (statement r f) p.words.toList = true := by
  simp only [proveJoin, Option.bind_eq_bind, Option.bind_eq_some_iff] at made
  obtain ⟨u,hu,raw,proof,h⟩ := made
  split at h
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
    obtain ⟨pass,rd⟩ := produced _ _ _ proof
    simp only [PortOpening]
    exact ⟨⟨u,hu,rfl,_,rd,(join_zero_inner_masks _ _).1⟩,pass⟩
  · cases h

/-- A root on its own certifies the compiled algebraic relation up to
the concrete WHIR, terminal batch and cubic events. The verifier has
no access to the eliminated ports. -/
theorem verifySuccinctRoot_cover (f : RootFrontier ν k) (p : RootProof r)
    (bank : Scaled.Tab) (d : Scaled384.Decoder) (ok : (verifySuccinctRoot r f p).passed = true) :
    f.programVk = joinBookVk r ∧ f.canonical = true ∧ AllValid r.keys f.pending ∧
      ((statement r f).circuit.evalClear gf192RingModel (statement r f).pubInputs
        (Plain.wires (statement r f) bank) = true ∨
       ∃ arg, Plain.parse (statement r f) p.words.toList = some arg ∧
         Plain.Bad (statement r f) arg bank d) := by
  simp only [AlgebraicRootChecks.passed,verifySuccinctRoot, Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨⟨vk,canon⟩,pass⟩,paid⟩ := ok
  exact ⟨vk,canon,fun c hc => (discharge_iff _ _).mp (List.all_eq_true.mp paid c hc),
    Plain.verify_cover (statement r f) p.words.toList bank d pass⟩

theorem wallet_checked (f : RootFrontier ν k) (raw : ByteArray)
    (ok : Child.checked (r := r) ⟨f,.wallet raw⟩) :
    ∃ a, r.leaves.find? (fun a => a.vk == f.programVk) = some a ∧
      a.vk = f.programVk ∧ verifyCircuitBytes384 (a.statement f) raw = true := by
  obtain ⟨e,h,_⟩ := ok
  simp only [Child.open] at h
  split at h
  · obtain ⟨a,hit,read⟩ := Option.bind_eq_some_iff.mp h
    change r.leaves.find? (fun a => a.vk == f.programVk) = some a at hit
    have check := List.find?_some hit
    refine ⟨a,hit,beq_iff_eq.mp check,?_⟩
    apply (verifyCircuitBytes384_iff _ _).mpr
    unfold walletOperands at read
    obtain ⟨p,parsed,rest⟩ := Option.bind_eq_some_iff.mp read
    refine ⟨p,parsed,?_⟩
    by_cases hp : verifyCircuitDynamic384 (a.statement f) p = true
    · exact hp
    · simp [guard,hp] at rest
      cases rest
  · contradiction

inductive History (r : Registration ν k) where
  | wallet (front : RootFrontier ν k) (raw : ByteArray) (log : PreChallenge384)
  | join (l h : History r) (ms : Receipt W) (front : RootFrontier ν k) (p : RootProof r)

namespace History

@[expose] def tip : History r → Child r
  | .wallet f raw _ => ⟨f,.wallet raw⟩
  | .join _ _ _ f p => ⟨f,.join p⟩

/-- Provenance of the private ports, separate from collision resistance.
The requirement includes the actual child bytes at each join. -/
@[expose] def OpenedShellPorts : History r → Prop
  | .wallet .. => True
  | .join l h ms f p =>
    PortOpening ⟨l.tip,h.tip,ms⟩ f p ∧ l.OpenedShellPorts ∧ h.OpenedShellPorts

/-- The tree of input digests: the wallet headers at the leaves. -/
@[expose] def inputs : History r → InputTree
  | .wallet f _ _ => .leaf f.inputsDigest
  | .join l h .. => .node l.inputs h.inputs

@[expose] def inputRoot (t : History r) : Hash256 := t.inputs.root

theorem inputs_isJoin (t : History r) : t.inputs.isJoin = t.tip.isJoin := by
  cases t <;> rfl

@[expose] def Continuous : History r → Prop
  | .wallet .. => True
  | .join l h _ f _ =>
    f.ramPreRoot = l.tip.front.ramPreRoot ∧ f.ramPostRoot = h.tip.front.ramPostRoot ∧
    l.tip.front.ramPostRoot = h.tip.front.ramPreRoot ∧ l.Continuous ∧ h.Continuous

theorem ordered (t : History r) (ran : t.OpenedShellPorts) :
    t.tip.front.inputsDigest = t.inputRoot ∧ t.Continuous := by
  induction t with
  | wallet => exact ⟨rfl,trivial⟩
  | join l h ms f p il ih =>
    obtain ⟨made,ll,lh⟩ := ran
    obtain ⟨u,run,rfl,_⟩ := made
    obtain ⟨_,_,ram,z,_,_,_,front,_⟩ := runPorts_spec _ _ run
    obtain ⟨dl,cl⟩ := il ll
    obtain ⟨dh,ch⟩ := ih lh
    simp only [tip,Continuous,front]
    refine ⟨?_,rfl,rfl,ram,cl,ch⟩
    change joinCompress256 l.tip.isJoin h.tip.isJoin l.tip.front.inputsDigest
      h.tip.front.inputsDigest = joinCompress256 l.inputs.isJoin h.inputs.isJoin l.inputRoot h.inputRoot
    rw [dl,dh,inputs_isJoin,inputs_isJoin]

@[expose] def Extracted : History r → Prop
  | .wallet f raw log =>
    AllValid r.keys f.pending ∧
    ∃ a, r.leaves.find? (fun a => a.vk == f.programVk) = some a ∧ a.vk = f.programVk ∧
      ∃ p w, decodeCircuit384 (a.statement f) raw = some p ∧
        extractCircuitWitness384 (a.statement f) p.root log = some w ∧
        ValidCircuitWitness (a.statement f) w = true
  | .join l h _ f _ =>
    f.programVk = joinBookVk r ∧ AllValid r.keys f.pending ∧ l.Extracted ∧ h.Extracted

@[expose] def Charge (d : Scaled384.Decoder) : History r → Prop
  | .wallet f raw log =>
    ∃ a, r.leaves.find? (fun a => a.vk == f.programVk) = some a ∧
      ∃ p, decodeCircuit384 (a.statement f) raw = some p ∧
        (AlgebraicCharge (a.statement f) p log ∨ RecursiveCharge (a.statement f) p log d)
  | .join l h ms _ _ =>
    (∃ z, joinReplay ⟨l.tip,h.tip,ms⟩ = some z ∧ ∃ e ∈ z.events, e.Bad r.keys) ∨
      l.Charge d ∨ h.Charge d

/-- The induction transfers the actual pending claims back through every
matching job, including unmatched keys on either side. Each wallet is
decoded with its own pre-challenge log. -/
theorem extract (t : History r) (d : Scaled384.Decoder)
    (ran : t.OpenedShellPorts) (ok : t.tip.checked) (v : AllValid r.keys t.tip.front.pending)
    (clean : ¬ t.Charge d) : t.Extracted := by
  induction t with
  | wallet f raw log =>
    obtain ⟨a,hit,key,pass⟩ := wallet_checked f raw ok
    obtain ⟨p,parsed,good | bad⟩ := verifyCircuitBytes384_cover _ raw log d pass
    · obtain ⟨w,hw,sat⟩ := good
      exact ⟨v,a,hit,key,p,w,parsed,hw,sat⟩
    · exact False.elim (clean ⟨a,hit,p,parsed,bad⟩)
  | join l h ms f p il ih =>
    obtain ⟨made,ll,lh⟩ := ran
    obtain ⟨u,run,rfl,_⟩ := made
    obtain ⟨ol,oh,_,z,hz,_,fit,front,_⟩ := runPorts_spec _ _ run
    have zv : AllValid r.keys z.pending := by
      change AllValid r.keys u.front.pending at v
      rw [front,RootFrontier.pending] at v
      change AllValid r.keys ((packSlots k z.pending).toList.filterMap id) at v
      rwa [packSlots_exact z.pending fit] at v
    have good : ∀ e ∈ z.events, ¬ e.Bad r.keys :=
      fun e he bad => clean (.inl ⟨z,hz,e,he,bad⟩)
    have back := (checkJobsFS384_spec r.keys [] (joinSeed l.tip h.tip) (joinJobs l.tip h.tip)
      ms z hz).2.2.2 zv good
    obtain ⟨vl,vh⟩ := (align_all (Holds r.keys) l.tip.front.pending h.tip.front.pending).mp back
    exact ⟨congrArg RootFrontier.programVk front,v,
      il ll ol vl (fun b => clean (.inr (.inl b))),
      ih lh oh vh (fun b => clean (.inr (.inr b)))⟩

end History

namespace History

/-- The join compressions of the input tree, with their child kinds. -/
@[expose] def calls (t : History r) : List JoinInput := t.inputs.calls

@[expose] def leaves (t : History r) : List Hash256 := t.inputs.leaves

@[expose] def sameShape : History r → History r → Prop
  | .wallet .., .wallet .. => True
  | .join l h .., .join u v .. => l.sameShape u ∧ h.sameShape v
  | _, _ => False

theorem sameShape_of_inputs (t u : History r) (eq : t.inputs = u.inputs) : t.sameShape u := by
  induction t generalizing u with
  | wallet => cases u with
    | wallet => trivial
    | join => cases eq
  | join l h _ _ _ il ih => cases u with
    | wallet => cases eq
    | join a b _ _ _ =>
      obtain ⟨el,eh⟩ := InputTree.node.inj eq
      exact ⟨il a el,ih b eh⟩

end History

@[expose] def InBookShellSound (t u : History r) : Prop :=
  ¬ JoinCollision t.calls u.calls

/-- Two histories of the same kind with equal input roots have one input
tree: the same shape and the same ordered wallet digests. Otherwise their
compressions contain a join collision. The shape is a conclusion. -/
theorem input_binding (t u : History r) (kind : t.tip.isJoin = u.tip.isJoin)
    (same : t.inputRoot = u.inputRoot) :
    (t.inputs = u.inputs ∧ t.sameShape u ∧ t.leaves = u.leaves) ∨
      JoinCollision t.calls u.calls := by
  rw [← t.inputs_isJoin, ← u.inputs_isJoin] at kind
  exact (InputTree.binding t.inputs u.inputs kind same).imp_left fun eq =>
    ⟨eq,History.sameShape_of_inputs t u eq,congrArg InputTree.leaves eq⟩

/-- An accepted root plus its linked private executions yields all
registered leaf witnesses or a specific replay event. Any other join
history opening the same root has the same shape and the same ordered
wallet digests, or supplies a join collision. The premise 'ran' is
essential even with ideal compression. -/
theorem verifySuccinctRoot_tree_of_shell_openings (f : RootFrontier ν k) (p : RootProof r)
    (t : History r) (top : t.tip = asChild (f,p)) (ran : t.OpenedShellPorts)
    (d : Scaled384.Decoder) (ok : (verifySuccinctRoot r f p).passed = true) :
    f.inputsDigest = t.inputRoot ∧ t.Continuous ∧
    (t.Extracted ∨ t.Charge d) ∧
    ∀ u : History r, u.tip.isJoin = true → u.inputRoot = f.inputsDigest →
      (t.sameShape u ∧ t.leaves = u.leaves) ∨ JoinCollision t.calls u.calls := by
  simp only [AlgebraicRootChecks.passed,verifySuccinctRoot, Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨⟨vk,canon⟩,pass⟩,paid⟩ := ok
  obtain ⟨root,ram⟩ := t.ordered ran
  rw [top] at root
  change f.inputsDigest = t.inputRoot at root
  refine ⟨root,ram,?_,?_⟩
  · by_cases hit : t.Charge d
    · exact .inr hit
    left
    refine t.extract d ran ?_ ?_ hit
    · rw [top]
      obtain ⟨a,ha,ea⟩ := (Plain.verify_iff _ _).mp pass
      refine ⟨a,?_,ea⟩
      have recg : recognizes r (joinBookVk r) true f.programVk = true := by
        simp [recognizes,vk]
      simp [asChild, Child.open, Child.isJoin, canon, recg, ha]
    · rw [top]
      exact fun c hc => (discharge_iff _ _).mp (List.all_eq_true.mp paid c hc)
  · intro u kind same
    have tj : t.tip.isJoin = true := by rw [top]; rfl
    exact (input_binding t u (tj.trans kind.symm) (root.symm.trans same.symm)).imp_left
      fun h => h.2

/-- Wallet proofs can be replaced without changing any public parent
field. The tapes and opening logs may differ. The two runs carry the
same child frames, so the ordered replay yields the same pending slots. -/
@[expose] def walletPair (r : Registration ν k) (f g : RootFrontier ν k)
    (a b : ByteArray) : JoinWitness r :=
  joinWitness ⟨f,.wallet a⟩ ⟨g,.wallet b⟩

@[expose] def pairHistory (f g : RootFrontier ν k) (a b : ByteArray)
    (la lb : PreChallenge384) (out : RootFrontier ν k) (p : RootProof r) : History r :=
  .join (.wallet f a la) (.wallet g b lb) (walletPair r f g a b).ms out p

theorem wallet_pair_openings (f g x y : RootFrontier ν k)
    (a b c e : ByteArray) (la lb lc le : PreChallenge384) (p q : RootProof r)
    (left : proveJoin (walletPair r f g a b) = some (x,p))
    (right : proveJoin (walletPair r f g c e) = some (y,q)) :
    let u := pairHistory f g a b la lb x p
    let v := pairHistory f g c e lc le y q
    u.OpenedShellPorts ∧ v.OpenedShellPorts ∧ u.sameShape v ∧
      InBookShellSound u v ∧ x = y := by
  intro u v
  have ol := (proveJoin_ports _ _ _ left).1
  have oright := (proveJoin_ports _ _ _ right).1
  have paired : u.sameShape v := by simp [u,v,pairHistory,History.sameShape]
  have sound : InBookShellSound u v := by
    simp [InBookShellSound,u,v,pairHistory,History.calls,History.inputs,InputTree.calls,
      JoinCollision]
  have opened (a b : ByteArray) (la lb : PreChallenge384) (x : RootFrontier ν k)
      (p : RootProof r) (o : PortOpening (walletPair r f g a b) x p) :
      (pairHistory f g a b la lb x p).OpenedShellPorts := by
    simp only [pairHistory,History.OpenedShellPorts,History.tip,and_true]
    exact o
  refine ⟨opened _ _ _ _ _ _ ol,opened _ _ _ _ _ _ oright,paired,sound,?_⟩
  obtain ⟨j,hj,rfl,_⟩ := ol
  obtain ⟨k',hk,rfl,_⟩ := oright
  obtain ⟨_,_,_,z,hz,_,_,fj,_⟩ := runPorts_spec _ _ hj
  obtain ⟨_,_,_,z',hz',_,_,fk,_⟩ := runPorts_spec _ _ hk
  have same : joinReplay (walletPair r f g a b) = joinReplay (walletPair r f g c e) := rfl
  rw [← same,hz] at hz'
  cases hz'
  rw [fj,fk]
  rfl

/-! ## Transparent parents as postprocessing of blinded wallet bytes -/

/-- Includes every private ancestor input, not just the final proof. -/
abbrev View (r : Registration ν k) :=
  List (JoinWitness r × (RootFrontier ν k × RootProof r))

@[expose] def ascend (c : Child r) : List (Bool × Child r) → Option (View r)
  | [] => some []
  | (right,sibling)::path => do
    let w := if right then joinWitness sibling c else joinWitness c sibling
    let p ← proveJoin w
    let rest ← ascend (asChild p) path
    return (w,p) :: rest

set_option exponentiation.threshold 384 in
/-- Postprocessing keeps the leaf ROM bound for any number of ancestors
and any fixed sibling proofs. It includes failure and rejection outcomes.
This is the ideal pad experiment, with the same observer query budget. -/
theorem wallet_ancestors_tv (key : LeafKey) (f : RootFrontier ν k)
    (path : List (Bool × Child r)) (a b : CircuitDynamicWitness)
    (ha : ValidCircuitWitness (key.statement f) a = true)
    (hb : ValidCircuitWitness (key.statement f) b = true)
    (rest : Scaled384.SaltSource) (u : Scaled.Tab × Scaled.Tab)
    (hw : ∀ i < (key.statement f).numWires, u.1 i = a.privWires[i]?.getD gf192Zero)
    {d : Nat} (encode : Scaled.Payload → Fin d)
    (A : Option (View r) → Stage0Rom.Test (2^384) (Stage0Rom.domain (key.statement f) d) (2^384))
    {qInit qRo : Nat}
    (budget : ∀ v, Aurora.Prob.OwlAgility.WithinBudget ⟨qInit,qRo⟩ (A v)) :
    let s := key.statement f
    let obs : Stage0Rom.Distinguisher s d := fun _ p =>
      A (ascend ⟨f,.wallet (encodeCircuit384 s p)⟩ path)
    let N := Stage0Rom.count s
    let n := N - Scaled384.stageCount (Scaled.remain s.depth) 2 s.queries
    Aurora.Prob.FinProb.QProb.le (Aurora.Prob.FinProb.SampleDist.tv
      (Stage0Rom.realRo s a rest u encode obs) (Stage0Rom.idealRo s a b rest u encode obs))
      (Aurora.Prob.OwlAgility.roPrfAdvBound (N * (N - 1) / 2 + n * qRo) (2^384)
        Stage0Rom.positive) :=
  blinded_whole_bytes_tv (key.statement f) a b ha hb rest u hw encode
    (fun bytes => A (ascend ⟨f,.wallet bytes⟩ path)) (qInit := qInit) (qRo := qRo)
      (fun _ => budget _)

set_option exponentiation.threshold 384 in
/-- Specialization of `wallet_ancestors_tv` to the canonical injective
`Stage0Rom.encodeStage0Row (Scaled.width (key.statement f).depth)`, eliminating any
unconstrained caller-supplied `encode` parameter. -/
theorem wallet_ancestors_tv_stage0Row (key : LeafKey) (f : RootFrontier ν k)
    (path : List (Bool × Child r)) (a b : CircuitDynamicWitness)
    (ha : ValidCircuitWitness (key.statement f) a = true)
    (hb : ValidCircuitWitness (key.statement f) b = true)
    (rest : Scaled384.SaltSource) (u : Scaled.Tab × Scaled.Tab)
    (hw : ∀ i < (key.statement f).numWires, u.1 i = a.privWires[i]?.getD gf192Zero)
    (A : Option (View r) →
      Stage0Rom.Test (2^384)
        (Stage0Rom.domain (key.statement f)
          (Stage0Rom.stage0RowCard (Scaled.width (key.statement f).depth))) (2^384))
    {qInit qRo : Nat}
    (budget : ∀ v, Aurora.Prob.OwlAgility.WithinBudget ⟨qInit, qRo⟩ (A v)) :
    let s := key.statement f
    let encode := Stage0Rom.encodeStage0Row (Scaled.width s.depth)
    let obs : Stage0Rom.Distinguisher s (Stage0Rom.stage0RowCard (Scaled.width s.depth)) :=
      fun _ p => A (ascend ⟨f, .wallet (encodeCircuit384 s p)⟩ path)
    let N := Stage0Rom.count s
    let n := N - Scaled384.stageCount (Scaled.remain s.depth) 2 s.queries
    Aurora.Prob.FinProb.QProb.le (Aurora.Prob.FinProb.SampleDist.tv
      (Stage0Rom.realRo s a rest u encode obs) (Stage0Rom.idealRo s a b rest u encode obs))
      (Aurora.Prob.OwlAgility.roPrfAdvBound (N * (N - 1) / 2 + n * qRo) (2^384)
        Stage0Rom.positive) :=
  wallet_ancestors_tv key f path a b ha hb rest u hw
    (Stage0Rom.encodeStage0Row (Scaled.width (key.statement f).depth)) A budget

/-- An inhabited run is checked on the exact inputs of the induction.
All extraction data stays with this regression runner. -/
structure CheckedJoin (r : Registration ν k) where
  history : History r
  packet : RootFrontier ν k × RootProof r
  top : history.tip = asChild packet
  linked : history.OpenedShellPorts
  accepted : (verifySuccinctRoot r packet.1 packet.2).passed = true

@[expose] def witnessedJoin (l h : History r) (ll : l.OpenedShellPorts) (lh : h.OpenedShellPorts) :
    Option (CheckedJoin r) :=
  let w := joinWitness l.tip h.tip
  match made : proveJoin w with
  | none => none
  | some (f,p) =>
    if pass : (verifySuccinctRoot r f p).passed then
      some ⟨.join l h w.ms f p,(f,p),rfl,⟨(proveJoin_ports w f p made).1,ll,lh⟩,pass⟩
    else none

theorem CheckedJoin.extraction (c : CheckedJoin r) (d : Scaled384.Decoder) :
    c.packet.1.inputsDigest = c.history.inputRoot ∧ c.history.Continuous ∧
    (c.history.Extracted ∨ c.history.Charge d) := by
  obtain ⟨ordered,ram,ex,_⟩ :=
    verifySuccinctRoot_tree_of_shell_openings c.packet.1 c.packet.2 c.history c.top c.linked d c.accepted
  exact ⟨ordered,ram,ex⟩

namespace Regression

/-- Two nonzero factors and the XOR of two consecutive RAM cells.
The prover has both factor orders for the same public statement. -/
@[expose] def walletKey : LeafKey :=
  let cell := fun i => SparseAffine.mk gf192Zero [] [(i,gf192One)]
  let input := fun i => SparseAffine.mk gf192Zero [(i,gf192One)] []
  let sum := SparseAffine.mk gf192Zero [] [(0,gf192One),(1,gf192One)]
  let change := SparseAffine.mk gf192Zero [(8,gf192One),(12,gf192One)] []
  let one := SparseAffine.mk gf192One [] []
  ⟨⟨[⟨cell 0,cell 1,input 4⟩,⟨sum,one,input 5⟩,⟨change,one,input 6⟩],frontWidth 1 2⟩,
    2,testLogQueries,[]⟩

@[expose] def matrix : RouterKey 1 := .regular ⟨0,0,2,1,1,false⟩

@[expose] def reg : Registration 1 2 :=
  let keys : Registry 1 := ⟨pocketSpec,[matrix].filterMap fun a =>
    registerGear pocketSpec a (pocketGear a)⟩
  ⟨[walletKey],keys,testLogQueries⟩

@[expose] def front (i : UInt64) : RootFrontier 1 2 :=
  let x := if i % 2 == 0 then gf192Zero else gf192One
  let c : Claim W 1 := ⟨matrix.vk,fun _ => x,fun _ => x,gf192One⟩
  ⟨walletKey.vk,⟨6,1,i ^^^ (i+1),i⟩,⟨i,0,0,0⟩,⟨i+1,0,0,0⟩,packSlots 2 [c]⟩

@[expose] def wallet (i : UInt64) : Option { t : History reg // t.OpenedShellPorts } := do
  let f := front i
  let wit := if i % 2 == 0 then #[embed 2, embed 3] else #[embed 3, embed 2]
  let s := walletKey.statement f
  let w : CircuitDynamicWitness := ⟨wit,⟨1,2,3,4,5,i⟩⟩
  let raw ← proveCircuitBytes384 s w
  let o := Scaled384.commitSalted s.depth 2 (witnessSalts w 0)
    [(witnessBank s w).read,(maskBank s w).read]
  let log := PreChallenge384.ofOracle o
  let p ← decodeCircuit384 s raw
  let extracted ← extractCircuitWitness384 s p.root log
  guard (ValidCircuitWitness s extracted)
  return ⟨.wallet f raw log,trivial⟩

theorem recognizes_itself :
    recognizes reg (joinBookVk reg) true (joinBookVk reg) = true ∧
    recognizes reg (joinBookVk reg) false (joinBookVk reg) = false := by
  have h := (selfVk_fixedPoint reg (front 0) (joinBookVk reg)).2.2
  exact ⟨h.1.mpr rfl,h.2⟩

/-- Two different public inputs use the same exact proof capacity,
including the inactive slot. -/
theorem same_wire_width (a b : RootProof reg) :
    (encodeRoot reg (front 0) a).length = (encodeRoot reg (front 3) b).length :=
  (verifySuccinctRoot_cost_independent_of_depth reg (front 3) (front 0) b a).2.1

@[expose] def changed (x : Hash256) : Hash256 := {x with w0 := x.w0 ^^^ 1}

/-- The geometry checks use the compiled rows and the actual packet. -/
@[expose] def geometry (f : RootFrontier 1 2) (p : RootProof reg) :=
  let full := {reg with logQueries := shippedLogQueries}
  Kernel.portWidth reg == 162 && Kernel.wires reg == 286 && (Kernel.circuit reg).rows.length == 272 &&
    (nodeShell (front 0) (front 1) f).length == 4 && f.words.length == 44 &&
    (encodeRoot reg f p).length == 8136 && Plain.proofWords (statement full f) == 35165 &&
    decide (verifierSchedule (statement reg f) = ⟨51,13,53⟩) &&
    decide (verifierSchedule (statement full f) = ⟨621,577,1340⟩)

/-- The four proofs use both factor orders and both Boolean evaluation
points of one registered diagonal matrix. Both first-level joins are
verified again as children of the final join. -/
@[expose] def checkJoinBook : Bool := Id.run do
  let some a := wallet 0 | return false
  let some b := wallet 1 | return false
  let some c := wallet 2 | return false
  let some d := wallet 3 | return false
  let some lx := witnessedJoin a.val b.val a.property b.property | return false
  let some ry := witnessedJoin c.val d.val c.property d.property | return false
  let some rootRun := witnessedJoin lx.history ry.history lx.linked ry.linked | return false
  let .wallet af araw alog := a.val | return false
  let (f,p) := rootRun.packet
  -- A wallet whose header carries the left join's input root. Under one
  -- undifferentiated compression this three-leaf tree had the root of the
  -- four-leaf tree, without any collision.
  let posed : History reg := .join (.wallet {af with inputsDigest := lx.packet.1.inputsDigest} araw alog)
    ry.history [] f p
  let bytes := (encodeRoot reg f p).toByteArray
  let some (u,v) := decodeRoot reg bytes | return false
  let dirty := (wordsLE ((f.words.set 31 1) ++ p.words.toList)).toByteArray
  let badTag := (wordsLE ((f.words.set 16 2) ++ p.words.toList)).toByteArray
  let x := lx.packet
  let y := ry.packet
  let a := a.val.tip
  let b := b.val.tip
  let c := c.val.tip
  let d := d.val.tip
  let left := joinWitness a b
  let top := joinWitness (asChild x) (asChild y)
  let [m] := top.ms | return false
  let wrong := {m with gamma := gf192AddExec m.gamma gf192One}
  let replaced : Child reg := ⟨x.1,.wallet ByteArray.empty⟩
  let zero : RootProof reg := ⟨Array.replicate (Plain.proofWords (joinStatement reg #[])) 0,Array.size_replicate⟩
  let root := joinCompress256 true true
    (joinCompress256 false false a.front.inputsDigest b.front.inputsDigest)
    (joinCompress256 false false c.front.inputsDigest d.front.inputsDigest)
  let flat := defaultCompress256 x.1.inputsDigest y.1.inputsDigest
  return geometry f p && geometry x.1 x.2 &&
    decide (Plain.work (statement reg f) p.words.toList = some (verifierSchedule (statement reg f))) &&
    decide (Plain.work (statement reg x.1) x.2.words.toList =
      some (verifierSchedule (statement reg x.1))) &&
    u.words == f.words && v.words == p.words &&
    (verifySuccinctRoot reg u v).passed && (decodeRoot reg (bytes.push 0)).isNone &&
    (decodeRoot reg dirty).isNone && (decodeRoot reg badTag).isNone &&
    rootRun.history.leaves.length == 4 && f.inputsDigest == root &&
    rootRun.history.inputRoot == root && x.1.inputsDigest == lx.history.inputRoot &&
    posed.leaves.length == 3 && posed.inputRoot != root &&
    defaultCompress256 posed.leaves[0]! y.1.inputsDigest == flat && f.inputsDigest != flat &&
    posed.inputRoot == joinCompress256 false true x.1.inputsDigest y.1.inputsDigest &&
    f.ramPreRoot == a.front.ramPreRoot && f.ramPostRoot == d.front.ramPostRoot &&
    f.pending.length == 1 && !(verifySuccinctRoot reg f zero).passed &&
    !(verifySuccinctRoot reg {f with inputsDigest := changed f.inputsDigest} p).passed &&
    !(verifySuccinctRoot reg {f with ramPostRoot := changed f.ramPostRoot} p).passed &&
    !(verifySuccinctRoot reg {f with programVk := changed f.programVk} p).passed &&
    !(verifySuccinctRoot reg {f with slots := packSlots 2 []} p).passed &&
    (runPorts {top with ms := []}).isNone && (runPorts {top with ms := [wrong]}).isNone &&
    (runPorts {top with left := replaced}).isNone &&
    (runPorts (joinWitness (asChild y) (asChild x))).isNone &&
    (runPorts {left with left := {a with proof := .wallet ByteArray.empty}}).isNone

end Regression

end Aurora.Proof.RecursiveJoinBook
end
