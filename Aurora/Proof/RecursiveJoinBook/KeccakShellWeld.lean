module
/-
Copyright (c) 2026. Released under the GNU Affero General Public License v3.0.
-/
public import Aurora.Proof.RecursiveJoinBook
public import Aurora.Exec.KeccakGkr384.Wire
public import Aurora.Exec.InCircuitJoinSplit.Compression

/-!
# One authenticated permutation per join

The private prefix is the existing join assignment. All extra rows refer
to this same bank. The permutation argument uses the salted two-column
circuit protocol, with one shared Stage-0 root. Child proof parsing,
transcript derivation and opening authentication remain prover operations.
-/

set_option autoImplicit false
set_option backward.match.sparseCases false
public section
namespace Aurora.Proof.RecursiveJoinBook
open Aurora.Prelude Aurora.Exec Aurora.Exec.FieldsSoA Aurora.Exec.Circuit384
open Aurora.Exec.PrivateWorkloads Aurora.Exec.InCircuitJoinSplit
open Aurora.Proof.ProvableCircuit Aurora.Proof.ArbitraryVkTreePcd
open Aurora.Proof.MosaicHolography
open Aurora.Exec.KeccakGkr384 hiding Claim
variable {ν k : Nat}

namespace Weld

@[inline, expose] def get (t : Array W) (i : Nat) := t[i]?.getD gf192Zero

@[expose] def hashAt (t : Array W) (i : Nat) : Hash256 :=
  ⟨(get t i).w0, (get t (i+1)).w0, (get t (i+2)).w0, (get t (i+3)).w0⟩

/-- Offset of the seventeen packed words. The following word carries the
fifth squeeze lane, followed by nine little-endian Boolean decompositions. -/
@[expose] def start (r : Registration ν k) := Kernel.wires r

@[expose] def limbIndex (d off j : Nat) :=
  if j < 4 then 4+j else if j < 8 then d+j else off+17

@[expose] def bitWire (off j i : Nat) := affWire (off+18+64*j+i)

@[expose] def limbRows (d off : Nat) : Rows :=
  boolRangeRows (off+18) 576 ++ List.ofFn fun j : Fin 9 =>
    eqRow (affWire (limbIndex d off j.val)) (packLaneAff 64 (bitWire off j.val))

theorem limbRows_low (d off : Nat) (p t : Array W) (h : Holds p t (limbRows d off)) (j : Nat)
    (hj : j < 9) :
    get t (limbIndex d off j) = laneWord (get t (limbIndex d off j)).w0 := by
  obtain ⟨bits,pins⟩ := (holds_append ..).mp h
  have bit := (boolRangeRows_iff ..).mp bits
  have pin := (eqRow_iff ..).mp (pins _ (List.mem_ofFn.mpr ⟨⟨j,hj⟩,rfl⟩))
  have all : ∀ i < 64, IsGf192Bit (evalAff (bitWire off j i) p t) := by
    intro i hi
    rw [bitWire,evalAff_wire,Nat.add_assoc]
    exact bit _ (by omega)
  change evalAff (affWire (limbIndex d off j)) p t = evalAff (packLaneAff 64 (bitWire off j)) p t at pin
  rw [evalAff_wire,packLaneAff_eval 64 (by decide) _ _ _ all] at pin
  unfold get
  rw [pin]
  rfl

@[expose] def triple (x y z : Aff) :=
  affAdd x (affAdd (affScale ⟨0,1,0⟩ y) (affScale ⟨0,0,1⟩ z))

theorem triple_eval (a b c : Aff) (p t : Array W) (x y z : UInt64)
    (hx : evalAff a p t = laneWord x) (hy : evalAff b p t = laneWord y)
    (hz : evalAff c p t = laneWord z) :
    evalAff (triple a b c) p t = ⟨x,y,z⟩ := by
  simp only [triple,evalAff_add,evalAff_scale,hx,hy,hz]
  rw [show ∀ a b, gf192MulExec a b = gf192MulExec b a from gf192RingModel.mul_comm,
    show gf192MulExec ⟨0,0,1⟩ (laneWord z) = _ from gf192RingModel.mul_comm _ _]
  exact inBasis_lanes x y z

/-- Input lane 8 of the join compression, from the two child selector
wires `sl` and `sr`: `joinDomain` when both are bits. -/
@[expose] def domainForm (sl sr : Nat) : Aff :=
  affAdd (affConst (laneWord 0x0110)) (affAdd (affScale (laneWord 2) (affWire sl)) (affWire sr))

theorem domainForm_eval (p t : Array W) (sl sr : Nat) (u v : Bool)
    (hu : get t sl = ofBit u) (hv : get t sr = ofBit v) :
    evalAff (domainForm sl sr) p t = laneWord (joinDomain u v) := by
  unfold get at hu hv
  simp only [domainForm,evalAff_add,evalAff_scale,evalAff_wire,evalAff_const,hu,hv]
  have one : gf192MulExec (laneWord 2) gf192One = laneWord 2 := gf192RingModel.mul_one _
  have zero : gf192MulExec (laneWord 2) gf192Zero = gf192Zero := gf192RingModel.mul_zero _
  cases u <;> cases v <;> simp only [ofBit,Bool.false_eq_true,↓reduceIte,one,zero] <;> rfl

/-- The padding word is at input position 16 and the domain word, which
names both child kinds, at position 8. Position 24 shares its symbol with
the first two output limbs. -/
@[expose] def cellForms (d off sl sr : Nat) : List Aff :=
  [triple (affWire 4) (affWire 5) (affWire 6),
   triple (affWire 7) (affWire (d+4)) (affWire (d+5)),
   triple (affWire (d+6)) (affWire (d+7)) (domainForm sl sr),
   affZero, affZero, affConst ⟨0,0x8000000000000000,0⟩, affZero, affZero,
   triple affZero (affInput 4) (affInput 5),
   triple (affInput 6) (affInput 7) (affWire (off+17))]

@[expose] def cellRows (d off sl sr : Nat) : Rows :=
  List.ofFn fun j : Fin 10 => eqRow (affWire (off+j.val)) ((cellForms d off sl sr)[j.val]?.getD affZero)

@[expose] def pub (f : RootFrontier ν k) := (f.words.map embed).toArray

@[expose] def ten (dom : UInt64) (l r a : Hash256) (y : UInt64) : List W :=
  [⟨l.w0,l.w1,l.w2⟩,⟨l.w3,r.w0,r.w1⟩,⟨r.w2,r.w3,dom⟩,
      gf192Zero,gf192Zero,⟨0,0x8000000000000000,0⟩,gf192Zero,gf192Zero,
      ⟨0,a.w0,a.w1⟩,⟨a.w2,a.w3,y⟩]

private theorem firstTen (d off sl sr : Nat) (u w : Bool) (f : RootFrontier ν k) (t : Array W)
    (hu : get t sl = ofBit u) (hw : get t sr = ofBit w)
    (lo : Holds (pub f) t (limbRows d off)) (pins : Holds (pub f) t (cellRows d off sl sr)) :
    let l := hashAt t 4
    let r := hashAt t (d+4)
    let a := f.inputsDigest
    let y := (get t (off+17)).w0
    let v := ten (joinDomain u w) l r a y
    ∀ j : Fin 10, get t (off+j.val) = v[j.val]?.getD gf192Zero := by
  intro l r a y v j
  have low (n : Nat) (h : n < 9) :
      evalAff (affWire (limbIndex d off n)) (pub f) t = laneWord (get t (limbIndex d off n)).w0 :=
    (evalAff_wire ..).trans (limbRows_low _ _ _ _ lo n h)
  have pin := (eqRow_iff ..).mp (pins _ (List.mem_ofFn.mpr ⟨j,rfl⟩))
  rw [evalAff_wire] at pin
  refine pin.trans ?_
  match j with
  | ⟨0,_⟩ => exact triple_eval _ _ _ _ _ l.w0 l.w1 l.w2 (low 0 (by decide)) (low 1 (by decide)) (low 2 (by decide))
  | ⟨1,_⟩ => exact triple_eval _ _ _ _ _ l.w3 r.w0 r.w1 (low 3 (by decide)) (low 4 (by decide)) (low 5 (by decide))
  | ⟨2,_⟩ =>
    exact triple_eval _ _ _ _ _ r.w2 r.w3 (joinDomain u w) (low 6 (by decide))
      (low 7 (by decide)) (domainForm_eval _ _ _ _ _ _ hu hw)
  | ⟨3,_⟩ | ⟨4,_⟩ | ⟨5,_⟩ | ⟨6,_⟩ | ⟨7,_⟩ => rfl
  | ⟨8,_⟩ => exact triple_eval _ _ _ _ _ 0 a.w0 a.w1 rfl (evalAff_input ..) (evalAff_input ..)
  | ⟨9,_⟩ => exact triple_eval _ _ _ _ _ a.w2 a.w3 y (evalAff_input ..) (evalAff_input ..) (low 8 (by decide))
  | ⟨_+10,_⟩ => omega

private def assemble (c : Fin 10 → W) : KState := KState.mk
      (c 0).w0 (c 0).w1 (c 0).w2 (c 1).w0 (c 1).w1 (c 1).w2
      (c 2).w0 (c 2).w1 (c 2).w2 (c 3).w0 (c 3).w1 (c 3).w2
      (c 4).w0 (c 4).w1 (c 4).w2 (c 5).w0 (c 5).w1 (c 5).w2
      (c 6).w0 (c 6).w1 (c 6).w2 (c 7).w0 (c 7).w1 (c 7).w2 (c 8).w0

private theorem unpack_input (v : Array W) :
    (unpack v).1 = assemble (fun i => v[i.val]?.getD gf192Zero) := by
  rfl

private theorem assemble_ten (u w : Bool) (l r a : Hash256) (y : UInt64) :
    assemble (fun i => (ten (joinDomain u w) l r a y)[i.val]?.getD gf192Zero) = joinState u w l r := by
  rfl

private def result (c : Fin 10 → W) := Hash256.mk (c 8).w1 (c 8).w2 (c 9).w0 (c 9).w1

private theorem unpack_output (v : Array W) :
    squeeze256 (unpack v).2 = result (fun i => v[i.val]?.getD gf192Zero) := rfl

private theorem result_ten (dom : UInt64) (l r a : Hash256) (y : UInt64) :
    result (fun i => (ten dom l r a y)[i.val]?.getD gf192Zero) = a := rfl

/-- The pinned permutation computes the join compression of the two child
digests, under the domain of the two child selector bits. -/
theorem compression (d off sl sr : Nat) (u w : Bool) (f : RootFrontier ν k) (t : Array W)
    (hu : get t sl = ofBit u) (hw : get t sr = ofBit w)
    (lo : Holds (pub f) t (limbRows d off)) (pins : Holds (pub f) t (cellRows d off sl sr))
    (good : GoodBatch (bankRecords 0 off t)) :
    f.inputsDigest = joinCompress256 u w (hashAt t 4) (hashAt t (d+4)) := by
  let j : Fin 0 → Bool := fun _ => false
  let v := bankRecords 0 off t j
  have eq := firstTen d off sl sr u w f t hu hw lo pins
  have h (i : Fin 10) : v[i.val]?.getD gf192Zero = get t (off+i.val) :=
    bankRecords_get off t j _ (by omega)
  have step := fun i => (h i).trans (eq i)
  have input : (unpack v).1 = joinState u w (hashAt t 4) (hashAt t (d+4)) := by
    rw [unpack_input]
    exact (congrArg assemble (funext step)).trans (assemble_ten ..)
  have output : squeeze256 (unpack v).2 = f.inputsDigest := by
    rw [unpack_output]
    exact (congrArg result (funext step)).trans (result_ten ..)
  have perm : (unpack v).2 = keccakF1600 (unpack v).1 := good j
  rw [← output,perm,input]
  rfl

/-! The following rows give a direct, local specification of the
compiled program's ports, including its two terminal products. They do
not consult a child prover, history or a shell execution. -/

@[expose] def link (a b : Nat) (external : Bool) : Rows :=
  List.ofFn fun j : Fin 4 =>
    eqRow (if external then affInput (a+j.val) else affWire (a+j.val)) (affWire (b+j.val))

@[expose] def ramRows (d : Nat) :=
  link 8 8 true ++ (link 12 (d+12) true ++ link 12 (d+8) false)

private theorem link_read (p t : Array W) (a b : Nat) (ext : Bool) (h : Holds p t (link a b ext)) :
    hashAt (if ext then p else t) a = hashAt t b := by
  have e (j : Fin 4) : get (if ext then p else t) (a+j.val) = get t (b+j.val) := by
    have pin := (eqRow_iff ..).mp (h _ (List.mem_ofFn.mpr ⟨j,rfl⟩))
    cases ext <;> simp only [Bool.false_eq_true,↓reduceIte,evalAff_input,evalAff_wire] at pin <;> exact pin
  unfold hashAt
  exact congr (congr (congr (congrArg Hash256.mk (congrArg GF192Word.w0 (e 0)))
    (congrArg GF192Word.w0 (e 1))) (congrArg GF192Word.w0 (e 2))) (congrArg GF192Word.w0 (e 3))

@[expose] def equationAt (t : Array W) (i : Nat) : Plain.Equation :=
  (get t i,get t (i+1),get t (i+2),get t (i+3),get t (i+4))

@[expose] def terminalRows (i mul : Nat) : Rows :=
  [prodRow (affWire i) (affWire (i+1)) mul,
   ⟨affWire (i+3),affAdd (affWire mul) (affWire (i+2)),affWire (i+4)⟩]

theorem terminal_read (p t : Array W) (i mul : Nat) (h : Holds p t (terminalRows i mul)) :
    Plain.equation (equationAt t i) = true := by
  have a := (prodRow_iff ..).mp (h _ (.head _))
  have b := h _ (.tail _ (.head _))
  simp only [rowHolds,evalAff_add,evalAff_wire] at a b
  rw [a] at b
  exact decide_eq_true b.symm

/-- The selector sum must be one. Every nonzero selector pins the
same four private words, even when leaf keys repeat. -/
@[expose] def keyPins (i bit : Nat) (vk : Hash256) : Rows :=
  List.ofFn fun j : Fin 4 =>
    ⟨affAdd (affWire (i+j.val)) (affConst (embed (hLane vk j))),affWire bit,affZero⟩

@[expose] def keysAt (i : Nat) : Nat → List LeafKey → Rows
  | _, [] => []
  | b, a::as => keyPins i b a.vk ++ keysAt i (b+1) as

@[expose] def selectors : Nat → List LeafKey → Aff
  | _, [] => affZero
  | b, _::as => affAdd (affWire b) (selectors (b+1) as)

private theorem selected (p t : Array W) (i b : Nat) (vk : Hash256)
    (pins : Holds p t (keyPins i b vk)) (nz : get t b ≠ gf192Zero) : hashAt t i = vk := by
  have e (j : Fin 4) : (get t (i+j.val)).w0 = hLane vk j := by
    have pin := pins _ (List.mem_ofFn.mpr ⟨j,rfl⟩)
    simp only [rowHolds,evalAff_add,evalAff_const,evalAff_wire,evalAff_zero] at pin
    have zero := gf192_cancel _ gf192RingModel.zero _ nz (pin.trans (gf192RingModel.zero_mul _).symm)
    exact congrArg GF192Word.w0 (show get t (i+j.val) = embed (hLane vk j) from
      gf192RingModel.neg_unique zero)
  exact congr (congr (congr (congrArg Hash256.mk (e 0)) (e 1)) (e 2)) (e 3)

private theorem leaf_selected (p t : Array W) (i b : Nat) (as : List LeafKey)
    (pins : Holds p t (keysAt i b as)) (nz : evalAff (selectors b as) p t ≠ gf192Zero) :
    ∃ a ∈ as, a.vk = hashAt t i := by
  induction as generalizing b with
  | nil => exact False.elim (nz rfl)
  | cons a as ih =>
    obtain ⟨first,rest⟩ := (holds_append ..).mp pins
    by_cases zero : get t b = gf192Zero
    · rw [selectors,evalAff_add,evalAff_wire] at nz
      unfold get at zero
      rw [zero,show ∀ x, gf192AddExec gf192Zero x = x from gf192RingModel.zero_add] at nz
      obtain ⟨x,hx,h⟩ := ih _ rest nz
      exact ⟨x,.tail _ hx,h⟩
    · exact ⟨a,.head _,(selected p t i b a.vk first zero).symm⟩

@[expose] def selector (ν k i : Nat) := i + frontWidth ν k

@[expose] def terminal (r : Registration ν k) (i : Nat) :=
  selector ν k i + 1 + r.leaves.length

@[expose] def childRows (r : Registration ν k) (i mul : Nat) : Rows :=
  let b := selector ν k i
  [boolRow b,eqRow (affAdd (affWire b) (selectors (b+1) r.leaves)) affOne] ++
    (keyPins i b (joinBookVk r) ++ (keysAt i (b+1) r.leaves ++ terminalRows (terminal r i) mul))

/-- The slot projection uses the existing little-endian reader. No
validity or transfer of the children's pending claims is inferred here. -/
@[expose] def frontier (ν k : Nat) (t : Array W) (i : Nat) : RootFrontier ν k :=
  let slots := Vector.ofFn fun j : Fin k =>
    let xs := (List.range (slotWidth ν)).map fun n => (get t (i+16+j.val*slotWidth ν+n)).w0
    ((readSlot ν xs).map Prod.fst).getD none
  ⟨hashAt t i,hashAt t (i+4),hashAt t (i+8),hashAt t (i+12),slots⟩

/-- The selector wire is the child's kind bit: set exactly for a child that
names this book's key, clear for a child that names a registered leaf key. -/
@[expose] def ChildFacts (r : Registration ν k) (t : Array W) (i : Nat)
    (f : RootFrontier ν k) (join : Bool) (e : Plain.Equation) : Prop :=
  f = frontier ν k t i ∧ e = equationAt t (terminal r i) ∧ Plain.equation e = true ∧
    get t (selector ν k i) = ofBit join ∧
    ((join = true ∧ f.programVk = joinBookVk r) ∨
     (join = false ∧ ∃ a ∈ r.leaves, a.vk = f.programVk))

theorem read_child (r : Registration ν k) (p t : Array W) (i mul : Nat)
    (h : Holds p t (childRows r i mul)) :
    ∃ join, ChildFacts r t i (frontier ν k t i) join (equationAt t (terminal r i)) := by
  simp only [childRows,holds_append] at h
  obtain ⟨both,self,leaves,last⟩ := h
  rcases (boolRow_iff ..).mp (both _ (.head _)) with no | yes
  · have eq := (eqRow_iff ..).mp (both _ (.tail _ (.head _)))
    rw [evalAff_add,evalAff_wire,no,show ∀ x, gf192AddExec gf192Zero x = x from gf192RingModel.zero_add,
      evalAff_one] at eq
    exact ⟨false,rfl,rfl,terminal_read p t _ _ last,no,.inr ⟨rfl,leaf_selected p t i _ _ leaves (fun h =>
      (by decide : (1 : UInt64) ≠ 0) (congrArg GF192Word.w0 (eq.symm.trans h)))⟩⟩
  · exact ⟨true,rfl,rfl,terminal_read p t _ _ last,yes,.inl ⟨rfl,selected p t i _ _ self (fun h =>
      (by decide : (1 : UInt64) ≠ 0) (congrArg GF192Word.w0 (yes.symm.trans h)))⟩⟩

@[expose] def circuit (r : Registration ν k) : ProvableCircuit W :=
  let d := Kernel.childWidth r
  let o := start r
  ⟨(Kernel.circuit r).rows ++ (ramRows d ++ (childRows r 0 (o+594) ++
    (childRows r d (o+595) ++ (limbRows d o ++ cellRows d o (selector ν k 0) (selector ν k d))))),
    frontWidth ν k⟩

@[expose] def instanceFor (r : Registration ν k) (f : RootFrontier ν k) : CircuitDynamicStatement :=
  ⟨circuit r,pub f,start r+596,[],r.logQueries⟩

@[expose] def Step (r : Registration ν k) (f : RootFrontier ν k) (t : Array W) : Prop :=
  ∃ l h : RootFrontier ν k, ∃ u v : Bool, ∃ a b : Plain.Equation,
    ChildFacts r t 0 l u a ∧ ChildFacts r t (Kernel.childWidth r) h v b ∧
    f.inputsDigest = joinCompress256 u v l.inputsDigest h.inputsDigest ∧
    f.ramPreRoot = l.ramPreRoot ∧ f.ramPostRoot = h.ramPostRoot ∧
    l.ramPostRoot = h.ramPreRoot ∧
    (∀ j : Fin 4, get t (12+j.val) = get t (Kernel.childWidth r+8+j.val)) ∧
    (∀ j < 9, let u := get t (limbIndex (Kernel.childWidth r) (start r) j)
              u = laneWord u.w0)

theorem read_step (r : Registration ν k) (f : RootFrontier ν k) (t : Array W)
    (clear : (circuit r).evalClear gf192RingModel (pub f) t = true)
    (good : GoodBatch (bankRecords 0 (start r) t)) : Step r f t := by
  have h : Holds (pub f) t (circuit r).rows := (ProvableCircuit.evalClear_iff_rows ..).mp clear
  simp only [circuit,ramRows,holds_append] at h
  obtain ⟨_,⟨pre,post,mid⟩,a,b,lo,pins⟩ := h
  obtain ⟨u,ca⟩ := read_child r _ _ _ _ a
  obtain ⟨v,cb⟩ := read_child r _ _ _ _ b
  refine ⟨_,_,u,v,_,_,ca,cb,
    compression _ _ _ _ u v f _ ca.2.2.2.1 cb.2.2.2.1 lo pins good,link_read _ _ _ _ _ pre,
    link_read _ _ _ _ _ post,link_read _ _ _ _ _ mid,?_,limbRows_low _ _ _ _ lo⟩
  intro j
  have e := (eqRow_iff ..).mp (mid _ (List.mem_ofFn.mpr ⟨j,rfl⟩))
  simp only [Bool.false_eq_true,↓reduceIte,evalAff_wire] at e
  exact e

/-- The permutation input of an assignment, the kind bits read off the
two selector wires. -/
@[expose] def source (r : Registration ν k) (t : Array W) :=
  let d := Kernel.childWidth r
  joinState (get t (selector ν k 0) == gf192One) (get t (selector ν k d) == gf192One)
    (hashAt t 4) (hashAt t (d+4))

@[expose] def appendage (r : Registration ν k) (t : Array W) : Array W :=
  let d := Kernel.childWidth r
  let x := source r t
  let y := keccakF1600 x
  let bits := Array.ofFn fun n : Fin 576 =>
    let i := n.val/64
    let u := if i < 8 then (get t (limbIndex d (start r) i)).w0 else y.a04
    ofBit (u.toBitVec.getLsbD (n.val%64))
  let mul := fun i => let a := terminal r i; gf192MulExec (get t a) (get t (a+1))
  pack x y ++ (#[laneWord y.a04] ++ bits ++ #[mul 0,mul d])

@[expose] def witness (r : Registration ν k) (t : Array W) (salt : Digest384) :
    CircuitDynamicWitness := ⟨t ++ appendage r t,salt⟩

theorem witness_good (r : Registration ν k) (t : Array W) (salt : Digest384)
    (size : t.size = start r) :
    GoodBatch (bankRecords 0 (start r) (witness r t salt).privWires) := by
  intro j
  let x := source r t
  let w := (witness r t salt).privWires
  have seg : Segment w (start r) (pack x (keccakF1600 x)) := by
    rw [← size]
    exact Segment.embedded _ _ _
  have eq : bankRecords 0 (start r) w j = pack x (keccakF1600 x) := by
    apply Array.ext
    · rw [bankRecords_size,pack_size]
    · intro i hi hi'
      rw [bankRecords_size] at hi
      have h := bankRecords_get (start r) w j i hi
      rw [show cubeIndex j = 0 by rfl,Nat.mul_zero,Nat.add_zero,seg i hi',
        Array.getElem?_eq_getElem hi',Option.getD_some] at h
      rw [Array.getElem?_eq_getElem (show i < (bankRecords 0 (start r) w j).size by
        rw [bankRecords_size]; exact hi),Option.getD_some] at h
      exact h
  change (unpack (bankRecords 0 (start r) w j)).2 = keccakF1600 (unpack (bankRecords 0 (start r) w j)).1
  rw [eq,unpack_pack]

/-! Transport. Only the first WHIR stage has a mask column. The exact
one-column Steiner budget applies unchanged to every following stage. -/
namespace Space
open Scaled (width remain grow Weights)
open Scaled384 (Stage stageCount verifyScheduled)

@[expose] def two (w h k : Nat) :=
  6*w + 10 + (6*2^w + 7 + 6*(h-min k h)) * stageCount h 0 (2^k)

private theorem first (w h k : Nat) (a : Stage) (rt : Digest384) (is : List Nat)
    (msgs : a.messages.length = w) (size : is.length = stageCount h 0 (2^k))
    (ok : Scaled384.authentic w h 2 rt is a.opening = true) :
    (Wire.stageWords a).length ≤ two w h k := by
  have sh := Wire.shapeTables 2 w h _ rt is a msgs size ok
  have aux := Plain.Budget.path_bound h is.toArray rt _ _ (Bool.and_eq_true_iff.mp ok).2
    (min k h) (by rw [List.size_toArray,size,Scaled384.stageCount_pow,Nat.add_zero]) (Nat.min_le_right _ _)
  rw [List.size_toArray (as := is),size] at aux
  have rows : ∀ r ∈ a.opening.rows, (Wire.rowWords r).length = 6 * 2^w := by
    intro r hr
    obtain ⟨rlen,clen⟩ := sh.rows r hr
    unfold Wire.rowWords
    rw [Wire.flat_size (fun col => col.flatMap Scaled.limbs) (3*2^w) r, rlen]
    · omega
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
  unfold two
  rw [Nat.add_mul,Nat.add_mul,Nat.mul_assoc 6 (h - min k h)]
  omega

@[expose] def stages (k fuel m rate : Nat) : Nat :=
  two (width m) (remain m + rate) k +
    if remain m = 0 then 0 else Plain.Budget.packed k (fuel-1) (remain m) (grow rate)

theorem bound (k fuel m rate : Nat) (seed : Digest384) (ws : Weights)
    (v γ : W) (root : Digest384) (as : List Stage)
    (ok : verifyScheduled fuel m rate (2^k) seed ws v [gf192One,γ] root as = true) :
    (as.flatMap Wire.stageWords).length ≤ stages k fuel m rate := by
  cases fuel with
  | zero => cases ok
  | succ fuel =>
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
        have head := first (width m) (remain m+rate) k a root _
          (Scaled384.replaySC_trace he).1 (Scaled384.indices_length _ _ _ _ _ _) auth
        rw [List.flatMap_cons,List.length_append,stages]
        refine Nat.add_le_add head ?_
        dsimp only at tail
        split at tail
        · have e := List.isEmpty_iff.mp (Bool.and_eq_true_iff.mp tail).1
          subst rest
          exact Nat.zero_le _
        · rename_i more
          rw [ite_eq_right more]
          exact Plain.Budget.packed_le k fuel _ _ _ _ _ _ _ tail

@[expose] def capacity (s : CircuitDynamicStatement) :=
  (40 + 9*s.circuit.depth + stages s.logQueries s.depth s.depth 2)*8

theorem encoded_le (s : CircuitDynamicStatement) (w : CircuitDynamicWitness) (raw : ByteArray)
    (made : proveCircuitBytes384 s w = some raw) : raw.size ≤ capacity s := by
  obtain ⟨p,h,rfl⟩ := Option.map_eq_some_iff.mp made
  have valid : ValidCircuitWitness s w = true := by
    unfold proveCircuitDynamic384 at h
    split at h
    · assumption
    · cases h
  obtain ⟨q,hq,_,ok⟩ := proveCircuitDynamic384_complete s w valid
  obtain rfl := Option.some.inj (hq.symm.trans h)
  obtain ⟨_,len,checks,_⟩ := verifyCircuitDynamic384_opening _ _ ok
  rw [encodeCircuit384,List.size_toByteArray,wordsLE_len]
  exact Nat.mul_le_mul_right 8 (Wire.proof_bound _ _ (Nat.le_of_eq len)
    (bound s.logQueries _ _ _ _ _ _ _ _ _ checks))

end Space

/-- With no permutation coordinates both plane matrices are the very
same 3264 bits. Transport them as their seventeen source symbols. -/
@[expose] def cells (off : Nat) (t : Array W) : Vector W 17 :=
  Vector.ofFn fun i => get t (off+i.val)

@[expose] def expand (v : Vector W 17) : PlaneBatch :=
  fun i => cellBit v[i.val]

theorem singleton_planes (off : Nat) (q : Point 0) (t : Array W) :
    honestPlanes off (permWeights q) t = expand (cells off t) := by
  funext i n
  change gf192RingModel.add (gf192RingModel.mul gf192RingModel.one
    (cellBit (get t (off+i.val)) n)) gf192RingModel.zero = _
  rw [gf192RingModel.one_mul,gf192RingModel.add_zero]
  simp only [expand,cells,Vector.getElem_ofFn]

@[expose] def shape (r : Registration ν k) : CircuitDynamicStatement :=
  ⟨{circuit r with rows := (circuit r).rows ++ List.replicate 34 (zeroRow affZero)},
    #[],start r+596,[],r.logQueries⟩

@[expose] def bound (r : Registration ν k) (f : RootFrontier ν k) (root : Digest384)
    (req : Requests 0) (v : Vector W 17) :=
  let s := instanceFor r f
  boundStatement s root req.seed (start r) (permWeights (outputPerm 0 s.digest root))
    (permWeights req.perm) (expand v) (expand v)

theorem geometry (r : Registration ν k) (f : RootFrontier ν k) (root : Digest384)
    (req : Requests 0) (v : Vector W 17) :
    let z := bound r f root req v
    z.circuit.rows.length = (shape r).circuit.rows.length ∧
    z.numWires = (shape r).numWires ∧ z.logQueries = (shape r).logQueries := by
  simp only [bound,boundStatement,withBinding,instanceFor,shape,List.length_append,
    bindingRows_length,List.length_replicate,Nat.add_assoc,and_true]

theorem geometry_depth (s t : CircuitDynamicStatement)
    (h : s.circuit.rows.length = t.circuit.rows.length ∧ s.numWires = t.numWires ∧
      s.logQueries = t.logQueries) :
    s.depth = t.depth ∧ s.circuit.depth = t.circuit.depth ∧ s.queries = t.queries ∧
      Space.capacity s = Space.capacity t := by
  simp only [Space.capacity,CircuitDynamicStatement.depth,CircuitDynamicStatement.base,
    ProvableCircuit.depth,CircuitDynamicStatement.queries,h.1,h.2.1,h.2.2,and_self]

end Weld

/-- The fixed frame includes a length word for the padded circuit suffix.
The length bound is derived from the verified WHIR schedule. -/
structure ShellWeldedJoinProof (r : Registration ν k) where
  root : Digest384
  cells : Vector W 17
  gkr : ByteArray
  raw : ByteArray
  gkrSize : gkr.size = proofBytes 0
  fits : raw.size ≤ Weld.Space.capacity (Weld.shape r)
  small : raw.size < UInt64.size

namespace Weld
variable {r : Registration ν k}

@[expose] def check (r : Registration ν k) (f : RootFrontier ν k) (p : ShellWeldedJoinProof r) :=
  let fs := expand p.cells
  verifyShared 0 (instanceFor r f) (start r) p.root fs fs p.gkr p.raw

@[expose] def make (r : Registration ν k) (f : RootFrontier ν k) (w : CircuitDynamicWitness) :
    Option (ShellWeldedJoinProof r) := do
  let s := instanceFor r f
  let root := bindingRoot s w
  let g := gkrBytes 0 s (start r) w root
  let req ← verifyKeccakGkr384 0 s.digest root g
  let v := cells (start r) w.privWires
  let raw ← proveCircuitBytes384 (bound r f root req v) w
  if h : raw.size ≤ Space.capacity (shape r) ∧ raw.size < UInt64.size then
    return ⟨root,v,g,raw,gkrBytes_size ..,h.1,h.2⟩
  else none

theorem make_complete (r : Registration ν k) (f : RootFrontier ν k) (w : CircuitDynamicWitness)
    (valid : ValidCircuitWitness (instanceFor r f) w = true)
    (room : (circuit r).rows.length + 34 ≤ CircuitDynamicStatement.maxBank)
    (budget : (instanceFor r f).words.length + 646 ≤ CircuitDynamicStatement.maxWords)
    (good : GoodBatch (bankRecords 0 (start r) w.privWires)) :
    ∃ p, make r f w = some p ∧ check r f p = true := by
  let s := instanceFor r f
  let root := bindingRoot s w
  let g := gkrBytes 0 s (start r) w root
  let v := cells (start r) w.privWires
  have fits : start r + 17*2^0 ≤ s.numWires := Nat.add_le_add_left (by decide : 17 ≤ 596) _
  obtain ⟨req,ok,raw,made,sz,pass⟩ := shared_complete 0 s (start r) w valid fits room budget good
  simp only [singleton_planes] at made pass
  change verifyKeccakGkr384 0 s.digest root g = some req at ok
  change proveCircuitBytes384 (bound r f root req v) w = some raw at made
  have cap := Space.encoded_le _ _ _ made
  rw [(geometry_depth _ _ (geometry r f root req v)).2.2.2] at cap
  have adm := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp valid).1).1
  have small : raw.size < UInt64.size :=
    Nat.lt_trans (Nat.lt_of_le_of_lt sz (circuitProofBytes_cap s adm))
      (by decide : circuitProofMaxBytes < UInt64.size)
  let p : ShellWeldedJoinProof r := ⟨root,v,g,raw,gkrBytes_size ..,cap,small⟩
  have verified : check r f p = true := by
    dsimp only [p,check,v,g,gkrBytes,root,s] at pass ⊢
    exact pass
  refine ⟨p,?_,verified⟩
  change (do
    let a ← verifyKeccakGkr384 0 s.digest root g
    let bytes ← proveCircuitBytes384 (bound r f root a v) w
    if h : bytes.size ≤ Space.capacity (shape r) ∧ bytes.size < UInt64.size then
      return (⟨root,v,g,bytes,gkrBytes_size ..,h.1,h.2⟩ : ShellWeldedJoinProof r)
    else none) = some p
  simp only [ok,Option.bind_eq_bind,Option.bind_some,made,
    dite_eq_left (And.intro cap small)]
  rfl

@[expose] def header (p : ShellWeldedJoinProof r) :=
  CircuitFS.words p.root ++ p.cells.toList.flatMap Scaled.limbs ++ [UInt64.ofNat p.raw.size]

@[expose] def pad (n : Nat) : ByteArray := ⟨Array.replicate n 0⟩

theorem header_size (p : ShellWeldedJoinProof r) : (header p).length = 58 := by
  rw [header,List.length_append,List.length_append,
    Wire.flat_size Scaled.limbs 3 p.cells.toList (fun _ _ => rfl),Vector.length_toList]
  rfl

end Weld
open Weld (shape instanceFor start)

@[expose] def encodeWeldedRoot (r : Registration ν k) (f : RootFrontier ν k)
    (p : ShellWeldedJoinProof r) : ByteArray :=
  (wordsLE (f.words ++ Weld.header p)).toByteArray ++
    (p.gkr ++ (p.raw ++ Weld.pad (Weld.Space.capacity (shape r) - p.raw.size)))

@[expose] def weldedProofBytes (r : Registration ν k) :=
  58*8 + proofBytes 0 + Weld.Space.capacity (shape r)

theorem encodeWeldedRoot_size (r : Registration ν k) (f : RootFrontier ν k)
    (p : ShellWeldedJoinProof r) :
    (encodeWeldedRoot r f p).size = frontWidth ν k * 8 + weldedProofBytes r := by
  have len (n : Nat) : (Weld.pad n).size = n := Array.size_replicate
  have fit := p.fits
  simp only [encodeWeldedRoot,weldedProofBytes,ByteArray.size_append,List.size_toByteArray,
    wordsLE_len,List.length_append,RootFrontier.width,Weld.header_size,p.gkrSize,
    len]
  omega

@[expose] def decodeWeldedRoot (r : Registration ν k) (bytes : ByteArray) :
    Option (RootFrontier ν k × ShellWeldedJoinProof r) := do
  let n := (frontWidth ν k + 58)*8
  guard (bytes.size = frontWidth ν k * 8 + weldedProofBytes r)
  let xs ← WitnessFree.bytesToWordsLEArray (bytes.extract 0 n)
  let (f,xs) ← readFront ν k xs
  let (root,xs) ← Wire.readHash xs
  let (v,[len]) ← Wire.many Wire.readField 17 xs | none
  let tail := bytes.extract n bytes.size
  let g := tail.extract 0 (proofBytes 0)
  let rest := tail.extract (proofBytes 0) tail.size
  let raw := rest.extract 0 len.toNat
  if h : v.length = 17 ∧ g.size = proofBytes 0 ∧ raw.size ≤ Weld.Space.capacity (shape r) ∧
      raw.size < UInt64.size then
    let out : ShellWeldedJoinProof r :=
      ⟨root,⟨v.toArray,by simpa using h.1⟩,g,raw,h.2.1,h.2.2.1,h.2.2.2⟩
    if encodeWeldedRoot r f out = bytes then return (f,out) else none
  else none

theorem decodeWeldedRoot_encode (r : Registration ν k) (f : RootFrontier ν k)
    (p : ShellWeldedJoinProof r) :
    decodeWeldedRoot r (encodeWeldedRoot r f p) = some (f,p) := by
  let n := (frontWidth ν k + 58)*8
  let head := (wordsLE (f.words ++ Weld.header p)).toByteArray
  let rest := p.raw ++ Weld.pad (Weld.Space.capacity (shape r) - p.raw.size)
  have sz : head.size = n := by
    rw [show head = _ from rfl,List.size_toByteArray,wordsLE_len,List.length_append,
      RootFrontier.width,Weld.header_size]
  have left : (encodeWeldedRoot r f p).extract 0 n = head := ByteArray.extract_append_eq_left sz.symm
  have right : (encodeWeldedRoot r f p).extract n (encodeWeldedRoot r f p).size = p.gkr ++ rest :=
    ByteArray.extract_append_eq_right sz.symm ByteArray.size_append
  have fields := Wire.many_read Wire.readField Scaled.limbs p.cells.toList
    (fun _ _ => Wire.readField_limbs _) [UInt64.ofNat p.raw.size]
  rw [Vector.length_toList] at fields
  have read : WitnessFree.bytesToWordsLEArray head = some (f.words ++ Weld.header p) :=
    WitnessFree.bytesToWordsLEArray_wordsLE _
  have tail : rest.extract 0 p.raw.size = p.raw := ByteArray.extract_append_eq_left rfl
  have same := encodeWeldedRoot_size r f p
  simp only [decodeWeldedRoot,guard,ite_eq_left same,Option.bind_eq_bind,Option.bind_some,
    n,left,right,read,readFront_words,Weld.header,List.append_assoc,Wire.readHash_words,fields,
    ByteArray.extract_append_eq_left p.gkrSize.symm,ByteArray.extract_append_eq_right
      p.gkrSize.symm ByteArray.size_append,UInt64.toNat_ofNat_of_lt' p.small,tail,
    Vector.length_toList,p.gkrSize,p.fits,p.small,and_self,↓reduceDIte,Option.pure_def]
  simp [Vector.toList]

@[expose] def verifyWeldedRoot (r : Registration ν k) (f : RootFrontier ν k)
    (p : ShellWeldedJoinProof r) : Bool :=
  f.programVk == joinBookVk r && f.canonical && f.pending.all (discharge r.keys) &&
    Weld.check r f p

/-- Only the pre-challenge observation and the decoder are extraction
parameters. The root verifier has no child proof, reader or tree argument.
The two terminal equations concern the committed operands. This result
does not identify them with transcripts of authenticated child proofs. -/
theorem verifyWeldedRoot_authenticates_compression_and_ram (r : Registration ν k)
    (f : RootFrontier ν k) (p : ShellWeldedJoinProof r) (log : PreChallenge384)
    (decoder : Scaled384.Decoder) (ok : verifyWeldedRoot r f p = true) :
    f.programVk = joinBookVk r ∧ f.canonical = true ∧ AllValid r.keys f.pending ∧
    ∃ req, verifyKeccakGkr384 0 (instanceFor r f).digest p.root p.gkr = some req ∧
      let z := Weld.bound r f p.root req p.cells
      ∃ π, decodeCircuit384 z p.raw = some π ∧ π.root = p.root ∧
        ((∃ w, extractCircuitWitness384 z p.root log = some w ∧ ValidCircuitWitness z w = true ∧
          (Weld.Step r f w.privWires ∨ SharedCharge (instanceFor r f) (start r) p.root req
            (Weld.expand p.cells) (Weld.expand p.cells) w.privWires p.gkr)) ∨
          AlgebraicCharge z π log ∨ RecursiveCharge z π log decoder) := by
  simp only [verifyWeldedRoot,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨vk,canon⟩,paid⟩,acc⟩ := ok
  obtain ⟨req,g,π,rd,rt,cover⟩ := shared_sound _ _ _ _ _ _ _ _ log decoder acc
  refine ⟨vk,canon,fun c hc => (discharge_iff _ _).mp (List.all_eq_true.mp paid c hc),
    req,g,π,rd,rt,cover.imp_left ?_⟩
  rintro ⟨w,ex,valid,_,clear,perm⟩
  exact ⟨w,ex,valid,perm.imp_left (Weld.read_step r f _ clear)⟩

/-- The welded step fixes the kinds and input digests of both children,
each kind tied to that child's program key. Given input trees for the two
children, the root's input tree is their join, and any join tree with this
root is that tree or contains a join collision with it. -/
theorem Weld.Step.tree {r : Registration ν k} {f : RootFrontier ν k} {t : Array W}
    (step : Weld.Step r f t) :
    ∃ l h : RootFrontier ν k, ∃ u v : Bool,
      ((u = true ∧ l.programVk = joinBookVk r) ∨ (u = false ∧ ∃ a ∈ r.leaves, a.vk = l.programVk)) ∧
      ((v = true ∧ h.programVk = joinBookVk r) ∨ (v = false ∧ ∃ a ∈ r.leaves, a.vk = h.programVk)) ∧
      ∀ L H : InputTree, L.isJoin = u → L.root = l.inputsDigest →
        H.isJoin = v → H.root = h.inputsDigest →
        (InputTree.node L H).root = f.inputsDigest ∧
        ∀ T : InputTree, T.isJoin = true → T.root = f.inputsDigest →
          T = .node L H ∨ JoinCollision (InputTree.node L H).calls T.calls := by
  obtain ⟨l,h,u,v,_,_,cl,ch,dig,_⟩ := step
  refine ⟨l,h,u,v,cl.2.2.2.2,ch.2.2.2.2,fun L H lu lr hu hr => ?_⟩
  have root : (InputTree.node L H).root = f.inputsDigest := by
    rw [dig]
    change joinCompress256 L.isJoin H.isJoin L.root H.root = _
    rw [lu,lr,hu,hr]
  exact ⟨root,fun T kind same => (InputTree.binding (.node L H) T kind.symm (root.trans same.symm)).imp_left Eq.symm⟩

/-! ## The work of the welded root verifier, read off its own replay

Frames are counted as for `Plain.work`. On the GKR side: the statement
digest, the start frame, the eleven separation frames of the output point,
the output frame, and for each layer one frame per sumcheck message and
one terminal frame (`layerResult`, which `Claim.check` and `Claim.next`
share), likewise for the finishing layer. On the circuit side: the two
frames of the binding context, the two binding seeds, the bound
statement's digest and root frame, one separation frame per coordinate,
one frame per cubic message and the three mask frames before WHIR. Rows
and compressions are those of `stageWork` on the circuit's scheduled WHIR
with the batch `[1, γ]`. Field arithmetic is not counted. -/

@[expose] def weldWork (r : Registration ν k) (f : RootFrontier ν k) (p : ShellWeldedJoinProof r) :
    Option Schedule := do
  let s := instanceFor r f
  let π ← decodeProof 0 s.digest p.root p.gkr
  let req ← reduceProof 0 s.digest p.root π
  let z := Weld.bound r f p.root req p.cells
  let c ← decodeCircuit384 z p.raw
  let init := beginProof z c.root
  let log := replayRounds init c.messages
  let l := Circuit384.terminal z (separation z.circuit.depth init) log.1 (log.2.map Prod.snd)
    c.opening c.response
  let ms := maskBatchSeed log.1 c.opening c.response c.maskEval
  let γ := Scaled384.outside ms
  let w := stageWork z.queries z.depth z.depth 2 ms l.terms (maskedTarget l.offset γ c.maskEval)
    [gf192One,γ] c.root c.stages
  let gkr := ((π.layers ++ [π.finish]).map fun m => m.messages.length + 1).sum
  return {w with frames := 3 + 11 + gkr + 6 + (List.range z.circuit.depth).length +
    c.messages.length + 3 + w.frames}

/-- The schedule of the welded verifier. It reads the registration only. -/
@[expose] def weldSchedule (r : Registration ν k) : Schedule :=
  let s := shape r
  let a := stageSchedule s.queries s.depth s.depth 2
  {a with frames := 3 + 11 + 25*12 + 6 + 2 * s.circuit.depth + 3 + a.frames}

private theorem layer_frames (n : Nat) : ∀ ms : List LayerProof,
    (∀ m ∈ ms, m.messages.length = n) →
    (ms.map fun m => m.messages.length + 1).sum = ms.length * (n+1)
  | [], _ => by simp
  | m :: ms, h => by
    rw [List.map_cons,List.sum_cons,layer_frames n ms (fun x hx => h x (.tail _ hx)),
      h m (.head _),List.length_cons,Nat.succ_mul]
    omega

/-- Measured work of the executable welded verifier on any accepted proof:
its frames and rows equal `weldSchedule`, and its Merkle compressions are at
most the schedule. -/
theorem verifyWeldedRoot_work (r : Registration ν k) (f : RootFrontier ν k)
    (p : ShellWeldedJoinProof r) (ok : verifyWeldedRoot r f p = true) :
    ∃ w, weldWork r f p = some w ∧ w.frames = (weldSchedule r).frames ∧
      w.rows = (weldSchedule r).rows ∧ w.compressions ≤ (weldSchedule r).compressions := by
  simp only [verifyWeldedRoot,Bool.and_eq_true] at ok
  have acc := ok.2
  unfold Weld.check verifyShared at acc
  cases e : verifyKeccakGkr384 0 (instanceFor r f).digest p.root p.gkr with
  | none => rw [e] at acc; cases acc
  | some req =>
    rw [e] at acc
    have bind : verifyBindingBytes (instanceFor r f) p.root req.seed (start r)
        (permWeights (outputPerm 0 (instanceFor r f).digest p.root)) (permWeights req.perm)
        (Weld.expand p.cells) (Weld.expand p.cells) p.raw = true := (Bool.and_eq_true_iff.mp acc).2
    obtain ⟨π,dec,red⟩ := Option.bind_eq_some_iff.mp e
    obtain ⟨_,⟨nl,ml,mf⟩,_⟩ := decodeProof_spec dec
    obtain ⟨vb,_⟩ := (verifyBindingBytes_iff ..).mp bind
    obtain ⟨c,dc,vc⟩ := (verifyCircuitBytes384_iff _ _).mp vb
    let z := Weld.bound r f p.root req p.cells
    have dz : decodeCircuit384 (Weld.bound r f p.root req p.cells) p.raw = some c := dc
    obtain ⟨_,len,checks,_⟩ := verifyCircuitDynamic384_opening z c vc
    obtain ⟨fr,ro,co⟩ := Work.stageWork_le z.queries z.logQueries rfl _ _ _ _ _ _ _ _ _ checks
    obtain ⟨d,cd,n,_⟩ := Weld.geometry_depth z (shape r) (Weld.geometry r f p.root req p.cells)
    have gkr : ((π.layers ++ [π.finish]).map fun m => m.messages.length + 1).sum = 25*12 := by
      rw [layer_frames 11 _ (fun m hm => (List.mem_append.mp hm).elim (ml m) fun h => by
        rw [List.mem_singleton.mp h]; exact mf),List.length_append,nl]
      rfl
    have sched : stageSchedule z.queries z.depth z.depth 2 =
        stageSchedule (shape r).queries (shape r).depth (shape r).depth 2 := by rw [d,n]
    rw [sched] at fr ro co
    refine ⟨?w,?e,?_,?_,?_⟩
    case e =>
      simp only [weldWork,dec,red,dz,Option.bind_eq_bind,Option.bind_some]
      rfl
    · simp only [weldSchedule]
      rw [gkr,List.length_range,len,fr,cd]
      omega
    · exact ro
    · exact co

/-- The packet width, and the measured work of the executable welded
verifier on every accepted proof, depend on the registration only. Neither
the frontier nor the depth or width of the tree below the root enters.
Data-dependent early rejection and machine timing are outside this. -/
theorem verifyWeldedRoot_cost_independent_of_depth (r : Registration ν k)
    (x y : RootFrontier ν k) (a b : ShellWeldedJoinProof r) :
    (encodeWeldedRoot r x a).size = frontWidth ν k * 8 + weldedProofBytes r ∧
    (encodeWeldedRoot r y b).size = (encodeWeldedRoot r x a).size ∧
    (verifyWeldedRoot r x a = true →
      ∃ w, weldWork r x a = some w ∧ w.frames = (weldSchedule r).frames ∧
        w.rows = (weldSchedule r).rows ∧ w.compressions ≤ (weldSchedule r).compressions) :=
  ⟨encodeWeldedRoot_size ..,(encodeWeldedRoot_size ..).trans (encodeWeldedRoot_size ..).symm,
    verifyWeldedRoot_work r x a⟩

/-! The prover can consume its own receipts. Only the new parent packet
survives the join. Pending claims are discharged by the final receiver. -/

inductive WeldedChild (r : Registration ν k) where
  | wallet (f : RootFrontier ν k) (raw : ByteArray)
  | join (f : RootFrontier ν k) (p : ShellWeldedJoinProof r)

namespace Weld
variable {r : Registration ν k}

/-- The same port format serves both proof codecs. -/
@[expose] def ports (r : Registration ν k) (f : RootFrontier ν k) (join : Bool)
    (e : Plain.Equation) : List W :=
  f.words.map embed ++ [ofBit join] ++
    r.leaves.map (fun a => ofBit (!join && a.vk == f.programVk)) ++
    [e.1,e.2.1,e.2.2.1,e.2.2.2.1,e.2.2.2.2]

theorem ports_exact (c : Child r) (e : Plain.Equation) :
    ports r c.front c.isJoin e = c.ports e := rfl

@[expose] def readChild (c : WeldedChild r) :
    Option (RootFrontier ν k × Bool × Plain.Equation) := do
  match c with
  | .wallet f raw =>
    let a ← Child.open (r := r) ⟨f,.wallet raw⟩
    return (f,false,a)
  | .join f p =>
    guard (f.programVk == joinBookVk r && f.canonical && check r f p)
    let req ← verifyKeccakGkr384 0 (instanceFor r f).digest p.root p.gkr
    let a ← walletOperands (bound r f p.root req p.cells) p.raw
    return (f,true,a)

@[expose] def seed (r : Registration ν k) (l h : RootFrontier ν k) (u v : Bool) :=
  let a := CircuitFS.step default leftTag ((if u then 2 else 0) :: l.words)
  let b := CircuitFS.step a rightTag ((if v then 2 else 0) :: h.words)
  CircuitFS.step b pairTag (Scaled.digest (joinBookVk r))

theorem seed_exact (l h : Child r) :
    seed r l.front h.front l.isJoin h.isJoin = joinSeed l h := rfl

abbrev Prepared (r : Registration ν k) := {u : NodeRun r //
  u.assignment.size = start r ∧ u.front.programVk = joinBookVk r ∧ u.front.canonical = true}

@[expose] def prepare (left right : WeldedChild r) : Option (Prepared r) := do
  let (l,u,a) ← readChild left
  let (h,v,b) ← readChild right
  guard (Plain.equation a && Plain.equation b && l.ramPostRoot == h.ramPreRoot)
  let s := seed r l h u v
  let jobs := align l.pending h.pending
  let z ← checkJobsFS384 [] s jobs (proposeJobsFS384 r.keys [] s jobs).messages
  guard (z.rest.isEmpty && decide (z.pending.length ≤ k) && decide (z.events.length ≤ k))
  let f : RootFrontier ν k :=
    ⟨joinBookVk r, joinCompress256 u v l.inputsDigest h.inputsDigest, l.ramPreRoot,
      h.ramPostRoot, packSlots k z.pending⟩
  let values := ports r l u a ++ ports r h v b ++
    ((Scaled.digest f.inputsDigest ++ f.slots.toList.flatMap slotWords).map embed) ++
    z.events.flatMap mergeWires ++ List.replicate ((k-z.events.length)*(4+10*ν)) gf192Zero
  guard (Scaled.fits (Kernel.portWidth r) values)
  let inputs := f.words.map embed ++ values
  let t := values.toArray ++ opticWires gf192RingModel inputs (Kernel.program r).vops
  if ok : t.size = start r ∧ f.canonical = true then
    return ⟨⟨f,z.events,t⟩,ok.1,rfl,ok.2⟩
  else none

end Weld

@[expose] def proveWeldedJoin {r : Registration ν k} (left right : WeldedChild r)
    (salt : Digest384) : Option (RootFrontier ν k × ShellWeldedJoinProof r) := do
  let run ← Weld.prepare left right
  let u := run.val
  let p ← Weld.make r u.front (Weld.witness r u.assignment salt)
  return (u.front,p)

set_option maxRecDepth 4096 in
/-- Completeness for prepared, satisfying assignments within the typed
statement limits. Permutation correctness follows from construction. -/
theorem proveWeldedJoin_complete {r : Registration ν k} (left right : WeldedChild r)
    (salt : Digest384) (u : Weld.Prepared r) (prepared : Weld.prepare left right = some u)
    (valid : ValidCircuitWitness (instanceFor r u.val.front) (Weld.witness r u.val.assignment salt) = true)
    (room : (Weld.circuit r).rows.length + 34 ≤ CircuitDynamicStatement.maxBank)
    (budget : (instanceFor r u.val.front).words.length + 646 ≤ CircuitDynamicStatement.maxWords)
    (paid : AllValid r.keys u.val.front.pending) :
    ∃ p, proveWeldedJoin left right salt = some (u.val.front,p) ∧
      verifyWeldedRoot r u.val.front p = true := by
  obtain ⟨size,vk,canon⟩ := u.property
  obtain ⟨p,h,ok⟩ := Weld.make_complete r _ _ valid room budget (Weld.witness_good r _ salt size)
  refine ⟨p,?_,?_⟩
  · unfold proveWeldedJoin
    exact Option.bind_eq_some_iff.mpr ⟨u,prepared,Option.bind_eq_some_iff.mpr ⟨p,h,rfl⟩⟩
  · have all : u.val.front.pending.all (discharge r.keys) = true := List.all_eq_true.mpr
      (fun c hc => (discharge_iff _ _).mpr (paid c hc))
    exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr vk,canon⟩,all⟩,ok⟩

namespace Regression

@[expose] def weldedWallet (r : Registration 1 2) (i : UInt64) : Option (WeldedChild r) := do
  let a ← wallet i
  let .wallet f raw _ := a.val | none
  return .wallet f raw

@[expose] def weldedPair (r : Registration 1 2) (i : UInt64) :
    Option (RootFrontier 1 2 × ShellWeldedJoinProof r) := do
  let l ← weldedWallet r i
  let h ← weldedWallet r (i+1)
  proveWeldedJoin l h ⟨7,8,9,10,11,i⟩

/-- Four actual wallet proofs and three shared-root joins. A modified
left digest is tested both at child replay and in the packed input cell
of the final verifier. The GKR mutation changes the output claim. -/
@[expose] def checkWeldedJoinBook : Bool := Id.run do
  let some (l,a) := weldedPair reg 0 | return false
  let some (h,b) := weldedPair reg 2 | return false
  let some (f,p) := proveWeldedJoin (r := reg) (.join l a) (.join h b) ⟨7,8,9,10,11,4⟩
    | return false
  let bytes := encodeWeldedRoot reg f p
  let some (x,q) := decodeWeldedRoot reg bytes | return false
  let badL := {l with inputsDigest := changed l.inputsDigest}
  let v := q.cells[0]
  let badCells := {q with cells := q.cells.set 0 {v with w0 := v.w0 ^^^ 1}}
  let v9 := q.cells[9]
  let badCell9 := {q with cells := q.cells.set 9 {v9 with w2 := v9.w2 ^^^ 1}}
  let badRoot := {q with root := {q.root with w0 := q.root.w0 ^^^ 1}}
  let g := q.gkr.set! 104 ((q.gkr[104]?.getD 0) ^^^ 1)
  if sz : g.size = proofBytes 0 then
    let badGkr := {q with gkr := g, gkrSize := sz}
    let whole : Registration 1 2 := {reg with logQueries := shippedLogQueries}
    -- The same two digests under the two-wallet domain and the generic Merkle domain.
    let asWallets := joinCompress256 false false l.inputsDigest h.inputsDigest
    let untagged := defaultCompress256 l.inputsDigest h.inputsDigest
    return (shape reg).numWires == 882 && (shape reg).circuit.rows.length == 937 &&
      bytes.size == 32896 && weldedProofBytes whole == 402032 &&
      (encodeWeldedRoot reg l a).size == bytes.size &&
      x.words == f.words && x.inputsDigest == joinCompress256 true true l.inputsDigest h.inputsDigest &&
      l.inputsDigest == joinCompress256 false false (front 0).inputsDigest (front 1).inputsDigest &&
      decide (weldWork reg x q = some (weldSchedule reg)) &&
      decide (weldWork reg l a = some (weldSchedule reg)) &&
      !(verifyWeldedRoot reg {x with inputsDigest := asWallets} q) &&
      !(verifyWeldedRoot reg {x with inputsDigest := untagged} q) &&
      x.ramPreRoot == (front 0).ramPreRoot && x.ramPostRoot == (front 3).ramPostRoot &&
      x.pending.length == 1 && verifyWeldedRoot reg x q &&
      !(verifyWeldedRoot reg x badCells) && !(verifyWeldedRoot reg x badCell9) &&
      !(verifyWeldedRoot reg x badRoot) && !(verifyWeldedRoot reg x badGkr) &&
      !(verifyWeldedRoot reg {x with inputsDigest := changed x.inputsDigest} q) &&
      !(verifyWeldedRoot reg {x with ramPreRoot := changed x.ramPreRoot} q) &&
      !(verifyWeldedRoot reg {x with ramPostRoot := changed x.ramPostRoot} q) &&
      !(verifyWeldedRoot reg {x with slots := packSlots 2 []} q) &&
      (Weld.readChild (r := reg) (.join badL a)).isNone &&
      (decodeWeldedRoot reg (bytes.push 0)).isNone
  else return false

end Regression
end Aurora.Proof.RecursiveJoinBook
end
