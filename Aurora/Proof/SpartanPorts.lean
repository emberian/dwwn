module
/-
Copyright (c) 2026. Released under the GNU Affero General Public License v3.0.
-/
public import Aurora.Proof.VirtualSpartanMosaic

/-!
# Public coordinates of a packed Spartan witness

The port layout names a contiguous slice of the Boolean cube. Each projection
has its own scheduled opening under the leaf commitment, with the claimed
value supplied by the public port encoding. The verifier checks the slice
bounds before converting any index to bits.
-/

set_option autoImplicit false
public section
namespace Aurora.Proof.VirtualSpartanMosaic.Spartan

open Aurora.Prelude Aurora.Exec Aurora.Exec.FieldsSoA
open Aurora.Exec.Scaled (W)
open Aurora.Exec.JaggedOpening (natWords)
open Aurora.Proof.JaggedRound (Table)
open Aurora.Proof.MBP (mle mle_agrees_on_bool)
open Aurora.Proof.MosaicHolography (gf192EqB_eq_true_iff MosaicSubcubeLayout packMosaicTable)
open Aurora.Proof.TensorCarryKeyWeight (bits)

local notation "F" => gf192RingModel
variable {n : Nat}

/-- The statement frame fixes the input length, including trailing zero
limbs. Each complete triple occupies one field element in limb order. -/
@[expose] def inputWords : List UInt64 → List W
  | [] => []
  | [x] => [⟨x,0,0⟩]
  | [x,y] => [⟨x,y,0⟩]
  | x :: y :: z :: rest => ⟨x,y,z⟩ :: inputWords rest

/-- RAM follows the inputs. Each address and balance uses the same
self-delimiting natural-number encoding as the public frame. -/
@[expose] def portWords (p : LeafPorts) : List W :=
  inputWords p.inputs ++ (p.ram.flatMap ramSlotWords).map fun x => ⟨x,0,0⟩

theorem portWords_single (vk : Hash256) (v : W) (addr pre post : Nat)
    (ha : addr < 2^63) (hp : pre < 2^63) (hq : post < 2^63) :
    portWords ⟨vk,[v.w0,v.w1,v.w2],[⟨addr,pre,post⟩]⟩ =
      [v,⟨UInt64.ofNat addr,0,0⟩,⟨UInt64.ofNat pre,0,0⟩,⟨UInt64.ofNat post,0,0⟩] := by
  have small (t : Nat) (h : t < 2^63) : natWords t = [UInt64.ofNat t] := by
    rw [natWords, dite_eq_left h]
  simp only [portWords, List.flatMap_cons, List.flatMap_nil, ramSlotWords,
    small addr ha, small pre hp, small post hq]
  rfl

@[expose] def ReadBack (G : Table W n) : Nat → List W → Prop
  | _, [] => True
  | start, v :: vs => G (bits n start) = v ∧ ReadBack G (start + 1) vs

instance readBackDecidable (G : Table W n) (start : Nat) (vs : List W) :
    Decidable (ReadBack G start vs) :=
  match vs with
  | [] => isTrue trivial
  | v :: rest =>
    let _ := readBackDecidable G (start + 1) rest
    inferInstanceAs (Decidable (G (bits n start) = v ∧ ReadBack G (start + 1) rest))

@[expose] def PortsBound (L : MosaicSubcubeLayout) (start : Nat)
    (p : LeafPorts) (tables : Tables W) : Prop :=
  start + (portWords p).length ≤ 2^L.ambientVars ∧
    ReadBack (packMosaicTable F L tables) start (portWords p)

instance (L : MosaicSubcubeLayout) (start : Nat) (p : LeafPorts) (tables : Tables W) :
    Decidable (PortsBound L start p tables) := by
  unfold PortsBound
  infer_instance

@[expose] def checkSlice (n : Nat) (root : Digest384) : Nat → List W → List ByteArray → Bool
  | _, [], [] => true
  | start, v :: vs, raw :: rest =>
    verifyMosaicOpening384 raw root (gf192RingModel.ofBoolVec (bits n start)) v &&
      checkSlice n root (start + 1) vs rest
  | _, _, _ => false

@[expose] def verifyPorts (n start : Nat) (p : LeafPorts) (root : Digest384)
    (proofs : List ByteArray) : Bool :=
  decide (start + (portWords p).length ≤ 2^n) && checkSlice n root start (portWords p) proofs

@[expose] def proveSlice (G : Table W n) (salts : Scaled384.SaltSource) :
    Nat → List W → List ByteArray
  | _, [] => []
  | start, _ :: rest =>
    proveMosaicOpening384 G salts (gf192RingModel.ofBoolVec (bits n start)) ::
      proveSlice G salts (start + 1) rest

@[expose] def provePorts (start : Nat) (p : LeafPorts) (G : Table W n)
    (salts : Scaled384.SaltSource) : List ByteArray :=
  proveSlice G salts start (portWords p)

private theorem checkSlice_complete (G : Table W n) (salts : Scaled384.SaltSource)
    (lo : 0 < n) (hi : n ≤ 18) (start : Nat) (vs : List W)
    (bound : ReadBack G start vs) :
    checkSlice n (commitMosaic384 G (salts 0)) start vs (proveSlice G salts start vs) = true := by
  induction vs generalizing start with
  | nil => rfl
  | cons v vs ih =>
    have h := verifyMosaicOpening384_complete G salts (gf192RingModel.ofBoolVec (bits n start)) lo hi
    rw [mle_agrees_on_bool, bound.1] at h
    rw [proveSlice, checkSlice, h, Bool.true_and]
    exact ih _ bound.2

theorem verifyPorts_complete (L : MosaicSubcubeLayout) (start : Nat) (p : LeafPorts)
    (tables : Tables W) (salts : Scaled384.SaltSource)
    (lo : 0 < L.ambientVars) (hi : L.ambientVars ≤ 18) (bound : PortsBound L start p tables) :
    let G := packMosaicTable F L tables
    verifyPorts L.ambientVars start p (commitMosaic384 G (salts 0))
      (provePorts start p G salts) = true :=
  Bool.and_eq_true_iff.mpr ⟨decide_eq_true bound.1, checkSlice_complete _ _ lo hi _ _ bound.2⟩

/-- A failed projection identifies the exact unchecked equality and the
accepted byte stream at that position. Surplus and missing proofs fail. -/
private theorem readBack_or_mismatch (G : Table W n) (root : Digest384) (start : Nat)
    (vs : List W) (proofs : List ByteArray) (ok : checkSlice n root start vs proofs = true) :
    ReadBack G start vs ∨
      ∃ i v raw, vs[i]? = some v ∧ proofs[i]? = some raw ∧
        verifyMosaicOpening384 raw root (gf192RingModel.ofBoolVec (bits n (start+i))) v = true ∧
        G (bits n (start+i)) ≠ v := by
  induction vs generalizing start proofs with
  | nil => exact .inl trivial
  | cons v vs ih =>
    cases proofs with
    | nil => contradiction
    | cons raw rest =>
      rw [checkSlice, Bool.and_eq_true] at ok
      by_cases eq : G (bits n start) = v
      · rcases ih (start+1) rest ok.2 with tail | ⟨i,w,bytes,hv,hp,ran,wrong⟩
        · exact .inl ⟨eq, tail⟩
        · refine .inr ⟨i+1,w,bytes,hv,hp,?_⟩
          rw [← Nat.add_assoc, Nat.add_right_comm]
          exact ⟨ran, wrong⟩
      · exact .inr ⟨0,v,raw,rfl,rfl,ok.1,eq⟩

theorem verifyPorts_exact (L : MosaicSubcubeLayout) (start : Nat) (p : LeafPorts)
    (tables : Tables W) (root : Digest384) (proofs : List ByteArray)
    (ok : verifyPorts L.ambientVars start p root proofs = true)
    (exactOpening : ∀ raw z v, verifyMosaicOpening384 raw root z v = true →
      mle F (packMosaicTable F L tables) z = v) : PortsBound L start p tables := by
  obtain ⟨fit, run⟩ := Bool.and_eq_true_iff.mp ok
  refine ⟨of_decide_eq_true fit, ?_⟩
  rcases readBack_or_mismatch (packMosaicTable F L tables) root _ _ _ run with
    h | ⟨i,v,raw,_,_,accepted,wrong⟩
  · exact h
  · have eq := exactOpening _ _ _ accepted
    rw [mle_agrees_on_bool] at eq
    exact False.elim (wrong eq)

@[expose] def PortEvent (L : MosaicSubcubeLayout) (start : Nat) (p : LeafPorts)
    (tables : Tables W) (salt : Nat → Digest384) (decode : Scaled384.Decoder)
    (decodeSalt : Nat → Digest384 → Nat → Digest384) (proofs : List ByteArray) : Prop :=
  let G := packMosaicTable F L tables
  ∃ i v raw, (portWords p)[i]? = some v ∧ proofs[i]? = some raw ∧
    let z := gf192RingModel.ofBoolVec (bits L.ambientVars (start+i))
    verifyMosaicOpening384 raw (commitMosaic384 G salt) z v = true ∧
    (MosaicOpeningEvent false raw G salt z v decode decodeSalt ∨
      MosaicOpeningEvent true raw G salt z v decode decodeSalt)

theorem verifyPorts_sound (L : MosaicSubcubeLayout) (start : Nat) (p : LeafPorts)
    (tables : Tables W) (salt : Nat → Digest384) (decode : Scaled384.Decoder)
    (decodeSalt : Nat → Digest384 → Nat → Digest384) (proofs : List ByteArray)
    (ok : verifyPorts L.ambientVars start p (commitMosaic384 (packMosaicTable F L tables) salt)
      proofs = true) :
    PortsBound L start p tables ∨ PortEvent L start p tables salt decode decodeSalt proofs := by
  obtain ⟨fit, run⟩ := Bool.and_eq_true_iff.mp ok
  rcases readBack_or_mismatch (packMosaicTable F L tables) _ _ _ _ run with
    h | ⟨i,v,raw,hv,hp,accepted,wrong⟩
  · exact .inl ⟨of_decide_eq_true fit,h⟩
  · rcases verifyMosaicOpening384_sound raw _ salt _ v decode decodeSalt accepted with eq | event
    · rw [mle_agrees_on_bool] at eq
      exact False.elim (wrong eq.symm)
    · exact .inr ⟨i,v,raw,hv,hp,accepted,event⟩

theorem portBits (n i : Nat) :
    bits n i = fun j => decide (i / 2^j.val % 2 = 1) :=
  funext fun _ => Nat.testBit_eq_decide_div_mod_eq

/-- In a width-three witness the four upper slots hold the input, address,
pre-balance and post-balance. Changing the post-balance alone no longer
matches the committed coordinates. The lower half stays outside the public slice. -/
theorem port_slice_witness :
    let L : MosaicSubcubeLayout := ⟨3, #[⟨3, #[]⟩]⟩
    let p : LeafPorts := ⟨⟨1,2,3,4⟩,[9,3,1],[⟨0,100,98⟩]⟩
    let tables : Tables W := fun _ _ x =>
      match Aurora.Proof.MBP.toNatBits x with
      | 4 => ⟨9,3,1⟩
      | 5 => gf192Zero
      | 6 => ⟨100,0,0⟩
      | 7 => ⟨98,0,0⟩
      | _ => ⟨37,0,0⟩
    let salts : Scaled384.SaltSource := fun s i =>
      ⟨UInt64.ofNat s, UInt64.ofNat i,3,4,5,6⟩
    let G := packMosaicTable F L tables
    let root := commitMosaic384 G (salts 0)
    let proofs := provePorts 4 p G salts
    PortsBound L 4 p tables ∧ ReadBack G 4 (portWords p) ∧
    ¬ PortsBound L 4 {p with ram := [⟨0,100,97⟩]} tables ∧
    verifyPorts 3 4 p root proofs = true ∧
    verifyPorts 3 5 p root proofs = false := by
  intro L p tables salts G root proofs
  have words := portWords_single p.semVk ⟨9,3,1⟩ 0 100 98 (by decide) (by decide) (by decide)
  have changed := portWords_single p.semVk ⟨9,3,1⟩ 0 100 97 (by decide) (by decide) (by decide)
  have bound : PortsBound L 4 p tables := by
    rw [PortsBound]
    erw [words]
    simp only [ReadBack, portBits]
    refine ⟨by decide,?_,?_,?_,?_,trivial⟩ <;>
      exact (gf192EqB_eq_true_iff _ _).mp (by decide +kernel)
  refine ⟨bound,bound.2,?_,verifyPorts_complete L 4 p tables salts (by decide) (by decide) bound,?_⟩
  · rw [PortsBound]
    erw [changed]
    intro bad
    simp only [ReadBack, portBits] at bad
    have h := congrArg GF192Word.w0 bad.2.2.2.2.1
    revert h
    decide +kernel
  · rw [verifyPorts]
    erw [words]
    rfl

end Aurora.Proof.VirtualSpartanMosaic.Spartan
end
