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

theorem inputWords_length : ∀ xs : List UInt64,
    (inputWords xs).length = (xs.length + 2) / 3
  | [] => rfl
  | [_] => by simp [inputWords]
  | [_, _] => by simp [inputWords]
  | _ :: _ :: _ :: rest => by
    simp only [inputWords, List.length_cons, inputWords_length rest]
    omega

theorem inputWords_append_inj_of_length :
    ∀ (xs ys : List UInt64) (a b : List W),
      xs.length = ys.length →
      inputWords xs ++ a = inputWords ys ++ b →
      xs = ys ∧ a = b
  | [], [], a, b, _, h => ⟨rfl, h⟩
  | [x], [y], a, b, _, h => by
    simp only [inputWords, List.cons_append, List.nil_append, List.cons.injEq] at h
    obtain ⟨hw, hr⟩ := h
    have hx : x = y := congrArg GF192Word.w0 hw
    subst hx
    exact ⟨rfl, hr⟩
  | [x₁, x₂], [y₁, y₂], a, b, _, h => by
    simp only [inputWords, List.cons_append, List.nil_append, List.cons.injEq] at h
    obtain ⟨hw, hr⟩ := h
    have h1 : x₁ = y₁ := congrArg GF192Word.w0 hw
    have h2 : x₂ = y₂ := congrArg GF192Word.w1 hw
    subst h1 h2
    exact ⟨rfl, hr⟩
  | x₁ :: x₂ :: x₃ :: xs, y₁ :: y₂ :: y₃ :: ys, a, b, hLen, h => by
    simp only [inputWords, List.cons_append, List.cons.injEq] at h
    obtain ⟨hw, hr⟩ := h
    have h1 : x₁ = y₁ := congrArg GF192Word.w0 hw
    have h2 : x₂ = y₂ := congrArg GF192Word.w1 hw
    have h3 : x₃ = y₃ := congrArg GF192Word.w2 hw
    obtain ⟨hRest, hTail⟩ :=
      inputWords_append_inj_of_length xs ys a b (by simp at hLen; omega) hr
    subst h1 h2 h3 hRest
    exact ⟨rfl, hTail⟩
  | [], _ :: _, _, _, hLen, _ => by simp at hLen
  | _ :: _, [], _, _, hLen, _ => by simp at hLen
  | [_], _ :: _ :: _, _, _, hLen, _ => by simp at hLen
  | _ :: _ :: _, [_], _, _, hLen, _ => by simp at hLen
  | [_, _], _ :: _ :: _ :: _, _, _, hLen, _ => by simp at hLen
  | _ :: _ :: _ :: _, [_, _], _, _, hLen, _ => by simp at hLen

/-- RAM follows the inputs. Each address and balance uses the same
self-delimiting natural-number encoding as the public frame. -/
@[expose] def portWords (p : LeafPorts) : List W :=
  inputWords p.inputs ++ (p.ram.flatMap ramSlotWords).map fun x => ⟨x,0,0⟩

private theorem natWords_ne_nil (m : Nat) : natWords m ≠ [] := by
  unfold natWords
  split <;> simp

private theorem ramSlotWords_ne_nil (s : Aurora.Proof.FoldCore.RamSlotVal) :
    ramSlotWords s ≠ [] := by
  simp only [ramSlotWords, ne_eq, List.append_eq_nil_iff, not_and]
  intro h
  exact False.elim (natWords_ne_nil s.addr h.1)

private theorem ramFlatMap_inj :
    ∀ (xs ys : List Aurora.Proof.FoldCore.RamSlotVal),
      xs.flatMap ramSlotWords = ys.flatMap ramSlotWords → xs = ys
  | [], [], _ => rfl
  | a :: _, [], h => by
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_eq_nil_iff] at h
    exact False.elim (ramSlotWords_ne_nil a h.1)
  | [], b :: _, h => by
    simp only [List.flatMap_cons, List.flatMap_nil] at h
    have h' := h.symm
    simp only [List.append_eq_nil_iff] at h'
    exact False.elim (ramSlotWords_ne_nil b h'.1)
  | a :: as, b :: bs, h => by
    simp only [List.flatMap_cons] at h
    obtain ⟨hab, hrest⟩ := ramSlotWords_append_inj a b _ _ h
    rw [hab, ramFlatMap_inj as bs hrest]

private theorem u64Word_map_inj :
    ∀ (xs ys : List UInt64),
      xs.map (fun x => (⟨x, 0, 0⟩ : W)) = ys.map (fun x => (⟨x, 0, 0⟩ : W)) → xs = ys
  | [], [], _ => rfl
  | _ :: _, [], h => by cases h
  | [], _ :: _, h => by cases h
  | x :: xs, y :: ys, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    have hx : x = y := congrArg GF192Word.w0 h.1
    rw [hx, u64Word_map_inj xs ys h.2]

/-- Once `semVk` and `inputs.length` are fixed by the public frame, `portWords`
is injective over arbitrary `LeafPorts`, including multi-word `≥ 2^63` RAM values. -/
theorem portWords_injective_of_length (p q : LeafPorts)
    (hVk : p.semVk = q.semVk) (hLen : p.inputs.length = q.inputs.length)
    (hWords : portWords p = portWords q) : p = q := by
  obtain ⟨pvk, pins, pram⟩ := p
  obtain ⟨qvk, qins, qram⟩ := q
  dsimp only at hVk hLen
  subst hVk
  rw [portWords, portWords] at hWords
  obtain ⟨hIns, hRamW⟩ := inputWords_append_inj_of_length pins qins _ _ hLen hWords
  have hRam := ramFlatMap_inj pram qram (u64Word_map_inj _ _ hRamW)
  subst hIns hRam
  rfl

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

private theorem natWords_two_word (lo hi : Nat) (hLo : lo < 2^63) (hHi0 : 0 < hi) (hHi : hi < 2^63) :
    natWords (hi * 2^63 + lo) = [UInt64.ofNat (2^63 + lo), UInt64.ofNat hi] := by
  have hGe : ¬ (hi * 2^63 + lo < 2^63) := by omega
  have hMod : (hi * 2^63 + lo) % 2^63 = lo := by omega
  have hDiv : (hi * 2^63 + lo) / 2^63 = hi := by omega
  rw [natWords, dite_eq_right hGe, hMod, hDiv, natWords, dite_eq_left hHi]

/-- Closed non-vacuity witness exercising `PortsBound`, `verifyPorts = true`, and
`portWords_injective_of_length` on a multi-word `≥ 2^63` RAM balance (`2^63 + 19`
occupies two `natWords` limbs), verifying that tampering either the low or the
high limb breaks `PortsBound` and changes `portWords`. -/
theorem port_large_ram_witness :
    let L : MosaicSubcubeLayout := ⟨3, #[⟨3, #[]⟩]⟩
    let preBig : Nat := 2^63 + 19
    let postBig : Nat := 2^63 + 17
    let p : LeafPorts := ⟨⟨1, 2, 3, 4⟩, [9, 3, 1], [⟨0, preBig, postBig⟩]⟩
    let pLow : LeafPorts := { p with ram := [⟨0, 2^63 + 18, postBig⟩] }
    let pHigh : LeafPorts := { p with ram := [⟨0, 2 * 2^63 + 19, postBig⟩] }
    let tables : Tables W := fun _ _ x =>
      match Aurora.Proof.MBP.toNatBits x with
      | 0 => ⟨9, 3, 1⟩
      | 1 => gf192Zero
      | 2 => ⟨UInt64.ofNat (2^63 + 19), 0, 0⟩
      | 3 => ⟨1, 0, 0⟩
      | 4 => ⟨UInt64.ofNat (2^63 + 17), 0, 0⟩
      | 5 => ⟨1, 0, 0⟩
      | _ => ⟨42, 0, 0⟩
    let salts : Scaled384.SaltSource := fun s i =>
      ⟨UInt64.ofNat s, UInt64.ofNat i, 3, 4, 5, 6⟩
    let G := packMosaicTable F L tables
    let root := commitMosaic384 G (salts 0)
    let proofs := provePorts 0 p G salts
    (natWords preBig).length = 2 ∧
    PortsBound L 0 p tables ∧
    verifyPorts 3 0 p root proofs = true ∧
    ¬ PortsBound L 0 pLow tables ∧
    ¬ PortsBound L 0 pHigh tables ∧
    portWords p ≠ portWords pLow ∧
    portWords p ≠ portWords pHigh := by
  intro L preBig postBig p pLow pHigh tables salts G root proofs
  have hZero : natWords 0 = [UInt64.ofNat 0] := by rw [natWords, dite_eq_left (by decide)]
  have hPre : natWords preBig = [UInt64.ofNat (2^63 + 19), UInt64.ofNat 1] :=
    natWords_two_word 19 1 (by decide) (by decide) (by decide)
  have hPost : natWords postBig = [UInt64.ofNat (2^63 + 17), UInt64.ofNat 1] :=
    natWords_two_word 17 1 (by decide) (by decide) (by decide)
  have hPreLow : natWords (2^63 + 18) = [UInt64.ofNat (2^63 + 18), UInt64.ofNat 1] :=
    natWords_two_word 18 1 (by decide) (by decide) (by decide)
  have hPreHigh : natWords (2 * 2^63 + 19) = [UInt64.ofNat (2^63 + 19), UInt64.ofNat 2] :=
    natWords_two_word 19 2 (by decide) (by decide) (by decide)
  have hWordsP : portWords p =
      [⟨9, 3, 1⟩, gf192Zero, ⟨UInt64.ofNat (2^63 + 19), 0, 0⟩, ⟨1, 0, 0⟩,
       ⟨UInt64.ofNat (2^63 + 17), 0, 0⟩, ⟨1, 0, 0⟩] := by
    simp only [portWords, p, inputWords, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      ramSlotWords, hZero, hPre, hPost]
    rfl
  have hWordsLow : portWords pLow =
      [⟨9, 3, 1⟩, gf192Zero, ⟨UInt64.ofNat (2^63 + 18), 0, 0⟩, ⟨1, 0, 0⟩,
       ⟨UInt64.ofNat (2^63 + 17), 0, 0⟩, ⟨1, 0, 0⟩] := by
    simp only [portWords, pLow, p, inputWords, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      ramSlotWords, hZero, hPreLow, hPost]
    rfl
  have hWordsHigh : portWords pHigh =
      [⟨9, 3, 1⟩, gf192Zero, ⟨UInt64.ofNat (2^63 + 19), 0, 0⟩, ⟨2, 0, 0⟩,
       ⟨UInt64.ofNat (2^63 + 17), 0, 0⟩, ⟨1, 0, 0⟩] := by
    simp only [portWords, pHigh, p, inputWords, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      ramSlotWords, hZero, hPreHigh, hPost]
    rfl
  have hBound : PortsBound L 0 p tables := by
    rw [PortsBound]
    erw [hWordsP]
    simp only [ReadBack, portBits]
    refine ⟨by decide, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩ <;>
      exact (gf192EqB_eq_true_iff _ _).mp (by decide +kernel)
  have hNotLow : ¬ PortsBound L 0 pLow tables := by
    rw [PortsBound]
    erw [hWordsLow]
    intro bad
    simp only [ReadBack, portBits] at bad
    have h := congrArg GF192Word.w0 bad.2.2.2.1
    revert h
    decide +kernel
  have hNotHigh : ¬ PortsBound L 0 pHigh tables := by
    rw [PortsBound]
    erw [hWordsHigh]
    intro bad
    simp only [ReadBack, portBits] at bad
    have h := congrArg GF192Word.w0 bad.2.2.2.2.1
    revert h
    decide +kernel
  have hNeLow : portWords p ≠ portWords pLow := by
    intro hEq
    have hp := portWords_injective_of_length p pLow rfl rfl hEq
    have hPreEq := congrArg (fun x : LeafPorts => (x.ram.headD default).preVal) hp
    exact (by omega : preBig ≠ 2^63 + 18) hPreEq
  have hNeHigh : portWords p ≠ portWords pHigh := by
    intro hEq
    have hp := portWords_injective_of_length p pHigh rfl rfl hEq
    have hPreEq := congrArg (fun x : LeafPorts => (x.ram.headD default).preVal) hp
    exact (by omega : preBig ≠ 2 * 2^63 + 19) hPreEq
  exact ⟨by rw [hPre]; rfl, hBound,
    verifyPorts_complete L 0 p tables salts (by decide) (by decide) hBound,
    hNotLow, hNotHigh, hNeLow, hNeHigh⟩

end Aurora.Proof.VirtualSpartanMosaic.Spartan
end
