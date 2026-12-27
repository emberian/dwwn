module

public import Aurora.Exec.KeccakGkr384.Accelerate
public import Aurora.Exec.LazyDotWide

/-!
# First sumcheck message and fold over Boolean affine columns

The three unbound Keccak columns and their adjacent differences are bits.
In the first cubic message all eight products have a bit factor. In the
first fold only interpolation of the public weight needs a full product.
Subsequent folds use the same field expressions with wide multiplication.
-/

set_option autoImplicit false
public section
namespace Aurora.Exec.KeccakGkr384
open Aurora.Prelude Aurora.Exec.FieldsSoA Aurora.Exec.PrivateWorkloads
open Aurora.Proof.ProvableCircuit Aurora.Proof.JaggedRound Aurora.Proof.JaggedLayout

variable {p : Nat}

namespace FirstFold

@[inline, expose] def selectWord (x b : W) : W :=
  let mask := -b.w0
  ⟨x.w0 &&& mask, x.w1 &&& mask, x.w2 &&& mask⟩

private theorem selectWord_eq (x : W) {b : W} (hb : IsGf192Bit b) :
    selectWord x b = gf192MulExec x b := by
  rcases hb with rfl | rfl
  · rw [show gf192MulExec x gf192Zero = gf192Zero from gf192RingModel.mul_zero x]
    simp only [selectWord, gf192Zero, UInt64.neg_zero, UInt64.and_zero]
  · rw [show gf192MulExec x gf192One = x from gf192RingModel.mul_one x]
    simp only [selectWord, gf192One, UInt64.and_neg_one]

private theorem bitAdd {x y : W} (hx : IsGf192Bit x) (hy : IsGf192Bit y) :
    IsGf192Bit (gf192AddExec x y) := (isGf192Bit_add hx hy).1

private theorem bitMul {x y : W} (hx : IsGf192Bit x) (hy : IsGf192Bit y) :
    IsGf192Bit (gf192MulExec x y) := (isGf192Bit_mul hx hy).1

@[inline, expose] def bitRow (w dw l dl r dr o d : W) : Words W :=
  let q0 := gf192AddExec (selectWord l r) o
  let q1 := gf192AddExec (gf192AddExec (selectWord l dr) (selectWord dl r)) d
  let q2 := selectWord dl dr
  (selectWord w q0, gf192AddExec (selectWord w q2) (selectWord dw q1), selectWord dw q2)

private theorem bitRow_eq (w dw : W) {l dl r dr o d : W}
    (hl : IsGf192Bit l) (hdl : IsGf192Bit dl) (hr : IsGf192Bit r) (hdr : IsGf192Bit dr)
    (ho : IsGf192Bit o) (hd : IsGf192Bit d) :
    bitRow w dw l dl r dr o d = rowWords gf192RingModel w dw l dl r dr o d := by
  simp only [bitRow, selectWord_eq _ hr, selectWord_eq _ hdr,
    selectWord_eq _ (bitAdd (bitMul hl hr) ho), selectWord_eq _ (bitMul hdl hdr),
    selectWord_eq _ (bitAdd (bitAdd (bitMul hl hdr) (bitMul hdl hr)) hd)]
  rfl

@[expose] def Bits (t : Array W) : Prop :=
  ∀ i, IsGf192Bit (t.getD i gf192Zero)

@[expose] def Binary (a : ColumnArrays W) : Prop := Bits a.l ∧ Bits a.r ∧ Bits a.o

private theorem read_bits (bs : Array UInt64) (rc : UInt64) (i : Nat) :
    let t := readRound bs rc i
    IsGf192Bit t.1 ∧ IsGf192Bit t.2.1 ∧ IsGf192Bit t.2.2 := by
  simp only [readRound]
  split
  · exact ⟨bitAdd (.inr rfl) (isGf192Bit_ofBit _), isGf192Bit_ofBit _,
      bitAdd (isGf192Bit_ofBit _) (isGf192Bit_ofBit _)⟩
  · exact ⟨.inl rfl,.inl rfl,.inl rfl⟩

private theorem pack_three {n : Nat} (w : Cube n → W) (a : Cube n → Words W)
    (h : ∀ y, IsGf192Bit (a y).1 ∧ IsGf192Bit (a y).2.1 ∧ IsGf192Bit (a y).2.2) :
    Binary (ColumnArrays.pack
      ⟨w, fun y => (a y).1, fun y => (a y).2.1, fun y => (a y).2.2⟩) := by
  have pack (f : Cube n → W) (h : ∀ y, IsGf192Bit (f y)) :
      Bits (ColumnArrays.packOne f) := by
    intro i
    simp only [Array.getD_eq_getD_getElem?, ColumnArrays.packOne, Array.getElem?_ofFn]
    split
    · exact h _
    · exact .inl rfl
  exact ⟨pack (fun y => (a y).1) (fun y => (h y).1),
    pack (fun y => (a y).2.1) (fun y => (h y).2.1),
    pack (fun y => (a y).2.2) (fun y => (h y).2.2)⟩

private theorem cell_bits {n : Nat} (rc : UInt64) (s : Batch p) (y : Cube (n+p)) :
    let t := roundCells rc s y
    IsGf192Bit t.1 ∧ IsGf192Bit t.2.1 ∧ IsGf192Bit t.2.2 :=
  read_bits (preparedLanes (s (instances (n := n) y))) rc
    (cubeIndex (positions (p := p) y))

private theorem round_packed_binary {n : Nat} (rc : UInt64) (s : Batch p) (w : Weights p n) :
    Binary (ColumnArrays.pack (roundColumns rc s w)) := by
  unfold roundColumns
  exact pack_three w.table (roundCells (n := n) rc s) (cell_bits (n := n) rc s)

theorem round_binary (rc : UInt64) (s : Batch p) (w : Weights p) :
    Binary (roundArrays rc s w) := by
  rw [roundArrays_exact]
  exact round_packed_binary rc s w

theorem left_bits (rc : UInt64) (s : Batch p) (w : Weights p) :
    Bits (roundArrays rc s w).l := (round_binary rc s w).1

@[expose] def message (m : Nat) (a : ColumnArrays W) : Words W :=
  sumAdjacentWords gf192RingModel m fun i =>
    let j := 2*i
    let w := a.w.getD j gf192Zero
    let l := a.l.getD j gf192Zero
    let r := a.r.getD j gf192Zero
    let o := a.o.getD j gf192Zero
    bitRow w (gf192AddExec (a.w.getD (j+1) gf192Zero) w)
      l (gf192AddExec (a.l.getD (j+1) gf192Zero) l)
      r (gf192AddExec (a.r.getD (j+1) gf192Zero) r)
      o (gf192AddExec (a.o.getD (j+1) gf192Zero) o)

theorem message_eq (m : Nat) (a : ColumnArrays W) (h : Binary a) :
    message m a = honestWordsArray gf192RingModel m a := by
  apply congrArg (sumAdjacentWords gf192RingModel m)
  funext i
  obtain ⟨l,r,o⟩ := h
  let j := 2*i
  exact bitRow_eq _ _ (l j) (bitAdd (l (j+1)) (l j)) (r j) (bitAdd (r (j+1)) (r j))
    (o j) (bitAdd (o (j+1)) (o j))

@[expose] def bindBits (n : Nat) (a : Array W) (x : W) : Array W :=
  Array.ofFn fun i : Fin n =>
    let lo := a.getD (2*i.val) gf192Zero
    gf192AddExec lo (selectWord x (gf192AddExec (a.getD (2*i.val+1) gf192Zero) lo))

private theorem bindBits_eq (n : Nat) (a : Array W) (x : W) (h : Bits a) :
    bindBits n a x = bindPairs gf192RingModel n a x := by
  apply congrArg Array.ofFn
  funext i
  let j := 2*i.val
  have comm (b : W) : gf192MulExec x b = gf192MulExec b x := gf192RingModel.mul_comm _ _
  dsimp only
  rw [selectWord_eq x (bitAdd (h (j+1)) (h j)), comm]
  rfl

/-- Use the existing wide product for the remaining full field operations. -/
@[expose] def wideMul (a b : W) : W :=
  (GF192Wide.mul a b).reduce

@[expose] def fastModel := withNativeOps gf192RingModel gf192AddExec wideMul rfl
  (funext fun a => funext fun b => (GF192Wide.reduce_mul a b).symm)

private theorem fastModel_eq : fastModel = gf192RingModel := by
  have go (op : W → W → W) (h : gf192RingModel.mul = op) :
      withNativeOps gf192RingModel gf192AddExec op rfl h = gf192RingModel := by
    subst op
    rfl
  apply go

@[expose] def remaining : Nat → Digest384 → ColumnArrays W → LayerProof
  | 0, seed, a => sendLayerArray 0 seed a
  | m+1, seed, a =>
    let msg := honestWordsArray fastModel m a
    let next := Circuit384.nextRound seed msg
    let rest := remaining m next (bindColsArray fastModel m a (CircuitFS.sample next))
    ⟨msg :: rest.messages, rest.terminal⟩

private theorem remaining_eq (n : Nat) (seed : Digest384) (a : ColumnArrays W) :
    remaining n seed a = sendLayerArray n seed a := by
  induction n generalizing a seed with
  | zero => rfl
  | succ n ih => simp only [remaining, sendLayerArray, ih, fastModel_eq]

@[expose] def bind (m : Nat) (a : ColumnArrays W) (x : W) : ColumnArrays W :=
  ⟨bindPairs fastModel (2^m) a.w x, bindBits (2^m) a.l x,
    bindBits (2^m) a.r x, bindBits (2^m) a.o x⟩

theorem bind_eq (m : Nat) (a : ColumnArrays W) (x : W) (h : Binary a) :
    bind m a x = bindColsArray gf192RingModel m a x := by
  rw [bind, fastModel_eq, bindBits_eq _ _ _ h.1, bindBits_eq _ _ _ h.2.1, bindBits_eq _ _ _ h.2.2]
  rfl

@[expose] def send : Nat → Digest384 → ColumnArrays W → LayerProof
  | 0, seed, a => sendLayerArray 0 seed a
  | m+1, seed, a =>
    let msg := message m a
    let next := Circuit384.nextRound seed msg
    let rest := remaining m next (bind m a (CircuitFS.sample next))
    ⟨msg :: rest.messages, rest.terminal⟩

theorem send_eq (n : Nat) (seed : Digest384) (a : ColumnArrays W) (h : Binary a) :
    send n seed a = sendLayerArray n seed a := by
  cases n with
  | zero => rfl
  | succ m => simp only [send, message_eq m a h, bind_eq m a _ h, remaining_eq, sendLayerArray]

end FirstFold

@[expose] def proveRoundBits (seed : Digest384) (rc : UInt64) (s : Batch p) (w : Weights p) :
    LayerProof :=
  FirstFold.send (11+p) seed (roundArrays rc s w)

theorem proveRoundBits_eq (seed : Digest384) (rc : UInt64) (s : Batch p) (w : Weights p) :
    proveRoundBits seed rc s w = proveRound seed rc s w := by
  rw [proveRoundBits, proveRound_eq, proveRoundArray,
    FirstFold.send_eq _ _ _ (FirstFold.round_binary ..)]

end Aurora.Exec.KeccakGkr384
end
