module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Target.EvmStackProof

/-!
# The stack compiler against Core's residue ring

`compileEvmStack` takes natural coefficients, and its byte-level contract
`accepts` evaluates with explicit reductions. The same verdict is stated here
in the lawful ring `ModRing q`. Coefficients act through `ModRing.ofNat`, and
calldata is the canonical 32-byte encoding of a typed residue vector. The
published runtime checks the calldata length and every range on chain, so a
typed caller needs no authenticated-input assumption. Neither primality nor a
bound on intermediate products is used.
-/

set_option autoImplicit false
public section
namespace Aurora.Target.JauneEvm

open Aurora.Core.Syntax Aurora.Target.Receiver
open Aurora.Mounts.JauneEvmMount (readWordBE readBytesBE readBytesBE_nat_eq readBytesBE_shift
  wordToBytes32BE wordToBytes32BE_length wordByteBE_toNat)
open StackSched

/-- Natural coefficients acting on residues modulo `q`. -/
@[expose] def residueAlg (q : Nat) (hq : 1 < q) : ReceiverAlg Nat (ModRing q hq) where
  zero := ModRing.zero
  ofConst := ModRing.ofNat
  add := ModRing.add
  sub := fun x y => ModRing.add x (ModRing.neg y)
  mul := ModRing.mul
  neg := ModRing.neg
  scale := fun k x => ModRing.mul (ModRing.ofNat k) x
  isZero := fun x => decide (x = ModRing.zero)

section Residues
variable {q : Nat} {hq : 1 < q}

private theorem alg_const (c : Nat) : ((residueAlg q hq).ofConst c).val = c % q := rfl
private theorem alg_add (x y : ModRing q hq) :
    ((residueAlg q hq).add x y).val = (x.val + y.val) % q := rfl
private theorem alg_sub (x y : ModRing q hq) :
    ((residueAlg q hq).sub x y).val = (x.val + (q - y.val) % q) % q := rfl
private theorem alg_mul (x y : ModRing q hq) :
    ((residueAlg q hq).mul x y).val = (x.val * y.val) % q := rfl
private theorem alg_neg (x : ModRing q hq) :
    ((residueAlg q hq).neg x).val = (q - x.val) % q := rfl
private theorem alg_scale (k : Nat) (x : ModRing q hq) :
    ((residueAlg q hq).scale k x).val = (k % q * x.val) % q := rfl
private theorem ofNat_val (n : Nat) : (ModRing.ofNat n : ModRing q hq).val = n % q := rfl

private theorem alg_isZero (x : ModRing q hq) :
    (residueAlg q hq).isZero x = decide (x.val = 0) := by
  change decide (x = ModRing.zero) = decide (x.val = 0)
  rw [decide_eq_decide]
  exact ⟨fun h => congrArg ModRing.val h, fun h => ModRing.mk_eq h⟩

private theorem get_residue (xs : List Nat) (i : Nat) :
    (algTapeGet (residueAlg q hq) (xs.map ModRing.ofNat) i).val = p251TapeGet xs i q := by
  unfold algTapeGet p251TapeGet
  rw [List.getElem?_map]
  cases xs[i]? <;> rfl

private theorem step_residue (xs tape : List Nat) (ok : Bool) (op : VOp Nat) :
    evalVOpAlg (residueAlg q hq) (xs.map ModRing.ofNat) (tape.map ModRing.ofNat, ok) op =
      Prod.map (List.map ModRing.ofNat) id (evalVOpModP251 xs (tape, ok) op q) := by
  have reduce (i : Nat) : (p251TapeGet xs i q) % q = p251TapeGet xs i q :=
    Nat.mod_eq_of_lt (p251TapeGet_lt_p251 xs i q (Nat.lt_trans Nat.zero_lt_one hq))
  cases op with
  | assertZero i =>
    simp only [evalVOpAlg, evalVOpModP251, Prod.map, id_eq, alg_isZero, get_residue]
  | _ =>
    simp only [evalVOpAlg, evalVOpModP251, Prod.map, id_eq, List.map_append,
      List.map_cons, List.map_nil]
    apply congrArg (fun v => (tape.map (ModRing.ofNat (hq := hq)) ++ [v], ok))
    apply ModRing.mk_eq
    simp only [alg_const, alg_add, alg_sub, alg_mul, alg_neg, alg_scale, ofNat_val,
      get_residue, Nat.mod_mod, Nat.add_mod_mod, reduce]

end Residues

/-- The compiler's reduction-explicit evaluator is the residue-ring receiver,
wire for wire. Unreduced inputs enter through `ModRing.ofNat`. -/
theorem residueAlg_agrees {q : Nat} (hq : 1 < q) (xs : List Nat) (ops : List (VOp Nat)) :
    evalVProgAlg (residueAlg q hq) (xs.map ModRing.ofNat) ops =
      Prod.map (List.map ModRing.ofNat) id (evalVProgModP251 xs ops q) := by
  suffices h : ∀ t : List Nat × Bool,
      ops.foldl (evalVOpAlg (residueAlg q hq) (xs.map ModRing.ofNat))
          (Prod.map (List.map ModRing.ofNat) id t) =
        Prod.map (List.map ModRing.ofNat) id
          (ops.foldl (evalVOpModP251 xs (modulusP := q)) t) from h ([], true)
  induction ops with
  | nil => intro; rfl
  | cons op ops ih =>
    rintro ⟨tape, ok⟩
    rw [List.foldl_cons, List.foldl_cons, Prod.map, id_eq, step_residue, ih]

private theorem map_ofNat_val {q : Nat} {hq : 1 < q} (xs : List (ModRing q hq)) :
    (xs.map ModRing.val).map (ModRing.ofNat (hq := hq)) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons, List.map_cons, ih]
    exact congrArg (· :: xs) (ModRing.mk_eq (Nat.mod_eq_of_lt x.lt))

/-- On typed inputs the two evaluators return the same verdict. -/
theorem residueAlg_verdict {q : Nat} (hq : 1 < q) (inputs : List (ModRing q hq))
    (ops : List (VOp Nat)) :
    (evalVProgAlg (residueAlg q hq) inputs ops).2 =
      (evalVProgModP251 (inputs.map ModRing.val) ops q).2 := by
  have h := residueAlg_agrees hq (inputs.map ModRing.val) ops
  rw [map_ofNat_val] at h
  rw [h]
  cases evalVProgModP251 (inputs.map ModRing.val) ops q
  rfl

/-- Canonical calldata of a residue vector: one big-endian word per entry. -/
@[expose] def encodeResidues {q : Nat} {hq : 1 < q} : List (ModRing q hq) → List UInt8
  | [] => []
  | x :: xs => wordToBytes32BE (BitVec.ofNat 256 x.val) ++ encodeResidues xs

theorem encodeResidues_length {q : Nat} {hq : 1 < q} (xs : List (ModRing q hq)) :
    (encodeResidues xs).length = 32 * xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [encodeResidues, List.length_append, wordToBytes32BE_length, ih, List.length_cons]
    omega

/-- Word `i` of the encoding is entry `i`, and zero past the end. -/
private theorem readWordBE_encodeResidues {q : Nat} {hq : 1 < q} (hw : q ≤ 2 ^ 256) :
    (xs : List (ModRing q hq)) → (i : Nat) →
    readWordBE (fun k => (encodeResidues xs).getD k 0) (32 * i) =
      BitVec.ofNat 256 (vTapeGet (ModRing.ringModel q hq) xs i).val
  | [], i => by
    unfold readWordBE vTapeGet ModRing.ringModel ModRing.zero
    have hZ : readBytesBE (fun k => ([] : List UInt8).getD k 0) (32 * i) 32 = 0 := by
      apply readBytesBE_nat_eq _ 32 (32 * i) 0 (by decide)
      intro j _; simp
    rw [encodeResidues, hZ]; rfl
  | x :: xs, 0 => by
    unfold readWordBE vTapeGet
    simp only [Nat.mul_zero, List.getElem?_cons_zero, encodeResidues]
    have hLt : x.val < 2 ^ 256 := Nat.lt_of_lt_of_le x.lt hw
    have hBytes : readBytesBE (fun k =>
        (wordToBytes32BE (BitVec.ofNat 256 x.val) ++ encodeResidues xs).getD k 0) 0 32 =
        x.val := by
      apply readBytesBE_nat_eq _ 32 0 x.val hLt
      intro j hj
      simp only [Nat.zero_add, List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_left (by rw [wordToBytes32BE_length]; exact hj)]
      simp only [wordToBytes32BE, List.getElem?_map, List.getElem?_range hj, Option.map_some,
        Option.getD_some, wordByteBE_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLt]
      have hExp : (31 - j) * 8 = 8 * (32 - 1 - j) := by omega
      rw [hExp]
    rw [hBytes]
  | x :: xs, i + 1 => by
    unfold readWordBE vTapeGet
    simp only [List.getElem?_cons_succ, encodeResidues]
    have hShift : readBytesBE (fun k =>
        (wordToBytes32BE (BitVec.ofNat 256 x.val) ++ encodeResidues xs).getD k 0)
        (32 * (i + 1)) 32 =
      readBytesBE (fun k => (encodeResidues xs).getD k 0) (32 * i) 32 := by
      apply readBytesBE_shift
      intro j _
      simp only [List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_right (by rw [wordToBytes32BE_length]; omega)]
      rw [wordToBytes32BE_length, show 32 * (i + 1) + j - 32 = 32 * i + j by omega]
    rw [hShift]
    exact readWordBE_encodeResidues hw xs i

private theorem readInput_encodeResidues {q : Nat} {hq : 1 < q} (hw : q ≤ 2 ^ 256)
    (xs : List (ModRing q hq)) (i : Nat) :
    readInput (encodeResidues xs) i = (vTapeGet (ModRing.ringModel q hq) xs i).val := by
  unfold readInput
  rw [readWordBE_encodeResidues hw, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (vTapeGet (ModRing.ringModel q hq) xs i).lt hw)

/-- The runtime's own calldata parser recovers the typed vector. -/
theorem calldataInputs_encodeResidues {q : Nat} {hq : 1 < q} (hw : q ≤ 2 ^ 256)
    (xs : List (ModRing q hq)) :
    calldataInputs xs.length (encodeResidues xs) = xs.map ModRing.val := by
  apply List.ext_getElem?
  intro i
  unfold calldataInputs
  rw [List.getElem?_map, List.getElem?_map]
  by_cases hi : i < xs.length
  · have hv : (vTapeGet (ModRing.ringModel q hq) xs i).val = xs[i].val := by
      simp only [vTapeGet, List.getElem?_eq_getElem hi]
    have hr : (List.range xs.length)[i]? = some i := List.getElem?_range hi
    rw [hr, List.getElem?_eq_getElem hi]
    exact congrArg some ((readInput_encodeResidues hw xs i).trans hv)
  · have h1 : (List.range xs.length)[i]? = none :=
      List.getElem?_eq_none (by rw [List.length_range]; omega)
    have h2 : xs[i]? = none := List.getElem?_eq_none (by omega)
    rw [h1, h2] <;> rfl

/-- A typed vector passes the length guard and every range guard. -/
theorem canonical_encodeResidues {q : Nat} {hq : 1 < q} (hw : q ≤ 2 ^ 256)
    (xs : List (ModRing q hq)) :
    canonical xs.length (encodeResidues xs) q = true := by
  unfold canonical
  rw [calldataInputs_encodeResidues hw, encodeResidues_length]
  refine Bool.and_eq_true_iff.mpr ⟨decide_eq_true rfl, List.all_eq_true.mpr ?_⟩
  intro n hn
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp hn
  exact decide_eq_true x.lt

/-- Every program the stack compiler publishes returns, on the canonical
encoding of every residue vector of its arity, the verdict of the residue
ring receiver: RETURN of the word one when every assertion holds, an empty
REVERT when one fails. The modulus is any representable `q > 1`. -/
theorem compileEvmStack_residues {q : Nat} (hq : 1 < q) (prog : List (VOp Nat))
    (inputs : List (ModRing q hq)) (code : List UInt8) (gas : Nat)
    (hc : compileEvmStack inputs.length prog q = some code)
    (hg : 8 * code.length + 40 ≤ gas) :
    runMountedEvm code (encodeResidues inputs) gas =
      some (evalVProgAlg (residueAlg q hq) inputs prog).2 := by
  obtain ⟨_, ha, _, _, _, _, _, _, hHi⟩ := compileEvmStack_checked hc
  have hw : q ≤ 2 ^ 256 := Nat.le_of_lt hHi
  have hd : (encodeResidues inputs).length < evmWordMod := by
    rw [encodeResidues_length]
    exact ha
  rw [compileEvmStack_sound _ _ _ _ _ hc hd hg, accepts, canonical_encodeResidues hw,
    calldataInputs_encodeResidues hw, Bool.true_and, residueAlg_verdict]

/-- The same statement at the reserve computed from the source alone. -/
theorem compileEvmStack_residues_sourceGas {q : Nat} (hq : 1 < q) (prog : List (VOp Nat))
    (inputs : List (ModRing q hq)) (code : List UInt8)
    (hc : compileEvmStack inputs.length prog q = some code) :
    runMountedEvm code (encodeResidues inputs) (stackSourceGas inputs.length prog.length) =
      some (evalVProgAlg (residueAlg q hq) inputs prog).2 := by
  have h := Nat.le_min.mpr ⟨(compileEvmStack_checked hc).2.2.1, compileEvmStack_linear hc⟩
  exact compileEvmStack_residues hq prog inputs code _ hc
    (Nat.add_le_add_right (Nat.mul_le_mul_left 8 h) 40)

/-- One published image at modulus seventeen decides its zero test on every
typed input: the verdict is the ring's own equality with zero. -/
theorem residues_runtime_zero_test :
    ∃ code, compileEvmStack 1 [VOp.loadInput 0, .assertZero 0] 17 = some code ∧
      ∀ x : ModRing 17 (by decide),
        runMountedEvm code (encodeResidues [x]) (stackSourceGas 1 2) =
          some (decide (x = ModRing.zero)) := by
  have hc : compileEvmStack 1 [VOp.loadInput 0, .assertZero 0] 17 =
      some (runtime (body 1 [VOp.loadInput 0, .assertZero 0] 17)) := by decide +kernel
  exact ⟨_, hc, fun x => (compileEvmStack_residues_sourceGas _ _ [x] _ hc).trans rfl⟩

end Aurora.Target.JauneEvm
end
