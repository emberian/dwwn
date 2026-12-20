module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Target.CancunPackedPath

/-! The equality and AND emitted immediately after a Merkle calculation check
the pinned root in the VM and cannot set a failed guard back to true. -/

set_option autoImplicit false
set_option maxRecDepth 4096
public section
namespace Aurora.Target.ChainPackage.CancunShell
open Aurora.Prelude Aurora.Mounts.JauneEvmMount

private theorem eq_and (w : CancunWorld) (pc gas : Nat) (x y : EvmWord)
    (ok : Bool) (xs : List EvmWord)
    (prog : ∃ suffix, w.code.drop pc = [0x14,0x16] ++ suffix)
    (stk : w.stack = y :: x :: boolToWord ok :: xs)
    (budget : 6 ≤ gas) :
    runCancunFuel 2 ⟨w,gas,pc⟩ =
      .next ⟨{w with stack := boolToWord (ok && x == y) :: xs},gas-6,pc+2⟩ := by
  obtain ⟨tail, h⟩ := prog
  have hpc : pc ≤ w.code.length := by
    apply Nat.le_of_not_gt
    intro gt
    rw [List.drop_eq_nil_of_le (by omega)] at h
    contradiction
  have eq : decodeCancunAt w.code pc = .eq := (decode_here _ _ 0 _ h hpc).trans rfl
  have and : decodeCancunAt w.code (pc+1) = .andOp := (decode_here _ _ 1 _ h hpc).trans rfl
  have step : evmEq y x &&& boolToWord ok = boolToWord (ok && x == y) := by
    rw [evmEq, BEq.comm]
    cases ok <;> cases x == y <;> rfl
  simp only [runCancunFuel, jauneCancunStep, eq, and, cancunApplyOp, stk, step, gasVeryLow,
    decide_eq_true (show 3 ≤ gas by omega), decide_eq_true (show 3 ≤ gas-3 by omega),
    ↓reduceIte, Nat.sub_sub]

private theorem check_root (w : CancunWorld) (pc gas : Nat) (x y : EvmWord)
    (ok : Bool) (xs : List EvmWord)
    (prog : ∃ suffix, w.code.drop pc = (emitPush32 y ++ [0x14,0x16]) ++ suffix)
    (stk : w.stack = x :: boolToWord ok :: xs)
    (depth : xs.length ≤ 15)
    (budget : 9 ≤ gas) :
    runCancunFuel 3 ⟨w,gas,pc⟩ =
      .next ⟨{w with stack := boolToWord (ok && x == y) :: xs},gas-9,pc+35⟩ := by
  obtain ⟨tail,h⟩ := prog
  rw [List.append_assoc] at h
  have pcok : pc ≤ w.code.length := by
    apply Nat.le_of_not_gt
    intro gt
    rw [List.drop_eq_nil_of_le (by omega), emitPush32] at h
    contradiction
  have hd := decodeCancunAt_push32 (w.code.take pc) ([0x14,0x16] ++ tail) y
  rw [List.append_assoc, ← h, List.take_append_drop, List.length_take_of_le pcok] at hd
  have ht := congrArg (List.drop (emitPush32 y).length) h
  rw [List.drop_drop, List.drop_left, emitPush32_length] at ht
  rw [after_push 2 w pc gas _ _ hd (by decide)
    (by rw [stk, List.length_cons, List.length_cons]; unfold maxStackDepth; omega) (by omega)]
  have hc := eq_and {w with stack := y :: w.stack} (pc+33) (gas-3) x y ok xs
    ⟨tail, ht⟩ (by simp only [stk]) (by omega)
  rw [Nat.sub_sub] at hc
  exact hc

private theorem eq_root (x y : Hash256) :
    (packWord x == packWord y) = (x == y) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, packWord_inj]

/-- An opening supplied in raw calldata is checked against the expected root
embedded in the code. The resulting flag is true precisely when all preceding
guards passed and the shared verifier accepts this opening. -/
theorem run_merkleGuard (w : CancunWorld) (pc gas i : Nat)
    (template path : List MerkleStep256) (leaf root : Hash256) (tail : List UInt8)
    (ok : Bool) (xs : List EvmWord)
    (sides : template.map MerkleStep256.isRight = path.map MerkleStep256.isRight)
    (packet : w.calldata.drop (32*i) =
      packHash leaf ++ path.flatMap (packHash ∘ MerkleStep256.sibling) ++ tail)
    (hidx : i + path.length < 2^251)
    (prog : ∃ suffix, w.code.drop pc = merkleGuard i root template ++ suffix)
    (stk : w.stack = boolToWord ok :: xs) (depth : xs.length ≤ 15)
    (budget : 15 + 500 * path.length ≤ gas) :
    ∃ m rem, runCancunFuel (merkleSteps path + 3) ⟨w,gas,pc⟩ = .next
      ⟨{w with stack := boolToWord (ok && verifyMerklePath256 defaultCompress256 leaf root path) :: xs, mem := m}, rem, pc + (merkleGuard i root template).length⟩ ∧
        gas - (15 + 500 * path.length) ≤ rem := by
  obtain ⟨suffix, code⟩ := prog
  simp only [merkleGuard, List.append_assoc] at code
  obtain ⟨m, r, run, paid⟩ := run_merkle_packed w pc gas i template path leaf tail sides packet hidx
    ⟨_,code⟩ (by rw [stk, List.length_cons]; omega) (by omega)
  let x := packWord (computeMerkleRoot256 defaultCompress256 leaf path)
  let u := {w with stack := x :: w.stack, mem := m}
  have cmp : u.code.drop (pc + (merkle i template).length) =
      (emitPush32 (packWord root) ++ [0x14,0x16]) ++ suffix := by
    change w.code.drop _ = _
    rw [← List.drop_drop, code, List.drop_left, List.append_assoc]
  have final := check_root u _ r x (packWord root) ok xs ⟨_,cmp⟩
    (by change x :: w.stack = _; rw [stk]) depth (by omega)
  refine ⟨m, r-9, ?_, by omega⟩
  rw [runCancunFuel_add _ _ _ _ run, merkleGuard, List.length_append, List.length_append,
    emitPush32_length, ← Nat.add_assoc, ← Nat.add_assoc]
  rw [show (x == packWord root) = verifyMerklePath256 defaultCompress256 leaf root path from
    eq_root _ _] at final
  exact final

private theorem unaligned_decode (code : List UInt8) (pc off : Nat) (tail : List UInt8)
    (misaligned : off%32 ≠ 0) (ht : code.drop pc = loadBytes off ++ tail) :
    ∃ width, width ≠ 0 ∧ pc + (loadBytes off).length = pc + 1 + width + 1 ∧
      decodeCancunAt code pc = .push width (BitVec.ofNat 256 off) ∧
      decodeCancunAt code (pc+1+width) = .calldataload := by
  have hle : pc ≤ code.length := by
    apply Nat.le_of_not_gt
    intro h
    rw [List.drop_eq_nil_of_le (by omega), loadBytes, ite_eq_right misaligned] at ht
    split at ht <;> contradiction
  have dec (j : Nat) := decode_here code pc j _ ht hle
  simp only [loadBytes, misaligned, ↓reduceIte] at dec ⊢
  by_cases h : off < 65536
  · simp only [h, ↓reduceIte] at dec ⊢
    refine ⟨2, by decide, rfl, (dec 0).trans ?_, (dec 3).trans rfl⟩
    change CancunOp.push 2 (BitVec.ofNat 256 ((UInt8.ofNat (off/256)).toNat * 256 +
      ((UInt8.ofNat off).toNat * 1 + 0))) = _
    rw [UInt8.toNat_ofNat', UInt8.toNat_ofNat', show off/256%2^8*256 + (off%2^8*1+0) = off by omega]
  simp only [h, ↓reduceIte, List.append_assoc, List.length_append, emitPush32_length] at dec ⊢
  refine ⟨32, by decide, rfl, (dec 0).trans ?_, (dec 33).trans ?_⟩
  · exact decodeCancunAt_push32 [] _ _
  · exact decodeCancunAt_append (emitPush32 _) (0x35 :: tail) 0

/-- Unaligned reads, including words which straddle an EVM word boundary. -/
theorem run_loadBytes (w : CancunWorld) (pc gas off : Nat) (hidx : off < 2^256)
    (prog : ∃ suffix, w.code.drop pc = loadBytes off ++ suffix)
    (depth : w.stack.length ≤ 24) (budget : 6 ≤ gas) :
    runCancunFuel 2 ⟨w,gas,pc⟩ = .next
      ⟨{w with stack := readWordBE (fun j => w.calldata.getD j 0) off :: w.stack},
        gas-6,pc + (loadBytes off).length⟩ := by
  by_cases h : off % 32 = 0
  · rw [loadBytes, ite_eq_left h] at prog ⊢
    have a := run_cLoad_at w pc gas (off/32) (by omega) prog depth budget
    rw [cdValue, show 32*(off/32) = off by omega] at a
    exact a
  obtain ⟨tail, ht⟩ := prog
  obtain ⟨width,pos,len,d0,d1⟩ := unaligned_decode _ _ _ _ h ht
  have hv : (BitVec.ofNat 256 off).toNat = off := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hidx]
  rw [after_push 1 w pc gas _ _ d0 pos (by unfold maxStackDepth; omega) (by omega), len]
  simp only [runCancunFuel, jauneCancunStep, d1, cancunApplyOp, gasVeryLow,
    ↓reduceIte, decide_eq_true (show 3 ≤ gas-3 by omega), Nat.sub_sub, hv]

private theorem run_loadPacked (w : CancunWorld) (pc gas off : Nat)
    (x : Hash256) (tail : List UInt8) (hidx : off < 2^256)
    (packet : w.calldata.drop off = packHash x ++ tail)
    (prog : ∃ suffix, w.code.drop pc = loadBytes off ++ suffix)
    (depth : w.stack.length ≤ 24) (budget : 6 ≤ gas) :
    runCancunFuel 2 ⟨w,gas,pc⟩ = .next
      ⟨{w with stack := packWord x :: w.stack}, gas-6,pc + (loadBytes off).length⟩ := by
  rw [run_loadBytes w pc gas off hidx prog depth budget,
    rawValue_word _ tail _ (packWord x) (by rw [wordToBytes_packWord, packet])]

private abbrev auxCode (path : List MerkleStep256) (base i : Nat) :=
  ((path.map MerkleStep256.isRight).zipIdx i).flatMap fun (right,j) =>
    hashPairBytes right (8*(base+4*j))

private theorem run_aux (path : List MerkleStep256) (w : CancunWorld) (pc gas base i : Nat)
    (leaf : Hash256) (tail : List UInt8) (xs : List EvmWord)
    (packet : w.calldata.drop (8*(base+4*i)) =
      path.flatMap (packHash ∘ MerkleStep256.sibling) ++ tail)
    (hidx : base + 4*(i + path.length) ≤ 2^253)
    (prog : ∃ suffix, w.code.drop pc = auxCode path base i ++ suffix)
    (stk : w.stack = packWord leaf :: xs) (depth : xs.length ≤ 16)
    (budget : 500 * path.length ≤ gas) :
    ∃ m rem, runCancunFuel (pathSteps path) ⟨w,gas,pc⟩ =
      .next ⟨{w with stack := packWord (computeMerkleRoot256 defaultCompress256 leaf path) :: xs, mem := m},
        rem,pc + (auxCode path base i).length⟩ ∧ gas - 500 * path.length ≤ rem := by
  induction path generalizing w pc gas i leaf with
  | nil =>
    refine ⟨w.mem,gas,?_,Nat.sub_le ..⟩
    change Aurora.Lift.IsaStepOutcome.next (CancunState.mk w gas pc) =
      .next ⟨{w with stack := packWord leaf :: xs},gas,pc⟩
    rw [← stk]
  | cons t path ih =>
    obtain ⟨suffix,ht⟩ := prog
    let off := 8*(base+4*i)
    have cat : auxCode (t::path) base i = hashPairBytes t.isRight off ++ auxCode path base (i+1) := rfl
    rw [cat, List.append_assoc] at ht
    simp only [hashPairBytes, List.append_assoc] at ht
    rw [List.flatMap_cons, Function.comp_apply, List.append_assoc] at packet
    rw [List.length_cons] at budget hidx
    have load := run_loadPacked w pc gas off t.sibling _ (by unfold off; omega) packet
      ⟨_,ht⟩ (by rw [stk, List.length_cons]; omega) (by omega)
    rw [stk] at load
    obtain ⟨m, r, run, hr⟩ := run_hashPair_loaded w pc gas t.isRight (packWord leaf)
      (packWord t.sibling) xs (loadBytes off) _ ht load depth (by omega)
    let next := if t.isRight then defaultCompress256 leaf t.sibling else defaultCompress256 t.sibling leaf
    let u := {w with stack := packWord next :: xs, mem := m}
    rw [pairValue_pack] at run
    have pkt := congrArg (List.drop (packHash t.sibling).length) packet
    rw [List.drop_drop, List.drop_left, ← wordToBytes_packWord, wordToBytes32BE_length,
      show 8*(base+4*i)+32 = 8*(base+4*(i+1)) by omega] at pkt
    have post : u.code.drop (pc + (hashPairBytes t.isRight off).length) =
        auxCode path base (i+1) ++ suffix := by
      change w.code.drop _ = _
      rw [← List.drop_drop]
      have code : w.code.drop pc = hashPairBytes t.isRight off ++ (auxCode path base (i+1) ++ suffix) := by
        simpa only [hashPairBytes, List.append_assoc] using ht
      rw [code, List.drop_left]
    obtain ⟨m',rem,run',paid⟩ := ih u _ r (i+1) next pkt (by omega) ⟨_,post⟩ rfl (by omega)
    refine ⟨m',rem,?_,by rw [List.length_cons]; omega⟩
    rw [pathSteps, List.map_cons, List.sum_cons, runCancunFuel_add _ _ _ _ run,
      cat, List.length_append (as := hashPairBytes t.isRight off), ← Nat.add_assoc]
    exact run'

/-- The public root is loaded independently from the packet. Neither the leaf,
the root nor any sibling is embedded in the dynamic verifier. Even on failure
the VM reaches the next check with an exact zero flag and no storage change. -/
theorem run_dynMerkleGuard (w : CancunWorld) (pc gas l r s : Nat)
    (leaf root : Hash256) (path : List MerkleStep256)
    (ok : Bool) (xs : List EvmWord)
    (leafBytes : ∃ tail, w.calldata.drop (8*l) = packHash leaf ++ tail)
    (rootBytes : ∃ tail, w.calldata.drop (8*r) = packHash root ++ tail)
    (siblings : ∃ tail, w.calldata.drop (8*s) =
      path.flatMap (packHash ∘ MerkleStep256.sibling) ++ tail)
    (bounds : l < 2^253 ∧ r < 2^253 ∧ s + 4*path.length ≤ 2^253)
    (prog : ∃ suffix, w.code.drop pc = dynMerkleGuard l r s (path.map MerkleStep256.isRight) ++ suffix)
    (stk : w.stack = boolToWord ok :: xs) (depth : xs.length ≤ 15)
    (budget : 18 + 500 * path.length ≤ gas) :
    ∃ m rem, runCancunFuel (2 + (pathSteps path + 4)) ⟨w,gas,pc⟩ = .next
      ⟨{w with stack := boolToWord (ok && verifyMerklePath256 defaultCompress256 leaf root path) :: xs, mem := m},
        rem, pc + (dynMerkleGuard l r s (path.map MerkleStep256.isRight)).length⟩ ∧
      gas - (18 + 500 * path.length) ≤ rem := by
  obtain ⟨suffix,code⟩ := prog
  obtain ⟨_,hl⟩ := leafBytes
  obtain ⟨_,hr⟩ := rootBytes
  obtain ⟨tail,hs⟩ := siblings
  let rest := loadBytes (8*r) ++ ([0x14,0x16] ++ suffix)
  have cat : dynMerkleGuard l r s (path.map MerkleStep256.isRight) =
      loadBytes (8*l) ++ auxCode path s 0 ++ loadBytes (8*r) ++ [0x14,0x16] := rfl
  rw [cat] at code
  simp only [List.append_assoc] at code
  have load := run_loadPacked w pc gas (8*l) leaf _ (by omega) hl ⟨_,code⟩
    (by rw [stk, List.length_cons]; omega) (by omega)
  let w₁ := {w with stack := packWord leaf :: w.stack}
  let p := pc + (loadBytes (8*l)).length
  have post : w₁.code.drop p = auxCode path s 0 ++ rest := by
    change w.code.drop (pc + _) = _
    rw [← List.drop_drop, code, List.drop_left]
  obtain ⟨m, g, hashes, left⟩ := run_aux path w₁ p (gas-6) s 0 leaf tail w.stack hs
    (by omega) ⟨_,post⟩ rfl (by rw [stk, List.length_cons]; omega) (by omega)
  let x := packWord (computeMerkleRoot256 defaultCompress256 leaf path)
  let w₂ := {w with stack := x :: w.stack, mem := m}
  let q := p + (auxCode path s 0).length
  have next : w₂.code.drop q = rest := by
    change w₁.code.drop (p + _) = _
    rw [← List.drop_drop, post, List.drop_left]
  have read := run_loadPacked w₂ q g (8*r) root _ (by omega) hr ⟨_,next⟩
    (by change (x::w.stack).length ≤ 24; rw [stk,List.length_cons,List.length_cons]; omega) (by omega)
  let w₃ := {w₂ with stack := packWord root :: w₂.stack}
  have last : w₃.code.drop (q+(loadBytes (8*r)).length) = [0x14,0x16] ++ suffix := by
    change w₂.code.drop _ = _
    rw [← List.drop_drop, next]
    unfold rest
    rw [List.drop_left]
  have cmp := eq_and w₃ _ (g-6) x (packWord root) ok xs ⟨_,last⟩
    (by change packWord root :: x :: w.stack = _; rw [stk]) (by omega)
  rw [show (x == packWord root) = verifyMerklePath256 defaultCompress256 leaf root path from
    eq_root _ _] at cmp
  refine ⟨m,g-6-6,?_,by omega⟩
  rw [runCancunFuel_add _ _ _ _ load, runCancunFuel_add _ _ _ _ hashes,
    runCancunFuel_add 2 2 _ _ read, cat]
  simp only [List.length_append, ← Nat.add_assoc]
  exact cmp

end Aurora.Target.ChainPackage.CancunShell
end
