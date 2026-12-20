module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Target.CancunShell
public import Aurora.Target.CancunMerkleProof
public import Aurora.Target.CancunLimbProof
public import Aurora.Target.CancunMerkleGuard
public import Aurora.Target.EvmStackMemoProof
public import Aurora.Target.EvmStackMountProof

/-! Effects and resource bounds of the generated shell and its consumers.
The scratch used by arithmetic cannot overwrite any resolved input cell. -/

set_option autoImplicit false
public section
namespace Aurora.Target.ChainPackage
open Aurora.Prelude Aurora.Core.Syntax Aurora.Target.Receiver Aurora.Target.JauneEvm
open Aurora.Mounts.JauneEvmMount
open CancunShell

namespace CancunShell

private theorem guard_passed {P : Prop} [Decidable P] {u : Unit}
    (h : (guard P : Option Unit) = some u) : P := by
  unfold guard at h
  split at h
  · assumption
  · contradiction

theorem generate_layout (cpu : Bool) (p : BoundTwoStratumProg Nat) (bin : Image)
    (compiled : generate cpu p = some bin) :
    checkVProgWellScoped p.sources.length p.prog.vops = true ∧
    p.sources.length ≤ 256 ∧ StackSched.address (wireSchedule p).slots ≤ 0x2000 ∧
    bin.code.length ≤ eip170MaxBytes ∧ bin.code.length ≤ bin.fuel ∧
    ∃ prologue, bin.code = (nonpayableGuard ++ prologue) ++
      (wireSchedule p).ops.flatMap StackSched.encode ++ StackMount.suffix ∧
      StackMount.checkLayout bin.code (nonpayableGuard.length + prologue.length) 2
        (wireSchedule p).ops = true := by
  simp only [generate, Option.bind_eq_bind, Option.bind_eq_some_iff] at compiled
  obtain ⟨_,scope,_,size,⟨s,inputs,bytes⟩,_,_,_,_,limit,_,fits,_,checked,eq⟩ := compiled
  have scope := guard_passed scope
  have sz := guard_passed size
  have limit := guard_passed limit
  have fits := guard_passed fits
  have checked := guard_passed checked
  rw [checkEip170ByteLength, decide_eq_true_eq] at fits
  cases eq
  refine ⟨?_,?_,?_,?_,Nat.le_add_right _ _,?_⟩
  · exact scope
  · exact sz
  · exact limit
  · exact fits
  · simp only [wireSchedule, List.append_assoc, List.length_append] at checked ⊢
    exact ⟨_,rfl,checked⟩


/-- The portal's old-leaf transcript can be taken directly from the packed
packet. With a nonzero tag the frame has nine words, including five data
words. The exact digest limb is placed on the EVM operand stack. -/
theorem squeeze_packet (w : CancunWorld) (pc gas i : Nat) (h : Hash256)
    (tail : List UInt8) (packet : w.calldata.drop (32*i) = packHash h ++ tail)
    (hidx : i < 8) (prog : ∃ rest, w.code.drop pc = squeezeLeaf i ++ rest)
    (depth : w.stack.length ≤ 16) (budget : 500 ≤ gas) :
    ∃ m rem, runCancunFuel (squeezeSteps i) ⟨w,gas,pc⟩ =
      .next ⟨{w with
        stack := BitVec.ofNat 256 (onChainSponge (digestLanes h ++ [0x4155524f5241]) 0).toNat :: w.stack
        mem := m}, rem,pc + (squeezeLeaf i).length⟩ ∧ gas - 500 ≤ rem := by
  have exec := run_squeezeLeaf w pc gas i hidx prog depth budget
  rw [cdValue_packHash _ _ _ _ packet, squeezeValue_pack] at exec
  exact exec

theorem load_packet_limb (w : CancunWorld) (pc gas i : Nat) (h : Hash256) (j : Fin 4)
    (tail : List UInt8) (packet : w.calldata.drop (32*i) = packHash h ++ tail)
    (hidx : i < 8) (prog : ∃ rest, w.code.drop pc = limb i j ++ rest)
    (depth : w.stack.length ≤ 16) (budget : 500 ≤ gas) :
    ∃ rem, runCancunFuel (limbSteps i j) ⟨w,gas,pc⟩ =
      .next ⟨{w with stack := BitVec.ofNat 256 (laneAt h j).toNat :: w.stack},
        rem,pc + (limb i j).length⟩ ∧ gas - 500 ≤ rem := by
  have exec := run_limb w pc gas i j hidx prog depth budget
  rw [cdValue_packHash _ _ _ _ packet, limbValue_pack] at exec
  exact exec

/-- Each four-word slice in the submitted public/proof packet is loaded as
the exact packed digest at its byte offset, including a non-word boundary. -/
theorem packet_digest (pub proof words : List UInt64) (i : Nat) (h : Hash256)
    (opening : (pub ++ proof).drop i = digestLanes h ++ words) :
    readWordBE (fun j => (encodeBoundCancun pub proof).getD j 0) (8*(2+i)) = packWord h := by
  have drop : ∀ (xs : List UInt64) (n : Nat),
      (xs.flatMap chainWordLE).drop (8*n) = (xs.drop n).flatMap chainWordLE := by
    intro xs n
    induction n generalizing xs with
    | zero => simp
    | succ n ih =>
      cases xs with
      | nil => simp
      | cons x xs =>
        have len : (chainWordLE x).length = 8 := by simp [chainWordLE]
        rw [List.flatMap_cons, Nat.mul_succ, Nat.add_comm, ← List.drop_drop,
          show (chainWordLE x ++ xs.flatMap chainWordLE).drop 8 = xs.flatMap chainWordLE by
            rw [← len, List.drop_left], ih, List.drop_succ_cons]
  apply rawValue_word _ (words.flatMap chainWordLE)
  rw [encodeBoundCancun, drop, Nat.add_comm 2, List.drop_succ_cons, List.drop_succ_cons, opening,
    wordToBytes_packWord, packHash_eq, List.flatMap_append]
  simp only [digestLanes, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]

/-- The operand emitted for an authenticated public input must have a
unique public binding checked by a boundary already in this shell. -/
theorem calldata_origin (s : Layout) (bs : List BoundaryBinding) (i : Nat) (op : Code)
    (h : source s bs (.authenticatedCalldata i) = some op) :
    i < s.absorbed ∧ op = cLoad (s.opening+i) ∧
    ∃ b, bs.filter (fun x => x.inputIdx == i) = [b] ∧ b.kind = .authenticatedInput ∧
      b.secrecy = .pub ∧ b.digest ∈ s.authenticated := by
  rw [source] at h
  split at h
  · rename_i b hb
    split at h
    · rename_i g
      simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem, decide_eq_true_eq] at g
      exact ⟨g.2, (Option.some.inj h).symm, b, hb, g.1.1.1, g.1.1.2, g.1.2⟩
    · contradiction
  · contradiction

/-- DynShell absorbs a tag before squeezing and appends every digest lane
before constructing the next challenge. -/
theorem dynamic_transcript (n : Nat) (s : Layout) (tag : UInt64) :
    let after := lowerDynamic n s (.squeezeChallenge256 tag)
    after.code = s.code ++ dynamicSqueeze (s.transcript ++ [packedLiteral tag]) s.squeezes ++
      writeAt (challengePos s.squeezes) ∧
    after.transcript = s.transcript ++ [packedLiteral tag] ++
      (List.range 4).map (fun j => readAt (challengePos s.squeezes + 8*j)) ∧
    after.squeezes = s.squeezes + 1 := ⟨rfl,rfl,rfl⟩

/-- The leaf reference becomes usable only with an emitted root guard, and
the cumulative flag tracks that guard even if no source consumes the leaf. -/
theorem static_opening (s : Layout) (w : CancunWorld) (pc gas : Nat)
    (cpu ext : Bool) (base : Nat) (leaf root : Hash256) (path : List MerkleStep256)
    (tail : Code) (ok : Bool) (xs : List EvmWord)
    (packet : w.calldata.drop (32*s.opening) =
      openingBytes (.verifyMerkle256 leaf root path) ++ tail)
    (idx : s.opening + path.length < 2^251)
    (code : ∃ suffix, w.code.drop pc = merkleGuard s.opening root path ++ suffix)
    (stk : w.stack = boolToWord ok :: xs) (depth : xs.length ≤ 15)
    (budget : 15 + 500 * path.length ≤ gas) :
    ∃ next m rem, lower cpu ext base s (.verifyMerkle256 leaf root path) = some next ∧
      next.leaves = s.leaves ++ [s.opening] ∧
      next.code = s.code ++ merkleGuard s.opening root path ∧
      runCancunFuel (merkleSteps path + 3) ⟨w,gas,pc⟩ = .next
        ⟨{w with stack := boolToWord (ok && verifyMerklePath256 defaultCompress256 leaf root path) :: xs, mem := m}, rem, pc + (merkleGuard s.opening root path).length⟩ ∧
      gas - (15 + 500 * path.length) ≤ rem := by
  obtain ⟨m,rem,run,cost⟩ := run_merkleGuard w pc gas _ path path leaf root tail ok xs
    rfl packet idx code stk depth budget
  exact ⟨_,m,rem,rfl,rfl,rfl,run,cost⟩


/-- A transfer of value is rejected before the shell reads a single word.
The rollback proof is independent of the program, calldata and storage. -/
theorem shell_nonpayable (cpu : Bool) (p : BoundTwoStratumProg Nat) (bin : Image)
    (compiled : generate cpu p = some bin) (w : CancunWorld) (gas : Nat)
    (hc : w.code = bin.code) (hs : w.stack = []) (hv : w.callvalue ≠ 0) (hg : 22 ≤ gas) :
    runCancunFuel bin.fuel ⟨w,gas,0⟩ =
      .halted ⟨{w.rollback with stack := [], returnData := []},gas-22,7⟩ 1 := by
  obtain ⟨_,_,_,_,len,pre,hp,_⟩ := generate_layout cpu p bin compiled
  apply halted_extend (StackMount.mounted_nonpayable_rejects w gas ?_ hs hv hg)
  · rw [hc]; exact len
  · rw [hc,hp,List.append_assoc,List.append_assoc]
    exact ⟨_,rfl⟩

/-- The residual checking code reads the resolved memory cells and returns
the source algebraic verdict exactly. If a shell guard failed, all cells
can be arbitrary and the bytecode still reaches an explicit REVERT. -/
theorem shell_handoff (cpu : Bool) (p : BoundTwoStratumProg Nat) (bin : Image)
    (compiled : generate cpu p = some bin) :
    let ops := (wireSchedule p).ops
    ∃ pre, bin.code = (nonpayableGuard ++ pre) ++
        ops.flatMap StackSched.encode ++ StackMount.suffix ∧
      ∀ (w : CancunWorld) (ok : Bool) (values : List Nat) (gas fuel : Nat),
        w.code = bin.code → values.length = p.sources.length →
        (∃ k, w.mem.activeSize = 32*k) →
        0x2000 + 32*values.length ≤ w.mem.activeSize →
        (∀ i, i < values.length → ok = true →
          (readWordBE w.mem.bytes (sourcePos i)).toNat = p251TapeGet values i) →
        StackMount.bodyGas ops + calcMemoryGasCost (max 32 w.mem.activeSize) + 32 ≤ gas →
        ops.length + 11 ≤ fuel →
        mountedVerdict w.code (runCancunFuel fuel
          ⟨{w with stack := [boolToWord ok, BitVec.ofNat 256 JauneEvm.p251]},
            gas,nonpayableGuard.length + pre.length⟩) =
          some (ok && (evalVProgModP251 values p.prog.vops).2) := by
  intro ops
  obtain ⟨_,n,limit,_,_,pre,code,hd⟩ := generate_layout cpu p bin compiled
  refine ⟨pre,code,?_⟩
  intro w ok values gas fuel hw len align fit cells hg hf
  have hsize : 0x2000 + 32 * values.length < evmWordMod := by unfold evmWordMod; omega
  unfold wireSchedule at limit
  rw [← len] at limit
  obtain ⟨m,run,ms,_⟩ := StackSched.memoryInputs_sound values p.prog.vops w.calldata ok w.mem
    limit align fit hsize cells
  rw [len] at run
  rw [← hw] at hd
  exact StackMount.replay_exit w ops _ _ _ _ _ gas fuel (by rw [ms]; exact hg) hf hd run

/-- A caller cannot change how many bytes the compiler expects by varying
leaf data or sibling values. -/
theorem openingBytes_length (op : ShellOp) : (openingBytes op).length = 32 * openingWords op := by
  have size (h : Hash256) : (packHash h).length = 32 := by
    rw [← wordToBytes_packWord, wordToBytes32BE_length]
  cases op <;> simp only [openingBytes, openingWords, List.length_append, size, List.length_nil,
    Nat.mul_zero, Nat.mul_one]
  rename_i leaf root path
  induction path with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons, Function.comp_apply, List.length_append, size, List.length_cons]
    omega

theorem dynamic_packet_size (pub proof : List UInt64) :
    (encodeBoundCancun pub proof).length = 8 * (2 + pub.length + proof.length) := by
  have h : ∀ words : List UInt64, (words.flatMap chainWordLE).length = 8 * words.length := by
    intro words
    induction words with
    | nil => rfl
    | cons x xs ih =>
      rw [List.flatMap_cons, List.length_append, List.length_cons, ih, chainWordLE,
        List.length_map, List.length_range]
      omega
  rw [encodeBoundCancun, h, List.length_cons, List.length_cons, List.length_append]
  omega

end CancunShell
end Aurora.Target.ChainPackage
end
