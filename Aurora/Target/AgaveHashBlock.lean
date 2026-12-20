module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Target.AgaveDigestCopy
public import Aurora.Target.AgaveHashCall
public import Aurora.Target.AgaveBonsai
public import Aurora.Target.ChainCompress

/-! Compose the load/store, hash and return-status instructions into a
single, metered compression on the real sBPF instruction stream. -/

set_option autoImplicit false
public section
namespace Aurora.Target.ChainPackage.Bonsai

open Aurora.Target.SbpfV3 Aurora.Prelude Aurora.Mounts.SvmMount SbpfHash

variable {b s t : ByteArray} {r u : Regs}

private theorem stack_ptr (b s : ByteArray) (r : Regs) (reg : SbpfReg)
    (d : Nat) (lo : 1 ≤ d) (hi : d ≤ 4096) (hreg : reg.mounted.val < 6)
    (h10 : r 10 = stackRegionStart + 4096) :
    ∃ u, Executes (stackPtr reg d) 2 2 b r s u s ∧ Preserves r u ∧
      u reg.mounted = stackRegionStart + UInt64.ofNat (4096-d) := by
  have a := Executes.mov b s r reg .r10
  have c := a.append (Executes.addImm _ _ _ reg (0 - UInt32.ofNat d))
  refine ⟨_, c, (Preserves.set _ _ _ hreg).trans (Preserves.set _ _ _ hreg), ?_⟩
  simp only [setRegFn, decide_true, ↓reduceIte, show SbpfReg.r10.mounted = 10 from rfl, h10]
  exact signed_stack d lo hi

private theorem descriptor (r : Regs) (b s : ByteArray) (hs : s.size = 4096)
    (h10 : r 10 = stackRegionStart + 4096) :
    ∃ u, Executes (stackPtr .r4 512 ++ [.mov32Imm .r5 65, .stxdw .r10 .r4 (frame 440),
          .stxdw .r10 .r5 (frame 432)]) 5 5 b r s u (staged s) ∧ Preserves r u := by
  obtain ⟨v, av, ev, hp⟩ := stack_ptr b s r .r4 512 (by decide) (by decide) (by decide) h10
  have et : v 10 = stackRegionStart + 4096 := (ev 10 (by decide)).trans h10
  have a := av.append (Executes.mov32 _ _ _ .r5 65)
  have a := a.append (Executes.stackStore _ _ _ .r4 440 hs (by exact et) (by decide) (by decide))
  have a := a.append (Executes.stackStore _ _ _ .r5 432
    (by rw [size_storeLE64]; exact hs) (by exact et) (by decide) (by decide))
  have ptr : setRegFn v SbpfReg.r5.mounted (65 : UInt32).toUInt64 SbpfReg.r4.mounted =
      stackRegionStart+3584 := hp
  rw [ptr] at a
  exact ⟨_,a,ev.trans (Preserves.set _ _ _ (by decide))⟩

private theorem arguments (b s : ByteArray) (r : Regs) (d : Nat)
    (h10 : r 10 = stackRegionStart + 4096) (lo : 128 ≤ d) (hi : d ≤ 320) :
    ∃ u, Executes (stackPtr .r1 440 ++ [.mov32Imm .r2 1] ++ stackPtr .r3 d) 5 5 b r s u s ∧
      Preserves r u ∧ u 1 = stackRegionStart+3656 ∧ u 2 = 1 ∧
      u 3 = stackRegionStart + UInt64.ofNat (4096-d) := by
  obtain ⟨v,av,ev,h1⟩ := stack_ptr b s r .r1 440 (by decide) (by decide) (by decide) h10
  have a := av.append (Executes.mov32 _ _ _ .r2 1)
  let q := setRegFn v 2 1
  have e : Preserves r q := ev.trans (Preserves.set v 2 1 (by decide))
  have c := (Executes.mov b s q .r3 .r10).append (Executes.addImm _ _ _ .r3 (0-UInt32.ofNat d))
  refine ⟨_, a.append c, e.trans ((Preserves.set _ _ _ (by decide)).trans
    (Preserves.set _ _ _ (by decide))), h1, rfl, ?_⟩
  change q 10 + sx32 (0-UInt32.ofNat d) = _
  rw [e 10 (by decide), h10, signed_stack d (by omega) (by omega)]

private theorem checked_hash (r : Regs) (b s : ByteArray) (d : Nat)
    (hs : s.size = 4096) (h10 : r 10 = stackRegionStart + 4096)
    (lo : 128 ≤ d) (hi : d ≤ 320) :
    ∃ u, Executes (hashStack .keccak256 512 65 440 d ++ [.jeqImm .r0 0 1, .exit])
      12 129 b r s u (digestStack (staged s) d) ∧ Preserves r u ∧ u 0 = 0 := by
  obtain ⟨v,av,ev⟩ := descriptor r b s hs h10
  obtain ⟨w,aw,ew,h1,h2,h3⟩ := arguments b (staged s) v d ((ev _ (by decide)).trans h10) lo hi
  obtain ⟨size,ptr,len⟩ := staged_descriptor s hs
  have call : Executes [.callSyscall syscallKeccak256] 1 118 b w (staged s)
      (setRegFn w 0 0) (digestStack (staged s) d) :=
    Executes.single (call_keccak w b (staged s) d size lo hi h1 h2 h3 ptr len)
  have a := ((av.append aw).append call).append (Executes.jeq _ _ _ .r0 0 .exit rfl)
  exact ⟨_,a,(ev.trans ew).trans (Preserves.set _ 0 0 (by decide)),rfl⟩

/-- The output is exact. All saved pointers and all disjoint 32-byte tree
locations survive. This assertion is valid even when a node overwrites a
previously consumed source. -/
structure NodeResult (s : ByteArray) (r : Regs) (d : Nat) (value : Hash256)
    (t : ByteArray) (u : Regs) : Prop where
  size : t.size = 4096
  same : Preserves r u
  status : u 0 = 0
  digest : read32 t (4096-d) = value
  keep : ∀ j, 32 ≤ j → j ≤ 352 → (d+32 ≤ j ∨ j+32 ≤ d) →
      read32 t (4096-j) = read32 s (4096-j)
  table : ∀ i, 4000 ≤ i → i < 4096 → t.get! i = s.get! i

/-- Executing the shared compression routine consumes 34 instructions and
151 CU. Contents, descriptor and domain are fetched from the emitted code. -/
theorem node_block (d : Nat) (lo : 128 ≤ d) (hi : d ≤ 320) {p q : SbpfReg × Nat}
    {x y : Hash256} (hp : Reads p x b r s) (hq : Reads q y b r s)
    (h10 : r 10 = stackRegionStart + 4096) (hs : s.size = 4096) :
    ∃ u t, Executes (node (d,p,q)) 34 151 b r s u t ∧
      NodeResult s r d (defaultCompress256 x y) t u := by
  obtain ⟨v,copy,save⟩ := prep_block hp hq h10 hs
  obtain ⟨w,run,keep,h0⟩ := checked_hash v b (prep s x y) d ((size_prep s x y).trans hs)
    ((save _ (by decide)).trans h10) lo hi
  obtain ⟨size,value,other⟩ := digestStack_staged s x y d hs lo hi
  rw [keccak_merkle_payload] at value
  refine ⟨w,_,?_,size,save.trans keep,h0,value,other,digestStack_staged_byte s x y d hs lo hi⟩
  rw [node, compress256, List.append_assoc]
  exact copy.append run

/-- A high-limb state value, a second input over 80 KiB into the packet,
and the output at depth 128. Neighboring digest and cursor slot survive. -/
theorem far_pair :
    let b := storeLE64 (zeroBytes 83040) 168 0x8000000000000000 8
    let stack := zeroBytes 4096
    let r : Regs := fun i => if i = 10 then stackRegionStart + 4096
      else if i = 7 then inputRegionStart + 82944 else inputRegionStart + 96
    Reads (.r8,48) (read32 b 144) b r stack ∧ Reads (.r7,64) (read32 b 83008) b r stack ∧
    ∃ u t, Executes (node (128,(.r8,48),(.r7,64))) 34 151 b r stack u t ∧
      Preserves r u ∧ t.size = 4096 ∧ u 0 = 0 ∧
      read32 t 3968 = defaultCompress256 (read32 b 144) (read32 b 83008) ∧
      read32 t 3936 = read32 stack 3936 ∧ t.get! 4088 = stack.get! 4088 := by
  intro b stack r
  have z : (zeroBytes 83040).size = 83040 := Array.size_replicate
  have size : b.size = 83040 := by unfold b; rw [size_storeLE64,z]
  have left := Reads.input r b stack .r8 96 48 (by decide) rfl (by decide)
    (by rw [size]; decide) (by rw [size]; decide)
  have right := Reads.input r b stack .r7 82944 64 (by decide) rfl (by decide)
    (by rw [size]; decide) (by rw [size]; decide)
  obtain ⟨u,t,exec,n⟩ := node_block 128 (by decide) (by decide) left right rfl Array.size_replicate
  exact ⟨left,right,u,t,exec,n.same,n.size,n.status,n.digest,n.keep 160 (by decide)
    (by decide) (by decide),n.table 4088 (by decide) (by decide)⟩

end Aurora.Target.ChainPackage.Bonsai
end
