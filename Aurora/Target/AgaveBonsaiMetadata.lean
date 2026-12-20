module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Target.AgaveBonsai
public import Aurora.Target.AgaveBlock
public import Aurora.Target.AgaveHashBytes
public import Aurora.Target.AgaveCursorMemory

/-! The initial commitment block stages two inputs to the Keccak tree.
The domain and the vault counters occupy separate 32-byte stack ranges.
The account addresses come from the dynamic cursor, so only the per-record
field offsets need fit a signed instruction displacement. -/

set_option autoImplicit false
public section
namespace Aurora.Target.ChainPackage.Bonsai
open Aurora.Mounts.SvmMount Aurora.Prelude Aurora.Target.SbpfV3 SbpfHash

@[expose] def metadataWords (next : Bool) (b : ByteArray) (x : Nat) : Hash256 :=
  ⟨loadLE64 b (x+16) 8, if next then loadLE64 b (x+24) 8 + 1 else loadLE64 b (x+24) 8,
    loadLE64 b (x+32) 8, if next then loadLE64 b (x+40) 8 + 1 else loadLE64 b (x+40) 8⟩

theorem load_field (b s : ByteArray) (r : Regs) (x d : Nat) (dst : SbpfReg)
    (h8 : r 8 = inputRegionStart + UInt64.ofNat x)
    (hx : x + 48 ≤ b.size) (hm : b.size < 2^32) (hd : d ≤ 40) :
    Executes [.ldxdw dst .r8 (UInt16.ofNat d)] 1 1 b r s
      (setRegFn r dst.mounted (loadLE64 b (x+d) 8)) s := by
  have tr : (vaultMem b s).translate {} (r 8 + sx16 (UInt16.ofNat d)) 8 false =
      some ⟨.input 0, x+d⟩ := by
    rw [AgaveCursor.field_addr _ x d h8 (by omega)]
    exact AgaveCursor.translate _ _ _ _ (by omega) (by omega)
  exact Executes.load b s r dst .r8 _ ⟨.input 0, x+d⟩ tr

private theorem keep (r : Regs) (d : SvmReg) (v : UInt64) (j : SvmReg)
    (hj : 6 ≤ j.val) (hd : d.val < 6) : setRegFn r d v j = r j := by
  have ne : j ≠ d := by intro e; rw [e] at hj; omega
  simp only [setRegFn, decide_eq_true_eq, ne, ↓reduceIte]

private theorem load_constant (b s : ByteArray) (r : Regs) (v : UInt64) :
    ∃ u, Executes (emitLoadImm64 .r4 .r5 v) 5 5 b r s u s ∧ u 4 = v ∧
      ∀ j : SvmReg, 6 ≤ j.val → u j = r j := by
  obtain ⟨u, exec, hv, saved⟩ := Executes.imm64 b s r .r4 .r5 v (by decide)
  refine ⟨u, exec, hv, ?_⟩
  intro j hj
  exact saved j (fun e => by rw [e] at hj; exact absurd hj (by decide))
    (fun e => by rw [e] at hj; exact absurd hj (by decide))

private theorem tag_run (r : Regs) (b s : ByteArray) (hs : s.size = 4096)
    (h10 : r 10 = stackRegionStart + 4096) :
    ∃ u, Executes tag 11 11 b r s u (put32 s 3744 ⟨0x424f4e534149,1,0,0⟩) ∧
      ∀ j : SvmReg, 6 ≤ j.val → u j = r j := by
  obtain ⟨v, lit, val, saved⟩ := load_constant b s r 0x424f4e534149
  have h10' : v 10 = stackRegionStart + 4096 := (saved 10 (by decide)).trans h10
  have a := lit.append (Executes.stackStore b s v .r4 352 hs h10' (by decide) (by decide))
  rw [show SbpfReg.r4.mounted = 4 from rfl, val] at a
  have a := a.append (Executes.mov32 _ _ _ .r4 1)
  have a := a.append (Executes.stackStore _ _ _ .r4 344 (by simp only [size_storeLE64, hs])
    (by exact h10') (by decide) (by decide))
  have a := a.append (Executes.mov32 _ _ _ .r4 0)
  have a := a.append (Executes.stackStore _ _ _ .r4 336 (by simp only [size_storeLE64, hs])
    (by exact h10') (by decide) (by decide))
  have a := a.append (Executes.stackStore _ _ _ .r4 328 (by simp only [size_storeLE64, hs])
    (by exact h10') (by decide) (by decide))
  refine ⟨_, a, ?_⟩
  intro j hj
  simp only [show SbpfReg.r4.mounted = 4 from rfl, keep _ 4 _ j hj (by decide)]
  exact saved j hj

private theorem counters_run (next : Bool) (r : Regs) (b s : ByteArray) (x : Nat)
    (hs : s.size = 4096) (h8 : r 8 = inputRegionStart + UInt64.ofNat x)
    (h10 : r 10 = stackRegionStart + 4096) (hx : x + 48 ≤ b.size) (hm : b.size < 2^32) :
    ∃ u, Executes (metadata next) (if next then 10 else 8) (if next then 10 else 8)
        b r s u (put32 s 3776 (metadataWords next b x)) ∧
      ∀ j : SvmReg, 6 ≤ j.val → u j = r j := by
  have a := load_field b s r x 16 .r4 h8 hx hm (by decide)
  have a := a.append (Executes.stackStore _ _ _ .r4 320 hs (by exact h10) (by decide) (by decide))
  have a := a.append (load_field _ _ _ x 24 .r4 (by exact h8) hx hm (by decide))
  cases next
  · have a := a.append (Executes.stackStore _ _ _ .r4 312 (by simp only [size_storeLE64, hs])
      (by exact h10) (by decide) (by decide))
    have a := a.append (load_field _ _ _ x 32 .r4 (by exact h8) hx hm (by decide))
    have a := a.append (Executes.stackStore _ _ _ .r4 304 (by simp only [size_storeLE64, hs])
      (by exact h10) (by decide) (by decide))
    have a := a.append (load_field _ _ _ x 40 .r4 (by exact h8) hx hm (by decide))
    have a := a.append (Executes.stackStore _ _ _ .r4 296 (by simp only [size_storeLE64, hs])
      (by exact h10) (by decide) (by decide))
    refine ⟨_, a, ?_⟩
    intro j hj
    simp only [show SbpfReg.r4.mounted = 4 from rfl, keep _ 4 _ j hj (by decide)]
  · have a := a.append (Executes.addImm _ _ _ .r4 1)
    have a := a.append (Executes.stackStore _ _ _ .r4 312 (by simp only [size_storeLE64, hs])
      (by exact h10) (by decide) (by decide))
    have a := a.append (load_field _ _ _ x 32 .r4 (by exact h8) hx hm (by decide))
    have a := a.append (Executes.stackStore _ _ _ .r4 304 (by simp only [size_storeLE64, hs])
      (by exact h10) (by decide) (by decide))
    have a := a.append (load_field _ _ _ x 40 .r4 (by exact h8) hx hm (by decide))
    have a := a.append (Executes.addImm _ _ _ .r4 1)
    have a := a.append (Executes.stackStore _ _ _ .r4 296 (by simp only [size_storeLE64, hs])
      (by exact h10) (by decide) (by decide))
    refine ⟨_, a, ?_⟩
    intro j hj
    simp only [show SbpfReg.r4.mounted = 4 from rfl, keep _ 4 _ j hj (by decide)]

/-- The complete poststate of the scratch frame. This form allows a caller
to carry the cursor's saved account pointers through compression. -/
theorem metadata_block_exact (next : Bool) (r : Regs) (b stack : ByteArray) (x : Nat)
    (hs : stack.size = 4096) (h8 : r 8 = inputRegionStart + UInt64.ofNat x)
    (h10 : r 10 = stackRegionStart + 4096) (hx : x + 48 ≤ b.size) (hm : b.size < 2^32) :
    ∃ u, Executes (tag ++ metadata next) (if next then 21 else 19) (if next then 21 else 19)
        b r stack u (put32 (put32 stack 3744 ⟨0x424f4e534149,1,0,0⟩) 3776 (metadataWords next b x)) ∧
      ∀ j : SvmReg, 6 ≤ j.val → u j = r j := by
  obtain ⟨a, start, first⟩ := tag_run r b stack hs h10
  have size : (put32 stack 3744 ⟨0x424f4e534149,1,0,0⟩).size = 4096 := by
    rw [size_put32, hs]
  obtain ⟨u, finish, last⟩ := counters_run next a b _ x size
    ((first 8 (by decide)).trans h8) ((first 10 (by decide)).trans h10) hx hm
  have exec := start.append finish
  rw [show 11 + (if next then 10 else 8) = (if next then 21 else 19) from by cases next <;> rfl] at exec
  exact ⟨u, exec, fun j hj => (last j hj).trans (first j hj)⟩

/-- Exact input-preserving execution of domain and state staging, with
separate step counts for opening and successor commitments. -/
theorem metadata_block (next : Bool) (r : Regs) (b stack : ByteArray) (x : Nat)
    (hs : stack.size = 4096) (h8 : r 8 = inputRegionStart + UInt64.ofNat x)
    (h10 : r 10 = stackRegionStart + 4096) (hx : x + 48 ≤ b.size) (hm : b.size < 2^32) :
    ∃ u t, Executes (tag ++ metadata next) (if next then 21 else 19) (if next then 21 else 19)
        b r stack u t ∧
      (∀ j : SvmReg, 6 ≤ j.val → u j = r j) ∧ t.size = 4096 ∧
      read32 t 3744 = ⟨0x424f4e534149,1,0,0⟩ ∧ read32 t 3776 = metadataWords next b x := by
  obtain ⟨u, exec, keep⟩ := metadata_block_exact next r b stack x hs h8 h10 hx hm
  refine ⟨u, _, exec, keep, ?_, ?_, ?_⟩
  · rw [size_put32, size_put32, hs]
  · rw [read32_put32_other _ _ _ _ (by decide), read32_put32 _ _ _ (by rw [hs]; decide)]
  · exact read32_put32 _ _ _ (by rw [size_put32, hs]; decide)

/-- Exercise an account above the signed-16-bit displacement limit, a carry
through bit 32, the final nonwrapping epoch and the high bit of the bitmap. -/
theorem metadata_far_witness :
    let b := put32 (zeroBytes 82992) 82960 ⟨5,0xffffffff,0x8000000000000000,0xfffffffffffffffe⟩
    let r : Regs := fun j => if j = 10 then stackRegionStart + 4096
      else if j = 8 then inputRegionStart + 82944 else 0
    ∃ u t, Executes (tag ++ metadata true) 21 21 b r (zeroBytes 4096) u t ∧
      u 8 = r 8 ∧ u 10 = r 10 ∧ read32 t 3744 = ⟨0x424f4e534149,1,0,0⟩ ∧
      read32 t 3776 = ⟨5,0x100000000,0x8000000000000000,0xffffffffffffffff⟩ := by
  intro b r
  have size : (zeroBytes 82992).size = 82992 := Array.size_replicate
  have hb : b.size = 82992 := by unfold b; rw [size_put32, size]
  obtain ⟨u,t,exec,keep,_,domain,words⟩ := metadata_block true r b (zeroBytes 4096) 82944
    Array.size_replicate rfl rfl (by rw [hb]; decide) (by rw [hb]; decide)
  refine ⟨u,t,exec,keep 8 (by decide),keep 10 (by decide),domain,?_⟩
  have stored : read32 b 82960 = ⟨5,0xffffffff,0x8000000000000000,0xfffffffffffffffe⟩ :=
    read32_put32 _ _ _ (by rw [size]; decide)
  rw [words]
  change (let h := read32 b 82960
          Hash256.mk h.w0 (h.w1 + 1) h.w2 (h.w3 + 1)) = _
  rw [stored]
  rfl

end Aurora.Target.ChainPackage.Bonsai
end
