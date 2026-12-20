module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Target.AgaveMemory

set_option autoImplicit false
public section
namespace Aurora.Target.ChainPackage
open Aurora.Mounts.SvmMount

namespace AgaveCursor

@[expose] def addr (off : Nat) : UInt64 := inputRegionStart + UInt64.ofNat off

theorem addr_add (off k : Nat) : addr off + UInt64.ofNat k = addr (off+k) := by
  rw [addr, addr, UInt64.ofNat_add, UInt64.add_assoc]

theorem addr_exact (off : Nat) (h : off < 2^32) : (addr off).toNat = 0x400000000 + off := by
  rw [addr, UInt64.toNat_add, UInt64.toNat_ofNat']
  change (0x400000000 + off % 2^64) % 2^64 = _
  omega

theorem translate_access (b stack : ByteArray) (off sz : Nat) (write : Bool)
    (h : off < 2^32) (hb : off + sz ≤ b.size) :
    (vaultMem b stack).translate {} (addr off) sz write =
      some ⟨.input 0, off⟩ := by
  have high : (addr off >>> 32).toNat = 4 := by
    rw [UInt64.toNat_shiftRight, addr_exact off h, Nat.shiftRight_eq_div_pow]
    change (0x400000000 + off) / 2^32 = 4
    omega
  have low : (addr off &&& 0xffffffff).toNat = off := by
    rw [UInt64.toNat_and, addr_exact off h]
    change (0x400000000 + off) &&& (2^32 - 1) = _
    rw [Nat.and_two_pow_sub_one_eq_mod]
    omega
  have idx : (vaultMem b stack).inputIdx off = 0 := by
    simp only [SvmMemory.inputIdx, vaultMem, Array.findIdx?_singleton]
    split <;> rfl
  have bound : ¬ sz > b.size - off := by omega
  simp only [SvmMemory.translate, high, low, idx]
  simp [vaultMem, bound]

theorem translate (b stack : ByteArray) (off sz : Nat)
    (h : off < 2^32) (hb : off + sz ≤ b.size) :
    (vaultMem b stack).translate {} (addr off) sz false =
      some ⟨.input 0, off⟩ :=
  translate_access b stack off sz false h hb

theorem field_addr (r : UInt64) (x d : Nat)
    (hr : r = addr x) (hd : d < 32768) :
    r + sx16 (UInt16.ofNat d) = addr (x+d) := by
  have he : (UInt16.ofNat d).toNat = d := UInt16.toNat_ofNat_of_lt' (by change d < 65536; omega)
  have off : sx16 (UInt16.ofNat d) = UInt64.ofNat d := by
    rw [← UInt64.toNat_inj, sx16_nonnegative _ (by omega), he, UInt64.toNat_ofNat',
      Nat.mod_eq_of_lt (by omega)]
  rw [hr, off, addr_add]

end AgaveCursor

end Aurora.Target.ChainPackage
end
