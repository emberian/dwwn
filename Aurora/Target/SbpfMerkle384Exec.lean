module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Target.SbpfMerkle384Proof
public import Aurora.Target.SbpfMerkle384Finish
public import Aurora.Target.AgaveKeccakJoin
public import Aurora.Target.SbpfMerkle384Read

set_option autoImplicit false
public section
namespace Aurora.Target.ChainPackage
open Aurora.Target.SbpfV3 Aurora.Mounts.SvmMount Aurora.Prelude Aurora.Exec
open KeccakF

namespace SbpfSteiner

/-- Exact execution cost from the first digest read to the root check. -/
@[expose] def work (count : Nat) : Nat := 14*count + 12072*(count-1)

private theorem split_emit {vs : List Digest384} {b : Block} {digest : Digest384}
    (g : SteinerSchedule.Generates join read vs b digest) (base : Nat) (k : List SbpfInsn) :
    b.emit base k = b.emit base [] ++ k := by
  suffices aux : ∀ n l r, b.emit n (l ++ r) = b.emit n l ++ r from
    by simpa only [List.nil_append] using aux base [] k
  induction g with
  | input i => simp only [read, List.cons_append, List.append_assoc, implies_true]
  | @combine l r x y _ _ left right =>
    intro n xs ys
    dsimp only [join]
    split
    · rw [← List.append_assoc, right, left]
    · rw [← List.append_assoc, left, right]

private theorem width_pos {vs : List Digest384} {b : Block} {digest : Digest384}
    (g : SteinerSchedule.Generates join read vs b digest) : 0 < b.width := by
  induction g with
  | input i => exact Nat.zero_lt_succ _
  | combine _ _ hl hr => rw [(join_slots _ _).2]; split <;> omega

private def Computes (vs : List Digest384) (b : Block) (d : Digest384) : Prop :=
  ∀ (base : Nat) (s : ByteArray) (r : Regs),
    base + b.width ≤ 7 → b.bound ≤ vs.length → vs.length ≤ 116 →
    s.size = 4096 → r 10 = stackRegionStart+4096 → r 7 = AgaveCursor.addr 8 →
    ∃ u t, Executes (b.emit base []) (work b.reads) (work b.reads)
      (sbpfInstruction (vs.flatMap SteinerSchedule.six)) r s u t ∧
      Saves 6 r u ∧ t.size = 4096 ∧
      (∀ i, 79 ≤ i → i < 79 + 6*base → rd t i = rd s i) ∧ Aprof.digestAt t (79 + 6*base) d

private theorem sequence {vs : List Digest384} {a b : Block} {x y : Digest384}
    (ga : SteinerSchedule.Generates join read vs a x)
    (gb : SteinerSchedule.Generates join read vs b y)
    (first : Computes vs a x) (second : Computes vs b y) (reverse : Bool)
    (base : Nat) (s : ByteArray) (r : Regs)
    (fit : base + max a.width (b.width+1) ≤ 7)
    (bound : max a.bound b.bound ≤ vs.length) (cap : vs.length ≤ 116)
    (size : s.size = 4096) (hf : r 10 = stackRegionStart+4096) (hp : r 7 = AgaveCursor.addr 8) :
    let p := 79 + 6*base
    let _q := 79 + 6*(base+1)
    let c := if reverse then Aprof.join384 (slot base) (slot (base+1)) (slot base)
      else Aprof.join384 (slot base) (slot base) (slot (base+1))
    let d := if reverse then defaultCompress384 y x else defaultCompress384 x y
    let n := work (a.reads + b.reads)
    ∃ u t, Executes (a.emit base (b.emit (base+1) (c ++ []))) n n
      (sbpfInstruction (vs.flatMap SteinerSchedule.six)) r s u t ∧
      Saves 6 r u ∧ t.size = 4096 ∧
      (∀ i, 79 ≤ i → i < p → rd t i = rd s i) ∧ Aprof.digestAt t p d := by
  intro p q c d n
  obtain ⟨u, t, st1, su, ht, keep1, dx⟩ :=
    first base s r (by omega) (by omega) cap size hf hp
  obtain ⟨v, w, st2, sv, hw, keep2, dy⟩ :=
    second (base+1) t u (by omega) (by omega) cap ht
      ((su 10 (by decide)).trans hf) ((su 7 (by decide)).trans hp)
  have dx' : Aprof.digestAt w p x := by
    intro i hi
    rw [keep2 _ (by unfold p; omega) (by unfold p; omega)]
    exact dx i hi
  have hf' : v 10 = stackRegionStart+4096 :=
    (sv 10 (by decide)).trans ((su 10 (by decide)).trans hf)
  have pp : 79 ≤ p ∧ p + 6 ≤ 512 := by unfold p; omega
  have qq : 79 ≤ q ∧ q + 6 ≤ 512 := by unfold q; omega
  have z : ∃ u' t', Executes c 12072 12072 (sbpfInstruction (vs.flatMap SteinerSchedule.six))
          v w u' t' ∧ Saves 6 v u' ∧ t'.size = 4096 ∧
        (∀ i, 79 ≤ i → i < p ∨ p+6 ≤ i → rd t' i = rd w i) ∧ Aprof.digestAt t' p d := by
    cases reverse
    · exact Aprof.join384_exec _ _ _ p p q x y hw hf' pp pp qq dx' dy
    · exact Aprof.join384_exec _ _ _ p q p y x hw hf' pp qq pp dy dx'
  obtain ⟨u',t',st3,sw,ht',keep3,dz⟩ := z
  refine ⟨u', t', ?_, ?_, ht', ?_, dz⟩
  · have n' : n = work a.reads + (work b.reads + 12072) := by
      have pa := (generated_size ga).1
      have pb := (generated_size gb).1
      unfold n work
      omega
    rw [split_emit ga, split_emit gb (base+1), List.append_nil, n']
    exact st1.append (st2.append st3)
  · exact fun j hj => (sw j hj).trans ((sv j hj).trans (su j hj))
  · intro i hi lt
    rw [keep3 i hi (.inl lt), keep2 i hi (by unfold p at lt; omega), keep1 i hi lt]

private theorem computes {vs : List Digest384} {b : Block} {d : Digest384}
    (g : SteinerSchedule.Generates join read vs b d) : Computes vs b d := by
  induction g with
  | input j =>
    intro base s r fit bound cap size hf hp
    change base + 1 ≤ 7 at fit
    change j + 1 ≤ vs.length at bound
    obtain ⟨room, fields⟩ := sbpfInstruction_digest vs j bound
    obtain ⟨u,t,step,save,sz,keep,val⟩ := read_exec _ _ _ base j _ size hf hp
      (by omega) (by omega) room fields
    exact ⟨u,t,step,save,sz,(fun i _ hi => keep i hi),val⟩
  | @combine l r x y gl gr hl hr =>
    intro base s u fit bound cap size hf hp
    change max l.bound r.bound ≤ _ at bound
    simp only [join] at fit ⊢
    split at fit
    · rename_i le
      rw [ite_eq_left le]
      exact sequence gl gr hl hr false base s u fit bound cap size hf hp
    · rename_i lt
      rw [ite_eq_right lt, Nat.add_comm l.reads]
      exact sequence gr gl hr hl true base s u fit (by omega) cap size hf hp

/-- The final limb of a one-leaf opening is independent of the low limb. -/
private theorem singleton_computation :
    let x : Digest384 := ⟨0,0,0,0,0,0x8000000000000000⟩
    Computes [x] (read 0) x := by
  intro x
  have h : SteinerSchedule.Generates join read [x] (read 0) x := .input 0
  exact computes h

open AgaveCursor

private theorem packet_header (vs : List Digest384) :
    let b := sbpfInstruction (vs.flatMap SteinerSchedule.six)
    16 ≤ b.size ∧ loadLE64 b 0 8 = 0 ∧
    loadLE64 b 8 8 = UInt64.ofNat (48*vs.length) := by
  intro b
  obtain ⟨size, hv⟩ := sbpfInstruction_length (vs.flatMap SteinerSchedule.six)
  rw [digest_length, ← Nat.mul_assoc] at hv
  refine ⟨by unfold b; omega, ?_, hv⟩
  let ws := vs.flatMap SteinerSchedule.six
  exact read_word_bytes (0 :: UInt64.ofNat (8*ws.length) :: (ws ++ [11,12,13,14])) 0
    (Nat.zero_lt_succ _)

private def prologue (n : Nat) : List SbpfInsn :=
  agaveCursor 0 ++ [.ldxdw .r1 .r7 0] ++ SbpfShell.requireEq .r1 (UInt32.ofNat (48*n))

private theorem prologue_exact (vs : List Digest384) (cap : vs.length ≤ 116) :
    let pkt := sbpfInstruction (vs.flatMap SteinerSchedule.six)
    let s := zeroBytes 4096
    ∃ r, Executes (prologue vs.length) 10 10 pkt sampleRegs s r s ∧
      r 7 = addr 8 ∧ r 10 = stackRegionStart+4096 := by
  intro pkt s
  have hs : s.size = 4096 := Array.size_replicate
  obtain ⟨hb,count,len⟩ := packet_header vs
  obtain ⟨r, go, _, _, hp, _, _, hf⟩ := executes_cursor (r := sampleRegs) (stack := s)
    (b := pkt) [] (by decide) rfl rfl (Nat.le_of_eq hs.symm) (by unfold pkt; omega) count trivial
  have ld := Executes.load pkt s r .r1 .r7 0 ⟨.input 0,8⟩ (by
    change (vaultMem pkt s).translate {} (r 7 + sx16 0) 8 false = _
    rw [hp, show sx16 0 = 0 by decide, UInt64.add_zero]
    exact translate _ _ _ _ (by decide) hb)
  rw [vault_load, show loadLE64 pkt 8 8 = _ from len] at ld
  let u := setRegFn r 1 (UInt64.ofNat (48*vs.length))
  have yes := requireEq_exec (b := pkt) (s := s) (r := u) .r1 (UInt32.ofNat (48*vs.length)) (by
    rw [expected_bytes _ cap]; rfl)
  exact ⟨u, (go.append ld).append yes, hp, hf⟩

private theorem malformed (b : Block) (root : Digest384) (n : Nat) (pkt : ByteArray)
    (cap : b.reads ≤ 116) (small : 48*n < 2^64)
    (bad : b.reads ≠ n) (hb : 16 ≤ pkt.size) (count : loadLE64 pkt 0 8 = 0)
    (len : loadLE64 pkt 8 8 = UInt64.ofNat (48*n)) :
    Returns (assemble b.reads b root) sampleRegs pkt (zeroBytes 4096) (1,pkt) := by
  rw [assemble, List.append_assoc]
  refine returns_cursor (b := pkt) (r := sampleRegs) (stack := zeroBytes 4096)
    (tail := guarded b.reads b root ++ [.mov32Imm .r0 0, .exit])
    [] (by decide) rfl rfl (Nat.le_of_eq Array.size_replicate.symm)
    (Nat.le_trans (by decide : 8 ≤ 16) hb) count trivial ?_
  intro u s _ _ h7 _ _ _ _ _
  rw [guarded, List.cons_append, List.append_assoc]
  have ne : UInt64.ofNat (48*n) ≠ UInt64.ofNat (48*b.reads) := by
    intro h
    have hcap : 48*b.reads < 2^64 :=
      Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 48 cap) (by decide)
    have eq := congrArg UInt64.toNat h
    rw [UInt64.toNat_ofNat_of_lt' small, UInt64.toNat_ofNat_of_lt' hcap] at eq
    exact bad (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 48) eq.symm)
  exact rejects_packet (UInt32.ofNat (48*b.reads)) (UInt64.ofNat (48*n)) u pkt s _
    h7 hb len (by rw [expected_bytes _ cap]; exact ne)

private theorem assembled_split {b : Block} {d : Digest384} {vs : List Digest384}
    (g : SteinerSchedule.Generates join read vs b d) (root : Digest384) :
    assemble b.reads b root = (prologue b.reads ++ b.emit 0 []) ++
      (checkRoot root ++ [.mov32Imm .r0 0, .exit]) := by
  simp only [assemble, guarded, prologue, List.append_assoc, List.cons_append, List.nil_append]
  simp only [split_emit g 0 (checkRoot root), List.append_assoc]

private theorem in_budget (vs : List Digest384) (root : Digest384) (b : Block) (d : Digest384)
    (g : SteinerSchedule.Generates join read vs b d) (budget : cuBound b.reads ≤ 1400000) :
    (assemble b.reads b root).length ≤ 1400000 ∧
      10 + work b.reads + (checkRoot root ++ [SbpfInsn.mov32Imm .r0 0, SbpfInsn.exit]).length ≤ 1400000 := by
  have n : (checkRoot root).length = 60 := rfl
  have profile := KeccakF.layout
  rw [cuBound, profile.2.2.2] at budget
  rw [assembled_size g, profile.2.2.1, List.length_append, n, work]
  simp only [List.length_cons, List.length_nil]
  omega

private theorem run_assembled {vs : List Digest384} {b : Block} {d : Digest384}
    (g : SteinerSchedule.Generates join read vs b d) (root : Digest384)
    (bound : b.bound ≤ b.reads) (cap : b.reads ≤ 116) (budget : cuBound b.reads ≤ 1400000)
    (fit : 48 * vs.length < 2^64)
    (text : Array UInt64) (image : EncodedAt text 0 (assemble b.reads b root)) :
    let packet := sbpfInstruction (vs.flatMap SteinerSchedule.six)
    runVault 1400000 (vaultState text 0 1400000 sampleRegs packet (zeroBytes 4096)) =
      some (if b.reads = vs.length ∧ d = root then 0 else 1, packet) := by
  intro packet
  obtain ⟨codeSize, paid⟩ := in_budget vs root b d g budget
  by_cases eq : b.reads = vs.length
  · simp only [eq, true_and]
    have cap' : vs.length ≤ 116 := by rw [← eq]; exact cap
    obtain ⟨r, enter, hp, hf⟩ := prologue_exact vs cap'
    rw [← eq] at enter
    obtain ⟨u,t,exec,save,sz,_,got⟩ := computes g 0 (zeroBytes 4096) r
      (by rw [Nat.zero_add]; exact pressure_bound g cap) (by omega) cap'
      Array.size_replicate hf hp
    have finish := checkRoot_returns packet t u root d sz ((save 10 (by decide)).trans hf) got
    rw [assembled_split g] at image codeSize
    exact (enter.append exec).thenPaid (Nat.le_refl _) finish text 0 _ (Nat.le_trans (by rw [Nat.zero_add]; exact codeSize) (by decide)) paid image
  · rw [ite_eq_right (fun h => eq h.1)]
    obtain ⟨hb,count,len⟩ := packet_header vs
    exact malformed b root vs.length packet cap fit eq hb count len text 0 _ (by rw [Nat.zero_add]; exact Nat.le_trans codeSize (by decide)) codeSize image

end SbpfSteiner

open SbpfSteiner AgaveCursor in
/-- Full loaded-image execution. The exact same program handles every
opening at its public height and query set. A bad digest or auxiliary
length returns 1 and the original input buffer. A valid opening returns
0 and also preserves every byte. Only the loader size limit and public
query arity restrict the submitted digest arrays. -/
theorem compileSbpfMerkle384_exec (mp : SteinerMultiproof384)
    (root : Digest384) (leaves : Array Digest384) (code : List SbpfInsn)
    (compiled : compileSbpfMerkle384 mp.height mp.indices root = some code)
    (sz : leaves.size = mp.indices.size)
    (fits : 48 * (leaves.size + mp.auxHashes.size) < 2^64) :
    let packet := sbpfInstruction (encodeSbpfMerkle384 leaves mp)
    ∃ img, loadStrictSbpfV3 (emitStrictSbpfV3Elf [] code) = some img ∧
      runVault 1400000 (vaultState img.words.toArray img.entryPc 1400000 sampleRegs
        packet (zeroBytes 4096)) = some
          (if verifySteiner384SinglePass defaultCompress384 root leaves mp then 0 else 1, packet) := by
  intro packet
  obtain ⟨b, plan, height, ne, ord, bound, cap, budget, rfl, _, check⟩ :=
    compiled_shape _ _ root code compiled
  obtain ⟨img, loaded, pc, bytes, _⟩ := checked_elf_reloads check
  obtain ⟨d,gen,ok⟩ := SteinerSchedule.compile_sound join read root leaves mp b b.reads
    plan ne ord height sz
  have eq : (leaves.toList ++ mp.auxHashes.toList).length = leaves.size + mp.auxHashes.size := by
    rw [List.length_append, Array.length_toList, Array.length_toList]
  refine ⟨img, loaded, ?_⟩
  simp only [pc, bytes, ok, ← eq]
  refine run_assembled gen root bound cap budget (by rwa [eq]) _ ?_
  intro j i h
  simp only [Nat.zero_add, List.getElem?_toArray, List.getElem?_map, h, Option.map_some]

end Aurora.Target.ChainPackage
end
