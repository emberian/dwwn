module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Prelude.Basic
public import Aurora.Core.ModesAndGrades
public import Aurora.Core.Syntax
public import Aurora.Link.SemanticType.Sail
public import Aurora.Rewrite.Cert
public import Aurora.Target.TwoStratumReceiver
public import Aurora.Rewrite.Supercompile

/-!
# Symbolic driving of an RV64 instruction image, and back-edge discovery

The guest is a ROM image of 32-bit instruction words keyed by address. The
driver decodes each word with the mount's `decodeRv64Word` and follows the
mount's reference semantics for the instructions it accepts: `ADD` and `BEQ`
over the registers x10, x11, x12, x5, x6, with x0 reading zero and discarding
writes. Every other decoded instruction, every other register, a misaligned
program counter and a taken branch to a misaligned target stop the drive.
See Turchin.Positive, Turchin.TransientWhistle and Turchin.Wqo.
-/

@[expose] public section

set_option backward.match.sparseCases false

namespace Aurora.Rewrite.Futamura

open Aurora.Prelude
open Aurora.Core
open Aurora.Core.Syntax
open Aurora.Lift
open Aurora.Link
open Aurora.Mounts.Rv64SailMount
open Aurora.Rewrite
open Aurora.Rewrite.Supercompile

/-! ## 1. The word ring and the guest image -/

/-- Lawful `CommRingModel UInt64` ($\mathbb{Z}/2^{64}\mathbb{Z}$) enabling direct reuse of
`Aurora.Rewrite.SymExpr UInt64`, `symRun_subst`, and `msgGeneralize_sound`. -/
abbrev u64RingModel : CommRingModel UInt64 := Aurora.Target.Receiver.u64RingModel

/-- The counter and accumulator loop as four instruction words:
- `0x00`: `00650863`  `beq x10, x6, +16`   leave when the counter reaches the limit;
- `0x04`: `005585b3`  `add x11, x11, x5`   accumulator += step;
- `0x08`: `00c50533`  `add x10, x10, x12`  counter += x12;
- `0x0c`: `fec60ae3`  `beq x12, x12, -12`  back to the header. -/
def cyclicCounterAccGuestCode : SailImage := fun pc =>
  match pc.toNat with
  | 0  => some 0x00650863
  | 4  => some 0x005585b3
  | 8  => some 0x00c50533
  | 12 => some 0xfec60ae3
  | _  => none

/-- What the mount's decoder makes of the four words. -/
theorem cyclicCounterAccGuestCode_decodes :
    (cyclicCounterAccGuestCode 0).bind decodeRv64Word = some (.branch .beq 10 6 16) ∧
    (cyclicCounterAccGuestCode 4).bind decodeRv64Word = some (.rtype .add 11 11 5) ∧
    (cyclicCounterAccGuestCode 8).bind decodeRv64Word = some (.rtype .add 10 10 12) ∧
    (cyclicCounterAccGuestCode 12).bind decodeRv64Word = some (.branch .beq 12 12 0x1ff4) ∧
    cyclicCounterAccGuestCode 16 = none := by
  decide

/-! ## 2. Symbolic Machine Configurations, Driving, Kruskal `homeoEmbed` Whistle, & `msgConfig` -/

/-- The five integer registers of the symbolic bank: x10, x11, x12, x5, x6. -/
inductive Gpr where
  | a0 | a1 | a2 | t0 | t1
  deriving DecidableEq, Repr

/-- Architectural index of a banked register. -/
def Gpr.idx : Gpr → Rv64Gpr
  | .a0 => 10
  | .a1 => 11
  | .a2 => 12
  | .t0 => 5
  | .t1 => 6

/-- The mounted register a banked name stands for. -/
abbrev Gpr.reg (g : Gpr) : Rv64SailReg := .gpr g.idx

/-- The banked name of an architectural index, if it has one. -/
def Gpr.ofIdx? (r : Rv64Gpr) : Option Gpr :=
  if r = 10 then some .a0 else if r = 11 then some .a1 else if r = 12 then some .a2
  else if r = 5 then some .t0 else if r = 6 then some .t1 else none

theorem Gpr.ofIdx?_some {r : Rv64Gpr} {g : Gpr} (h : Gpr.ofIdx? r = some g) : g.idx = r := by
  unfold Gpr.ofIdx? at h
  repeat' split at h
  all_goals first
    | (cases h; subst_vars; rfl)
    | cases h

/-- Symbolic configuration at a static `pc` with `SymExpr UInt64` register bank. -/
structure SymMachConfig where
  pc  : Rv64Word
  rA0 : SymExpr UInt64
  rA1 : SymExpr UInt64
  rA2 : SymExpr UInt64
  rT0 : SymExpr UInt64
  rT1 : SymExpr UInt64
  deriving DecidableEq

namespace SymMachConfig

def getReg (c : SymMachConfig) : Gpr → SymExpr UInt64
  | .a0 => c.rA0
  | .a1 => c.rA1
  | .a2 => c.rA2
  | .t0 => c.rT0
  | .t1 => c.rT1

def setReg (c : SymMachConfig) (r : Gpr) (e : SymExpr UInt64) : SymMachConfig :=
  match r with
  | .a0 => { c with rA0 := e }
  | .a1 => { c with rA1 := e }
  | .a2 => { c with rA2 := e }
  | .t0 => { c with rT0 := e }
  | .t1 => { c with rT1 := e }

/-- Apply a symbolic substitution `σ : Nat → SymExpr UInt64` across all registers of `c`. -/
def subst (σ : Nat → SymExpr UInt64) (c : SymMachConfig) : SymMachConfig where
  pc  := c.pc
  rA0 := substSymExpr σ c.rA0
  rA1 := substSymExpr σ c.rA1
  rA2 := substSymExpr σ c.rA2
  rT0 := substSymExpr σ c.rT0
  rT1 := substSymExpr σ c.rT1

/-- Symbolic value of an operand register. x0 reads zero and a banked
register reads its expression. Any other register is outside the bank. -/
def read (c : SymMachConfig) (r : Rv64Gpr) : Option (SymExpr UInt64) :=
  if r = 0 then some (.const 0) else (Gpr.ofIdx? r).map c.getReg

/-- Symbolic effect of writing a destination register. A write to x0 is
discarded, as on the machine. A write outside the bank is refused. -/
def write (c : SymMachConfig) (rd : Rv64Gpr) (e : SymExpr UInt64) : Option SymMachConfig :=
  if rd = 0 then some c else (Gpr.ofIdx? rd).map fun g => c.setReg g e

end SymMachConfig

/-- Count non-variable AST nodes in a `SymExpr R` (porting `Turchin/Termination.lean`'s `nonVars`). -/
def symNonVars {R : Type} : SymExpr R → Nat
  | .var _   => 0
  | .const _ => 1
  | .add a b => 1 + symNonVars a + symNonVars b
  | .mul a b => 1 + symNonVars a + symNonVars b

/-- Configuration complexity rank driving rollback termination (`Turchin/Termination.lean`). -/
def configRank (c : SymMachConfig) : Nat :=
  symNonVars c.rA0 + symNonVars c.rA1 + symNonVars c.rA2 + symNonVars c.rT0 + symNonVars c.rT1

/-- Project a `SymExpr UInt64` into `Aurora.Rewrite.Supercompile.TreeTerm` for Kruskal's whistle. -/
def symExprToTree : SymExpr UInt64 → TreeTerm
  | .var _   => .leaf 0
  | .const w => .unary 1 (.leaf w.toNat)
  | .add a b => .bin 2 (symExprToTree a) (symExprToTree b)
  | .mul a b => .bin 3 (symExprToTree a) (symExprToTree b)

/-- Project a `SymMachConfig` into `Aurora.Rewrite.Supercompile.TreeTerm`. -/
def configToTree (c : SymMachConfig) : TreeTerm :=
  .bin (100 + c.pc.toNat)
    (.bin 10 (symExprToTree c.rA0) (symExprToTree c.rA1))
    (.bin 11 (symExprToTree c.rA2) (.bin 12 (symExprToTree c.rT0) (symExprToTree c.rT1)))

/-- **Kruskal Homeomorphic-Embedding Whistle (`whistleConfig`):**
Fires when `anc` and `cur` sit at the same static program counter and `anc` embeds
homeomorphically into `cur` via `Aurora.Rewrite.Supercompile.homeoEmbed`! -/
def whistleConfig (anc cur : SymMachConfig) : Bool :=
  (anc.pc == cur.pc) && homeoEmbed (configToTree anc) (configToTree cur)

theorem whistleConfig_refl (c : SymMachConfig) : whistleConfig c c = true := by
  simp [whistleConfig, homeoEmbed_refl]

/-- Lookup a variable binding in a finite substitution table `List (Nat × SymExpr UInt64)`. -/
def lookupSymSubst : List (Nat × SymExpr UInt64) → Nat → Option (SymExpr UInt64)
  | [], _ => none
  | (k, v) :: tl, q => if k == q then some v else lookupSymSubst tl q

def readSymSubst (σ : List (Nat × SymExpr UInt64)) (q : Nat) : SymExpr UInt64 :=
  (lookupSymSubst σ q).getD (.var q)

/-- One-way pattern matching `matchSymExpr pat target σ` (`Turchin/Positive.lean`'s `matchTm`),
extending `σ` so `substSymExpr (readSymSubst σ') pat = target`. -/
def matchSymExpr :
    SymExpr UInt64 → SymExpr UInt64 → List (Nat × SymExpr UInt64) →
      Option (List (Nat × SymExpr UInt64))
  | .var x, t, σ =>
    match lookupSymSubst σ x with
    | some u => if u == t then some σ else none
    | none   => some ((x, t) :: σ)
  | .const w₁, .const w₂, σ =>
    if w₁ = w₂ then some σ else none
  | .add a₁ b₁, .add a₂ b₂, σ =>
    match matchSymExpr a₁ a₂ σ with
    | some σ₁ => matchSymExpr b₁ b₂ σ₁
    | none    => none
  | .mul a₁ b₁, .mul a₂ b₂, σ =>
    match matchSymExpr a₁ a₂ σ with
    | some σ₁ => matchSymExpr b₁ b₂ σ₁
    | none    => none
  | _, _, _ => none

/-- Match a candidate descendant configuration `cur` as an instance of ancestor `anc` (`findFold`). -/
def matchConfig (anc cur : SymMachConfig) : Option (List (Nat × SymExpr UInt64)) :=
  if anc.pc != cur.pc then
    none
  else
    match matchSymExpr anc.rA0 cur.rA0 [] with
    | none => none
    | some σ₁ =>
      match matchSymExpr anc.rA1 cur.rA1 σ₁ with
      | none => none
      | some σ₂ =>
        match matchSymExpr anc.rA2 cur.rA2 σ₂ with
        | none => none
        | some σ₃ =>
          match matchSymExpr anc.rT0 cur.rT0 σ₃ with
          | none => none
          | some σ₄ => matchSymExpr anc.rT1 cur.rT1 σ₄

private theorem lookupSymSubst_extends {σ σ' : List (Nat × SymExpr UInt64)}
    {pat target : SymExpr UInt64}
    (hM : matchSymExpr pat target σ = some σ') :
    ∀ k v, lookupSymSubst σ k = some v → lookupSymSubst σ' k = some v := by
  induction pat generalizing target σ σ' with
  | var x =>
    dsimp only [matchSymExpr] at hM
    cases hLk : lookupSymSubst σ x with
    | some u =>
      rw [hLk] at hM
      dsimp only at hM
      split at hM
      · injection hM with hEq
        subst hEq
        exact fun _ _ h => h
      · cases hM
    | none =>
      rw [hLk] at hM
      injection hM with hEq; subst hEq
      intro k v hKv
      have hNe : (x == k) = false := by
        cases hB : (x == k) with
        | false => rfl
        | true =>
          have hEqK := beq_iff_eq.mp hB
          subst hEqK; rw [hLk] at hKv; cases hKv
      dsimp only [lookupSymSubst]
      rw [hNe]
      exact hKv
  | const w₁ =>
    cases target <;> simp [matchSymExpr] at hM
    rcases hM with ⟨_, rfl⟩
    exact fun _ _ h => h
  | add a₁ b₁ iha ihb =>
    cases target <;> simp [matchSymExpr] at hM
    rename_i a₂ b₂
    cases hA : matchSymExpr a₁ a₂ σ with
    | none => rw [hA] at hM; cases hM
    | some σ₁ =>
      rw [hA] at hM
      intro k v hKv
      exact ihb hM k v (iha hA k v hKv)
  | mul a₁ b₁ iha ihb =>
    cases target <;> simp [matchSymExpr] at hM
    rename_i a₂ b₂
    cases hA : matchSymExpr a₁ a₂ σ with
    | none => rw [hA] at hM; cases hM
    | some σ₁ =>
      rw [hA] at hM
      intro k v hKv
      exact ihb hM k v (iha hA k v hKv)

private theorem matchSymExpr_sound :
    (pat target : SymExpr UInt64) →
    (σ σ' : List (Nat × SymExpr UInt64)) →
    matchSymExpr pat target σ = some σ' →
    (∀ τ : List (Nat × SymExpr UInt64),
      (∀ k v, lookupSymSubst σ' k = some v → lookupSymSubst τ k = some v) →
      substSymExpr (readSymSubst τ) pat = target)
  | .var x, target, σ, σ', hM, τ, hExt => by
    dsimp only [matchSymExpr] at hM
    cases hLk : lookupSymSubst σ x with
    | some u =>
      rw [hLk] at hM
      dsimp only at hM
      cases hEq : (u == target) with
      | false => rw [hEq] at hM; cases hM
      | true =>
        rw [hEq] at hM
        simp only [↓reduceIte, Option.some.injEq] at hM
        subst hM
        have hu : u = target := eq_of_beq hEq
        subst hu
        have hτ := hExt x u hLk
        simp [substSymExpr, readSymSubst, hτ]
    | none =>
      rw [hLk] at hM
      injection hM with hEq; subst hEq
      have hHit : lookupSymSubst ((x, target) :: σ) x = some target := by simp [lookupSymSubst]
      have hτ := hExt x target hHit
      simp [substSymExpr, readSymSubst, hτ]
  | .const w₁, target, σ, σ', hM, _, _ => by
    cases target <;> simp [matchSymExpr] at hM
    rcases hM with ⟨hW, _⟩
    subst hW; rfl
  | .add a₁ b₁, target, σ, σ', hM, τ, hExt => by
    cases target <;> simp [matchSymExpr] at hM
    rename_i a₂ b₂
    cases hA : matchSymExpr a₁ a₂ σ with
    | none => rw [hA] at hM; cases hM
    | some σ₁ =>
      rw [hA] at hM
      have hExt1 : ∀ k v, lookupSymSubst σ₁ k = some v → lookupSymSubst τ k = some v :=
        fun k v h1 => hExt k v (lookupSymSubst_extends hM k v h1)
      simp only [substSymExpr,
        matchSymExpr_sound a₁ a₂ σ σ₁ hA τ hExt1,
        matchSymExpr_sound b₁ b₂ σ₁ σ' hM τ hExt]
  | .mul a₁ b₁, target, σ, σ', hM, τ, hExt => by
    cases target <;> simp [matchSymExpr] at hM
    rename_i a₂ b₂
    cases hA : matchSymExpr a₁ a₂ σ with
    | none => rw [hA] at hM; cases hM
    | some σ₁ =>
      rw [hA] at hM
      have hExt1 : ∀ k v, lookupSymSubst σ₁ k = some v → lookupSymSubst τ k = some v :=
        fun k v h1 => hExt k v (lookupSymSubst_extends hM k v h1)
      simp only [substSymExpr,
        matchSymExpr_sound a₁ a₂ σ σ₁ hA τ hExt1,
        matchSymExpr_sound b₁ b₂ σ₁ σ' hM τ hExt]

/-- **Soundness of Back-Edge Configuration Matching (`matchConfig_sound`):**
Whenever `matchConfig anc cur = some σ`, `anc.subst (readSymSubst σ) = cur`! -/
theorem matchConfig_sound (anc cur : SymMachConfig) (σ : List (Nat × SymExpr UInt64))
    (hMatch : matchConfig anc cur = some σ) :
    anc.subst (readSymSubst σ) = cur := by
  unfold matchConfig at hMatch
  cases hPc : (anc.pc != cur.pc) with
  | true => rw [hPc] at hMatch; cases hMatch
  | false =>
    simp only [hPc, Bool.false_eq_true, ↓reduceIte] at hMatch
    have hPcEq : anc.pc = cur.pc := by
      simp only [bne_eq_false_iff_eq] at hPc; exact hPc
    cases h1 : matchSymExpr anc.rA0 cur.rA0 [] with
    | none => rw [h1] at hMatch; cases hMatch
    | some σ₁ =>
      simp only [h1] at hMatch
      cases h2 : matchSymExpr anc.rA1 cur.rA1 σ₁ with
      | none => rw [h2] at hMatch; cases hMatch
      | some σ₂ =>
        simp only [h2] at hMatch
        cases h3 : matchSymExpr anc.rA2 cur.rA2 σ₂ with
        | none => rw [h3] at hMatch; cases hMatch
        | some σ₃ =>
          simp only [h3] at hMatch
          cases h4 : matchSymExpr anc.rT0 cur.rT0 σ₃ with
          | none => rw [h4] at hMatch; cases hMatch
          | some σ₄ =>
            simp only [h4] at hMatch
            have ext4 := lookupSymSubst_extends hMatch
            have ext3 := fun k v h => ext4 k v (lookupSymSubst_extends h4 k v h)
            have ext2 := fun k v h => ext3 k v (lookupSymSubst_extends h3 k v h)
            have ext1 := fun k v h => ext2 k v (lookupSymSubst_extends h2 k v h)
            cases cur
            dsimp only [SymMachConfig.subst] at hPcEq ⊢
            congr 1
            · exact matchSymExpr_sound anc.rA0 _ [] σ₁ h1 σ ext1
            · exact matchSymExpr_sound anc.rA1 _ σ₁ σ₂ h2 σ ext2
            · exact matchSymExpr_sound anc.rA2 _ σ₂ σ₃ h3 σ ext3
            · exact matchSymExpr_sound anc.rT0 _ σ₃ σ₄ h4 σ ext4
            · exact matchSymExpr_sound anc.rT1 _ σ₄ σ hMatch σ (fun _ _ h => h)

/-- A single product spine shares the disagreement memo across registers.
The PC is static. Both BEQ operands are re-read from the generalized
registers at that same PC, including repeated reads of a single register. -/
def SymMachConfig.pack (c : SymMachConfig) : SymExpr UInt64 :=
  .add c.rA0 (.add c.rA1 (.add c.rA2 (.add c.rT0 c.rT1)))

def msgConfig (anc cur : SymMachConfig) :
    Option (SymMachConfig × List (Nat × SymExpr UInt64 × SymExpr UInt64)) :=
  if anc.pc != cur.pc then none else
    match msgGeneralize anc.pack cur.pack with
    | (.add a (.add b (.add c (.add d e))), binds) =>
      some (⟨anc.pc, a, b, c, d, e⟩, binds)
    | _ => none

private theorem msgConfig_pack {anc cur gen : SymMachConfig} {binds}
    (ok : msgConfig anc cur = some (gen, binds)) :
    gen.pc = anc.pc ∧ gen.pc = cur.pc ∧
      msgGeneralize anc.pack cur.pack = (gen.pack, binds) := by
  unfold msgConfig at ok
  split at ok
  · contradiction
  · rename_i same
    have pc : anc.pc = cur.pc := by simpa using same
    split at ok
    · rename_i eq
      cases ok
      exact ⟨rfl,pc,eq⟩
    · contradiction

private theorem pack_subst (c : SymMachConfig) (σ : Nat → SymExpr UInt64) :
    (c.subst σ).pack = substSymExpr σ c.pack := rfl

private theorem unpack {c d : SymMachConfig} (pc : c.pc = d.pc) (eq : c.pack = d.pack) : c = d := by
  cases c
  cases d
  simp only [SymMachConfig.pack, SymExpr.add.injEq] at eq
  simp only [SymMachConfig.mk.injEq]
  exact ⟨pc,eq⟩

/-- Both simultaneous substitutions are correct by construction. The driver
only needs to test the strict rank decrease at rollback. -/
theorem msgConfig_sound {anc cur gen : SymMachConfig} {binds}
    (ok : msgConfig anc cur = some (gen, binds)) :
    gen.subst (substLeftOfBinds binds) = anc ∧ gen.subst (substRightOfBinds binds) = cur := by
  obtain ⟨l,r,eq⟩ := msgConfig_pack ok
  have h := msgGeneralize_sound anc.pack cur.pack
  rw [eq] at h
  exact ⟨unpack l ((pack_subst gen _).trans h.1),unpack r ((pack_subst gen _).trans h.2)⟩

/-- The factor through the whole header is unique on the union of its
register supports, even when two distinct registers share a disagreement. -/
theorem msgConfig_most_specific {anc cur gen : SymMachConfig} {binds}
    (ok : msgConfig anc cur = some (gen, binds))
    (g : SymMachConfig) (l r : Nat → SymExpr UInt64)
    (hl : g.subst l = anc) (hr : g.subst r = cur) :
    ∃ ρ, g.subst ρ = gen ∧ ∀ σ, g.subst σ = gen → ∀ i ∈ symVars g.pack, σ i = ρ i := by
  obtain ⟨pc,_,eq⟩ := msgConfig_pack ok
  have h := msgGeneralize_most_specific anc.pack cur.pack g.pack l r
    ((pack_subst g l).symm.trans (congrArg SymMachConfig.pack hl))
    ((pack_subst g r).symm.trans (congrArg SymMachConfig.pack hr))
  rw [eq] at h
  obtain ⟨ρ,factor,unique⟩ := h
  refine ⟨ρ,unpack ((congrArg SymMachConfig.pc hl).trans pc.symm)
    ((pack_subst g ρ).trans factor),fun σ hs => ?_⟩
  exact unique σ ((pack_subst g σ).symm.trans (congrArg SymMachConfig.pack hs))

/-! ### 2.1 Symbolic `MachineTable` Step Driver & Terminating `turchin` Process-Tree Builder -/

/-- Outcome of one symbolic driving step over an instruction image. -/
inductive SymDriveStep where
  | halted    (finalCfg : SymMachConfig)
  | transient (nextCfg : SymMachConfig)
  | branchEq  (lhs rhs : SymExpr UInt64) (onEq onNe : SymMachConfig)
  | stuck
  deriving DecidableEq

/-- Symbolic `BEQ` on two operand expressions. The comparison is pruned to
`.transient` when it is decided statically (identical expressions or two
constants) and otherwise splits into a global `.branchEq`. The machine raises
a fault on a taken branch whose target is not 4-byte aligned, so an edge that
may be taken to such a target stops the drive. -/
def driveBeq (cfg : SymMachConfig) (lhs rhs : SymExpr UInt64) (imm : BitVec 13) : SymDriveStep :=
  let takenPc := cfg.pc + imm.signExtend 64
  let fallPc  := cfg.pc + 4
  let taken : SymDriveStep :=
    if aligned4 takenPc then .transient { cfg with pc := takenPc } else .stuck
  if lhs == rhs then taken
  else
    match lhs, rhs with
    | .const w₁, .const w₂ =>
      if w₁ = w₂ then taken else .transient { cfg with pc := fallPc }
    | _, _ =>
      if aligned4 takenPc then
        .branchEq lhs rhs { cfg with pc := takenPc } { cfg with pc := fallPc }
      else .stuck

/-- Symbolically drive the instruction word of `img` at `cfg.pc`.
- No word at an aligned `pc` is the code boundary: `.halted`.
- `ADD rd, rs1, rs2` is a transient register update followed by `pc + 4`.
- `BEQ rs1, rs2, imm` is `driveBeq` on the two operand expressions.
- A misaligned `pc`, an undecodable word, any other instruction and any
  register outside the bank are `.stuck`. -/
def symDriveStep (img : SailImage) (cfg : SymMachConfig) : SymDriveStep :=
  if aligned4 cfg.pc then
    match img cfg.pc with
    | none => .halted cfg
    | some w =>
      match decodeRv64Word w with
      | some (.rtype .add rd rs1 rs2) =>
        match cfg.read rs1, cfg.read rs2 with
        | some a, some b =>
          match cfg.write rd (.add a b) with
          | some next => .transient { next with pc := cfg.pc + 4 }
          | none => .stuck
        | _, _ => .stuck
      | some (.branch .beq rs1 rs2 imm) =>
        match cfg.read rs1, cfg.read rs2 with
        | some lhs, some rhs => driveBeq cfg lhs rhs imm
        | _, _ => .stuck
      | _ => .stuck
  else .stuck

/-- Process-tree telemetry recording live visits, Kruskal whistle hits, MSG rollbacks, and folds. -/
structure TurchinStats where
  visits      : Nat := 0
  whistleHits : Nat := 0
  rollbacks   : Nat := 0
  folds       : Nat := 0
  deriving DecidableEq, Repr

/-- Residual loop descriptor produced when a global branch ancestor ties back via `findFold`. -/
structure FoldedResidualLoop where
  headerPc    : Rv64Word
  exitPc      : Rv64Word
  counterVar  : Nat
  accVar      : Nat
  initCounter : SymExpr UInt64
  initAcc     : SymExpr UInt64
  guardLhs    : SymExpr UInt64
  guardRhs    : SymExpr UInt64
  onEqPc      : Rv64Word
  onNePc      : Rv64Word
  nextCounter : SymExpr UInt64
  nextAcc     : SymExpr UInt64
  exitResult  : SymExpr UInt64
  stats       : TurchinStats
  deriving DecidableEq

/-- Drive a straight-line transient chain up to `fuel` steps until reaching a `.halted` leaf or a
global `.branchEq` split point. -/
def driveTransientChain (codeImg : SailImage) :
    Nat → SymMachConfig → TurchinStats → SymDriveStep × SymMachConfig × TurchinStats
  | 0, cfg, st => (.stuck, cfg, st)
  | fuel + 1, cfg, st =>
    let st' := { st with visits := st.visits + 1 }
    match symDriveStep codeImg cfg with
    | .transient nextCfg => driveTransientChain codeImg fuel nextCfg st'
    | other              => (other, cfg, st')

/-- Extract the two generalized loop-variable IDs `(counterVar, accVar)` and their initial/step
expressions from a folded header `hdrCfg` (`rA0 = .var cv`, `rA1 = .var av`). -/
def extractFoldedDescriptor (hdrCfg exitCfg : SymMachConfig)
    (lhs rhs : SymExpr UInt64) (onEqPc onNePc : Rv64Word)
    (initSubst foldSubst : Nat → SymExpr UInt64)
    (stats : TurchinStats) : Option FoldedResidualLoop :=
  match hdrCfg.rA0, hdrCfg.rA1 with
  | .var cv, .var av =>
    if cv != av then
      some
        { headerPc    := hdrCfg.pc
          exitPc      := exitCfg.pc
          counterVar  := cv
          accVar      := av
          initCounter := initSubst cv
          initAcc     := initSubst av
          guardLhs    := lhs
          guardRhs    := rhs
          onEqPc      := onEqPc
          onNePc      := onNePc
          nextCounter := foldSubst cv
          nextAcc     := foldSubst av
          exitResult  := exitCfg.rA1
          stats       := stats }
    else
      none
  | _, _ => none

/-- **Terminating `turchin` Process-Tree Supercompiler (`turchinDriveHeader`):**
Drives from `hdrCfg` (`initSubst` recording rollback argument bindings from the original entry),
checking `matchConfig` (`findFold`) and `whistleConfig` (`homeoEmbed`) + `msgConfig` rollback
bounded by `rollbackFuel` (decreasing `configRank` strictly on every rollback!). -/
def turchinDriveHeader (codeImg : SailImage) (stepBudget : Nat) :
    Nat → SymMachConfig → (Nat → SymExpr UInt64) → TurchinStats → Option FoldedResidualLoop
  | 0, _, _, _ => none
  | rbFuel + 1, hdrCfg, initSubst, st0 =>
    let (hdrStep, hdrAt, st1) := driveTransientChain codeImg stepBudget hdrCfg st0
    match hdrStep with
    | .branchEq lhs rhs onEq onNe =>
      let (eqStep, exitCfg, st2) := driveTransientChain codeImg stepBudget onEq st1
      match eqStep with
      | .halted _ =>
        let (neStep, backCfg, st3) := driveTransientChain codeImg stepBudget onNe st2
        match neStep with
        | .branchEq _ _ _ _ =>
          -- 1. Try `findFold` (`matchConfig hdrAt backCfg`):
          match matchConfig hdrAt backCfg with
          | some foldBinds =>
            let stFold := { st3 with folds := st3.folds + 1 }
            extractFoldedDescriptor hdrAt exitCfg lhs rhs onEq.pc onNe.pc initSubst (readSymSubst foldBinds) stFold
          | none =>
            -- 2. Consult Kruskal's `homeoEmbed` whistle (`whistleConfig hdrAt backCfg`):
            if whistleConfig hdrAt backCfg then
              let stWhistle := { st3 with whistleHits := st3.whistleHits + 1 }
              match msgConfig hdrAt backCfg with
              | none => none
              | some (genCfg, msgBinds) =>
                if configRank genCfg < configRank hdrAt then
                  let stRb := { stWhistle with rollbacks := stWhistle.rollbacks + 1 }
                  let project := substLeftOfBinds msgBinds
                  let composedInit : Nat → SymExpr UInt64 :=
                    fun v => substSymExpr initSubst (project v)
                  turchinDriveHeader codeImg stepBudget rbFuel genCfg composedInit stRb
                else
                  none
            else
              none
        | _ => none
      | _ => none
    | _ => none

/-- Entry configuration for specializing a guest loop at `PC = 0` with static `a0 = 0`, `a2 = 1`,
`t0 = δ`, and dynamic parameters `var 0 = initAcc` (`.a1`), `var 1 = limit` (`.t1`). -/
def guestLoopEntryConfig (δ : UInt64) : SymMachConfig where
  pc  := 0
  rA0 := .const 0
  rA1 := .var 0
  rA2 := .const 1
  rT0 := .const δ
  rT1 := .var 1

/-- Run `turchin` process-tree supercompilation on `codeImg` from `guestLoopEntryConfig δ`. -/
def turchinProcessTree (codeImg : SailImage) (δ : UInt64) :
    Option FoldedResidualLoop :=
  turchinDriveHeader codeImg 16 4 (guestLoopEntryConfig δ) SymExpr.var {}


/-- The symbolic configuration describes a state of the mounted machine:
the same program counter, and each banked register holds the value of its
expression. Nothing is said about the other registers, the CSRs or memory;
the driver refuses every instruction that reads or writes them. -/
def Represents (ρ : Nat → UInt64) (c : SymMachConfig) (s : Rv64SailState) : Prop :=
  s.pc = c.pc ∧
    ∀ r : Gpr, s.regs r.reg = (evalSymExpr u64RingModel ρ (c.getReg r)).toBitVec

/-- Total environment for denotation. Lowering separately checks scope
before using it, so the extension off the four live variables is immaterial. -/
def loopEnv (res : FoldedResidualLoop) (init limit i a : UInt64) (x : Nat) : UInt64 :=
  if x = res.counterVar then i else if x = res.accVar then a else if x = 0 then init else limit

/-- Rebuild the live header from the two loop arguments and the static
entry contract. In particular a changed t1 cannot masquerade as an invariant. -/
def header (δ : UInt64) (d : FoldedResidualLoop) : SymMachConfig :=
  { guestLoopEntryConfig δ with rA0 := .var d.counterVar, rA1 := .var d.accVar }

def pathFrom (guest : SailImage) (c : SymMachConfig) (pc : Rv64Word) :=
  driveTransientChain guest 16 { c with pc } {}

/-- Check the candidate after *all* rollbacks. As in Turchin.Graph.foldTo,
discovery is untrusted. The equal edge must terminate and the other must
reconstruct every live register of the same header under the step substitution. -/
def checkFold (guest : SailImage) (δ : UInt64) (d : FoldedResidualLoop) : Bool :=
  let c := header δ d
  let yes := pathFrom guest c d.onEqPc
  let no := pathFrom guest c d.onNePc
  decide (d.headerPc = c.pc ∧ 2 ≤ d.counterVar ∧ 2 ≤ d.accVar ∧ d.counterVar ≠ d.accVar ∧
    d.initCounter = .const 0 ∧ d.initAcc = .var 0 ∧
    symDriveStep guest c = .branchEq d.guardLhs d.guardRhs
      { c with pc := d.onEqPc } { c with pc := d.onNePc } ∧
    yes.1 ≠ .stuck ∧ yes.2.1.pc = d.exitPc ∧ (guest d.exitPc).isNone = true ∧
    yes.2.1.rA1 = d.exitResult ∧ no.1 ≠ .stuck ∧
    no.2.1 = { c with rA0 := d.nextCounter, rA1 := d.nextAcc })

def checkedProcessTree (guest : SailImage) (δ : UInt64) :
    Option FoldedResidualLoop := do
  let d ← turchinProcessTree guest δ
  if checkFold guest δ d then some d else none

/-- A machine-mode entry state: counter 0, accumulator 10, unit 1, step 7,
limit 4. Fetch comes from the image the table is pinned to, not from memory. -/
def sampleCyclicInitVal : Rv64SailState where
  pc    := 0
  regs  := fun
    | .gpr 10 => 0
    | .gpr 11 => 10
    | .gpr 12 => 1
    | .gpr 5  => 7
    | .gpr 6  => 4
    | .priv   => 3
    | _       => 0
  mem   := { phys := fun _ => 0 }
  meter := 32

end Aurora.Rewrite.Futamura

end
