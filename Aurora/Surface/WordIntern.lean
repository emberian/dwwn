module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Surface.VerifierBase

/-!
# Cache erasure for reducing word compiler examples

The verifier consumes arena nodes and a root index. On valid arenas, exact
node equality implies equality of the cached summary hash. Consequently the
kernel can compute this projection with neither summary nor digest arithmetic.
-/

public section

namespace Aurora.Surface.Core

open Aurora.Core
open Aurora.Core.Syntax
open Aurora.Core.ABT
open HomoiconicArena

namespace NodeProjection

/-- Compare the injective operator encodings. This also works in the kernel
when the derived decidable equality instance is opaque across modules. -/
@[expose] def same : ArenaNode24 → ArenaNode24 → Bool
  | .bvar i s, .bvar j t => i == j && s == t
  | .opNode a ka wa sa, .opNode b kb wb sb =>
    a.fields == b.fields && ka == kb && wa == wb && sa == sb
  | _, _ => false

private theorem same_iff (a b : ArenaNode24) : same a b = true ↔ a = b := by
  have h : ∀ x y : AuroraOp, x.fields = y.fields ↔ x = y :=
    fun _ _ => ⟨AuroraOp.fields_injective, congrArg _⟩
  cases a <;> cases b <;> simp [same, h, and_assoc]

@[expose] def find (ns : Array ArenaNode24) (n : ArenaNode24) : Nat → Option Nat
  | 0 => none
  | i + 1 => if ns[i]?.any (same n) then some i else find ns n i

private theorem find_eq (A : HomoiconicArena) (valid : A.Valid) (n : ArenaNode24)
    (i : Nat) (bound : i ≤ A.nodes.size) :
    A.findExactAux (computeNodeSummaryV2 A.summaries n).hash40 n i = find A.nodes n i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have hi : i < A.nodes.size := bound
    rw [find, Array.getElem?_eq_getElem hi, ← ih (Nat.le_of_lt hi)]
    by_cases eq : A.nodes[i] = n
    · rw [Option.any_some, ite_eq_left ((same_iff n A.nodes[i]).mpr eq.symm)]
      exact (findExactAux_iff A valid n _ i bound).mpr
        ⟨Nat.lt_succ_self _, by rw [Array.getElem?_eq_getElem hi, eq]⟩
    · rw [Option.any_some, ite_eq_right (mt (same_iff n A.nodes[i]).mp (Ne.symm eq))]
      apply Option.ext
      intro j
      rw [findExactAux_iff A valid n _ j bound, findExactAux_iff A valid n _ j (Nat.le_of_lt hi)]
      by_cases same : j = i
      · subst j
        simp [Array.getElem?_eq_getElem hi, eq]
      · exact and_congr_left' (by omega)

@[expose] def insert (ns : Array ArenaNode24) (n : ArenaNode24) : Array ArenaNode24 × CamHandle :=
  match find ns n ns.size with
  | some i => (ns, CamHandle.ofNat i)
  | none => (ns.push n, CamHandle.ofNat ns.size)

private theorem insert_eq (A : HomoiconicArena) (valid : A.Valid) (n : ArenaNode24) :
    let (B, h) := A.internNode24 n
    (B.nodes, h) = insert A.nodes n ∧ B.nodes.size ≤ A.nodes.size + 1 := by
  unfold internNode24 insert
  dsimp only
  rw [find_eq A valid n _ (Nat.le_refl _)]
  cases find A.nodes n A.nodes.size <;> simp

mutual
  @[expose] def intern (ns : Array ArenaNode24) : ABT → Array ArenaNode24 × CamHandle
    | .bvar i => insert ns (.bvar i false)
    | .node op ts =>
      let (ns', refs) := internKids ns ts
      insert ns' (.opNode (.kernel op) refs)

  @[expose] def internKids (ns : Array ArenaNode24) :
      {ks : List Nat} → ScopedKids ks → Array ArenaNode24 × List (Nat × Nat)
    | _, .nil => (ns, [])
    | _, .cons k t ts =>
      let (mid, h) := intern ns t
      let (out, refs) := internKids mid ts
      (out, (k,h.toNat) :: refs)
end

mutual
  private theorem intern_eq (t : ABT) (A : HomoiconicArena) (valid : A.Valid)
      (cap : A.nodes.size + nodeCount t < 2147483648) :
      let (B, h) := A.internABTWith none t
      (B.nodes, h) = intern A.nodes t ∧ B.nodes.size ≤ A.nodes.size + nodeCount t := by
    cases t with
    | bvar i => exact insert_eq A valid (.bvar i false)
    | node op ts =>
      simp only [internABTWith, nodeCount, intern] at cap ⊢
      obtain ⟨vb, eq, size⟩ := kids_eq ts A valid (by omega)
      rw [← eq]
      refine ⟨(insert_eq _ vb _).1, ?_⟩
      exact Nat.le_trans (insert_eq _ vb _).2 (by omega)

  private theorem kids_eq {ks : List Nat} (ts : ScopedKids ks) (A : HomoiconicArena)
      (valid : A.Valid) (cap : A.nodes.size + kidsCount ts < 2147483648) :
      let (B, rs) := A.internKidsWith none ts
      B.Valid ∧ (B.nodes, rs) = internKids A.nodes ts ∧
        B.nodes.size ≤ A.nodes.size + kidsCount ts := by
    cases ts with
    | nil => exact ⟨valid, rfl, Nat.le_refl _⟩
    | cons k t ts =>
      simp only [internKidsWith, Option.map_none, kidsCount, internKids] at cap ⊢
      have room : A.nodes.size + nodeCount t < 2147483648 := by omega
      obtain ⟨eq, size⟩ := intern_eq t A valid room
      have vb : (A.internABTWith none t).1.Valid :=
        (uninternABT_internABT_roundtrip A valid t room).1
      obtain ⟨vc, eq', size'⟩ := kids_eq ts _ vb (by omega)
      refine ⟨vc, ?_, by omega⟩
      rw [← eq]
      dsimp only
      rw [← eq']
end

end NodeProjection

/-- Expose the checked interner's node projection by exact comparison alone. -/
theorem internABT_eq_nodes (t : ABT) :
    (empty.internABT? t).map (fun (a, h) => (a.nodes.toList, h.toNat)) =
      if nodeCount t < 2147483648 then
        let (ns, h) := NodeProjection.intern #[] t
        some (ns.toList, h.toNat)
      else none := by
  unfold internABT?
  have size : empty.nodes.size + nodeCount t = nodeCount t := Nat.zero_add _
  rw [size]
  split
  · rename_i cap
    rw [← show empty.nodes = #[] from rfl,
      ← (NodeProjection.intern_eq t empty empty_valid (by rw [size]; exact cap)).1]
    rfl
  · rfl

open Aurora.Target.Receiver

@[expose] def emitWordNodes (n : Nat) (claim : UInt64) (t : ABT) :
    Option (List (VOp UInt64)) := do
  let result := if nodeCount t < 2147483648 then
      let (ns, h) := NodeProjection.intern #[] t
      some (ns.toList, h.toNat)
    else none
  let (ns, root) ← result
  emitCheckedNodes n claim ns root

theorem emitWordNodes_eq (n : Nat) (claim : UInt64) (t : ABT) :
    (empty.internABT? t).bind (emitArenaVerifier n claim) = emitWordNodes n claim t := by
  unfold emitWordNodes
  dsimp only
  rw [← internABT_eq_nodes]
  cases empty.internABT? t <;> rfl

/-- Reduce arbitrary projected programs without computing the caches. -/
theorem emitWordVerifier_eq_nodes {Φ : List (Ty stdAlgSig × SecrecyLabel)} {s : SecrecyLabel}
    (meter : Nat) (t : Term stdAlgSig Φ [] 0 0 (.word 64) s) (claim : UInt64) :
    emitWordVerifier meter t claim =
      (projectWordTerm ((List.range Φ.length).map ABT.bvar) [] { meter } t).bind
        (fun pair => emitWordNodes Φ.length claim pair.1) := by
  unfold emitWordVerifier
  cases projectWordTerm ((List.range Φ.length).map ABT.bvar) [] { meter } t with
  | none => rfl
  | some p => exact emitWordNodes_eq _ _ p.1

/-- Compute the word-verifier instruction list in the kernel with caches erased. -/
theorem compileWordVerifier_eq_nodes {Φ : List (Ty stdAlgSig × SecrecyLabel)}
    (meter : Nat) (t : Term stdAlgSig Φ [] 0 0 (.word 64) .pub) (claim : UInt64) :
    compileWordVerifier meter t claim =
      if t.isIfcSafe && t.exactBindings && Φ.all (fun e => isWordInput e && e.2 == .pub) then
        (projectWordTerm ((List.range Φ.length).map ABT.bvar) [] { meter } t).bind
          (fun pair => emitWordNodes Φ.length claim pair.1)
      else none := by
  unfold compileWordVerifier internWordResult
  split
  · cases projectWordTerm ((List.range Φ.length).map ABT.bvar) [] { meter } t with
    | none => rfl
    | some p => exact emitWordNodes_eq _ _ p.1
  · rfl

set_option maxHeartbeats 30000 in
example (claim : UInt64) :
    let a := ABT.node (.Prim64 (.bin .add)) (.cons 0 (.bvar 0) (.cons 0 (.bvar 1) .nil))
    emitWordNodes 2 claim (.node (.Prim64 (.bin .mul)) (.cons 0 a (.cons 0 a .nil))) =
      some [.loadInput 0, .loadInput 1, .addWires 0 1, .mulWires 2 2,
        .loadConst claim, .subWires 3 4, .assertZero 5] := by
  rfl

end Aurora.Surface.Core
