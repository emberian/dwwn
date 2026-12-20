module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Surface.CamLower
public import Aurora.Core.ArenaDecoder.Graph

/-! # From source labels to the hardware secrecy bit

Prove cache agreement separately from source lowering. The graph proof works
for arbitrary valid arenas, including common subexpressions and root reuse.
-/

@[expose] public section
namespace Aurora.Surface.Core

open Aurora.Core Aurora.Core.Syntax Aurora.Core.ABT Aurora.Core.ArenaDecoder

mutual
  def treeHidden : UnfoldedNode24 → Bool
    | .bvar _ b => b
    | .opNode op ts _ b => b || op.hasHidHead || kidsHidden ts

  def kidsHidden : List (Nat × UnfoldedNode24) → Bool
    | [] => false
    | (_,t) :: ts => treeHidden t || kidsHidden ts
end

def camReadSummaries (A : HomoiconicArena) (refs : List (Nat × Nat)) :=
  refs.map fun (k, j) =>
    match A.summaries[j]? with
    | some s => (k, s)
    | none => (k, CamSummary64v2.ofBVar 0 false)

private theorem summaryAt {A : HomoiconicArena} (v : A.Valid)
    {i : Nat} {n : ArenaNode24} (hit : A.nodes[i]? = some n) :
    A.summaries[i]? = some (computeNodeSummaryV2 A.summaries n) := by
  obtain ⟨lt, rfl⟩ := Array.getElem?_eq_some_iff.mp hit
  exact v.summary i lt

mutual
  theorem graph_hidden {A : HomoiconicArena} (v : A.Valid) {i : Nat} {t : UnfoldedNode24}
      (g : GraphAt A i t) :
      (A.summaries[i]?).map CamSummary64v2.hasHid = some (treeHidden t) := by
    cases g with
    | bvar hit => rw [summaryAt v hit]; rfl
    | opNode hit kids =>
      rw [summaryAt v hit, Option.map_some, treeHidden, ← graphKids_hidden v kids]
      rfl

  private theorem graphKids_hidden {A : HomoiconicArena} (v : A.Valid) {i refs ts}
      (g : GraphKids A i refs ts) :
      (CamSummary64v2.foldChildrenV2 (camReadSummaries A refs)).2.1 = kidsHidden ts := by
    cases g with
    | nil => rfl
    | cons _ child tail =>
      obtain ⟨s,hs,he⟩ := Option.map_eq_some_iff.mp (graph_hidden v child)
      rw [kidsHidden, ← he, ← graphKids_hidden v tail]
      simp only [camReadSummaries, List.map_cons, hs, CamSummary64v2.foldChildrenV2]
end

/-- Source test. The label on an expression accounts for every live read,
because the only change of label in the expression grammar is weakening.
Both branches contribute regardless of the current machine state. -/
def camSecret {Φ D i j a s} : Term stdAlgSig Φ D i j a s → Bool
  | .ret .. | .parkCut .. => s == .hid
  | .letNeed (secA := l) _ _ _ _ k | .shiftCommit (secA := l) _ _ _ _ _ _ k
  | .letPair (secP := l) _ _ _ _ _ _ k | .bridgeCut (secB := l) _ _ _ _ _ _ _ _ k =>
    l == .hid || camSecret k
  | .letPhi _ rhs k => camSecret rhs || camSecret k
  | .squeezeChallenge _ _ _ k | .readReg _ _ _ k | .readPc _ _ k
  | .memLoad _ _ _ _ _ _ k | .memStore _ _ _ _ _ _ k | .specCapCheck _ _ _ _ k
  | .parCommit _ _ _ _ _ k => camSecret k
  | .gammaMux (secCond := l) _ _ x y | .caseSum (secP := l) _ _ _ _ _ _ x y =>
    l == .hid || camSecret x || camSecret y
  | .thetaLoop _ _ _ x k => s == .hid || camSecret x || camSecret k
  | .fillCut _ _ _ _ _ _ _ _ k => s == .hid || camSecret k

theorem internTermToCam_total {Φ D i j a s} {A : HomoiconicArena} (va : A.Valid)
    (t : Term stdAlgSig Φ D i j a s)
    (room : A.nodes.size + nodeCount24 (termCamTree t).val < 2147483648) :
    ∃ B h, internTermToCam A t = some (B,h) ∧ B.Valid ∧ A.Extends B ∧
      h.toNat < B.nodes.size ∧ GraphAt B h.toNat (termCamTree t).val :=
  (termCamTree t).intern_graph va room

theorem internTermToCam_flag {Φ D i j a s} {A B : HomoiconicArena} (va : A.Valid)
    {h : CamHandle} {t : Term stdAlgSig Φ D i j a s} (ok : internTermToCam A t = some (B,h)) :
    (B.summaries[h.toNat]?).map CamSummary64v2.hasHid = some (treeHidden (termCamTree t).val) := by
  obtain ⟨vb,_,lt,read⟩ := HomoiconicArena.internAnnotatedNode_roundtrip (termCamTree t).val va ok
  exact graph_hidden vb ((graphAt_iff vb lt _).mpr read)

private theorem mappedHidden (xs : List Tree) :
    kidsHidden ((xs.map (fun t => (0,t))).map (fun p => (p.1,p.2.val))) =
      xs.any (fun t => treeHidden t.val) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, kidsHidden, List.any_cons, ih]

private theorem conHidden (s : SecrecyLabel) (tag : Nat) (xs : List Tree) :
    treeHidden (CamField.con s tag xs).val =
      (s == .hid || xs.any (fun t => treeHidden t.val)) := by
  rw [CamField.con, Tree.node_val, treeHidden, mappedHidden, AuroraOp.hasHidHead, Bool.or_false]

/- Ordinary fields encode data, never visibility. This needs a proof for
nested expected plugs too, where the type chooses a dependent codec. -/
private def Clear (α : Type) [Wire α] : Prop :=
  ∀ x : α, treeHidden (pack x).val = false

private theorem clearProd {α β} [Wire α] [Wire β] (f : Clear α) (g : Clear β) :
    Clear (α × β) := by
  intro x
  change (false || false || (treeHidden (pack x.1).val || (treeHidden (pack x.2).val || false))) = _
  rw [f, g]; rfl

private theorem clearSum {α β} [Wire α] [Wire β] (f : Clear α) (g : Clear β) :
    Clear (Sum α β) := by
  intro x
  cases x with
  | inl x =>
    change (false || false || (treeHidden (pack x).val || false)) = _
    rw [f]; rfl
  | inr x =>
    change (false || false || (treeHidden (pack x).val || false)) = _
    rw [g]; rfl

private theorem clearOption {α} [Wire α] (f : Clear α) : Clear (Option α) := by
  intro x
  cases x with
  | none => rfl
  | some x => exact clearSum f (fun _ : Unit => rfl) (.inl x)

private theorem clearWords : Clear (List UInt64) := by
  intro xs
  change (false || false ||
    kidsHidden ((xs.map fun x => (0,pack x)).map fun p => (p.1,p.2.val))) = _
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, kidsHidden, show treeHidden (pack x).val = false from rfl,
      Bool.false_or] at *
    exact ih

private theorem clearScalar (r : stdAlgSig.Regime) : Clear (stdAlgSig.Carrier r) := by
  cases r <;> intro x <;> try rfl
  case intRing => cases x <;> rfl

private theorem clearPending {α β} [Wire α] [Wire β] (f : Clear α) (g : Clear β) :
    Clear (PendingCutVal α β) := by
  intro x
  have n : Clear Nat := fun _ => rfl
  have h : Clear CamHandle := fun _ => rfl
  exact clearProd n (clearProd n (clearProd f (clearProd n (clearProd (clearOption g)
    (clearProd (clearOption clearWords) (clearOption h))))))
      (x.slotIdx,x.gen,x.payload,x.demandTag,x.expectedPlug,x.demandWords,x.demandHandle)

private theorem clearDenote (a : Ty stdAlgSig) : @Clear a.denote (denoteWire a) := by
  induction a with
  | prod x y fx fy =>
    letI := denoteWire x
    letI := denoteWire y
    exact clearProd fx fy
  | sum x y fx fy =>
    letI := denoteWire x
    letI := denoteWire y
    exact clearSum fx fy
  | coCut x y fx fy =>
    letI := denoteWire x
    letI := denoteWire y
    exact clearPending fx fy
  | sharedNeed _ f => exact f
  | alg r => exact clearScalar r
  | downPos x f =>
    letI := denoteWire x
    intro c
    exact clearProd f (fun _ : Nat => rfl) (c.val,c.phase)
  | upNeg r =>
    intro c
    exact clearProd (clearScalar r) (fun _ : Nat => rfl) (c.val,c.deg)
  | _ => intro x; rfl

private theorem plug_clear (a : Ty stdAlgSig) (x : Option a.denote) :
    letI := denoteWire a
    treeHidden (pack x).val = false := by
  letI := denoteWire a
  exact clearOption (clearDenote a) x

private theorem words_clear (x : Option (List UInt64)) :
    treeHidden (pack x).val = false := clearOption clearWords x

private theorem scalar_clear (r : stdAlgSig.Regime) (x : stdAlgSig.Carrier r) :
    treeHidden (pack x).val = false := clearScalar r x

private theorem nat_clear (n : Nat) : treeHidden (pack n).val = false := rfl
private theorem regime_clear (r : stdAlgSig.Regime) : treeHidden (pack r).val = false := rfl
private theorem bv_clear {w} (x : BitVec w) : treeHidden (pack x).val = false := rfl
private theorem bool_clear (b : Bool) : treeHidden (pack b).val = false := rfl
private theorem cap_clear (x : CapVal) : treeHidden (pack x).val = false := clearDenote .cap x
private theorem bop_clear (op : BvBinOp) : treeHidden (pack op).val = false := rfl
private theorem aop_clear (op : AlgBinOp) : treeHidden (pack op).val = false := rfl
private theorem width_clear (w : ByteWidth) : treeHidden (pack w).val = false := rfl
private theorem rights_clear (x : UInt8) : treeHidden (pack x).val = false := rfl
private theorem grades_clear (x : FIPGrade × FIPGrade) :
    treeHidden (pack x).val = false := clearProd (fun _ => rfl) (fun _ => rfl) x

private theorem ty_clear (a : Ty stdAlgSig) : treeHidden (packTy a).val = false := by
  induction a <;>
    simp only [packTy, Tree.node_val, List.map_cons, List.map_nil, treeHidden, kidsHidden,
      AuroraOp.hasHidHead, nat_clear, regime_clear, Bool.false_or, *]

private theorem ty_pack_clear (a : Ty stdAlgSig) : treeHidden (pack a).val = false :=
  ty_clear a

private theorem camTy_clear (a : Ty stdAlgSig) : treeHidden (camTy a).val = false := by
  unfold camTy
  split
  · rfl
  · exact ty_clear _

theorem lowerCamExpr_hidden {Φ D a s} (φ δ : Nat → Nat) (e : Expr stdAlgSig Φ D a s) :
    treeHidden (lowerCamExpr φ δ e).val = (s == .hid) := by
  induction e with
  | @weakenSec _ _ l k le x ih =>
    cases l <;> cases k <;> first | contradiction | simp [lowerCamExpr, conHidden, ih]
  | litWord | bvBin =>
    rw [lowerCamExpr]
    split <;>
      simp only [conHidden, List.any_cons, List.any_nil, nat_clear, bv_clear, bop_clear,
        Tree.node_val, List.map_cons, List.map_nil, treeHidden, kidsHidden, AuroraOp.hasHidHead,
        Bool.or_false, Bool.false_or, Bool.or_self, *]
  | _ =>
    simp only [lowerCamExpr, conHidden, List.any_cons, List.any_nil, nat_clear, bv_clear,
      bool_clear, cap_clear, regime_clear, scalar_clear, aop_clear, ty_pack_clear,
      Tree.var_val, treeHidden, Bool.or_false, Bool.false_or, Bool.or_self, *]

private theorem camRegs_clear {Φ D} (φ δ : Nat → Nat) (writes : RegWriteBatch stdAlgSig Φ D) :
    ∀ tail, (camRegs φ δ tail writes).any (fun t => treeHidden t.val) =
      tail.any (fun t => treeHidden t.val) := by
  intro tail
  induction writes with
  | nil => rfl
  | cons _ _ _ _ ih =>
    rw [camRegs, List.any_cons, lowerCamExpr_hidden, ih]; rfl

private theorem camBatch_hidden {Φ D P} (φ δ : Nat → Nat) (writes : RegWriteBatch stdAlgSig Φ D)
    (pc : Option (Expr stdAlgSig Φ P .addr .pub)) (k : Tree) :
    treeHidden (camBatch φ δ writes pc k).val = treeHidden k.val := by
  simp only [camBatch, Tree.node_val, treeHidden, AuroraOp.hasHidHead, mappedHidden,
    camRegs_clear, Bool.false_or]
  cases pc <;> simp [lowerCamExpr_hidden]

theorem lowerCamTerm_hidden {Φ D i j a s} (φ δ : Nat → Nat) (t : Term stdAlgSig Φ D i j a s) :
    treeHidden (lowerCamTerm φ δ t).val = camSecret t := by
  induction t generalizing φ δ <;>
    simp only [lowerCamTerm, camSecret, conHidden, camTy_clear, camBatch_hidden, Tree.node_val,
      List.map_cons, List.map_nil, treeHidden, kidsHidden, AuroraOp.hasHidHead, List.any_cons,
      List.any_nil, lowerCamExpr_hidden, nat_clear, rights_clear, width_clear, grades_clear,
      ty_pack_clear, plug_clear, words_clear, show (SecrecyLabel.pub == .hid) = false from rfl,
      Bool.or_false, Bool.false_or, ← Bool.or_assoc, Bool.or_self, *]

theorem internTermToCam_hasHid_iff {Φ D i j a s} {A B : HomoiconicArena} (va : A.Valid)
    {h : CamHandle} {t : Term stdAlgSig Φ D i j a s} (ok : internTermToCam A t = some (B,h)) :
    (B.summaries[h.toNat]?).map CamSummary64v2.hasHid = some true ↔ camSecret t = true := by
  rw [internTermToCam_flag va ok, termCamTree, lowerCamTerm_hidden, Option.some.injEq]

theorem internTermToCam_secret_sets_hasHid {Φ D i j a s} {A B : HomoiconicArena} (va : A.Valid)
    {h : CamHandle} {t : Term stdAlgSig Φ D i j a s} (ok : internTermToCam A t = some (B,h))
    (secret : camSecret t = true) :
    ∃ sum, B.summaries[h.toNat]? = some sum ∧ sum.hasHid = true ∧
      (CamSummary64v2.ofWord64 sum.toWord64).hasHid = true := by
  obtain ⟨sum, hit, hid⟩ := Option.map_eq_some_iff.mp ((internTermToCam_hasHid_iff va ok).mpr secret)
  exact ⟨sum, hit, hid, (CamSummary64v2.ofWord64_toWord64_fields sum).2.1.trans hid⟩

/-- Exercise the actual bound leaf as well as the root bit. A marked cut
with an unmarked variable would pass a test of the header alone. -/
theorem hidden_need_leaf :
    let t : Term stdAlgSig [] [] 0 0 (.word 64) .hid :=
      .letNeed .lin (by decide) .nil (.litWord (sec := .hid) 42#64 .nil)
        (.ret (Nat.le_refl _) (.deltaVar (.here (by decide) rfl .nil)))
    ∃ B h j, internTermToCam .empty t = some (B,h) ∧ B.Valid ∧
      GraphAt B h.toNat (termCamTree t).val ∧
      GraphKids B h.toNat [(1,j)] [(1,.bvar 0 true)] ∧
      B.nodes[j]? = some (.bvar 0 true) := by
  intro t
  obtain ⟨B,h,ok,v,_,_,g⟩ :=
    internTermToCam_total HomoiconicArena.empty_valid t (by decide)
  have layout : GraphAt B h.toNat (.opNode (.kernel (.Cut .pos))
      [(0,.opNode (.kernel (.Shift .downNeed))
        [(0,.opNode (.kernel (.Prim64 (.lit 42))) [] 1 true)]),
       (0,.opNode (.kernel (.Data 3 0)) []),(1,.bvar 0 true)] 1 true) := g
  cases layout with
  | opNode _ kids =>
    cases kids with
    | cons _ _ rest =>
      cases rest with
      | cons _ _ edge =>
        cases edge with
        | cons earlier child tail =>
          cases tail
          cases child with
          | bvar hit =>
            exact ⟨B,h,_,ok,v,g,.cons earlier (.bvar hit) .nil,hit⟩

end Aurora.Surface.Core
end
