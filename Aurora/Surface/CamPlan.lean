module
public import Aurora.Core.Syntax

/-! # Preservation of word plans under collision-resolved interning

The checker processes the whole arena in order and requires the last slot to
be closed. A child can reuse an earlier slot, so neither the size change nor
the last handle is fixed by the tree shape. We preserve old plans, check every
new slot, and bound the extended arena by the greater of the old size and the
root index plus one. On an empty base this proves the root is the last slot.
-/

public section
namespace Aurora.Surface.Core.CamPlan

open Aurora.Core.ABT Aurora.Core.Syntax
open HomoiconicArena

def Keeps (xs ys : Array ArenaSlot) : Prop :=
  ∀ ⦃i : Nat⦄ ⦃s⦄, xs[i]? = some s → ys[i]? = some s

theorem Keeps.trans {xs ys zs : Array ArenaSlot} (x : Keeps xs ys) (y : Keeps ys zs) :
    Keeps xs zs := fun _ _ eq => y (x eq)

theorem Keeps.push (xs : Array ArenaSlot) (s : ArenaSlot) : Keeps xs (xs.push s) := by
  intro i t eq
  rw [Array.getElem?_push, ite_eq_right (Nat.ne_of_lt (Array.getElem?_eq_some_iff.mp eq).choose), eq]

theorem register_kept :
    Keeps #[.word (.reg 3)] #[.word (.reg 3), .wordTy] :=
  Keeps.push #[.word (.reg 3)] .wordTy

/-- Once a node has been checked, extending the slot array cannot change its plan. -/
structure Checked (A : HomoiconicArena) (xs : Array ArenaSlot) : Prop where
  valid : A.Valid
  size : xs.size = A.nodes.size
  loop : checkHomoiconicArenaLoop A A.nodes.size = some xs
  stable : ∀ ⦃i : Nat⦄ ⦃n⦄, A.nodes[i]? = some n → ∀ ⦃ys⦄, Keeps xs ys →
    elaborateNodeStep ys n = xs[i]?

theorem checked_empty : Checked empty #[] := by
  refine ⟨empty_valid, rfl, rfl, ?_⟩
  intro i n eq
  simp [empty] at eq

private theorem loop_prefix (A B : HomoiconicArena) (m : Nat)
    (agree : ∀ i < m, B.nodes[i]? = A.nodes[i]?) :
    checkHomoiconicArenaLoop B m = checkHomoiconicArenaLoop A m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [checkHomoiconicArenaLoop, checkHomoiconicArenaLoop, agree m (Nat.lt_succ_self _),
      ih (fun i lt => agree i (Nat.lt_succ_of_lt lt))]

private theorem Checked.push {A B : HomoiconicArena} {xs : Array ArenaSlot}
    {n : ArenaNode24} {s : ArenaSlot} (ok : Checked A xs) (vb : B.Valid)
    (eq : B.nodes = A.nodes.push n)
    (step : ∀ ⦃ys⦄, Keeps xs ys → elaborateNodeStep ys n = some s) :
    Checked B (xs.push s) := by
  refine ⟨vb, by rw [eq, Array.size_push, Array.size_push, ok.size], ?_, ?_⟩
  · have prev := loop_prefix A B A.nodes.size fun i hi => by
      rw [eq, Array.getElem?_push, ite_eq_right (Nat.ne_of_lt hi)]
    rw [eq, Array.size_push, checkHomoiconicArenaLoop, prev, ok.loop, eq,
      Array.getElem?_push_size]
    have eval := step (ys := xs) (fun _ _ e => e)
    simp only [Bind.bind, Option.bind_some, eval, Pure.pure]
  · intro i node loc ys keep
    rw [eq, Array.getElem?_push] at loc
    rw [Array.getElem?_push, ok.size]
    split at loc
    · rename_i same
      rw [ite_eq_left same, ← Option.some.inj loc]
      exact step ((Keeps.push _ _).trans keep)
    · rename_i diff
      rw [ite_eq_right diff]
      exact ok.stable loc ((Keeps.push _ _).trans keep)

def Advances (A : HomoiconicArena) (xs : Array ArenaSlot)
    (B : HomoiconicArena) (h : CamHandle) (s : ArenaSlot) : Prop :=
  ∃ ys, Checked B ys ∧ Keeps xs ys ∧ ys[h.toNat]? = some s ∧
    B.nodes.size ≤ max A.nodes.size (h.toNat + 1)

private theorem insert {A B : HomoiconicArena} {xs : Array ArenaSlot} {h : CamHandle}
    {n : ArenaNode24} {s : ArenaSlot} (ok : Checked A xs)
    (ins : A.internNode24? n = some (B,h))
    (step : ∀ ⦃ys⦄, Keeps xs ys → elaborateNodeStep ys n = some s) :
    Advances A xs B h s ∧ ScopedBelow h.toNat n := by
  obtain ⟨⟨sc,cap⟩,eq⟩ := (internNode24?_spec _ _ _).mp ins
  have spec := internNode24_spec A ok.valid n sc cap
  rw [eq] at spec
  obtain ⟨vb,lt,loc,_⟩ := spec
  refine ⟨?_, ?_⟩
  · unfold internNode24 at eq
    dsimp only at eq
    split at eq
    · obtain ⟨rfl, _⟩ := Prod.mk.inj eq
      have same : Keeps xs xs := fun _ _ e => e
      exact ⟨xs,ok,same,(ok.stable loc same).symm.trans (step same),Nat.le_max_left _ _⟩
    · have hn : B.nodes = A.nodes.push n :=
        congrArg HomoiconicArena.nodes (Prod.mk.inj eq).1.symm
      have hh : h.toNat = A.nodes.size := by
        rw [← (Prod.mk.inj eq).2]
        unfold CamHandle.toNat CamHandle.ofNat
        rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      exact ⟨xs.push s, ok.push vb hn step, Keeps.push _ _,
        by rw [hh, ← ok.size, Array.getElem?_push_size],
        by rw [hn, Array.size_push, hh]; exact Nat.le_max_right _ _⟩
  · have scope := vb.scopes h.toNat lt
    rw [Array.getElem?_eq_getElem lt] at loc
    exact Option.some.inj loc ▸ scope

/-- A property of the annotated input to the real interner. It quantifies over
arbitrary already checked bases, including one containing the entire tree. -/
def Realizes (t : UnfoldedNode24) (s : ArenaSlot) : Prop :=
  ∀ ⦃A xs B h⦄, Checked A xs → A.internAnnotatedNode t = some (B,h) → Advances A xs B h s

theorem ref (i : Nat) : Realizes (.bvar i) (.word (.ref i)) :=
  fun _ _ _ _ ok ins => (insert ok ins (fun _ _ => rfl)).1

theorem literal (w : UInt64) :
    Realizes (.opNode (.kernel (.Prim64 (.lit w))) []) (.word (.literal w.toBitVec)) :=
  fun _ _ _ _ ok ins => (insert ok ins (fun _ _ => rfl)).1

theorem reg (r : Nat) : Realizes (.opNode (.readReg r) []) (.word (.reg r)) :=
  fun _ _ _ _ ok ins => (insert ok ins (fun _ _ => rfl)).1

theorem wordTy : Realizes (.opNode (.kernel (.Data 3 0)) []) .wordTy :=
  fun _ _ _ _ ok ins => (insert ok ins (fun _ _ => rfl)).1

private theorem child {xs : Array ArenaSlot} {i : Nat} {p : ArenaPlan}
    (eq : xs[i]? = some (.word p)) : arenaChild xs i = some p := by
  rw [arenaChild, eq]
  rfl

theorem need {a : UnfoldedNode24} {p : ArenaPlan} (l : Realizes a (.word p)) :
    Realizes (.opNode (.kernel (.Shift .downNeed)) [(0,a)]) (.word (.letVal p (.ref 0))) := by
  intro A xs B h ok ins
  simp only [internAnnotatedNode, internAnnotatedKids, Option.bind_eq_some_iff,
    Option.map_eq_some_iff, Option.some.injEq] at ins
  obtain ⟨_, ⟨⟨D,i⟩, ai, _, rfl, rfl⟩, top⟩ := ins
  dsimp only at top
  obtain ⟨ds,cd,xd,hi,di⟩ := l ok ai
  have step (ys : Array ArenaSlot) (keep : Keeps ds ys) :
      elaborateNodeStep ys (.opNode (.kernel (.Shift .downNeed)) [(0,i.toNat)]) =
        some (.word (.letVal p (.ref 0))) := by
    simp only [elaborateNodeStep, child (keep hi), wordTransport, guard, ↓reduceIte,
      Bind.bind, Option.bind_some, Pure.pure]
  obtain ⟨⟨ys,cy,dy,hy,byH⟩,sc⟩ := insert cd top (fun _ => step _)
  have ih : i.toNat < h.toNat := sc.2 (0,i.toNat) (by simp)
  exact ⟨ys,cy,xd.trans dy,hy,by omega⟩

theorem binary {a b : UnfoldedNode24} {p q : ArenaPlan}
    (op : BinPrim64) (l : Realizes a (.word p)) (r : Realizes b (.word q)) :
    Realizes (.opNode (.kernel (.Prim64 (.bin op))) [(0,a),(0,b)])
      (.word (.binary (binPrim64ToBvBinOp op) p q)) := by
  intro A xs B h ok ins
  simp only [internAnnotatedNode, internAnnotatedKids, Option.bind_eq_some_iff,
    Option.map_eq_some_iff, Option.some.injEq] at ins
  obtain ⟨_, ⟨⟨D,i⟩, ai, _, ⟨⟨E,j⟩, bj, _, rfl, rfl⟩, rfl⟩, top⟩ := ins
  dsimp only at top bj
  obtain ⟨ds,cd,xd,hi,di⟩ := l ok ai
  obtain ⟨es,ce,de,hj,ej⟩ := r cd bj
  have step (ys : Array ArenaSlot) (keep : Keeps es ys) :
      elaborateNodeStep ys (.opNode (.kernel (.Prim64 (.bin op))) [(0,i.toNat),(0,j.toNat)]) =
        some (.word (.binary (binPrim64ToBvBinOp op) p q)) := by
    simp only [elaborateNodeStep, child (keep (de hi)), child (keep hj), Bind.bind,
      Option.bind_some, Pure.pure]
  obtain ⟨⟨ys,cy,ey,hy,byH⟩,sc⟩ := insert ce top (fun _ => step _)
  have ih : i.toNat < h.toNat := sc.2 (0,i.toNat) (by simp)
  have jh : j.toNat < h.toNat := sc.2 (0,j.toNat) (by simp)
  exact ⟨ys,cy,xd.trans (de.trans ey),hy,by omega⟩

theorem bind {a b : UnfoldedNode24} {p q : ArenaPlan}
    (l : Realizes a (.word p)) (r : Realizes b (.word q)) :
    Realizes (.opNode (.kernel (.Cut .pos))
      [(0,a),(0,.opNode (.kernel (.Data 3 0)) []),(1,b)]) (.word (.letVal p q)) := by
  intro A xs B h ok ins
  rw [internAnnotatedNode] at ins
  simp only [internAnnotatedKids, Option.bind_eq_some_iff, Option.map_eq_some_iff,
    Option.some.injEq] at ins
  obtain ⟨_, ⟨⟨D,i⟩, ai, _, ⟨⟨F,k⟩, tk, _, ⟨⟨E,j⟩, bj, _, rfl, rfl⟩, rfl⟩, rfl⟩, top⟩ := ins
  dsimp only at top bj
  obtain ⟨ds,cd,xd,hi,di⟩ := l ok ai
  dsimp only at tk
  obtain ⟨fs,cf,df,hk,fk⟩ := wordTy cd tk
  obtain ⟨es,ce,fe,hj,ej⟩ := r cf bj
  have step (ys : Array ArenaSlot) (keep : Keeps es ys) :
      elaborateNodeStep ys (.opNode (.kernel (.Cut .pos))
        [(0,i.toNat),(0,k.toNat),(1,j.toNat)]) = some (.word (.letVal p q)) := by
    simp only [elaborateNodeStep, keep (fe hk), child (keep (fe (df hi))), child (keep hj),
      Bind.bind, Option.bind_some, Pure.pure]
  obtain ⟨⟨ys,cy,ey,hy,byH⟩,sc⟩ := insert ce top (fun _ => step _)
  have ih : i.toNat < h.toNat := sc.2 (0,i.toNat) (by simp)
  have kh : k.toNat < h.toNat := sc.2 (0,k.toNat) (by simp)
  have jh : j.toNat < h.toNat := sc.2 (1,j.toNat) (by simp)
  exact ⟨ys,cy,xd.trans (df.trans (fe.trans ey)),hy,by omega⟩

/-- Check success and state-transformer agreement, including the last-slot check. -/
theorem run {t : UnfoldedNode24} {p : ArenaPlan} {B : HomoiconicArena} {h : CamHandle}
    (real : Realizes t (.word p)) (ins : empty.internAnnotatedNode t = some (B,h))
    (closed : p.depth = 0) (σ : Fin p.depth → BitVec 64) (st : MachineState) :
    (∃ xs, checkHomoiconicArena B = some xs) ∧ evalArenaState st B h = some (p.run σ st) := by
  obtain ⟨xs,cx,_,atH,size⟩ := real checked_empty ins
  have lt := (Array.getElem?_eq_some_iff.mp atH).choose
  have last : xs.size - 1 = h.toNat := by
    change B.nodes.size ≤ max 0 (h.toNat + 1) at size
    have := cx.size
    omega
  have chk : checkHomoiconicArena B = some xs := by
    simp only [checkHomoiconicArena, cx.loop, Bind.bind, Option.bind_some,
      Array.back?_eq_getElem?, last, atH, closed, beq_self_eq_true, ↓reduceIte]
  refine ⟨⟨xs,chk⟩, ?_⟩
  have uniq (ρ : Fin p.depth → BitVec 64) : ρ = σ := by
    funext i
    have := i.isLt
    omega
  simp only [evalArenaState, chk, closedArenaSlot, atH, closed, ↓reduceDIte,
    Bind.bind, Option.bind_some, Pure.pure]
  exact congrArg (fun ρ => some (p.run ρ st)) (uniq _)

end Aurora.Surface.Core.CamPlan
end
