module

public import Aurora.Core.SpatialPad
public import Aurora.Core.SpatialWP

/-! Frame-preserving updates to physical cells and linear resources. -/
public section
namespace Aurora.Core.Spatial
open Syntax Umem

@[expose] def Evolves (s t : MachineState) (w w' : UmemView) : Prop :=
  ∀ f z, viewOp w f = some z → concreteUmemHeapModel.realizes s z →
    ∃ z', viewOp w' f = some z' ∧ concreteUmemHeapModel.realizes t z' ∧
      concreteUmemHeapModel.intact f s t

@[expose] def storeOwn (sp : Nat) (a value : BitVec 64) (w : UmemView) : UmemView :=
  match focus (wordPath sp a) w with
  | .exclLeaf (.anchoredCell _) => replaceLeaf (wordPath sp a) (.anchoredCell (bytesLE value)) w
  | _ => w

theorem store_evolves {s t : MachineState} {w : UmemView} {sp : Nat}
    {a : BitVec 64} {width : ByteWidth} {pc val : SecrecyLabel}
    (hw : CanWrite w sp a width pc val)
    (hm : ∀ i b, (i = sp ∧ b = a) ∨ t.mem i b = s.mem i b)
    (hg : t.regs = s.regs) (hn : t.blindNonce = s.blindNonce) :
    Evolves s t w (storeOwn sp a (t.mem sp a) w) := by
  intro f z split hr
  unfold storeOwn
  rcases hw.2 with mutable | ⟨d,exactCell⟩
  · rw [mutable]
    exact ⟨z,split,mutable_update mutable split hr hm hg hn⟩
  · rw [exactCell]
    obtain ⟨hole,total⟩ := exclusive_focus split exactCell
    refine ⟨_,replace_split split exactCell,?_,word_intact hole hm hg⟩
    apply replace_models total _ (.exactWord sp a ((alignedWord_iff _).mp hw.1.1))
    intro p other
    refine (hr p).transfer hg ?_ (Nat.le_of_eq hn.symm) (fun n _ h => by rw [hn]; exact h)
    intro i b eq
    rcases hm i b with ⟨rfl,rfl⟩ | e
    · exact absurd eq other
    · exact e

@[expose] def beforeSlot (park : Bool) (i g : Nat) : ExclKind :=
  if park then .soonSlot i g else .parkedSlot i g

@[expose] def afterSlot (park : Bool) (i g : Nat) : ExclKind :=
  if park then .parkedSlot i g else .inFlightLease i g

private theorem move_model {s : MachineState} {p : NibPath} {i g : Nat} (park : Bool)
    (h : Models s p (.exclLeaf (beforeSlot park i g))) :
    Models s p (.exclLeaf (afterSlot park i g)) := by
  cases park
  · change Models s p (.exclLeaf (.parkedSlot i g)) at h
    cases h with
    | parked _ _ hg hl => exact .dma _ _ hg (.inl hl)
  · change Models s p (.exclLeaf (.soonSlot i g)) at h
    cases h with
    | soon _ _ hg hl => exact .parked _ _ hg hl

theorem slot_evolves {w : UmemView} {i g : Nat} (s : MachineState) (park : Bool)
    (h : focus (slotPath i) w = .exclLeaf (beforeSlot park i g)) :
    Evolves s s w (replaceLeaf (slotPath i) (afterSlot park i g) w) := by
  intro f z split hr
  have e := (exclusive_focus split h).2
  have m := hr (slotPath i)
  rw [e] at m
  exact ⟨_, replace_split split h, replace_models e _ (move_model park m) (fun p _ => hr p),
    concrete_intact_refl _ _⟩

theorem unchanged_heap {s t : MachineState} (w : UmemView)
    (hm : t.mem = s.mem) (hg : t.regs = s.regs) (hn : t.blindNonce = s.blindNonce) :
    Evolves s t w w := by
  intro f z split hr
  refine ⟨z,split,?_,fun _ _ _ => by rw [hm],fun _ _ => by rw [hg]; exact ⟨rfl,rfl⟩⟩
  exact fun p => (hr p).transfer hg (fun _ _ _ => by rw [hm]) (Nat.le_of_eq hn.symm)
    (fun _ _ h => by rw [hn]; exact h)

end Aurora.Core.Spatial
