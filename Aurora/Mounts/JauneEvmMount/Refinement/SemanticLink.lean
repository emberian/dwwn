module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Mounts.JauneEvmMount.Refinement.ArithmeticTrace
public import Aurora.Mounts.JauneEvmMount.Refinement.SoundnessAndLink
public import Aurora.Link.SemanticType.Core

/-! Linking straight-line Cancun blocks with arbitrary 256-bit stack inputs. -/

set_option autoImplicit false
set_option maxRecDepth 4096

public section
namespace Aurora.Mounts.JauneEvmMount
open Aurora.Lift Aurora.Link Regions

namespace Arithmetic

private theorem reflects_next (s t : CancunState)
    (h : (jauneCancunStep s).mapState jauneCancunEnc = .next (jauneCancunEnc t)) :
    jauneCancunStep s = .next t := by
  cases he : jauneCancunStep s <;> rw [he] at h
  · injection h with hv
    exact congrArg IsaStepOutcome.next (congrArg
      (fun v : jauneCancunSig.Val => CancunState.mk v.mem.1 v.mem.2 v.pc.1) hv)
  all_goals contradiction

private theorem trace_cons (s t u : CancunState) (o : Obs) (tr : List Obs)
    (h : evalStepRegion (jauneCancunTableSem (decodeCancunAt s.world.code s.pc))
      (jauneCancunEnc s) = (.next (jauneCancunEnc t), o))
    (hr : runTracedSteps jauneCancunTable tr.length t = some (u, tr)) :
    runTracedSteps jauneCancunTable (o :: tr).length s = some (u, o :: tr) := by
  have hs := jauneCancun_table_sound_step s _ rfl
  rw [h] at hs
  have hn := reflects_next s t hs
  rw [List.length_cons, runTracedSteps]
  simp only [hn, hr]
  change some (u, (evalStepRegion (jauneCancunTableSem
    (decodeCancunAt s.world.code s.pc)) (jauneCancunEnc s)).2 :: tr) = _
  rw [h]

/-- One static derivation fixes the entire trace for every input stack of the
specified height. The final state changes only the stack, PC and gas. -/
theorem Block.run {code : List UInt8} {p q : Boundary} {f : Stack → Stack} {tr : List Obs}
    (h : Block code p q f tr) (w : CancunWorld) (hc : w.code = code)
    (len : w.stack.length = p.depth) :
    runTracedSteps jauneCancunTable tr.length (p.state w) =
      some (q.state {w with stack := f w.stack}, tr) ∧
    (f w.stack).length = q.depth ∧ AllObsClean tr = true := by
  induction h generalizing w with
  | nil => exact ⟨rfl, len, rfl⟩
  | @cons p m q f g o tr first _ ih =>
    obtain ⟨he, hl, ho⟩ := first.eval w len
    obtain ⟨hr, hend, clean⟩ := ih {w with stack := f w.stack} hc hl
    refine ⟨trace_cons (p.state w) (m.state {w with stack := f w.stack}) _ _ _ ?_ hr, hend, ?_⟩
    · rw [← hc] at he
      exact he
    · simp only [AllObsClean, List.all_cons, ho, Bool.true_and]; exact clean

/-- All non-stack fields are framed, even when the caller has exclusive
ownership. There are no named registers in the Cancun table. -/
@[expose] def callingConv : CallingConv jauneCancunSig where
  calleeSaved := []
  scratchZero := []
  frameRel := fun _ a b => ({ a.mem.1 with stack := [] } : CancunWorld) =
    ({ b.mem.1 with stack := [] } : CancunWorld)
  frameRel_refl := fun _ _ => rfl
  frameRel_trans := fun _ _ _ _ h₁ h₂ => h₁.trans h₂

abbrev StackRel := Stack → Stack → Prop

/-- The argument and result stacks are hidden. Code, depth and fuel are public.
The caller keeps its entire spatial frame. -/
@[expose] def contract (code : List UInt8) (p : Boundary) (ρ : StackRel) :
    SemTypeSpec jauneCancunSig.Val where
  fipGrade := .omega
  secrecy := .hid
  ViewRel := fun Δ a b =>
    Δ = .hole ∧ a.mem.1.code = code ∧ b.mem.1.code = code ∧
    a.mem.2 = p.gas ∧ b.mem.2 = p.gas ∧
    a.mem.1.stack.length = p.depth ∧ b.mem.1.stack.length = p.depth ∧
    ρ a.mem.1.stack b.mem.1.stack
  pub_agrees := by intro h; cases h
  closure_lock_sound := by rintro _ _ _ _ ⟨rfl, _⟩; rfl

/-- Relate exactly the results obtained by applying the block to related inputs. -/
@[expose] def image (depth : Nat) (f : Stack → Stack) (ρ : StackRel) : StackRel :=
  fun u v => ∃ x y : Stack, x.length = depth ∧ y.length = depth ∧ ρ x y ∧ f x = u ∧ f y = v

@[expose] def budget (tr : List Obs) : WcetBudget :=
  ⟨tr.length, totalObsAccesses tr, totalObsCommits tr⟩

end Arithmetic
open Arithmetic

theorem jauneCancunBlock_inhabits_semFn {code : List UInt8} {p q : Boundary}
    {f : Stack → Stack} {tr : List Obs} (h : Block code p q f tr) (ρ : StackRel) :
    InhabitsSemFn jauneCancunTable callingConv (num p.pc) (num q.pc) True
      (contract code p ρ) (contract code q (image p.depth f ρ)) (budget tr) := by
  refine ⟨rfl, ?_⟩
  rintro ⟨w, g, pc⟩ ⟨v, g', pc'⟩ Δ frame total _ split hpc hpc' rel _
  obtain ⟨hd, hw, hv, hg, hg', hl, hl', hρ⟩ := rel
  change g = p.gas at hg
  change g' = p.gas at hg'
  have ha : pc = p.pc := congrArg Prod.fst hpc
  have hb : pc' = p.pc := congrArg Prod.fst hpc'
  subst g g' pc pc'
  obtain ⟨hr, len, clean⟩ := h.run w hw hl
  obtain ⟨hr', len', _⟩ := h.run v hv hl'
  exact ⟨tr.length, q.state {w with stack := f w.stack}, q.state {v with stack := f v.stack},
    tr, Δ, total, hr, hr', Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, clean,
    rfl, rfl, split, rfl, rfl, ⟨hd, hw, hv, rfl, rfl, len, len',
      w.stack, v.stack, hl, hl', hρ, rfl, rfl⟩, (fun r => nomatch r), (fun r => nomatch r)⟩

/-- The full result relation of the first block is the input to the second. -/
theorem jauneCancunBlocks_link {code : List UInt8} {p m q : Boundary}
    {f g : Stack → Stack} {ts us : List Obs}
    (h : Block code p m f ts) (k : Block code m q g us) (ρ : StackRel) :
    InhabitsSemFn jauneCancunTable callingConv (num p.pc) (num q.pc) True
      (contract code p ρ) (contract code q (image m.depth g (image p.depth f ρ)))
      ((budget ts).add (budget us)) :=
  sem_link_seq _ _ _ (num m.pc) _ _ _ (contract code m (image p.depth f ρ)) _ _ _
    (jauneCancunBlock_inhabits_semFn h ρ)
    (jauneCancunBlock_inhabits_semFn k (image p.depth f ρ))

namespace Arithmetic

/-- Two linked blocks consume three independently chosen input words.
The cut between ADD and MUL retains the intermediate sum. -/
theorem addMul_link (ρ : StackRel) :
    InhabitsSemFn jauneCancunTable callingConv (num 0) (num 2) True
      (contract [0x01, 0x02] ⟨0, 8, 3⟩ ρ)
      (contract [0x01, 0x02] ⟨2, 0, 1⟩ (image 2 (onTwo .mul) (image 3 (onTwo .add) ρ)))
      ⟨2, 6, 2⟩ := by
  have h : Block [0x01, 0x02] ⟨0, 8, 3⟩ ⟨1, 5, 2⟩ (id ∘ onTwo .add)
      [observation 0 3 [0,1] 1 1] :=
    .cons (.binary (n := 1) .add rfl (by decide)) (.nil _)
  have k : Block [0x01, 0x02] ⟨1, 5, 2⟩ ⟨2, 0, 1⟩ (id ∘ onTwo .mul)
      [observation 1 5 [0,1] 1 1] :=
    .cons (.binary (n := 0) .mul rfl (by decide)) (.nil _)
  exact jauneCancunBlocks_link h k ρ

/-- In particular the input spec permits every pair of three-word stacks. -/
theorem addMul_inputs (a b c x y z : EvmWord) :
    let code : List UInt8 := [0x01, 0x02]
    let w := (startFrame code [] 8 (fun _ => 0) (fun _ => 0)).world
    let input := fun (stk : Stack) => jauneCancunEnc ⟨{w with stack := stk}, 8, 0⟩
    (contract code ⟨0, 8, 3⟩ (fun _ _ => True)).ViewRel .hole
      (input [a,b,c]) (input [x,y,z]) := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩

end Arithmetic
end Aurora.Mounts.JauneEvmMount
