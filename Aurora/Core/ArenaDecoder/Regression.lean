module
public import Aurora.Core.ArenaDecoder
public import Aurora.Core.ArenaDecoder.Examples
import all Aurora.Core.ABTAndCAM.Kernel
import all Aurora.Core.ABTAndCAM.Operators
import all Aurora.Core.ABTAndCAM.Codec
import all Aurora.Core.Syntax
import all Aurora.Core.ModesAndGrades

/-! # Acceptance and refusal on resident, cache-valid roots -/

public section
namespace Aurora.Core.ArenaDecoder
open Aurora.Core.ABT Aurora.Core.Syntax

/-- A different context, phase, label or expected result cannot reinterpret
even a closed literal. In particular the packed free-depth cache alone
cannot witness closure in this format. Φ and Δ have independent indices. -/
theorem different_scope {Sig : AlgSig} [Wire Sig.Regime] [∀ r, Wire (Sig.Carrier r)]
    {a : HomoiconicArena} {h : RefIn a}
    {j j' : Scope Sig} {t : Body j} (rep : Rep a h j t) (ne : j ≠ j') :
    (arenaDecoder Sig).read a h j' = none := by
  have miss : sameTree (pack j).val (pack j').val = false := by
    apply Bool.eq_false_iff.mpr
    exact fun eq => ne (Wire.pack_injective ((sameTree_iff _ _).mp eq))
  change read a h j' = none
  have v : a.Valid := by obtain ⟨v,_⟩ := rep; exact v
  rw [read, readDagBounded_full v h.isLt, rep.unfold]
  simp only [quoteTree, frame, Tree.node_val, List.map_cons, List.map_nil, Option.bind_some,
    readTree, candidate, miss, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
    Option.bind_none, ite_self]

namespace Examples
open ExprField (con)

@[expose] def Accepted (j : Scope stdAlgSig) (t : Body j) : Prop :=
  ∃ a, ∃ h : RefIn a, quoteBody j t .empty = some (a,h.val) ∧
    a.Valid ∧ Rep a h j t ∧ stdArenaDecoder.read a h j = some t

theorem accepted {j : Scope stdAlgSig} {t : Body j}
    (ok : Admit j t) (cap : Fits .empty j t) : Accepted j t := by
  obtain ⟨a,h,hit,v,_,rep⟩ := quoteBody_total j t .empty HomoiconicArena.empty_valid cap
  exact ⟨a,h,hit,v,rep,(read_iff _ _ _ _).mpr ⟨rep,ok⟩⟩

theorem open_commit_read : Accepted commitScope (commit .localProver 17) :=
  accepted (commit_admit _ _) (by unfold Fits; decide +kernel)

theorem read_add_read : Accepted publicWord readAdd :=
  accepted readAdd_admit (by unfold Fits; decide +kernel)

theorem public_load_read : Accepted publicWord load :=
  accepted load_admit (by unfold Fits; decide +kernel)

theorem hidden_choice_read : Accepted (choiceScope .hid) (choose .hid) :=
  accepted choose_hidden_admit (by unfold Fits; decide +kernel)

theorem swapTicket_read : Accepted swapScope swapTicket :=
  accepted swapTicket_admit (by unfold Fits; decide +kernel)

theorem two_binder_fill_read : Accepted (fillScope .linExact) fill :=
  accepted fill_admit (by unfold Fits; decide +kernel)

theorem bridge_squeeze_read : Accepted bridgeScope bridgeSqueeze :=
  accepted bridgeSqueeze_admit (by unfold Fits; decide +kernel)

theorem demand_match_and_trap_read : Accepted pairScope (parkFill true) ∧
    Accepted pairScope (parkFill false) :=
  ⟨accepted (parkFill_admit true) (by unfold Fits; decide +kernel),
   accepted (parkFill_admit false) (by unfold Fits; decide +kernel)⟩

/-- Mutated trees are actually interned. The refusal cannot be attributed
to stale summary arrays, invalid digests, forward edges, or a bad handle. -/
@[expose] def Rejected (j : Scope stdAlgSig) (x : Tree) : Prop :=
  ∃ a, ∃ h : RefIn a, a.Valid ∧ GraphAt a h.val x.val ∧ stdArenaDecoder.read a h j = none

theorem rejected {j : Scope stdAlgSig} {x : Tree}
    (bad : readTree j x.val = none) (room : nodeCount24 x.val < 2147483648) :
    Rejected j x := by
  obtain ⟨a,h,_,v,_,lt,g⟩ := x.intern_graph HomoiconicArena.empty_valid
    (by change 0 + _ < _; rw [Nat.zero_add]; exact room)
  refine ⟨a,⟨h.toNat,lt⟩,v,g,?_⟩
  change read a ⟨h.toNat,lt⟩ j = none
  simp only [read, readDagBounded_full v lt, (graphAt_iff v lt _).mp g, Option.bind_some, bad, ite_self]

theorem not_admitted {j : Scope stdAlgSig} {t : Body j} (bad : ¬ Admit j t)
    (room : nodeCount24 (quoteTree j t).val < 2147483648) : Rejected j (quoteTree j t) := by
  refine rejected ?_ room
  rw [readTree, candidate_quoteTree, Option.bind_some]
  simp only [Bool.and_eq_true, checkAdmit_iff, bad, and_false, ↓reduceIte]

theorem gamma_public_refused : Rejected (choiceScope .pub) (quoteTree _ (choose .pub)) :=
  not_admitted choose_public_rejected (by decide +kernel)

theorem uniq_refused : Rejected (fillScope .uniq)
    (quoteTree (fillScope .uniq) (fillAt [] .uniq rfl true)) :=
  not_admitted fill_uniq_rejected (by decide +kernel)

theorem omega_refused : Rejected (fillScope .omega)
    (quoteTree (fillScope .omega) (fillAt [] .omega rfl true)) :=
  not_admitted fill_omega_rejected (by decide +kernel)

theorem skipped_phase_refused : Rejected jumpScope (quoteTree _ doubleJump) :=
  not_admitted doubleJump_rejected (by decide +kernel)

/-- Preserve both hidden injections and their payloads. Only the visibility
on the positive eliminator varies. The same variable leaf is shared across
three scopes, each checked at the type determined by its parent. -/
@[expose] def swapWithMark (mark : Bool) : Tree :=
  let a : Ty stdAlgSig := .coCut (.word 64) .bool
  let erased : BindEntry stdAlgSig := ⟨.sum a .bool,.zero,.hid⟩
  let slot := con .hid 47 [Tree.var 0 true]
  let arm n := con .hid 100 [con .hid n [slot]]
  frame 1 swapScope (con .hid 117
    [pack (a,Ty.bool (Sig := stdAlgSig),SecrecyLabel.hid,FIPGrade.linExact,FIPGrade.lin),
     pack (swapScope.delta,[erased]), Tree.node (.kernel (.ElimPos .pos [1,1]))
       [(0,slot),(1,pack swapScope.result),(1,arm 58),(1,arm 57)] (hidden := mark)])

theorem unchanged_sum : swapWithMark true = quoteTree swapScope swapTicket := rfl

theorem wrong_sum_mark_refused : Rejected swapScope (swapWithMark false) :=
  rejected (by rfl) (by decide +kernel)

/-- Vary just the machine operator. Leave the independently declared
custody, visibility, grade and open continuation unchanged. -/
@[expose] def commitWithHead (holder : CommitHolder) (tag : UInt64) : Tree :=
  let a : Ty stdAlgSig := .word 64
  let x : Expr stdAlgSig commitScope.phi [] a .pub := .phiVar (.here rfl) .nil
  let k : Term stdAlgSig commitScope.phi [⟨.downPos a,.lin,.pub⟩] 3 3 a .pub :=
    .ret (Nat.le_refl _) (.readCommitted (.deltaVar (.here rfl rfl .nil)))
  frame 1 commitScope (con .pub 104
    [pack (a,SecrecyLabel.pub,CommitHolder.localProver,(17 : UInt64),FIPGrade.lin),
     packSplit (Sig := stdAlgSig) .nil, Tree.node (.shiftCommit (holderByte holder) tag false)
       [(0,pack x),(1,packTerm k)]])

theorem unchanged_commit : commitWithHead .localProver 17 =
    quoteTree commitScope (commit .localProver 17) := rfl

theorem wrong_holder_refused : Rejected commitScope (commitWithHead .offlineDA 17) :=
  rejected (by rfl) (by decide +kernel)

theorem wrong_tag_refused : Rejected commitScope (commitWithHead .localProver 18) :=
  rejected (by rfl) (by decide +kernel)

theorem wrong_version_refused : Rejected publicWord (frame 2 publicWord (packTerm load)) :=
  rejected (by rfl) (by decide +kernel)

/-- Fill's two names must refer to different slots in the specified order.
The split for a word in slot zero cannot justify a Boolean read in slot one. -/
@[expose] def fillWithIndices (i j : Nat) : Tree :=
  let a : Ty stdAlgSig := .word 64
  let c : Ty stdAlgSig := .bool
  let entry (b : Ty stdAlgSig) (g : FIPGrade) : BindEntry stdAlgSig := ⟨b,g,.pub⟩
  let erased := entry ticket .zero
  let l := [entry a .linExact,entry c .zero,erased]
  let r := [entry a .zero,entry c .linExact,erased]
  let pair := con .pub 56 [pack (l,r),con .pub 47 [Tree.var i],con .pub 47 [Tree.var j]]
  frame 1 (fillScope .linExact) (con .pub 116
    [pack (a,c,FIPGrade.linExact,FIPGrade.linExact),
     pack ([entry ticket .lin],[erased]), pack ([erased],[erased]),
     Tree.node (.coSubCut 0 0 0 true)
       [(0,con .pub 47 [Tree.var 0]),(0,con .pub 41 [pack true]),(2,con .pub 100 [pair])]])

theorem unchanged_fill : fillWithIndices 0 1 = quoteTree (fillScope .linExact) fill := rfl

theorem swapped_fill_refused : Rejected (fillScope .linExact) (fillWithIndices 1 0) :=
  rejected (by rfl) (by decide +kernel)

/-- The intrinsic store now requires a public word. Inject a hidden
variable at the wire level and follow the store by a public load from the
same address. The variable itself also fails when its mark is forged. -/
@[expose] def hiddenStore (mark : Bool) : Tree :=
  let j : Scope stdAlgSig := {publicWord with phi := [(.word 64,.hid)]}
  let addr : Expr stdAlgSig j.phi [] .addr .pub := .litAddr 9#64 .nil
  let secret := con .pub 46 [Tree.var 0 mark]
  frame 1 j (con .pub 109 [pack ((4 : Nat),ByteWidth.b8),packSplit (Sig := stdAlgSig) .nil,packSplit (Sig := stdAlgSig) .nil,
    pack addr,secret,packTerm load])

theorem hidden_store_load_refused (mark : Bool) :
    Rejected {publicWord with phi := [(.word 64,.hid)]} (hiddenStore mark) := by
  cases mark <;> exact rejected (by rfl) (by decide +kernel)

end Examples
end Aurora.Core.ArenaDecoder
end
