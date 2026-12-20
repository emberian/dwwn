module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Surface.VerifierBase
public import Aurora.Surface.WordEval
import Aurora.Meta.LinearFrame

/-!
# Semantic preservation of the word projection

Each projected wire denotes its source word, including words wrapped in committed
cells. Erased linear slots still occupy an index, but only a live slot can be read.
The store invariant tracks the most recent write to each *pair* of space and
address, and relates the remaining symbolic meter to the concrete meter.
-/

public section

namespace Aurora.Surface.Core

open Aurora.Core
open Aurora.Core.Syntax
open Aurora.Core.ABT
open Aurora.Target.Receiver

namespace WordProjection

variable {Φ : List (Ty stdAlgSig × SecrecyLabel)}
  {Δ L R : List (BindEntry stdAlgSig)}
  {a : Ty stdAlgSig} {s : SecrecyLabel}
  {φ : PhiEnv Φ} {δ : DeltaEnv Δ} {ps ds : List ABT} {inputs : List UInt64}

private def Represents : (ty : Ty stdAlgSig) → ty.denote → UInt64 → Prop
  | .word n, v, w => n = 64 ∧ HEq (show BitVec n from v) w.toBitVec
  | .downPos ty, c, w => Represents ty c.val w
  | _, _, _ => False

private theorem word_eq {v : (Ty.word (Sig := stdAlgSig) 64).denote} {w : UInt64}
    (h : Represents (.word 64) v w) : v = w.toBitVec := eq_of_heq h.2

private def PhiRep (inputs : List UInt64) (φ : PhiEnv Φ) (ps : List ABT) : Prop :=
  ∀ {ty sec} (v : PhiVar Φ ty sec) {e : ABT}, ps[phiIndex v]? = some e →
    Represents ty (lookupPhi φ v) (evalWordABT inputs e)

private theorem PhiRep.cons {v : a.denote} {e : ABT}
    (h : PhiRep inputs φ ps) (hv : Represents a v (evalWordABT inputs e)) :
    PhiRep inputs (.cons (ty := a) (sec := s) v φ) (e :: ps) := by
  intro ty sec var w hw
  cases var with
  | here =>
    cases hw
    exact hv
  | there u => exact h u hw

private theorem inputRep (hΦ : Φ.all isWordInput = true) (φ : PhiEnv Φ)
    (v : PhiVar Φ a s) :
    phiIndex v < Φ.length ∧
    Represents a (lookupPhi φ v) (vTapeGet u64RingModel (phiEnvWords φ) (phiIndex v)) := by
  induction v with
  | @here ty sec use rest _ =>
    cases φ with
    | cons x ys =>
      have ht := ((Bool.and_eq_true _ _).mp hΦ).1
      cases ty <;> simp only [isWordInput, Bool.false_eq_true] at ht
      rename_i n
      obtain rfl := beq_iff_eq.mp ht
      exact ⟨Nat.zero_lt_succ _, rfl, HEq.rfl⟩
  | there _ ih =>
    cases φ with
    | cons _ φ =>
      have h := ih ((Bool.and_eq_true _ _).mp hΦ).2 φ
      exact ⟨Nat.succ_lt_succ h.1, h.2⟩

private theorem inputWords (hΦ : Φ.all isWordInput = true) (φ : PhiEnv Φ) :
    PhiRep (phiEnvWords φ) φ ((List.range Φ.length).map ABT.bvar) := by
  intro ty sec v e he
  have h := inputRep hΦ φ v
  rw [List.getElem?_map, List.getElem?_range h.1] at he
  cases he
  exact h.2

private inductive DeltaRep (inputs : List UInt64) :
    {D : List (BindEntry stdAlgSig)} → DeltaEnv D → List ABT → Prop where
  | nil : DeltaRep inputs .nil []
  | cons {D : List (BindEntry stdAlgSig)} {env : DeltaEnv D} {tail : List ABT}
      {ty : Ty stdAlgSig} {g : FIPGrade} {sec : SecrecyLabel}
      {v : ty.denote} {e : ABT}
      (head : Represents ty v (evalWordABT inputs e)) (rest : DeltaRep inputs env tail) :
      DeltaRep inputs (.cons (mkEntryVal (ty := ty) (sec := sec) g v) env) (e :: tail)

private theorem DeltaRep.split (h : DeltaRep inputs δ ds) (sp : SplitCtx L R Δ) :
    DeltaRep inputs (splitDeltaEnv sp δ).1 ds ∧
    DeltaRep inputs (splitDeltaEnv sp δ).2 ds := by
  induction sp generalizing ds with
  | nil => cases h; exact ⟨.nil, .nil⟩
  | cons hn hs _ ih =>
    cases h with
    | cons hv tail =>
      simp only [splitDeltaEnv, Aurora.Meta.PolarizedMetatheory.split_mkEntry]
      exact ⟨.cons hv (ih tail).1, .cons hv (ih tail).2⟩

private theorem DeltaRep.lookup (h : DeltaRep inputs δ ds) (v : DeltaVar Δ a s)
    {e : ABT} (he : ds[deltaIndex v]? = some e) :
    Represents a (lookupDelta δ v) (evalWordABT inputs e) := by
  induction v generalizing ds with
  | @here ty g se su D hl _ _ =>
    cases h with
    | cons hv _ =>
      cases he
      cases g <;> first | exact hv | cases hl
  | there _ _ ih =>
    cases h with
    | cons _ tail => exact ih tail he

private theorem projectExpr {e : Expr stdAlgSig Φ Δ a s} {r : ABT}
    (hp : PhiRep inputs φ ps) (hd : DeltaRep inputs δ ds)
    (h : projectWordExpr ps ds e = some r) :
    Represents a (evalExpr φ δ e) (evalWordABT inputs r) := by
  induction e generalizing ps ds r with
  | @litWord _ w _ v _ =>
    change (if w == 64 then some (.node (.Prim64 (.lit (UInt64.ofNat v.toNat))) .nil)
      else none) = some r at h
    split at h
    · rename_i hw
      obtain rfl := beq_iff_eq.mp hw
      cases h
      exact ⟨rfl, heq_of_eq (BitVec.ofNat_toNat 64 v).symm⟩
    · contradiction
  | phiVar v _ => exact hp v h
  | deltaVar v => exact hd.lookup v h
  | weakenSec _ _ ih => exact ih hp hd h
  | readCommitted _ ih => exact ih hp hd h
  | @bvBin _ _ _ n _ op sp _ _ ihl ihr =>
    obtain ⟨l, hl, hrhs⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨q, hq, hb⟩ := Option.bind_eq_some_iff.mp hrhs
    have left := ihl hp (hd.split sp).1 hl
    have right := ihr hp (hd.split sp).2 hq
    have hn : n = 64 := left.1
    subst n
    simp only [evalExpr, word_eq left, word_eq right]
    cases op <;> cases hb <;> exact ⟨rfl, HEq.rfl⟩
  | _ => cases h

private theorem maskWord {w : ByteWidth} {v e : ABT} (h : maskStaticWord w v = some e) :
    w.maskWord64 (evalWordABT inputs v).toBitVec = (evalWordABT inputs e).toBitVec := by
  unfold maskStaticWord at h
  split at h <;> cases h <;> rfl

private structure StoreRep (inputs : List UInt64) (σ : WordStore) (st : MachineState) : Prop where
  meter : σ.meter ≤ st.meter
  mem : ∀ space key e, σ.writes.lookup (space, key) = some e →
    st.mem space key = (evalWordABT inputs e).toBitVec

private theorem StoreRep.write {σ : WordStore} {st : MachineState}
    (hs : StoreRep inputs σ st) (space : Nat) (key : BitVec 64) (e : ABT) :
    StoreRep inputs ⟨σ.meter - 1, ((space, key), e) :: σ.writes⟩
      { st with meter := st.meter - 1
                mem := fun b k => if b == space && k == key then
                  (evalWordABT inputs e).toBitVec else st.mem b k } := by
  refine ⟨Nat.sub_le_sub_right hs.meter 1, ?_⟩
  intro b k e' he
  rw [List.lookup_cons] at he
  change (match b == space && k == key with
    | true => some e
    | false => σ.writes.lookup (b, k)) = some e' at he
  dsimp only
  cases flag : (b == space && k == key) <;> rw [flag] at he
  · exact hs.mem b k e' he
  · cases he
    rfl

/-- A public input, its committed cell and a forwarded store can all be
represented by the same projected wire. The concrete meter has excess fuel. -/
private theorem sharedWire :
    let φ := PhiEnv.cons (ty := Ty.word (Sig := stdAlgSig) 64) (sec := .pub) 9#64 .nil
    let c : CommittedCell (BitVec 64) := { val := 9#64, phase := 1 }
    let δ := DeltaEnv.cons (mkEntryVal (ty := Ty.downPos (Sig := stdAlgSig) (.word 64))
      (sec := .pub) .lin c) .nil
    Represents (.downPos (.word 64)) c 9 ∧
    PhiRep [9] φ [.bvar 0] ∧ DeltaRep [9] δ [.bvar 0] ∧
    ∃ st, StoreRep [9] ⟨1, [((7, 12#64), .bvar 0)]⟩ st := by
  intro φ c δ
  have hc : Represents (.downPos (.word 64)) c 9 := ⟨rfl, HEq.rfl⟩
  refine ⟨hc, inputWords rfl φ, .cons hc .nil, ?_⟩
  let st : MachineState := {
    pc := 0, regs := fun _ => 0, mem := fun _ _ => 0,
    transcript := [], squeezeCursor := 0, meter := 4 }
  have hs : StoreRep [9] ⟨2, []⟩ st := ⟨by decide, by intros; contradiction⟩
  exact ⟨_, hs.write 7 12#64 (.bvar 0)⟩

private theorem guard_ok {p : Prop} [Decidable p] {v : Unit}
    (h : (guard p : Option Unit) = some v) : p := by
  unfold guard at h
  split at h
  · assumption
  · cases h

private theorem canDebit {σ : WordStore} {st : MachineState}
    (hs : StoreRep inputs σ st) (h : (σ.meter != 0) = true) :
    ¬ (st.meter == 0) = true := by
  intro hh
  have he := Nat.eq_zero_of_le_zero ((beq_iff_eq.mp hh) ▸ hs.meter : σ.meter ≤ 0)
  rw [he] at h
  contradiction

-- The first monadic bind is visible by definitional reduction. Generating
-- all equation lemmas for the indexed term matcher here is much more costly.
private theorem projectTerm {p q : Nat} {t : Term stdAlgSig Φ Δ p q a s}
    {r : ABT} {σ mid : WordStore} {st : MachineState}
    (hp : PhiRep inputs φ ps) (hd : DeltaRep inputs δ ds)
    (hs : StoreRep inputs σ st)
    (h : projectWordTerm ps ds σ t = some (r, mid)) :
    ∃ v st', (evalSem φ δ st t).1 = .ok v st' ∧
      Represents a v (evalWordABT inputs r) ∧ StoreRep inputs mid st' := by
  induction t generalizing ps ds r σ mid st with
  | ret _ e =>
    obtain ⟨w, hw, hret⟩ := Option.bind_eq_some_iff.mp h
    cases hret
    exact ⟨_, _, rfl, projectExpr hp hd hw, hs⟩
  | letNeed _ _ sp _ _ ih =>
    obtain ⟨w, hw, hb⟩ := Option.bind_eq_some_iff.mp h
    have hv := projectExpr hp (hd.split sp).1 hw
    rw [evalSem]
    exact ih hp (.cons hv (hd.split sp).2) hs hb
  | letPhi sp _ _ ihr ihb =>
    obtain ⟨⟨w, σ'⟩, hw, hb⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨v, st', he, hv, hs'⟩ := ihr hp (hd.split sp).1 hs hw
    simp only [evalSem, he]
    exact ihb (hp.cons hv) (hd.split sp).2 hs' hb
  | shiftCommit _ _ _ _ sp _ _ ih =>
    obtain ⟨w, hw, hb⟩ := Option.bind_eq_some_iff.mp h
    have hv := projectExpr hp (hd.split sp).1 hw
    rw [evalSem]
    simp only
    split <;> apply ih hp _ _ hb
    all_goals
      first
      | exact .cons hv (hd.split sp).2
      | exact ⟨hs.meter, hs.mem⟩
  | specCapCheck _ _ sp c _ ih =>
    as_aux_lemma =>
      cases c with
      | litCap _ _ =>
        obtain ⟨_, hc, hb⟩ := Option.bind_eq_some_iff.mp h
        have pass := guard_ok hc
        simp only [Bool.and_eq_true, beq_iff_eq] at pass
        simp only [evalSem, evalExpr, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, pass]
        exact ih hp (hd.split sp).2 hs hb
      | _ => cases h
  | memStore space width sp₁ sp₂ addr _ _ ih =>
    as_aux_lemma =>
      cases addr with
      | litAddr _ _ =>
        obtain ⟨_, hm, h'⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨w, hw, h''⟩ := Option.bind_eq_some_iff.mp h'
        obtain ⟨e, he, hb⟩ := Option.bind_eq_some_iff.mp h''
        have hv := word_eq (projectExpr hp ((hd.split sp₂).1.split sp₁).2 hw)
        simp only [evalSem, canDebit hs (guard_ok hm), evalExpr, hv, maskWord he]
        exact ih hp (hd.split sp₂).2 (hs.write space _ e) hb
      | _ => cases h
  | memLoad space width _ _ sp addr _ ih =>
    as_aux_lemma =>
      cases addr with
      | litAddr _ _ =>
        obtain ⟨_, hm, h'⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨w, hw, h''⟩ := Option.bind_eq_some_iff.mp h'
        obtain ⟨e, he, hb⟩ := Option.bind_eq_some_iff.mp h''
        have hv := hs.mem _ _ _ hw
        simp only [evalSem, canDebit hs (guard_ok hm), evalExpr, hv, maskWord he]
        exact ih (σ := {σ with meter := σ.meter - 1}) hp (.cons ⟨rfl, HEq.rfl⟩ (hd.split sp).2)
          ⟨Nat.sub_le_sub_right hs.meter 1, hs.mem⟩ hb
      | _ => cases h
  | _ => cases h

end WordProjection

open WordProjection

/-- Successful projection preserves the actual typed evaluator's returned word.
Excess initial meter is permitted. All public and auxiliary inputs are in Φ order. -/
theorem projectWordTerm_sound {Φ : List (Ty stdAlgSig × SecrecyLabel)}
    {meter : Nat} {s : SecrecyLabel} {t : Term stdAlgSig Φ [] 0 0 (.word 64) s}
    {result : ABT} {mid : WordStore}
    (hΦ : Φ.all isWordInput = true)
    (h : projectWordTerm ((List.range Φ.length).map ABT.bvar) [] { meter } t = some (result, mid))
    (φ : PhiEnv Φ) (st : MachineState) (hMeter : st.meter ≥ meter) :
    ∃ st', (evalSem φ .nil st t).1 = .ok (evalWordABT (phiEnvWords φ) result).toBitVec st' := by
  have hs : StoreRep (phiEnvWords φ) { meter } st := ⟨hMeter, by intros; contradiction⟩
  obtain ⟨v, st', he, hv, _⟩ := projectTerm (inputWords hΦ φ) .nil hs h
  exact ⟨st', (word_eq hv) ▸ he⟩

/-- The smallest relay from a blinded ambient word to a committed-cell read. -/
@[expose] def committedWordRelay :
    Term stdAlgSig [(.word 64, .hid)] [] 0 0 (.word 64) .hid :=
  .shiftCommit (secA := .hid) .blindedTwoParty 17 .lin ⟨by decide, by decide⟩ .nil
    (.phiVar (.here rfl) .nil) (.ret (Nat.le_refl _)
      (.readCommitted (.deltaVar (.here rfl rfl .nil))))

/-- The same input wire survives blinding and cell access at every initial meter. -/
theorem projectCommittedInput (v : BitVec 64) (st : MachineState) :
    ∃ st', (evalSem (.cons (ty := .word 64) (sec := .hid) v .nil) .nil st committedWordRelay).1 =
      .ok v st' :=
  projectWordTerm_sound (meter := 0) (t := committedWordRelay) (result := .bvar 0)
    (mid := { meter := 0 }) rfl rfl (.cons (ty := .word 64) (sec := .hid) v .nil) st (Nat.zero_le _)

end Aurora.Surface.Core
