module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.ArenaDecoder
public import Aurora.Core.JudgeSpec.ArenaView
public import Aurora.Surface.WordProjection
public import Aurora.Surface.ProtocolArena
public import Aurora.Surface.CamEval

/-!
# What a code handle denotes

A program has one code in the arena: the quotation `ArenaDecoder.quoteBody`
stores and `ArenaDecoder.read` returns. Everything else computed from a
program is a function of that code, so it is a function of the handle.

* The word image. `projectWordTerm` is not a second layout. It evaluates a
  word program symbolically to the kernel term of its result. `wordImageAt`
  applies it to the program a handle stores. A conversion tape between two
  word images, replayed over the interning arena that holds them, then says
  that the public runs of the two code handles return the same word.
* The execution arena. `internTermToCam` erases a program to native binders
  and word operators for the bottom-up arena evaluator. Its evaluator and the
  public run of the code handle return the same result, and the term its
  elaborator reads back runs as the program does.
-/

public section

namespace Aurora.Surface.Core

open Aurora.Core Aurora.Core.Syntax Aurora.Core.ABT Aurora.Core.ArenaDecoder Aurora.Core.Judge

variable {Φ : List (Ty stdAlgSig × SecrecyLabel)}

/-- The scope in which word code over the inputs `Φ` is stored. -/
abbrev wordScope (Φ : List (Ty stdAlgSig × SecrecyLabel)) : Scope stdAlgSig :=
  ⟨Φ, [], 0, 0, .word 64, .pub⟩

/-- The word image of a program: the kernel term whose word, under the input
tape, is the value the program returns. Inputs are the variables `0 … |Φ|-1`. -/
@[expose] def wordImageOf (meter : Nat) (t : Body (wordScope Φ)) : Option ABT :=
  if Φ.all isWordInput then
    (projectWordTerm ((List.range Φ.length).map ABT.bvar) [] { meter } t).map (·.1)
  else none

/-- The word image of the program stored at a code handle. -/
@[expose] def wordImageAt (a : HomoiconicArena) (h : RefIn a)
    (Φ : List (Ty stdAlgSig × SecrecyLabel)) (meter : Nat) : Option ABT :=
  (read a h (wordScope Φ)).bind (wordImageOf meter)

/-- **The word image is a function of the code.** At the handle `quoteBody`
returns for an admitted program, the word image of the handle is the word
projection of the program. -/
theorem wordImageAt_quoteBody {t : Body (wordScope Φ)} {a₀ a : HomoiconicArena} {i : Nat}
    (meter : Nat) (admit : Admit (wordScope Φ) t)
    (ok : quoteBody (wordScope Φ) t a₀ = some (a, i)) :
    ∃ hi : i < a.nodes.size, wordImageAt a ⟨i, hi⟩ Φ meter = wordImageOf meter t := by
  obtain ⟨_, _, hi, rep⟩ := quoteBody_sound ok
  refine ⟨hi, ?_⟩
  rw [wordImageAt, (read_iff a ⟨i, hi⟩ (wordScope Φ) t).mpr ⟨rep, admit⟩]
  rfl

/-- A handle with a word image stores an admitted program whose word
projection is that image. -/
theorem wordImageAt_eq_some {a : HomoiconicArena} {h : RefIn a} {meter : Nat} {r : ABT} :
    wordImageAt a h Φ meter = some r ↔
      ∃ t : Body (wordScope Φ), Rep a h (wordScope Φ) t ∧ Admit (wordScope Φ) t ∧
        wordImageOf meter t = some r := by
  rw [wordImageAt, Option.bind_eq_some_iff]
  constructor
  · rintro ⟨t, hit, img⟩
    obtain ⟨rep, admit⟩ := (read_iff a h (wordScope Φ) t).mp hit
    exact ⟨t, rep, admit, img⟩
  · rintro ⟨t, rep, admit, img⟩
    exact ⟨t, (read_iff a h (wordScope Φ) t).mpr ⟨rep, admit⟩, img⟩

/-- **What a word image says about its handle.** Every public run of the
code handle, from a state with the projected meter, returns the word the
image denotes under the input tape. -/
theorem wordImageAt_run {a : HomoiconicArena} {h : RefIn a} {meter : Nat} {r : ABT}
    (img : wordImageAt a h Φ meter = some r)
    (φ : PhiEnv Φ) (st : MachineState) (enough : st.meter ≥ meter) (limit : Nat)
    {out : StepOutcome (BitVec 64) × StepObs}
    (run : runPublic a h (wordScope Φ) limit φ .nil st = some out) :
    ∃ st', out.1 = .ok (evalWordABT (phiEnvWords φ) r).toBitVec st' := by
  obtain ⟨t, rep, _, img⟩ := wordImageAt_eq_some.mp img
  obtain ⟨_, u, rep', _, _, eval⟩ := (runPublic_iff a h (wordScope Φ) limit φ .nil st out).mp run
  cases rep.unique rep'
  unfold wordImageOf at img
  split at img
  · next inputs =>
    obtain ⟨⟨r', mid⟩, proj, eq⟩ := Option.map_eq_some_iff.mp img
    cases eq
    obtain ⟨st', sound⟩ := projectWordTerm_sound inputs proj φ st enough
    exact ⟨st', eval ▸ sound⟩
  · cases img

/-- **A conversion certificate between word images is a statement about the
code handles.** Let two handles of a code arena have word images, let an
interning arena hold both images, and let a conversion tape replayed over
that arena end at the two handles that hold them, in an environment without
definitions. Then every pair of public runs of the two code handles from one
state returns the same word. -/
theorem code_handles_same_word {a : HomoiconicArena} {h₁ h₂ : RefIn a} {meter : Nat}
    {r₁ r₂ : ABT}
    (img₁ : wordImageAt a h₁ Φ meter = some r₁) (img₂ : wordImageAt a h₂ Φ meter = some r₂)
    (K : KernelArena) {i j : Nat}
    (at₁ : arenaGet? K.cam i = some r₁) (at₂ : arenaGet? K.cam j = some r₂)
    {E : Judge.GlobalEnv} (undefined : ∀ id, E id = none) (U : UnfoldSet)
    (tape : Array ConvTapeStep) (ok : checkConvTape K.cam E U tape = some (i, j))
    (φ : PhiEnv Φ) (st : MachineState) (enough : st.meter ≥ meter) (limit₁ limit₂ : Nat)
    {out₁ out₂ : StepOutcome (BitVec 64) × StepObs}
    (run₁ : runPublic a h₁ (wordScope Φ) limit₁ φ .nil st = some out₁)
    (run₂ : runPublic a h₂ (wordScope Φ) limit₂ φ .nil st = some out₂) :
    ∃ w st₁ st₂, out₁.1 = .ok w st₁ ∧ out₂.1 = .ok w st₂ := by
  obtain ⟨x, y, hx, hy, conv⟩ := checkConvTape_sound K.cam E U tape ok
  rw [Option.some.inj (hx.symm.trans at₁), Option.some.inj (hy.symm.trans at₂)] at conv
  have same : evalWordABT (phiEnvWords φ) r₁ = evalWordABT (phiEnvWords φ) r₂ := by
    unfold evalWordABT
    exact ConvRelIn.den_eq WordModel.zero (WordModel.zero.satisfies_of_undefined U undefined) conv _
  obtain ⟨st₁, ok₁⟩ := wordImageAt_run img₁ φ st enough limit₁ run₁
  obtain ⟨st₂, ok₂⟩ := wordImageAt_run img₂ φ st enough limit₂ run₂
  exact ⟨_, st₁, st₂, ok₁, same ▸ ok₂⟩

/-- **The interning handles are the ones the tape names.** The same
conclusion when the two images are interned into a kernel arena and the tape
ends at the handles interning returned. -/
theorem code_handles_same_word_interned {a : HomoiconicArena} {h₁ h₂ : RefIn a} {meter : Nat}
    {r₁ r₂ : ABT}
    (img₁ : wordImageAt a h₁ Φ meter = some r₁) (img₂ : wordImageAt a h₂ Φ meter = some r₂)
    {K K₁ K₂ : KernelArena} {i j : Nat}
    (in₁ : K.intern? r₁ = some (K₁, i)) (in₂ : K₁.intern? r₂ = some (K₂, j))
    {E : Judge.GlobalEnv} (undefined : ∀ id, E id = none) (U : UnfoldSet)
    (tape : Array ConvTapeStep) (ok : checkConvTape K₂.cam E U tape = some (i, j))
    (φ : PhiEnv Φ) (st : MachineState) (enough : st.meter ≥ meter) (limit₁ limit₂ : Nat)
    {out₁ out₂ : StepOutcome (BitVec 64) × StepObs}
    (run₁ : runPublic a h₁ (wordScope Φ) limit₁ φ .nil st = some out₁)
    (run₂ : runPublic a h₂ (wordScope Φ) limit₂ φ .nil st = some out₂) :
    ∃ w st₁ st₂, out₁.1 = .ok w st₁ ∧ out₂.1 = .ok w st₂ := by
  obtain ⟨cap₁, eq₁⟩ := KernelArena.intern?_eq_some.mp in₁
  obtain ⟨cap₂, eq₂⟩ := KernelArena.intern?_eq_some.mp in₂
  have s₁ := KernelArena.intern_spec K r₁ cap₁
  have s₂ := KernelArena.intern_spec K₁ r₂ cap₂
  rw [eq₁] at s₁
  rw [eq₂] at s₂
  exact code_handles_same_word img₁ img₂ K₂ (s₂.2.2.2 i r₁ s₁.2.2.1) s₂.2.2.1 undefined U tape ok
    φ st enough limit₁ limit₂ run₁ run₂

/-! ## The execution arena -/

/-- **Two arenas, one run.** For a closed program of the executable word
fragment, the bottom-up evaluator on its execution arena and the public run
of its code handle return the same outcome and observations. -/
theorem cam_run_eq_code_run {i j : Nat} {t : Term stdAlgSig [] [] i j (.word 64) .pub}
    (word : CamWordTerm t) {B : HomoiconicArena} {h : CamHandle}
    (exec : internTermToCam .empty t = some (B, h))
    {base code : HomoiconicArena} {idx : Nat} (quoted : quotePublicTerm t base = some (code, idx))
    (st : MachineState) (budget : Nat)
    (enough : nodeCount24 (quoteTree (publicScope t) t).val ≤ budget) :
    ∃ hc : RefIn code, hc.val = idx ∧
      runPublic code hc (publicScope t) budget .nil .nil st = evalArenaState st B h := by
  obtain ⟨_, hc, at_idx, run⟩ := quotePublicTerm_sound quoted
  exact ⟨hc, at_idx, (run .nil st budget enough).trans (internTermToCam_eval word exec st).2.1.symm⟩

/-- **Two decoders, one run.** `read` returns the quoted program itself.
The elaborator of the execution arena returns a different term, in
sequenced form. On the executable word fragment that term runs exactly as
the program does, from every state. -/
theorem cam_elaborated_same_run {i j : Nat} {t : Term stdAlgSig [] [] i j (.word 64) .pub}
    (word : CamWordTerm t) {B : HomoiconicArena} {h : CamHandle}
    (exec : internTermToCam .empty t = some (B, h))
    {acc : Array ArenaSlot} {u : ArenaWordTerm} {run : MachineState → ArenaRun}
    (checked : checkHomoiconicArena B = some acc) (slot : closedArenaSlot acc h = some (u, run))
    (st : MachineState) : evalSem .nil .nil st u = evalSem .nil .nil st t := by
  obtain ⟨same, state, _⟩ := checkHomoiconicArena_sound st checked slot
  exact same.trans (Option.some.inj (state.symm.trans (internTermToCam_eval word exec st).2.1))

/-- Run the chain on two programs with one value. Both are quoted into one
code arena; their word images are read from the handles and interned; one
tape step relates the two interning handles; both handles are run. The
mutations swap the tape's endpoints and ask for a third handle. -/
@[expose] def codeHandleSmoke : Bool := Id.run do
  let sum : Body (wordScope []) :=
    .ret (Nat.le_refl _) (.bvBin .add .nil (.litWord 2#64 .nil) (.litWord 3#64 .nil))
  let five : Body (wordScope []) := .ret (Nat.le_refl _) (.litWord 5#64 .nil)
  let some (code, i₁) := quoteBody (wordScope []) sum .empty | return false
  let some (code, i₂) := quoteBody (wordScope []) five code | return false
  if lt : i₁ < code.nodes.size ∧ i₂ < code.nodes.size then
    let h₁ : RefIn code := ⟨i₁, lt.1⟩
    let h₂ : RefIn code := ⟨i₂, lt.2⟩
    let some r₁ := wordImageAt code h₁ [] 0 | return false
    let some r₂ := wordImageAt code h₂ [] 0 | return false
    let some (K, a) := KernelArena.empty.intern? r₁ | return false
    let some (K, b) := K.intern? r₂ | return false
    let st : MachineState := {
      pc := 0, regs := fun _ => 0, mem := fun _ _ => 0
      transcript := [], squeezeCursor := 0, meter := 0 }
    let replay := checkConvTape K.cam (fun _ => none) (fun _ => false)
    let run (h : RefIn code) : Option (StepOutcome (BitVec 64) × StepObs) :=
      runPublic code h (wordScope []) 64 .nil .nil st
    let words := match run h₁, run h₂ with
      | some (.ok v _, _), some (.ok w _, _) => v == 5#64 && w == 5#64
      | _, _ => false
    return replay #[.prim64Bin .add 2 3 a b] == some (a, b) && words &&
      i₁ != i₂ && a != b &&
      replay #[.prim64Bin .add 2 3 b a] != some (a, b) &&
      replay #[.prim64Bin .add 2 3 a (b + 1)] == none
  else return false

end Aurora.Surface.Core

end
