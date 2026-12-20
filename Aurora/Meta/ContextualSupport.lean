module
public import Aurora.Meta.Wood
public import Aurora.Core.ExactBindings
public import Aurora.Core.ArenaDecoder.Context
public import Aurora.Core.BunchedUmem.SupportAndLease

/-!
# Open patterns and their spatial frames

A layout names each position in the linear telescope by a guarded radix
path. The pattern reserves the entire declared demand, even a droppable
owner that a particular branch leaves unused. The same split drives both
Wood's source substitution and the physical environment. The radix
projection is lazy on untouched subtrees and does not enumerate views.
-/

public section
set_option backward.match.sparseCases false

namespace Aurora.Meta.ContextualDeLaM
open Aurora.Core Aurora.Core.Syntax Aurora.Core.Umem Aurora.Meta.HigherOrderNbe

variable {Sig : AlgSig} {Φ Ψ : IntCtx Sig} {Δ Γ L R : LinCtx Sig}
  {a : Ty Sig} {s : SecrecyLabel} {p q : Nat}

/-- Only the trusted mode can supply callbacks seeing expression data and
register writes. They receive whole typed subtrees, including hidden ones. -/
inductive Privilege where
  | pub
  | intensional

inductive Inspection (Sig : AlgSig) : Privilege → Type where
  | publicFold (F : NatAlgebra Sig) : Inspection Sig .pub
  | pattern (expr : ∀ {Φ Δ a s}, Expr Sig Φ Δ a s → Nat)
      (writes : ∀ {Φ Δ}, RegWriteBatch Sig Φ Δ → Nat) : Inspection Sig .intensional

/-- Visit every expression position, counting both static arms and the loop
body once. The write callback can inspect both destinations and operands. -/
@[expose] def inspectPattern
    (expr : ∀ {Φ Δ a s}, Expr Sig Φ Δ a s → Nat)
    (writes : ∀ {Φ Δ}, RegWriteBatch Sig Φ Δ → Nat)
    {Φ Δ p q a s} : Term Sig Φ Δ p q a s → Nat
  | .ret _ x | .parkCut _ _ _ _ _ _ _ x => expr x
  | .letNeed _ _ _ x k | .letPair _ _ _ _ _ x k | .shiftCommit _ _ _ _ _ x k
  | .memLoad _ _ _ _ _ x k | .specCapCheck _ _ _ x k | .bridgeCut _ _ _ _ _ _ _ x k =>
    expr x + inspectPattern expr writes k
  | .letPhi _ x k => inspectPattern expr writes x + inspectPattern expr writes k
  | .squeezeChallenge _ _ _ k | .readReg _ _ _ k | .readPc _ _ k => inspectPattern expr writes k
  | .memStore _ _ _ _ x y k | .fillCut _ _ _ _ _ _ x y k =>
    expr x + expr y + inspectPattern expr writes k
  | .parCommit _ _ w pc _ k =>
    writes w + (pc.map (fun x => expr x)).getD 0 + inspectPattern expr writes k
  | .gammaMux _ x l r | .caseSum _ _ _ _ _ x l r | .thetaLoop _ _ x l r =>
    expr x + inspectPattern expr writes l + inspectPattern expr writes r

@[expose] def Inspection.run {mode} (F : Inspection Sig mode) (t : Term Sig Φ Δ p q a s) : Nat :=
  match F with
  | .publicFold alg => foldBoxTerm alg t
  | .pattern expr writes => inspectPattern expr writes t

theorem Inspection.public_noninterference (F : Inspection Sig .pub)
    {x y : Term Sig Φ Δ p q a s} (h : LowEq x y) : F.run x = F.run y := by
  cases F with
  | publicFold alg => exact foldBoxTerm_noninterference alg h

/-- The selected support includes all possible paths of execution.
In particular a zero placeholder never reserves its ambient owner. -/
@[expose] def patternSupport (loc : Nat → NibPath) (Δ : LinCtx Sig) : SupportSet :=
  Δ.zipIdx.filterMap fun entry =>
    if entry.1.grade = .zero then none else some (loc entry.2)

theorem selected_of_mem {S : SupportSet} {path : NibPath}
    (h : path ∈ S) : pathSelected S path = true := by
  induction path generalizing S with
  | nil => exact List.any_eq_true.mpr ⟨[], h, rfl⟩
  | cons i rest ih =>
    apply Bool.or_eq_true_iff.mpr
    exact .inr (ih (S := stepSupport i S) (List.mem_filterMap.mpr ⟨i :: rest,h,by simp⟩))

/-- Actual reads, including those under binders and inside parallel write
batches, always land in the reserved side, on every control path. -/
theorem patternSupport_covers (loc : Nat → NibPath) (t : Term Sig Φ Δ p q a s)
    (i : Nat) (path : ControlPath) (hi : i < Δ.length) (read : t.deltaPathReads i path ≠ 0) :
    loc i ∈ patternSupport loc Δ := by
  have demand := t.deltaPathReads_sound i path Δ[i] (List.getElem?_eq_getElem hi)
  have nz : Δ[i].grade ≠ .zero := by
    intro h
    rw [h] at demand
    generalize t.deltaPathReads i path = n at demand read
    match n with
    | 0 => exact read rfl
    | 1 | _+2 => cases demand
  apply List.mem_filterMap.mpr
  refine ⟨(Δ[i],i), ?_, by simp [nz]⟩
  apply List.mem_iff_getElem.mpr
  exact ⟨i, by simpa, by simp⟩

/-- Reserve a live position entirely. A zero placeholder leaves its
ambient supply on the right. The decoder below checks shape and grades. -/
@[expose] def frameDemand (Δ Γ : LinCtx Sig) : LinCtx Sig :=
  List.zipWith (fun (pattern whole : BindEntry Sig) =>
    if pattern.grade = .zero then whole else { whole with grade := .zero }) Δ Γ

/-- Prefix disjointness by radix partition. A cone ending at this node
must be the only remaining cone. Descending by one nibble consumes one
unit of fuel. Empty buckets stop immediately. -/
@[expose] def disjointCones : Nat → SupportSet → Bool
  | _, [] | _, [_] => true
  | 0, _ :: _ :: _ => false
  | n+1, p :: q :: rest =>
    let S := p :: q :: rest
    !hasRootPath S && (List.finRange 16).all (fun i => disjointCones n (stepSupport i S))

@[expose] def separateSlots (S : SupportSet) :=
  disjointCones (S.foldl (fun n p => max n p.length) 0) S

theorem overlapping_cones_fail (n : Nat) (p tail : NibPath) (S : SupportSet) :
    disjointCones n (p :: (p ++ tail) :: S) = false := by
  induction p generalizing n S with
  | nil => cases n <;> rfl
  | cons i p ih =>
    cases n with
    | zero => rfl
    | succ n =>
      apply Bool.eq_false_iff.mpr
      intro pass
      rw [disjointCones] at pass
      simp only [Bool.and_eq_true] at pass
      have hi := List.all_eq_true.mp pass.2 i (by simp)
      have step (j : Nib) (r : NibPath) (A : SupportSet) :
          stepSupport j ((j :: r) :: A) = r :: stepSupport j A := by simp [stepSupport]
      rw [List.cons_append, step, step, ih] at hi
      contradiction

/-- A radix partition of the joint demand rules out every selected prefix
of a frame position. This lets admission check each path on the original
view once, without re-filtering a lazy projection for each lookup. -/
private theorem frame_unselected {S T : SupportSet} {n : Nat} {p : NibPath}
    (pass : disjointCones n (S ++ T) = true) (mem : p ∈ T) : pathSelected S p = false := by
  have empty (q : NibPath) : pathSelected [] q = false := by
    induction q with
    | nil => rfl
    | cons _ _ ih => exact ih
  induction n generalizing S T p with
  | zero =>
    cases S with
    | nil => exact empty p
    | cons _ xs => cases T <;> cases xs <;> contradiction
  | succ n ih =>
    cases S with
    | nil => exact empty p
    | cons x xs =>
      cases T with
      | nil => contradiction
      | cons y ys =>
        have both : (!hasRootPath ((x :: xs) ++ y :: ys) &&
            (List.finRange 16).all (fun i => disjointCones n
              (stepSupport i ((x :: xs) ++ y :: ys)))) = true := by
          cases xs <;> exact pass
        have root : hasRootPath (x :: xs) = false := by
          have h := (Bool.and_eq_true _ _).mp both |>.1
          simp only [hasRootPath, List.any_append, Bool.not_eq_true', Bool.or_eq_false_iff] at h
          exact h.1
        cases p with
        | nil => exact root
        | cons i p =>
          rw [pathSelected, root, Bool.false_or]
          apply ih (T := stepSupport i (y :: ys))
          · simpa only [stepSupport, List.filterMap_append] using
              List.all_eq_true.mp ((Bool.and_eq_true _ _).mp both).2 i (by simp)
          · exact List.mem_filterMap.mpr ⟨i :: p,mem,by simp⟩

/-- Check presence directly on the ambient radix tree. -/
@[expose] def slotsPresent (v : UmemView) (S : SupportSet) :=
  S.all fun path => (guardedExclAt path v).isSome

theorem slotsPresent_owner {v : UmemView} {S : SupportSet} {path : NibPath}
    (present : slotsPresent v S = true) (member : path ∈ S) :
    ∃ k, guardedExclAt path v = some k :=
  Option.isSome_iff_exists.mp (List.all_eq_true.mp present path member)

structure FrameMatch (loc : Nat → NibPath) (v : UmemView) (Δ Γ : LinCtx Sig) where
  layout : separateSlots (patternSupport loc Δ ++ patternSupport loc (frameDemand Δ Γ)) = true
  supply : Γ.all (fun e => tyAllowsGrade e.ty e.grade) = true
  available : slotsPresent v (patternSupport loc Δ) = true
  retained : slotsPresent v (patternSupport loc (frameDemand Δ Γ)) = true
  split : SplitCtx Δ (frameDemand Δ Γ) Γ

theorem FrameMatch.owned {loc : Nat → NibPath} {v : UmemView}
    (m : FrameMatch loc v Δ Γ) :
    slotsPresent (restrictView (patternSupport loc Δ) v) (patternSupport loc Δ) = true := by
  apply List.all_eq_true.mpr
  intro path member
  rw [exclAt_restrictView, ite_eq_left (selected_of_mem member)]
  exact List.all_eq_true.mp m.available path member

theorem FrameMatch.saved {loc : Nat → NibPath} {v : UmemView}
    (m : FrameMatch loc v Δ Γ) :
    slotsPresent (complementView (patternSupport loc Δ) v)
      (patternSupport loc (frameDemand Δ Γ)) = true := by
  apply List.all_eq_true.mpr
  intro path member
  rw [exclAt_complementView, ite_eq_right (Bool.eq_false_iff.mp (frame_unselected m.layout member))]
  exact List.all_eq_true.mp m.retained path member

@[expose] def matchFrame? (loc : Nat → NibPath) (v : UmemView) (Δ Γ : LinCtx Sig) :
    Option (FrameMatch loc v Δ Γ) :=
  let S := patternSupport loc Δ
  let R := frameDemand Δ Γ
  let T := patternSupport loc R
  if ok : separateSlots (S ++ T) then
    if valid : Γ.all (fun e => tyAllowsGrade e.ty e.grade) ∧
        slotsPresent v S ∧ slotsPresent v T then
      (ArenaDecoder.split? Δ R Γ).map (⟨ok, valid.1, valid.2.1, valid.2.2, ·⟩)
    else none
  else none

theorem matchFrame?_eq {loc : Nat → NibPath} {v : UmemView}
    (m : FrameMatch loc v Δ Γ) : matchFrame? loc v Δ Γ = some m := by
  simp only [matchFrame?, m.supply, m.layout, m.available, m.retained, and_self,
    ↓reduceDIte, ArenaDecoder.split?_eq m.split, Option.map_some]

theorem aliasing_tickets_rejected (a b : Ty Sig) (s : SecrecyLabel) (Γ : LinCtx Sig)
    (loc : Nat → NibPath) (v : UmemView) (aliasing : loc 0 = loc 1) :
    let ticket : BindEntry Sig := ⟨.coCut a b,.linExact,s⟩
    matchFrame? loc v [ticket,ticket] Γ = none := by
  have h (T : SupportSet) : separateSlots (loc 0 :: loc 1 :: T) = false := by
    rw [aliasing]
    unfold separateSlots
    generalize List.foldl _ _ _ = n
    simpa using overlapping_cones_fail n (loc 1) [] T
  intro ticket
  dsimp only [matchFrame?]
  apply dite_eq_right
  exact Bool.eq_false_iff.mp (h (patternSupport loc (frameDemand [ticket,ticket] Γ)))

theorem overlapping_support_rejected (S : SupportSet) (v : UmemView)
    (path : NibPath) (k : ExclKind) (used : guardedExclAt path (restrictView S v) = some k) :
    guardedExclAt path (complementView S v) = none := by
  rw [exclAt_restrictView] at used
  rw [exclAt_complementView]
  split
  · rfl
  · rename_i h
    rw [ite_eq_right h] at used
    contradiction

theorem duplicate_ticket_rejected (a b : Ty Sig) (s : SecrecyLabel)
    (L R Γ : LinCtx Sig) :
    let ticket : BindEntry Sig := ⟨.coCut a b,.linExact,s⟩
    ArenaDecoder.split? (ticket :: L) (ticket :: R) (ticket :: Γ) = none := by
  simp [ArenaDecoder.split?, FIPGrade.add]

section Wood
variable {I : IntCtx Sig → Ty Sig → SecrecyLabel → Type}
  {V : LinCtx Sig → BindEntry Sig → Type} {X : LinCtx Sig}

/-- Decorate the slot interpretation with its physical payload. Wood's
interchange reallocates source resources, while the *same* target split
erases unused payloads. -/
abbrev Realized (V : LinCtx Sig → BindEntry Sig → Type) (X : LinCtx Sig) (e : BindEntry Sig) :=
  V X e × EntryDenote e

abbrev Distribute (V : LinCtx Sig → BindEntry Sig → Type) :=
  ∀ {X a s} {g l r : FIPGrade}, l.add r ≠ .bot → FIPGrade.SubFIP (l.add r) g →
    V X ⟨a,g,s⟩ → WoodSplit (fun Y => V Y ⟨a,l,s⟩) (fun Y => V Y ⟨a,r,s⟩) X

@[expose] def distributeRealized (split : Distribute V) : Distribute (Realized V) :=
  fun {_X a s _g _l _r} nb sub v =>
    let y := split nb sub v.1
    let pair := splitEntryVal (ty := a) (sec := s) nb sub v.2
    ⟨_, _, y.split, (y.fst, pair.1), (y.snd, pair.2)⟩

@[expose] def payloads {X Φ Γ} : LinEnv I (Realized V) Ψ X Φ Γ → DeltaEnv Γ
  | .nil => .nil
  | .oneLin v => .cons v.2 .nil
  | .consLin _ rest v => .cons v.2 (payloads rest)
  | .consInt rest _ => payloads rest

theorem payloads_split (split : Distribute V)
    (env : LinEnv I (Realized V) Ψ X Φ Γ) (sp : SplitCtx L R Γ) :
    let pair := wood_lemma6_split (distributeRealized split) env sp
    (payloads pair.fst, payloads pair.snd) = splitDeltaEnv sp (payloads env) := by
  induction env generalizing L R with
  | nil => cases sp; rfl
  | oneLin =>
    cases sp with
    | cons _ _ tail => cases tail; rfl
  | consInt _ _ ih => exact ih sp
  | consLin _ _ _ ih =>
    cases sp with
    | cons _ _ tail =>
      simp only [payloads, splitDeltaEnv, ← ih tail]
      rfl

/-- A successful match produces the guarded spatial split and a pair of
usable, open substitutions. Their payloads are exactly the two projections
of the original physical environment. -/
structure Extraction (loc : Nat → NibPath) (v : UmemView)
    (env : LinEnv I (Realized V) Ψ X Φ Γ) (sp : SplitCtx Δ R Γ) where
  spatial : SplitView v (restrictView (patternSupport loc Δ) v)
    (complementView (patternSupport loc Δ) v)
  sources : WoodSplit (fun Y => LinEnv I (Realized V) Ψ Y Φ Δ)
    (fun Y => LinEnv I (Realized V) Ψ Y Φ R) X
  coherent : (payloads sources.fst, payloads sources.snd) = splitDeltaEnv sp (payloads env)

@[expose] def extractFrame (loc : Nat → NibPath) (v : UmemView) (split : Distribute V)
    (env : LinEnv I (Realized V) Ψ X Φ Γ)
    (m : FrameMatch loc v Δ Γ) :
    Extraction loc v env m.split :=
  ⟨splitView_support_valid _ _, wood_lemma6_split (distributeRealized split) env m.split,
    payloads_split split env m.split⟩

end Wood
end Aurora.Meta.ContextualDeLaM
