module
public import Aurora.Core.ArenaDecoder.Budget
public import Aurora.Core.ArenaDecoder.Terms
public import Aurora.Core.ArenaDecoder.Examples

/-! # Scoped, bidirectional machine arenas

The persistent object is an ordinary annotated arena. Each typed root
contains a schema version, the full input and output scope, and the actual
operator graph. Neither the evaluator nor the original derivation is stored.
Readback reconstructs a derivation and checks its canonical encoding, so a
producer cannot smuggle extra fields or change unexamined annotations.
-/

public section
namespace Aurora.Core.ArenaDecoder
open Aurora.Core.ABT Aurora.Core.Syntax

variable {Sig : AlgSig} [Wire Sig.Regime] [∀ r, Wire (Sig.Carrier r)]

instance : Wire (Scope Sig) :=
  Wire.via (fun j => (j.phi,j.delta,j.phaseIn,j.phaseOut,j.result,j.label))
    (fun (φ,δ,p,q,b,s) => ⟨φ,δ,p,q,b,s⟩) (fun _ => rfl)

@[expose] def frame (version : Nat) (j : Scope Sig) (body : Tree) : Tree :=
  Tree.node (.kernel (.Con 120 3)) [(0,pack version),(0,pack j),(0,body)]
    (hidden := j.label == .hid)

@[expose] def quoteTree (j : Scope Sig) (t : Body j) : Tree := frame 1 j (packTerm t)

/-- The representation judgment only inspects the slot relation and the
structural quotation. Its premises include each actual earlier reference,
via GraphKids, even where an identical subgraph was interned only once. -/
inductive Rep (a : HomoiconicArena) (h : RefIn a) (j : Scope Sig) (t : Body j) : Prop where
  | intro (valid : a.Valid) (root : GraphAt a h.val (quoteTree j t).val)

variable {a : HomoiconicArena} {h : RefIn a} {j : Scope Sig} {t u : Body j}

theorem Rep.unfold (rep : Rep a h j t) :
    a.unfoldNode24 a.nodes.size h.val = some (quoteTree j t).val := by
  obtain ⟨v,root⟩ := rep
  exact (graphAt_iff v h.isLt _).mp root

/-- Recover a candidate at the expected version and scope. Only readTree
performs the final canonicality and admission tests. -/
@[expose] def candidate (j : Scope Sig) : UnfoldedNode24 → Option (Body j)
  | .opNode (.kernel (.Con 120 3)) [(0,v),(0,d),(0,x)] 1 hidden =>
    if sameTree v (pack (1 : Nat)).val && sameTree d (pack j).val &&
        hidden == (j.label == .hid) then
      unpack (α := Term Sig j.phi j.delta j.phaseIn j.phaseOut j.result j.label) x
    else none
  | _ => none

theorem candidate_quoteTree (j : Scope Sig) (t : Body j) :
    candidate j (quoteTree j t).val = some t := by
  simp only [quoteTree, frame, Tree.node_val, List.map_cons, List.map_nil, candidate,
    Bool.and_eq_true, sameTree_iff, beq_iff_eq, and_self, ↓reduceIte]
  exact parseFuel_packTerm t _ (Nat.le_refl _)

@[expose] def readTree (j : Scope Sig) (x : UnfoldedNode24) : Option (Body j) :=
  (candidate j x).bind fun t =>
    if sameTree x (quoteTree j t).val && checkAdmit j t then some t else none

theorem readTree_iff (x : UnfoldedNode24) :
    readTree j x = some t ↔ x = (quoteTree j t).val ∧ Admit j t := by
  rw [readTree, Option.bind_eq_some_iff]
  constructor
  · rintro ⟨y,_,ok⟩
    split at ok
    · rename_i yes
      cases ok
      exact ⟨(sameTree_iff _ _).mp (Bool.and_eq_true_iff.mp yes).1,
        (checkAdmit_iff _ _).mp (Bool.and_eq_true_iff.mp yes).2⟩
    · cases ok
  · rintro ⟨rfl,ok⟩
    exact ⟨t, candidate_quoteTree j t, ite_eq_left
      (Bool.and_eq_true_iff.mpr ⟨(sameTree_iff _ _).mpr rfl, (checkAdmit_iff _ _).mpr ok⟩)⟩

/-! ## Closed word expressions in the typed wire format

The structural decoder already preserves sharing and charges the exact
occurrence budget. Validate a word return compositionally on that same
graph, constructing both the intrinsic expression and its denotation.
All other syntax goes through the general bidirectional reader. -/
namespace WordRead

variable {S : AlgSig} [Wire S.Regime] [∀ r, Wire (S.Carrier r)]

private structure Word (S : AlgSig) [Wire S.Regime] [∀ r, Wire (S.Carrier r)]
    (x : UnfoldedNode24) where
  expr : Expr S [] [] (.word 64) .pub
  value : BitVec 64
  canonical : x = (packExpr expr).val
  correct : evalExpr .nil .nil expr = value

private def literal (w : UInt64) :
    Word S (.opNode (.kernel (.Prim64 (.lit w))) [] 1 false) :=
  ⟨.litWord w.toBitVec .nil, w.toBitVec, rfl, rfl⟩

private def binary (op : BinPrim64) {d x y : UnfoldedNode24}
    (h : d = (packSplit (Sig := S) .nil).val) (l : Word S x) (r : Word S y) :
    Word S (.opNode (.kernel (.Con 49 2))
      [(0,d),(0,.opNode (.kernel (.Prim64 (.bin op))) [(0,x),(0,y)] 1 false)] 1 false) :=
  ⟨.bvBin (binPrim64ToBvBinOp op) .nil l.expr r.expr,
    evalBvBin (binPrim64ToBvBinOp op) l.value r.value,
    by
      have hl := l.canonical
      have hr := r.canonical
      conv => lhs; rw [h, hl, hr]
      cases op <;> rfl,
    by rw [← l.correct, ← r.correct]; rfl⟩

private abbrev Memo (S : AlgSig) [Wire S.Regime] [∀ r, Wire (S.Carrier r)] :=
  NatIndex ((x : UnfoldedNode24) × Word S x)

private def visit {R : Type} [Subsingleton R] (x : UnfoldedNode24) (m : Memo S)
    (miss : Unit → R) (k : Memo S → Word S x → R) : R :=
  withPtrAddr x (fun addr =>
    let key := addr.toNat
    let hit : Option (Word S x) := do
      let ⟨y,w⟩ ← m[key]?
      if he : withPtrEq y x (fun _ => sameTree y x)
          (fun e => (sameTree_iff y x).mpr e) then
        return ((sameTree_iff y x).mp he) ▸ w
      none
    match hit with
    | some w => k m w
    | none =>
      let save := fun (c : Memo S) (w : Word S x) => k (c.insert key ⟨x,w⟩) w
      match x, save with
      | .opNode (.kernel (.Prim64 (.lit w))) [] 1 false, put => put m (literal w)
      | .opNode (.kernel (.Con 49 2))
          [(0,d),(0,.opNode (.kernel (.Prim64 (.bin op))) [(0,a),(0,b)] 1 false)] 1 false, put =>
        if hd : sameTree d (packSplit (Sig := S) .nil).val then
          visit a m miss fun m l =>
            visit b m miss fun m r =>
              put m (binary op ((sameTree_iff _ _).mp hd) l r)
        else miss ()
      | _, _ => miss ())
    (fun _ _ => Subsingleton.elim _ _)
termination_by structural x

private structure Decoded (j : Scope S) (x : UnfoldedNode24) where
  body : Body j
  hit : readTree j x = some body
  run : PhiEnv j.phi → DeltaEnv j.delta → MachineState → StepOutcome j.result.denote × StepObs
  correct : ∀ φ δ st, evalSem φ δ st body = run φ δ st

private def finish {p q : Nat} (le : p ≤ q) {v d x : UnfoldedNode24}
    (hv : v = (pack (1 : Nat)).val)
    (hd : d = (pack (⟨[],[],p,q,.word 64,.pub⟩ : Scope S)).val)
    (w : Word S x) :
    Decoded (⟨[],[],p,q,.word 64,.pub⟩ : Scope S)
      (.opNode (.kernel (.Con 120 3))
        [(0,v),(0,d),(0,.opNode (.kernel (.Con 100 1)) [(0,x)] 1 false)] 1 false) :=
  ⟨.ret le w.expr,
    (readTree_iff _).mpr ⟨by
      have hw := w.canonical
      conv => lhs; rw [hv, hd, hw]
      rfl, ⟨rfl,rfl,rfl⟩⟩,
    fun _ _ st => (.ok w.value st, .empty), by
      intro φ δ st
      cases φ
      cases δ
      rw [← w.correct]
      rfl⟩

private def probe {R : Type} [Subsingleton R] (j : Scope S) (x : UnfoldedNode24)
    (miss : Unit → R) (k : Decoded j x → R) : R :=
  match j, x, k with
  | ⟨[],[],p,q,.word 64,.pub⟩,
    .opNode (.kernel (.Con 120 3))
      [(0,v),(0,d),(0,.opNode (.kernel (.Con 100 1)) [(0,t)] 1 false)] 1 false, done =>
    if h : p ≤ q ∧ sameTree v (pack (1 : Nat)).val = true ∧
        sameTree d (pack (⟨[],[],p,q,.word 64,.pub⟩ : Scope S)).val = true then
      visit (S := S) t ∅ miss fun _ w =>
        done (finish h.1 ((sameTree_iff _ _).mp h.2.1) ((sameTree_iff _ _).mp h.2.2) w)
    else miss ()
  | _, _, _ => miss ()

private abbrev Exact {α : Type} (x : α) := {y : α // y = x}

private theorem unique {α : Type} (x : α) : Subsingleton (Exact x) :=
  ⟨fun a b => Subtype.ext (a.property.trans b.property.symm)⟩

private def decode (j : Scope S) (x : UnfoldedNode24) : Exact (readTree j x) :=
  letI := unique (readTree j x)
  probe j x (fun _ => ⟨readTree j x,rfl⟩) fun w => ⟨some w.body,w.hit.symm⟩

private def execute (j : Scope S) (φ : PhiEnv j.phi) (δ : DeltaEnv j.delta)
    (st : MachineState) (x : UnfoldedNode24) :
    Exact ((readTree j x).map (evalSem φ δ st)) :=
  letI := unique ((readTree j x).map (evalSem φ δ st))
  probe j x (fun _ => ⟨(readTree j x).map (evalSem φ δ st),rfl⟩) fun w =>
    ⟨some (w.run φ δ st), by rw [w.hit, Option.map_some, w.correct]⟩

end WordRead

def readTreeFast (j : Scope Sig) (x : UnfoldedNode24) : Option (Body j) :=
  (WordRead.decode j x).val

@[csimp] theorem readTree_csimp : @readTree = @readTreeFast := by
  funext S _ _ j x
  exact (WordRead.decode j x).property.symm

/-- Only validated arenas may supply the child indices or caches. -/
@[expose] def read (a : HomoiconicArena) (h : RefIn a) (j : Scope Sig) : Option (Body j) :=
  if a.checkHomoiconicArenaValid then
    (readDagBounded a h.val (h.val+1)).bind (readTree j)
  else none

theorem read_iff (a : HomoiconicArena) (h : RefIn a) (j : Scope Sig) (t : Body j) :
    read a h j = some t ↔ Rep a h j t ∧ Admit j t := by
  constructor
  · unfold read
    split
    · rename_i ok
      have v := (HomoiconicArena.checkHomoiconicArenaValid_iff a).mp ok
      intro hit
      rw [readDagBounded_full v h.isLt] at hit
      obtain ⟨x,hx,ht⟩ := Option.bind_eq_some_iff.mp hit
      obtain ⟨rfl,admit⟩ := (readTree_iff x).mp ht
      exact ⟨⟨v,(graphAt_iff v h.isLt _).mpr hx⟩,admit⟩
    · intro bad; cases bad
  · rintro ⟨rep,admit⟩
    have hv := rep.unfold
    obtain ⟨v,_⟩ := rep
    rw [read, ite_eq_left ((HomoiconicArena.checkHomoiconicArenaValid_iff a).mpr v),
      readDagBounded_full v h.isLt, hv, Option.bind_some]
    exact (readTree_iff _).mpr ⟨rfl,admit⟩

theorem exactRead (a : HomoiconicArena) (h : RefIn a) (j : Scope Sig) (t : Body j)
    (hit : read a h j = some t) : a.Valid ∧ Rep a h j t ∧ Admit j t := by
  have ok := (read_iff a h j t).mp hit
  exact ⟨by obtain ⟨v,_⟩ := ok.1; exact v, ok⟩

theorem totalOnImage (a : HomoiconicArena) (h : RefIn a) (j : Scope Sig) (t : Body j)
    (v : a.Valid) (rep : Rep a h j t) (ok : Admit j t) :
    ∃ u, read a h j = some u ∧ SameRun (j := j) t u := by
  refine ⟨t,?_,fun _ _ _ => rfl⟩
  rw [read, ite_eq_left ((HomoiconicArena.checkHomoiconicArenaValid_iff _).mpr v),
    readDagBounded_full v h.isLt, rep.unfold, Option.bind_some]
  exact (readTree_iff _).mpr ⟨rfl,ok⟩

/-- The graph determines even the syntax, independently of policy. -/
theorem Rep.unique (x : Rep a h j t) (y : Rep a h j u) : t = u := by
  have eq := Option.some.inj (x.unfold.symm.trans y.unfold)
  apply Option.some.inj
  rw [← candidate_quoteTree j t, ← candidate_quoteTree j u, eq]

theorem coherent (a : HomoiconicArena) (h : RefIn a) (j : Scope Sig) (t u : Body j)
    (v : a.Valid) (x : Rep a h j t) (y : Rep a h j u) (ht : Admit j t) (hu : Admit j u) :
    SameRun (j := j) t u := by
  obtain ⟨t',rt,et⟩ := totalOnImage a h j t v x ht
  obtain ⟨u',ru,eu⟩ := totalOnImage a h j u v y hu
  have eq := Option.some.inj (rt.symm.trans ru)
  subst u'
  exact fun φ δ st => (et φ δ st).trans (eu φ δ st).symm

/-- A signature supplies lossless codecs for regime tags and each carrier.
The transcript encoding alone need not be injective. -/
@[expose] def arenaDecoder (S : AlgSig) [Wire S.Regime] [∀ r, Wire (S.Carrier r)] : Decoder S Rep Admit where
  read := read
  exactRead := exactRead
  totalOnImage := totalOnImage
  coherent := coherent

/-- Use the signature's resident codecs whenever storage is available.
The proof keeps the representation judgment tied to those exact codecs. -/
abbrev storedDecoder (S : AlgSig) (available : S.storage.isSome = true) :=
  @arenaDecoder S (S.storage.get available).1 (S.storage.get available).2

@[expose] def stdArenaDecoder : Decoder stdAlgSig Rep Admit := storedDecoder stdAlgSig rfl

/-- Build each reachable node once. Bound the cost of the subsequent
scope-dependent parser separately, since a shared child can be checked
in different contexts along different paths. -/
@[expose] def readBounded (a : HomoiconicArena) (h : RefIn a) (j : Scope Sig)
    (limit : Nat) : Option (Body j) :=
  if a.checkHomoiconicArenaValid then
    (readOccurrenceBounded a h.val limit).bind (readTree j)
  else none

theorem readBounded_iff (a : HomoiconicArena) (h : RefIn a) (j : Scope Sig)
    (limit : Nat) (t : Body j) :
    readBounded a h j limit = some t ↔
      Rep a h j t ∧ Admit j t ∧ nodeCount24 (quoteTree j t).val ≤ limit := by
  have eq : readBounded a h j limit =
      if fitsBudget a h.val limit then read a h j else none := by
    unfold readBounded read
    cases valid : a.checkHomoiconicArenaValid with
    | false => cases fitsBudget a h.val limit <;> rfl
    | true =>
      have v := (HomoiconicArena.checkHomoiconicArenaValid_iff a).mp valid
      rw [readOccurrenceBounded_eq _ _ _ v h.isLt]
      cases fitsBudget a h.val limit <;> rfl
  rw [eq]
  constructor
  · intro ok
    split at ok
    · rename_i fit
      obtain ⟨rep,yes⟩ := (read_iff _ _ _ _).mp ok
      obtain ⟨v,g⟩ := rep
      exact ⟨⟨v,g⟩,yes,(fitsBudget_iff g limit).mp fit⟩
    · cases ok
  · rintro ⟨⟨v,g⟩,yes,room⟩
    rw [ite_eq_left ((fitsBudget_iff g limit).mpr room)]
    exact (read_iff _ _ _ _).mpr ⟨⟨v,g⟩,yes⟩

/-- Pin a caller-supplied program, even when two different programs
have the same scope and both pass the export policy. -/
@[expose] def readExpected (a : HomoiconicArena) (h : RefIn a) (j : Scope Sig)
    (expected : Body j) : Option (Body j) :=
  let target := (quoteTree j expected).val
  (readBounded a h j (nodeCount24 target)).bind fun actual =>
    if sameTree (quoteTree j actual).val target then some actual else none

theorem readExpected_iff (a : HomoiconicArena) (h : RefIn a) (j : Scope Sig)
    (t u : Body j) :
    readExpected a h j t = some u ↔ Rep a h j t ∧ Admit j t ∧ u = t := by
  unfold readExpected
  dsimp only
  rw [Option.bind_eq_some_iff]
  constructor
  · rintro ⟨x,hx,ok⟩
    split at ok
    · rename_i eq
      have same : x = t := by
        apply Option.some.inj
        rw [← candidate_quoteTree j x, ← candidate_quoteTree j t, (sameTree_iff _ _).mp eq]
      subst x
      cases ok
      have yes := (readBounded_iff _ _ _ _ _).mp hx
      exact ⟨yes.1,yes.2.1,rfl⟩
    · cases ok
  · rintro ⟨rep,yes,hu⟩
    subst u
    exact ⟨t,(readBounded_iff _ _ _ _ _).mpr ⟨rep,yes,Nat.le_refl _⟩,
      ite_eq_left ((sameTree_iff _ _).mpr rfl)⟩

/-- Public execution preserves traps, machine state and the observation
trace. Resource exhaustion during decoding gives no execution. -/
@[expose] def runPublic (a : HomoiconicArena) (h : RefIn a) (j : Scope Sig)
    (limit : Nat) (φ : PhiEnv j.phi) (δ : DeltaEnv j.delta) (st : MachineState) :
    Option (StepOutcome j.result.denote × StepObs) :=
  if j.label = .pub then
    (readBounded a h j limit).map fun t => evalSem φ δ st t
  else none

def runPublicFast (a : HomoiconicArena) (h : RefIn a) (j : Scope Sig)
    (limit : Nat) (φ : PhiEnv j.phi) (δ : DeltaEnv j.delta) (st : MachineState) :
    Option (StepOutcome j.result.denote × StepObs) :=
  if j.label = .pub then
    if a.checkHomoiconicArenaValid then
      (readOccurrenceBounded a h.val limit).bind fun x => (WordRead.execute j φ δ st x).val
    else none
  else none

@[csimp] theorem runPublic_csimp : @runPublic = @runPublicFast := by
  funext S _ _ a h j limit φ δ st
  unfold runPublic runPublicFast readBounded
  split
  · split
    · cases readOccurrenceBounded a h.val limit with
      | none => rfl
      | some x => exact (WordRead.execute j φ δ st x).property.symm
    · rfl
  · rfl

theorem runPublic_iff (a : HomoiconicArena) (h : RefIn a) (j : Scope Sig)
    (limit : Nat) (φ : PhiEnv j.phi) (δ : DeltaEnv j.delta) (st : MachineState)
    (out : StepOutcome j.result.denote × StepObs) :
    runPublic a h j limit φ δ st = some out ↔
      j.label = .pub ∧ ∃ t : Body j, Rep a h j t ∧ Admit j t ∧
        nodeCount24 (quoteTree j t).val ≤ limit ∧ evalSem φ δ st t = out := by
  unfold runPublic
  split
  · rename_i pub
    simp only [pub, true_and, Option.map_eq_some_iff, readBounded_iff, and_assoc]
  · rename_i hidden
    simp only [hidden, false_and, reduceCtorEq]

/-- Intern a derivation independently of the export policy. A rejected
program can be inspected but never returned by the standard decoder. -/
@[expose] def quoteBody (j : Scope Sig) (t : Body j) (a : HomoiconicArena) :
    Option (HomoiconicArena × Nat) :=
  if a.checkHomoiconicArenaValid then
    (a.internAnnotatedNode (quoteTree j t).val).map fun r => (r.1,r.2.toNat)
  else none

@[expose] def Fits (a : HomoiconicArena) (j : Scope Sig) (t : Body j) : Prop :=
  a.nodes.size + nodeCount24 (quoteTree j t).val < 2147483648

/-- Every successful insertion, including a hit in a nearly full arena,
establishes the representation relation. -/
theorem quoteBody_sound {a₀ : HomoiconicArena} {i : Nat}
    (ok : quoteBody j t a₀ = some (a,i)) :
    a.Valid ∧ a₀.Extends a ∧ ∃ hi : i < a.nodes.size, Rep a ⟨i,hi⟩ j t := by
  unfold quoteBody at ok
  split at ok
  · rename_i valid
    have v := (HomoiconicArena.checkHomoiconicArenaValid_iff _).mp valid
    obtain ⟨⟨b,r⟩,hin,eq⟩ := Option.map_eq_some_iff.mp ok
    cases eq
    obtain ⟨vb,ext,lt,back⟩ := HomoiconicArena.internAnnotatedNode_roundtrip _ v hin
    exact ⟨vb,ext,lt,⟨vb,(graphAt_iff vb lt _).mpr back⟩⟩
  · cases ok

/-- Sufficient room is computed solely from the source and the starting
size. The resulting reference need not be the last slot. -/
theorem quoteBody_total (j : Scope Sig) (t : Body j) (a₀ : HomoiconicArena)
    (v : a₀.Valid) (room : Fits a₀ j t) :
    ∃ a, ∃ h : RefIn a, quoteBody j t a₀ = some (a,h.val) ∧
      a.Valid ∧ a₀.Extends a ∧ Rep a h j t := by
  obtain ⟨b,r,hin,vb,ext,lt,graph⟩ := (quoteTree j t).intern_graph v room
  refine ⟨b,⟨r.toNat,lt⟩,?_,vb,ext,⟨vb,graph⟩⟩
  rw [quoteBody, ite_eq_left ((HomoiconicArena.checkHomoiconicArenaValid_iff _).mpr v),
    hin, Option.map_some]

theorem quoteAdmitted_total_and_rep (j : Scope Sig) (t : Body j)
    (admit : Admit j t) (a₀ : HomoiconicArena) (v : a₀.Valid) (room : Fits a₀ j t) :
    ∃ a, ∃ h : RefIn a, quoteBody j t a₀ = some (a,h.val) ∧ a.Valid ∧ Rep a h j t ∧
      ∃ u, (arenaDecoder Sig).read a h j = some u ∧ SameRun (j := j) t u := by
  obtain ⟨a,h,hit,valid,_,rep⟩ := quoteBody_total j t a₀ v room
  exact ⟨a,h,hit,valid,rep,(arenaDecoder Sig).totalOnImage a h j t valid rep admit⟩

theorem quoteAdmitted_exists (j : Scope Sig) (t : Body j) (admit : Admit j t)
    (room : Fits .empty j t) :
    ∃ a, ∃ h : RefIn a, a.Valid ∧ Rep a h j t ∧ (arenaDecoder Sig).read a h j = some t := by
  obtain ⟨a,h,_,v,_,rep⟩ := quoteBody_total j t .empty HomoiconicArena.empty_valid room
  exact ⟨a,h,v,rep,(read_iff a h j t).mpr ⟨rep,admit⟩⟩


private theorem commitFits :
    Fits .empty Examples.commitScope (Examples.commit .localProver 17) := by
  unfold Fits
  decide +kernel

/-- A complete public call at a genuinely open root. It exercises both
the budget boundary and the exact-code check. The decoded commitment
returns the caller's word and absorbs the tag and phase into the trace. -/
theorem open_commit_export :
    let t := Examples.commit .localProver 17
    let j := Examples.commitScope
    let limit := nodeCount24 (quoteTree j t).val
    Fits .empty j t ∧ ∃ a, ∃ h : RefIn a,
      quoteBody j t .empty = some (a,h.val) ∧ a.Valid ∧ Rep a h j t ∧
      readExpected a h j t = some t ∧
      (∀ (value : BitVec 64) (st : MachineState),
        let words := 17 :: UInt64.ofNat (3 + st.phaseOffset) ::
          (Ty.word (Sig := stdAlgSig) 64).encodeWords value
        runPublic a h j limit (.cons (ty := .word 64) (sec := .pub) value .nil) .nil st =
          some (.ok value {st with transcript := st.transcript ++ words},
            {StepObs.empty with transcriptCount := words.length})) := by
  intro t j limit
  have admit : Admit j t := Examples.commit_admit _ _
  obtain ⟨a,h,ok,v,_,rep⟩ := quoteBody_total Examples.commitScope
    (Examples.commit .localProver 17) .empty HomoiconicArena.empty_valid commitFits
  refine ⟨commitFits,a,h,ok,v,rep,(readExpected_iff _ _ _ _ _).mpr ⟨rep,admit,rfl⟩,?_⟩
  intro value st
  exact (runPublic_iff _ _ _ _ _ _ _ _).mpr
    ⟨rfl,t,rep,admit,Nat.le_refl _,Examples.commit_run 17 value st⟩

/-- A resident program retains its insertion receipt. The decoder can
recover the root judgment directly from the successful insertion. -/
structure StoredBody (j : Scope Sig) (t : Body j) where
  base : HomoiconicArena
  arena : HomoiconicArena
  root : RefIn arena
  inserted : quoteBody j t base = some (arena,root.val)
  accepted : Admit j t

theorem StoredBody.rep (p : StoredBody j t) : Rep p.arena p.root j t := by
  obtain ⟨_,_,_,g⟩ := quoteBody_sound p.inserted
  exact g

/-- A receipt suffices for a fresh read, independently of the writer. -/
theorem StoredBody.reload (p : StoredBody j t) :
    ∃ u, read p.arena p.root j = some u ∧ SameRun (j := j) t u :=
  totalOnImage p.arena p.root j t (quoteBody_sound p.inserted).1 p.rep p.accepted

/-- Compare an actual reader result with the writer's source. Both syntax
and all observations must agree, even for open code. -/
theorem StoredBody.check (p : StoredBody j t)
    (u : {u : Body j // read p.arena p.root j = some u}) :
    p.base.Extends p.arena ∧
    p.arena.unfoldNode24 p.arena.nodes.size p.root.val = some (quoteTree j t).val ∧
    t = u.val ∧ SameRun (j := j) t u.val :=
  ⟨(quoteBody_sound p.inserted).2.1, Rep.unfold p.rep,
    Rep.unique p.rep (exactRead _ _ _ _ u.property).2.1,
    coherent _ _ _ _ _ (quoteBody_sound p.inserted).1 p.rep
      (exactRead _ _ _ _ u.property).2.1 p.accepted (exactRead _ _ _ _ u.property).2.2⟩

/-- Export the open commitment, reload it from its receipt, and compare
to the independent image guarantee for a fresh arena. -/
theorem open_commit_replay :
    let j := Examples.commitScope
    let t := Examples.commit .localProver 17
    ∃ p : StoredBody j t, p.base = .empty ∧ p.base.Extends p.arena ∧
      ∃ u, read p.arena p.root j = some u ∧ t = u ∧ SameRun (j := j) t u ∧
        ∃ a, ∃ h : RefIn a, a.Valid ∧ Rep a h j t ∧ stdArenaDecoder.read a h j = some u := by
  obtain ⟨a,h,hit,_,_,_⟩ := quoteAdmitted_total_and_rep Examples.commitScope
    (Examples.commit .localProver 17) (Examples.commit_admit _ _) .empty
    HomoiconicArena.empty_valid open_commit_export.1
  let p : StoredBody Examples.commitScope (Examples.commit .localProver 17) :=
    ⟨.empty,a,h,hit,Examples.commit_admit _ _⟩
  obtain ⟨u,readback,_⟩ := p.reload
  obtain ⟨ext,_,eq,run⟩ := p.check ⟨u,readback⟩
  refine ⟨p,rfl,ext,u,readback,eq,run,?_⟩
  change Examples.commit .localProver 17 = u at eq
  rw [← eq]
  exact quoteAdmitted_exists Examples.commitScope (Examples.commit .localProver 17)
    (Examples.commit_admit _ _) open_commit_export.1

end Aurora.Core.ArenaDecoder
end
