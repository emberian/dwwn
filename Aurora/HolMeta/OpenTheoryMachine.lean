module

public import Aurora.HolMeta.OpenTheoryRules

public section
namespace Aurora.HolMeta
set_option backward.match.sparseCases false

variable {I : List Sequent}

@[expose] def covers (xs ys : List Term) : Bool :=
  xs.all fun x => ys.any fun y => decide (y = x)

theorem covers_mem {xs ys : List Term} (h : covers xs ys = true)
    (p : Term) (hp : p ∈ xs) : p ∈ ys := by
  obtain ⟨y, hy, e⟩ := List.any_eq_true.mp (List.all_eq_true.mp h p hp)
  exact of_decide_eq_true e ▸ hy

/-- Hypotheses are sets. Declaring fewer than the actual dependencies is forbidden. -/
@[expose] def Checked.restate (a : Checked I) (q : Sequent) : Option (Checked I) :=
  if q.wf && covers q.hyps a.stmt.hyps then
    if h : covers a.stmt.hyps q.hyps = true then
      if hc : q.concl = a.stmt.concl then
        some ⟨q, by
          intro M hi ρ hs
          rw [hc]
          exact a.sound M hi ρ fun p hp => hs p (covers_mem h p hp)⟩
      else none
    else none
  else none


/-- Keep one copy of each live hypothesis when proof sharing brings the
same assumptions into both premises. Otherwise self-composition of
a shared theorem can double the hypothesis list at every step. -/
@[expose] def Checked.normalize (a : Checked I) : Checked I :=
  ⟨⟨a.stmt.hyps.eraseDups, a.stmt.concl⟩, by
    intro M hi ρ hs
    exact a.sound M hi ρ fun p hp => hs p (List.mem_eraseDups.mpr hp)⟩

@[expose] def matchesImport (q p : Sequent) : Bool :=
  decide (q.concl = p.concl) && covers q.hyps p.hyps && covers p.hyps q.hyps

@[expose] def importRule (I : List Sequent) (q : Sequent) : Option (Checked I) :=
  if h : I.any (matchesImport q) = true then
    some ⟨q, by
      intro M hi ρ hs
      obtain ⟨p,hp,e⟩ := List.any_eq_true.mp h
      simp only [matchesImport, Bool.and_eq_true, decide_eq_true_eq] at e
      rw [e.1.1]
      exact hi p hp ρ fun x hx => hs x (covers_mem e.2 x hx)⟩
  else none

/-- Every entry has a semantic invariant. Only the sequent is present at runtime.
The parser assigns consecutive slots, independently of external dictionary keys. -/
structure ReplayState (I : List Sequent) where
  stack : List (Checked I) := []
  saved : Array (Checked I) := #[]
  revExports : List (Checked I) := []

@[expose] def ReplayState.push (s : ReplayState I) (a : Checked I) : ReplayState I :=
  { s with stack := a :: s.stack }

@[expose] def replayStep (s : ReplayState I) (cmd : Cmd) : Option (ReplayState I) := do
  match cmd with
  | .keep slot =>
    let a :: xs := s.stack | none
    guard (slot = s.saved.size)
    return { s with stack := xs, saved := s.saved.push a }
  | .load slot => return s.push (← s.saved[slot]?)
  | .thm q =>
    let a :: xs := s.stack | none
    let b ← a.restate q
    return { s with stack := xs, revExports := b :: s.revExports }
  | .axiomOf q =>
    guard q.wf
    return s.push (← importRule I q).normalize
  | .assume x =>
    guard x.formula
    return s.push ⟨⟨[x],x⟩,fun _ _ _ hs => hs x List.mem_cons_self⟩
  | .refl x =>
    guard x.wf
    return s.push (EquationProof.checked ⟨[], x, x, rfl, fun _ _ _ _ => rfl⟩)
  | .defineConst n x =>
    guard (x.wf && x.closedUnder [])
    return s.push (EquationProof.checked ⟨[], .defined n x, x, rfl, fun _ _ _ _ => rfl⟩)
  | .betaConv x =>
    guard x.wf
    let .app (.abs n t b) u := x | none
    return s.push (← betaRule (n,t) b u)
  | .absThm n t =>
    let a :: xs := s.stack | none
    return { s with stack := (← absRule (n,t) (← a.asEq)) :: xs }
  | .subst pairs =>
    let a :: xs := s.stack | none
    return { s with stack := (← substMany a pairs).normalize :: xs }
  | .trans | .appThm | .eqMp | .deductAntisym =>
    let b :: a :: xs := s.stack | none
    let c ← match cmd with
      | .trans => do transRule (← a.asEq) (← b.asEq)
      | .appThm => do appRule (← a.asEq) (← b.asEq)
      | .eqMp => do eqMpRule (← a.asEq) b
      | .deductAntisym => deductRule a b
      | _ => none
    return { s with stack := c.normalize :: xs }

@[expose] def replay (imports : List Sequent) (cmds : List Cmd) : Option (List Sequent) := do
  let s ← cmds.foldlM replayStep ({} : ReplayState imports)
  guard s.stack.isEmpty
  return s.revExports.reverse.map Checked.stmt

theorem replay_sound {imports cmds exports} (h : replay imports cmds = some exports)
    (M : HolModel) (hi : ∀ q ∈ imports, Valid M q) : ∀ q ∈ exports, Valid M q := by
  unfold replay at h
  cases e : cmds.foldlM replayStep ({} : ReplayState imports) with
  | none => rw [e] at h; cases h
  | some s =>
    rw [e] at h
    change (do
      guard s.stack.isEmpty
      return s.revExports.reverse.map Checked.stmt) = some exports at h
    cases he : s.stack.isEmpty with
    | false =>
      rw [he] at h
      cases h
    | true =>
      rw [he] at h
      change some (s.revExports.reverse.map Checked.stmt) = some exports at h
      cases h
      intro q hq
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hq
      exact a.sound M hi

/-- Swapping variables must not collapse both to the second substitution's target. -/
theorem replay_simultaneous_swap :
    let x := Term.var [120] .bool
    let y := Term.var [121] .bool
    let p := equation x y
    let q : Sequent := ⟨[equation y x], equation y x⟩
    replay [] [.assume p, .subst [(([120],.bool),y), (([121],.bool),x)], .thm q] =
      some [q] := by
  rfl

/-- An attempted instantiation of x by y below λy would capture y. -/
theorem replay_capture_rejected :
    let x := Term.var [120] .bool
    let y := Term.var [121] .bool
    replay [] [.refl (.abs [121] .bool x), .subst [(([120],.bool),y)], .keep 0] = none := by
  rfl

theorem replay_bad_eqMp_rejected :
    let x := Term.var [120] .ind
    let y := Term.var [121] .bool
    replay [] [.refl x, .assume y, .eqMp, .keep 0] = none := by
  rfl

end Aurora.HolMeta
end
