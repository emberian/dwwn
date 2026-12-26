import Aurora.Core.DependentTyping.Checker
import Aurora.Core.ArenaDecoder

/- Build as a native executable. Each row times only a call on prebuilt inputs
and a result check. Use --deep to exercise sharing beyond the timing range. -/
open Aurora.Prelude Aurora.Core Aurora.Core.ABT Aurora.Core.Judge
open Aurora.Core.DependentTyping Aurora.Core.Syntax Aurora.Core.ArenaDecoder

namespace CoreScaling

def state : MachineState :=
  {pc := 0, regs := fun _ => 0, mem := fun _ _ => 0, transcript := [], squeezeCursor := 0, meter := 3}

def iter {α : Type} (d : Nat) (x : α) (f : α → α) := (List.range d).foldl (fun acc _ => f acc) x

def refAt (i : Nat) : ABT := .node (.Const ⟨i,false,.M0⟩) .nil

def env : Aurora.Core.ABT.GlobalEnv
  | 0 => some (mkPrimLit 1,false)
  | i+1 => some (mkPrimBin .add (refAt i) (refAt i), false)

def checkTy (E : Aurora.Core.ABT.GlobalEnv) (d : Nat) (t A : ABT) : Bool :=
  match inferCore E emptyUnfoldSet 1 [] .one .M0 (4*d+12) t with
  | some (B, []) => abtEq B A
  | _ => false

def kernel (d : Nat) : HomoiconicArena × CamHandle :=
  iter d (HomoiconicArena.empty.internNode24 (.opNode (.kernel (.Prim64 (.lit 1))) []))
    fun (a,h) => a.internNode24 (.opNode (.kernel (.Prim64 (.bin .add))) [(0,h.toNat),(0,h.toNat)])

abbrev scope : Scope stdAlgSig := ⟨[],[],0,0,.word 64,.pub⟩
def base : Body scope := .ret (Nat.le_refl _) (.litWord 1#64 .nil)

/-- Insert the wire fields and nodes directly so setup never expands a tree. -/
def encoded (d : Nat) : Option (HomoiconicArena × CamHandle) := do
  let (a,v) ← HomoiconicArena.empty.internAnnotatedNode (pack (1 : Nat)).val
  let (a,s) ← a.internAnnotatedNode (pack scope).val
  let (a,k) ← a.internAnnotatedNode (packSplit (SplitCtx.nil (Sig := stdAlgSig))).val
  let (a,x) := iter d (a.internNode24 (.opNode (.kernel (.Prim64 (.lit 1))) []))
    fun (b,h) =>
      let (c,p) := b.internNode24 (.opNode (.kernel (.Prim64 (.bin .add))) [(0,h.toNat),(0,h.toNat)])
      c.internNode24 (.opNode (.kernel (.Con 49 2)) [(0,k.toNat),(0,p.toNat)])
  let (a,t) := a.internNode24 (.opNode (.kernel (.Con 100 1)) [(0,x.toNat)])
  return a.internNode24 (.opNode (.kernel (.Con 120 3)) [(0,v.toNat),(0,s.toNat),(0,t.toNat)])

def leftSpine : Nat → ABT → Bool
  | 0, t => asPrimLit64? t == some 1
  | d+1, .node (.Prim64 (.bin .add)) (.cons _ a (.cons _ _ .nil)) => leftSpine d a
  | _, _ => false

/-- A balanced tree with 2^d distinct leaves, so that no subterm is shared. -/
def wideTree : Nat → Nat → ABT
  | 0, off => .bvar off
  | d+1, off => mkPrimBin .add (wideTree d off) (wideTree d (off + 2^d))

def corner (right : Bool) : Nat → ABT → Option ABT
  | 0, t => some t
  | d+1, .node (.Prim64 (.bin .add)) (.cons _ a (.cons _ b .nil)) =>
    corner right d (if right then b else a)
  | _+1, _ => none

def result (d : Nat) : Option ArenaRun → Bool
  | some (.ok w st, obs) => w.toNat == 2^d % 2^64 && st.meter == 3 && obs.memAccesses.isEmpty
  | _ => false

@[noinline] def once (f : Unit → Bool) : IO Nat := do
  let t ← IO.monoNanosNow
  unless f () do throw <| IO.userError "incorrect result"
  return (← IO.monoNanosNow) - t

@[noinline] def bench (name : String) (d : Nat) (f : Unit → Bool) : IO Unit := do
  let first ← once f
  let reps := if first > 20000000 then 1 else if first > 1000000 then 3 else 21
  let mut times := #[first]
  for _ in [1:reps] do times := times.push (← once f)
  IO.println s!"TIME {name} {d} {(times.qsort (· < ·))[reps/2]!} ns {reps} trials"
  (← IO.getStdout).flush

def checker (d : Nat) : IO Unit := do
  let r := mkRefl mkUnitTy mkStar
  let m := mkEq mkUnitTy mkStar mkStar
  let e := iter d r fun t => mkEqElim t m r
  let c := iter d mkStar fun t => mkCut .pos mkStar mkUnitTy t
  let entries := (Array.range (d+1)).map env
  let E : Aurora.Core.ABT.GlobalEnv := fun i => entries[i]?.join
  let g := refAt d
  bench "elimEq" d fun _ => checkTy emptyGlobalEnv d e m
  bench "cut" d fun _ => checkTy emptyGlobalEnv d c mkUnitTy
  bench "global" d fun _ => checkTy E d g mkWord64Ty
  bench "unfold" d fun _ =>
    asPrimLit64? (evalControlled E emptyUnfoldSet (4*d+12) g) == some (UInt64.ofNat (2^d))

def arena (d : Nat) : IO Unit := do
  let (a,h) := kernel d
  let t := iter d (ABT.bvar 0) fun x => mkPrimBin .add x x
  let some (b,g) := encoded d | throw <| IO.userError "wire interning"
  let i := g.toNat
  if hi : i < b.nodes.size then
    let j : RefIn b := ⟨i,hi⟩
    let limit := nodeCount24 (quoteTree scope base).val + 6 * (2^d-1)
    unless a.nodes.size == d+1 && b.checkHomoiconicArenaValid &&
        fitsBudget b i limit && !fitsBudget b i (limit-1) do
      throw <| IO.userError s!"bad fixture at {d}, limit {limit}"
    IO.println s!"INPUT {d} kernel {a.nodes.size} wire {b.nodes.size} limit {limit}"
    bench "subst" d fun _ => leftSpine d (substAt 0 (mkPrimLit 1) t)
    let w := wideTree (min d 20) 0
    bench "substWide" (min d 20) fun _ =>
      let u := substAt 0 (mkPrimLit 1) w
      corner false (min d 20) u == some (mkPrimLit 1) && corner true (min d 20) u == some (.bvar (2^(min d 20) - 2))
    bench "readAt" d fun _ => (a.readAt a.nodes.size h.toNat).any (leftSpine d)
    bench "evalPublicArena" d fun _ => result d (evalPublicArena? state a h)
    bench "readDag" d fun _ => (readDagBounded b i (i+1)).isSome
    bench "read" d fun _ => (Aurora.Core.ArenaDecoder.read b j scope).isSome
    bench "runPublic" d fun _ => result d (runPublic b j scope limit .nil .nil state)
    unless (runPublic b j scope (limit-1) .nil .nil state).isNone do
      throw <| IO.userError "short budget accepted"
  else throw <| IO.userError "bad root"

end CoreScaling

def main (args : List String) : IO Unit := do
  if args.contains "--deep" then
    CoreScaling.checker 40
    CoreScaling.arena 40
  else
    for d in [8,12,16,20] do CoreScaling.checker d
    for d in [10,14,18,22] do CoreScaling.arena d
