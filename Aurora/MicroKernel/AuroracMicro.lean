module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.JudgeSpec

/-!
# AURM v2 binary verifier

The CAM section carries ArenaNode24 directly. Each operator uses the canonical
AuroraOp fields and valence. The remaining sections use little-endian v1
layouts with two new conversion opcodes. The byte verifier lowers to the core
conversion and derivation checkers. The C implementation uses flat handles.
-/

public section

namespace Aurora.MicroKernel.AuroracMicro

open Aurora.Core
open Aurora.Core.ABT
open Aurora.Core.Judge

/-! ## 1. `AURM` v2 Constants, Wire AST, & SpaceBank Quota -/

@[expose] def AURM_MAGIC : UInt32 := 0x4D525541
@[expose] def AURM_VERSION : Nat := 2
@[expose] def AURM_MAX_ARENA_BYTES : Nat := 153600

@[expose] def MAX_CAM_NODES : Nat := 256
@[expose] def MAX_ENV_ENTRIES : Nat := 64
@[expose] def MAX_CONV_STEPS : Nat := 256
@[expose] def MAX_GNODES : Nat := 256
@[expose] def MAX_RULES : Nat := 32
@[expose] def MAX_DERIV_STEPS : Nat := 256
@[expose] def MAX_BINDS_PER_STEP : Nat := 16
@[expose] def MAX_ARITY : Nat := 8
@[expose] def MAX_SCHEMA_DEPTH : Nat := 16


/-- Use the shared arena representation, including scopes, weights and hidden leaves. -/
abbrev AurmCamNode := ArenaNode24

/-- One authoritative environment entry: `.envSealed` is owned by `GlobalEnv` (call-site
`callsiteSealed` bits on `Const` are never trusted). -/
structure AurmEnvEntry where
  symId         : Nat
  bodyH         : Nat
  envSealed     : Bool
  unfoldAllowed : Bool
  deriving DecidableEq, Repr, Inhabited

/-- Flat `ConvTape` step opcode in the `AURM` v2 wire format. -/
inductive AurmConvStep where
  | refl (nodeH : Nat)
  | symm (prevIdx : Nat)
  | trans (leftIdx rightIdx : Nat)
  | prim64Bin (op : BinPrim64) (lhsH rhsH : Nat)
  | deltaUnfold (lhsH rhsH : Nat)
  | betaCut (lhsH rhsH : Nat)
  | sweepCong (lhsH rhsH : Nat)
  | normEval (lhsH rhsH fuel : Nat)
  | congKids (lhsH rhsH : Nat) (indices : List Nat)
  | normPolyEq (lhsH rhsH : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- Decoded `AURM` v2 self-contained verification bundle. -/
structure AurmBundle where
  maxTrust       : ExecModel
  maxArenaBytes  : Nat
  lobBudget      : Nat
  camNodes       : Array AurmCamNode
  envEntries     : Array AurmEnvEntry
  targetConvLhsH : Nat
  targetConvRhsH : Nat
  convSteps      : Array AurmConvStep
  groundArena    : GroundArena
  rules          : List RuleSchema
  targetConclH   : Nat
  derivSteps     : Array DerivTapeEntry

/-! ## 2. Enum Tag Codecs & Canonical Little-Endian `ByteArray` Reader / Writer -/

@[expose] def execModelToU8 : ExecModel → UInt8
  | .kernelOnly => 0
  | .leanKernel => 1
  | .compiledExtractor => 2
  | .externalFFI => 3
  | .unverifiedHint => 4

@[expose] def execModelOfU8 : UInt8 → Option ExecModel
  | 0 => some .kernelOnly
  | 1 => some .leanKernel
  | 2 => some .compiledExtractor
  | 3 => some .externalFFI
  | 4 => some .unverifiedHint
  | _ => none

@[expose] def binPrim64ToU8 : BinPrim64 → UInt8
  | .add => 0
  | .sub => 1
  | .mul => 2
  | .bitXor => 3
  | .bitAnd => 4

@[expose] def binPrim64OfU8 : UInt8 → Option BinPrim64
  | 0 => some .add
  | 1 => some .sub
  | 2 => some .mul
  | 3 => some .bitXor
  | 4 => some .bitAnd
  | _ => none

@[expose] def rdU8 (bs : ByteArray) (pos : Nat) : Option (UInt8 × Nat) :=
  match bs[pos]? with
  | some b => some (b, pos + 1)
  | none => none

@[expose] def rdU16 (bs : ByteArray) (pos : Nat) : Option (Nat × Nat) :=
  match bs[pos]?, bs[pos + 1]? with
  | some b0, some b1 => some (b0.toNat + b1.toNat * 256, pos + 2)
  | _, _ => none

@[expose] def rdU32 (bs : ByteArray) (pos : Nat) : Option (Nat × Nat) :=
  match bs[pos]?, bs[pos + 1]?, bs[pos + 2]?, bs[pos + 3]? with
  | some b0, some b1, some b2, some b3 =>
    some (b0.toNat + b1.toNat * 256 + b2.toNat * 65536 + b3.toNat * 16777216, pos + 4)
  | _, _, _, _ => none

@[expose] def rdU64 (bs : ByteArray) (pos : Nat) : Option (UInt64 × Nat) :=
  match rdU32 bs pos with
  | none => none
  | some (lo, p1) =>
    match rdU32 bs p1 with
    | none => none
    | some (hi, p2) =>
      some (UInt64.ofNat lo ||| (UInt64.ofNat hi <<< 32), p2)

@[expose] def wrU8 (bs : ByteArray) (v : UInt8) : ByteArray :=
  bs.push v

@[expose] def wrU16 (bs : ByteArray) (v : Nat) : ByteArray :=
  let b0 := UInt8.ofNat (v % 256)
  let b1 := UInt8.ofNat ((v / 256) % 256)
  (bs.push b0).push b1

@[expose] def wrU32 (bs : ByteArray) (v : Nat) : ByteArray :=
  let bs := wrU16 bs (v % 65536)
  wrU16 bs ((v / 65536) % 65536)

@[expose] def wrU64 (bs : ByteArray) (v : UInt64) : ByteArray :=
  let lo := (v &&& 0xFFFFFFFF).toNat
  let hi := (v >>> 32).toNat
  wrU32 (wrU32 bs lo) hi

@[expose] def decodeListWith {α : Type} (f : Nat → Option (α × Nat)) :
    Nat → Nat → List α → Option (List α × Nat)
  | 0, pos, acc => some (acc.reverse, pos)
  | rem + 1, pos, acc =>
    match f pos with
    | none => none
    | some (x, p1) => decodeListWith f rem p1 (x :: acc)

/-- A small immediate is one byte. Larger immediates use the unique escape + u64 form. -/
@[expose] def rdWord (bs : ByteArray) (p : Nat) : Option (UInt64 × Nat) := do
  let (v, q) ← rdU8 bs p
  if v < 255 then return (v.toUInt64, q)
  let (w, r) ← rdU64 bs q
  guard (w ≥ 255)
  return (w, r)

@[expose] def wrWord (bs : ByteArray) (v : UInt64) : ByteArray :=
  if v < 255 then bs.push v.toUInt8 else wrU64 (bs.push 255) v

/-- Re-encoding checks every enum, Boolean and narrowing conversion. Bound
all arity fields before computing valences that replicate a scope. -/
@[expose] def opOfWords (ws : List UInt64) : Option AuroraOp := do
  let fields := ws.map UInt64.toNat
  let op ← AuroraOp.readFields fields
  guard (op.fields == fields)
  match op with
  | .kernel (.Coh n) | .kernel (.Data _ n) | .kernel (.Con _ n)
  | .kernel (.Codata _ n) | .kernel (.Obs _ n) => guard (n ≤ 255)
  | _ => pure ()
  return op

/-- Scalar prefix and optional continuation words for the nine extension families. -/
@[expose] def AurmCamNode.extOp (tag24 : UInt8) (payload : UInt64) (kids : Array Nat)
    (extra : List UInt64 := []) : Option AurmCamNode := do
  guard (16 ≤ tag24 && tag24 ≤ 24)
  let op ← opOfWords (tag24.toUInt64 :: payload :: extra)
  guard (kids.size == op.valence.length)
  return .opNode op (op.valence.zip kids.toList) 1 false

@[expose] def camKids : AurmCamNode → List (Nat × Nat)
  | .bvar .. => []
  | .opNode _ ks _ _ => ks

@[expose] def camNodeChildrenLt (idx : Nat) (node : AurmCamNode) : Bool :=
  (camKids node).all fun edge => edge.2 < idx

@[expose] def rdEdge (bs : ByteArray) (p : Nat) : Option ((Nat × Nat) × Nat) := do
  let (k, q) ← rdWord bs p
  let (h, r) ← rdU16 bs q
  return ((k.toNat, h), r)

/-- v2 frame: word count, operator words (tag first), weight, hidden bit, arity,
then pairs of scope size and u16 handle. Tag zero denotes a variable. -/
@[expose] def decodeCamNode (bs : ByteArray) (p : Nat) : Option (AurmCamNode × Nat) := do
  let (n, p) ← rdU16 bs p
  let (ws, p) ← decodeListWith (rdWord bs) n p []
  let (w, p) ← rdWord bs p
  let (h, p) ← rdU8 bs p
  guard (h ≤ 1)
  let (ar, p) ← rdU8 bs p
  let (kids, p) ← decodeListWith (rdEdge bs) ar.toNat p []
  match ws with
  | [0, v] =>
    guard (ar == 0 && w == 1)
    return (.bvar v.toNat (h == 1), p)
  | _ =>
    let op ← opOfWords ws
    guard (op.valence == kids.map Prod.fst)
    return (.opNode op kids w (h == 1), p)

@[expose] def decodeCamNodesLoop (bs : ByteArray) :
    Nat → Nat → Array AurmCamNode → Option (Array AurmCamNode × Nat)
  | 0, pos, acc => some (acc, pos)
  | rem + 1, pos, acc => do
    let (nd, p) ← decodeCamNode bs pos
    guard (camNodeChildrenLt acc.size nd)
    decodeCamNodesLoop bs rem p (acc.push nd)

@[expose] def camFrame (nd : AurmCamNode) : List UInt64 × UInt64 × Bool :=
  match nd with
  | .bvar v h => ([0, v.toUInt64], 1, h)
  | .opNode op _ w h => (op.fields.map Nat.toUInt64, w, h)

@[expose] def encodeCamNode (bs : ByteArray) (nd : AurmCamNode) : ByteArray :=
  let (ws, weight, hid) := camFrame nd
  let kids := camKids nd
  let bs := ws.foldl wrWord (wrU16 bs ws.length)
  let bs := wrU8 (wrU8 (wrWord bs weight) (if hid then 1 else 0)) kids.length.toUInt8
  kids.foldl (fun acc (k, h) => wrU16 (wrWord acc k.toUInt64) h) bs

/-- Fail closed if a source natural, list length or handle does not fit the wire. -/
@[expose] def encodeArena? (arena : HomoiconicArena) : Option ByteArray := do
  guard (arena.nodes.size ≤ MAX_CAM_NODES)
  let bs := arena.nodes.foldl encodeCamNode (wrU16 .empty arena.nodes.size)
  let (ns, stop) ← decodeCamNodesLoop bs arena.nodes.size 2 #[]
  guard (stop == bs.size && decide (ns = arena.nodes))
  return bs

@[expose] def decodeEnvLoop (bs : ByteArray) (camCnt : Nat) :
    Nat → Nat → Array AurmEnvEntry → Option (Array AurmEnvEntry × Nat)
  | 0, pos, acc => some (acc, pos)
  | rem + 1, pos, acc =>
    match rdU32 bs pos with
    | none => none
    | some (sid, p1) =>
      match rdU16 bs p1 with
      | none => none
      | some (bodyH, p2) =>
        match rdU8 bs p2 with
        | none => none
        | some (esU, p3) =>
          match rdU8 bs p3 with
          | none => none
          | some (uaU, p4) =>
            if bodyH < camCnt && esU ≤ 1 && uaU ≤ 1 &&
               !(acc.toList.any (fun prev => prev.symId == sid)) then
              let entry : AurmEnvEntry :=
                { symId := sid, bodyH := bodyH,
                  envSealed := (esU == 1), unfoldAllowed := (uaU == 1) }
              decodeEnvLoop bs camCnt rem p4 (acc.push entry)
            else
              none

@[expose] def decodeConvStep (bs : ByteArray) (camCnt pos : Nat) :
    Option (AurmConvStep × Nat) := do
  let (tag, p) ← rdU8 bs pos
  let (op, p) ← if tag == 3 then rdU8 bs p else some (0, p)
  let (l, p) ← rdU16 bs p
  if tag == 0 then
    guard (l < camCnt)
    return (.refl l, p)
  if tag == 1 then return (.symm l, p)
  let (r, p) ← rdU16 bs p
  if tag == 2 then return (.trans l r, p)
  guard (l < camCnt && r < camCnt)
  match tag with
  | 3 => return (.prim64Bin (← binPrim64OfU8 op) l r, p)
  | 4 => return (.deltaUnfold l r, p)
  | 5 => return (.betaCut l r, p)
  | 6 => return (.sweepCong l r, p)
  | 7 =>
    let (fuel, p) ← rdU16 bs p
    return (.normEval l r fuel, p)
  | 8 =>
    let (n, p) ← rdU16 bs p
    guard (n ≤ 256)
    let (idxs, p) ← decodeListWith (rdU16 bs) n p []
    return (.congKids l r idxs, p)
  | 9 => return (.normPolyEq l r, p)
  | _ => none

@[expose] def decodeConvStepsLoop (bs : ByteArray) (camCnt : Nat) :
    Nat → Nat → Array AurmConvStep → Option (Array AurmConvStep × Nat)
  | 0, pos, acc => some (acc, pos)
  | rem + 1, pos, acc => do
    let (step, p) ← decodeConvStep bs camCnt pos
    decodeConvStepsLoop bs camCnt rem p (acc.push step)

@[expose] def decodeU16ArrayLt (bs : ByteArray) (limit : Nat) :
    Nat → Nat → Array Nat → Option (Array Nat × Nat)
  | 0, pos, acc => some (acc, pos)
  | rem + 1, pos, acc =>
    match rdU16 bs pos with
    | none => none
    | some (v, p1) =>
      if v < limit then decodeU16ArrayLt bs limit rem p1 (acc.push v) else none

@[expose] def decodeGNodesLoop (bs : ByteArray) :
    Nat → Nat → Array GroundNode → Option (Array GroundNode × Nat)
  | 0, pos, acc => some (acc, pos)
  | rem + 1, pos, acc =>
    let idx := acc.size
    match rdU32 bs pos with
    | none => none
    | some (tag, p1) =>
      match rdU8 bs p1 with
      | none => none
      | some (arU, p2) =>
        let ar := arU.toNat
        if ar ≤ MAX_ARITY then
          match decodeU16ArrayLt bs idx ar p2 #[] with
          | none => none
          | some (kids, p3) =>
            decodeGNodesLoop bs rem p3 (acc.push { symTag := tag, childHandles := kids })
        else
          none

@[expose] def decodeSchemaTerm (bs : ByteArray) : Nat → Nat → Option (SchemaTerm × Nat)
  | 0, _ => none
  | depth + 1, pos =>
    match rdU8 bs pos with
    | none => none
    | some (kind, p1) =>
      if kind == 0 then
        match rdU16 bs p1 with
        | some (v, p2) => some (.mvar v, p2)
        | none => none
      else if kind == 1 then
        match rdU32 bs p1 with
        | some (tag, p2) =>
          match rdU8 bs p2 with
          | some (arU, p3) =>
            let ar := arU.toNat
            if ar ≤ MAX_ARITY then
              match decodeListWith (decodeSchemaTerm bs depth) ar p3 [] with
              | some (args, p4) => some (.sym tag args, p4)
              | none => none
            else none
          | none => none
        | none => none
      else
        none

@[expose] def decodeRulesLoop (bs : ByteArray) :
    Nat → Nat → List RuleSchema → Option (List RuleSchema × Nat)
  | 0, pos, acc => some (acc.reverse, pos)
  | rem + 1, pos, acc =>
    match rdU32 bs pos with
    | none => none
    | some (rid, p1) =>
      match rdU8 bs p1 with
      | none => none
      | some (mtU, p2) =>
        match execModelOfU8 mtU, rdU16 bs p2 with
        | some mt, some (lobCost, p3) =>
          match rdU8 bs p3 with
          | none => none
          | some (premCntU, p4) =>
            let premCnt := premCntU.toNat
            if premCnt ≤ MAX_ARITY then
              match decodeListWith (decodeSchemaTerm bs MAX_SCHEMA_DEPTH) premCnt p4 [] with
              | none => none
              | some (prems, p5) =>
                match decodeSchemaTerm bs MAX_SCHEMA_DEPTH p5 with
                | none => none
                | some (concl, p6) =>
                  let rule : RuleSchema :=
                    { ruleId := rid, minTrust := mt, lobStepCost := lobCost,
                      premises := prems, conclusion := concl }
                  decodeRulesLoop bs rem p6 (rule :: acc)
            else
              none
        | _, _ => none

@[expose] def decodeBindsLoop (bs : ByteArray) (gCnt : Nat) :
    Nat → Nat → HandleSubst → Option (HandleSubst × Nat)
  | 0, pos, acc => some (acc.reverse, pos)
  | rem + 1, pos, acc =>
    match rdU16 bs pos with
    | none => none
    | some (vid, p1) =>
      match rdU16 bs p1 with
      | none => none
      | some (gh, p2) =>
        if gh < gCnt then decodeBindsLoop bs gCnt rem p2 ((vid, gh) :: acc) else none

@[expose] def decodeU16List (bs : ByteArray) :
    Nat → Nat → List Nat → Option (List Nat × Nat)
  | 0, pos, acc => some (acc.reverse, pos)
  | rem + 1, pos, acc =>
    match rdU16 bs pos with
    | none => none
    | some (v, p1) => decodeU16List bs rem p1 (v :: acc)

@[expose] def decodeDerivStepsLoop (bs : ByteArray) (gCnt : Nat) :
    Nat → Nat → Array DerivTapeEntry → Option (Array DerivTapeEntry × Nat)
  | 0, pos, acc => some (acc, pos)
  | rem + 1, pos, acc =>
    match rdU16 bs pos with
    | none => none
    | some (rIdx, p1) =>
      match rdU8 bs p1 with
      | none => none
      | some (bCntU, p2) =>
        let bCnt := bCntU.toNat
        if bCnt ≤ MAX_BINDS_PER_STEP then
          match decodeBindsLoop bs gCnt bCnt p2 [] with
          | none => none
          | some (binds, p3) =>
            match rdU8 bs p3 with
            | none => none
            | some (pCntU, p4) =>
              let pCnt := pCntU.toNat
              if pCnt ≤ MAX_ARITY then
                match decodeU16List bs pCnt p4 [] with
                | none => none
                | some (pIdxs, p5) =>
                  match rdU16 bs p5 with
                  | none => none
                  | some (conclH, p6) =>
                    if conclH < gCnt then
                      let entry : DerivTapeEntry :=
                        { ruleIdx := rIdx, bindings := binds,
                          premIndices := pIdxs, conclHandle := conclH }
                      decodeDerivStepsLoop bs gCnt rem p6 (acc.push entry)
                    else
                      none
              else
                none
        else
          none

mutual
  @[expose] def schemaSize : SchemaTerm → Nat
    | .mvar _ => 1
    | .sym _ args => 1 + schemaListSize args
  @[expose] def schemaListSize : List SchemaTerm → Nat
    | [] => 0
    | t :: ts => schemaSize t + schemaListSize ts
end

@[expose] def AurmBundle.schemaCount (b : AurmBundle) : Nat :=
  b.rules.foldl (fun n r => n + schemaSize r.conclusion + schemaListSize r.premises) 0

@[expose] def AurmBundle.edgeCount (b : AurmBundle) : Nat :=
  b.camNodes.foldl (fun n t => n + (camKids t).length) 0

@[expose] def AurmBundle.hasPoly (b : AurmBundle) : Bool :=
  b.convSteps.any fun s => match s with | .normPolyEq .. => true | _ => false

/-- Logical SpaceBank charge. Includes the bounded monomial workspace whenever
polynomial reflection is used. The C static reservation is measured separately. -/
@[expose] def AurmBundle.usedArenaBytes (b : AurmBundle) (inputBytes : Nat) : Nat :=
  inputBytes + b.camNodes.size * 32 + b.edgeCount * 10 +
  b.envEntries.size * 8 + b.convSteps.size * 4 +
  b.groundArena.nodes.size * 24 + b.rules.length * 28 + b.schemaCount * 10 +
  b.derivSteps.size * 2 + (if b.hasPoly then 32768 else 0)

/-- AURM v2 decoding uses exactly the same input and workspace limits as C. -/
@[expose] def decodeAurm (bs : ByteArray) : Option AurmBundle := do
  guard (bs.size ≤ 16384)
  let (magic, p) ← rdU32 bs 0
  let (ver, p) ← rdU16 bs p
  let (trust, p) ← rdU8 bs p
  let maxTrust ← execModelOfU8 trust
  let (flags, p) ← rdU8 bs p
  let (maxArenaBytes, p) ← rdU32 bs p
  let (lobBudget, p) ← rdU32 bs p
  let (reserved, p) ← rdU32 bs p
  guard (magic == AURM_MAGIC.toNat && ver == AURM_VERSION && flags == 0 &&
    reserved == 0 && maxArenaBytes ≤ AURM_MAX_ARENA_BYTES)
  let (nc, p) ← rdU16 bs p
  guard (nc ≤ MAX_CAM_NODES)
  let (camNodes, p) ← decodeCamNodesLoop bs nc p #[]
  let (ne, p) ← rdU16 bs p
  guard (ne ≤ MAX_ENV_ENTRIES)
  let (envEntries, p) ← decodeEnvLoop bs nc ne p #[]
  let (nv, p) ← rdU16 bs p
  let (targetConvLhsH, p) ← rdU16 bs p
  let (targetConvRhsH, p) ← rdU16 bs p
  guard (0 < nv && nv ≤ MAX_CONV_STEPS && targetConvLhsH < nc && targetConvRhsH < nc)
  let (convSteps, p) ← decodeConvStepsLoop bs nc nv p #[]
  let (ng, p) ← rdU16 bs p
  guard (ng ≤ MAX_GNODES)
  let (nodes, p) ← decodeGNodesLoop bs ng p #[]
  let (nr, p) ← rdU16 bs p
  guard (nr ≤ MAX_RULES)
  let (rules, p) ← decodeRulesLoop bs nr p []
  let (nd, p) ← rdU16 bs p
  let (targetConclH, p) ← rdU16 bs p
  guard (0 < nd && nd ≤ MAX_DERIV_STEPS && targetConclH < ng)
  let (derivSteps, p) ← decodeDerivStepsLoop bs ng nd p #[]
  let b : AurmBundle :=
    ⟨maxTrust, maxArenaBytes, lobBudget, camNodes, envEntries, targetConvLhsH,
     targetConvRhsH, convSteps, ⟨nodes⟩, rules, targetConclH, derivSteps⟩
  guard (p == bs.size && b.edgeCount ≤ 2048 && b.schemaCount ≤ 256 &&
    b.usedArenaBytes bs.size ≤ maxArenaBytes)
  return b

@[expose] def encodeEnvEntry (bs : ByteArray) (e : AurmEnvEntry) : ByteArray :=
  wrU8 (wrU8 (wrU16 (wrU32 bs e.symId) e.bodyH) (if e.envSealed then 1 else 0))
    (if e.unfoldAllowed then 1 else 0)

@[expose] def encodeConvStep (bs : ByteArray) : AurmConvStep → ByteArray
  | .refl h => wrU16 (wrU8 bs 0) h
  | .symm p => wrU16 (wrU8 bs 1) p
  | .trans l r => wrU16 (wrU16 (wrU8 bs 2) l) r
  | .prim64Bin op lh rh => wrU16 (wrU16 (wrU8 (wrU8 bs 3) (binPrim64ToU8 op)) lh) rh
  | .deltaUnfold lh rh => wrU16 (wrU16 (wrU8 bs 4) lh) rh
  | .betaCut lh rh => wrU16 (wrU16 (wrU8 bs 5) lh) rh
  | .sweepCong lh rh => wrU16 (wrU16 (wrU8 bs 6) lh) rh
  | .normEval lh rh fuel => wrU16 (wrU16 (wrU16 (wrU8 bs 7) lh) rh) fuel
  | .congKids l r is => is.foldl wrU16 (wrU16 (wrU16 (wrU16 (wrU8 bs 8) l) r) is.length)
  | .normPolyEq l r => wrU16 (wrU16 (wrU8 bs 9) l) r

@[expose] def encodeGNode (bs : ByteArray) (gn : GroundNode) : ByteArray :=
  let bs := wrU8 (wrU32 bs gn.symTag) (UInt8.ofNat gn.childHandles.size)
  gn.childHandles.toList.foldl wrU16 bs

mutual
  @[expose] def encodeSchemaTerm (bs : ByteArray) : SchemaTerm → ByteArray
    | .mvar v => wrU16 (wrU8 bs 0) v
    | .sym tag args =>
      let bs := wrU8 (wrU32 (wrU8 bs 1) tag) (UInt8.ofNat args.length)
      encodeSchemaList bs args

  @[expose] def encodeSchemaList (bs : ByteArray) : List SchemaTerm → ByteArray
    | [] => bs
    | s :: ss => encodeSchemaList (encodeSchemaTerm bs s) ss
end

@[expose] def encodeRule (bs : ByteArray) (r : RuleSchema) : ByteArray :=
  let bs := wrU8 (wrU16 (wrU8 (wrU32 bs r.ruleId) (execModelToU8 r.minTrust)) r.lobStepCost)
    (UInt8.ofNat r.premises.length)
  let bs := encodeSchemaList bs r.premises
  encodeSchemaTerm bs r.conclusion

@[expose] def encodeDerivEntry (bs : ByteArray) (d : DerivTapeEntry) : ByteArray :=
  let bs := wrU8 (wrU16 bs d.ruleIdx) (UInt8.ofNat d.bindings.length)
  let bs := d.bindings.foldl (fun acc (v, h) => wrU16 (wrU16 acc v) h) bs
  let bs := wrU8 bs (UInt8.ofNat d.premIndices.length)
  let bs := d.premIndices.foldl wrU16 bs
  wrU16 bs d.conclHandle

/-- Canonical little-endian `AURM` v2 binary encoder (matches `decodeAurm` & `c99/aurorac_micro.c`). -/
@[expose] def encodeAurm (b : AurmBundle) : ByteArray :=
  let bs : ByteArray := ⟨#[]⟩
  let bs := wrU32 bs AURM_MAGIC.toNat
  let bs := wrU16 bs AURM_VERSION
  let bs := wrU8 bs (execModelToU8 b.maxTrust)
  let bs := wrU8 bs 0
  let bs := wrU32 bs b.maxArenaBytes
  let bs := wrU32 bs b.lobBudget
  let bs := wrU32 bs 0
  let bs := wrU16 bs b.camNodes.size
  let bs := b.camNodes.toList.foldl encodeCamNode bs
  let bs := wrU16 bs b.envEntries.size
  let bs := b.envEntries.toList.foldl encodeEnvEntry bs
  let bs := wrU16 bs b.convSteps.size
  let bs := wrU16 bs b.targetConvLhsH
  let bs := wrU16 bs b.targetConvRhsH
  let bs := b.convSteps.toList.foldl encodeConvStep bs
  let bs := wrU16 bs b.groundArena.nodes.size
  let bs := b.groundArena.nodes.toList.foldl encodeGNode bs
  let bs := wrU16 bs b.rules.length
  let bs := b.rules.foldl encodeRule bs
  let bs := wrU16 bs b.derivSteps.size
  let bs := wrU16 bs b.targetConclH
  b.derivSteps.toList.foldl encodeDerivEntry bs

/-! ## From the wire to a collision-checked CamArena -/

open Aurora.Proof.PresSquares

@[expose] def lowerKids (ts : Array ABT) : (ks : List Nat) → List (Nat × Nat) → Option (ScopedKids ks)
  | [], [] => some .nil
  | k :: ks, (b, h) :: rest => do
    guard (k == b)
    return .cons k (← ts[h]?) (← lowerKids ts ks rest)
  | _, _ => none

/-- Encode the complete header as a natural in a namespace outside all wire
constructor IDs. The leading one preserves zeros and length. -/
@[expose] def opaqueKey (nd : AurmCamNode) : Nat :=
  let (words, w, hid) := camFrame nd
  (w :: (if hid then 1 else 0) :: words).foldl
    (fun k x => k * 18446744073709551616 + x.toNat) 1

/-- Ordinary kernel nodes retain their binding signature. An extension with free
arguments uses a reserved constructor. Scoped opaque nodes use a reserved cocase
arm binding a closed zero marker, followed by the original scoped children.
Weights and hidden annotations are part of opaque identity. -/
@[expose] def lowerNode (ts : Array ABT) (nd : AurmCamNode) : Option ABT := do
  match nd with
  | .bvar i false => return .bvar i
  | .opNode (.kernel op) kids 1 false =>
    return .node op (← lowerKids ts op.valence kids)
  | _ =>
    let kids := camKids nd
    let key := opaqueKey nd
    if kids.all (fun e => e.1 == 0) then
      let op := KernelOp.Con key kids.length
      return .node op (← lowerKids ts op.valence kids)
    let ks := kids.map Prod.fst
    let args ← lowerKids ts ks kids
    return .node (.Cocase (key :: ks)) (.cons key (mkPrimLit 0) args)

@[expose] def lowerTerms (nodes : Array AurmCamNode) : Option (Array ABT) :=
  nodes.foldlM (fun ts nd => do return ts.push (← lowerNode ts nd)) #[]

/-- Check injectivity on the actual terms once, before using handle equality.
The witness is erased from executable code. -/
@[expose] def toCamArena? (nodes : Array AurmCamNode) : Option CamArena := do
  let some ts := lowerTerms nodes | none
  if ts.size ≠ nodes.size then return ← none
  if h : ∀ i j : Fin ts.size, i.val < j.val → ts[i] ≠ ts[j] then
    return ⟨ts.size, (fun i => ts[i]), by
      intro i j he
      apply Fin.ext
      rcases Nat.lt_trichotomy i.val j.val with lt | eq | gt
      · exact absurd he (h i j lt)
      · exact eq
      · exact absurd he.symm (h j i gt)⟩
  else none

@[expose] def decodeCamAt (nodes : Array AurmCamNode) (h : Nat) : Option ABT :=
  (toCamArena? nodes).bind fun a => arenaGet? a h

@[expose] def findEnvEntry (entries : Array AurmEnvEntry) (symId : Nat) : Option AurmEnvEntry :=
  entries.toList.find? (fun e => e.symId == symId)

@[expose] def AurmBundle.envAt (b : AurmBundle) (a : CamArena) : Aurora.Core.Judge.GlobalEnv :=
  fun id => do
    let e ← findEnvEntry b.envEntries id
    return (← arenaGet? a e.bodyH, e.envSealed)

@[expose] def AurmBundle.toGlobalEnv (b : AurmBundle) : Aurora.Core.Judge.GlobalEnv :=
  fun id => (toCamArena? b.camNodes).bind fun a => b.envAt a id

@[expose] def AurmBundle.toUnfoldSet (b : AurmBundle) : UnfoldSet :=
  fun id => ((findEnvEntry b.envEntries id).map (·.unfoldAllowed)).getD false

/-- C stores monomials as a u64 coefficient and up to sixteen sorted byte
handles. Reuse the ring operations on variables named by those handles. Only
the requested subgraphs consume the 1024 term pool. Bound each Cartesian
product before expansion, including terms which may subsequently cancel. -/
@[expose] def handlePoly (i : Nat) (nd : AurmCamNode) (ps : Array PrimPoly)
    (used : Nat) : Option PrimPoly := do
  guard (used < 1024)
  match nd with
  | .opNode (.kernel (.Prim64 (.lit w))) [] 1 false => return addPolyTerm w [] []
  | .opNode (.kernel (.Prim64 (.bin op))) [(_, l), (_, r)] 1 false =>
    let x ← ps[l]?
    let y ← ps[r]?
    match op with
    | .add | .sub =>
      guard (used + x.length + y.length ≤ 1024)
      return addPoly x (if op == .sub then mulPolyTerm (0 - 1) [] y else y)
    | .mul =>
      guard (used + x.length * y.length ≤ 1024)
      guard (x.all (fun a => y.all fun b => a.2.length + b.2.length ≤ 16))
      return mulPoly x y
    | _ => return [(1, [.bvar i])]
  | _ => return [(1, [.bvar i])]

@[expose] def markPoly (nodes : Array AurmCamNode) (i : Nat) (need : Array Bool) : Array Bool :=
  if need[i]? != some true then need else
  match nodes[i]? with
  | some (.opNode (.kernel (.Prim64 (.bin op))) [(_, l), (_, r)] 1 false) =>
    match op with
    | .add | .mul | .sub => (need.setIfInBounds l true).setIfInBounds r true
    | _ => need
  | _ => need

@[expose] def checkHandlePoly (nodes : Array AurmCamNode) (l r : Nat) : Bool :=
  let roots := ((Array.replicate nodes.size false).setIfInBounds l true).setIfInBounds r true
  let need := (List.range nodes.size).foldr (markPoly nodes) roots
  let result : Option (Array PrimPoly × Nat) := nodes.foldlM (fun (ps, used) nd => do
    if need[ps.size]? != some true then return (ps.push [], used)
    let p ← handlePoly ps.size nd ps used
    return (ps.push p, used + p.length)) (#[], 0)
  match result with
  | some (ps, _) =>
    match ps[l]?, ps[r]? with
    | some x, some y => polyEq x y
    | _, _ => false
  | none => false

/-- Recover omitted operands from the checked arena. Each resulting instruction
is replayed by the core conversion judge, including both polynomial endpoints. -/
@[expose] def lowerStep (nodes : Array AurmCamNode) (a : CamArena) :
    AurmConvStep → Option ConvTapeStep
  | .refl h => some (.refl h)
  | .symm i => some (.symm i)
  | .trans i j => some (.trans i j)
  | .sweepCong l r => some (.sweepCong l r)
  | .normEval l r f => some (.normEval l r f)
  | .normPolyEq l r => if checkHandlePoly nodes l r then some (.normPolyEq l r) else none
  | .congKids l r is => do
    let .node op _ ← arenaGet? a l | none
    return .congKids op l r is
  | .deltaUnfold l r => do
    let .node (.Const sym) _ ← arenaGet? a l | none
    return .deltaUnfold sym l r
  | .betaCut l r => do
    let .opNode (.kernel (.Cut pol)) [(_, p), (_, t), (_, c)] 1 false ← nodes[l]? | none
    return .betaCut pol l r p t c
  | .prim64Bin op l r => do
    let .opNode (.kernel (.Prim64 (.bin _))) [(_, x), (_, y)] 1 false ← nodes[l]? | none
    let .node (.Prim64 (.lit v)) _ ← arenaGet? a x | none
    let .node (.Prim64 (.lit w)) _ ← arenaGet? a y | none
    return .prim64Bin op v w l r

@[expose] def AurmBundle.replay (b : AurmBundle) (a : CamArena) : Option (Nat × Nat) := do
  let tape ← b.convSteps.mapM (lowerStep b.camNodes a)
  checkConvTape a (b.envAt a) b.toUnfoldSet tape

@[expose] def checkAurmConvTape (b : AurmBundle) : Option (Nat × Nat) :=
  (toCamArena? b.camNodes).bind b.replay

@[expose] def verifyAurmBundle (bytes : ByteArray) : Bool :=
  match decodeAurm bytes with
  | none => false
  | some b =>
    decide (b.usedArenaBytes bytes.size ≤ b.maxArenaBytes) &&
    decide (b.maxArenaBytes ≤ AURM_MAX_ARENA_BYTES) &&
    decide (∀ i : Fin b.camNodes.size, camNodeChildrenLt i.val b.camNodes[i] = true) &&
    (checkAurmConvTape b == some (b.targetConvLhsH, b.targetConvRhsH)) &&
    (checkArenaDerivTape b.groundArena b.rules b.maxTrust b.lobBudget b.derivSteps ==
      some b.targetConclH)

/-- The bytes select a topological, duplicate-free semantic arena and a replay
at precisely the declared targets, trust ceiling and Löb budget. The step from
derivability to truth requires sound rules for the selected interpretation. -/
theorem verifyAurmBundle_sound (Sem : GroundTerm → Prop) (bytes : ByteArray)
    (hOk : verifyAurmBundle bytes = true) :
    ∃ b : AurmBundle,
      decodeAurm bytes = some b ∧
      b.usedArenaBytes bytes.size ≤ b.maxArenaBytes ∧
      b.maxArenaBytes ≤ AURM_MAX_ARENA_BYTES ∧
      (∀ i : Fin b.camNodes.size, ∀ e ∈ camKids b.camNodes[i], e.2 < i.val) ∧
      (∃ a : CamArena, toCamArena? b.camNodes = some a ∧ a.size = b.camNodes.size ∧
        ∃ lhs rhs, arenaGet? a b.targetConvLhsH = some lhs ∧
          arenaGet? a b.targetConvRhsH = some rhs ∧
          ConvRel b.toGlobalEnv b.toUnfoldSet lhs rhs) ∧
      checkArenaDerivTape b.groundArena b.rules b.maxTrust b.lobBudget b.derivSteps =
        some b.targetConclH ∧
      (SoundRules Sem b.rules b.maxTrust →
        ∃ concl, groundArenaDecode b.groundArena b.targetConclH = some concl ∧ Sem concl) := by
  unfold verifyAurmBundle at hOk
  cases hd : decodeAurm bytes with
  | none => rw [hd] at hOk; cases hOk
  | some b =>
    rw [hd] at hOk
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hOk
    obtain ⟨⟨⟨⟨hu, hm⟩, ht⟩, hc⟩, hr⟩ := hOk
    refine ⟨b, rfl, hu, hm, ?_, ?_, hr, fun rules =>
      checkArenaDerivTape_sound Sem b.groundArena b.rules b.maxTrust rules
        b.lobBudget b.derivSteps hr⟩
    · intro i
      simpa only [camNodeChildrenLt, List.all_eq_true, decide_eq_true_eq] using ht i
    · unfold checkAurmConvTape at hc
      cases ha : toCamArena? b.camNodes with
      | none => rw [ha] at hc; cases hc
      | some a =>
        rw [ha] at hc
        change b.replay a = _ at hc
        refine ⟨a, rfl, ?_, ?_⟩
        · unfold toCamArena? at ha
          cases hl : lowerTerms b.camNodes with
          | none => rw [hl] at ha; cases ha
          | some ts =>
            rw [hl] at ha
            dsimp only at ha
            split at ha
            · cases ha
            · rename_i hs
              split at ha
              · cases ha; exact Decidable.of_not_not hs
              · cases ha
        · have henv : b.toGlobalEnv = b.envAt a := by
            funext id
            unfold AurmBundle.toGlobalEnv
            rw [ha]
            rfl
          rw [henv]
          unfold AurmBundle.replay at hc
          cases hT : b.convSteps.mapM (lowerStep b.camNodes a) with
          | none => rw [hT] at hc; cases hc
          | some tape =>
            rw [hT] at hc
            exact checkConvTape_sound a (b.envAt a) b.toUnfoldSet tape hc

/-! ## Golden binary fixtures -/

@[expose] def auroracMicroC99Path : String := "c99/aurorac_micro.c"

@[expose] def appNode (op : AuroraOp) (args : List Nat)
    (weight : UInt64 := 1) (hidden : Bool := false) : AurmCamNode :=
  .opNode op (op.valence.zip args) weight hidden

@[expose] def lit (v : UInt64) : AurmCamNode := appNode (.kernel (.Prim64 (.lit v))) []
@[expose] def bin (op : BinPrim64) (x y : Nat) : AurmCamNode :=
  appNode (.kernel (.Prim64 (.bin op))) [x, y]

@[expose] def sampleDerivTape := eqArenaCert.tape

@[expose] def sample (camNodes : Array AurmCamNode) (targetConvLhsH targetConvRhsH : Nat)
    (convSteps : Array AurmConvStep) : AurmBundle :=
  { maxTrust := .kernelOnly, maxArenaBytes := 65536, lobBudget := 0,
    camNodes, envEntries := #[], targetConvLhsH, targetConvRhsH, convSteps,
    groundArena := eqSampleGroundArena, rules := eqRuleSet, targetConclH := 5,
    derivSteps := sampleDerivTape }

@[expose] def diamondFlatCam : Array AurmCamNode :=
  #[lit 2, lit 3, bin .add 0 1, lit 5, bin .add 2 2, bin .add 3 3, lit 10]

@[expose] def diamondBundle : AurmBundle :=
  sample diamondFlatCam 4 6
    #[.prim64Bin .add 2 3, .sweepCong 4 5, .prim64Bin .add 5 6, .trans 1 2]

/-- (x+3)(x+5) = x*x + 8*x + c precisely for c = 15. -/
@[expose] def polynomialBundle (c : UInt64) : AurmBundle :=
  sample #[.bvar 0 false, lit 3, lit 5, bin .add 0 1, bin .add 0 2, bin .mul 3 4,
    bin .mul 0 0, lit 8, bin .mul 7 0, bin .add 6 8, lit c, bin .add 9 10]
    5 11 #[.normPolyEq 5 11]

/-- The call site cannot authorize unfolding. The environment may do so. -/
@[expose] def cutBundle (allowed : Bool) : AurmBundle :=
  let nodes := #[lit 10, lit 5, .bvar 0 false, bin .add 2 1,
    appNode (.kernel (.Cut .pos)) [0, 0, 3], bin .add 0 1, lit 15,
    appNode (.kernel (.Const ⟨42, false, .M0⟩)) []]
  { sample nodes 7 6 #[.deltaUnfold 7 4, .betaCut 4 5, .normEval 5 6 2, .trans 0 1, .trans 3 2]
    with envEntries := #[⟨42, 4, true, allowed⟩] }

/-- One real operator of each family. The final congruence transports the
literal computation through a weighted, hidden extension with three children. -/
@[expose] def allTags : Array AurmCamNode :=
  #[.bvar 0 false, lit 2, lit 3, bin .add 1 2, lit 5,
    appNode (.kernel (.Univ 1 true)) [],
    appNode (.kernel .Hom) [5, 0, 1],
    appNode (.kernel (.Coh 2)) [0, 1],
    appNode (.kernel (.Data 42 1)) [5],
    appNode (.kernel (.Con 6 2)) [1, 2],
    appNode (.kernel (.ElimPos .need [2])) [9, 5, 0],
    appNode (.kernel (.Codata 99 1)) [5],
    appNode (.kernel (.Cocase [2, 1])) [1, 0],
    appNode (.kernel (.Obs 3 1)) [12, 1],
    appNode (.kernel (.Isect .ipair)) [7, 8],
    appNode (.kernel (.Shift .upNeg)) [14],
    appNode (.kernel (.Cut .neg)) [1, 5, 0],
    appNode (.kernel (.Const ⟨7, true, .G⟩)) [],
    appNode (.kernel (.CertCut 17)) [16, 17],
    appNode (.readReg 7) [],
    appNode (.memLoad 4 8) [19, 0],
    appNode (.shiftCommit 9 0xfedcba9876543210 true) [20, 0],
    appNode (.squeezeChal .gf2_192 3) [0],
    appNode (.bridgeCut .intRing .fp61 61) [22, 0],
    appNode (.thetaLoop 42 7) [23, 0, 1],
    appNode (.parCommit [4, 7] true) [24, 21, 2, 0],
    appNode (.coSubCut 9 42 77 true) [25, 24, 0],
    appNode (.gammaMux true) [26, 3, 3] 17 true,
    appNode (.gammaMux true) [26, 4, 4] 17 true]

@[expose] def allTagsBundle : AurmBundle :=
  sample allTags 27 28 #[.prim64Bin .add 3 4, .refl 26, .congKids 27 28 [1, 0, 0]]

@[expose] def chargedBundle (budget : Nat) : AurmBundle :=
  { diamondBundle with
    lobBudget := budget
    rules := [{ eqAx15Rule with lobStepCost := 1 }, { eqAx59Rule with lobStepCost := 1 }, eqTransRule] }

@[expose] def testBundle1_validDiamondSweep := encodeAurm diamondBundle
@[expose] def testBundle2_validNormEvalAndDeriv := encodeAurm (cutBundle true)
@[expose] def testBundle3_badSealSpoof := encodeAurm (cutBundle false)
@[expose] def testBundle4_badTransMismatch := encodeAurm
  (sample diamondFlatCam 2 6 #[.prim64Bin .add 2 3, .prim64Bin .add 5 6, .trans 0 1])
@[expose] def testBundle5_badForwardCycle := encodeAurm (sample diamondFlatCam 0 0 #[.symm 0])
@[expose] def testBundle6_badForgedConcl := encodeAurm { diamondBundle with targetConclH := 3 }
@[expose] def validPoly := encodeAurm (polynomialBundle 15)
@[expose] def validTags := encodeAurm allTagsBundle
@[expose] def badQuota := encodeAurm { diamondBundle with maxArenaBytes := 128 }
@[expose] def badLob := encodeAurm (chargedBundle 1)
@[expose] def badPoly := encodeAurm (polynomialBundle 16)

@[expose] def goldenVectors : List (String × ByteArray × Bool) :=
  [("valid_0.aurm", testBundle1_validDiamondSweep, true),
   ("valid_1.aurm", validPoly, true),
   ("valid_2.aurm", testBundle2_validNormEvalAndDeriv, true),
   ("valid_3.aurm", validTags, true),
   ("bad_4.aurm", testBundle3_badSealSpoof, false),
   ("bad_5.aurm", badQuota, false),
   ("bad_6.aurm", badLob, false),
   ("bad_7.aurm", badPoly, false)]

section
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
theorem testBundle1_accepted : verifyAurmBundle testBundle1_validDiamondSweep = true := by decide +kernel
theorem testBundle2_accepted : verifyAurmBundle testBundle2_validNormEvalAndDeriv = true := by decide +kernel
theorem testBundle3_rejected : verifyAurmBundle testBundle3_badSealSpoof = false := by decide +kernel
theorem testBundle4_rejected : verifyAurmBundle testBundle4_badTransMismatch = false := by decide +kernel
theorem testBundle5_rejected : verifyAurmBundle testBundle5_badForwardCycle = false := by decide +kernel
theorem testBundle6_rejected : verifyAurmBundle testBundle6_badForgedConcl = false := by decide +kernel
theorem polynomial_accepted : verifyAurmBundle validPoly = true := by decide +kernel
theorem allTags_accepted : verifyAurmBundle validTags = true := by decide +kernel
theorem quota_rejected : verifyAurmBundle badQuota = false := by decide +kernel
theorem lob_rejected : verifyAurmBundle badLob = false := by decide +kernel
theorem lob_exact_accepted : verifyAurmBundle (encodeAurm (chargedBundle 2)) = true := by decide +kernel
theorem polynomial_rejected : verifyAurmBundle badPoly = false := by decide +kernel

theorem testBundles_kernel_verdicts :
    goldenVectors.all (fun (_, bs, expected) => verifyAurmBundle bs == expected) = true := by
  simp only [goldenVectors, List.all_cons, List.all_nil, testBundle1_accepted, polynomial_accepted,
    testBundle2_accepted, allTags_accepted, testBundle3_rejected, quota_rejected, lob_rejected,
    polynomial_rejected]
  rfl

theorem allTags_roundtrip : (decodeAurm validTags).map AurmBundle.camNodes = some allTags := by decide +kernel

theorem testBundle1_end_to_end_sound :
    ∃ g, groundArenaDecode eqSampleGroundArena 5 = some g ∧ eqGroundSem g := by
  obtain ⟨b, hd, _, _, _, _, _, result⟩ :=
    verifyAurmBundle_sound eqGroundSem _ testBundle1_accepted
  change some diamondBundle = some b at hd
  cases hd
  exact result eqRuleSet_soundRules_witness
end

end Aurora.MicroKernel.AuroracMicro

end
