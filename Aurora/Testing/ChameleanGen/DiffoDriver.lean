module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Testing.ChameleanGen.ExclCodec
public import Aurora.Testing.ChameleanGen.Generators
public import Aurora.Testing.ChameleanGen.DreggFi
public import Aurora.Core.CostModel
public import Aurora.Choreo.Core
public import Aurora.OS.Kernel

public section

namespace Aurora.Testing.ChameleanGen

open Aurora.Core
open Aurora.Core.Umem
open Aurora.Core.Syntax
open Aurora.Core.CostModel
open Aurora.Proof.MBP
open Aurora.Choreo
open Aurora.OS
open Aul4

/-! ## 9. Differential Driver (`--diffo-driver`) Codecs Over Real `Aurora.*` & `Aul4.*` Targets -/

open ExclCodec

private def decodeUmemViewFuel : Nat → JsonVal → Option UmemView
  | 0, _ => none
  | fuel + 1, v => do
    let tag ← (← v.getField? "tag").asStr?
    match tag with
    | "hole" => pure .hole
    | "roSensory" =>
      let d ← decodeBytes (← v.getField? "digest")
      pure (.roSensory d)
    | "exclLeaf" =>
      let k ← decodeExclKind (← v.getField? "excl")
      pure (.exclLeaf k)
    | "capNode" =>
      let gb ← (← v.getField? "guardBits").asNat?
      let gl ← (← v.getField? "guardLen").asNat?
      let bank ← (← v.getField? "bank").asNat?
      let slotVals ← (← v.getField? "slots").asArr?
      if slotVals.length != 16 then none
      else
        let decoded ← slotVals.mapM (decodeUmemViewFuel fuel)
        pure (.capNode gb gl bank (arrayToSlots decoded.toArray))
    | _ => none

private def encodeUmemViewFuel : Nat → UmemView → JsonVal
  | 0, _ => .jObj [("tag", .jStr "hole")]
  | _ + 1, .hole => .jObj [("tag", .jStr "hole")]
  | _ + 1, .roSensory d => .jObj [("tag", .jStr "roSensory"), ("digest", encodeBytes d)]
  | _ + 1, .exclLeaf k => .jObj [("tag", .jStr "exclLeaf"), ("excl", encodeExclKind k)]
  | fuel + 1, .capNode gb gl bank slots =>
    let xs := (finRange 16).map (fun i => encodeUmemViewFuel fuel (slots i))
    .jObj [("tag", .jStr "capNode"),
           ("guardBits", .jInt (Int.ofNat gb)),
           ("guardLen", .jInt (Int.ofNat gl)),
           ("bank", .jInt (Int.ofNat bank)),
           ("slots", .jArr xs)]

private def decodeCostExprFuel : Nat → JsonVal → Option CostExpr
  | 0, _ => none
  | fuel + 1, v => do
    let op ← (← v.getField? "op").asStr?
    match op with
    | "const" =>
      let n ← (← v.getField? "v").asNat?
      pure (.const n)
    | "param" =>
      let name ← (← v.getField? "name").asStr?
      pure (.param name)
    | "add" =>
      let a ← decodeCostExprFuel fuel (← v.getField? "a")
      let b ← decodeCostExprFuel fuel (← v.getField? "b")
      pure (.add a b)
    | "mul" =>
      let a ← decodeCostExprFuel fuel (← v.getField? "a")
      let b ← decodeCostExprFuel fuel (← v.getField? "b")
      pure (.mul a b)
    | "sub" =>
      let a ← decodeCostExprFuel fuel (← v.getField? "a")
      let b ← decodeCostExprFuel fuel (← v.getField? "b")
      pure (.sub a b)
    | "divCeil" =>
      let a ← decodeCostExprFuel fuel (← v.getField? "a")
      let b ← decodeCostExprFuel fuel (← v.getField? "b")
      pure (.divCeil a b)
    | "pow2" =>
      let e ← decodeCostExprFuel fuel (← v.getField? "e")
      pure (.pow2 e)
    | "log2Ceil" =>
      let a ← decodeCostExprFuel fuel (← v.getField? "a")
      pure (.log2Ceil a)
    | "max" =>
      let a ← decodeCostExprFuel fuel (← v.getField? "a")
      let b ← decodeCostExprFuel fuel (← v.getField? "b")
      pure (.max a b)
    | "ifLt" =>
      let lhs ← decodeCostExprFuel fuel (← v.getField? "lhs")
      let rhs ← decodeCostExprFuel fuel (← v.getField? "rhs")
      let t ← decodeCostExprFuel fuel (← v.getField? "then")
      let e ← decodeCostExprFuel fuel (← v.getField? "else")
      pure (.ifLt lhs rhs t e)
    | _ => none

private def decodeNib (v : JsonVal) : Option (Fin 16) := do
  let n ← v.asNat?
  if h : n < 16 then some ⟨n, h⟩ else none

/-- Legacy differential vectors have a single live genesis epoch and generation-zero
banks. Extended vectors carry the epoch table and all captured generations. -/
private def capNatOrZero (v : JsonVal) (key : String) : Option Nat :=
  match v.getField? key with
  | none => some 0
  | some n => n.asNat?

private def decodeEpochArena (req : JsonVal) : Option EpochArena := do
  match req.getField? "epochSlots" with
  | none => pure ⟨fun i => if i = 0 then some ⟨0, none, 0⟩ else none⟩
  | some field =>
    let entries ← field.asArr?
    let slots ← entries.mapM fun e => do
      let i ← (← e.getField? "slotIdx").asNat?
      let g ← (← e.getField? "curGen").asNat?
      let d ← (← e.getField? "depth").asNat?
      let parent ← match e.getField? "parentSlot" with
        | none | some .jNull => pure none
        | some (.jArr [p, pg]) => do pure (some (← p.asNat?, ← pg.asNat?))
        | _ => none
      if h : d < 4 then pure (i, (⟨⟨d, h⟩, parent, g⟩ : EpochSlot))
      else none
    pure ⟨fun i => (slots.find? (fun s => s.1 == i)).map Prod.snd⟩

private def capWord (v : JsonVal) : Option UInt64 := do
  let n ← v.asNat?
  if h : n < UInt64.size then pure (UInt64.ofFin ⟨n, h⟩) else none

private def decodeCapTarget (v : JsonVal) : Option CapTarget := do
  let tag ← (← v.getField? "tag").asStr?
  let epoch : DerivedCapEpoch := ⟨← capNatOrZero v "epochSlot", ← capNatOrZero v "mintedGen"⟩
  match tag with
  | "empty" => pure .empty
  | "dataLeaf" =>
    match v.getField? "roDigest" with
    | some .jNull | none => pure (.dataLeaf (.rwTwistPage ⟨0, 0, 0, 0, 0, 0⟩))
    | some dv =>
      let u ← capWord dv
      pure (.dataLeaf (.roShoutPage ⟨u, 0, 0, 0, 0, 0⟩))
  | "subNode" =>
    let nid ← (← v.getField? "nodeId").asNat?
    pure (.subNode nid epoch)
  | "mountStub" =>
    let cb ← (← v.getField? "childBankId").asNat?
    let cg ← capNatOrZero v "childGen"
    let sr ← (← v.getField? "subRootNodeId").asNat?
    pure (.mountStub cb cg sr (MembranePolicy.permissive 1000000) epoch)
  | "cellEndpoint" =>
    let aid ← (← v.getField? "actorId").asNat?
    let vk ← capWord (← v.getField? "interfaceVk")
    let wcet ← (← v.getField? "wcet").asNat?
    pure (.cellEndpoint ⟨vk, 0, 0, 0⟩ aid wcet (MembranePolicy.permissive wcet) epoch)
  | "remoteMount" =>
    let pid ← (← v.getField? "portalId").asNat?
    let rpArr ← (← v.getField? "remotePrefix").asArr?
    let rp ← rpArr.mapM decodeNib
    let vk ← capWord (← v.getField? "interfaceVk")
    pure (.remoteMount pid rp ⟨vk, 0, 0, 0⟩ (MembranePolicy.permissive 1000000) epoch)
  | "soonMount" =>
    let s ← (← v.getField? "slotIdx").asNat?
    let g ← (← v.getField? "expectedGen").asNat?
    let vk ← capWord ((v.getField? "interfaceVk").getD (.jInt 0))
    pure (.soonMount s g ⟨vk, 0, 0, 0⟩ (MembranePolicy.permissive 1000000) epoch)
  | _ => none

private def decodeCapNode (v : JsonVal) : Option (Nat × CapNode16) := do
  let nid ← (← v.getField? "id").asNat?
  let bankId ← (← v.getField? "bankId").asNat?
  let bankGen ← capNatOrZero v "bankGen"
  let gpArr ← (← v.getField? "guardPrefix").asArr?
  let gp ← gpArr.mapM decodeNib
  let slotsArr ← (← v.getField? "slots").asArr?
  if slotsArr.length != 16 then none
  else
    let targets ← slotsArr.mapM decodeCapTarget
    let arr := targets.toArray
    let slotFn : Fin 16 → CapTarget := fun i => if h : i.val < arr.size then arr[i.val] else .empty
    pure (nid, { guardPrefix := gp, bankId := bankId, bankGen := bankGen, slots := slotFn })

private def encodeCapResolveResult : CapResolveResult → JsonVal
  | .endpoint vk epId wcet _ _ _ =>
    .jObj [("tag", .jStr "endpoint"),
           ("actorId", .jInt (Int.ofNat epId)),
           ("interfaceVk", .jStr (toString vk.w0.toNat)),
           ("wcet", .jInt (Int.ofNat wcet))]
  | .remote portalId _ _ _ _ _ =>
    .jObj [("tag", .jStr "remote"),
           ("portalId", .jInt (Int.ofNat portalId))]
  | .soonPipelined s g _ _ _ _ =>
    .jObj [("tag", .jStr "soon"),
           ("slotIdx", .jInt (Int.ofNat s)),
           ("expectedGen", .jInt (Int.ofNat g))]
  | .passiveData leaf _ _ =>
    let dv :=
      match leaf with
      | .roShoutPage dig => .jStr (toString dig.w0.toNat)
      | _ => .jNull
    .jObj [("tag", .jStr "passiveData"), ("roDigest", dv)]
  | .revokedBank b => .jObj [("tag", .jStr "revokedBank"), ("bankId", .jInt (Int.ofNat b))]
  | .revokedEpoch => .jObj [("tag", .jStr "revokedEpoch")]
  | .guardMismatch => .jObj [("tag", .jStr "guardMismatch")]
  | .notFound => .jObj [("tag", .jStr "notFound")]
  | .hopLimitExceeded => .jObj [("tag", .jStr "hopLimitExceeded")]

private def decodeRegionOp (v : JsonVal) : Option RegionOp := do
  let tag ← (← v.getField? "op").asStr?
  match tag with
  | "load" =>
    let va ← (← v.getField? "vaddr").asNat?
    pure (.load va)
  | "store" =>
    let va ← (← v.getField? "vaddr").asNat?
    let val ← (← v.getField? "val").asUInt64?
    pure (.store va val)
  | "aluStep" =>
    let t ← (← v.getField? "tag").asNat?
    pure (.aluStep t)
  | "sfenceVma" => pure .sfenceVma
  | "hfenceVvma" => pure .hfenceVvma
  | "hfenceGvma" => pure .hfenceGvma
  | _ => none

private def handleMbpMle (req : JsonVal) : JsonVal :=
  match (do
    let k ← (← req.getField? "k").asNat?
    let w ← (← req.getField? "w").asNat?
    let uVals ← (← req.getField? "u").asArr?
    let vVals ← (← req.getField? "v").asArr?
    let rVals ← (← req.getField? "r").asArr?
    let sVals ← (← req.getField? "s").asArr?
    let layerVals ← (← req.getField? "layers").asArr?
    let uInts ← uVals.mapM JsonVal.asInt?
    let vInts ← vVals.mapM JsonVal.asInt?
    let rInts ← rVals.mapM JsonVal.asInt?
    let sInts ← sVals.mapM JsonVal.asInt?
    if uInts.length != w || vInts.length != w || rInts.length != k || sInts.length != k then
      none
    else
      let decodeMat (mVal : JsonVal) : Option (Array Int) := do
        let xs ← mVal.asArr?
        let ints ← xs.mapM JsonVal.asInt?
        if ints.length != w * w then none else some ints.toArray
      let decodeLayer (lv : JsonVal) : Option (Layer Int (k + k) w) := do
        let kind ← (← lv.getField? "kind").asStr?
        match kind with
        | "unary" =>
          let idx ← (← lv.getField? "idx").asNat?
          if h : idx < k + k then
            let m0 ← decodeMat (← lv.getField? "m0")
            let m1 ← decodeMat (← lv.getField? "m1")
            pure (.unary ⟨idx, h⟩ (fun b => if b then arrayToMat m1 else arrayToMat m0))
          else none
        | "pair" =>
          let i1 ← (← lv.getField? "idx1").asNat?
          let i2 ← (← lv.getField? "idx2").asNat?
          if h1 : i1 < k + k then
            if h2 : i2 < k + k then
              let m00 ← decodeMat (← lv.getField? "m00")
              let m01 ← decodeMat (← lv.getField? "m01")
              let m10 ← decodeMat (← lv.getField? "m10")
              let m11 ← decodeMat (← lv.getField? "m11")
              pure (.pair ⟨i1, h1⟩ ⟨i2, h2⟩ (fun a b =>
                match a, b with
                | false, false => arrayToMat m00
                | false, true  => arrayToMat m01
                | true,  false => arrayToMat m10
                | true,  true  => arrayToMat m11))
            else none
          else none
        | _ => none
      let layers ← layerVals.mapM decodeLayer
      let M : MBP Int (k + k) w :=
        { u := arrayToVec uInts.toArray, layers := layers, v := arrayToVec vInts.toArray }
      if !vecNodupB (layersVars M.layers) then
        some (.jObj [("status", .jStr "refusal"), ("reason", .jStr "not_read_once")])
      else
        let rv : Fin k → Int := arrayToVec rInts.toArray
        let sv : Fin k → Int := arrayToVec sInts.toArray
        let fastVal := evalMleFast2 intRingModel M rv sv
        let exactVal := mle2 intRingModel (evalBool2 intRingModel M) rv sv
        some (.jObj [("status", .jStr "ok"),
                     ("target", .jStr "Aurora.Proof.MBP.evalMleFast2"),
                     ("result", .jObj [("fast", .jStr (toString fastVal)),
                                       ("exact", .jStr (toString exactVal))])])
  ) with
  | some resp => resp
  | none => .jObj [("status", .jStr "refusal"), ("reason", .jStr "invalid_mbp_input")]

private def handleWalkTwoStage (req : JsonVal) : JsonVal :=
  match (do
    let vsRoot ← (← req.getField? "vsRoot").asNat?
    let gRoot ← (← req.getField? "gRoot").asNat?
    let vaddr ← (← req.getField? "vaddr").asNat?
    let memArr ← (← req.getField? "mem").asArr?
    let memEntries ← memArr.mapM fun pair => do
      let xs ← pair.asArr?
      match xs with
      | [aV, vV] =>
        let a ← aV.asNat?
        let val ← vV.asUInt64?
        pure (a, val)
      | _ => none
    let mem0 := memOfEntries memEntries
    let vpn := vaddr / (2 ^ sv39Spec.pageOffsetBits)
    let trace := walkTwoStagePageTrace sv39Spec sv39x4Spec vsRoot gRoot mem0 vpn
    let transJson :=
      match walkTwoStage sv39Spec sv39x4Spec vsRoot gRoot mem0 vaddr with
      | none => .jNull
      | some (paddr, pt) =>
        .jObj [("paddr", .jStr (toString paddr)),
               ("physPageBase", .jStr (toString pt.physPageBase)),
               ("permR", .jBool pt.permR),
               ("permW", .jBool pt.permW),
               ("permX", .jBool pt.permX)]
    let readsJson := .jArr (trace.2.map (fun a => .jStr (toString a)))
    let opsLoadsJson ←
      match req.getField? "ops" with
      | none | some .jNull => pure .jNull
      | some opsVal =>
        let opsArr ← opsVal.asArr?
        let ops ← opsArr.mapM decodeRegionOp
        match execFullTwoStageWalk sv39Spec sv39x4Spec vsRoot gRoot mem0 [] ops with
        | none => pure (.jStr "fault")
        | some (_, loads) => pure (.jArr (loads.map (fun w => .jStr (toString w.toNat))))
    pure (.jObj [("status", .jStr "ok"),
                 ("target", .jStr "Aul4.walkTwoStage"),
                 ("result", .jObj [("translation", transJson),
                                   ("pteReads", readsJson),
                                   ("execLoads", opsLoadsJson)])])
  ) with
  | some resp => resp
  | none => .jObj [("status", .jStr "refusal"), ("reason", .jStr "invalid_walk_input")]

private def handleDiffoRequest (line : String) : JsonVal :=
  match parseJson line with
  | none => .jObj [("status", .jStr "error"), ("reason", .jStr "json_parse_error")]
  | some req =>
    match (req.getField? "op").bind JsonVal.asStr? with
    | some "dreggfi" => handleDreggFi req
    | some "ping" =>
      .jObj [("status", .jStr "ok"),
             ("driver", .jStr "aurora-pbt-lean"),
             ("leanVersion", .jStr "4.37.1"),
             ("targets", .jArr [
               .jStr "Aurora.Protocol.DreggFiSpine",
               .jStr "Aurora.Core.Umem.viewOp",
               .jStr "Aurora.Proof.MBP.evalMleFast2",
               .jStr "Aul4.walkTwoStage",
               .jStr "Aurora.Core.CostModel.CostExpr.eval",
               .jStr "Aurora.Choreo.RatBound.add",
               .jStr "Aurora.OS.resolveCap"
             ])]
    | some "echo" =>
      match req.getField? "value" with
      | some v => .jObj [("status", .jStr "ok"), ("value", v)]
      | none => .jObj [("status", .jStr "error"), ("reason", .jStr "missing_value")]
    | some "view_op" =>
      match (do
        let a ← decodeUmemViewFuel 16 (← req.getField? "a")
        let b ← decodeUmemViewFuel 16 (← req.getField? "b")
        let res := viewOp a b
        let coreA := pcmCore a
        let resJson := match res with | none => .jNull | some m => encodeUmemViewFuel 16 m
        pure (.jObj [("status", .jStr "ok"),
                     ("target", .jStr "Aurora.Core.Umem.viewOp"),
                     ("result", resJson),
                     ("coreA", encodeUmemViewFuel 16 coreA)])) with
      | some resp => resp
      | none => .jObj [("status", .jStr "refusal"), ("reason", .jStr "invalid_umem_input")]
    | some "mbp_mle" => handleMbpMle req
    | some "walk_two_stage" => handleWalkTwoStage req
    | some "cost_eval" =>
      match (do
        let expr ← decodeCostExprFuel 64 (← req.getField? "expr")
        let envArr ← (← req.getField? "env").asArr?
        let envPairs ← envArr.mapM fun pair => do
          let xs ← pair.asArr?
          match xs with
          | [kV, vV] =>
            let k ← kV.asStr?
            let val ← vV.asNat?
            pure (k, val)
          | _ => none
        let envFn : String → Nat := fun name =>
          match envPairs.find? (fun p => p.1 == name) with
          | some (_, val) => val
          | none => 0
        let out := CostExpr.eval envFn expr
        pure (.jObj [("status", .jStr "ok"),
                     ("target", .jStr "Aurora.Core.CostModel.CostExpr.eval"),
                     ("result", .jStr (toString out))])) with
      | some resp => resp
      | none => .jObj [("status", .jStr "refusal"), ("reason", .jStr "invalid_cost_input")]
    | some "rat_bound" =>
      match (do
        let action ← (← req.getField? "action").asStr?
        let aArr ← (← req.getField? "a").asArr?
        match aArr with
        | [anV, adV] =>
          let an ← anV.asNat?
          let ad ← adV.asNat?
          if hAd : 0 < ad then
            let ra : RatBound := ⟨an, ad, hAd⟩
            match action with
            | "add" =>
              let bArr ← (← req.getField? "b").asArr?
              match bArr with
              | [bnV, bdV] =>
                let bn ← bnV.asNat?
                let bd ← bdV.asNat?
                if hBd : 0 < bd then
                  let rb : RatBound := ⟨bn, bd, hBd⟩
                  let s := RatBound.add ra rb
                  pure (.jObj [("status", .jStr "ok"),
                               ("target", .jStr "Aurora.Choreo.RatBound.add"),
                               ("result", .jObj [("num", .jStr (toString s.num)),
                                                 ("den", .jStr (toString s.den))])])
                else
                  pure (.jObj [("status", .jStr "refusal"), ("reason", .jStr "zero_denominator")])
              | _ => none
            | "scale" =>
              let k ← (← req.getField? "k").asNat?
              let s := RatBound.scaleNat k ra
              pure (.jObj [("status", .jStr "ok"),
                           ("target", .jStr "Aurora.Choreo.RatBound.scaleNat"),
                           ("result", .jObj [("num", .jStr (toString s.num)),
                                             ("den", .jStr (toString s.den))])])
            | "le" =>
              let bArr ← (← req.getField? "b").asArr?
              match bArr with
              | [bnV, bdV] =>
                let bn ← bnV.asNat?
                let bd ← bdV.asNat?
                if hBd : 0 < bd then
                  let rb : RatBound := ⟨bn, bd, hBd⟩
                  let ok : Bool := decide (ra.le rb)
                  pure (.jObj [("status", .jStr "ok"),
                               ("target", .jStr "Aurora.Choreo.RatBound.le"),
                               ("result", .jBool ok)])
                else
                  pure (.jObj [("status", .jStr "refusal"), ("reason", .jStr "zero_denominator")])
              | _ => none
            | _ => none
          else
            pure (.jObj [("status", .jStr "refusal"), ("reason", .jStr "zero_denominator")])
        | _ => none) with
      | some resp => resp
      | none => .jObj [("status", .jStr "refusal"), ("reason", .jStr "invalid_rat_input")]
    | some "resolve_cap" =>
      match (do
        let maxHops ← (← req.getField? "maxHops").asNat?
        let rootId ← (← req.getField? "rootId").asNat?
        let epochs ← decodeEpochArena req
        let bankArr ← (← req.getField? "bankAlive").asArr?
        let banks ← bankArr.mapM fun pair => do
          let xs ← pair.asArr?
          match xs with
          | [idV, bV] =>
            let bid ← idV.asNat?
            let alive ← bV.asBool?
            pure (bid, alive, 0)
          | [idV, bV, gV] =>
            pure (← idV.asNat?, ← bV.asBool?, ← gV.asNat?)
          | _ => none
        let nodesArr ← (← req.getField? "nodes").asArr?
        let nodesList ← nodesArr.mapM decodeCapNode
        let nibArr ← (← req.getField? "nibbles").asArr?
        let nibbles ← nibArr.mapM decodeNib
        let bankTable : SpaceBankTable :=
          { maxDepth := 4, epochs := epochs
            entries := fun bid =>
              match banks.find? (fun p => p.1 == bid) with
              | some (_, al, g) => some ⟨none, al, 0, 0, 0, g, 0⟩
              | none => none }
        let nodeFn : Nat → Option CapNode16 := fun nid =>
          match nodesList.find? (fun p => p.1 == nid) with
          | some (_, nd) => some nd
          | none => none
        let res := resolveCap bankTable nodeFn (MembranePolicy.permissive 1000000) maxHops rootId nibbles
        pure (.jObj [("status", .jStr "ok"),
                     ("target", .jStr "Aurora.OS.resolveCap"),
                     ("result", encodeCapResolveResult res)])) with
      | some resp => resp
      | none => .jObj [("status", .jStr "refusal"), ("reason", .jStr "invalid_cap_input")]
    | _ => .jObj [("status", .jStr "error"), ("reason", .jStr "unknown_op")]

def runDiffoDriver : IO UInt32 := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  let mut keepGoing := true
  while keepGoing do
    let line ← stdin.getLine
    if line.isEmpty then
      keepGoing := false
    else
      let trimmed := line.trimAscii.toString
      if !trimmed.isEmpty then
        let resp := handleDiffoRequest trimmed
        stdout.putStrLn resp.render
        stdout.flush
  pure 0

end Aurora.Testing.ChameleanGen

end
