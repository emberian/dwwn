module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/
public import Aurora.MicroKernel.AurmWire

/-!
# AURM v2 bundle completeness

Every read lemma can be used at any offset with an arbitrary suffix.
The hypotheses on a bundle are exclusively source checks, including the
byte budget of the writer. They imply no claim about the validity of a
conversion, the trustworthiness of a rule, or the success of replay.
-/

public section
namespace Aurora.MicroKernel.AuroracMicro
open Aurora.Core Aurora.Core.ABT Aurora.Core.Judge

/-! Exact byte accounting. Compute the size without materializing any byte
buffer. This is also the quota test used in the source-side proofs below. -/

private theorem size_u8 (a : ByteArray) (w : UInt8) : (wrU8 a w).size = a.size + 1 :=
  ByteArray.size_push

private theorem size_u16 (a : ByteArray) (w : Nat) : (wrU16 a w).size = a.size + 2 := by
  simp only [wrU16, ByteArray.size_push]

private theorem size_u32 (a : ByteArray) (w : Nat) : (wrU32 a w).size = a.size + 4 := by
  simp only [wrU32, size_u16]

private theorem size_counted {α : Type} (wr : ByteArray → α → ByteArray) (width : α → Nat)
    (hw : ∀ a x, (wr a x).size = a.size + width x) (a : ByteArray) (xs : List α) :
    (xs.foldl wr a).size = a.size + (xs.map width).sum := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih => simp only [List.foldl_cons, ih, hw, List.map_cons, List.sum_cons, Nat.add_assoc]

private theorem size_fixed {α : Type} (wr : ByteArray → α → ByteArray) (width : Nat)
    (hw : ∀ a x, (wr a x).size = a.size + width) (a : ByteArray) (xs : List α) :
    (xs.foldl wr a).size = a.size + width * xs.length := by
  induction xs generalizing a with
  | nil => simp only [List.foldl_nil, List.length_nil, Nat.mul_zero, Nat.add_zero]
  | cons x xs ih =>
    simp only [List.foldl_cons, ih, hw, List.length_cons, Nat.mul_succ]
    omega

@[expose] def wordBytes (v : UInt64) : Nat := if v < 255 then 1 else 9
@[expose] def edgeBytes (e : Nat × Nat) : Nat := wordBytes e.1.toUInt64 + 2
@[expose] def camBytes (nd : AurmCamNode) : Nat :=
  let (ws, w, _) := camFrame nd
  4 + (ws.map wordBytes).sum + wordBytes w + ((camKids nd).map edgeBytes).sum

private theorem size_word (a : ByteArray) (w : UInt64) : (wrWord a w).size = a.size + wordBytes w := by
  unfold wrWord wordBytes
  split <;> simp only [wrU64, size_u32, ByteArray.size_push]

private theorem size_edge (a : ByteArray) (e : Nat × Nat) : (wrEdge a e).size = a.size + edgeBytes e := by
  simp only [wrEdge, size_u16, size_word, edgeBytes, Nat.add_assoc]

private theorem size_cam (a : ByteArray) (nd : AurmCamNode) :
    (encodeCamNode a nd).size = a.size + camBytes nd := by
  unfold encodeCamNode camBytes
  simp only [encodeFrame, encodeHead, size_counted wrEdge edgeBytes size_edge, size_u8, size_word,
    size_counted wrWord wordBytes size_word, size_u16]
  omega

private theorem size_env (a : ByteArray) (e : AurmEnvEntry) :
    (encodeEnvEntry a e).size = a.size + 8 := by
  simp only [encodeEnvEntry, size_u8, size_u16, size_u32]

@[expose] def convBytes : AurmConvStep → Nat
  | .refl .. | .symm .. => 3
  | .prim64Bin .. => 6
  | .normEval .. => 7
  | .congKids _ _ is => 7 + 2 * is.length
  | .trans .. | .deltaUnfold .. | .betaCut .. | .sweepCong .. | .normPolyEq .. => 5

private theorem size_conv (a : ByteArray) (x : AurmConvStep) :
    (encodeConvStep a x).size = a.size + convBytes x := by
  cases x <;> simp only [encodeConvStep, convBytes, size_fixed wrU16 2 size_u16, size_u16,
    size_u8, ← Nat.add_assoc]

@[expose] def groundBytes (g : GroundNode) : Nat := 5 + 2 * g.childHandles.size

private theorem size_ground (a : ByteArray) (g : GroundNode) :
    (encodeGNode a g).size = a.size + groundBytes g := by
  simp only [encodeGNode, groundBytes, size_fixed wrU16 2 size_u16, size_u8, size_u32,
    Array.length_toList, ← Nat.add_assoc]

mutual
  @[expose] def schemaBytes : SchemaTerm → Nat
    | .mvar _ => 3
    | .sym _ xs => 6 + schemaListBytes xs
  @[expose] def schemaListBytes : List SchemaTerm → Nat
    | [] => 0
    | x :: xs => schemaBytes x + schemaListBytes xs
end

mutual
  private theorem size_schema (a : ByteArray) : (t : SchemaTerm) →
      (encodeSchemaTerm a t).size = a.size + schemaBytes t
    | .mvar v => by simp only [encodeSchemaTerm, size_u16, size_u8, schemaBytes]
    | .sym tag args => by
      simp only [encodeSchemaTerm, size_schemas, size_u8, size_u32, schemaBytes, ← Nat.add_assoc]
  private theorem size_schemas (a : ByteArray) : (xs : List SchemaTerm) →
      (encodeSchemaList a xs).size = a.size + schemaListBytes xs
    | [] => rfl
    | t :: ts => by
      simp only [encodeSchemaList, size_schemas, size_schema, schemaListBytes, Nat.add_assoc]
end

@[expose] def ruleBytes (r : RuleSchema) : Nat :=
  8 + schemaListBytes r.premises + schemaBytes r.conclusion

private theorem size_rule (a : ByteArray) (r : RuleSchema) :
    (encodeRule a r).size = a.size + ruleBytes r := by
  simp only [encodeRule, size_schema, size_schemas, size_u8, size_u16, size_u32, ruleBytes,
    ← Nat.add_assoc]

@[expose] def derivBytes (d : DerivTapeEntry) : Nat :=
  6 + 4 * d.bindings.length + 2 * d.premIndices.length

private theorem size_deriv (a : ByteArray) (d : DerivTapeEntry) :
    (encodeDerivEntry a d).size = a.size + derivBytes d := by
  have bindSize (b : ByteArray) (e : Nat × Nat) : (encodeBinding b e).size = b.size + 4 := by
    simp only [encodeBinding, size_u16]
  simp only [encodeDerivEntry, derivBytes, size_fixed encodeBinding 4 bindSize,
    size_fixed wrU16 2 size_u16, size_u8, size_u16]
  omega

/-- The fixed overhead is the 20-byte header and nine u16 counts and handles. -/
@[expose] def AurmBundle.encodedSize (b : AurmBundle) : Nat :=
  38 + (b.camNodes.toList.map camBytes).sum + 8 * b.envEntries.size +
    (b.convSteps.toList.map convBytes).sum + (b.groundArena.nodes.toList.map groundBytes).sum +
    (b.rules.map ruleBytes).sum + (b.derivSteps.toList.map derivBytes).sum

theorem encodeAurmWithFlags_size (flags : UInt8) (b : AurmBundle) (width : b.wireFits = true) :
    (encodeAurmWithFlags flags b).size = b.encodedSize := by
  simp only [encodeAurmWithFlags, width, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    size_counted encodeDerivEntry derivBytes size_deriv, size_counted encodeRule ruleBytes size_rule,
    size_counted encodeGNode groundBytes size_ground, size_counted encodeConvStep convBytes size_conv,
    size_fixed encodeEnvEntry 8 size_env, size_counted encodeCamNode camBytes size_cam,
    Array.length_toList, size_u16, size_u8, size_u32, AurmBundle.encodedSize]
  have empty : (ByteArray.mk #[]).size = 0 := rfl
  rw [empty]
  omega

@[expose] def envEntryFits (n : Nat) (e : AurmEnvEntry) : Bool :=
  e.symId < 4294967296 && e.bodyH < 65536 && e.bodyH < n

@[expose] def convStepFits (n : Nat) (s : AurmConvStep) : Bool :=
  stepFits s && match s with
  | .refl h => decide (h < n)
  | .symm .. | .trans .. => true
  | .prim64Bin _ l r | .deltaUnfold l r | .betaCut l r | .sweepCong l r
  | .normPolyEq l r | .normEval l r _ => l < n && r < n
  | .congKids l r is => l < n && r < n && is.length ≤ 256

@[expose] def groundNodeFits (i : Nat) (g : GroundNode) : Bool :=
  g.symTag < 4294967296 && g.childHandles.size ≤ MAX_ARITY &&
    g.childHandles.toList.all (fun j => j < 65536 && j < i)

@[expose] def schemaFitsDepth : Nat → SchemaTerm → Bool
  | 0, _ => false
  | _ + 1, .mvar v => decide (v < 65536)
  | k + 1, .sym t xs =>
    t < 4294967296 && xs.length ≤ MAX_ARITY && xs.all (schemaFitsDepth k)

@[expose] def ruleFits (r : RuleSchema) : Bool :=
  r.ruleId < 4294967296 && r.lobStepCost < 65536 && r.premises.length ≤ MAX_ARITY &&
    r.premises.all (schemaFitsDepth MAX_SCHEMA_DEPTH) &&
    schemaFitsDepth MAX_SCHEMA_DEPTH r.conclusion

@[expose] def derivEntryFits (n : Nat) (d : DerivTapeEntry) : Bool :=
  d.ruleIdx < 65536 && d.bindings.length ≤ MAX_BINDS_PER_STEP &&
    d.bindings.all (fun e => e.1 < 65536 && e.2 < 65536 && e.2 < n) &&
    d.premIndices.length ≤ MAX_ARITY && d.premIndices.all (fun i => i < 65536) &&
    d.conclHandle < 65536 && d.conclHandle < n

/-- Source-side bounds for the seven wire sections. The flag is checked
independently of which rule schemas are representable. -/
@[expose] def FitsAurmWire (b : AurmBundle) : Prop :=
  b.wireFits = true ∧ b.encodedSize ≤ MAX_INPUT_BYTES ∧
  b.maxArenaBytes ≤ AURM_MAX_ARENA_BYTES ∧ b.lobBudget < 4294967296 ∧
  b.camNodes.size ≤ MAX_CAM_NODES ∧ b.camNodes.toList.all camFits = true ∧
  (∀ i : Fin b.camNodes.size, camNodeChildrenLt i.val b.camNodes[i] = true) ∧
  b.envEntries.size ≤ MAX_ENV_ENTRIES ∧
  b.envEntries.toList.all (envEntryFits b.camNodes.size) = true ∧
  distinctEnvIds 32 (b.envEntries.toList.map (·.symId)) = true ∧
  closedEnvBodies b.camNodes b.envEntries = true ∧
  0 < b.convSteps.size ∧ b.convSteps.size ≤ MAX_CONV_STEPS ∧
  b.targetConvLhsH < b.camNodes.size ∧ b.targetConvRhsH < b.camNodes.size ∧
  b.convSteps.toList.all (convStepFits b.camNodes.size) = true ∧
  b.groundArena.nodes.size ≤ MAX_GNODES ∧
  (∀ i : Fin b.groundArena.nodes.size, groundNodeFits i.val b.groundArena.nodes[i] = true) ∧
  b.rules.length ≤ MAX_RULES ∧ b.rules.all ruleFits = true ∧
  0 < b.derivSteps.size ∧ b.derivSteps.size ≤ MAX_DERIV_STEPS ∧
  b.targetConclH < b.groundArena.nodes.size ∧
  b.derivSteps.toList.all (derivEntryFits b.groundArena.nodes.size) = true ∧
  b.edgeCount ≤ 2048 ∧ b.schemaCount ≤ 256

/-- Wire representability and sufficient logical space for the entire input. -/
@[expose] def ValidAurmBundle (b : AurmBundle) : Prop :=
  FitsAurmWire b ∧ b.usedArenaBytes b.encodedSize ≤ b.maxArenaBytes

instance (b : AurmBundle) : Decidable (FitsAurmWire b) := by
  unfold FitsAurmWire
  infer_instance

instance (b : AurmBundle) : Decidable (ValidAurmBundle b) := by
  unfold ValidAurmBundle
  infer_instance

private theorem execModel_roundtrip (m : ExecModel) :
    execModelOfU8 (execModelToU8 m) = some m := by cases m <;> rfl

private theorem binPrim64_roundtrip (op : BinPrim64) :
    binPrim64OfU8 (binPrim64ToU8 op) = some op := by cases op <;> rfl

private theorem count_byte {n : Nat} (h : n ≤ MAX_ARITY) : (UInt8.ofNat n).toNat = n :=
  UInt8.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt h (by decide))

private theorem read_list {α : Type} (wr : ByteArray → α → ByteArray)
    (rd : ByteArray → Nat → Option (α × Nat)) (ok : α → Bool)
    (read_one : ∀ {a b x}, BytePrefix (wr a x) b → ok x = true →
      BytePrefix a b ∧ rd b a.size = some (x, (wr a x).size))
    {xs : List α} {a b : ByteArray} (h : BytePrefix (xs.foldl wr a) b)
    (fit : xs.all ok = true) :
    BytePrefix a b ∧ decodeListWith (rd b) xs.length a.size [] =
      some (xs, (xs.foldl wr a).size) := by
  obtain ⟨p, e⟩ := read_fold wr rd (fun x => ok x = true) read_one xs
    (List.all_eq_true.mp fit) a b h
  exact ⟨p, e []⟩

private theorem read_indexed {α : Type} (wr : ByteArray → α → ByteArray)
    (rd : ByteArray → Nat → Nat → Option (α × Nat)) (ok : Nat → α → Bool)
    (read_one : ∀ {a b i x}, BytePrefix (wr a x) b → ok i x = true →
      BytePrefix a b ∧ rd b i a.size = some (x, (wr a x).size))
    {xs : Array α} {a b : ByteArray} (h : BytePrefix (xs.toList.foldl wr a) b)
    (fit : ∀ i : Fin xs.size, ok i.val xs[i] = true) :
    BytePrefix a b ∧ decodeArrayWith (rd b) xs.size a.size #[] =
      some (xs, (xs.toList.foldl wr a).size) := by
  have loop (ys : List α) (acc : Array α) (c : ByteArray)
      (p : BytePrefix (ys.foldl wr c) b)
      (valid : ∀ i (hi : i < ys.length), ok (acc.size + i) ys[i] = true) :
      BytePrefix c b ∧ decodeArrayWith (rd b) ys.length c.size acc =
        some (acc ++ ys.toArray, (ys.foldl wr c).size) := by
    induction ys generalizing acc c with
    | nil => exact ⟨p, by simp [decodeArrayWith]⟩
    | cons y ys ih =>
      have tail : ∀ i (hi : i < ys.length), ok ((acc.push y).size + i) ys[i] = true := by
        intro i hi
        rw [Array.size_push, Nat.add_assoc, Nat.add_comm 1]
        exact valid (i + 1) (by simpa only [List.length_cons, Nat.succ_lt_succ_iff])
      obtain ⟨p', es⟩ := ih (acc.push y) (wr c y) p tail
      obtain ⟨p₀, e⟩ := read_one p' (show ok acc.size y = true from valid 0 (by simp))
      have happ : acc ++ (y :: ys).toArray = acc.push y ++ ys.toArray := by
        apply Array.toList_inj.mp
        simp
      exact ⟨p₀, by simp only [List.length_cons, decodeArrayWith, e, Option.bind_eq_bind,
        Option.bind_some, es, happ, List.foldl_cons]⟩
  have valid : ∀ i (hi : i < xs.toList.length), ok ((#[] : Array α).size + i) xs.toList[i] = true := by
    intro i hi
    rw [Array.size_empty, Nat.zero_add, Array.getElem_toList]
    exact fit ⟨i, by simpa only [Array.length_toList] using hi⟩
  simpa only [Array.length_toList, Array.toArray_toList, Array.empty_append] using
    loop xs.toList #[] a h valid

private theorem read_array {α : Type} (wr : ByteArray → α → ByteArray)
    (rd : ByteArray → Nat → Option (α × Nat)) (ok : α → Bool)
    (read_one : ∀ {a b x}, BytePrefix (wr a x) b → ok x = true →
      BytePrefix a b ∧ rd b a.size = some (x, (wr a x).size))
    {xs : Array α} {a b : ByteArray} (h : BytePrefix (xs.toList.foldl wr a) b)
    (fit : xs.toList.all ok = true) :
    BytePrefix a b ∧ decodeArrayWith (fun _ => rd b) xs.size a.size #[] =
      some (xs, (xs.toList.foldl wr a).size) := by
  apply read_indexed wr (fun b _ => rd b) (fun _ => ok) (fun p f => read_one p f) h
  intro i
  exact List.all_eq_true.mp fit _ (Array.getElem_mem_toList i.isLt)

private theorem read_u16s {a b : ByteArray} {xs : List Nat} (h : BytePrefix (xs.foldl wrU16 a) b)
    (fit : xs.all (fun i => i < 65536) = true) :
    BytePrefix a b ∧ decodeListWith (rdU16 b) xs.length a.size [] =
      some (xs, (xs.foldl wrU16 a).size) :=
  read_list wrU16 rdU16 (fun i => i < 65536)
    (fun p f => read_wrU16 p (of_decide_eq_true f)) h fit

private theorem read_lt (limit : Nat) {a b : ByteArray} {x : Nat}
    (h : BytePrefix (wrU16 a x) b) (fit : (x < 65536 && x < limit) = true) :
    BytePrefix a b ∧ rdU16Lt b limit a.size = some (x, (wrU16 a x).size) := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at fit
  obtain ⟨p, e⟩ := read_wrU16 h fit.1
  exact ⟨p, by simp only [rdU16Lt, e, wireGuard, fit.2, ↓reduceIte,
    Option.bind_eq_bind, Option.bind_some, Option.pure_def]⟩

private theorem read_ground {a b : ByteArray} {i : Nat} {x : GroundNode}
    (h : BytePrefix (encodeGNode a x) b) (fit : groundNodeFits i x = true) :
    BytePrefix a b ∧ decodeGNode b i a.size = some (x, (encodeGNode a x).size) := by
  simp only [groundNodeFits, Bool.and_eq_true, decide_eq_true_eq] at fit
  unfold encodeGNode at h ⊢
  obtain ⟨p₂, kids⟩ := read_array wrU16 (fun b => rdU16Lt b i)
    (fun j => j < 65536 && j < i) (read_lt i) h fit.2
  obtain ⟨p₁, ar⟩ := read_wrU8 p₂
  obtain ⟨p₀, tag⟩ := read_wrU32 p₁ fit.1.1
  exact ⟨p₀, by simp only [decodeGNode, tag, ar, count_byte fit.1.2, wireGuard, fit.1.2,
    ↓reduceIte, decodeU16ArrayLt, kids, Option.bind_eq_bind, Option.bind_some, Option.pure_def]⟩

private theorem read_binding (n : Nat) {a b : ByteArray} {x : Nat × Nat}
    (h : BytePrefix (encodeBinding a x) b) (fit : (x.1 < 65536 && x.2 < 65536 && x.2 < n) = true) :
    BytePrefix a b ∧ decodeBinding b n a.size = some (x, (encodeBinding a x).size) := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at fit
  unfold encodeBinding at h ⊢
  obtain ⟨p₁, gh⟩ := read_lt n h (by simp only [fit.1.2, fit.2, decide_true, Bool.and_self])
  obtain ⟨p₀, vid⟩ := read_wrU16 p₁ fit.1.1
  exact ⟨p₀, by simp only [decodeBinding, vid, gh, Option.bind_eq_bind, Option.bind_some,
    Option.pure_def]⟩

private theorem read_deriv (n : Nat) {a b : ByteArray} {x : DerivTapeEntry}
    (h : BytePrefix (encodeDerivEntry a x) b) (fit : derivEntryFits n x = true) :
    BytePrefix a b ∧ decodeDerivEntry b n a.size = some (x, (encodeDerivEntry a x).size) := by
  simp only [derivEntryFits, Bool.and_eq_true, decide_eq_true_eq] at fit
  obtain ⟨⟨⟨⟨⟨⟨idx, nb⟩, binds⟩, np⟩, prems⟩, hc⟩, hc'⟩ := fit
  unfold encodeDerivEntry at h ⊢
  dsimp only at h ⊢
  obtain ⟨p₅, e₅⟩ := read_lt n h (by simp only [hc, hc', decide_true, Bool.and_self])
  obtain ⟨p₄, e₄⟩ := read_u16s p₅ prems
  obtain ⟨p₃, e₃⟩ := read_wrU8 p₄
  obtain ⟨p₂, e₂⟩ := read_list encodeBinding (fun b => decodeBinding b n)
    (fun e => e.1 < 65536 && e.2 < 65536 && e.2 < n) (read_binding n) p₃ binds
  obtain ⟨p₁, e₁⟩ := read_wrU8 p₂
  obtain ⟨p₀, e₀⟩ := read_wrU16 p₁ idx
  have eb : (UInt8.ofNat x.bindings.length).toNat = x.bindings.length :=
    UInt8.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt nb (by decide))
  exact ⟨p₀, by simp only [decodeDerivEntry, e₀, e₁, eb, wireGuard, nb, ↓reduceIte,
    decodeBindsLoop, e₂, e₃, count_byte np, np, decodeU16List, e₄, e₅,
    Option.bind_eq_bind, Option.bind_some, Option.pure_def]⟩

private theorem encodeSchemaList_eq_foldl (a : ByteArray) (xs : List SchemaTerm) :
    encodeSchemaList a xs = xs.foldl encodeSchemaTerm a := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih => exact ih (encodeSchemaTerm a x)

private theorem read_schema (depth : Nat) {a b : ByteArray} {x : SchemaTerm}
    (h : BytePrefix (encodeSchemaTerm a x) b) (fit : schemaFitsDepth depth x = true) :
    BytePrefix a b ∧ decodeSchemaTerm b depth a.size = some (x, (encodeSchemaTerm a x).size) := by
  induction depth generalizing a b x with
  | zero => simp only [schemaFitsDepth, Bool.false_eq_true] at fit
  | succ depth ih =>
    cases x with
    | mvar v =>
      simp only [schemaFitsDepth, decide_eq_true_eq] at fit
      simp only [encodeSchemaTerm] at h ⊢
      obtain ⟨p₁, e₁⟩ := read_wrU16 h fit
      obtain ⟨p₀, e₀⟩ := read_wrU8 p₁
      exact ⟨p₀, by simp only [decodeSchemaTerm, e₀, e₁, decide_eq_true_eq, ↓reduceIte,
        Option.bind_eq_bind, Option.bind_some, Option.pure_def]⟩
    | sym tag args =>
      simp only [schemaFitsDepth, Bool.and_eq_true, decide_eq_true_eq] at fit
      simp only [encodeSchemaTerm, encodeSchemaList_eq_foldl] at h ⊢
      obtain ⟨p₃, e₃⟩ := read_list encodeSchemaTerm (fun b => decodeSchemaTerm b depth)
        (schemaFitsDepth depth) ih h fit.2
      obtain ⟨p₂, e₂⟩ := read_wrU8 p₃
      obtain ⟨p₁, e₁⟩ := read_wrU32 p₂ fit.1.1
      obtain ⟨p₀, e₀⟩ := read_wrU8 p₁
      exact ⟨p₀, by simp (config := { decide := true }) only [decodeSchemaTerm, e₀, e₁, e₂, e₃, count_byte fit.1.2, wireGuard, fit.1.2, ↓reduceIte,
        Option.bind_eq_bind, Option.bind_some, Option.pure_def]⟩

private theorem read_rule {a b : ByteArray} {r : RuleSchema}
    (h : BytePrefix (encodeRule a r) b) (fit : ruleFits r = true) :
    BytePrefix a b ∧ decodeRule b a.size = some (r, (encodeRule a r).size) := by
  simp only [ruleFits, Bool.and_eq_true, decide_eq_true_eq] at fit
  obtain ⟨⟨⟨⟨rid, cost⟩, n⟩, prems⟩, concl⟩ := fit
  simp only [encodeRule, encodeSchemaList_eq_foldl] at h ⊢
  obtain ⟨p₅, e₅⟩ := read_schema MAX_SCHEMA_DEPTH h concl
  obtain ⟨p₄, e₄⟩ := read_list encodeSchemaTerm (fun b => decodeSchemaTerm b MAX_SCHEMA_DEPTH)
    (schemaFitsDepth MAX_SCHEMA_DEPTH) (read_schema MAX_SCHEMA_DEPTH) p₅ prems
  obtain ⟨p₃, e₃⟩ := read_wrU8 p₄
  obtain ⟨p₂, e₂⟩ := read_wrU16 p₃ cost
  obtain ⟨p₁, e₁⟩ := read_wrU8 p₂
  obtain ⟨p₀, e₀⟩ := read_wrU32 p₁ rid
  exact ⟨p₀, by simp only [decodeRule, e₀, e₁, execModel_roundtrip, e₂, e₃, count_byte n,
    wireGuard, n, ↓reduceIte, e₄, e₅, Option.bind_eq_bind, Option.bind_some, Option.pure_def]⟩

private theorem read_env (n : Nat) {a b : ByteArray} {e : AurmEnvEntry}
    (h : BytePrefix (encodeEnvEntry a e) b) (fit : envEntryFits n e = true) :
    BytePrefix a b ∧ decodeEnvEntry b n a.size = some (e, (encodeEnvEntry a e).size) := by
  simp only [envEntryFits, Bool.and_eq_true, decide_eq_true_eq] at fit
  unfold encodeEnvEntry at h ⊢
  obtain ⟨p₃, e₃⟩ := read_wrU8 h
  obtain ⟨p₂, e₂⟩ := read_wrU8 p₃
  obtain ⟨p₁, e₁⟩ := read_wrU16 p₂ fit.1.2
  obtain ⟨p₀, e₀⟩ := read_wrU32 p₁ fit.1.1
  have bit (v : Bool) : (if v then 1 else 0 : UInt8) ≤ 1 := by cases v <;> decide
  have back (v : Bool) : decide ((if v then 1 else 0 : UInt8) = 1) = v := by cases v <;> rfl
  exact ⟨p₀, by simp only [decodeEnvEntry, e₀, e₁, e₂, e₃, wireGuard, fit.2, bit, and_self,
    ↓reduceIte, back, Option.bind_eq_bind, Option.bind_some, Option.pure_def]⟩

private theorem read_conv (n : Nat) {a b : ByteArray} {x : AurmConvStep}
    (h : BytePrefix (encodeConvStep a x) b) (fit : convStepFits n x = true) :
    BytePrefix a b ∧ decodeConvStep b n a.size = some (x, (encodeConvStep a x).size) := by
  cases x <;> simp only [convStepFits, stepFits, Bool.and_eq_true, decide_eq_true_eq, and_true] at fit <;>
    simp only [encodeConvStep] at h ⊢
  case refl =>
    obtain ⟨p₁, e₁⟩ := read_wrU16 h fit.1
    obtain ⟨p₀, e₀⟩ := read_wrU8 p₁
    exact ⟨p₀, by simp (config := { decide := true }) only [decodeConvStep, e₀, e₁,
      wireGuard, fit.2, ↓reduceIte, Option.bind_eq_bind, Option.bind_some, Option.pure_def]⟩
  case symm =>
    obtain ⟨p₁, e₁⟩ := read_wrU16 h fit
    obtain ⟨p₀, e₀⟩ := read_wrU8 p₁
    exact ⟨p₀, by simp (config := { decide := true }) only [decodeConvStep, e₀, e₁,
      ↓reduceIte, Option.bind_eq_bind, Option.bind_some, Option.pure_def]⟩
  case trans =>
    obtain ⟨p₂, e₂⟩ := read_wrU16 h fit.2
    obtain ⟨p₁, e₁⟩ := read_wrU16 p₂ fit.1
    obtain ⟨p₀, e₀⟩ := read_wrU8 p₁
    exact ⟨p₀, by simp (config := { decide := true }) only [decodeConvStep, e₀, e₁, e₂,
      ↓reduceIte, Option.bind_eq_bind, Option.bind_some, Option.pure_def]⟩
  case prim64Bin =>
    obtain ⟨p₃, e₃⟩ := read_wrU16 h fit.1.2
    obtain ⟨p₂, e₂⟩ := read_wrU16 p₃ fit.1.1
    obtain ⟨p₁, e₁⟩ := read_wrU8 p₂
    obtain ⟨p₀, e₀⟩ := read_wrU8 p₁
    exact ⟨p₀, by simp (config := { decide := true }) only [decodeConvStep, e₀, e₁, e₂, e₃,
      wireGuard, fit.2, and_self, ↓reduceIte, binPrim64_roundtrip, Option.bind_eq_bind, Option.bind_some,
      Option.pure_def]⟩
  case normEval =>
    obtain ⟨p₃, e₃⟩ := read_wrU16 h fit.1.2
    obtain ⟨p₂, e₂⟩ := read_wrU16 p₃ fit.1.1.2
    obtain ⟨p₁, e₁⟩ := read_wrU16 p₂ fit.1.1.1
    obtain ⟨p₀, e₀⟩ := read_wrU8 p₁
    exact ⟨p₀, by simp (config := { decide := true }) only [decodeConvStep, e₀, e₁, e₂, e₃,
      wireGuard, fit.2, and_self, ↓reduceIte, Option.bind_eq_bind, Option.bind_some, Option.pure_def]⟩
  case congKids =>
    obtain ⟨p₄, e₄⟩ := read_u16s h fit.1.2
    obtain ⟨p₃, e₃⟩ := read_wrU16 p₄ fit.1.1.2
    obtain ⟨p₂, e₂⟩ := read_wrU16 p₃ fit.1.1.1.2
    obtain ⟨p₁, e₁⟩ := read_wrU16 p₂ fit.1.1.1.1
    obtain ⟨p₀, e₀⟩ := read_wrU8 p₁
    exact ⟨p₀, by simp (config := { decide := true }) only [decodeConvStep, e₀, e₁, e₂, e₃, e₄,
      wireGuard, fit.2.1, fit.2.2, and_self, ↓reduceIte, Option.bind_eq_bind, Option.bind_some, Option.pure_def]⟩
  all_goals
    obtain ⟨p₂, e₂⟩ := read_wrU16 h fit.1.2
    obtain ⟨p₁, e₁⟩ := read_wrU16 p₂ fit.1.1
    obtain ⟨p₀, e₀⟩ := read_wrU8 p₁
    exact ⟨p₀, by simp (config := { decide := true }) only [decodeConvStep, e₀, e₁, e₂,
      wireGuard, fit.2, and_self, ↓reduceIte, Option.bind_eq_bind, Option.bind_some, Option.pure_def]⟩

private theorem read_cams {a b : ByteArray} {xs : Array AurmCamNode}
    (h : BytePrefix (xs.toList.foldl encodeCamNode a) b)
    (fit : xs.toList.all camFits = true)
    (edges : ∀ i : Fin xs.size, camNodeChildrenLt i.val xs[i] = true) :
    BytePrefix a b ∧ decodeCamNodesLoop b xs.size a.size #[] =
      some (xs, (xs.toList.foldl encodeCamNode a).size) := by
  have top : ∀ i (hi : i < xs.toList.length),
      camNodeChildrenLt ((#[] : Array AurmCamNode).size + i) xs.toList[i] = true := by
    intro i hi
    rw [Array.size_empty, Nat.zero_add, Array.getElem_toList]
    exact edges ⟨i, by simpa only [Array.length_toList] using hi⟩
  simpa only [Array.length_toList, Array.toArray_toList, Array.empty_append] using
    read_camNodes xs.toList a b #[] h (List.all_eq_true.mp fit) top

/-- A consumer configured for the writer's flag recovers the full bundle,
including all variable-length sections, and stops exactly at the byte limit. -/
theorem decodeAurmWithFlags_quota (flags : UInt8) (x : AurmBundle)
    (valid : FitsAurmWire x) :
    decodeAurmWithFlags flags (encodeAurmWithFlags flags x) =
      if x.usedArenaBytes x.encodedSize ≤ x.maxArenaBytes then some x else none := by
  obtain ⟨width, len, budget, lob, nc, cams, edges, ne, env, unique, closed, nv₀, nv,
    lhs, rhs, conv, ng, ground, nr, rules, nd₀, nd, target, deriv, edgeCap, schemaCap⟩ := valid
  let b := encodeAurmWithFlags flags x
  have p : BytePrefix (encodeAurmWithFlags flags x) b := fun _ _ => rfl
  simp only [encodeAurmWithFlags, width, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at p
  have camWidth : x.camNodes.size < 65536 := Nat.lt_of_le_of_lt nc (by decide)
  have groundWidth : x.groundArena.nodes.size < 65536 := Nat.lt_of_le_of_lt ng (by decide)
  obtain ⟨p, ds⟩ := read_array encodeDerivEntry (fun b => decodeDerivEntry b x.groundArena.nodes.size)
    (derivEntryFits x.groundArena.nodes.size) (read_deriv _) p deriv
  obtain ⟨p, goal⟩ := read_wrU16 p (Nat.lt_trans target groundWidth)
  obtain ⟨p, dn⟩ := read_wrU16 p (Nat.lt_of_le_of_lt nd (by decide))
  obtain ⟨p, rs⟩ := read_list encodeRule decodeRule ruleFits read_rule p rules
  obtain ⟨p, rn⟩ := read_wrU16 p (Nat.lt_of_le_of_lt nr (by decide))
  obtain ⟨p, gs⟩ := read_indexed encodeGNode decodeGNode groundNodeFits read_ground p ground
  obtain ⟨p, gn⟩ := read_wrU16 p groundWidth
  obtain ⟨p, vs⟩ := read_array encodeConvStep (fun b => decodeConvStep b x.camNodes.size)
    (convStepFits x.camNodes.size) (read_conv _) p conv
  obtain ⟨p, right⟩ := read_wrU16 p (Nat.lt_trans rhs camWidth)
  obtain ⟨p, left⟩ := read_wrU16 p (Nat.lt_trans lhs camWidth)
  obtain ⟨p, vn⟩ := read_wrU16 p (Nat.lt_of_le_of_lt nv (by decide))
  obtain ⟨p, es⟩ := read_array encodeEnvEntry (fun b => decodeEnvEntry b x.camNodes.size)
    (envEntryFits x.camNodes.size) (read_env _) p env
  obtain ⟨p, en⟩ := read_wrU16 p (Nat.lt_of_le_of_lt ne (by decide))
  obtain ⟨p, cs⟩ := read_cams p cams edges
  obtain ⟨p, cn⟩ := read_wrU16 p camWidth
  obtain ⟨p, reserved⟩ := read_wrU32 p (by decide)
  obtain ⟨p, cost⟩ := read_wrU32 p lob
  obtain ⟨p, quota⟩ := read_wrU32 p (Nat.lt_of_le_of_lt budget (by decide))
  obtain ⟨p, flag⟩ := read_wrU8 p
  obtain ⟨p, trust⟩ := read_wrU8 p
  obtain ⟨p, ver⟩ := read_wrU16 p (by decide)
  obtain ⟨_, magic⟩ := read_wrU32 p (by decide)
  change rdU32 b 0 = _ at magic
  have hb : b = encodeAurmWithFlags flags x := rfl
  simp only [encodeAurmWithFlags, width, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hb
  rw [← hb] at ds
  rw [← encodeAurmWithFlags_size flags x width] at len ⊢
  change b.size ≤ MAX_INPUT_BYTES at len
  change decodeAurmWithFlags flags b = if x.usedArenaBytes b.size ≤ x.maxArenaBytes then some x else none
  simp only [decodeAurmWithFlags, decodeAurmWithBounds, wireGuard, len, ↓reduceIte, Option.bind_eq_bind,
    Option.bind_some, Option.pure_def, magic, ver, trust, execModel_roundtrip, flag,
    quota, cost, reserved, beq_self_eq_true, Bool.and_self, budget, decide_true, cn,
    nc, cs, en, ne, decodeEnvLoop, es, unique, closed, vn, left, right, nv₀, nv, lhs,
    rhs, decodeConvStepsLoop, vs, gn, ng, decodeGNodesLoop, gs, rn, nr, decodeRulesLoop,
    rs, dn, goal, nd₀, nd, target, decodeDerivStepsLoop, ds, edgeCap, schemaCap, Bool.true_and, decide_eq_true_eq]
  split <;> rfl

theorem decodeAurmWithFlags_encodeAurmWithFlags (flags : UInt8) (x : AurmBundle)
    (valid : ValidAurmBundle x) :
    decodeAurmWithFlags flags (encodeAurmWithFlags flags x) = some x := by
  rw [decodeAurmWithFlags_quota flags x valid.1, ite_eq_left valid.2]

end Aurora.MicroKernel.AuroracMicro

end
