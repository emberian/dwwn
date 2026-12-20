module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.MicroKernel.AuroracMicro

/-! # Canonical bytes of the AURM rule table

The C reader hashes a slice of its input buffer. The Lean verifier hashes
the encoding of the decoded rules. Prove equality before hashing, even for
inputs that have no encoder-side provenance. -/

public section

namespace Aurora.MicroKernel.AuroracMicro
open Aurora.Core.Judge
open Aurora.Prelude (Digest384)

/-- A successful read appends exactly the bytes it consumed to any earlier
prefix of this section. Restricting the accumulator this way makes composition
independent of the associativity of byte concatenation. -/
private def Copies (bs : ByteArray) (p q : Nat) (wr : ByteArray → ByteArray) : Prop :=
  p ≤ q ∧ (p ≤ bs.size → q ≤ bs.size) ∧ ∀ i, i ≤ p → wr (bs.extract i p) = bs.extract i q

private theorem Copies.thenWrite {bs : ByteArray} {p q r : Nat} {f g : ByteArray → ByteArray}
    (a : Copies bs p q f) (b : Copies bs q r g) :
    Copies bs p r (fun out => g (f out)) :=
  ⟨Nat.le_trans a.1 b.1, fun h => b.2.1 (a.2.1 h), fun i hi =>
    (congrArg g (a.2.2 i hi)).trans (b.2.2 i (Nat.le_trans hi a.1))⟩

private theorem byte_copy {bs : ByteArray} {p : Nat} {x : UInt8} (h : bs[p]? = some x) :
    Copies bs p (p + 1) (fun out => out.push x) := by
  obtain ⟨lt, rfl⟩ := getElem?_eq_some_iff.mp h
  refine ⟨Nat.le_succ _, fun _ => lt, fun i hi => ?_⟩
  rw [ByteArray.extract_eq_extract_append_extract p hi (Nat.le_succ _),
    ByteArray.extract_add_one lt, ByteArray.append_toByteArray_singleton]

/-- A nonzero starting cursor excludes both surrounding bytes. -/
private theorem Copies.count_witness :
    Copies [249, 2, 0, 251].toByteArray 1 2 (fun out => out.push 2) ∧
    Copies [249, 2, 0, 251].toByteArray 2 3 (fun out => out.push 0) ∧
    Copies [249, 2, 0, 251].toByteArray 1 3 (fun out => wrU16 out 2) := by
  have lo := byte_copy (bs := [249, 2, 0, 251].toByteArray) (p := 1) (x := 2) rfl
  have hi := byte_copy (bs := [249, 2, 0, 251].toByteArray) (p := 2) (x := 0) rfl
  exact ⟨lo, hi, lo.thenWrite hi⟩

private theorem copy8 {bs : ByteArray} {p q : Nat} {v : UInt8} (h : rdU8 bs p = some (v, q)) :
    Copies bs p q (fun out => wrU8 out v) := by
  unfold rdU8 at h
  split at h
  · rename_i x hx
    cases h
    exact byte_copy hx
  · cases h

private theorem copy16 {bs : ByteArray} {p q v : Nat} (h : rdU16 bs p = some (v, q)) :
    v < 65536 ∧ Copies bs p q (fun out => wrU16 out v) := by
  rw [rdU16_eq] at h
  split at h
  · rename_i x y hx hy
    cases h
    have hx' : x.toNat < 256 := x.toNat_lt
    have hy' : y.toNat < 256 := y.toNat_lt
    refine ⟨by omega, ?_⟩
    unfold wrU16
    rw [show (x.toNat + y.toNat * 256) % 256 = x.toNat by omega,
      show ((x.toNat + y.toNat * 256) / 256) % 256 = y.toNat by omega,
      UInt8.ofNat_toNat, UInt8.ofNat_toNat]
    exact (byte_copy hx).thenWrite (byte_copy hy)
  · cases h

private theorem copy32 {bs : ByteArray} {p q v : Nat} (h : rdU32 bs p = some (v, q)) :
    v < 4294967296 ∧ Copies bs p q (fun out => wrU32 out v) := by
  rw [rdU32_eq] at h
  obtain ⟨⟨lo, m⟩, hlo, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨hi, n⟩, hhi, h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  obtain ⟨l, cl⟩ := copy16 hlo
  obtain ⟨u, cu⟩ := copy16 hhi
  refine ⟨by omega, ?_⟩
  unfold wrU32
  rw [show (lo + hi * 65536) % 65536 = lo by omega,
    show ((lo + hi * 65536) / 65536) % 65536 = hi by omega]
  exact cl.thenWrite cu

private theorem copyList {α : Type} {bs : ByteArray} (rd : Nat → Option (α × Nat))
    (wr : ByteArray → α → ByteArray) (fit : α → Bool)
    (one : ∀ {x p q}, rd p = some (x, q) → fit x = true ∧ Copies bs p q (fun out => wr out x))
    {n p q : Nat} {xs : List α} (h : decodeListWith rd n p [] = some (xs, q)) :
    xs.length = n ∧ xs.all fit = true ∧ Copies bs p q (fun out => xs.foldl wr out) := by
  have loop (count pos : Nat) (acc : List α)
      (ok : decodeListWith rd count pos acc = some (xs, q)) :
      ∃ tail, xs = acc.reverse ++ tail ∧ tail.length = count ∧ tail.all fit = true ∧
        Copies bs pos q (fun out => tail.foldl wr out) := by
    induction count generalizing acc pos with
    | zero =>
      simp only [decodeListWith, Option.some.injEq, Prod.mk.injEq] at ok
      rcases ok with ⟨rfl, rfl⟩
      exact ⟨[], (List.append_nil _).symm, rfl, rfl, Nat.le_refl _, fun h => h, fun _ _ => rfl⟩
    | succ count ih =>
      rw [decodeListWith] at ok
      split at ok
      · cases ok
      · rename_i x mid hx
        obtain ⟨tail, e, len, fits, copied⟩ := ih mid (x :: acc) ok
        obtain ⟨fx, cx⟩ := one hx
        exact ⟨x :: tail, by simpa using e, by rw [List.length_cons, len],
          by rw [List.all_cons, fx, fits]; rfl, cx.thenWrite copied⟩
  obtain ⟨tail, e, rest⟩ := loop n p [] h
  have eq : xs = tail := by simpa using e
  exact eq.symm ▸ rest

private theorem schemaList (out : ByteArray) (xs : List SchemaTerm) :
    encodeSchemaList out xs = xs.foldl encodeSchemaTerm out ∧ schemasFit xs = xs.all schemaFits := by
  induction xs generalizing out with
  | nil => exact ⟨rfl, rfl⟩
  | cons x rest ih =>
    exact ⟨(ih (encodeSchemaTerm out x)).1, congrArg (schemaFits x && ·) (ih out).2⟩

theorem wireGuard_of_some {P : Prop} [Decidable P] {u : Unit} (h : wireGuard P = some u) : P := by
  unfold wireGuard at h
  split at h
  · assumption
  · cases h

private theorem copySchema (bs : ByteArray) (depth : Nat) {x : SchemaTerm} {p q : Nat}
    (h : decodeSchemaTerm bs depth p = some (x, q)) :
    schemaFits x = true ∧ Copies bs p q (fun out => encodeSchemaTerm out x) := by
  induction depth generalizing p q x with
  | zero => cases h
  | succ depth ih =>
    rw [decodeSchemaTerm] at h
    obtain ⟨⟨kind, p₁⟩, hk, h⟩ := Option.bind_eq_some_iff.mp h
    dsimp only at h
    split at h
    · rename_i zero
      have hz := of_decide_eq_true zero
      subst kind
      obtain ⟨⟨v, p₂⟩, hv, h⟩ := Option.bind_eq_some_iff.mp h
      cases h
      obtain ⟨fit, cv⟩ := copy16 hv
      exact ⟨decide_eq_true fit, (copy8 hk).thenWrite cv⟩
    · obtain ⟨_, guardKind, h⟩ := Option.bind_eq_some_iff.mp h
      have ht : kind = 1 := of_decide_eq_true (wireGuard_of_some guardKind)
      obtain ⟨⟨tag, p₂⟩, htag, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨ar, p₃⟩, har, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨args, p₄⟩, hargs, h⟩ := Option.bind_eq_some_iff.mp h
      cases h
      subst kind
      obtain ⟨fit, ct⟩ := copy32 htag
      obtain ⟨len, fits, ca⟩ := copyList (decodeSchemaTerm bs depth) encodeSchemaTerm
        schemaFits ih hargs
      have size : args.length < 256 := len.symm ▸ ar.toNat_lt
      constructor
      · simp only [schemaFits, fit, size, (schemaList .empty args).2, fits, decide_true, Bool.and_self]
      · have enc : ∀ a, encodeSchemaList a args = args.foldl encodeSchemaTerm a :=
          fun a => (schemaList a args).1
        simp only [encodeSchemaTerm, len, UInt8.ofNat_toNat, enc]
        exact (((copy8 hk).thenWrite ct).thenWrite (copy8 har)).thenWrite ca

private theorem trustTag {v : UInt8} {m : ExecModel} (h : execModelOfU8 v = some m) :
    execModelToU8 m = v := by
  unfold execModelOfU8 at h
  split at h <;> cases h <;> rfl

private def encodable (r : RuleSchema) : Bool :=
  r.ruleId < 4294967296 && r.lobStepCost < 65536 &&
    r.premises.length < 256 && schemasFit r.premises && schemaFits r.conclusion

private theorem copyRule (bs : ByteArray) {r : RuleSchema} {p q : Nat}
    (h : decodeRule bs p = some (r, q)) :
    encodable r = true ∧ Copies bs p q (fun out => encodeRule out r) := by
  unfold decodeRule at h
  obtain ⟨⟨rid, p₁⟩, hi, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨m, p₂⟩, hm, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨trust, ht, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨cost, p₃⟩, hc, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨n, p₄⟩, hn, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨prems, p₅⟩, hp, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨concl, p₆⟩, he, h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  obtain ⟨fitId, ci⟩ := copy32 hi
  obtain ⟨fitCost, cc⟩ := copy16 hc
  obtain ⟨len, fits, cp⟩ := copyList (decodeSchemaTerm bs MAX_SCHEMA_DEPTH) encodeSchemaTerm
    schemaFits (copySchema bs MAX_SCHEMA_DEPTH) hp
  obtain ⟨fitConcl, ce⟩ := copySchema bs MAX_SCHEMA_DEPTH he
  have size : prems.length < 256 := len.symm ▸ n.toNat_lt
  constructor
  · simp only [encodable, fitId, fitCost, size, (schemaList .empty prems).2, fits, fitConcl,
      decide_true, Bool.and_self]
  · have enc : ∀ a, encodeSchemaList a prems = prems.foldl encodeSchemaTerm a :=
      fun a => (schemaList a prems).1
    simp only [encodeRule, len, trustTag ht, UInt8.ofNat_toNat, enc]
    exact ((((ci.thenWrite (copy8 hm)).thenWrite cc).thenWrite (copy8 hn)).thenWrite cp).thenWrite ce

/-- The exact successful wire slice, including the two count bytes, can be
reconstructed from the decoded table with no extra width assumptions. -/
theorem decodeRulesLoop_canonical {bs : ByteArray} {start p stop n : Nat} {rules : List RuleSchema}
    (count : rdU16 bs start = some (n, p))
    (decoded : decodeRulesLoop bs n p [] = some (rules, stop)) :
    start + 2 ≤ stop ∧ stop ≤ bs.size ∧ ruleTableFits rules = true ∧
      rules.foldl encodeRule (wrU16 .empty rules.length) = bs.extract start stop := by
  obtain ⟨fitCount, c⟩ := copy16 count
  obtain ⟨len, fits, cr⟩ := copyList (decodeRule bs) encodeRule encodable (copyRule bs) decoded
  have readCount : p = start + 2 ∧ p ≤ bs.size := by
    unfold rdU16 at count
    split at count
    · cases count
      exact ⟨rfl, by assumption⟩
    · cases count
  refine ⟨readCount.1 ▸ cr.1, cr.2.1 readCount.2, ?_, ?_⟩
  · rw [ruleTableFits, Bool.and_eq_true, decide_eq_true_eq, len]
    exact ⟨fitCount, fits⟩
  rw [len]
  simpa only [ByteArray.extract_same] using (c.thenWrite cr).2.2 start (Nat.le_refl _)

/-- Cursors are taken from the decoder itself. The start points to the
count and the stop is the cursor immediately after the final schema. -/
theorem decodeAurmWithBounds_ruleSection {bs : ByteArray} {b : AurmBundle}
    {flags : UInt8} {start stop : Nat}
    (h : decodeAurmWithBounds flags bs = some (b, start, stop)) :
    bs.size ≤ MAX_INPUT_BYTES ∧ start + 2 ≤ stop ∧ stop ≤ bs.size ∧
    ruleTableFits b.rules = true ∧
      b.rules.foldl encodeRule (wrU16 .empty b.rules.length) = bs.extract start stop := by
  unfold decodeAurmWithBounds at h
  obtain ⟨_, hs, h⟩ := Option.bind_eq_some_iff.mp h
  -- Header, CAM, environment, conversion and ground tables.
  iterate 24 obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨n, p⟩, count, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨rules, q⟩, table, h⟩ := Option.bind_eq_some_iff.mp h
  -- Derivation table and final quota.
  iterate 5 obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  exact ⟨wireGuard_of_some hs, decodeRulesLoop_canonical count table⟩

/-- Hash the actual accepted rule bytes, with the same domain and length
prefix as the C implementation. No table encoder runs on this path. -/
@[expose] def rawRulesDigestAt (bs : ByteArray) (start stop : Nat) : Digest384 :=
  let bytes := bs.extract start stop
  let len := (stop - start).toUInt32
  Aurora.Exec.KeccakDuplexMerkle.keccak384Bytes (wrU32 "AURMRUL2".toUTF8 len.toNat ++ bytes)

theorem rawRulesDigestAt_eq {bs : ByteArray} {b : AurmBundle} {flags : UInt8} {start stop : Nat}
    (h : decodeAurmWithBounds flags bs = some (b, start, stop)) :
    rawRulesDigestAt bs start stop = computeRulesDigest384 b.rules := by
  obtain ⟨size, _, bound, fits, bytes⟩ := decodeAurmWithBounds_ruleSection h
  have len : (stop - start).toUInt32.toNat = (bs.extract start stop).size := by
    rw [ByteArray.size_extract, Nat.min_eq_left bound]
    exact UInt32.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt
      (Nat.le_trans (Nat.sub_le _ _) (Nat.le_trans bound size)) (by decide))
  have small : ¬ (bs.extract start stop).size > 16384 := by
    rw [ByteArray.size_extract]
    exact Nat.not_lt_of_ge (Nat.le_trans (Nat.sub_le _ _)
      (Nat.le_trans (Nat.min_le_right _ _) size))
  simp only [rawRulesDigestAt, computeRulesDigest384, fits, Bool.not_true, Bool.false_eq_true,
    ↓reduceIte, bytes, small, len]


namespace C99

/-! The C reader stores the roots of the premises in one array and the
child indices of every non-leaf schema in another. Each consumed schema
node is either a conclusion root, a premise root, or one child entry. -/

mutual
  @[expose] def schemaChildren : SchemaTerm → Nat
    | .mvar _ => 0
    | .sym _ xs => schemaListChildren xs + xs.length
  @[expose] def schemaListChildren : List SchemaTerm → Nat
    | [] => 0
    | t :: ts => schemaChildren t + schemaListChildren ts
end

mutual
  theorem schemaChildren_exact : ∀ t, schemaChildren t + 1 = schemaSize t
    | .mvar _ => rfl
    | .sym _ xs => by
      rw [schemaChildren, schemaListChildren_exact, schemaSize, Nat.add_comm]
  theorem schemaListChildren_exact :
      ∀ ts, schemaListChildren ts + ts.length = schemaListSize ts
    | [] => rfl
    | t :: ts => by
      rw [schemaListChildren, List.length_cons, schemaListSize,
        ← schemaChildren_exact t, ← schemaListChildren_exact ts]
      omega
end

@[expose] def schemaSlots (rules : List RuleSchema) : Nat × Nat :=
  rules.foldl (fun (np, nc) r =>
    (np + r.premises.length, nc + schemaListChildren r.premises + schemaChildren r.conclusion))
    (0, 0)

theorem schemaSlots_exact (b : AurmBundle) :
    (schemaSlots b.rules).1 + (schemaSlots b.rules).2 + b.rules.length = b.schemaCount := by
  unfold schemaSlots AurmBundle.schemaCount
  have balance (rs : List RuleSchema) (np nc n k : Nat) (e : np + nc + k = n) :
      let slots := rs.foldl (fun (p, c) r =>
        (p + r.premises.length, c + schemaListChildren r.premises + schemaChildren r.conclusion))
        (np, nc)
      slots.1 + slots.2 + (rs.length + k) =
        rs.foldl (fun n r => n + schemaSize r.conclusion + schemaListSize r.premises) n := by
    induction rs generalizing np nc n k with
    | nil => simpa only [List.foldl_nil, List.length_nil, Nat.zero_add] using e
    | cons r rs ih =>
      simp only [List.foldl_cons, List.length_cons]
      rw [Nat.add_assoc rs.length]
      apply ih
      have c := schemaChildren_exact r.conclusion
      have l := schemaListChildren_exact r.premises
      omega
  exact balance b.rules 0 0 0 0 rfl

@[expose] def schemaBuffersFit (b : AurmBundle) : Bool :=
  let (np, nc) := schemaSlots b.rules
  decide (np ≤ 256 ∧ nc ≤ 512)

theorem schemaBuffersFit_of_schemaCount {b : AurmBundle} (h : b.schemaCount ≤ 256) :
    schemaBuffersFit b = true := by
  have total := schemaSlots_exact b
  simp only [schemaBuffersFit, decide_eq_true_eq]
  omega

end C99

end Aurora.MicroKernel.AuroracMicro

end
