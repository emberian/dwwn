module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Proof.ProvableCircuit.Compiler
public import Aurora.Exec.FieldsSoA.GF64AndGF192

/-!
# Lower a fixed sparse circuit statement to the GF(2^192) verifier ABI

The public input bank is fixed by the statement. Loads refer only to the
variable assignment bank. Each occurrence loads its own index, so sparse rows
can refer to any wire, in any order, including repeated indices. The emitter
uses all three limbs for offsets, public inputs and private coefficients.
-/

set_option autoImplicit false
public section

namespace Aurora.Exec.Circuit384

open Aurora.Core.Syntax Aurora.Exec.FieldsSoA Aurora.Proof.ProvableCircuit

/-- Emission begins with a running sum already in slot d. -/
@[expose] def emitTerms (d : Nat) : List (Nat × GF192Word) → List (VOp GF2_192)
  | [] => []
  | (i, k) :: ts =>
    .loadInput i :: .scaleWire (toSyntaxGF192 k) (d+1) ::
      .addWires (d+2) d :: emitTerms (d+3) ts

@[expose] def emitAffine (pubIn : Array GF192Word) (d : Nat) (a : SparseAffine GF192Word) :
    List (VOp GF2_192) :=
  let start := { a with wires := [] }.eval gf192RingModel pubIn #[]
  .loadConst (toSyntaxGF192 start) :: emitTerms d a.wires.reverse

@[expose] def affineDest (d : Nat) (a : SparseAffine GF192Word) : Nat :=
  d + 3 * a.wires.length

/-- `assertZero` consumes no definition. The next gate begins at z+3. -/
@[expose] def emitRows (pubIn : Array GF192Word) (d : Nat) :
    List (GateRow GF192Word) → List (VOp GF2_192)
  | [] => []
  | g :: gs =>
    let x := affineDest d g.left
    let y := affineDest (x+1) g.right
    let z := affineDest (y+1) g.out
    emitAffine pubIn d g.left ++ emitAffine pubIn (x+1) g.right ++
      emitAffine pubIn (y+1) g.out ++
      (.mulWires x y :: .subWires (z+1) z :: .assertZero (z+2) :: emitRows pubIn (z+3) gs)


private abbrev get := vTapeGet GF2_192.ringModel
private abbrev run (w : Array GF192Word) :=
  evalVOp GF2_192.ringModel (w.toList.map toSyntaxGF192)

private theorem write_last (t : List GF2_192) (d : Nat) (x : GF2_192) (h : t.length = d) :
    get (t ++ [x]) d = x := by
  unfold get vTapeGet
  rw [List.getElem?_append_right (Nat.le_of_eq h), h, Nat.sub_self]
  rfl

private theorem write_old (t : List GF2_192) (d : Nat) (x : GF2_192) (h : d < t.length) :
    get (t ++ [x]) d = get t d := by
  unfold get vTapeGet
  rw [List.getElem?_append_left h]

private theorem word_scale (w : Array GF192Word) (j : Nat) (k : GF192Word) :
    GF2_192.ringModel.mul (toSyntaxGF192 k) (get (w.toList.map toSyntaxGF192) j) =
      toSyntaxGF192 (evalCoeff gf192RingModel w (j,k)) := by
  unfold get vTapeGet evalCoeff
  rw [List.getElem?_map, Array.getElem?_toList]
  cases w[j]? with
  | some a => exact (gf192MulExec_eq_syntax k a).symm
  | none => exact (gf192MulExec_eq_syntax k gf192Zero).symm

private abbrev stepSum (w : Array GF192Word) (a : GF192Word) (t : Nat × GF192Word) :=
  gf192RingModel.add (evalCoeff gf192RingModel w t) a

private theorem terms_sound (w : Array GF192Word) (ts : List (Nat × GF192Word))
    (d : Nat) (z : GF192Word) (t : List GF2_192) (ok : Bool) (len : t.length = d + 1)
    (head : get t d = toSyntaxGF192 z) :
    let r := (emitTerms d ts).foldl (run w) (t,ok)
    let e := d + 3 * ts.length
    r.2 = ok ∧ r.1.length = e + 1 ∧
    get r.1 e = toSyntaxGF192 (ts.foldl (stepSum w) z) ∧
    ∀ i, i < d → get r.1 i = get t i := by
  induction ts generalizing d z t with
  | nil =>
    simp only [emitTerms, List.foldl_nil, List.length_nil, Nat.mul_zero, Nat.add_zero]
    exact ⟨trivial, len, head, fun _ _ => trivial⟩
  | cons term ts ih =>
    rcases term with ⟨j,k⟩
    let x := get (w.toList.map toSyntaxGF192) j
    let y := GF2_192.ringModel.mul (toSyntaxGF192 k) x
    let a := gf192RingModel.add (evalCoeff gf192RingModel w (j,k)) z
    let t' := t ++ [x] ++ [y] ++ [toSyntaxGF192 a]
    have l1 : (t ++ [x]).length = d + 2 := by rw [List.length_append, len]; rfl
    have l2 : (t ++ [x] ++ [y]).length = d + 3 := by rw [List.length_append, l1]; rfl
    have l3 : t'.length = d + 3 + 1 := by unfold t'; rw [List.length_append, l2]; rfl
    have step : run w (run w (run w (t,ok) (.loadInput j)) (.scaleWire (toSyntaxGF192 k) (d+1)))
        (.addWires (d+2) d) = (t',ok) := by
      change (t ++ [x] ++ [GF2_192.ringModel.mul (toSyntaxGF192 k) (get (t ++ [x]) (d+1))] ++
        [GF2_192.ringModel.add
          (get (t ++ [x] ++ [GF2_192.ringModel.mul (toSyntaxGF192 k) (get (t ++ [x]) (d+1))]) (d+2))
          (get (t ++ [x] ++ [GF2_192.ringModel.mul (toSyntaxGF192 k) (get (t ++ [x]) (d+1))]) d)],ok) = _
      rw [write_last _ _ _ len]
      change (t ++ [x] ++ [y] ++ [GF2_192.ringModel.add (get (t ++ [x] ++ [y]) (d+2))
        (get (t ++ [x] ++ [y]) d)],ok) = _
      rw [write_last _ _ _ l1, write_old _ _ _ (by rw [l1]; exact Nat.lt_add_of_pos_right (by decide)),
        write_old _ _ _ (by rw [len]; exact Nat.lt_succ_self _), head]
      have hy : y = toSyntaxGF192 (evalCoeff gf192RingModel w (j,k)) := word_scale w j k
      unfold t'
      rw [hy]
      change (_ ++ [GF2_192.add _ _], ok) = (_ ++ [toSyntaxGF192 (gf192AddExec _ _)], ok)
      rw [gf192AddExec_eq_syntax]
    dsimp only [emitTerms, List.foldl_cons]
    rw [step, List.length_cons, Nat.mul_succ, ← Nat.add_assoc, Nat.add_right_comm d _ 3]
    have r := ih (d+3) a t' l3 (write_last _ _ _ l2)
    refine ⟨r.1, r.2.1, r.2.2.1, ?_⟩
    intro i hi
    have lt := Nat.lt_trans hi (Nat.lt_add_of_pos_right (by decide : 0 < 3))
    rw [r.2.2.2 i lt]
    unfold t'
    rw [write_old _ _ _ (by rw [l2]; exact lt),
      write_old _ _ _ (by rw [l1]; exact Nat.lt_trans hi (Nat.lt_add_of_pos_right (by decide))),
      write_old _ _ _ (by rw [len]; exact Nat.lt_trans hi (Nat.lt_succ_self _))]

private theorem terms_value (pubIn w : Array GF192Word) (a : SparseAffine GF192Word) :
    a.wires.reverse.foldl (stepSum w) ({ a with wires := [] }.eval gf192RingModel pubIn #[]) =
      a.eval gf192RingModel pubIn w := by
  rw [List.foldl_reverse, SparseAffine.eval_sum, SparseAffine.eval_sum]
  have fold (ts : List (Nat × GF192Word)) (z : GF192Word) :
      ts.foldr (fun t v => stepSum w v t) z =
        gf192RingModel.add ((ts.map (evalCoeff gf192RingModel w)).foldr gf192RingModel.add
          gf192RingModel.zero) z := by
    induction ts with
    | nil => exact (gf192RingModel.zero_add _).symm
    | cons _ _ ih =>
      rw [List.foldr_cons, ih, List.map_cons, List.foldr_cons, gf192RingModel.add_assoc]
  simp only [List.map_nil, List.foldr_nil, gf192RingModel.add_zero, fold]
  rw [← gf192RingModel.add_assoc, gf192RingModel.add_comm _ ((a.inputs.map _).foldr _ _)]

private theorem affine_sound (pubIn w : Array GF192Word) (d : Nat) (a : SparseAffine GF192Word)
    (t : List GF2_192) (ok : Bool) (len : t.length = d) :
    let r := (emitAffine pubIn d a).foldl (run w) (t,ok)
    r.2 = ok ∧ r.1.length = affineDest d a + 1 ∧
    get r.1 (affineDest d a) = toSyntaxGF192 (a.eval gf192RingModel pubIn w) ∧
    ∀ i, i < d → get r.1 i = get t i := by
  let z := { a with wires := [] }.eval gf192RingModel pubIn #[]
  have r := terms_sound w a.wires.reverse d z (t ++ [toSyntaxGF192 z]) ok
    (by rw [List.length_append, len]; rfl) (write_last _ _ _ len)
  dsimp only at r
  rw [List.length_reverse] at r
  refine ⟨r.1, r.2.1, ?_, ?_⟩
  · rw [← terms_value]
    exact r.2.2.1
  · intro i hi
    exact (r.2.2.2 i hi).trans (write_old _ _ _ (len.symm ▸ hi))

private theorem gate_test (a b c : GF192Word) :
    decide (GF2_192.ringModel.add (GF2_192.ringModel.mul (toSyntaxGF192 a) (toSyntaxGF192 b))
      (GF2_192.ringModel.neg (toSyntaxGF192 c)) = GF2_192.ringModel.zero) =
    decide (gf192RingModel.mul a b = c) := by
  rw [decide_eq_decide]
  change GF2_192.add (GF2_192.mul (toSyntaxGF192 a) (toSyntaxGF192 b)) (toSyntaxGF192 c) =
    GF2_192.zero ↔ gf192MulExec a b = c
  rw [← gf192MulExec_eq_syntax]
  constructor
  · intro h
    apply gf192_eq_of_toSyntax
    have k := congrArg (fun x => GF2_192.add x (toSyntaxGF192 c)) h
    rwa [GF2_192.add_assoc, GF2_192.char2_add_self, GF2_192.add_zero, GF2_192.zero_add] at k
  · intro h
    rw [h, GF2_192.char2_add_self]

private theorem row_test (w : Array GF192Word) (t : List GF2_192) (ok : Bool)
    (a b c : GF192Word) (x y z : Nat)
    (hx : get t x = toSyntaxGF192 a) (hy : get t y = toSyntaxGF192 b)
    (hz : get t z = toSyntaxGF192 c) (len : t.length = z + 1) :
    let r := run w (run w (run w (t,ok) (.mulWires x y)) (.subWires (z+1) z))
      (.assertZero (z+2))
    r.1.length = z+3 ∧ r.2 = (ok && decide (gf192RingModel.mul a b = c)) := by
  let m := GF2_192.ringModel.mul (get t x) (get t y)
  let s := GF2_192.ringModel.add (get (t ++ [m]) (z+1))
    (GF2_192.ringModel.neg (get (t ++ [m]) z))
  have l1 : (t ++ [m]).length = z + 2 := by rw [List.length_append, len]; rfl
  refine ⟨?_, ?_⟩
  · change (t ++ [m] ++ [s]).length = z+3
    rw [List.length_append, l1]; rfl
  · change (ok && decide (get (t ++ [m] ++ [s]) (z+2) = GF2_192.ringModel.zero)) = _
    rw [write_last _ _ _ l1]
    unfold s
    rw [write_last _ _ _ len, write_old _ _ _ (by rw [len]; exact Nat.lt_succ_self _), hz]
    unfold m
    rw [hx, hy, gate_test]

private theorem rows_sound (pubIn w : Array GF192Word) (gs : List (GateRow GF192Word))
    (d : Nat) (t : List GF2_192) (ok : Bool) (len : t.length = d) :
    ((emitRows pubIn d gs).foldl (run w) (t,ok)).2 =
      (ok && (ProvableCircuit.mk gs pubIn.size).evalClear gf192RingModel pubIn w) := by
  induction gs generalizing d t ok with
  | nil => exact (Bool.and_true ok).symm
  | cons g gs ih =>
    let x := affineDest d g.left
    let y := affineDest (x+1) g.right
    let z := affineDest (y+1) g.out
    let l := (emitAffine pubIn d g.left).foldl (run w) (t,ok)
    let r := (emitAffine pubIn (x+1) g.right).foldl (run w) l
    let o := (emitAffine pubIn (y+1) g.out).foldl (run w) r
    have hl := affine_sound pubIn w d g.left t ok len
    have hr := affine_sound pubIn w (x+1) g.right l.1 l.2 hl.2.1
    have ho := affine_sound pubIn w (y+1) g.out r.1 r.2 hr.2.1
    have hx : x < y+1 := Nat.lt_succ_of_le
      (Nat.le_trans (Nat.le_succ _) (Nat.le_add_right _ _))
    have trow := row_test w o.1 o.2 (g.left.eval gf192RingModel pubIn w)
      (g.right.eval gf192RingModel pubIn w) (g.out.eval gf192RingModel pubIn w) x y z
      ((ho.2.2.2 x hx).trans ((hr.2.2.2 x (Nat.lt_succ_self _)).trans hl.2.2.1))
      ((ho.2.2.2 y (Nat.lt_succ_self _)).trans hr.2.2.1) ho.2.2.1 ho.2.1
    let out := run w (run w (run w o (.mulWires x y)) (.subWires (z+1) z))
      (.assertZero (z+2))
    rw [emitRows, List.foldl_append, List.foldl_append, List.foldl_append]
    change ((emitRows pubIn (z+3) gs).foldl (run w) out).2 = _
    have eq : out.2 = (ok && decide
        (gf192RingModel.mul (g.left.eval gf192RingModel pubIn w)
          (g.right.eval gf192RingModel pubIn w) = g.out.eval gf192RingModel pubIn w)) :=
      trow.2.trans (congrArg (fun b => b && _) (ho.1.trans (hr.1.trans hl.1)))
    rw [ih (z+3) out.1 out.2 trow.1, eq, Bool.and_assoc]
    rfl

/-- The compiled check agrees on every witness assignment with the sparse
circuit supplied to the proof CLI. This also covers empty rows and zero
coefficients. The external loader checks the declared input arity. -/
theorem emitRows_evalClear (pubIn w : Array GF192Word) (c : ProvableCircuit GF192Word) :
    (evalVProg GF2_192.ringModel (w.toList.map toSyntaxGF192) (emitRows pubIn 0 c.rows)).2 =
      c.evalClear gf192RingModel pubIn w :=
  (rows_sound pubIn w c.rows 0 [] true rfl).trans (Bool.true_and _)

end Aurora.Exec.Circuit384
end
