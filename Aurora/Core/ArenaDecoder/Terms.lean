module
public import Aurora.Core.ArenaDecoder.TermFields

public section
namespace Aurora.Core.ArenaDecoder
open Aurora.Core.ABT Aurora.Core.Syntax
open ExprField (con)

variable {Sig : AlgSig} [Wire Sig.Regime] [∀ r, Wire (Sig.Carrier r)]

/-- Check a single layer. Fields mirrored in machine heads, such as the
commit tag and codec, are checked again by canonical comparison at the
export boundary. No child can be skipped, even on a dead branch. -/
@[expose] def parseLayer (child : ParseTerm Sig) (Φ : List (Ty Sig × SecrecyLabel)) (D : List (BindEntry Sig))
    (p q : Nat) (b : Ty Sig) (s : SecrecyLabel) (x : UnfoldedNode24) :
    Option (Term Sig Φ D p q b s) :=
  match x with
  | .opNode (.kernel (.Con tag _)) _ _ _ =>
    if tag < 104 then parseBinding child Φ D p q b s x else
    if tag < 108 then parseObservation child Φ D p q b s x else
    if tag < 112 then parseEffect child Φ D p q b s x else
    if tag < 116 then parseControl child Φ D p q b s x else
    parseProtocol child Φ D p q b s x
  | _ => none

@[expose] def parseFuel : Nat → ParseTerm Sig
  | 0 => fun _ _ _ _ _ _ _ => none
  | n+1 => parseLayer (parseFuel n)

theorem nodeCount_pos (t : UnfoldedNode24) : 0 < nodeCount24 t := by
  cases t <;> simp only [nodeCount24, Nat.zero_lt_succ]

set_option maxHeartbeats 1500000 in
/-- Fuel is a bound on depth. Counting occurrences, including fields,
is a uniform sufficient budget, independent of the sharing pattern. -/
theorem parseFuel_packTerm {Φ D p q b s} (t : Term Sig Φ D p q b s)
    (n : Nat) (enough : nodeCount24 (packTerm t).val ≤ n) :
    parseFuel n Φ D p q b s (packTerm t).val = some t := by
  induction n generalizing Φ D p q b s with
  | zero => exact absurd enough (Nat.not_le.mpr (nodeCount_pos _))
  | succ n ih =>
    rw [parseFuel]
    cases t with
    | parCommit _ _ w pc u k =>
      have lt := nodeCount24_packPar_lt w pc (packTerm k)
      simp only [packTerm, con, Tree.node_val, List.map_cons, List.map_nil, nodeCount24,
        kidsCount24] at enough
      simp only [packTerm, con, Tree.node_val, List.map_cons, List.map_nil, List.length_cons,
        List.length_nil, Nat.reduceAdd, parseLayer, Nat.reduceLT, ↓reduceIte,
        parseEffect, unpackSplit_packSplit, unpackPar_packPar, Bind.bind,
        Option.bind_some, unusedPc?_eq u, ih k (by omega)]
      rfl
    | squeezeChallenge r hp code k =>
      obtain ⟨_,rfl⟩ := code
      simp only [packTerm, con, Tree.node_val, List.map_cons, List.map_nil, nodeCount24,
        kidsCount24] at enough
      simp only [packTerm, con, Tree.node_val, List.map_cons, List.map_nil, List.length_cons,
        List.length_nil, Nat.reduceAdd, parseLayer, Nat.reduceLT, ↓reduceIte,
        parseObservation, unpack_pack, Bind.bind, Option.bind_some, hp, ↓reduceDIte,
        ih k (by omega)]
      rfl
    | _ =>
      simp only [packTerm, con, Tree.node_val, List.map_cons, List.map_nil, nodeCount24,
        kidsCount24] at enough
      simp (disch := first | assumption | omega) only [packTerm, con, Tree.node_val, List.map_cons, List.map_nil,
        List.length_cons, List.length_nil, Nat.reduceAdd, parseLayer, Nat.reduceLT, ↓reduceIte,
        parseBinding, parseObservation, parseEffect, parseControl, parseProtocol, parsePark, unpackSplit_packSplit,
        unpack_pack, Bind.bind, Option.bind_some, Option.map_some, and_self,
        dite_eq_left, ih] <;> rfl

instance termWire {Φ D p q b s} : Wire (Term Sig Φ D p q b s) where
  pack := packTerm
  unpack node := parseFuel (nodeCount24 node) Φ D p q b s node
  unpack_pack t := parseFuel_packTerm t _ (Nat.le_refl _)

end Aurora.Core.ArenaDecoder
end
