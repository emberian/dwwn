module

public import Aurora.Exec.WhirStages384
public import Aurora.Proof.ProvableCircuit

/-!
# Fixed-geometry WHIR sections for circuit proofs

All dimensions except the compressed sibling count are supplied by the
public schedule, including the number of tables (`tables`, 2 at Stage 0
for `[f_wit, f_mask]` and 1 at folded stages) and the number of opened
rows and per-row 384-bit salts at each stage. The consuming parser
traverses the words in wire order. The only variable-length read is
bounded by one authentication path per opened row.
-/

set_option autoImplicit false
set_option backward.match.sparseCases false

public section
namespace Aurora.Exec.Circuit384

open Aurora.Prelude Aurora.Exec.FieldsSoA Aurora.Proof.ProvableCircuit
open Aurora.Exec.Scaled (W Weights Payload limbs width remain grow fits_iff)
open Aurora.Exec.Scaled384 (Stage authentic verifyScheduled stageCount stageCount_le)

namespace Wire

abbrev Stream := List UInt64
abbrev Reader (α : Type) := Stream → Option (α × Stream)

@[expose] def readField : Reader W
  | x :: y :: z :: rest => some (⟨x,y,z⟩,rest)
  | _ => none

@[expose] def readHash : Reader Digest384
  | a :: b :: c :: d :: e :: f :: rest => some (⟨a,b,c,d,e,f⟩,rest)
  | _ => none

@[expose] def readIndex : Reader Nat
  | x :: rest => some (x.toNat,rest)
  | [] => none

@[expose] def indexWords (n : Nat) : Stream := [UInt64.ofNat n]

@[expose] def many {α : Type} (get : Reader α) : Nat → Reader (List α)
  | 0, xs => some ([],xs)
  | n+1, xs => do
    let (v,xs) ← get xs
    let (vs,xs) ← many get n xs
    return (v::vs,xs)

theorem many_read {α : Type} (get : Reader α) (put : α → Stream) (xs : List α)
    (h : ∀ x ∈ xs, ∀ rest, get (put x ++ rest) = some (x,rest)) (rest : Stream) :
    many get xs.length (xs.flatMap put ++ rest) = some (xs,rest) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.length_cons, List.flatMap_cons, List.append_assoc, many,
      h x (.head _), Option.bind_eq_bind, Option.bind_some, ih (fun y hy => h y (.tail _ hy))]
    rfl

theorem flat_size {α : Type} (put : α → Stream) (n : Nat) (xs : List α)
    (h : ∀ x ∈ xs, (put x).length = n) : (xs.flatMap put).length = n * xs.length := by
  induction xs with
  | nil => simp only [List.flatMap_nil, List.length_nil, Nat.mul_zero]
  | cons x xs ih =>
    rw [List.flatMap_cons, List.length_append, h x (.head _), ih (fun y hy => h y (.tail _ hy)),
      List.length_cons, Nat.mul_succ, Nat.add_comm]

@[expose] def readPair (xs : Stream) : Option ((W × W) × Stream) := do
  let (a,xs) ← readField xs
  let (b,xs) ← readField xs
  return ((a,b),xs)

@[expose] def pairWords (p : W × W) := limbs p.1 ++ limbs p.2

@[expose] def rowWords (r : Payload) : Stream := r.flatMap (fun col => col.flatMap limbs)

@[expose] def readRowTables (tables k : Nat) (xs : Stream) : Option (Payload × Stream) :=
  many (many readField (2^k)) tables xs

@[expose] def readRow (k : Nat) (xs : Stream) : Option (Payload × Stream) :=
  readRowTables 1 k xs

@[expose] def stageWords (a : Stage) : Stream :=
  a.messages.flatMap pairWords ++ CircuitFS.words a.root ++ limbs a.ood ++
    a.opening.rows.flatMap rowWords ++ a.opening.salts.flatMap CircuitFS.words ++
    a.opening.path.indices.toList.flatMap indexWords ++
    indexWords a.opening.path.auxHashes.size ++ a.opening.path.auxHashes.toList.flatMap CircuitFS.words

@[expose] def readStageTables (tables k h count : Nat) (xs : Stream) : Option (Stage × Stream) := do
  let (msgs,xs) ← many readPair k xs
  let (root,xs) ← readHash xs
  let (ood,xs) ← readField xs
  let (rows,xs) ← many (readRowTables tables k) count xs
  let (salts,xs) ← many readHash count xs
  let (idx,xs) ← many readIndex count xs
  let (siblings,xs) ← readIndex xs
  if siblings ≤ h*count then
    let (aux,xs) ← many readHash siblings xs
    return (⟨msgs,root,ood,⟨rows,salts,⟨h,idx.toArray,aux.toArray⟩⟩⟩,xs)
  else none

@[expose] def readStage (k h count : Nat) (xs : Stream) : Option (Stage × Stream) :=
  readStageTables 1 k h count xs

/-- The statement's query budget `q` and the public geometry give each
stage's table count and row count. No word of the stream is read to learn them. -/
@[expose] def readStagesTables (q : Nat) : Nat → Nat → Nat → Nat → Reader (List Stage)
  | 0, _, _, _, _ => none
  | fuel+1, tables, m, rate, xs => do
    let (a,xs) ← readStageTables tables (width m) (remain m+rate) (stageCount (remain m) rate q) xs
    if remain m = 0 then return ([a],xs)
    let (rest,xs) ← readStagesTables q fuel 1 (remain m) (grow rate) xs
    return (a::rest,xs)

@[expose] def readStages (q fuel m rate : Nat) : Reader (List Stage) :=
  readStagesTables q fuel 1 m rate

/-- All fixed dimensions, salt counts, index widths and the auxiliary count follow
from authentication. Verification checks the equations after decoding. -/
structure ShapeTables (tables k h count : Nat) (a : Stage) : Prop where
  msgs : a.messages.length = k
  opened : a.opening.rows.length = count
  salted : a.opening.salts.length = count
  rows : ∀ r ∈ a.opening.rows, r.length = tables ∧ ∀ col ∈ r, col.length = 2^k
  height : a.opening.path.height = h
  indices : a.opening.path.indices.toList.length = count
  fit : ∀ i ∈ a.opening.path.indices.toList, i < UInt64.size
  aux : a.opening.path.auxHashes.size ≤ h*count

abbrev Shape (k h count : Nat) (a : Stage) : Prop := ShapeTables 1 k h count a

private theorem ordered_fit (h lo : Nat) (xs : List Nat) (cap : h ≤ 64)
    (ord : Steiner384.ordered (2^h) lo xs = true) : ∀ x ∈ xs, x < UInt64.size := by
  induction xs generalizing lo with
  | nil => exact fun _ h => nomatch h
  | cons x xs ih =>
    simp only [Steiner384.ordered, Bool.and_eq_true, decide_eq_true_eq] at ord
    exact List.forall_mem_cons.mpr
      ⟨Nat.lt_of_lt_of_le ord.1.2 (Nat.pow_le_pow_right (by decide : 0 < 2) cap),ih _ ord.2⟩

theorem shapeTables (tables k h count : Nat) (root : Digest384) (idx : List Nat) (a : Stage)
    (msgs : a.messages.length = k) (len : idx.length = count)
    (ok : authentic k h tables root idx a.opening = true) : ShapeTables tables k h count a := by
  simp only [authentic, Bool.and_eq_true, fits_iff, List.all_eq_true] at ok
  have aux := Steiner384.accepted_aux_bound _ _ _ _ _ ok.2
  have path := ok.2
  simp only [checkSteiner384, verifySteiner384SinglePass, Bool.and_eq_true,
    decide_eq_true_eq, beq_iff_eq] at path
  have he := path.1.2
  refine ⟨msgs,ok.1.1.1.trans len,ok.1.1.2.trans len,?_,path.1.1,?_,?_,?_⟩
  · intro r hr
    exact ok.1.2 r hr
  · rw [he,List.toList_toArray,len]
  · exact ordered_fit _ _ _ path.2.1.1.1.1 path.2.1.2
  · rw [List.size_toArray (as := idx),len] at aux
    exact aux

theorem shape (k h count : Nat) (root : Digest384) (idx : List Nat) (a : Stage)
    (msgs : a.messages.length = k) (len : idx.length = count)
    (ok : authentic k h 1 root idx a.opening = true) : Shape k h count a :=
  shapeTables 1 k h count root idx a msgs len ok

theorem readHash_words (d : Digest384) (xs : Stream) :
    readHash (CircuitFS.words d ++ xs) = some (d,xs) := rfl
theorem readField_limbs (x : W) (xs : Stream) :
    readField (limbs x ++ xs) = some (x,xs) := rfl
theorem readIndex_words (i : Nat) (lt : i < UInt64.size) (xs : Stream) :
    readIndex (indexWords i ++ xs) = some (i,xs) := by
  simp only [indexWords, List.singleton_append, readIndex, UInt64.toNat_ofNat_of_lt' lt]

private theorem col_read (k : Nat) (col : List W) (len : col.length = 2^k) (xs : Stream) :
    many readField (2^k) (col.flatMap limbs ++ xs) = some (col,xs) := by
  rw [← len]
  exact many_read readField limbs col (fun _ _ _ => rfl) xs

private theorem rowTables_read (tables k : Nat) (r : Payload)
    (hLen : r.length = tables) (hCols : ∀ col ∈ r, col.length = 2^k) (xs : Stream) :
    readRowTables tables k (rowWords r ++ xs) = some (r,xs) := by
  unfold readRowTables rowWords
  rw [← hLen]
  exact many_read (many readField (2^k)) (fun col => col.flatMap limbs) r
    (fun col hc rest => col_read k col (hCols col hc) rest) xs

theorem read_stageTables (tables k h count : Nat) (a : Stage) (cap : h ≤ 23) (few : count ≤ 65536)
    (s : ShapeTables tables k h count a) (xs : Stream) :
    readStageTables tables k h count (stageWords a ++ xs) = some (a,xs) := by
  have msg := many_read readPair pairWords a.messages (fun _ _ _ => rfl)
  have rows := many_read (readRowTables tables k) rowWords a.opening.rows (fun r hr =>
    let ⟨e,n⟩ := s.rows r hr
    rowTables_read tables k r e n)
  have salts := many_read readHash CircuitFS.words a.opening.salts (fun d _ => readHash_words d)
  have idx := many_read readIndex indexWords a.opening.path.indices.toList
    (fun i hi => readIndex_words i (s.fit i hi))
  have aux := many_read readHash CircuitFS.words a.opening.path.auxHashes.toList
    (fun d _ => readHash_words d)
  rw [s.msgs] at msg
  rw [s.opened] at rows
  rw [s.salted] at salts
  rw [s.indices] at idx
  rw [Array.length_toList] at aux
  have lt : a.opening.path.auxHashes.size < UInt64.size :=
    Nat.lt_of_le_of_lt (Nat.le_trans s.aux (Nat.mul_le_mul cap few)) (by decide)
  simp only [readStageTables, stageWords, List.append_assoc, msg, readHash_words,
    readField_limbs, rows, salts, idx, readIndex_words _ lt, s.aux, ↓reduceIte, aux,
    Option.bind_eq_bind, Option.bind_some, Array.toArray_toList]
  rw [← s.height]
  rfl

theorem read_stage (k h count : Nat) (a : Stage) (cap : h ≤ 16) (few : count ≤ 65536)
    (s : Shape k h count a) (xs : Stream) :
    readStage k h count (stageWords a ++ xs) = some (a,xs) :=
  read_stageTables 1 k h count a (by omega) few s xs

/-- 4 Gruen messages, a digest, an OOD value, `count` rows of `tables` up-to-16-symbol
columns, `count` 6-word salts, `count` indices and up to `count` authentication
paths of at most `height` six-word sibling digests each. -/
theorem stageTables_height_bound (tables k h count height : Nat) (a : Stage)
    (widthCap : k ≤ 4) (cap : h ≤ height)
    (s : ShapeTables tables k h count a) :
    (stageWords a).length ≤ 34 + (48 * tables + (7 + 6 * height)) * count := by
  have rows : ∀ r ∈ a.opening.rows, (rowWords r).length = (3 * 2^k) * tables := by
    intro r hr
    obtain ⟨rlen,clen⟩ := s.rows r hr
    unfold rowWords
    rw [flat_size (fun col => col.flatMap limbs) (3 * 2^k) r, rlen]
    intro col hc
    rw [flat_size limbs 3 col (fun _ _ => rfl), clen col hc]
  simp only [stageWords, List.length_append,
    flat_size pairWords 6 a.messages (fun _ _ => rfl),
    flat_size rowWords _ _ rows,
    flat_size CircuitFS.words 6 a.opening.salts (fun _ _ => rfl),
    flat_size indexWords 1 a.opening.path.indices.toList (fun _ _ => rfl),
    flat_size CircuitFS.words 6 a.opening.path.auxHashes.toList (fun _ _ => rfl),
    s.msgs, s.opened, s.salted, s.indices, Array.length_toList]
  have msg := Nat.mul_le_mul_left 6 widthCap
  have hk2 : 3 * 2^k ≤ 48 :=
    Nat.le_trans (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_right (by decide : 0 < 2) widthCap)) (by decide)
  have row : (3 * 2^k) * tables * count ≤ (48 * tables) * count :=
    Nat.mul_le_mul_right count (Nat.mul_le_mul_right tables hk2)
  have aux := Nat.mul_le_mul_left 6 (Nat.le_trans s.aux (Nat.mul_le_mul_right count cap))
  refine Nat.le_trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add msg (Nat.le_refl 6))
      (Nat.le_refl 3)) row) (Nat.le_refl (6 * count))) (Nat.le_refl (1 * count)))
      (Nat.le_refl 1)) aux) ?_
  rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc 6 height count]
  omega

theorem stageTables_bound (tables k h count : Nat) (a : Stage) (widthCap : k ≤ 4) (cap : h ≤ 16)
    (s : ShapeTables tables k h count a) :
    (stageWords a).length ≤ 34 + (48 * tables + 103) * count :=
  stageTables_height_bound _ _ _ _ 16 a widthCap cap s

theorem stage_bound (k h count : Nat) (a : Stage) (widthCap : k ≤ 4) (cap : h ≤ 16)
    (s : Shape k h count a) : (stageWords a).length ≤ 34 + 151 * count := by
  simpa using stageTables_bound 1 k h count a widthCap cap s

private theorem next_budget {m k : Nat} (size : m ≤ 4*(k+1)) (more : remain m ≠ 0) :
    remain m ≤ 4*k := by
  change m - min 4 m ≤ _
  rcases Nat.lt_or_ge m 4 with lt | ge
  · apply False.elim ∘ more
    change m - min 4 m = 0
    rw [Nat.min_eq_right (Nat.le_of_lt lt), Nat.sub_self]
  · rw [Nat.min_eq_left ge]
    exact Nat.sub_le_iff_le_add.mpr ((Nat.mul_succ 4 k) ▸ size)

/-- For typed statements, each non-final stage consumes four variables and
increases the code rate exponent by one. With `k` stages left the sum of
the dimension and the rate exponent is at most `6 + 3*k`. This drops
the authentication budget by three levels per stage. -/
@[expose] def stageHeight (large : Bool) (k : Nat) : Nat :=
  if large then 5 + 3*k else 16

@[expose] def StageBudget (large : Bool) (m rate k : Nat) : Prop :=
  if large then m + rate ≤ 6 + 3*k ∧ k ≤ 6 else remain m + rate ≤ 16

private theorem StageBudget.current {large : Bool} {m rate k : Nat}
    (cap : StageBudget large m rate k) (pos : 0 < m) :
    remain m + rate ≤ stageHeight large k ∧ remain m + rate ≤ 23 := by
  have lt := Scaled384.remain_lt pos
  cases large <;> simp only [StageBudget, stageHeight, Bool.false_eq_true, ↓reduceIte] at * <;> omega

private theorem StageBudget.next {large : Bool} {m rate k : Nat}
    (cap : StageBudget large m rate (k+1)) (more : remain m ≠ 0) :
    StageBudget large (remain m) (grow rate) k := by
  have lt := Scaled384.remain_lt (Nat.pos_of_ne_zero more)
  have eq : remain m = m - min 4 m := rfl
  have growth : grow rate = rate + 1 := rfl
  cases large <;> simp only [StageBudget, Bool.false_eq_true, ↓reduceIte] at * <;> omega

/-- Budget for the interleaved first stage followed by one-table stages. -/
@[expose] def profileWords (large : Bool) (q : Nat) : Nat → Nat → Nat
  | _, 0 => 0
  | tables, k+1 =>
    34 + (48 * tables + (7 + 6 * stageHeight large (k+1))) * q + profileWords large q 1 k

@[expose] def stagesWordBound (tables q k : Nat) := profileWords false q tables k

/-- A successful recursive verifier fixes the parser's entire schedule.
The proof of the byte bound and that of successful parsing consume the same
stage-by-stage authentication facts. -/
theorem read_profile_append (large : Bool) (q fuel m rate k : Nat) (seed : Digest384) (ws : Weights) (v : W)
    (cs : List W) (root : Digest384) (as : List Stage) (pos : 0 < m) (size : m ≤ 4*k)
    (cap : StageBudget large m rate k) (budget : q ≤ 65536)
    (ok : verifyScheduled fuel m rate q seed ws v cs root as = true) (suffix : Stream) :
    readStagesTables q fuel cs.length m rate (as.flatMap stageWords ++ suffix) = some (as, suffix) ∧
    (as.flatMap stageWords).length ≤ profileWords large q cs.length k := by
  induction fuel generalizing m rate k seed ws v cs root as with
  | zero => cases ok
  | succ fuel ih =>
    cases k with
    | zero => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_lt_of_le pos size))
    | succ k =>
      cases as with
      | nil => cases ok
      | cons a rest =>
        rw [Scaled384.verifyScheduled] at ok
        cases he : Scaled384.replaySC (width m) seed ws v a.messages with
        | none => rw [he] at ok; cases ok
        | some out =>
          obtain ⟨s,w,x,rs⟩ := out
          rw [he] at ok
          obtain ⟨auth,tail⟩ := Bool.and_eq_true_iff.mp ok
          have sh := shapeTables _ _ _ _ _ _ a (Scaled384.replaySC_trace he).1
            (Scaled384.indices_length _ _ _ _ _ _) auth
          have few : stageCount (remain m) rate q ≤ 65536 :=
            Nat.le_trans (stageCount_le _ _ _) budget
          obtain ⟨height,small⟩ := cap.current pos
          have hb : (stageWords a).length ≤
              34 + (48 * cs.length + (7 + 6 * stageHeight large (k+1))) * q :=
            Nat.le_trans (stageTables_height_bound _ _ _ _ _ a (Nat.min_le_left 4 m) height sh)
              (Nat.add_le_add_left (Nat.mul_le_mul_left _ (stageCount_le _ _ _)) 34)
          rw [List.flatMap_cons, List.append_assoc, readStagesTables,
            read_stageTables _ _ _ _ _ small few sh, List.length_append, profileWords]
          simp only [Option.bind_eq_bind, Option.bind_some]
          dsimp only at tail
          split at tail
          · rename_i last
            have e : rest = [] := List.isEmpty_iff.mp (Bool.and_eq_true_iff.mp tail).1
            subst rest
            rw [ite_eq_left last]
            exact ⟨rfl, Nat.add_le_add hb (Nat.zero_le _)⟩
          · rename_i more
            obtain ⟨read,small⟩ := ih _ _ k _ _ _ [gf192One] _ _ (Nat.pos_of_ne_zero more)
              (next_budget size more) (cap.next more) tail
            simp only [List.length_singleton] at read
            simp only [more, ↓reduceIte, read, Option.bind_some]
            exact ⟨rfl, Nat.add_le_add hb small⟩

theorem read_profile (large : Bool) (q fuel m rate k : Nat) (seed : Digest384) (ws : Weights) (v : W)
    (cs : List W) (root : Digest384) (as : List Stage) (pos : 0 < m) (size : m ≤ 4*k)
    (cap : StageBudget large m rate k) (budget : q ≤ 65536)
    (ok : verifyScheduled fuel m rate q seed ws v cs root as = true) :
    readStagesTables q fuel cs.length m rate (as.flatMap stageWords) = some (as, []) ∧
    (as.flatMap stageWords).length ≤ profileWords large q cs.length k := by
  have accepted := read_profile_append large _ _ _ _ _ _ _ _ _ _ _ pos size cap budget ok []
  rw [List.append_nil] at accepted
  exact accepted

theorem read_stagesTables_append (q fuel m rate k : Nat) (seed : Digest384) (ws : Weights) (v : W)
    (cs : List W) (root : Digest384) (as : List Stage) (pos : 0 < m) (size : m ≤ 4*k)
    (cap : remain m + rate ≤ 16) (budget : q ≤ 65536)
    (ok : verifyScheduled fuel m rate q seed ws v cs root as = true) (suffix : Stream) :
    readStagesTables q fuel cs.length m rate (as.flatMap stageWords ++ suffix) = some (as, suffix) ∧
    (as.flatMap stageWords).length ≤ stagesWordBound cs.length q k :=
  read_profile_append false q fuel m rate k seed ws v cs root as pos size cap budget ok suffix

theorem read_stagesTables (q fuel m rate k : Nat) (seed : Digest384) (ws : Weights) (v : W)
    (cs : List W) (root : Digest384) (as : List Stage) (pos : 0 < m) (size : m ≤ 4*k)
    (cap : remain m + rate ≤ 16) (budget : q ≤ 65536)
    (ok : verifyScheduled fuel m rate q seed ws v cs root as = true) :
    readStagesTables q fuel cs.length m rate (as.flatMap stageWords) = some (as, []) ∧
    (as.flatMap stageWords).length ≤ stagesWordBound cs.length q k :=
  read_profile false q fuel m rate k seed ws v cs root as pos size cap budget ok

theorem read_stages_append (q fuel m rate k : Nat) (seed : Digest384) (ws : Weights) (v : W)
    (root : Digest384) (as : List Stage) (pos : 0 < m) (size : m ≤ 4*k) (cap : remain m + rate ≤ 16)
    (budget : q ≤ 65536)
    (ok : verifyScheduled fuel m rate q seed ws v [gf192One] root as = true) (suffix : Stream) :
    readStages q fuel m rate (as.flatMap stageWords ++ suffix) = some (as, suffix) ∧
    (as.flatMap stageWords).length ≤ (34 + 151*q)*k := by
  obtain ⟨r, b⟩ := read_stagesTables_append q fuel m rate k seed ws v [gf192One] root as pos size cap budget ok suffix
  refine ⟨r, Nat.le_trans b ?_⟩
  suffices ∀ j, profileWords false q 1 j = (34 + 151*q)*j from Nat.le_of_eq (this k)
  intro j
  induction j with
  | zero => simp [profileWords]
  | succ j ih =>
    rw [profileWords, ih, Nat.mul_succ]
    exact Nat.add_comm _ _

theorem read_stages (q fuel m rate k : Nat) (seed : Digest384) (ws : Weights) (v : W)
    (root : Digest384) (as : List Stage) (pos : 0 < m) (size : m ≤ 4*k) (cap : remain m + rate ≤ 16)
    (budget : q ≤ 65536)
    (ok : verifyScheduled fuel m rate q seed ws v [gf192One] root as = true) :
    readStages q fuel m rate (as.flatMap stageWords) = some (as, []) ∧
    (as.flatMap stageWords).length ≤ (34 + 151*q)*k := by
  have accepted := read_stages_append _ _ _ _ _ _ _ _ _ _ pos size cap budget ok []
  rw [List.append_nil] at accepted
  exact accepted

/-- A nonempty coordinate payload with all four salted leaves and hence no
auxiliary siblings. The parser consumes only the stage and preserves a
nonempty suffix verbatim. -/
theorem full_frontier_roundtrip :
    let row : Payload := [[gf192One,gf192Zero]]
    let salt : Digest384 := ⟨7,8,9,10,11,12⟩
    let a : Stage := ⟨[(gf192Zero,gf192One)], ⟨1,2,3,4,5,6⟩, gf192One,
      ⟨[row,row,row,row],[salt,salt,salt,salt],⟨2,#[0,1,2,3],#[]⟩⟩⟩
    Shape 1 2 4 a ∧ (stageWords a).length ≤ 34 + 151*4 ∧
      readStage 1 2 4 (stageWords a ++ [17,23]) = some (a,[17,23]) := by
  intro row salt a
  have hs : Shape 1 2 4 a := by
    refine ⟨rfl,rfl,rfl,?_,rfl,rfl,?_,Nat.zero_le _⟩
    · intro r hr
      have eq : r = row := by simpa only [a, List.mem_cons, List.not_mem_nil, or_false, or_self] using hr
      subst eq
      refine ⟨rfl, ?_⟩
      intro col hc
      have eqc : col = [gf192One,gf192Zero] := by simpa [row] using hc
      rw [eqc]; rfl
    · change ∀ i ∈ [0,1,2,3], i < UInt64.size
      decide
  exact ⟨hs,stage_bound 1 2 4 a (by decide) (by decide) hs,
    read_stage 1 2 4 a (by decide) (by decide) hs _⟩

end Wire
end Aurora.Exec.Circuit384
end
