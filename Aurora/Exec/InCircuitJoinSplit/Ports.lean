module

public import Aurora.Exec.InCircuitJoinSplit.Header
public import Aurora.Exec.InCircuitJoinSplit.Notes
public import Aurora.Exec.KeccakGkr384.Boundary

/-!
# JoinSplit calls into the batched Keccak permutation

The two branches of each binary compression tree precede its final call.
A spend starts with owner derivation, then the commitment and nullifier
trees, then one quaternary compression per path step. At depth zero the
commitment is already the root. Only real calls occupy boundary cells.
-/

set_option autoImplicit false
public section
namespace Aurora.Exec.InCircuitJoinSplit
open Aurora.Prelude Aurora.Exec.FieldsSoA
open Aurora.Protocol.CustodyAndSettlement
open Aurora.Exec.KeccakGkr384 (pack pack_size unpack unpack_pack)

@[expose] def treePorts (a b c d : Hash256) : List KState :=
  [compressionState a b, compressionState c d,
   compressionState (defaultCompress256 a b) (defaultCompress256 c d)]

@[expose] def notePorts (n : Pool5Note) : List KState :=
  treePorts ⟨jsBindTag,n.amount,0,0⟩ n.assetId n.owner n.salt

@[expose] def pathPorts : UInt32 → Hash256 → List Pool5QuadStep → List KState
  | _, _, [] => []
  | i, x, s :: rest => QuadPath.quadState (QuadPath.arrange i x s) ::
      pathPorts (i/4) (QuadPath.parent i x s) rest

@[expose] def inputPorts (s : InputOpening) (asset : Hash256) (v : UInt64) : List KState :=
  let n := s.note asset v
  let leaf := pool5Commit defaultCompress256 n
  compressionState ownerTag s.spendKey ::
    (notePorts n ++ (treePorts ⟨jsRouteTag,0,0,2⟩ leaf
      ⟨jsRouteTag,s.leafIdx.toUInt64,0,1⟩ s.spendKey ++ pathPorts s.leafIdx leaf s.path))

@[expose] def outputPorts (s : OutputOpening) (asset : Hash256) (v : UInt64) : List KState :=
  notePorts (s.note asset v)

theorem pathPorts_length (i : UInt32) (x : Hash256) (path : List Pool5QuadStep) :
    (pathPorts i x path).length = path.length := by
  induction path generalizing i x with
  | nil => rfl
  | cons s rest ih => rw [pathPorts, List.length_cons, ih, List.length_cons]

theorem inputPorts_length (s : InputOpening) (asset : Hash256) (v : UInt64) :
    (inputPorts s asset v).length = 7 + s.path.length := by
  simp only [inputPorts, notePorts, treePorts, List.length_cons, List.length_append,
    List.length_nil, pathPorts_length]
  omega

theorem outputPorts_length (s : OutputOpening) (asset : Hash256) (v : UInt64) :
    (outputPorts s asset v).length = 3 := rfl

/-- Read a digest only from an actual returned state. -/
@[expose] def portDigest (ys : List KState) (i : Nat) : Option Hash256 :=
  ys[i]?.map fun y => ⟨y.a00,y.a01,y.a02,y.a03⟩

private theorem pathPorts_last (i : UInt32) (x : Hash256) (s : Pool5QuadStep)
    (rest : List Pool5QuadStep) :
    portDigest ((pathPorts i x (s :: rest)).map keccakF1600) rest.length =
      some (pool5QuadRoot i x (s :: rest)) := by
  induction rest generalizing i x s with
  | nil =>
    rw [QuadPath.root_cons, pool5QuadRoot]
    rfl
  | cons t ts ih =>
    rw [pathPorts, List.map_cons, portDigest, List.length_cons, List.getElem?_cons_succ,
      QuadPath.root_cons]
    exact ih _ _ _

/-- Port 3 returns the commitment. Port 6 returns the nullifier. Path
ports start at 7, so the root for a nonempty path is at 6 + depth. -/
@[expose] def rootPort : Nat → Nat
  | 0 => 3
  | k+1 => k+7

/-- Identify the endpoints of any list of correct permutation responses,
including the endpoint shared by the two branches of a spend. -/
theorem inputPorts_extract (s : InputOpening) (asset : Hash256) (v : UInt64)
    (ys : List KState) (ok : ys = (inputPorts s asset v).map keccakF1600) :
    let leaf := pool5Commit defaultCompress256 (s.note asset v)
    portDigest ys 3 = some leaf ∧
    portDigest ys 6 = some (pool5Nullifier defaultCompress256 leaf s.spendKey s.leafIdx) ∧
    portDigest ys (rootPort s.path.length) = some (pool5QuadRoot s.leafIdx leaf s.path) := by
  intro leaf
  subst ys
  refine ⟨rfl, rfl, ?_⟩
  unfold inputPorts
  cases s.path with
  | nil => rfl
  | cons t ts =>
    simp only [List.length_cons, rootPort, notePorts, treePorts, List.cons_append, List.nil_append,
      List.map_cons, portDigest, List.getElem?_cons_succ]
    exact pathPorts_last s.leafIdx leaf t ts

theorem outputPorts_extract (s : OutputOpening) (asset : Hash256) (v : UInt64)
    (ys : List KState) (ok : ys = (outputPorts s asset v).map keccakF1600) :
    portDigest ys 2 = some (pool5Commit defaultCompress256 (s.note asset v)) := by
  subst ys
  rfl

/-- The public checks on the responses are equivalent to the corresponding
Pool5 note opening, provided the permutation relation holds at every call. -/
theorem inputPorts_iff (s : InputOpening) (d : Nat) (root asset nf : Hash256) (v : UInt64)
    (ys : List KState) (ok : ys = (inputPorts s asset v).map keccakF1600) :
    (s.path.length = d ∧ s.leafIdx.toNat < 4^d ∧
      portDigest ys (rootPort d) = some root ∧ portDigest ys 6 = some nf) ↔
    s.Valid d root asset nf v := by
  obtain ⟨_, hn, hr⟩ := inputPorts_extract s asset v ys ok
  unfold InputOpening.Valid
  refine and_congr_right fun len => ?_
  rw [len] at hr
  rw [hr, hn, Option.some.injEq, Option.some.injEq]

theorem outputPorts_iff (s : OutputOpening) (asset cm : Hash256) (v : UInt64)
    (ys : List KState) (ok : ys = (outputPorts s asset v).map keccakF1600) :
    portDigest ys 2 = some cm ↔ s.Valid asset cm v := by
  rw [outputPorts_extract s asset v ys ok, Option.some.injEq]
  rfl

/-- Consecutive ports, with the shared input/output cell at local index 8.
Construct a single flat array even for long lists of calls. -/
@[expose] def packedPorts (xs : List KState) : Array GF192Word :=
  (xs.flatMap fun x => (pack x (keccakF1600 x)).toList).toArray

theorem packedPorts_cons (x : KState) (xs : List KState) :
    packedPorts (x :: xs) = pack x (keccakF1600 x) ++ packedPorts xs := by
  apply Array.toList_inj.mp
  simp only [packedPorts, List.flatMap_cons, List.toList_toArray, Array.toList_append]

theorem packedPorts_size (xs : List KState) : (packedPorts xs).size = 17 * xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [packedPorts_cons, Array.size_append, pack_size, ih, List.length_cons, Nat.mul_succ,
      Nat.add_comm]

theorem packedPorts_get (xs : List KState) (i j : Nat) (hi : i < xs.length) (hj : j < 17) :
    (packedPorts xs)[17*i+j]? = (pack xs[i] (keccakF1600 xs[i]))[j]? := by
  induction xs generalizing i with
  | nil => exact False.elim (Nat.not_lt_zero i hi)
  | cons x xs ih =>
    rw [packedPorts_cons]
    cases i with
    | zero =>
      rw [Nat.mul_zero, Nat.zero_add, Array.getElem?_append_left (by rw [pack_size]; exact hj)]
      rfl
    | succ i =>
      rw [Array.getElem?_append_right (by rw [pack_size]; omega), pack_size,
        show 17*(i+1)+j-17 = 17*i+j by omega, ih i (Nat.lt_of_succ_lt_succ hi)]
      rfl

@[expose] def readPackedPort (a : Array GF192Word) (i : Nat) : Array GF192Word :=
  a.extract (17*i) (17*i+17)

theorem readPackedPort_exact (xs : List KState) (i : Nat) (hi : i < xs.length) :
    readPackedPort (packedPorts xs) i = pack xs[i] (keccakF1600 xs[i]) := by
  have sz : (readPackedPort (packedPorts xs) i).size = 17 := by
    rw [readPackedPort, Array.size_extract, packedPorts_size]
    omega
  apply Array.ext
  · rw [sz, pack_size]
  · intro j h₁ h₂
    have hj : j < 17 := by rwa [sz] at h₁
    apply Option.some.inj
    rw [← Array.getElem?_eq_getElem h₁, ← Array.getElem?_eq_getElem h₂,
      ← packedPorts_get xs i j hi hj, readPackedPort, Array.getElem?_extract]
    rw [readPackedPort, Array.size_extract] at h₁
    exact if_pos h₁

theorem unpack_packedPorts (xs : List KState) (i : Nat) (hi : i < xs.length) :
    unpack (readPackedPort (packedPorts xs) i) = (xs[i], keccakF1600 xs[i]) := by
  rw [readPackedPort_exact _ _ hi, unpack_pack]

end Aurora.Exec.InCircuitJoinSplit
end
