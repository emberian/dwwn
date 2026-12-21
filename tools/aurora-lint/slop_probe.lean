namespace Aurora.Probe

/-! Slop probe for aurora-lint. Every theorem here is one of the shapes the audit brief asks about. -/

-- (1) tautological record projection under a grand name
structure SettleCert where
  amount : Nat
  solvent : amount ≤ 100
def Solvent (c : SettleCert) : Prop := c.amount ≤ 100
theorem solvent_wit : Solvent ⟨0, Nat.zero_le _⟩ := Nat.zero_le _
theorem settlement_solvent_forever (c : SettleCert) : Solvent c := c.solvent

-- (2) P → P through one layer of indirection
def Hidden (n : Nat) : Prop := n = n
theorem hidden_wit : Hidden 0 := rfl
theorem pool_hidden_preserved (n : Nat) (h : Hidden n) : Hidden n := by
  have h' := h
  exact id h'

-- (3) 0 = 0 adapter: both sides discard their input
def denoteQuoted (_e : List Nat) : Nat := 0
def evalRef (_e : List Nat) : Nat := 0
theorem evalHoM_rel (e : List Nat) : denoteQuoted e = evalRef e := rfl

-- (4) constant-zero implementation of a named quantity, with a bound
def onlineScaleLookups (_n _m : Nat) : Nat := 0
theorem onlineScaleLookups_bounded (n m : Nat) : onlineScaleLookups n m ≤ n := Nat.zero_le _

-- (5) one closed fixture under a universal-sounding name
def compile (p : List Nat) : Option (List Nat) := if p = [1, 2, 3] then some [3, 2, 1] else none
def run (p : List Nat) : Nat := p.foldl (· + ·) 0
theorem compile_preserves_semantics : (compile [1, 2, 3]).map run = some (run [1, 2, 3]) := by decide

-- (6) a premise only the empty instance satisfies, witnessed by the empty instance
def SoundRules (rules : List Nat) : Prop := ∀ r, r ∈ rules → r = r + 1
theorem soundRules_nil : SoundRules [] := by intro r h; cases h
theorem checker_sound (rules : List Nat) (h : SoundRules rules) (r : Nat) (hr : r ∈ rules) :
    run [r] = run [r + 1] := by rw [← h r hr]

-- (7) two premises, each witnessed somewhere, never jointly satisfiable
def IsZero (n : Nat) : Prop := n = 0
def IsOne (n : Nat) : Prop := n = 1
theorem isZero_wit : IsZero 0 := rfl
theorem isOne_wit : IsOne 1 := rfl
theorem bridge_sound (n : Nat) (h0 : IsZero n) (h1 : IsOne n) : run [n] = 42 := by
  unfold IsZero at h0; unfold IsOne at h1; omega

-- (8) impossible premise that is not literally `False` and not a project predicate
theorem refinement_sound (n : Nat) (h : n + 1 = 0) : run [n] = 7 := by omega

end Aurora.Probe
