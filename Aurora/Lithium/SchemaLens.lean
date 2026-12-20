module
public import Aurora.OS.Kernel.Ratchet
public import Aurora.OS.Evolution.TelescopeAndSchemaLens

/-! Schema installation across a certified machine upgrade. -/
public section
namespace Aurora.Lithium
open Aurora.Core Aurora.Core.Umem Aurora.Core.Syntax Aurora.OS Aurora.OS.Evolution

variable {A B : Type}

/-- Digest preservation follows from byte preservation for every codec. -/
@[expose] def unknownFieldsDigest (digest : ByteArray → Digest256) (row : Payload A) :=
  digest row.unknownFields

theorem positive_roundtrip_preserves_unknown_fields (digest : ByteArray → Digest256)
    (l : SymmetricEditLens A B) (row : Payload B) (edit : A → A) :
    let out := (positiveData l).push (Payload.map edit) row
    out.unknownFields = row.unknownFields ∧
      unknownFieldsDigest digest out = unknownFieldsDigest digest row :=
  ⟨(positiveData_roundtrip l row edit).1,rfl⟩

/-- Refuse the entire installation before opening a bucket, including
when an unknown mandatory caveat has merely been marked optional. -/
theorem negative_rejects_unknown_caveat_drop (src dst : Schema) (c : Caveat)
    (mem : c ∈ src.caveats) (must : c.mustUnderstand = true)
    (lost : ∀ d ∈ dst.caveats, d.key = c.key → d.mustUnderstand = false)
    (l : AuthorityLens A B) (rows : Buckets A) (ts : List (Turn A B)) :
    installAuthority src dst l rows ts = none := by
  rw [installAuthority, negative_authority_drops_caveat_rejected src dst c mem must lost]
  rfl

/-- Every admitted migration preserves the full sequence of permit
decisions and replies, final contents, and unknown bytes at every path. -/
theorem lazyBucketUpgrade_obs_eq_eagerUpgrade (src dst : Schema)
    (l : SymmetricEditLens A B) (rows : Buckets (Payload A)) (ts : List (Turn A B))
    (out) (ok : installUpgrade src dst l rows ts = some out) :
    (out.1, materializeMap (positiveData l) out.2) =
      bucketRun (eagerEdit (positiveData l)) (eagerUpgrade (positiveData l) rows)
        (ts.map Turn.payload) ∧
    (∀ k, (materializeMap (positiveData l) out.2 k).map Payload.unknownFields =
      (inspectRows rows k).map Payload.unknownFields) ∧
    (∀ tag ∈ src.tags, tag ∈ dst.tags) := by
  refine ⟨?_, installed_unknownFields l rows ts out ok, ?_⟩
  · unfold installUpgrade at ok
    split at ok
    · cases ok; exact lazyUpgrade_obs_eq_eagerUpgrade _ _ _
    · cases ok
  · unfold installUpgrade at ok
    split at ok
    · rename_i passed; exact (exhaustive_tags passed).2.2
    · cases ok

/-- Both executors project the same backing table from their terminating
observable state. No equality is assumed for internal meter counters. -/
theorem ratchet_upgrade {Sig : AlgSig} {Φ : List (Ty Sig × SecrecyLabel)}
    {Δ : List (BindEntry Sig)} {p q : Nat} {a : Ty Sig} {sec : SecrecyLabel}
    {inv : a.denote → ObsState → Prop} {old new : UpgradeBundle Sig Φ Δ p q a sec}
    (cert : ParetoRatchetCert inv old new) (l : SymmetricEditLens A B)
    (ts : List (Turn A B)) (project : ObsState → Buckets (Payload A))
    (src dst : Schema) (pass : checkSchema .positiveData src dst = true)
    (φ : PhiEnv Φ) (δ : DeltaEnv Δ) (s : MachineState) (v : a.denote) (u : MachineState)
    (obs : StepObs) (ok : bundleExec old φ δ s = (.ok v u,obs)) :
    ∃ u' obs' out, bundleExec new φ δ s = (.ok v u',obs') ∧ inv v (obsProj u') ∧
      installUpgrade src dst l (project (obsProj u')) ts = some out ∧
      (out.1, materializeMap (positiveData l) out.2) =
        bucketRun (eagerEdit (positiveData l)) (eagerUpgrade (positiveData l) (project (obsProj u)))
          (ts.map Turn.payload) := by
  obtain ⟨u',o',run,eq⟩ := cert.backward_live _ _ _ _ _ _ ok
  have installed : installUpgrade src dst l (project (obsProj u)) ts =
      some (bucketRun (lazyEdit (positiveData l)) (lazyUpgrade (project (obsProj u)))
        (ts.map Turn.payload)) := by rw [installUpgrade, ite_eq_left pass]
  refine ⟨u',o',_,run,?_,?_,(lazyBucketUpgrade_obs_eq_eagerUpgrade _ _ _ _ _ _ installed).1⟩
  · rw [eq]; exact cert.floor_sound _ _ _ _ _ _ ok
  · rw [eq]; exact installed

end Aurora.Lithium
