import Lake
open Lake DSL

package «aurora-soundness» where
  leanOptions := #[
    ⟨`autoImplicit, false⟩
  ]

require dwwn from ".."

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.37.1"

@[default_target]
lean_lib «AuroraSoundness» where
  roots := #[`AuroraSoundness]

lean_exe «soundness-check» where
  root := `AuroraSoundness.SoundnessCheckMain
  supportInterpreter := true
