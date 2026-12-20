import Lake
open Lake DSL

package «dwwn» where
  leanOptions := #[
    ⟨`autoImplicit, false⟩
  ]

@[default_target]
lean_lib «Aurora» where
  roots := #[`Aurora]

@[default_target]
lean_lib «Aul4» where
  roots := #[`Aul4]

@[default_target]
lean_exe «aurora-audit» where
  root := `Aurora.AuditMain
