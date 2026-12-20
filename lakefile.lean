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

@[default_target]
lean_exe «aurora-lint» where
  root := `Aurora.LintMain
  supportInterpreter := true

lean_lib «AuroraCostModel» where
  roots := #[`Aurora.Core.CostModel]

lean_exe «auroradoc-extract» where
  root := `Aurora.DocExtractMain
  supportInterpreter := true
