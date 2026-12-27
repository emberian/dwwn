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

lean_lib «AuroraSoundcalc» where
  roots := #[`Aurora.Proof.Soundcalc]

lean_lib «AuroraSymWp» where
  roots := #[`Aurora.Tactic.SymWp, `Aurora.Tactic.SymWpClients]

lean_lib «AuroraSurface» where
  roots := #[`Aurora.Surface.Elab, `Aurora.Surface.Examples]

lean_exe «auroradoc-extract» where
  root := `Aurora.DocExtractMain
  supportInterpreter := true

-- Build the paper's import roots as data, without linking their implementations.
lean_exe «aurora-paper-verify» where
  root := `Aurora.PaperVerifyMain
  supportInterpreter := true
  needs := #[`+Aurora.Meta.SkewTower.Liveness:olean, `+Aurora.OS.Evolution.SkewRatchet:olean,
    `+Aurora.Lift.SkewMosaicCfg:olean, `+Aurora.Exec.CircuitWholeViewZk:olean,
    `+Aurora.Prob.OwlAgility.Emulation:olean]

lean_exe «aurora-pbt» where
  root := `Aurora.PbtMain

lean_exe «aurora-compile» where
  root := `Aurora.CompileMain

lean_exe «aurorac-emit-golden» where
  root := `Aurora.AuroracEmitMain

lean_exe «aurora-prove» where
  root := `Aurora.ProveMain

lean_exe «aurora-verify» where
  root := `Aurora.VerifyMain

lean_exe «aurora-carry-bench» where
  root := `Aurora.CarryBenchMain

lean_exe «aurora-bench» where
  root := `Aurora.BenchMain

lean_exe «aurora-reflective-upgrade» where
  root := `Aurora.ReflectiveUpgradeMain

lean_exe «aurora-grove» where
  root := `Aurora.GroveMain

lean_exe «aurora-flow-clear» where
  root := `Aurora.FlowClearMain
