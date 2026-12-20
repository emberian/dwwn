"""
`auroradoc` v2 — Compiler-Coupled Multi-Scale HiGraph, First-Principles Cost-Floor,
and Ancestor Subsumption Workbench for Aurora & aul4 (Lean 4.37.1).

Shared JSON Pipeline Contracts (Single Source of Truth Across Extractor, Ancestor Indexer,
Slot-Template Layout/Validator, and Interactive HTML Renderer):

1. `build/auroradoc/lean_env.json` (produced by `lake exe auroradoc-extract` / `Aurora.DocExtractMain`):
   {
     "leanVersion": "4.37.1",
     "roots": ["Aurora", "Aul4", "Aurora.AuditMain"],
     "modules": [
       {
         "module": "Aurora.Core.Syntax",
         "file": "Aurora/Core/Syntax.lean",
         "lines": 1340,
         "reachableFromRoot": true,
         "imports": ["Aurora.Gate.NoScar", ...],
         "declCount": 88,
         "thmCount": 18,
         "verifiedExecCount": 16,
         "verifiedSoundCount": 0
       }
     ],
     "declarations": {
       "Aurora.Core.Syntax.Term": {
         "fullName": "Aurora.Core.Syntax.Term",
         "shortName": "Term",
         "module": "Aurora.Core.Syntax",
         "file": "Aurora/Core/Syntax.lean",
         "lineStart": 412,
         "lineEnd": 489,
         "kind": "inductive",          # "theorem" | "def" | "structure" | "inductive" | "abbrev"
         "signature": "inductive Term ...", # pretty-printed from Lean Environment (0 truncation!)
         "doc": "...",
         "axioms": [],                 # e.g. ["propext", "Quot.sound"]
         "usedConsts": ["Aurora.Core.FIPGrade", ...],
         "gateStamp": "verify_executable", # "verify_executable" | "verify_soundness" | "none"
         "strengthGrade": "type_or_def"    # For theorems: "universal_theorem" | "conditional_reduction" | "closed_instance_seed"
       }
     },
     "costCatalog": {
       "hardwareProfiles": [...],      # Named HW profiles (DRAM GB/s, L2/SRAM GB/s, CLMUL GOPS, Hash MB/s, Gas/CU rules)
       "workloads": [...]              # Lean-exported symbolic polynomial CostExpr ASTs for 60fps browser evaluation:
                                       # L_problem, F_clear, C_theory (ringOps, spongeBlocks, committedBits, dramSweepBytes,
                                       # randomTouches, proofBytes, verifierOps, rbrSecurityBitsAst), and tagged C_impl
     }
   }

2. `build/auroradoc/ancestors_and_claims.json` (produced by `tools/index_ancestors.py` from
   `docs/map/specs/*.toml` + relative `../<ancestor-repo>` filesystem verification; 0 absolute home paths!):
   {
     "ancestorSummary": {
       "reposScanned": [
         {"alias": "dww", "relDir": "../dregg-winter-workshop", "present": true,
          "totalClusters": 32, "subsumed": 18, "harvested": 6, "external": 3, "purged": 5, "darkMatter": 0}
       ],
       "clusters": [
         {
           "id": "dww-bushel",
           "repo": "dww",
           "relPath": "panzk/lean/PanZk/Bushel",
           "disposition": "SUBSUMED_TWIN", # "SUBSUMED_TWIN" | "HARVEST_GEM" | "REPLACED_BY_EXTERNAL" | "PURGED_SLOP" | "CARTOGRAPHED_TARGET"
           "targetNodeIds": ["os-umem", "os-sched", "os-pending", "os-belt", "os-upgrade"],
           "fileCount": 66,
           "loc": 24800,
           "sampleSymbols": ["UmemPcm", "CoReceipt", "Soonvar", "LiveUpgrade"],
           "whatDies": "Sidecar cap/soon lists, 1-bit PrefixUmem, unbounded settledIds tombstones",
           "mustPreserve": ["Bank-confined P_held quiescent invariant on yield", "CoReceipt offline-Alice subtractive hole"],
           "portLocEstimate": 1400
         }
       ]
     },
     "domains": [...],                 # 8 hierarchical domains (L0 -> L1 -> L2 sheets) using geometric slot templates
     "milestones": [...]               # End-to-end Milestone cards M1..M7 ("What Exact Statement Is Proved?")
   }

3. `CompiledAtlasPayload` (validated & laid out by `tools/auroradoc/layout_templates.py` + `validate.py`,
   rendered to single-file zero-CDN `docs/map/walkthrough.html` by `tools/auroradoc/ui_template.py`).
"""
