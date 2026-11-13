import PrefixComparisonProof
import Lean
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let modules : Array Name := #[`CorrectedFiniteStagesTarget, `CorrectedFiniteStagesCore,
    `CorrectedStageSystem, `CorrectedColimit, `CorrectedWindowComparison, `CorrectedFiniteConsumers,
    `FiniteSpinesTarget, `SpineRestrictions, `GeneratorPositive, `FiniteSpinesInstances,
    `PrefixComparisonTarget, `PrefixComparisonCore, `PrefixComparisonProof]
  let mut rows : Array String := #[]
  for m in modules do
    let mut found := false
    for i in [0:env.header.moduleNames.size] do
      if env.header.moduleNames[i]! == m then
        found := true
        let names := env.header.moduleData[i]!.constNames
        if names.isEmpty then throwError "Empty mathematical module {m}"
        for n in names do
          let some ci := env.find? n | throwError "UNKNOWN_CAPTURE_CONSTANT {n}"
          rows := rows.push s!"{m}\t{n}\t{reprStr ci.type}\n"
    unless found do throwError "Missing mathematical module {m}"
  liftIO <| IO.FS.writeFile
    "/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/lead_corrected_prefix_comparison/FROZEN_TYPES.txt"
    (String.join rows.toList)
  liftIO <| IO.println s!"EXACT_TYPES_CAPTURED {rows.size}"
