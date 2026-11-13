import PlacementSanityR3
import Lean
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let modules : Array Name := #[`CorrectedStageR3, `PlacementGeometryR3,
    `ControlledSBPlacementTargetR3, `RawComparisonTargetR3,
    `PlacementSuppliersR3, `PlacementProjectionR3, `PlacementSanityR3]
  let mut rows : Array String := #[]
  for m in modules do
    let mut found := false
    for i in [0:env.header.moduleNames.size] do
      if env.header.moduleNames[i]! == m then
        found := true
        for n in env.header.moduleData[i]!.constNames do
          let some ci := env.find? n | throwError "Missing {n}"
          rows := rows.push s!"{n}\t{reprStr ci.type}\n"
    unless found do throwError "Missing module {m}"
  liftIO <| IO.FS.writeFile
    "/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/lead_placement_contract_r3/FROZEN_TYPES.txt"
    (String.join rows.toList)
  logInfo m!"Captured {rows.size} declaration types"
