import EdgeCalibrationFrozenTypes
import Lean
open Lean Elab Command in
run_cmd do
 let env := (← getEnv).setExporting false
 let modules := #[`EdgeCalibrationTarget,`EdgeCalibrationSpecialization,`EdgeCalibrationPartialTarget,
   `EdgeCalibrationCorrected,`EdgeCalibrationTwist,`EdgeCalibrationFrozenTypes]
 let mut pairs : List (String × Json) := []
 for m in modules do
  for i in [0:env.header.moduleNames.size] do
   if env.header.moduleNames[i]! == m then
    for n in env.header.moduleData[i]!.constNames do
     match env.find? n with
     | some (.thmInfo th) => pairs := (n.toString,Json.str (reprStr th.type)) :: pairs
     | _ => pure ()
 liftIO <| IO.FS.writeFile
   "/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_edge_calibration/FROZEN_THEOREM_TYPES.json"
   ((Json.mkObj pairs).compress ++ "\n")
 liftIO <| IO.println s!"EXACT_THEOREM_TYPE_EXPRESSIONS_CAPTURED {pairs.length}"
