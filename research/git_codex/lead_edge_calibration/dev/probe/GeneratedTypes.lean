import EdgeCalibrationFrozenTypes
import Lean
open Lean Elab Command in
run_cmd do
 let env ← getEnv
 for m in #[`EdgeCalibrationTarget,`EdgeCalibrationSpecialization,`EdgeCalibrationPartialTarget,`EdgeCalibrationCorrected,`EdgeCalibrationTwist] do
  for i in [0:env.header.moduleNames.size] do
   if env.header.moduleNames[i]! == m then
    for n in env.header.moduleData[i]!.constNames do
     match env.find? n with
     | some (.thmInfo th) => logInfo m!"THEOREM {n}\n{th.type}"
     | _ => pure ()
#print Poincare4D.EdgeCalibration.EdgeData.mk.sizeOf_spec
