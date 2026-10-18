import ActualOuterCalibration

#print axioms Poincare4D.ActualOuterCalibration.parentComparison_cocore
#print axioms Poincare4D.ActualOuterCalibration.parentCoordinates_cocore
#print axioms Poincare4D.ActualOuterCalibration.cancellation_cocore_base
#print axioms Poincare4D.ActualOuterCalibration.finiteOuterEnd
#print axioms Poincare4D.ActualOuterCalibration.correctedEnd_to_cocore
#print axioms Poincare4D.ActualOuterCalibration.cancellation_outerEnd_base
#print axioms Poincare4D.ActualOuterCalibration.no_realLinear_base_normalization
#print axioms Poincare4D.ActualOuterCalibration.rescaledCancellation
#print axioms Poincare4D.ActualOuterCalibration.rescaledCancellation_not_marked

run_cmd do
  let env ← Lean.getEnv
  let names := env.header.moduleNames.toList.map toString
  IO.FS.writeFile "imported-modules.txt" (String.intercalate "\n" names ++ "\n")
  let paths ← env.header.moduleNames.toList.mapM fun m => do
    let p ← Lean.findOLean m
    pure s!"{m}\t{p}"
  IO.FS.writeFile "imported-caches.tsv" (String.intercalate "\n" paths ++ "\n")
