import Round2ActualOuterLift
import Round2ActualRoofTori

#print axioms Poincare4D.Round2ActualOuterLift.fold_outer_iff
#print axioms Poincare4D.Round2ActualOuterLift.full_outer_preimage
#print axioms Poincare4D.Round2ActualOuterLift.outer_rim_preimage
#print axioms Poincare4D.Round2ActualOuterLift.outerHalf_mem_sphere
#print axioms Poincare4D.Round2ActualOuterLift.sphereOuterHalf
#print axioms Poincare4D.Round2ActualOuterLift.sphereOuterHalf_gluing
#print axioms Poincare4D.Round2ActualOuterLift.cutToFilled
#print axioms Poincare4D.Round2ActualOuterLift.filled_full_outer_preimage
#print axioms Poincare4D.Round2ActualOuterLift.filled_outer_rim_preimage
#print axioms Poincare4D.Round2ActualRoofTori.roofBand
#print axioms Poincare4D.Round2ActualRoofTori.roofBand_coordinates
#print axioms Poincare4D.Round2ActualRoofTori.range_roofBand
#print axioms Poincare4D.Round2ActualRoofTori.whole_roof_torus_coordinates
#print axioms Poincare4D.Round2ActualRoofTori.actual_filled_torus_coordinate_completion

run_cmd do
  let env ← Lean.getEnv
  let paths ← env.header.moduleNames.toList.mapM fun m => do
    let p ← Lean.findOLean m
    pure s!"{m}\t{p}"
  IO.FS.writeFile "evidence-round2/imported-caches.tsv" (String.intercalate "\n" paths ++ "\n")
