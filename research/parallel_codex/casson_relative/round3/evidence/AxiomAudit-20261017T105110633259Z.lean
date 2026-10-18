import ActualSurgeryBoundary

#print axioms Poincare4D.Round3ActualSurgeryBoundary.sphereCoordinates
#print axioms Poincare4D.Round3ActualSurgeryBoundary.replacement
#print axioms Poincare4D.Round3ActualSurgeryBoundary.replacement_coordinates
#print axioms Poincare4D.Round3ActualSurgeryBoundary.replacement_mem_sphere
#print axioms Poincare4D.Round3ActualSurgeryBoundary.replacement_isClosedEmbedding
#print axioms Poincare4D.Round3ActualSurgeryBoundary.replacement_gluing
#print axioms Poincare4D.Round3ActualSurgeryBoundary.replacement_disjoint_outer
#print axioms Poincare4D.Round3ActualSurgeryBoundary.capNormal
#print axioms Poincare4D.Round3ActualSurgeryBoundary.cap
#print axioms Poincare4D.Round3ActualSurgeryBoundary.cap_mem_sphere
#print axioms Poincare4D.Round3ActualSurgeryBoundary.cap_isClosedEmbedding
#print axioms Poincare4D.Round3ActualSurgeryBoundary.caps_disjoint
#print axioms Poincare4D.Round3ActualSurgeryBoundary.cap_gluing

run_cmd do
  let e ← Lean.getEnv
  let paths ← e.header.moduleNames.toList.mapM fun m => do
    let f ← Lean.findOLean m
    pure s!"{m}\t{f}"
  IO.FS.writeFile "evidence/imported-caches.tsv" (String.intercalate "\n" paths ++ "\n")
