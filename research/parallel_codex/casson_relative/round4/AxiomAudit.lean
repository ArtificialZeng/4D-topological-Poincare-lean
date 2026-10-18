import ActualParentPage

#print axioms Poincare4D.Round4ActualBoundaryShrink.exists_boundary_shrink
#print axioms Poincare4D.Round4ActualPageStrip.exists_narrow_strip
#print axioms Poincare4D.Round4ActualOutsideCorrection.PortCircle
#print axioms Poincare4D.Round4ActualOutsideCorrection.Strip
#print axioms Poincare4D.Round4ActualOutsideCorrection.exists_real_correction
#print axioms Poincare4D.Round4ActualOutsidePage.unitPower
#print axioms Poincare4D.Round4ActualOutsidePage.field
#print axioms Poincare4D.Round4ActualOutsidePage.field_strip
#print axioms Poincare4D.Round4ActualOutsidePage.field_inner
#print axioms Poincare4D.Round4ActualOutsidePage.outsideGraph
#print axioms Poincare4D.Round4ActualOutsidePage.outsideGraph_isClosedEmbedding
#print axioms Poincare4D.Round4ActualOutsidePage.exists_actual_outside_page
#print axioms Poincare4D.Round4ActualLocalPage.Annulus
#print axioms Poincare4D.Round4ActualLocalPage.normalPhase
#print axioms Poincare4D.Round4ActualLocalPage.localPage
#print axioms Poincare4D.Round4ActualLocalPage.localPage_isClosedEmbedding
#print axioms Poincare4D.Round4ActualLocalPage.local_real_strip
#print axioms Poincare4D.Round4ActualLocalPage.basePoint
#print axioms Poincare4D.Round4ActualLocalPage.phase_basePoint
#print axioms Poincare4D.Round4ActualLocalPage.rightPhase
#print axioms Poincare4D.Round4ActualLocalPage.positive_seam
#print axioms Poincare4D.Round4ActualLocalPage.negative_seam
#print axioms Poincare4D.Round4ActualLocalPage.pagePorts
#print axioms Poincare4D.Round4ActualLocalPage.basePorts
#print axioms Poincare4D.Round4ActualLocalPage.PageDomain
#print axioms Poincare4D.Round4ActualLocalPage.pageHomeomorph
#print axioms Poincare4D.Round4ActualLocalPage.pageEmbedding
#print axioms Poincare4D.Round4ActualLocalPage.pageEmbedding_isClosedEmbedding
#print axioms Poincare4D.Round4ActualLocalPage.range_pageEmbedding
#print axioms Poincare4D.Round4ActualParentPage.exists_actual_parent_page
#print axioms Poincare4D.Round4ActualParentPage.exists_finite_parent_page

run_cmd do
  let e ← Lean.getEnv
  let paths ← e.header.moduleNames.toList.mapM fun m => do
    let f ← Lean.findOLean m
    pure s!"{m}\t{f}"
  IO.FS.writeFile "evidence/imported-caches.tsv" (String.intercalate "\n" paths ++ "\n")
