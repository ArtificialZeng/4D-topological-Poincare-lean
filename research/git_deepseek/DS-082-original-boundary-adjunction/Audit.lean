import OriginalBoundaryAdjunction

/- Owned audit for DS-082.  It checks the actual saved original bottom
boundary-cell quotient, the literal original lower/cell formulas, the range
embedding, the exact union identity, and the final CP1 homeomorphism to the
literal original bottom trace.  No `sorry` is present; the axiom prints must
show only the standard classical/quotient axioms. -/

open Poincare4D.ActualAllStrataPairPasting

#check BottomBoundaryCells
#check bottomBoundaryCellInclusion
#check bottomBoundaryCellMap
#check bottomBoundaryLower
#check bottomBoundaryFace
#check bottomBoundaryCells_compactSpace
#check bottom_bottomBoundaryCellMap
#check bottomBoundaryCellMap_lower_iff
#check bottomBoundaryAttaching
#check bottomBoundaryFaceInclusion
#check bottomBoundaryAdjunction
#check continuous_bottomBoundaryCellMap
#check bottomBoundaryCellMap_injective
#check continuous_f₀_of_hbottom
#check bottomBoundaryUnionHomeomorph
#check bottomBoundaryUnionHomeomorph_lower
#check bottomBoundaryUnionHomeomorph_cell
#check bottomBoundaryUnionHomeomorph_trace
#check bottomBoundaryEmbedHomeomorph
#check bottomBoundaryTraceUnionHomeomorph
#check bottomBoundaryUnion_eq
#check bottomBoundaryAdjunctionHomeomorph

#print axioms bottomBoundaryCells_compactSpace
#print axioms bottom_bottomBoundaryCellMap
#print axioms bottomBoundaryCellMap_lower_iff
#print axioms continuous_bottomBoundaryCellMap
#print axioms bottomBoundaryCellMap_injective
#print axioms continuous_f₀_of_hbottom
#print axioms bottomBoundaryUnionHomeomorph
#print axioms bottomBoundaryUnionHomeomorph_lower
#print axioms bottomBoundaryUnionHomeomorph_cell
#print axioms bottomBoundaryUnionHomeomorph_trace
#print axioms bottomBoundaryEmbedHomeomorph
#print axioms bottomBoundaryTraceUnionHomeomorph
#print axioms bottomBoundaryUnion_eq
#print axioms bottomBoundaryAdjunctionHomeomorph
