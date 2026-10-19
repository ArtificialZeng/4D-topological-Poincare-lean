import OriginalAdjunctionEndRestrictions

/- Owned audit for DS-081.  It checks the actual saved producer and the
literal endpoint/sublevel homeomorphisms, including the final theorem over one
actual `A`, `E` and `Φ`.  No `sorry` is present; the axiom prints must show
only the standard classical/quotient axioms. -/

open Poincare4D.ActualAllStrataPairPasting

#check originalBottomTrace
#check originalTopTrace
#check subtypeInterHomeomorph
#check subtypeAndCommHomeomorph
#check isEmbedding_originalBottom
#check isEmbedding_originalTop
#check originalBottomEndHomeomorph
#check originalTopEndHomeomorph
#check originalBottomEndHomeomorph_apply
#check originalTopEndHomeomorph_apply
#check originalBottomTraceHomeomorph
#check originalTopTraceHomeomorph
#check originalBottomTraceHomeomorph_apply
#check originalTopTraceHomeomorph_apply
#check originalBottomSublevelHomeomorph
#check originalTopSublevelHomeomorph
#check originalBottomSublevelHomeomorph_apply
#check originalTopSublevelHomeomorph_apply
#check exists_originalAdjunction_end_restrictions

#print axioms subtypeInterHomeomorph
#print axioms subtypeAndCommHomeomorph
#print axioms originalBottomEndHomeomorph
#print axioms originalTopEndHomeomorph
#print axioms originalBottomTraceHomeomorph
#print axioms originalTopTraceHomeomorph
#print axioms originalBottomSublevelHomeomorph
#print axioms originalTopSublevelHomeomorph
#print axioms exists_originalAdjunction_end_restrictions
