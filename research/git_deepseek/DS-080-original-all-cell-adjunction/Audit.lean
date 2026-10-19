import OriginalAllCellAdjunction

/- Owned audit for DS-080 CP1-CP3.  CP3 consumes the already compiled
`AllStrataBoundaryPreservation` two-end theorem through the repaired dependency
bank (`NativeEndBoundaryPreservation` path added by the host). -/

open Poincare4D.ActualAllStrataPairPasting

#check originalAdjunctionInitialHomeomorph
#check originalAdjunctionInitialHomeomorph_lower
#check originalAdjunctionInitialHomeomorph_cell
#check originalUpperMap_trace_bottom
#check originalUpperMap_trace_top
#check exists_originalAdjunction_upper_comparison
#check exists_originalAdjunction_upper_homeomorph

#print axioms originalAdjunctionInitialHomeomorph
#print axioms originalAdjunctionInitialHomeomorph_lower
#print axioms originalAdjunctionInitialHomeomorph_cell
#print axioms originalUpperMap_trace_bottom
#print axioms originalUpperMap_trace_top
#print axioms exists_originalAdjunction_upper_comparison
#print axioms exists_originalAdjunction_upper_homeomorph
