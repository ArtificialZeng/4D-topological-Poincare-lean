import Poincare4D.GlobalPlumbingBoundarySeam

open Poincare4D.GlobalPlumbingBoundaryDefs
open Topology

example (negative : Bool) : CompactSpace (localBoundary negative ⊕ outsideBoundary) := inferInstance
example (negative : Bool) : T2Space (BoundarySpace negative) := inferInstance
example (negative : Bool) : IsClosedMap (boundaryMk negative) :=
  (continuous_boundaryMk negative).isClosedMap
example (negative : Bool) : IsQuotientMap (boundaryMk negative) :=
  IsQuotientMap.of_surjective_continuous (surjective_boundaryMk negative)
    (continuous_boundaryMk negative)

#print axioms Poincare4D.GlobalPlumbingBoundaryDefs.isQuotientMap_boundaryMk
#print axioms Poincare4D.GlobalPlumbingBoundarySeam.sourceHomeomorph
#print axioms Poincare4D.GlobalPlumbingBoundarySeam.seamMap_mem_boundary
#print axioms Poincare4D.GlobalPlumbingBoundarySeam.isOpenMap_boundarySeamMap
#print axioms Poincare4D.GlobalPlumbingBoundarySeam.isOpenEmbedding_boundarySeamMap
#print axioms Poincare4D.GlobalPlumbingBoundarySeam.isOpenEmbedding_boundarySeamChart
#print axioms Poincare4D.GlobalPlumbingBoundarySeam.localPort_mem_range_boundarySeamMap
#print axioms Poincare4D.GlobalPlumbingBoundarySeam.outsidePort_mem_range_boundarySeamMap
