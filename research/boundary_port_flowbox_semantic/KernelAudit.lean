import Poincare4D.BoundaryPortFlowbox

open Set
open Poincare4D.BoundaryPortFlowbox

example (b : Bool) (p : (ℝ × ℝ) × ℝ)
    (ht : |p.1.1| < Poincare4D.GlobalPlumbingBoundarySeam.width / 4)
    (hu : |p.1.2| < Poincare4D.GlobalPlumbingBoundarySeam.width / 4)
    (hv : |p.2| < Real.pi) : p ∈ flowboxSource b :=
  box_mem_flowboxSource b p ht hu hv

#print axioms Poincare4D.BoundaryPortFlowbox.cornerHomeomorph
#print axioms Poincare4D.BoundaryPortFlowbox.baseHomeomorph
#print axioms Poincare4D.BoundaryPortFlowbox.isOpenEmbedding_flowbox
#print axioms Poincare4D.BoundaryPortFlowbox.flowboxMap_low_realization
#print axioms Poincare4D.BoundaryPortFlowbox.flowboxMap_high_coordinates
#print axioms Poincare4D.BoundaryPortFlowbox.flowboxMap_radial
#print axioms Poincare4D.BoundaryPortFlowbox.flowboxMap_rightRadial
#print axioms Poincare4D.BoundaryPortFlowbox.flowboxMap_outsidePath
