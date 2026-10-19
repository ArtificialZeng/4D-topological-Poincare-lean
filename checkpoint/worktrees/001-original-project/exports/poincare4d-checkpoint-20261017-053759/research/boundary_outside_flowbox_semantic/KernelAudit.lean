import Poincare4D.BoundaryOutsideFlowbox

open Set
open DifferentialGeometry.Topology
open Poincare4D.GlobalSelfPlumbing
open Poincare4D.BoundaryOutsideFlowbox

example (negative : Bool) :
    adjunctionMk (localPorts negative) outsidePorts ⁻¹'
      (outsideInclusion negative '' outsideWindow) = Sum.inr '' outsideWindow :=
  Poincare4D.GlobalPlumbingInteriorCharts.preimage_outsideInclusion_image negative
    outsidePorts_not_mem_window

#print axioms Poincare4D.BoundaryOutsideFlowbox.isOpen_window_image
#print axioms Poincare4D.BoundaryOutsideFlowbox.range_boundaryChart
#print axioms Poincare4D.BoundaryOutsideFlowbox.isOpenEmbedding_boundaryChart
#print axioms Poincare4D.BoundaryOutsideFlowbox.baseCoordinates
#print axioms Poincare4D.BoundaryOutsideFlowbox.isOpenEmbedding_flowbox
#print axioms Poincare4D.BoundaryOutsideFlowbox.flowbox_core
#print axioms Poincare4D.BoundaryOutsideFlowbox.exists_uniform_strip
