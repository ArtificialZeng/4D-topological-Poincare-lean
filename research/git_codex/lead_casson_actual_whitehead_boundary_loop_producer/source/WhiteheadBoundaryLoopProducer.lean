import WhiteheadOuterCompression
import DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.Moise252Producer

namespace Poincare4D.ActualDesignDatum

open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
open scoped Topology

/-- The original boundary Loop Theorem contract after inlining IsNullHomotopic. -/
theorem boundaryLoop252_eq_moise252 : BoundaryLoop252 = Moise252 := rfl

/-- The pinned Moise producer discharges the boundary premise of the signed compression. -/
theorem actualWhiteheadBoundaryLoop252 : BoundaryLoop252 := moise252

/-- Outer compression with only the compatible signed triangulation as a geometric input. -/
theorem actualOuterCompression_of_triangulation
    (b : Bool) (T : WhiteheadExteriorTriangulation b)
    (h : ¬ Function.Injective (FundamentalGroup.map (actualOuterBoundary b) innerPeripheralPhaseBase)) :
    ∃ d : C(closedDisk, prototypeExterior b), IsActualOuterCompression b T d :=
  actualOuterCompression_of_not_injective actualWhiteheadBoundaryLoop252 b T h

#print axioms actualWhiteheadBoundaryLoop252
#print axioms actualOuterCompression_of_triangulation

end Poincare4D.ActualDesignDatum
