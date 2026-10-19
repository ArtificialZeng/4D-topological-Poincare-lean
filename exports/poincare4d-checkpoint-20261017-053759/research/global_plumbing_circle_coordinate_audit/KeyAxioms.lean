import Poincare4D.GlobalPlumbingCircleCoordinate
import Poincare4D.GlobalPlumbingBoundaryLoop

#print axioms Poincare4D.GlobalPlumbingCircleCoordinate.coreCoordinate_core
#print axioms Poincare4D.GlobalPlumbingCircleCoordinate.coordinate_local
#print axioms Poincare4D.GlobalPlumbingCircleCoordinate.coordinate_outside
#print axioms Poincare4D.GlobalPlumbingCircleCoordinate.coordinate_markedCircle_homotopic
#print axioms Poincare4D.GlobalPlumbingCircleCoordinate.homotopyEquivCircle

open Poincare4D
open Poincare4D.GlobalSelfPlumbing
open Poincare4D.GlobalPlumbingBoundaryDefs
open DifferentialGeometry.Topology
open scoped Topology

example (negative : Bool) (p : Space negative) :
    (GlobalPlumbingCircleCoordinate.homotopyEquivCircle negative).toFun p =
      GlobalPlumbingCircleCoordinate.coordinate negative p := rfl

example (negative : Bool) (t : unitInterval) :
    GlobalPlumbingCircleCoordinate.coordinate negative
      (GlobalPlumbingBoundaryLoop.localBoundaryPath negative t : Space negative) = 0 :=
  GlobalPlumbingCircleCoordinate.coordinate_local negative
    (GlobalPlumbingBoundaryLoop.localBoundaryPoint negative
      (GlobalPlumbingBoundaryLoop.localPhysicalPath negative t))

example (negative : Bool) (t : unitInterval) :
    GlobalPlumbingCircleCoordinate.coordinate negative
      (GlobalPlumbingBoundaryLoop.outsideBoundaryPath negative t : Space negative) =
      GlobalPlumbingCircleCoordinate.sourceCircle
        ⟨(GlobalPlumbingBoundaryLoop.outsideBoundaryPoint t).1.1,
          (GlobalPlumbingBoundaryLoop.outsideBoundaryPoint t).1.1.2.1⟩ :=
  GlobalPlumbingCircleCoordinate.coordinate_outside negative
    (GlobalPlumbingBoundaryLoop.outsideBoundaryPoint t)
