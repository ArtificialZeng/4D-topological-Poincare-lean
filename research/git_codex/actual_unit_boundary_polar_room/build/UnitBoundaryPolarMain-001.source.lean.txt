import PolarRoomCore

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualUnitBoundaryPolarRoom
/-- Actual jet of the literal current-unit polar map, with its explicit inverse. -/
theorem actual_unit_boundary_polar_jet : unitBoundaryPolarJetTarget :=
  unitBoundaryPolarJetTarget_holds
/-- Actual caller-open physical room; only baseline and prescribed first-normal ray are retained. -/
theorem actual_unit_boundary_polar_room : unitBoundaryPolarRoomTarget :=
  unitBoundaryPolarRoomTarget_holds
end Poincare4D.ActualUnitBoundaryPolarRoom
#print axioms Poincare4D.ActualUnitBoundaryPolarRoom.actual_unit_boundary_polar_jet
#print axioms Poincare4D.ActualUnitBoundaryPolarRoom.actual_unit_boundary_polar_room
