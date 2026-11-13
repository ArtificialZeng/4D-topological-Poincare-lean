import PlacementProjectionR2

/-! Version2 adapter for the request bridge. Original theorem INCOMPLETE. -/
namespace Poincare4D.Section10RequestBridge.Placement
export Poincare4D.PlacementContractR2
  (GeometricTower SixStageGeometry SourcePlacement RawModelComparison CollarLift
   ControlledSBPlacement sourceTheorem51Target rawModelComparisonTarget collarLiftTarget
   assemblePlacement controlledSBPlacement_of_three)
export Poincare4D.PlacementContractR2.ControlledSBPlacement
  (toPlacement toPlacement_intoTower toPlacement_attaching_model)
abbrev controlledPlacementTarget := Poincare4D.PlacementContractR2.controlledSBPlacementTargetR2
end Poincare4D.Section10RequestBridge.Placement
