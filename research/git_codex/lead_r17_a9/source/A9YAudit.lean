import A9YSeamRead
import A9YSupplierR2
import A9YPinsR2
import A9YCurvatureObstruction
import A9YNegativeMiddleRead
import A9YSeamCoreHelpers
import A9YNegativeSeamReadR2
import A9YNegativeObstructionR2
import A9YHalfPlaneTaylor
import A9YPositiveJunctionRead
import A9YPositiveJunctionSeamR2
import A9YPositiveJoinedCoreObstructionR2
import A9YPositiveOffSupportFlatR2
import A9YPositiveGaugeTransition

noncomputable section
set_option autoImplicit false

namespace Poincare4D.A9Y.Audit
open Set
open PlacementContractR3 Thm51Rows34 Thm51Rows34.R2
open FiniteBranchingPlumbingTower (LevelTree Vertex PortIndex childCount)
open Poincare4D.A9X
open Poincare4D.A9Y

/-- Exact frozen signature check: T2 R2 supplier matching `SmoothStageLead.smoothStageTarget`. -/
example (T : LevelTree) (m : ℕ) : ∃ S : SmoothStage T m, SeamRead S :=
  smoothStageWithSeamRead T m

/-- Exact frozen signature check: T2 implies `SmoothStageLead.smoothStageTarget`. -/
example : SmoothStageLead.smoothStageTarget := fun T m =>
  let ⟨S, _⟩ := smoothStageWithSeamRead T m
  ⟨S⟩

/-- Exact frozen signature check: R2 negative pin refutation of frozen `Row3GeometryR32`. -/
example : IsEmpty (Row3GeometryR32 negativeUnaryTower negativePinnedR2.smoothStage joinSupport) :=
  negativePinnedR2_geometry_empty

/-- Exact frozen signature check: R2 negative pin refutation of `JoinedCoreAttachingRegular`. -/
example : ¬ JoinedCoreAttachingRegular negativePinnedR2.smoothStage negativeUnaryPort :=
  negativePinnedR2_not_joinedCoreAttachingRegular

/-- Exact frozen signature check: R2 positive pin refutation of standard-source geometry. -/
example : IsEmpty {E : Row3GeometryR32 unaryTower positivePinnedR2.smoothStage joinSupport //
    (E.core_immersion unaryPort).source = standardCharts GlobalSelfPlumbing.Plane} :=
  positivePinnedR2_standardSource_geometry_empty

/-- Exact frozen signature check: R2 positive pin refutation of cont5 `joinedCore` immersion
in ANY recharted source coordinates (emptiness of `positivePinnedGeometryR2OfRechartedCore`'s
core-immersion hypothesis). -/
example : IsEmpty {I : JoinedCoreImmersions positivePinnedAtlasR2 // ∀ a, (I a).source.regular = univ} :=
  positivePinnedR2_joinedCore_immersion_empty

/-- Exact frozen signature check: general negative attaching obstruction. -/
example {Q : LevelTree} (S : SmoothStage Q 2) (hS : SeamRead S)
    (B : BendNeighborhoodR32 Q) (a : PortIndex Q 1)
    (hneg : Q.sign 1 a.1 a.2 = true) (hOff : negativeMiddleAttachingSource a ∉ B a) :
    IsEmpty (Row3GeometryR32 Q S B) :=
  negativePort_attaching_obstruction S hS B a hneg hOff

#print axioms Poincare4D.A9Y.smoothStageWithSeamRead
#print axioms Poincare4D.A9Y.positivePinnedR2_seamRead
#print axioms Poincare4D.A9Y.negativePinnedR2_seamRead
#print axioms Poincare4D.A9Y.negativePort_attaching_obstruction
#print axioms Poincare4D.A9Y.negativePinnedR2_geometry_empty
#print axioms Poincare4D.A9Y.negativePinnedR2_not_joinedCoreAttachingRegular
#print axioms Poincare4D.A9Y.positiveJoinedCore_no_recharted_immersion
#print axioms Poincare4D.A9Y.positivePinnedR2_joinedCore_immersion_empty
#print axioms Poincare4D.A9Y.positivePinnedR2_standardSource_geometry_empty
#print axioms Poincare4D.A9Y.positiveCenterAttaching_flat_read
#print axioms Poincare4D.A9Y.seamToSwappedGauge_smoothAt
#print axioms Poincare4D.A9Y.seamToSwappedGauge_det_pos

end Poincare4D.A9Y.Audit
