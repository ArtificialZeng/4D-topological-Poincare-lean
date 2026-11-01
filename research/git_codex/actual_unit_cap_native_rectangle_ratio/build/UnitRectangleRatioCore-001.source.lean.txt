import UnitRatioFrontier
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualUnitCapNativeRectangleRatio
open Set Function Filter Metric Topology Bundle
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualImmersionSelfPairs ActualImmersionNormalFrame
open ActualUnitBoundaryPolarRoom ActualUnitCapIntegerInsertion ActualUnitPolarTwistPatch
open ActualOriginalSameCapBoundaryFrame ActualUnitCapNativeBottomCoordinates ActualUnitCapNativeRectangleCoordinates
open ActualNormalQuotientBundle ActualSmoothNormalTrivialization ActualIntegerFramingObstruction
open ActualUnitCapPrescribedSection ActualUnitCapRelativeNormalMatching

theorem unitRectangleRatioChosenTarget_holds : unitRectangleRatioChosenTarget := by
  intro X _ _ _ _ cap hc c theta0 beta a U E m caller M Dold L Sec Mat R
  exact ⟨{
    oldA := oldA L
    oldA_actual := oldA_actual L
    old_class_nonzero := old_class_nonzero L hc
    gOld := actualOld M Dold L
    old_value := oldReading_global M Dold L
    gNew := actualNew L Sec Mat R
    new_value := fun _=>rfl
    T := rectangleTransition L Sec Mat R
    T_value := rectangleTransition_value L Sec Mat R
    T_joint := rectangleTransition_joint L Sec Mat R
    T_native := rectangleTransition_native L Sec Mat R
    new_transition_reading := newReading_transition L Sec Mat R
    old_bottom := oldReading_bottom M Dold L
    new_bottom := newReading_bottom L Sec Mat R
    side_values := newReading_sides M Dold L Sec Mat R
    frontier_nonzero := frontier_new_nonzero M Dold L Sec Mat R
    rho := frontierRatio M Dold L Sec Mat R
    rho_value := frontierRatio_value M Dold L Sec Mat R
    three_sides_one := frontierRatio_three_sides M Dold L Sec Mat R
    bottom_ratio := frontierRatio_bottom M Dold L Sec Mat R }⟩
end Poincare4D.ActualUnitCapNativeRectangleRatio
#print axioms Poincare4D.ActualUnitCapNativeRectangleRatio.unitRectangleRatioChosenTarget_holds
