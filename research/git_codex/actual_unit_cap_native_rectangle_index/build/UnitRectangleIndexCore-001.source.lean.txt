import UnitRectangleTransitionTopology
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualUnitCapNativeRectangleIndex
open Set Function Metric Topology
open scoped Manifold ContDiff Classical
open ManifoldRelativeImmersion ActualUnitBoundaryPolarRoom ActualUnitCapIntegerInsertion
open ActualUnitCapPrescribedSection ActualUnitCapNativeBottomCoordinates
open ActualUnitCapRelativeNormalMatching ActualUnitCapNativeRectangleCoordinates
open ActualUnitCapCommonOrientation ActualIntegerFramingObstruction
open ActualIntegerWholeBoundaryIndex ActualNativePatchBoundaryIndex ActualFramingCoordinateNaturality

theorem unitRectangleIndexChosenTarget_holds : unitRectangleIndexChosenTarget := by
  intro X _ _ _ _ cap hc C0 c theta0 beta a U E m caller L Sec R Mat tau h0 h1
  obtain ⟨b,hb,hmodels⟩ := integerWholeBoundaryIndexTarget_holds tau h0 h1
  obtain ⟨cm,hm,hw⟩ := hmodels m
  let T := rectTransition L Sec R Mat
  have hT : Continuous (fun p : Rect × ℂ=>T p.1 p.2) := rectTransition_joint L Sec R Mat
  let loop := varyingLinearLoop T hT (boundaryBase b) cm
  refine ⟨{
    T := T
    value := rectTransition_value L Sec R Mat
    native := fun q v=>(rectTransition_native L Sec R Mat q v).symm
    joint := hT
    operator_continuous := rectTransition_operator_continuous L Sec R Mat
    inverse_joint := rectTransition_inverse_joint L Sec R Mat
    det_continuous := rectTransition_det_continuous L Sec R Mat
    det_nonzero := rectTransition_det_nonzero L Sec R Mat
    bottom_compat := rectTransition_bottom L Sec R Mat
    corner_source := rectCorner_source L
    b := b
    boundary_formula := hb
    loop := loop
    loop_value := ?_
    winding := ?_ }⟩
  · intro z
    change T (boundaryBase b z) (cm z).val=_
    rw [hm z]
    exact rectTransition_native L Sec R Mat (boundaryBase b z) ClosedBoundaryTwistPatch.e1
  · have hv := varyingLinearLoop_winding T hT rectCorner (boundaryBase b) cm
    rw [hw] at hv
    change integerWinding (varyingLinearLoop T hT (boundaryBase b) cm)=_
    rw [hv]
    ring
end Poincare4D.ActualUnitCapNativeRectangleIndex
#print axioms Poincare4D.ActualUnitCapNativeRectangleIndex.unitRectangleIndexChosenTarget_holds
