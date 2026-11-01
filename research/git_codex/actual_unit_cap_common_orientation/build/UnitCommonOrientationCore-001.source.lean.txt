import UnitTransitionContinuity
import UnitLeftAnchorCore
import UnitOrientationSignCore
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualUnitCapCommonOrientation
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
open ManifoldRelativeImmersion ActualUnitCapNativeBottomCoordinates ActualFramingCoordinateNaturality

theorem unitCommonOrientationGivenTarget_holds : unitCommonOrientationGivenTarget := by
  intro X _ _ _ _ cap hc C0 c theta0 beta a U E caller epsilon _he L hfixed Sec Bot Mat
  let T := fun m=>unitTransition (L m) (Sec m) (Bot m) (Mat m)
  have hanchor : ∀ m,T m (0 : Arc)=T 0 (0 : Arc) :=
    unitTransition_left_common epsilon L hfixed Sec Bot Mat
  refine ⟨{
    T := T
    value := fun m=>unitTransition_value (L m) (Sec m) (Bot m) (Mat m)
    operator_continuous := fun m=>unitTransition_operator_continuous (L m) (Sec m) (Bot m) (Mat m)
    inverse_joint := fun m=>unitTransition_inverse_joint (L m) (Sec m) (Bot m) (Mat m)
    det_continuous := fun m=>unitTransition_det_continuous (L m) (Sec m) (Bot m) (Mat m)
    det_nonzero := fun m=>unitTransition_det_nonzero (L m) (Sec m) (Bot m) (Mat m)
    boundary_trace := fun m=>unitTransition_boundary_trace (L m) (Sec m) (Bot m) (Mat m)
    actual_left_source := fun m=>bottom_left_source (L m) epsilon (hfixed m)
    actual_left_outside := fun m=>bottom_left_outside (L m)
    anchor := hanchor
    s := orientationSign (T 0 (0 : Arc))
    sign_actual := rfl
    sign_cases := actual_sign_cases (T 0 (0 : Arc))
    common_sign := ?_ }⟩
  intro m u
  exact (orientation_const_of_actual_det (T m)
    (unitTransition_det_continuous (L m) (Sec m) (Bot m) (Mat m))
    (unitTransition_det_nonzero (L m) (Sec m) (Bot m) (Mat m)) u).trans
      (congrArg orientationSign (hanchor m))
end Poincare4D.ActualUnitCapCommonOrientation
#print axioms Poincare4D.ActualUnitCapCommonOrientation.unitCommonOrientationGivenTarget_holds
