import NativeTubeRoleOrientationAlgebra

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped Manifold Classical
namespace Poincare4D.ActualNativeTubeRoleCoefficient
open ActualWhitneyMeetingEndpointSignComparison ActualNativeOrientationNextSpec ActualNativeEndpointOrientation

def nativeOrientationTest
    (o q : Orientation ℝ NativeFour (Fin (Module.finrank ℝ NativeFour))) : ℤ :=
  if o = q then 1 else -1

/-- Two genuine orientations differ by their two actual readings against
one reference orientation. This introduces no assigned geometric frame. -/
theorem native_orientation_test_reference
    (o q : Orientation ℝ NativeFour (Fin (Module.finrank ℝ NativeFour))) :
    nativeOrientationTest o q =
      nativeOrientationTest o standardNativeOrientation * nativeOrientationTest q standardNativeOrientation := by
  have hn : standardNativeOrientation ≠ -standardNativeOrientation := Module.Ray.ne_neg_self _
  rcases Orientation.eq_or_eq_neg o standardNativeOrientation (by simp) with ho|ho <;>
    rcases Orientation.eq_or_eq_neg q standardNativeOrientation (by simp) with hq|hq <;>
    simp [nativeOrientationTest,ho,hq,hn,Ne.symm hn]

/-- The orientation action of a real invertible four-frame is a permutation
of the two orientations, so its two equality tests agree. -/
theorem native_orientation_map_test
    (o : Orientation ℝ NativeFour (Fin (Module.finrank ℝ NativeFour)))
    (D : NativeFour ≃L[ℝ] NativeFour) :
    (if o = Orientation.map _ D.toLinearEquiv standardNativeOrientation then (1:ℤ) else -1) =
      nativeOrientationTest (Orientation.map _ D.toLinearEquiv o) standardNativeOrientation := by
  have hn : standardNativeOrientation ≠ -standardNativeOrientation := Module.Ray.ne_neg_self _
  rcases Orientation.eq_or_eq_neg o standardNativeOrientation (by simp) with ho|ho <;>
    rcases Orientation.eq_or_eq_neg (Orientation.map _ D.toLinearEquiv standardNativeOrientation)
      standardNativeOrientation (by simp) with hd|hd <;>
    simp [nativeOrientationTest,ho,hd,Orientation.map_neg,hn,Ne.symm hn]
  all_goals exact neg_neg standardNativeOrientation

/-- Reuse the existing genuine native orientation/determinant comparison;
only convert its actual orientation equality test to the pushed-forward form. -/
theorem native_orientation_determinant_pushforward
    (o : Orientation ℝ NativeFour (Fin (Module.finrank ℝ NativeFour)))
    (D : NativeFour ≃L[ℝ] NativeFour) :
    (if o = standardNativeOrientation then (1:ℤ) else -1) * integerSign (LinearMap.det D.toLinearMap) =
      nativeOrientationTest (Orientation.map _ D.toLinearEquiv o) standardNativeOrientation :=
  (native_orientation_comparison o D).trans (native_orientation_map_test o D)

#print axioms native_orientation_test_reference
#print axioms native_orientation_map_test
#print axioms native_orientation_determinant_pushforward
end Poincare4D.ActualNativeTubeRoleCoefficient
