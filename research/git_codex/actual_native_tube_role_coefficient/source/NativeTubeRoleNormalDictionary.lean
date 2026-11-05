import NativeTubeRoleNormalSigns
import NativeTubeOrientationTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualNativeTubeRoleCoefficient
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts ManifoldRelativeImmersion
open NormalTubeParallelTransversality ActualTransverseSphereCornerChart
open ActualWhitneyMeetingEndpointSignComparison ActualIntersectionSign ActualSheetCoefficients
open ActualSphereHomologyOutwardComparison ActualNativeOrientationNextSpec ActualNativeEndpointOrientation
attribute [local instance] TopologicalSpace.Opens.instChartedSpace
local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2+1) := ⟨by simp⟩

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

/-- The actual outward chart comparison is a real unit. -/
theorem actual_outward_chart_sign_sq (p : CleanSphereArcs.SphereTwo) :
    outwardChartSign p p (mem_chart_source ActualSphereChartLocalIndex.E p) *
      outwardChartSign p p (mem_chart_source ActualSphereChartLocalIndex.E p) = 1 := by
  unfold outwardChartSign
  split_ifs <;> norm_num

theorem nativeTubeOutwardCorrection_sq {s : ℝ}
    (oX : DifferentialGeometry.ManifoldOrientation JFour X 4)
    (Q : Opens X) (S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q)
    (b : NormalBall s) (v : CellBoundary 3) :
    nativeTubeOutwardCorrection oX Q S b v * nativeTubeOutwardCorrection oX Q S b v = 1 := by
  have hn := nativeOrientationCorrection_sq oX (normalSlice Q S b v)
  have hk := integerSign_self_mul (source_equiv_matrix_det_ne_zero (normalBallValueDerivative b))
  have hc := integerSign_self_mul (ambient_equiv_matrix_det_ne_zero (tubeAmbientEquiv Q S b v))
  change integerSign (normalBallMatrix b).det * integerSign (normalBallMatrix b).det = 1 at hk
  change integerSign (tubeAmbientMatrix Q S b v).det * integerSign (tubeAmbientMatrix Q S b v).det = 1 at hc
  have ho := actual_outward_chart_sign_sq (sourceSphere v)
  unfold nativeTubeOutwardCorrection
  calc
    _ = (nativeOrientationCorrection oX (normalSlice Q S b v) *
          nativeOrientationCorrection oX (normalSlice Q S b v)) *
        (integerSign (normalBallMatrix b).det * integerSign (normalBallMatrix b).det) *
        (integerSign (tubeAmbientMatrix Q S b v).det * integerSign (tubeAmbientMatrix Q S b v).det) *
        (outwardChartSign (sourceSphere v) (sourceSphere v) _ *
          outwardChartSign (sourceSphere v) (sourceSphere v) _) := by ring
    _ = 1 := by rw [hn,hk,hc,ho]; norm_num

theorem nativeTubeOutwardCorrection_unit {s : ℝ}
    (oX : DifferentialGeometry.ManifoldOrientation JFour X 4)
    (Q : Opens X) (S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q)
    (b : NormalBall s) (v : CellBoundary 3) :
    nativeTubeOutwardCorrection oX Q S b v = 1 ∨ nativeTubeOutwardCorrection oX Q S b v = -1 := by
  apply Int.isUnit_iff.mp
  exact isUnit_iff_dvd_one.mpr ⟨nativeTubeOutwardCorrection oX Q S b v,
    (nativeTubeOutwardCorrection_sq oX Q S b v).symm⟩

variable {r s : ℝ} (O : Opens X) (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O)
  (Q : Opens X) (S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q)
  (a : NormalBall r) (b : NormalBall s)

/-- At every actual hit, the normal reading differs from the real ambient /
outward intersection coefficient by the computed SECOND-tube correction.
No correction constancy or successful orientation matching is an input. -/
theorem actual_native_normal_outward_dictionary
    (oX : DifferentialGeometry.ManifoldOrientation JFour X 4) (u v : CellBoundary 3)
    (h : normalSlice O T a u = normalSlice Q S b v) :
    nativeNormalDetIndex O T Q S a b u v =
      nativeTubeOutwardCorrection oX Q S b v *
        outwardMeetingCoefficient oX (sliceMap O T a) (sliceMap Q S b)
          (sourceSphere u) (sourceSphere v) (sourceMeeting u v h) := by
  have hpoint : normalSlice Q S b v = sliceMap O T a (sourceSphere u) :=
    h.symm.trans (sliceMap_source O T a u).symm
  have heq := congrArg (nativeOrientationCorrection oX) hpoint
  have hn := nativeOrientationCorrection_sq oX (sliceMap O T a (sourceSphere u))
  have ho := actual_outward_chart_sign_sq (sourceSphere v)
  rw [actual_native_normal_sign_dictionary O T Q S a b u v h]
  unfold nativeTubeOutwardCorrection outwardMeetingCoefficient
  rw [heq]
  symm
  calc
    _ = (nativeOrientationCorrection oX (sliceMap O T a (sourceSphere u)) *
          nativeOrientationCorrection oX (sliceMap O T a (sourceSphere u))) *
        (outwardChartSign (sourceSphere v) (sourceSphere v) _ *
          outwardChartSign (sourceSphere v) (sourceSphere v) _) *
        (outwardChartSign (sourceSphere u) (sourceSphere u) _ *
          integerSign (normalBallMatrix b).det * integerSign (tubeAmbientMatrix Q S b v).det *
          meetingCoefficient (sliceMap O T a) (sliceMap Q S b)
            (sourceSphere u) (sourceSphere v) (sourceMeeting u v h)) := by ring
    _ = _ := by rw [hn,ho]; ring

/-- Genuine reversed normal-index relation at the same physical point. Its
ratio is explicitly the two computed tube corrections; this theorem does NOT
assert that the ratio is uniform over a sphere or a family of normal values. -/
theorem actual_native_normal_role_ratio
    (oX : DifferentialGeometry.ManifoldOrientation JFour X 4) (u v : CellBoundary 3)
    (h : normalSlice O T a u = normalSlice Q S b v) :
    nativeNormalDetIndex O T Q S a b u v =
      (nativeTubeOutwardCorrection oX Q S b v * nativeTubeOutwardCorrection oX O T a u) *
        nativeNormalDetIndex Q S O T b a v u := by
  have hf := actual_native_normal_outward_dictionary O T Q S a b oX u v h
  have hg := actual_native_normal_outward_dictionary Q S O T b a oX v u h.symm
  have hx := actual_outward_meeting_coefficient_swap oX (sliceMap O T a) (sliceMap Q S b)
    (sourceSphere u) (sourceSphere v) (sourceMeeting u v h)
  rw [hf,hg,←hx]
  have hc := nativeTubeOutwardCorrection_sq oX O T a u
  calc
    _ = nativeTubeOutwardCorrection oX Q S b v *
        (1 * outwardMeetingCoefficient oX (sliceMap O T a) (sliceMap Q S b)
          (sourceSphere u) (sourceSphere v) (sourceMeeting u v h)) := by ring
    _ = nativeTubeOutwardCorrection oX Q S b v *
        ((nativeTubeOutwardCorrection oX O T a u * nativeTubeOutwardCorrection oX O T a u) *
          outwardMeetingCoefficient oX (sliceMap O T a) (sliceMap Q S b)
            (sourceSphere u) (sourceSphere v) (sourceMeeting u v h)) := by rw [hc]
    _ = _ := by ring

#print axioms nativeTubeOutwardCorrection_unit
#print axioms actual_native_normal_outward_dictionary
#print axioms actual_native_normal_role_ratio
end Poincare4D.ActualNativeTubeRoleCoefficient
