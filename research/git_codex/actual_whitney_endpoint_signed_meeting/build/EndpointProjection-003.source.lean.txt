import EndpointContinuity

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical unitInterval
namespace Poincare4D.ActualWhitneyEndpointSignedMeeting
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open NormalTubeParallelTransversality ActualOpenEdgeWhitney ActualCornerCollarGerms
open ActualLowerWhitneyRepresentative ActualZeroCornerLowerDeterminant
open ActualZeroCornerSignConstancy ActualOneCornerLowerCoefficient
open ManifoldRelativeImmersion ActualImmersionNormalFrame ActualNormalQuotientBundle
open SameRichCollarGenericDisk ActualCollarImmersionBridge ActualTransverseSphereCornerChart
open PrescribedCornerNormalFrame PrescribedLocalCornerPatch ActualWholeWhitneyBoundarySection
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {r s : ℝ} {O : Opens X}
  {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O}
  {Q : Opens X} {S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q}
  {a : NormalBall r} {b : NormalBall s}
  {A : TubeArcData O T Q S a b} {γL γR : ℝ → CellBoundary 3}

omit [T2Space X] in
/-- At a real transverse meeting, the second true normal projection is injective on
all tangent vectors of the first original slice, without an orientation/sign input. -/
theorem second_normal_first_slice_injective (u v : CellBoundary 3)
    (h : normalSlice O T a u=normalSlice Q S b v)
    (ht : TransverseSphereIntersections.MeetTransverseAt
      (normalSlice O T a) (normalSlice Q S b) u v h) :
    Injective ((mfderiv JFour 𝓘(ℝ,E2) (ambientNormal Q S) (normalSlice O T a u)).comp
      (mfderiv 𝓘(ℝ,E2) JFour (normalSlice O T a) u)) := by
  let D := mfderiv 𝓘(ℝ,E2) JFour (normalSlice O T a) u
  let N := mfderiv JFour 𝓘(ℝ,E2) (ambientNormal O T) (normalSlice O T a u)
  let M := mfderiv JFour 𝓘(ℝ,E2) (ambientNormal Q S) (normalSlice O T a u)
  have hzero : ∀ z : E2,N (D z)=0 := by
    intro z
    apply LinearMap.mem_ker.mp
    change D z∈(mfderiv JFour 𝓘(ℝ,E2) (ambientNormal O T) (normalSlice O T a u)).ker
    rw [ambientNormal_ker_eq_slice_range O T a u]
    exact ⟨z,rfl⟩
  have hp : Injective (N.prod M) := paired_normal_linear_injective O T Q S a b u v h ht
  intro z w hzw
  apply normalSlice_derivative_injective O T a u
  apply hp
  apply Prod.ext
  · exact (hzero z).trans (hzero w).symm
  · exact hzw

/-- Literal 2D determinant nonvanishing from an actual independent ordered pair. -/
theorem normal_det_ne_zero_of_independent (v w : E2)
    (hi : LinearIndependent ℝ ![v,w]) : normalDet v w≠0 := by
  have hn := not_mem_span_of_pair_independent v w hi
  have hv : v≠0 := hi.ne_zero 0
  intro hz
  apply hn
  by_cases h0 : v 0=0
  · have h1 : v 1≠0 := by
      intro he
      apply hv
      ext i
      fin_cases i <;> simp [h0,he]
    have hw0 : w 0=0 := by
      have hm : v 1*w 0=0 := by
        unfold normalDet at hz
        rw [h0] at hz
        linarith
      exact (mul_eq_zero.mp hm).resolve_left h1
    apply Submodule.mem_span_singleton.mpr
    refine ⟨w 1/v 1,?_⟩
    ext i
    fin_cases i <;> simp [PiLp.smul_apply,smul_eq_mul,h0,hw0,h1]
  · apply Submodule.mem_span_singleton.mpr
    refine ⟨w 0/v 0,?_⟩
    ext i
    fin_cases i
    · simp [PiLp.smul_apply,smul_eq_mul,h0]
    · simp only [PiLp.smul_apply,smul_eq_mul]
      apply (div_mul_eq_mul_div _ _ _).trans
      apply (div_eq_iff h0).mpr
      change w 0*v 1=w 1*v 0
      unfold normalDet at hz
      nlinarith

end Poincare4D.ActualWhitneyEndpointSignedMeeting
#print axioms Poincare4D.ActualWhitneyEndpointSignedMeeting.second_normal_first_slice_injective
#print axioms Poincare4D.ActualWhitneyEndpointSignedMeeting.normal_det_ne_zero_of_independent
