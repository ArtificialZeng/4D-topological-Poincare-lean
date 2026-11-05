import NativeTubeRoleCanonicalCoordinates
import NativeProductOrientationReuse
import DifferentialGeometry.Topology.Manifold.SmoothOrientationCompatible

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology TopologicalSpace Module
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualNativeTubeRoleCoefficient
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Manifold
open ActualSmoothMorseNormalProducts ActualWhitneyMeetingEndpointSignComparison
open ActualIntersectionSign ActualSheetCoefficients ActualNativeOrientationNextSpec
open ActualSphereHomologyOutwardComparison TransverseSphereIntersections
local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2+1) := ⟨by simp⟩

def actualStandardNormalPlaneBasis : Basis (Fin 2) ℝ NativeTwo :=
  (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis

def actualStandardNormalProductBasis : Basis (Fin 4) ℝ (NativeTwo × NativeTwo) :=
  ((actualStandardNormalPlaneBasis.prod actualStandardNormalPlaneBasis).reindex finSumFinEquiv)

/-- The actual normal-first fold keeps every ordered standard basis vector. -/
theorem actual_standard_product_basis_fold :
    actualStandardNormalProductBasis.map productFourEquiv.toLinearEquiv =
      (Pi.basisFun ℝ (Fin 4)).map euclideanCoordinates4.symm.toLinearEquiv := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Basis conjugation of the actual ambient Jacobian preserves its real determinant. -/
theorem actual_ambient_matrix_det_eq
    (D : ActualIntersectionSign.E4 →L[ℝ] ActualIntersectionSign.E4) :
    (ambientJacobianMatrix D).det = LinearMap.det D.toLinearMap := by
  rw [ambientJacobianMatrix,derivativeMatrix,LinearMap.det_toMatrix']
  exact LinearMap.det_conj D.toLinearMap euclideanCoordinates4.toLinearEquiv

/-- Actual source orientation transported by its OWN-POINT chart derivative,
so the output lives in the coordinate model with its actual native instances. -/
def actualNativeSphereOutwardField (p : CleanSphereArcs.SphereTwo) :
    Orientation ℝ NativeTwo (Fin 2) :=
  Orientation.map (Fin 2) (chartTangentEquiv 𝓘(ℝ,NativeTwo) p).toLinearEquiv
    (actualSphereOutwardOrientation p)

/-- Genuine trivialization/own-point/preferred-chart composition. This keeps
the actual tangent source instances instead of unfolding them into the model. -/
theorem actual_sphere_trivialization_chart_transport
    (p x : CleanSphereArcs.SphereTwo) (hx : x ∈ (chartAt NativeTwo p).source) :
    ((trivializationAt NativeTwo (TangentSpace 𝓘(ℝ,NativeTwo)) p).continuousLinearEquivAt ℝ x
      (by simpa only [TangentBundle.trivializationAt_baseSet] using hx)).toLinearEquiv =
      (chartTangentEquiv 𝓘(ℝ,NativeTwo) x).toLinearEquiv.trans
        (preferredChartTangentEquiv 𝓘(ℝ,NativeTwo) p x hx).toLinearEquiv := by
  apply LinearEquiv.ext
  intro z
  change (trivializationAt NativeTwo (TangentSpace 𝓘(ℝ,NativeTwo)) p).continuousLinearEquivAt ℝ x _ z =
    preferredChartTangentEquiv 𝓘(ℝ,NativeTwo) p x hx (chartTangentEquiv 𝓘(ℝ,NativeTwo) x z)
  rw [Bundle.Trivialization.coe_continuousLinearEquivAt_eq,
    (trivializationAt_continuousLinearMapAt_eq_preferredChartTangentEquiv 𝓘(ℝ,NativeTwo) p x hx),
    chartTangentEquiv_eq_model]
  rfl

/-- The source orientation reading at its own point uses the actual own-point
chart derivative, with no equality of unrelated tangent fibres. -/
theorem actual_outwardChartSign_self_eq (p : CleanSphereArcs.SphereTwo) :
    outwardChartSign p p (mem_chart_source ActualSphereChartLocalIndex.E p) =
      if actualNativeSphereOutwardField p = actualStandardNormalPlaneBasis.orientation
        then (1:ℤ) else -1 := by
  unfold outwardChartSign actualNativeSphereOutwardField
  have ht : (trivializationAt NativeTwo (TangentSpace 𝓘(ℝ,NativeTwo)) p).continuousLinearEquivAt ℝ p
      (by simpa only [TangentBundle.trivializationAt_baseSet] using mem_chart_source NativeTwo p) =
        chartTangentEquiv 𝓘(ℝ,NativeTwo) p := by
    have hp := mem_chart_source NativeTwo p
    have hs : preferredChartTangentEquiv 𝓘(ℝ,NativeTwo) p p hp =
        ContinuousLinearEquiv.refl ℝ NativeTwo := by
      apply ContinuousLinearEquiv.ext
      funext z
      rw [preferredChartTangentEquiv_apply,mfderiv_extChartAt_self]
      rfl
    have hh := actual_sphere_trivialization_chart_transport p p hp
    rw [hs] at hh
    apply ContinuousLinearEquiv.ext
    funext z
    exact DFunLike.congr_fun hh z
  rw [ht]
  rfl

#print axioms actual_standard_product_basis_fold
#print axioms actual_ambient_matrix_det_eq
#print axioms actual_sphere_trivialization_chart_transport
#print axioms actual_outwardChartSign_self_eq
end Poincare4D.ActualNativeTubeRoleCoefficient
