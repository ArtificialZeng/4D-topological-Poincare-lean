import NativeMeetingSourceTransport

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff
namespace Poincare4D.ActualWhitneyMeetingEndpointSignComparison
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open TransverseSphereIntersections ManifoldRelativeImmersion
open NormalTubeParallelTransversality ActualSheetCoefficients
local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))=2+1) := ⟨by simp⟩

/-- True canonical equal-atlas source transport preserves the exact represented native derivative. -/
theorem equalSet_map_represented_derivative {Y H F Z G W : Type} [TopologicalSpace Y]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace W]
    (Imodel : ModelWithCorners ℝ F H) (Jmodel : ModelWithCorners ℝ G W)
    [TopologicalSpace Z] [ChartedSpace W Z] [IsManifold Jmodel ∞ Z]
    {U V : Set Y} (h : U=V) [ChartedSpace H V] [IsManifold Imodel ∞ V] :
    letI := equalSetChartedSpace (H:=H) h
    letI : IsManifold Imodel ∞ U := equalSet_isManifold Imodel h
    let D := equalSetDiffeomorph Imodel h
    ∀ (f : U → Z) (u : U),
      representDerivative (chartTangentEquiv Imodel (D u)).symm
        (chartTangentEquiv Jmodel ((f ∘ D.symm) (D u)))
        (mfderiv Imodel Jmodel (f ∘ D.symm) (D u)) =
      representDerivative (chartTangentEquiv Imodel u).symm
        (chartTangentEquiv Jmodel (f u)) (mfderiv Imodel Jmodel f u) := by
  subst V
  dsimp only
  intro f u
  rfl

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {r : ℝ}

omit [T2Space X] in
theorem metric_slice_represented_derivative (O : Opens X)
    (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O)
    (a : NormalBall r) (u : CellBoundary 3) :
    firstSheetDerivative (sliceMap O T a) (sourceSphere u)=
      representDerivative (chartTangentEquiv 𝓘(ℝ,E2) u).symm
        (chartTangentEquiv JFour (normalSlice O T a u))
        (mfderiv 𝓘(ℝ,E2) JFour (normalSlice O T a) u) :=
  equalSet_map_represented_derivative 𝓘(ℝ,E2) JFour cellBoundary3_set_eq_sphere
    (normalSlice O T a) u

omit [T2Space X] in
/-- Exact transformed second-sheet derivative needed by the true joint matrix block. -/
theorem metric_slice_derivative (O : Opens X)
    (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O)
    (a : NormalBall r) (u : CellBoundary 3) :
    firstSheetDerivative (sliceMap O T a) (sourceSphere u)=
      (coordinateTubeDerivativeAt O T (a,u)).toContinuousLinearMap.comp
        (ContinuousLinearMap.inr ℝ E2 E2) := by
  rw [metric_slice_represented_derivative]
  exact representedSliceDerivative O T a u

end Poincare4D.ActualWhitneyMeetingEndpointSignComparison
#print axioms Poincare4D.ActualWhitneyMeetingEndpointSignComparison.metric_slice_derivative
