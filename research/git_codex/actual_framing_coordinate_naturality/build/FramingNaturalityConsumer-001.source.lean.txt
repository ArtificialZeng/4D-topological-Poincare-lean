import DiskTransitionHomotopy
import LinearWindingNaturality

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Bundle Topology TopologicalSpace unitInterval
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualFramingCoordinateNaturality
open ActualIntegerFramingObstruction ManifoldRelativeImmersion ActualImmersionNormalFrame
open ActualNormalQuotientBundle ActualSmoothNormalQuotientBundle ActualSmoothNormalTrivialization
open ActualWhitneyBoundaryFraming ActualWhitneyBoundaryExtension ActualWhitneyCircle

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {d : ℂ→X} {hd : ContMDiff IPlane JFour ∞ d} {S : Set ℂ}
  {E : S ≃ₜ ClosedDisk} {sigma : ActualBoundarySection d S E}

/-- Sigma remains IDENTICAL: only new-coordinates after old-coordinate-inverse
are changed, and the center's actual real determinant decides the sign. -/
theorem same_sigma_signed_coordinate_change
    (D D' : ActualIntegerFramingData d hd S E sigma) :
    integerWinding D'.loop=
      orientationSign (actualCoordinateTransition D D' (diskCenter E))*integerWinding D.loop := by
  exact (integerWinding_homotopy ⟨actualCoordinateTransitionHomotopy D D'⟩).trans
    (linearWindingNaturalityTarget_holds _ _)

theorem actualFramingCoordinateNaturalityTarget_holds : actualFramingCoordinateNaturalityTarget := by
  intro X _ _ _ _ d hd S hS E himm hint sigma D D'
  exact same_sigma_signed_coordinate_change D D'

theorem orientation_preserving_framing_coordinates
    (D D' : ActualIntegerFramingData d hd S E sigma)
    (hdet : 0<LinearMap.det
      (actualCoordinateTransition D D' (diskCenter E) : ℂ→ₗ[ℝ]ℂ)) :
    integerWinding D'.loop=integerWinding D.loop := by
  rw [same_sigma_signed_coordinate_change D D']
  simp [orientationSign,hdet]

theorem orientation_reversing_framing_coordinates
    (D D' : ActualIntegerFramingData d hd S E sigma)
    (hdet : LinearMap.det
      (actualCoordinateTransition D D' (diskCenter E) : ℂ→ₗ[ℝ]ℂ)<0) :
    integerWinding D'.loop= -integerWinding D.loop := by
  rw [same_sigma_signed_coordinate_change D D']
  simp [orientationSign,not_lt.mpr hdet.le]

/-- The previous zero-invariance now follows directly from the stronger
signed formula, without using the older extension-equivalence proof. -/
theorem coordinate_zero_iff_from_signed
    (D D' : ActualIntegerFramingData d hd S E sigma) :
    integerWinding D'.loop=0 ↔ integerWinding D.loop=0 := by
  rw [same_sigma_signed_coordinate_change D D']
  by_cases hdet : 0<LinearMap.det
    (actualCoordinateTransition D D' (diskCenter E) : ℂ→ₗ[ℝ]ℂ)
  · simp [orientationSign,hdet]
  · simp [orientationSign,hdet]

/-- Exact fully expanded original loop raw statement. -/
theorem raw_linear_winding_naturality_consumer :
∀ (A : ℂ ≃L[ℝ] ℂ) (c : C(Circle,Punctured)),
    integerWinding (linearLoop A c)=orientationSign A*integerWinding c := linearWindingNaturalityTarget_holds

/-- Exact fully expanded original SAME-sigma, two-genuine-coordinate statement. -/
theorem raw_actual_framing_naturality_consumer :
∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (d : ℂ→X) (hd : ContMDiff IPlane JFour ∞ d)
    (S : Set ℂ) (hS : IsCompact S) (E : S ≃ₜ ClosedDisk)
    (himm : ∀ z∈S,Injective (mfderiv IPlane JFour d z))
    (hint : ∀ z∈S,JFour.IsInteriorPoint (d z))
    (sigma : ActualBoundarySection d S E)
    (D D' : ActualIntegerFramingData d hd S E sigma),
    integerWinding D'.loop=
      orientationSign (actualCoordinateTransition D D' (diskCenter E))*integerWinding D.loop := actualFramingCoordinateNaturalityTarget_holds

end Poincare4D.ActualFramingCoordinateNaturality
#print axioms Poincare4D.ActualFramingCoordinateNaturality.actualFramingCoordinateNaturalityTarget_holds
#print axioms Poincare4D.ActualFramingCoordinateNaturality.raw_linear_winding_naturality_consumer
#print axioms Poincare4D.ActualFramingCoordinateNaturality.raw_actual_framing_naturality_consumer
