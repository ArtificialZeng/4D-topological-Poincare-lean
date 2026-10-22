import BoundaryCoordinateTwist
import Mathlib.LinearAlgebra.Determinant

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Bundle Topology TopologicalSpace unitInterval
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualFramingCoordinateNaturality
open ActualIntegerFramingObstruction ManifoldRelativeImmersion ActualImmersionNormalFrame
open ActualNormalQuotientBundle ActualSmoothNormalQuotientBundle ActualSmoothNormalTrivialization
open ActualWhitneyBoundaryFraming ActualWhitneyBoundaryExtension ActualWhitneyCircle

/-- The ACTUAL real determinant, with sign in integers. -/
def orientationSign (A : ℂ ≃L[ℝ] ℂ) : ℤ :=
  if 0 < LinearMap.det (A : ℂ →ₗ[ℝ] ℂ) then 1 else -1

def linearLoop (A : ℂ ≃L[ℝ] ℂ) (c : C(Circle,Punctured)) : C(Circle,Punctured) :=
  ⟨fun u=>⟨A (c u).val,fun h=>(c u).property (A.injective (h.trans (map_zero A).symm))⟩,
    (A.continuous.comp (continuous_subtype_val.comp c.continuous)).subtype_mk _⟩

def linearWindingNaturalityTarget : Prop :=
  ∀ (A : ℂ ≃L[ℝ] ℂ) (c : C(Circle,Punctured)),
    integerWinding (linearLoop A c)=orientationSign A*integerWinding c

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {d : ℂ→X} {hd : ContMDiff IPlane JFour ∞ d} {S : Set ℂ}
  {E : S ≃ₜ ClosedDisk} {sigma : ActualBoundarySection d S E}

def diskCenter (E : S ≃ₜ ClosedDisk) : S := E.symm ⟨0,by simp⟩

/-- Actual coordinate change: new coordinates AFTER the old inverse, in the
SAME literal fibre. Neither a desired homotopy nor naturality is an input. -/
def actualCoordinateTransition (D D' : ActualIntegerFramingData d hd S E sigma)
    (z : S) : ℂ ≃L[ℝ] ℂ := by
  letI := D.disk_linear
  letI := D'.disk_linear
  have hz : z∈D.diskCoordinates.baseSet := by rw [D.disk_baseSet];trivial
  have hz' : z∈D'.diskCoordinates.baseSet := by rw [D'.disk_baseSet];trivial
  exact ((D.diskCoordinates.linearEquivAt ℝ z hz).symm.trans
    (D'.diskCoordinates.linearEquivAt ℝ z hz')).toContinuousLinearEquiv

/-- Same independently prescribed sigma, only the actual disk coordinates
change. The orientation sign is read at the true disk center. -/
def actualFramingCoordinateNaturalityTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (d : ℂ→X) (hd : ContMDiff IPlane JFour ∞ d)
    (S : Set ℂ) (hS : IsCompact S) (E : S ≃ₜ ClosedDisk)
    (himm : ∀ z∈S,Injective (mfderiv IPlane JFour d z))
    (hint : ∀ z∈S,JFour.IsInteriorPoint (d z))
    (sigma : ActualBoundarySection d S E)
    (D D' : ActualIntegerFramingData d hd S E sigma),
    integerWinding D'.loop=
      orientationSign (actualCoordinateTransition D D' (diskCenter E))*integerWinding D.loop

end Poincare4D.ActualFramingCoordinateNaturality
