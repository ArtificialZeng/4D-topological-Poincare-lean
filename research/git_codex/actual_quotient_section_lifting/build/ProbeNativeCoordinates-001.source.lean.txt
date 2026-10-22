import CompactFrameAtlas
import NormalQuotientCoordinates
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 100000
open scoped Manifold ContDiff
open Poincare4D.ManifoldRelativeImmersion Poincare4D.ActualImmersionNormalFrame
open Poincare4D.ActualNormalQuotientCoordinates
#check @canonicalNormalQuotientEquiv
example (A : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4))
    (E : (ℂ × ℂ) ≃L[ℝ] EuclideanSpace ℝ (Fin 4))
    (hE : ∀ a, E (a,0) = A a) :
    (EuclideanSpace ℝ (Fin 4) ⧸ A.range) ≃L[ℝ] ℂ :=
  canonicalNormalQuotientEquiv A E hE

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
example (d : ℂ → X) (z : ℂ)
    (E : (ℂ × ℂ) ≃L[ℝ] TangentSpace JFour (d z))
    (hE : ∀ a, E (a,0) = mfderiv IPlane JFour d z a) :
    DiskNormalQuotient d z ≃L[ℝ] ℂ :=
  canonicalNormalQuotientEquiv (V := TangentSpace JFour (d z))
    (show ℂ →L[ℝ] TangentSpace JFour (d z) from mfderiv IPlane JFour d z) E hE
