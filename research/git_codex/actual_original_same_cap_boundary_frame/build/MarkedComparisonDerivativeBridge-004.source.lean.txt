import NativeFreeBoundaryJetCore
import MarkedChartSplittingCore
import MarkedComparisonRoomMain
import AnnularNativeComparisonCore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualOriginalSameCapBoundaryFrame
open Set Function Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualImmersionSelfPairs
open ActualGlobalPlumbingCompatibility OriginalRawGenericWhitneyFilling
open ActualMarkedComparisonPhysicalRoom

/-- Explicit standard SOURCE model bridge; the target atlas stays fixed. -/
theorem product_mfderiv_eq_fderiv (F : (ℂ × ℂ) → (ℂ × ℂ)) (p : ℂ × ℂ) :
    (show (ℂ × ℂ) →L[ℝ] (ℂ × ℂ) from mfderiv (IPlane.prod IPlane) ICoord F p) = fderiv ℝ F p := by
  exact ActualOriginalAnnularNormalTransition.product_coordinate_mfderiv F p

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

omit [T2Space X] in
/-- The inverse of the marked full splitting is the ACTUAL inverse chart derivative. -/
theorem markedSplitInverse_actual (cap : ℂ → X)
    (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞) (β : ℂ)
    (M : MarkedBoundaryFrame cap c β)
    (hsource : ∀ u : Circle, ((u:ℂ),β)∈c.source) (u : Circle) :
    (M.split u).symm.toContinuousLinearMap =
      (show EuclideanSpace ℝ (Fin 4) →L[ℝ] (ℂ × ℂ) from
        mfderiv JFour ICoord c.symm.toPartialEquiv (cap (u:ℂ))) := by
  let D : (ℂ × ℂ) ≃L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    (show c.toOpenPartialHomeomorph.MDifferentiable ICoord JFour from
      ⟨c.mdifferentiableOn (by simp),c.symm.mdifferentiableOn (by simp)⟩).mfderiv (hsource u)
  have hD : (show (ℂ × ℂ) ≃L[ℝ] EuclideanSpace ℝ (Fin 4) from M.split u)=D := by
    apply ContinuousLinearEquiv.ext
    funext p
    exact (M.split_actual u p).trans (nativeTransport_model (M.boundary_eq u).symm _)
  calc
    (M.split u).symm.toContinuousLinearMap = D.symm.toContinuousLinearMap :=
      congrArg (fun e : (ℂ × ℂ) ≃L[ℝ] EuclideanSpace ℝ (Fin 4) => e.symm.toContinuousLinearMap) hD
    _ = (show EuclideanSpace ℝ (Fin 4) →L[ℝ] (ℂ × ℂ) from
        mfderiv JFour ICoord c.symm.toPartialEquiv (c.toPartialEquiv ((u:ℂ),β))) := rfl
    _ = _ := congrArg (fun x : X =>
      (show EuclideanSpace ℝ (Fin 4) →L[ℝ] (ℂ × ℂ) from
        mfderiv JFour ICoord c.symm.toPartialEquiv x)) (M.boundary_eq u).symm

end Poincare4D.ActualOriginalSameCapBoundaryFrame
#print axioms Poincare4D.ActualOriginalSameCapBoundaryFrame.markedSplitInverse_actual
