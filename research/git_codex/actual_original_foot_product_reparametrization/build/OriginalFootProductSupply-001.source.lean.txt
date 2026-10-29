import OriginalFootProductTarget
import FootProductReparamCore

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalFootProduct
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualOriginalJointPlumbing ActualOriginalJointResidual
open ActualOriginalResidualNormalTubes ActualOriginalResidualPlumbingOverlap
open ActualOriginalAnnularNormalTransition ActualOriginalPlumbingNormalLoop

/-- EVERY previously selected actual E/certificate, not a reselected foot. -/
theorem product_ready_of_foot {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    {d : ℂ → X} {S R : Set ℂ} {U : Set X}
    {F : FullDiskNormalFamily d S} {T : SubcoreTube F R U}
    {e : PartialDiffeomorph JFour ICoord X (ℂ × ℂ) ∞}
    {N : Set X} {center : ℂ} {r coordRadius : ℝ} {right : Bool}
    (A : AnnularOverlap F T e N center r coordRadius right) : ActualProductReady A := by
  intro D _hNative E _hLoop
  exact footProductReparamTarget_holds X d S F e N center r coordRadius right E

theorem all_original_foot_products {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    {cap g : ℂ → X} {S C : Set ℂ} {J : JointFinitePlumbing cap g S C}
    (D : ResidualTubePair cap g S C J) : AllOriginalFootProducts D := by
  refine ⟨?_,?_,?_⟩
  · intro p
    exact ⟨fun A => product_ready_of_foot A,fun A => product_ready_of_foot A⟩
  · intro q
    exact ⟨fun A => product_ready_of_foot A,fun A => product_ready_of_foot A⟩
  · intro q
    exact ⟨fun A => product_ready_of_foot A,fun A => product_ready_of_foot A⟩

end Poincare4D.ActualOriginalFootProduct
