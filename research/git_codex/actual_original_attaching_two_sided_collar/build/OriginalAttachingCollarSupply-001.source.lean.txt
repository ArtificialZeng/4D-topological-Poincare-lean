import OriginalAttachingCollarTarget
import TwoSidedAttachingCollarCore

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalAttachingCollar
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualOriginalJointPlumbing ActualOriginalJointResidual
open ActualOriginalResidualNormalTubes ActualOriginalResidualPlumbingOverlap
open ActualOriginalAnnularNormalTransition ActualOriginalPlumbingNormalLoop ActualOriginalFootProduct ActualOriginalFootCell ActualOriginalIsolatedMixedPlumbing

/-- BOTH actual physical and residual overlap suppliers apply to EVERY
old selected nonlinear K, without reselecting any old witness. -/
theorem collar_ready_of_cells {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    {f g : ℂ → X} {A B : Set ℂ} {x y : ℂ} {q : X}
    (P : IsolatedMixedPlumbing f g A B x y q)
    {d : ℂ → X} {S R : Set ℂ} {U : Set X}
    {F : FullDiskNormalFamily d S} {T : SubcoreTube F R U}
    {center : ℂ} {right : Bool}
    (A : AnnularOverlap F T P.plumbing.normalForm.chart P.neighborhood center
      P.plumbing.radius P.plumbing.normalForm.radius right) : ActualCollarReady P A := by
  intro D _hNative E _hLoop K Q O
  exact produce_two_sided_attaching_collar P A E K Q O

theorem all_original_attaching_collars {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    {cap g : ℂ → X} {S C : Set ℂ} {J : JointFinitePlumbing cap g S C}
    (D : ResidualTubePair cap g S C J) : AllOriginalAttachingCollars D := by
  refine ⟨?_,?_,?_⟩
  · intro p
    exact ⟨fun A => collar_ready_of_cells _ A,fun A => collar_ready_of_cells _ A⟩
  · intro q
    exact ⟨fun A => collar_ready_of_cells _ A,fun A => collar_ready_of_cells _ A⟩
  · intro q
    exact ⟨fun A => collar_ready_of_cells _ A,fun A => collar_ready_of_cells _ A⟩

end Poincare4D.ActualOriginalAttachingCollar
