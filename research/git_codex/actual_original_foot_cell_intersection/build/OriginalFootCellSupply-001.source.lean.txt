import OriginalFootCellTarget
import FootMarkedTorusCore
import FootResidualOverlapCore

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalFootCell
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualOriginalJointPlumbing ActualOriginalJointResidual
open ActualOriginalResidualNormalTubes ActualOriginalResidualPlumbingOverlap
open ActualOriginalAnnularNormalTransition ActualOriginalPlumbingNormalLoop ActualOriginalFootProduct ActualOriginalIsolatedMixedPlumbing

/-- BOTH actual physical and residual overlap suppliers apply to EVERY
old selected nonlinear K, without reselecting any old witness. -/
theorem cell_ready_of_product {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    {f g : ℂ → X} {A B : Set ℂ} {x y : ℂ} {q : X}
    (P : IsolatedMixedPlumbing f g A B x y q)
    {d : ℂ → X} {S R : Set ℂ} {U : Set X}
    {F : FullDiskNormalFamily d S} {T : SubcoreTube F R U}
    {center : ℂ} {right : Bool}
    (A : AnnularOverlap F T P.plumbing.normalForm.chart P.neighborhood center
      P.plumbing.radius P.plumbing.normalForm.radius right) : ActualCellReady P A := by
  intro D _hNative E _hLoop K
  exact ⟨produce_foot_cell_attachment P E K,produce_foot_residual_overlap A E K⟩

theorem all_original_foot_cells {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    {cap g : ℂ → X} {S C : Set ℂ} {J : JointFinitePlumbing cap g S C}
    (D : ResidualTubePair cap g S C J) : AllOriginalFootCells D := by
  refine ⟨?_,?_,?_⟩
  · intro p
    exact ⟨fun A => cell_ready_of_product _ A,fun A => cell_ready_of_product _ A⟩
  · intro q
    exact ⟨fun A => cell_ready_of_product _ A,fun A => cell_ready_of_product _ A⟩
  · intro q
    exact ⟨fun A => cell_ready_of_product _ A,fun A => cell_ready_of_product _ A⟩

end Poincare4D.ActualOriginalFootCell
