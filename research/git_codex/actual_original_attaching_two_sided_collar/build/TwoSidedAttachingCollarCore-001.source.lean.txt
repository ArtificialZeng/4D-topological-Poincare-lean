import AttachingCollarRecoveryCore
import AttachingCollarEmbeddingCore

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalAttachingCollar
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualOriginalIsolatedMixedPlumbing ActualOriginalFiniteMixedPlumbing
open ActualOriginalResidualNormalTubes ActualOriginalResidualPlumbingOverlap
open ActualOriginalAnnularNormalTransition ActualOriginalPlumbingNormalLoop ActualOriginalFootProduct
open ActualOriginalFootCell
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {f g d : ℂ → X} {A B S R : Set ℂ} {U : Set X} {x y center : ℂ} {q : X}
  {F : FullDiskNormalFamily d S} {T : SubcoreTube F R U} {right : Bool}
  (P : IsolatedMixedPlumbing f g A B x y q)
  (A : AnnularOverlap F T P.plumbing.normalForm.chart P.neighborhood center
    P.plumbing.radius P.plumbing.normalForm.radius right)
  (E : FullFootNormalData F P.plumbing.normalForm.chart P.neighborhood center
    P.plumbing.radius P.plumbing.normalForm.radius right)
  (K : FootProductReparam E) (Q : FootCellAttachment P E K) (O : FootResidualOverlap A E K)

/-- The actual compact collar, ALL physical side/mark/inverse laws and entire
old residual containment, with SAME P/A/E/K/Q/O. -/
theorem produce_two_sided_attaching_collar : Nonempty (TwoSidedAttachingCollar P A E K Q O) := by
  obtain ⟨L⟩ := produce_attaching_collar_room P A E K Q O
  exact ⟨{
    room := L
    embedding := actual_collar_embedding P A E K Q O L
    compact := actual_collar_compact P A E K Q O L
    chart_identity := collar_chart_identity P A E K Q O L
    zero_core := collar_zero_core P A E K Q O L
    old_torus_mark := collar_old_torus_mark P A E K Q O L
    cell_iff := collar_cell_iff P A E K Q O L
    frontier_iff := collar_frontier_iff P A E K Q O L
    frontier_range := collar_frontier_range P A E K Q O L
    radial_recovery := collar_radial_recovery P A E K Q O L
    circle_recovery := collar_circle_recovery P A E K Q O L
    normal_recovery := collar_normal_recovery P A E K Q O L
    parameter_left := collar_parameter_left P A E K Q O L
    parameter_right := collar_parameter_right P A E K Q O L }⟩

theorem twoSidedAttachingCollarTarget_holds : twoSidedAttachingCollarTarget := by
  intro X _ _ _ _ f g d A B S R U x y center q P F T right A E K Q O
  exact produce_two_sided_attaching_collar P A E K Q O

end Poincare4D.ActualOriginalAttachingCollar
#print axioms Poincare4D.ActualOriginalAttachingCollar.twoSidedAttachingCollarTarget_holds
