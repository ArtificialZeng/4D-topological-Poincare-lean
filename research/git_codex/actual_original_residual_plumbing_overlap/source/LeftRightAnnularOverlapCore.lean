import AnnularChartRoomCore

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalResidualPlumbingOverlap
open Set Function Filter Metric Bundle Topology
open scoped Manifold ContDiff
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion ManifoldRelativeCompletion
open ActualOriginalIsolatedMixedPlumbing ActualOriginalFiniteMixedPlumbing
open ActualOriginalResidualNormalTubes

/-- LEFT original parametrization extends through an actual open source ball;
no unjustified openness of a self-model branch set is needed. -/
theorem leftAnnularOverlapTarget_holds : leftAnnularOverlapTarget := by
  intro X _ _ _ _ f g A B x y q P S F R U T hCircle
  apply annular_chart_room F T P.plumbing.normalForm.chart P.neighborhood
    P.neighborhood_open P.neighborhood_chart x P.plumbing.radius P.plumbing.normalForm.radius false
    P.plumbing.radius_pos P.plumbing.radius_lt hCircle
  · intro z hz
    exact left_source_mapsTo P (sphere_subset_closedBall hz)
  · intro z hz
    have hu : z-x∈ball (0:ℂ) P.plumbing.normalForm.radius := by
      simpa only [mem_ball,dist_zero_right,dist_eq_norm,sub_zero] using hz
    have heq : x+(z-x)=z := by abel
    simpa only [heq,axisValue,Bool.false_eq_true,ite_false] using P.plumbing.normalForm.left_axis (z-x) hu

/-- RIGHT original parametrization and original coordinate order retained. -/
theorem rightAnnularOverlapTarget_holds : rightAnnularOverlapTarget := by
  intro X _ _ _ _ f g A B x y q P S F R U T hCircle
  apply annular_chart_room F T P.plumbing.normalForm.chart P.neighborhood
    P.neighborhood_open P.neighborhood_chart y P.plumbing.radius P.plumbing.normalForm.radius true
    P.plumbing.radius_pos P.plumbing.radius_lt hCircle
  · intro z hz
    exact right_source_mapsTo P (sphere_subset_closedBall hz)
  · intro z hz
    have hu : z-y∈ball (0:ℂ) P.plumbing.normalForm.radius := by
      simpa only [mem_ball,dist_zero_right,dist_eq_norm,sub_zero] using hz
    have heq : y+(z-y)=z := by abel
    simpa only [heq,axisValue,ite_true] using P.plumbing.normalForm.right_axis (z-y) hu

end Poincare4D.ActualOriginalResidualPlumbingOverlap
#print axioms Poincare4D.ActualOriginalResidualPlumbingOverlap.leftAnnularOverlapTarget_holds
#print axioms Poincare4D.ActualOriginalResidualPlumbingOverlap.rightAnnularOverlapTarget_holds
