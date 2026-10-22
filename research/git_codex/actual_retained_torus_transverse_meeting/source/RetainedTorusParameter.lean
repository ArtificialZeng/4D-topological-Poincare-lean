import RetainedMeetingTarget
import DifferentialGeometry.Topology.Manifold.OpenSubtype

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualRetainedTorusMeeting
open Set Metric Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff
open ActualSmoothMorseNormalProducts DifferentialGeometry.Topology
open ManifoldRelativeImmersion (IPlane JFour ICoord)
open ActualIncomingJointCollar ActualRoundedRetainedTorus
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageMeridian ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
local instance : Fact (Module.finrank ℝ ℂ=1+1) := ⟨by simp⟩

/-- The original marked chart genuinely contains the full actual unit torus. -/
theorem originalTorusMap_smooth (T:LevelTree) (hT:CoreCassonTarget.NoTerminalVertices T)
    (v:Vertex T 1) (j:Fin (T.kinkCount 1 v)) :
    letI := lChartedSpace (ieFamily T v)
    letI := lIsManifold (ieFamily T v)
    ContMDiff (circleModel.prod circleModel) JFour ∞ (originalTorusMap T hT v j) := by
  letI := lChartedSpace (ieFamily T v)
  letI := lIsManifold (ieFamily T v)
  let c:=ieMarkedChart T v hT j
  have hi:ContMDiff (circleModel.prod circleModel) ICoord ∞
      (fun q:Circle × Circle=>((q.1:ℂ),(q.2:ℂ))) :=
    ((contMDiff_coe_sphere : ContMDiff circleModel IPlane ∞ (fun u:Circle=>(u:ℂ))).comp (contMDiff_fst : ContMDiff (circleModel.prod circleModel) circleModel ∞ (Prod.fst:Circle × Circle→Circle))).prodMk_space
      ((contMDiff_coe_sphere : ContMDiff circleModel IPlane ∞ (fun u:Circle=>(u:ℂ))).comp (contMDiff_snd : ContMDiff (circleModel.prod circleModel) circleModel ∞ (Prod.snd:Circle × Circle→Circle)))
  intro q
  have hm:((q.1:ℂ),(q.2:ℂ))∈c.source :=
    ActualIncomingNativeCutNextSpec.incoming_marked_chart_annulus T hT v j
      (ActualCassonMarkedNullityNextSpec.unit_mem_annulus q.1 q.2)
  exact (c.contMDiffOn.contMDiffAt (c.open_source.mem_nhds hm)).comp q hi.contMDiffAt

/-- The ACTUAL source angular map. The first circle is unchanged. -/
def torusParameter (β:Circle) (θ:ℝ→ℝ) (a:ℝ) :
    Circle × heightWindow a → Circle × Circle :=
  Prod.map id (fun h:heightWindow a=>circleClock β θ h.val)

theorem torusParameter_smooth (β:Circle) {θ:ℝ→ℝ} (hθ:ContDiff ℝ ∞ θ) (a:ℝ) :
    ContMDiff (circleModel.prod 𝓘(ℝ,ℝ)) (circleModel.prod circleModel) ∞
      (torusParameter β θ a) := by
  exact contMDiff_id.prodMap ((circleClock_smooth β hθ).comp (contMDiff_subtype_val (I:=𝓘(ℝ,ℝ))))

/-- Both genuine native tangent factors are surjective; no successful iso is
assumed, nor a sign assigned to the native angular derivative. -/
theorem torusParameter_derivative_surjective (β:Circle) {θ:ℝ→ℝ}
    (hθ:ContDiff ℝ ∞ θ) (a:ℝ) (q:Circle × heightWindow a)
    (hh:deriv θ q.2.val≠0) :
    Surjective (mfderiv (circleModel.prod 𝓘(ℝ,ℝ)) (circleModel.prod circleModel)
      (torusParameter β θ a) q) := by
  have hg:ContMDiff 𝓘(ℝ,ℝ) circleModel ∞
      (fun h:heightWindow a=>circleClock β θ h.val):=
    (circleClock_smooth β hθ).comp (contMDiff_subtype_val (I:=𝓘(ℝ,ℝ)))
  unfold torusParameter
  rw [mfderiv_prodMap mdifferentiableAt_id (hg.mdifferentiableAt (by simp)),mfderiv_id,
    DifferentialGeometry.mfderiv_restrict_open]
  let A:=(circleClock_local_diffeomorph β hθ q.2.val hh).mfderivToContinuousLinearEquiv (by simp)
  intro y
  obtain ⟨w,hw⟩:=A.surjective y.2
  refine ⟨(y.1,w),?_⟩
  change (y.1,mfderiv 𝓘(ℝ,ℝ) circleModel (circleClock β θ) q.2.val w)=y
  exact Prod.ext rfl hw

/-- Precomposition by a surjective actual tangent map does not change range. -/
theorem clm_range_comp_surjective {E F G:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (A:F→L[ℝ]G) (B:E→L[ℝ]F) (hB:Surjective B) :
    LinearMap.range (A.comp B).toLinearMap=LinearMap.range A.toLinearMap := by
  exact LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr hB)
end Poincare4D.ActualRetainedTorusMeeting
