import PlumbingCollisionCompact
import GlobalPlumbingConsumers

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology Bundle
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualPlumbingCollisionClassification
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion
open ActualDoublePointNormalForm ActualImmersionNormalFrame ActualImmersionSelfPairs
open ActualImmersedNormalThickening ActualDoublePointPlumbing
open ActualFinitePlumbingRooms OriginalRawGenericWhitneyFilling

open ActualGlobalPlumbingCompatibility
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

/-- ONE uniform product neighborhood for the SAME original H and explicit
original finite plumbing steps; no global source injection is assumed. -/
theorem actualPlumbingCollisionTarget_holds : actualPlumbingCollisionTarget := by
  intro X _ _ _ _ d S hS P G
  obtain ⟨U,hU,hKU,hclass⟩ := compact_actual_collision_room G hS
  let T := U∩(G.Omega ×ˢ ball (0:ℂ) G.rho)
  have hT : IsOpen T := hU.inter (G.open_Omega.prod isOpen_ball)
  obtain ⟨O,hO,hSO,a,ha,hprod⟩ := compact_source_normal_radius S hS T hT
    (fun z hz=>⟨hKU ⟨hz,mem_singleton 0⟩,G.source_sub hz,mem_ball_self G.rho_pos⟩)
  let r := min a (G.rho/2)
  have hr : 0<r := lt_min ha (half_pos G.rho_pos)
  have hrr : r<G.rho := lt_of_le_of_lt (min_le_right _ _) (half_lt_self G.rho_pos)
  have hsub : O ×ˢ ball (0:ℂ) r⊆T :=
    (Set.prod_mono Subset.rfl (ball_subset_ball (min_le_left _ _))).trans hprod
  have hOG : O⊆G.Omega := by
    intro z hz
    exact (hsub (show (z,(0:ℂ))∈O ×ˢ ball (0:ℂ) r from ⟨hz,mem_ball_self hr⟩)).2.1
  refine ⟨O,hO,hSO,hOG,r,hr,hrr,?_⟩
  intro p hp q hq
  refine ⟨fun he=>hclass p (hsub hp).1 q (hsub hq).1 he,?_⟩
  rintro (he | he | he)
  · exact congrArg G.H he
  · exact plumbing_step_equal G (hsub hp).2.2 (hsub hq).2.2 he
  · exact (plumbing_step_equal G (hsub hq).2.2 (hsub hp).2.2 he).symm

end Poincare4D.ActualPlumbingCollisionClassification
