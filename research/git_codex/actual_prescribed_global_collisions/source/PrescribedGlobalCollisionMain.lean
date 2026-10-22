import PrescribedCollisionCompact

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology Bundle
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualPrescribedGlobalCollisions
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion
open ActualDoublePointNormalForm ActualImmersionNormalFrame ActualImmersionSelfPairs
open ActualImmersedNormalThickening ActualDoublePointPlumbing
open ActualFinitePlumbingRooms OriginalRawGenericWhitneyFilling
open ActualGlobalPlumbingCompatibility ActualPrescribedThickeningNextSpec

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {d : ℂ→X} {S O : Set ℂ} {u : ∀ z:ℂ,TangentSpace JFour (d z)}


open ActualPrescribedPlumbingNextSpec ActualSameHNonlinearPlumbing

open ActualPrescribedGlobalCollisionNextSpec ActualEmbeddedNormalNeighborhood
set_option linter.style.haveILetI false

/-- Whole-compact classification for the SAME selected prescribed H.
Only source/normal rooms shrink; no replacement map or frame is chosen. -/
theorem sameHPrescribedGlobalCollisionTarget_holds : sameHPrescribedGlobalCollisionTarget := by
  intro X _ _ _ _ d hd S hS hi O u hu Tn P hcenters
  obtain ⟨δ,ρ,hδ,hρ,hρr,hsource,hJ⟩ :=
    sameHPrescribedFinitePlumbingTarget_holds X d hd S hS hi O u hu Tn P hcenters
  let J := fun i=>Classical.choice (hJ i)
  obtain ⟨U,hU,hKU,hclass⟩ := compact_actual_collision_room Tn J hδ hρ hi hS
  let T := U∩(Tn.omega ×ˢ ball (0:ℂ) Tn.radius)
  have hT : IsOpen T := hU.inter (Tn.omega_open.prod isOpen_ball)
  obtain ⟨Ω,hΩ,hSΩ,a,ha,hprod⟩ := compact_source_normal_radius S hS T hT
    (fun z hz=>⟨hKU ⟨hz,mem_singleton 0⟩,Tn.contains hz,mem_ball_self Tn.radius_pos⟩)
  let r := min a (ρ/2)
  have hr : 0<r := lt_min ha (half_pos hρ)
  have hrr : r<ρ := (min_le_right _ _).trans_lt (half_lt_self hρ)
  have hsub : Ω ×ˢ ball (0:ℂ) r⊆T :=
    (Set.prod_mono Subset.rfl (ball_subset_ball (min_le_left _ _))).trans hprod
  have hΩT : Ω⊆Tn.omega := by
    intro z hz
    exact (hsub (show (z,(0:ℂ))∈Ω ×ˢ ball (0:ℂ) r from ⟨hz,mem_ball_self hr⟩)).2.1
  refine ⟨δ,ρ,hδ,hρ,hρr,hsource,J,Ω,hΩ,hSΩ,hΩT,r,hr,hrr,?_⟩
  intro p hp q hq
  refine ⟨fun he=>hclass p (hsub hp).1 q (hsub hq).1 he,?_⟩
  rintro (he | he | he)
  · exact congrArg Tn.H he
  · exact prescribed_step_equal Tn J he
  · exact (prescribed_step_equal Tn J he).symm

end Poincare4D.ActualPrescribedGlobalCollisions
#print axioms Poincare4D.ActualPrescribedGlobalCollisions.sameHPrescribedGlobalCollisionTarget_holds
