import MarkedBoundarySolidTorusCore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualMarkedComparisonPhysicalRoom
open Set Metric Function Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X]

theorem markedBoundarySolidTorus_exists (cap : ℂ → X)
    (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞) (β : ℂ) (a : ℝ) (ha : 0<a)
    (hcol : ∀ z : ℂ, |‖z‖-1|<a → cap z=c.toPartialEquiv (z,β))
    (hsource : ∀ u : Circle, ((u:ℂ),β)∈c.source) :
    Nonempty (MarkedBoundarySolidTorus cap c β a) := by
  obtain ⟨δ,r,hδ,hδa,hr,hSource⟩ := markedBoundary_uniform_source c β a ha hsource
  let V := markedBoundaryAnnulus δ ×ˢ ball (0:ℂ) r
  have hVo : IsOpen V := isOpen_thickening.prod isOpen_ball
  have hDsource : ∀ p∈V, markedBoundaryShift β p∈c.source := by
    intro p hp
    rw [markedBoundaryShift_eq]
    exact hSource hp
  have hF : markedBoundaryPhysical c β=c.toPartialEquiv ∘ markedBoundaryShift β := by
    funext p
    simp only [Function.comp_apply,markedBoundaryPhysical,markedBoundaryShift_eq]
  have hSmooth : ContMDiffOn (IPlane.prod IPlane) JFour ∞ (markedBoundaryPhysical c β) V := by
    apply marked_product_smooth_of_self
    rw [hF]
    exact c.contMDiffOn.comp (markedBoundaryShift β).contMDiff.contMDiffOn hDsource
  have hLocal : ∀ p∈V, IsLocalDiffeomorphAt (IPlane.prod IPlane) JFour ∞ (markedBoundaryPhysical c β) p := by
    intro p hp
    apply marked_product_local_diffeomorphism_of_self
    rw [hF]
    exact IsLocalDiffeomorphAt.comp (K := JFour) (P := X)
      ((markedBoundaryShift β).isLocalDiffeomorph p)
      (c.isLocalDiffeomorphAt ICoord JFour ∞ (hDsource p hp))
  have hDemb : IsOpenEmbedding (fun p : V => markedBoundaryShift β p.val) :=
    (markedBoundaryShift β).toHomeomorph.isOpenEmbedding.comp hVo.isOpenEmbedding_subtypeVal
  have hLift : IsOpenEmbedding (fun p : V => (⟨markedBoundaryShift β p.val,hDsource p.val p.2⟩ : c.source)) :=
    IsOpenEmbedding.of_comp _ c.open_source.isOpenEmbedding_subtypeVal hDemb
  have hOpen : IsOpenEmbedding (fun p : V => markedBoundaryPhysical c β p.val) := by
    have h := c.toOpenPartialHomeomorph.isOpenEmbedding_restrict.comp hLift
    change IsOpenEmbedding (fun p : V => c.toPartialEquiv (markedBoundaryShift β p.val)) at h
    rw [hF]
    exact h
  have hClosedCoordinates : ∀ p : Circle × closedBall (0:ℂ) (r/2), ((p.1:ℂ),(p.2:ℂ))∈V := by
    intro p
    refine ⟨self_subset_thickening hδ _ p.1.property,?_⟩
    exact mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp p.2.property).trans_lt (half_lt_self hr))
  let inc : (Circle × closedBall (0:ℂ) (r/2)) → V := fun p => ⟨((p.1:ℂ),(p.2:ℂ)),hClosedCoordinates p⟩
  have hInc : Continuous inc :=
    (show Continuous (fun p : Circle × closedBall (0:ℂ) (r/2) => ((p.1:ℂ),(p.2:ℂ))) by fun_prop).subtype_mk hClosedCoordinates
  have hIncInj : Injective inc := by
    intro p q h
    have hv : ((p.1:ℂ),(p.2:ℂ))=((q.1:ℂ),(q.2:ℂ)) := congrArg Subtype.val h
    exact Prod.ext (Circle.ext (congrArg Prod.fst hv)) (Subtype.ext (congrArg Prod.snd hv))
  have hClosedCont : Continuous (markedBoundaryClosedMap c β r) := by
    change Continuous ((fun p : V => markedBoundaryPhysical c β p.val) ∘ inc)
    exact hOpen.continuous.comp hInc
  have hClosedInj : Injective (markedBoundaryClosedMap c β r) := by
    change Injective ((fun p : V => markedBoundaryPhysical c β p.val) ∘ inc)
    exact hOpen.injective.comp hIncInj
  refine ⟨{
    delta := δ
    delta_pos := hδ
    delta_lt := hδa
    radius := r
    radius_pos := hr
    source_valid := hSource
    smooth := hSmooth
    local_diffeomorphism := hLocal
    open_embedding := hOpen
    zero := ?_
    closed_source_valid := fun p => hSource (hClosedCoordinates p)
    closed_embedding := hClosedCont.isClosedEmbedding hClosedInj
    compact_range := isCompact_range hClosedCont
  }⟩
  intro z hz
  change c.toPartialEquiv (z,β+0)=cap z
  rw [add_zero]
  exact (hcol z (markedBoundaryAnnulus_radial hδa hz)).symm

theorem markedBoundarySolidTorusTarget_holds : markedBoundarySolidTorusTarget := by
  intro X _ _ _ _ cap c β a ha hcol hsource
  exact markedBoundarySolidTorus_exists cap c β a ha hcol hsource

end Poincare4D.ActualMarkedComparisonPhysicalRoom
#print axioms Poincare4D.ActualMarkedComparisonPhysicalRoom.markedBoundarySolidTorusTarget_holds
