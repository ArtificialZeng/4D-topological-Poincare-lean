import MarkedBoundaryPlacementTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalMarkedBoundaryPlacement
open Set Function Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualOriginalSameCapBoundaryFrame
open ActualMarkedComparisonPhysicalRoom ActualOriginalMarkedBoundaryIsolation
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

omit [T2Space X] [IsManifold JFour ∞ X] in
/-- Actual uniform physical source room inside the caller's true open carrier.
This supplies placement radii, not yet the full placed-refinement structure. -/
theorem markedOpenCarrierRoom (cap : ℂ → X)
    (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞) (β : ℂ) (a : ℝ)
    (S : MarkedBoundarySolidTorus cap c β a)
    (O : Set X) (hO : IsOpen O) (hcircle : cap '' sphere (0:ℂ) 1 ⊆ O) :
    ∃ δ r : ℝ, 0<δ ∧ δ<S.delta/2 ∧ 0<r ∧ r<S.radius ∧
      markedBoundaryAnnulus δ ×ˢ ball (0:ℂ) r ⊆
        (markedBoundaryAnnulus S.delta ×ˢ ball (0:ℂ) S.radius) ∩
          (markedBoundaryPhysical c β) ⁻¹' O := by
  let D := markedBoundaryAnnulus S.delta ×ˢ ball (0:ℂ) S.radius
  let R := D ∩ (markedBoundaryPhysical c β) ⁻¹' O
  have hD : IsOpen D := isOpen_thickening.prod isOpen_ball
  have hR : IsOpen R := S.smooth.continuousOn.isOpen_inter_preimage hD hO
  let K : Set (ℂ × ℂ) := range (fun u : Circle => ((u:ℂ),(0:ℂ)))
  have hK : IsCompact K := isCompact_range
    (show Continuous (fun u : Circle => ((u:ℂ),(0:ℂ))) by fun_prop)
  have hKR : K⊆R := by
    rintro p ⟨u,rfl⟩
    have hu : (u:ℂ)∈markedBoundaryAnnulus S.delta := self_subset_thickening S.delta_pos _ u.property
    refine ⟨⟨hu,mem_ball_self S.radius_pos⟩,?_⟩
    change markedBoundaryPhysical c β ((u:ℂ),0)∈O
    rw [S.zero _ hu]
    exact hcircle ⟨(u:ℂ),u.property,rfl⟩
  obtain ⟨ε,hε,hTube⟩ := hK.exists_thickening_subset_open hR hKR
  let δ := min (S.delta/4) (ε/2)
  let r := min (S.radius/2) (ε/2)
  have hδ : 0<δ := lt_min (by linarith [S.delta_pos]) (half_pos hε)
  have hr : 0<r := lt_min (half_pos S.radius_pos) (half_pos hε)
  have hδOld : δ<S.delta/2 := (min_le_left _ _).trans_lt (by linarith [S.delta_pos])
  have hrOld : r<S.radius := (min_le_left _ _).trans_lt (half_lt_self S.radius_pos)
  have hδε : δ<ε := (min_le_right _ _).trans_lt (half_lt_self hε)
  have hrε : r<ε := (min_le_right _ _).trans_lt (half_lt_self hε)
  refine ⟨δ,r,hδ,hδOld,hr,hrOld,?_⟩
  intro p hp
  obtain ⟨u,hu,hzu⟩ := mem_thickening_iff.mp hp.1
  apply hTube
  rw [mem_thickening_iff]
  refine ⟨(u,(0:ℂ)),⟨(⟨u,hu⟩:Circle),rfl⟩,?_⟩
  change dist (p.1,p.2) (u,0)<ε
  rw [dist_eq_norm,Prod.norm_def]
  simp only [Prod.fst_sub,Prod.snd_sub,sub_zero]
  apply max_lt
  · simpa only [dist_eq_norm] using hzu.trans hδε
  · exact (mem_ball_zero_iff.mp hp.2).trans hrε

end Poincare4D.ActualOriginalMarkedBoundaryPlacement
#print axioms Poincare4D.ActualOriginalMarkedBoundaryPlacement.markedOpenCarrierRoom
