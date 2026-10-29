import BoundaryObstacleCore

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalMarkedBoundaryIsolation
open Set Function Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualOriginalSameCapBoundaryFrame
open ActualOriginalBoundarySelfCleaning ActualMarkedComparisonPhysicalRoom
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

omit [IsManifold JFour ∞ X] in
/-- A genuinely uniform smaller room in the SAME old physical marking, avoiding
both entire actual obstacles. This is not yet the full child/whole-source theorem. -/
theorem markedBoundaryActualAvoidanceRoom (cap g : ℂ → X) (C : Set ℂ)
    (hcap : ContinuousOn cap disk) (hg : ContinuousOn g C) (hC : IsCompact C)
    (hclean : BoundarySelfClean cap)
    (hcircle : Disjoint (cap '' sphere (0:ℂ) 1) (g '' C))
    (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞) (β : ℂ) (a : ℝ)
    (S : MarkedBoundarySolidTorus cap c β a) :
    ∃ δ r : ℝ, 0<δ ∧ δ<S.delta/2 ∧ 0<r ∧ r<S.radius ∧
      markedBoundaryAnnulus δ ×ˢ ball (0:ℂ) r ⊆
        (markedBoundaryAnnulus S.delta ×ˢ ball (0:ℂ) S.radius) ∩
          (markedBoundaryPhysical c β) ⁻¹' (actualBoundaryObstacle cap g C S.delta)ᶜ := by
  obtain ⟨hObstacleCompact,hBoundaryDisjoint⟩ :=
    boundaryObstacleTarget_holds X cap g C S.delta S.delta_pos hcap hg hC hclean hcircle
  let D := markedBoundaryAnnulus S.delta ×ˢ ball (0:ℂ) S.radius
  let R := D ∩ (markedBoundaryPhysical c β) ⁻¹' (actualBoundaryObstacle cap g C S.delta)ᶜ
  have hD : IsOpen D := isOpen_thickening.prod isOpen_ball
  have hR : IsOpen R := S.smooth.continuousOn.isOpen_inter_preimage hD
    hObstacleCompact.isClosed.isOpen_compl
  let K : Set (ℂ × ℂ) := range (fun u : Circle => ((u:ℂ),(0:ℂ)))
  have hK : IsCompact K := isCompact_range
    (show Continuous (fun u : Circle => ((u:ℂ),(0:ℂ))) by fun_prop)
  have hKR : K⊆R := by
    rintro p ⟨u,rfl⟩
    have hu : (u:ℂ)∈markedBoundaryAnnulus S.delta := self_subset_thickening S.delta_pos _ u.property
    refine ⟨⟨hu,mem_ball_self S.radius_pos⟩,?_⟩
    change markedBoundaryPhysical c β ((u:ℂ),0)∉actualBoundaryObstacle cap g C S.delta
    rw [S.zero _ hu]
    exact Set.disjoint_left.mp hBoundaryDisjoint ⟨(u:ℂ),u.property,rfl⟩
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

end Poincare4D.ActualOriginalMarkedBoundaryIsolation
#print axioms Poincare4D.ActualOriginalMarkedBoundaryIsolation.markedBoundaryActualAvoidanceRoom
