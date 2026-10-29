import MarkedComparisonRoomTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualMarkedComparisonPhysicalRoom
open Set Metric Function Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion
open ActualGlobalPlumbingCompatibility OriginalRawGenericWhitneyFilling
open ActualOriginalSameCapBoundaryFrame

/-- The standard product self-model bridge, abstracted from partial-diffeomorphism data. -/
theorem contDiffOn_of_product_contMDiffOn {F : (ℂ × ℂ) → (ℂ × ℂ)} {S : Set (ℂ × ℂ)}
    (h : ContMDiffOn (IPlane.prod IPlane) ICoord ∞ F S) : ContDiffOn ℝ ∞ F S := by
  rw [← contMDiffOn_iff_contDiffOn]
  rw (occs := .pos [1]) [← chartedSpaceSelf_prod]
  rw (occs := .pos [1]) [modelWithCornersSelf_prod]
  exact h

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

/-- Actual G zero section and marked source membership produce every physical-room constraint. -/
theorem markedComparisonRoom_exists (cap : ℂ → X) (P : IsolatedDoublePointPacket cap disk)
    (G : CompatiblePlumbingData cap disk P)
    (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞) (β : ℂ)
    (M : MarkedBoundaryFrame cap c β) (hsource : ∀ u : Circle, ((u:ℂ),β)∈c.source) :
    Nonempty (MarkedComparisonRoom cap P G c) := by
  let U : Set (ℂ × ℂ) := G.Omega ×ˢ ball (0:ℂ) G.rho
  let R : Set (ℂ × ℂ) := U ∩ G.H ⁻¹' c.target
  have hU : IsOpen U := G.open_Omega.prod isOpen_ball
  have hR : IsOpen R := G.smooth.continuousOn.isOpen_inter_preimage hU c.open_target
  have hCircle : ∀ u : Circle, ((u:ℂ),0)∈R := by
    intro u
    have hu : (u:ℂ)∈G.Omega := G.source_sub (by simp [disk])
    refine ⟨⟨hu,mem_ball_zero_iff.mpr (by simpa using G.rho_pos)⟩,?_⟩
    change G.H ((u:ℂ),0)∈c.target
    rw [G.zero _ hu,M.boundary_eq u]
    exact c.map_source (hsource u)
  let K : Set (ℂ × ℂ) := range (fun u : Circle => ((u:ℂ),0))
  have hK : IsCompact K := isCompact_range (show Continuous (fun u : Circle => ((u:ℂ),0)) by fun_prop)
  have hKR : K⊆R := by
    rintro p ⟨u,rfl⟩
    exact hCircle u
  obtain ⟨r,hr,hsub⟩ := hK.exists_thickening_subset_open hR hKR
  have hsmoothM : ContMDiffOn (IPlane.prod IPlane) ICoord ∞
      (fun p : ℂ × ℂ => c.symm.toPartialEquiv (G.H p)) R :=
    c.symm.contMDiffOn.comp (G.smooth.mono inter_subset_left) (fun p hp => hp.2)
  have hsmooth : ContDiffOn ℝ ∞ (fun p : ℂ × ℂ => c.symm.toPartialEquiv (G.H p)) R :=
    contDiffOn_of_product_contMDiffOn hsmoothM
  refine ⟨{
    room := R
    room_open := hR
    collarRadius := r
    collarRadius_pos := hr
    whole_circle_room := ?_
    source_valid := inter_subset_left
    chart_valid := fun p hp => hp.2
    room_smooth := hsmooth
  }⟩
  intro u p hp
  apply hsub
  rw [mem_thickening_iff]
  exact ⟨((u:ℂ),0),⟨u,rfl⟩,hp⟩

end Poincare4D.ActualMarkedComparisonPhysicalRoom
#print axioms Poincare4D.ActualMarkedComparisonPhysicalRoom.markedComparisonRoom_exists
