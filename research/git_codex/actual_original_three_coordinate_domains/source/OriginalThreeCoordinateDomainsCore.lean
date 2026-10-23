import OriginalThreeCoordinateDomainsTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff unitInterval
namespace Poincare4D.ActualOriginalThreeCoordinateDomains
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open ManifoldRelativeImmersion ActualCollarImmersionBridge SameRichCollarGenericDisk
open NormalTubeParallelTransversality ActualNativeStartData
open ActualHalfDiskLensCoordinates ActualHalfDiskSmoothDomainExtension
open WhitneyBoundaryRealization CleanArcRealization ActualNativeRoundPositionProducer
open ActualSphereCoorientationIndex
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

open ActualOriginalMovingSourceChart ActualOriginalStationaryOpenDomains
open ActualOriginalCornerClockGeometry ActualNativeAdaptedStationaryChart

/-- The existing original stationary domain supplies Uσ. The actual native
ambient-target preimage enlarges the disk domain to include both arcs, and
the fixed moving chart supplies its genuine smooth target neighborhood. -/
theorem originalThreeCoordinateDomainsTarget_holds : originalThreeCoordinateDomainsTarget := by
  intro X _ _ _ _ r s O T Q S a b A γL γR E W F N B Φ c cM cleared
    hsource hzero hc hcM hgerm
  have hσshared (t : ℝ) (ht : t ∈ Icc (-1:ℝ) 1) :
      cleared (c.symm (t:ℂ)) = globalHalfDiskMap B.beta (UpperArc.circle t) := by
    have hu : (t+1)/2 ∈ Icc (0:ℝ) 1 := by constructor <;> linarith [ht.1,ht.2]
    rw [(hgerm t ht).eq_of_nhds,(hc t ht).2,original_circle_formula B.beta t ht]
    exact (E.edges.F.left_arc _).trans (B.left ⟨(t+1)/2,hu⟩).symm
  obtain ⟨_hinj,Vδ,Uσ,_hVδ,hUσ,hcircle,hσaxis,_hVδsmooth,hσsmooth,
      hVδmaps,hσmaps,hσc,_hσeq⟩ :=
    originalStationaryOpenDomainsTarget_holds X r s O T Q S a b A W.collar F N B
      cleared c Φ hsource hzero (fun t ht => (hc t ht).1) hσshared hgerm
  have hδsmooth := globalHalfDiskMap_smooth B.smooth
  have hδtarget (t : ℝ) (ht : t ∈ Icc (-1:ℝ) 1) :
      globalHalfDiskMap B.beta (t:ℂ) ∈ Φ.target := by
    rw [original_real_formula B.beta t,←hzero _ (original_real_coordinate_mem t ht).2]
    exact Φ.map_source (hsource ⟨(original_real_coordinate_mem t ht).1,rfl⟩)
  have hχshared (t : ℝ) (ht : t ∈ Icc (-1:ℝ) 1) :
      originalSphereMap Q S b (cM.symm (t:ℂ)) = globalHalfDiskMap B.beta (t:ℂ) := by
    have hu : (t+1)/2 ∈ Icc (0:ℝ) 1 := by constructor <;> linarith [ht.1,ht.2]
    rw [(hcM t ht).2,original_real_formula B.beta t]
    exact (E.edges.F.right_arc _).trans (B.right ⟨(t+1)/2,hu⟩).symm
  have hχsmooth : ContMDiffOn IPlane JFour ∞
      (originalSphereMap Q S b ∘ cM.symm) cM.target :=
    (originalSphereMap_smooth Q S b).comp_contMDiffOn cM.symm.contMDiffOn_toFun
  let Uδ : Set ℂ := globalHalfDiskMap B.beta ⁻¹' Φ.target
  let Uχ : Set ℂ := cM.target ∩ (originalSphereMap Q S b ∘ cM.symm) ⁻¹' Φ.target
  have hUδ : IsOpen Uδ := Φ.open_target.preimage hδsmooth.continuous
  have hUχ : IsOpen Uχ :=
    hχsmooth.continuousOn.isOpen_inter_preimage cM.open_target Φ.open_target
  have hδmaps : MapsTo (globalHalfDiskMap B.beta) Uδ Φ.target := fun _ hz => hz
  have hχmaps : MapsTo (originalSphereMap Q S b ∘ cM.symm) Uχ Φ.target := fun _ hz => hz.2
  refine ⟨Uδ,Uχ,Uσ,hUδ,hUχ,hUσ,?_,?_,?_,hσaxis,
    contDiffOn_inverse_coordinates Φ _ Uδ hδsmooth.contMDiffOn hδmaps,
    contDiffOn_inverse_coordinates Φ _ Uχ (hχsmooth.mono inter_subset_left) hχmaps,
    contDiffOn_inverse_coordinates Φ _ Uσ hσsmooth hσmaps,
    inter_subset_left,hσc,hδmaps,hχmaps,hσmaps⟩
  · rintro z ⟨t,ht,rfl⟩
    exact hδtarget t ht
  · intro z hz
    exact hVδmaps (hcircle hz)
  · rintro z ⟨t,ht,rfl⟩
    refine ⟨(hcM t ht).1,?_⟩
    change originalSphereMap Q S b (cM.symm (t:ℂ)) ∈ Φ.target
    rw [hχshared t ht]
    exact hδtarget t ht

end Poincare4D.ActualOriginalThreeCoordinateDomains
