import OriginalStationaryOpenDomainsTarget

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff unitInterval
namespace Poincare4D.ActualOriginalStationaryOpenDomains
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open ManifoldRelativeImmersion ActualCollarImmersionBridge SameRichCollarGenericDisk
open NormalTubeParallelTransversality ActualNativeStartData ActualNativeRoundPositionProducer
open ActualHalfDiskLensCoordinates ActualHalfDiskSmoothDomainExtension
open WhitneyBoundaryRealization
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

/-- The original smooth extension retains the exact diameter clock on the
entire closed semicircle. -/
theorem original_circle_formula {X : Type} (β : ℂ → X) (t : ℝ)
    (ht : t ∈ Icc (-1:ℝ) 1) :
    globalHalfDiskMap β (UpperArc.circle t) =
      β (planeCoordinates.symm (diam ((t+1)/2))) := by
  rw [globalHalfDiskMap_eqOn β (upperHalfDisk_subset_strip
    (show UpperArc.circle t ∈ upperHalfDisk from
      ⟨by simp, UpperArc.circle_im_nonneg ht⟩))]
  change β (planeCoordinates.symm (originalCoordinates (UpperArc.circle t))) = _
  rw [originalCoordinates_circle]

/-- Both endpoints are included in the literal original lens frontier. -/
theorem original_circle_coordinate_mem (t : ℝ) (ht : t ∈ Icc (-1:ℝ) 1) :
    planeCoordinates.symm (diam ((t+1)/2)) ∈ planeCoordinates ⁻¹' frontier lens ∧
    planeCoordinates.symm (diam ((t+1)/2)) ∈ planeCoordinates ⁻¹' lens := by
  have hu : (t+1)/2 ∈ Icc (0:ℝ) 1 := by constructor <;> linarith [ht.1,ht.2]
  simp only [mem_preimage, planeCoordinates.apply_symm_apply]
  exact ⟨(CollarFillingInsertion.lens_frontier_iff (lensDiam ⟨(t+1)/2,hu⟩)).mpr
    (Or.inl rfl), (lensDiam ⟨(t+1)/2,hu⟩).property⟩

/-- Genuine domains are preimages of the actual ambient target. The sphere
side is restricted from a single open equality region supplied by true germs. -/
theorem originalStationaryOpenDomainsTarget_holds : originalStationaryOpenDomainsTarget := by
  intro X _ _ _ _ r s O T Q S a b A C F N B cleared c Φ hsource hzero hctarget hshared hgerm
  have hδsmooth := globalHalfDiskMap_smooth B.smooth
  have hδtarget (t : ℝ) (ht : t ∈ Icc (-1:ℝ) 1) :
      globalHalfDiskMap B.beta (UpperArc.circle t) ∈ Φ.target := by
    rw [original_circle_formula B.beta t ht, ← hzero _ (original_circle_coordinate_mem t ht).2]
    exact Φ.map_source (hsource ⟨(original_circle_coordinate_mem t ht).1, rfl⟩)
  have hinj : InjOn (fun t : ℝ => globalHalfDiskMap B.beta (UpperArc.circle t))
      (Icc (-1:ℝ) 1) := by
    intro t ht u hu heq
    change globalHalfDiskMap B.beta (UpperArc.circle t) =
      globalHalfDiskMap B.beta (UpperArc.circle u) at heq
    rw [original_circle_formula B.beta t ht, original_circle_formula B.beta u hu] at heq
    have hz := B.boundary_clean _ (original_circle_coordinate_mem t ht).1
      _ (original_circle_coordinate_mem u hu).2 heq
    have hx := congrArg (fun z : ℂ => (planeCoordinates z).1) hz
    simp only [planeCoordinates.apply_symm_apply, diam] at hx
    linarith
  obtain ⟨V,hV,hKV,hVc,hVeq,hVsmooth⟩ :=
    ActualClearedSourceChartTangent.exists_open_smooth_source_germ_region O T a c cleared
      (Complex.ofReal '' Icc (-1:ℝ) 1)
      (by rintro z ⟨t,ht,rfl⟩; exact hctarget t ht)
      (by rintro z ⟨t,ht,rfl⟩; exact hgerm t ht)
  let Uδ : Set ℂ := globalHalfDiskMap B.beta ⁻¹' Φ.target
  let Uσ : Set ℂ := V ∩ (cleared ∘ c.symm) ⁻¹' Φ.target
  refine ⟨hinj,Uδ,Uσ,Φ.open_target.preimage hδsmooth.continuous,
    hVsmooth.continuousOn.isOpen_inter_preimage hV Φ.open_target,?_,?_,
    hδsmooth.contMDiffOn,hVsmooth.mono inter_subset_left,?_,?_,?_,?_⟩
  · rintro z ⟨t,ht,rfl⟩
    exact hδtarget t ht
  · rintro z ⟨t,ht,rfl⟩
    refine ⟨hKV (mem_image_of_mem Complex.ofReal ht),?_⟩
    change cleared (c.symm (t:ℂ)) ∈ Φ.target
    rw [hshared t ht]
    exact hδtarget t ht
  · intro z hz
    exact hz
  · intro z hz
    exact hz.2
  · exact inter_subset_left.trans hVc
  · exact hVeq.mono inter_subset_left

end Poincare4D.ActualOriginalStationaryOpenDomains
