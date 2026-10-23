import OriginalMovingSourceCore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff unitInterval
namespace Poincare4D.ActualOriginalMovingSourceChart
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open ManifoldRelativeImmersion ActualCollarImmersionBridge SameRichCollarGenericDisk
open NormalTubeParallelTransversality ActualNativeStartData
open ActualHalfDiskLensCoordinates ActualHalfDiskSmoothDomainExtension
open WhitneyBoundaryRealization CleanArcRealization ActualNativeRoundPositionProducer
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

/-- The original right arc supplies a genuine common open parameter interval,
and actual ambient-target membership supplies the smooth source neighborhood. -/
theorem originalMovingSourceChartStrongTarget_holds : originalMovingSourceChartStrongTarget := by
  intro X _ _ _ _ r s O T Q S a b A γL γR E W F N B Φ hsource hzero
  obtain ⟨c,haxis,hclock,hvariation⟩ := exists_original_moving_source_open_axis γL γR E
  obtain ⟨U,hU,hIU,hβ⟩ := beta_right_open W.collar B
  let τ : ℝ → ℝ := fun t => (t+1)/2
  let J : Set ℝ := τ ⁻¹' U ∩ (fun t : ℝ => (t:ℂ)) ⁻¹' c.target
  have hτ : Continuous τ := (continuous_id.add continuous_const).div_const 2
  have hJ : IsOpen J := (hU.preimage hτ).inter (c.open_target.preimage Complex.continuous_ofReal)
  have hIJ : Icc (-1:ℝ) 1 ⊆ J := by
    intro t ht
    have hu : τ t ∈ Icc (0:ℝ) 1 := by
      change (t+1)/2 ∈ Icc (0:ℝ) 1
      constructor <;> linarith [ht.1,ht.2]
    refine ⟨hIU hu,?_⟩
    have hc := c.map_source (hclock ⟨τ t,hu⟩).1
    rw [(hclock ⟨τ t,hu⟩).2] at hc
    change ((2*τ t-1:ℝ):ℂ) ∈ c.target at hc
    have he : 2*τ t-1 = t := by dsimp [τ]; ring
    change (t:ℂ) ∈ c.target
    rw [he] at hc
    exact hc
  have hshared (t : ℝ) (ht : t ∈ J) :
      originalSphereMap Q S b (c.symm (t:ℂ)) = globalHalfDiskMap B.beta (t:ℂ) := by
    rw [haxis]
    exact (E.edges.F.right_arc (τ t)).trans
      ((hβ (τ t) ht.1).symm.trans (original_real_formula B.beta t).symm)
  have hδtarget (t : ℝ) (ht : t ∈ Icc (-1:ℝ) 1) :
      globalHalfDiskMap B.beta (t:ℂ) ∈ Φ.target := by
    have hu : (t+1)/2 ∈ Icc (0:ℝ) 1 := by constructor <;> linarith [ht.1,ht.2]
    have hf : planeCoordinates.symm (upper ((t+1)/2)) ∈ planeCoordinates ⁻¹' frontier lens := by
      simp only [mem_preimage,planeCoordinates.apply_symm_apply]
      exact (CollarFillingInsertion.lens_frontier_iff (lensUpper ⟨(t+1)/2,hu⟩)).mpr (Or.inr rfl)
    have hl : planeCoordinates.symm (upper ((t+1)/2)) ∈ planeCoordinates ⁻¹' lens := by
      simp only [mem_preimage,planeCoordinates.apply_symm_apply]
      exact (lensUpper ⟨(t+1)/2,hu⟩).property
    rw [original_real_formula B.beta t, ← hzero _ hl]
    exact Φ.map_source (hsource ⟨hf,rfl⟩)
  have hχsmooth : ContMDiffOn IPlane JFour ∞ (originalSphereMap Q S b ∘ c.symm) c.target :=
    (originalSphereMap_smooth Q S b).comp_contMDiffOn c.symm.contMDiffOn_toFun
  let Uχ : Set ℂ := c.target ∩ (originalSphereMap Q S b ∘ c.symm) ⁻¹' Φ.target
  have hUχ : IsOpen Uχ :=
    hχsmooth.continuousOn.isOpen_inter_preimage c.open_target Φ.open_target
  refine ⟨c,J,Uχ,hJ,hIJ,fun _ ht => ht.2,haxis,hclock,hshared,hUχ,?_,
    inter_subset_left,hχsmooth.mono inter_subset_left,?_,hvariation⟩
  · rintro z ⟨t,ht,rfl⟩
    refine ⟨(hIJ ht).2,?_⟩
    change originalSphereMap Q S b (c.symm (t:ℂ)) ∈ Φ.target
    rw [hshared t (hIJ ht)]
    exact hδtarget t ht
  · intro z hz
    exact hz.2

/-- The independently frozen minimal specification is an exact projection
of the SAME strong source chart, not a separate existential choice. -/
theorem originalMovingSourceChartTarget_holds :
    ActualOriginalCornerCompatibilityNext.originalMovingSourceChartTarget := by
  intro X _ _ _ _ r s O T Q S a b A γL γR E W F N B Φ hsource hzero
  obtain ⟨c,J,Uχ,hJ,hIJ,htarget,haxis,hclock,hshared,hUχ,hIUχ,hUc,hsmooth,hmaps,_hvariation⟩ :=
    originalMovingSourceChartStrongTarget_holds X r s O T Q S a b A γL γR E W F N B Φ hsource hzero
  exact ⟨c,J,Uχ,hJ,hIJ,htarget,haxis,hclock,hshared,hUχ,hIUχ,hUc,hsmooth,hmaps⟩

end Poincare4D.ActualOriginalMovingSourceChart
#print axioms Poincare4D.ActualOriginalMovingSourceChart.originalMovingSourceChartStrongTarget_holds
#print axioms Poincare4D.ActualOriginalMovingSourceChart.originalMovingSourceChartTarget_holds
