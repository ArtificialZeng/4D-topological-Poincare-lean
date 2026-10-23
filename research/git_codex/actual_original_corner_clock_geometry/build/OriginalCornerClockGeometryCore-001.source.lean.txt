import OriginalCornerClockGeometryTarget
import OriginalStationaryOpenDomainsCore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff unitInterval
namespace Poincare4D.ActualOriginalCornerClockGeometry
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open ManifoldRelativeImmersion ActualCollarImmersionBridge SameRichCollarGenericDisk
open NormalTubeParallelTransversality ActualNativeStartData
open ActualHalfDiskLensCoordinates ActualHalfDiskSmoothDomainExtension
open WhitneyBoundaryRealization CleanArcRealization ActualNativeRoundPositionProducer
open ActualSphereCoorientationIndex
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

open ActualOriginalMovingSourceChart ActualOriginalStationaryOpenDomains
open ActualClearedSourceChartTangent

/-- Native smoothness composes with the actual inverse chart only at genuine
ambient target points; product models are then converted to Euclidean ones. -/
theorem inverse_coordinates_differentiableAt
    {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
    (Φ : PartialDiffeomorph (IPlane.prod IPlane) JFour FourSpace X ∞)
    (f : ℂ → X) (z : ℂ) (hf : ContMDiffAt IPlane JFour ∞ f z)
    (hx : f z ∈ Φ.target) : DifferentiableAt ℝ (Φ.symm ∘ f) z := by
  have hi : ContMDiffAt JFour (IPlane.prod IPlane) ∞ Φ.symm (f z) :=
    Φ.symm.contMDiffOn_toFun.contMDiffAt (Φ.open_target.mem_nhds hx)
  have hc := hi.comp z hf
  have hs : ContMDiffAt IPlane 𝓘(ℝ,FourSpace) ∞ (Φ.symm ∘ f) z :=
    (contMDiffAt_prod_module_iff _).mpr ((contMDiffAt_prod_iff _).mp hc)
  exact hs.contDiffAt.differentiableAt (by simp)

/-- The original real halfdisk axis maps to the actual upper lens frontier. -/
theorem original_real_coordinate_mem (t : ℝ) (ht : t ∈ Icc (-1:ℝ) 1) :
    planeCoordinates.symm (upper ((t+1)/2)) ∈ planeCoordinates ⁻¹' frontier lens ∧
    planeCoordinates.symm (upper ((t+1)/2)) ∈ planeCoordinates ⁻¹' lens := by
  have hu : (t+1)/2 ∈ Icc (0:ℝ) 1 := by constructor <;> linarith [ht.1,ht.2]
  simp only [mem_preimage,planeCoordinates.apply_symm_apply]
  exact ⟨(CollarFillingInsertion.lens_frontier_iff (lensUpper ⟨(t+1)/2,hu⟩)).mpr
    (Or.inr rfl),(lensUpper ⟨(t+1)/2,hu⟩).property⟩

/-- All original closed clocks remain fixed. Actual native equalities and
ambient target membership give the endpoint geometric leaves directly. -/
theorem originalCornerClockGeometryTarget_holds : originalCornerClockGeometryTarget := by
  intro X _ _ _ _ r s O T Q S a b A γL γR E W F N B Φ c cM cleared
    hsource hzero hc hcM hgerm
  have hχshared (t : ℝ) (ht : t ∈ Icc (-1:ℝ) 1) :
      originalSphereMap Q S b (cM.symm (t:ℂ)) = globalHalfDiskMap B.beta (t:ℂ) := by
    have hu : (t+1)/2 ∈ Icc (0:ℝ) 1 := by constructor <;> linarith [ht.1,ht.2]
    rw [(hcM t ht).2,original_real_formula B.beta t]
    exact (E.edges.F.right_arc _).trans (B.right ⟨(t+1)/2,hu⟩).symm
  have hσshared (t : ℝ) (ht : t ∈ Icc (-1:ℝ) 1) :
      cleared (c.symm (t:ℂ)) = globalHalfDiskMap B.beta (UpperArc.circle t) := by
    have hu : (t+1)/2 ∈ Icc (0:ℝ) 1 := by constructor <;> linarith [ht.1,ht.2]
    rw [(hgerm t ht).eq_of_nhds,(hc t ht).2,original_circle_formula B.beta t ht]
    exact (E.edges.F.left_arc _).trans (B.left ⟨(t+1)/2,hu⟩).symm
  have hδtarget (t : ℝ) (ht : t ∈ Icc (-1:ℝ) 1) :
      globalHalfDiskMap B.beta (t:ℂ) ∈ Φ.target := by
    rw [original_real_formula B.beta t,←hzero _ (original_real_coordinate_mem t ht).2]
    exact Φ.map_source (hsource ⟨(original_real_coordinate_mem t ht).1,rfl⟩)
  have hδcircleTarget (t : ℝ) (ht : t ∈ Icc (-1:ℝ) 1) :
      globalHalfDiskMap B.beta (UpperArc.circle t) ∈ Φ.target := by
    rw [original_circle_formula B.beta t ht,←hzero _ (original_circle_coordinate_mem t ht).2]
    exact Φ.map_source (hsource ⟨(original_circle_coordinate_mem t ht).1,rfl⟩)
  have hdiff (t : ℝ) (ht : t ∈ Icc (-1:ℝ) 1) :
      DifferentiableAt ℝ (Φ.symm ∘ globalHalfDiskMap B.beta) (t:ℂ) ∧
      DifferentiableAt ℝ (Φ.symm ∘ originalSphereMap Q S b ∘ cM.symm) (t:ℂ) ∧
      DifferentiableAt ℝ (Φ.symm ∘ cleared ∘ c.symm) (t:ℂ) := by
    have hχ := clearedSourceChartTangentTarget_holds X s Q S b cM
      (originalSphereMap Q S b) (t:ℂ) (hcM t ht).1 Filter.EventuallyEq.rfl
    have hσ := clearedSourceChartTangentTarget_holds X r O T a c cleared
      (t:ℂ) (hc t ht).1 (hgerm t ht)
    refine ⟨inverse_coordinates_differentiableAt Φ _ _
      (globalHalfDiskMap_smooth B.smooth).contMDiffAt (hδtarget t ht),?_,?_⟩
    · apply inverse_coordinates_differentiableAt Φ _ _ hχ.1
      change originalSphereMap Q S b (cM.symm (t:ℂ)) ∈ Φ.target
      rw [hχshared t ht]
      exact hδtarget t ht
    · apply inverse_coordinates_differentiableAt Φ _ _ hσ.1
      change cleared (c.symm (t:ℂ)) ∈ Φ.target
      rw [hσshared t ht]
      exact hδcircleTarget t ht
  refine ⟨?_,?_,?_⟩
  · intro e he
    apply hdiff e
    simp only [mem_insert_iff,mem_singleton_iff] at he
    rcases he with rfl | rfl <;> norm_num
  · intro t ht
    exact congrArg Φ.symm (hχshared t ht)
  · intro t ht
    change Φ.symm (cleared (c.symm (t:ℂ))) =
      Φ.symm (globalHalfDiskMap B.beta (UpperArc.radial (t:ℂ)))
    rw [UpperArc.radial_real]
    exact congrArg Φ.symm (hσshared t ht)

end Poincare4D.ActualOriginalCornerClockGeometry
