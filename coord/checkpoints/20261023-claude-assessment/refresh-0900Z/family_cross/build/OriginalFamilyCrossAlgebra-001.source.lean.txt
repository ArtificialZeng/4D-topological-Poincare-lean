import ExactLensSphereParameter

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology TopologicalSpace
open scoped Manifold ContDiff Classical unitInterval BigOperators
namespace Poincare4D.ActualOriginalFamilyCrossPreparation
open ManifoldRelativeImmersion ManifoldRelativeCompletion ActualImmersionSelfPairs
open ActualSmoothMorseNormalProducts WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open ActualCollarImmersionBridge SameRichCollarGenericDisk CollarFillingInsertion
open NormalTubeParallelTransversality ActualWhitneyCircle ActualProtectedDiskReplacement
open CleanSphereArcs WhiskeredWhitney SignedWhitneyFillings SmoothDisjointSphereArcs
open SmoothSignedWhitneyBoundaries DifferentialGeometry.Topology
attribute [local instance] TopologicalSpace.Opens.instChartedSpace




open ActualFixedSheetTransverseStep ActualFixedSheetFiniteCover ActualCompactCrossDiskPreparation

/-- Full actual parameter pairs are images of the finite native sphere pairs;
coverage is of the SAME closed lens, not a substituted smaller source disk. -/
theorem finite_lens_parameter_pairs
    {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (d e : ℂ → X) (hd : ContMDiff IPlane JFour ∞ d) (he : ContMDiff IPlane JFour ∞ e)
    (hm : NativeMixedSurjectiveOn d (e ∘ lensSphereParameter)
      ((planeCoordinates⁻¹'lens) ×ˢ univ)) :
    {p : ℂ × ℂ | p.1∈planeCoordinates⁻¹'lens ∧ p.2∈planeCoordinates⁻¹'lens ∧
      d p.1=e p.2}.Finite := by
  have hf := finite_original_mixed_coincidences d (e ∘ lensSphereParameter)
    hd (he.comp smooth_lensSphereParameter) (planeCoordinates⁻¹'lens)
    (compact_coordinate_preimage isCompact_lens) hm
  apply (hf.image (fun p : MixedSpace => (p.1,lensSphereParameter p.2))).subset
  rintro ⟨z,w⟩ ⟨hz,hw,heq⟩
  obtain ⟨u,hu⟩ := (range_lensSphereParameter.symm ▸ hw : w∈range lensSphereParameter)
  refine ⟨(z,u), ⟨hz,?_⟩, ?_⟩
  · simpa only [Function.comp_apply, hu] using heq
  · simp only [hu]

/-- Reversing an ordered pair of original disk parameters retains finiteness. -/
theorem finite_parameter_pairs_swap {X : Type} (d e : ℂ → X) (S : Set ℂ)
    (hf : {p : ℂ × ℂ | p.1∈S ∧ p.2∈S ∧ d p.1=e p.2}.Finite) :
    {p : ℂ × ℂ | p.1∈S ∧ p.2∈S ∧ e p.1=d p.2}.Finite := by
  apply (hf.image Prod.swap).subset
  rintro ⟨z,w⟩ ⟨hz,hw,heq⟩
  exact ⟨(w,z),⟨hw,hz,heq.symm⟩,rfl⟩

/-- Actual clearing's one-sided hit set is the projection of full original pairs. -/
theorem finite_source_hits_of_parameter_pairs {X : Type} (d e : ℂ → X) (S : Set ℂ)
    (hf : {p : ℂ × ℂ | p.1∈S ∧ p.2∈S ∧ d p.1=e p.2}.Finite) :
    {z : ℂ | z∈S ∧ d z∈e '' S}.Finite := by
  apply (hf.image Prod.fst).subset
  rintro z ⟨hz,w,hw,heq⟩
  exact ⟨(z,w),⟨hz,hw,heq.symm⟩,rfl⟩

/-- Relative replacements compose on the intersection of their protected
frontier neighborhoods; neither whole residual is assumed inside its move set. -/
theorem relativeReplacement_inter_protection
    {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    {d e f : ℂ → X} {V W : Set ℂ} (hd : Continuous d)
    (hde : RelativeReplacement d e ((planeCoordinates⁻¹'interior lens)\closure V))
    (hef : RelativeReplacement e f ((planeCoordinates⁻¹'interior lens)\closure W)) :
    RelativeReplacement d f ((planeCoordinates⁻¹'interior lens)\closure (V∩W)) := by
  apply relativeReplacement_mono (relativeReplacement_trans hd hde hef)
  rintro z (hz | hz)
  · exact ⟨hz.1,fun h => hz.2 ((closure_mono inter_subset_left) h)⟩
  · exact ⟨hz.1,fun h => hz.2 ((closure_mono inter_subset_right) h)⟩

end Poincare4D.ActualOriginalFamilyCrossPreparation
