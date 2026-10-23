import OriginalTargetCurveTarget
import CompactObstacleResidualCore
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology TopologicalSpace
open scoped Manifold ContDiff Classical unitInterval
namespace Poincare4D.ActualTargetCurveFamilyPreparation
open ManifoldRelativeImmersion ManifoldRelativeCompletion ActualImmersionSelfPairs
open ActualFixedSheetTransverseStep ActualFixedSheetFiniteCover ActualLocalTripleExclusion
open ActualFiniteTripleExclusion CoreReembedding.WhitneyGeneralPosition DifferentialGeometry.Topology
open ActualSmoothMorseNormalProducts WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open ActualCollarImmersionBridge SameRichCollarGenericDisk CollarFillingInsertion
open NormalTubeParallelTransversality ActualWhitneyCircle ActualProtectedDiskReplacement
open ActualOriginalCrossDiskResidualNext
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

/-- Explicit intermediate adapter: the actual finite target-curve producer
is discharged in the final Main, not retained as a final original premise. -/
theorem originalProtectedTargetCurveAvoidance_of_preparation
    (hprepare : targetCurveFamilyPreparationTarget) : originalProtectedTargetCurveAvoidanceTarget := by
  classical
  intro X _ _ _ _ r s O T Q S₂ a b A C₀ F N B κ _ γ hγ hfront
  let e : κ → ℂ → X := fun i z => γ i z.re
  let K : κ → Set ℂ := fun _ => Complex.ofReal '' Icc (0:ℝ) 1
  have he : ∀ i, Continuous (e i) := fun i => (hγ i).continuous.comp Complex.continuous_re
  have hK : ∀ i, IsCompact (K i) := fun _ => isCompact_Icc.image Complex.continuous_ofReal
  have hf : ∀ i z, z∈planeCoordinates⁻¹'frontier lens → B.beta z∉e i '' K i := by
    intro i z hz hh
    obtain ⟨w,⟨t,ht,htw⟩,hw⟩ := hh
    subst w
    apply hfront i z hz t ht
    simpa only [e, Complex.ofReal_re] using hw.symm
  obtain ⟨R⟩ := compactObstacleResidualTarget_holds X κ B.beta B.smooth.continuous
    e K he hK hf (planeCoordinates⁻¹'interior B.K)
    (isOpen_interior.preimage planeCoordinates.continuous) (fun z hz=>B.frontier_K hz)
  have hfrontcompact : IsCompact (frontier lens) :=
    isCompact_lens.of_isClosed_subset isClosed_frontier
      (fun z hz => isClosed_lens.closure_eq ▸ hz.1)
  have hAS : planeCoordinates⁻¹'frontier lens ⊆ planeCoordinates⁻¹'lens := by
    intro z hz
    exact isClosed_lens.closure_eq ▸ hz.1
  have hmov : ∀ i z, z∈planeCoordinates⁻¹'lens → ∀ t∈Icc (0:ℝ) 1,
      B.beta z=γ i t → z∈(planeCoordinates⁻¹'interior lens) \ closure R.V := by
    intro i z hz t ht hit
    apply (R.old_movable i z hz ?_).2
    refine ⟨(t:ℂ),⟨t,ht,rfl⟩,?_⟩
    simpa only [e, Complex.ofReal_re] using hit.symm
  obtain ⟨β,hβ,hr,hi,hself,hn,hboundary,hrelative,havoid⟩ :=
    hprepare X κ γ B.beta hγ B.smooth
      (planeCoordinates⁻¹'lens) (planeCoordinates⁻¹'lens)
      ((planeCoordinates⁻¹'interior lens) \ closure R.V) (planeCoordinates⁻¹'frontier lens)
      (compact_coordinate_preimage isCompact_lens) (compact_coordinate_preimage isCompact_lens)
      subset_rfl R.open_permitted (compact_coordinate_preimage hfrontcompact) hAS
      B.rank B.interior_target B.transverse B.no_triples B.boundary_clean hmov
  obtain ⟨V,Bnew,hB,hVo,hVf,hVold,hVnew,hEq,hrep,_hcl⟩ :=
    protected_disk_of_actual_replacement B R.V R.open_V R.frontier_V
      β hβ hr hi hself hn hboundary hrelative
  refine ⟨V,Bnew,hVo,hVf,hVold,hVnew,hEq,hrep,?_⟩
  intro i z hz t ht
  rw [hB]
  exact havoid i z hz t ht

/-- A whole-source application; no residual coverage assumption is hidden. -/
theorem wholeSourceTargetCurvePreparation_of_preparation
    (hprepare : targetCurveFamilyPreparationTarget) : wholeSourceTargetCurvePreparationTarget := by
  classical
  intro X _ _ _ _ κ _ γ d hγ hd S U A hS hU hA hAS hr hi ht hn hb hfix
  apply hprepare X κ γ d hγ hd S S U A hS hS subset_rfl hU hA hAS hr hi ht hn hb
  intro i z hz t htt heq
  by_contra hnot
  exact hfix i z hz hnot t htt heq

end Poincare4D.ActualTargetCurveFamilyPreparation
#print axioms Poincare4D.ActualTargetCurveFamilyPreparation.originalProtectedTargetCurveAvoidance_of_preparation
#print axioms Poincare4D.ActualTargetCurveFamilyPreparation.wholeSourceTargetCurvePreparation_of_preparation
