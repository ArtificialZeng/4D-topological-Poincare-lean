import TargetCurveFamilyTarget
import TargetCurveRankCore
import MovableFiniteSheetsCore
noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualTargetCurveFamilyPreparation
open ManifoldRelativeImmersion ManifoldRelativeCompletion ActualImmersionSelfPairs
open ActualFixedSheetTransverseStep ActualFixedSheetFiniteCover ActualLocalTripleExclusion
open ActualFiniteTripleExclusion CoreReembedding.WhitneyGeneralPosition DifferentialGeometry.Topology
open ActualTargetCurveRankExclusion ActualMovableFiniteSheets

/-- Actual finite target-curve avoidance; both the retained finite perturbation
and the rank-exclusion producer are proved suppliers, not input parameters. -/
theorem targetCurveFamilyPreparationTarget_holds : targetCurveFamilyPreparationTarget := by
  classical
  intro X _ _ _ _ κ _ γ d hγ hd S C U A hS hC hCS hU hA hAS hr hi hself hn hb hmov
  let g := fun i => γ i ∘ theta
  have hg : ∀ i, ContMDiff SphereModel JFour ∞ (g i) :=
    fun i => (hγ i).comp smooth_theta
  have hm : ∀ i q, q ∈ originalMixedCoincidences d (g i) C → q.1 ∈ U := by
    intro i q hq
    exact hmov i q.1 hq.1.1 (theta q.2)
      (range_theta ▸ mem_range_self q.2) hq.2
  obtain ⟨β,hβ,hrβ,hiβ,hsβ,hnβ,hbβ,hrel,hmix⟩ :=
    movableFiniteFixedSheetsPreparationTarget_holds X κ g d hg hd S C U A
      hS hC hCS hU hA hAS hr hi hself hn hb hm
  exact ⟨β,hβ,hrβ,hiβ,hsβ,hnβ,hbβ,hrel,
    fun i => target_curve_disjoint_of_native_mixed β (γ i) hβ (hγ i) C (hmix i)⟩
end Poincare4D.ActualTargetCurveFamilyPreparation
#print axioms Poincare4D.ActualTargetCurveFamilyPreparation.targetCurveFamilyPreparationTarget_holds
